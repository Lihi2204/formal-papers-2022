module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter Györgyi, Tamás Kis, Tímea Tamási, "An
   online joint replenishment problem combined with single machine scheduling",
   arXiv:2208.02748 (v1), https://arxiv.org/abs/2208.02748v1, DOI:
   https://doi.org/10.1007/s10878-023-01064-z. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Int.ConditionallyCompleteOrder

import Mathlib.Tactic.Linarith

/-!
# Online Joint Replenishment and Single Machine Scheduling (`arXiv:2208.02748`)

Foundational types, feasibility predicates, objective functions, special input classes,
and causal deterministic online algorithm model for Györgyi, Kis, and Tamási,
*An online joint replenishment problem combined with single machine scheduling*
(`arXiv:2208.02748v1`).

## Main declarations

- **General and unit variants**: `GeneralInstance`, `GeneralSolution`,
  `GeneralSolution.IsFeasible`, `GeneralSolution.cost`, `GeneralInstance.optCost`, `UnitInstance`,
  `UnitInstance.optCost`.
- **Distinct-release-date model**: `Input`, `Input.releaseDate`, `Input.minReleaseDate`,
  `Input.maxReleaseDate`, `Input.denseInput`, `Solution`, `Solution.IsFeasible`,
  `Solution.maxFlowTime`, `Solution.cost`, `Solution.IsOptimal`, `nextReplenishment`,
  `greedySchedule`, `Input.optCost`.
- **Special classes and example**: `regularInput`, `unitRegularInput`, `Input.IsBounded`,
  `Input.associatedRegularInput`, `Input.IsSparse`, `twoJobInput`, `twoJobSolTwoRepl`,
  `twoJobSolTwoRepl_isFeasible`, `twoJobSolTwoRepl_cost`, `twoJobSolOneRepl`,
  `twoJobSolOneRepl_isFeasible`, `twoJobSolOneRepl_cost`, `twoJobSolTwoRepl_cost_le_oneRepl_iff`,
  `optCost_twoJobInput`.
- **Online model**: `AgreesUpTo`, `IsOnlineOn`, `OnlineAlgorithm`, `IsCompetitiveOn`,
  `OnlineAlgorithm.IsCompetitive`, `immediateOnlineAlgorithm`, `nonvacuity_problem_classes`.

## Source correspondence

- `GeneralInstance`, `UnitInstance`, and `Input.optCost_eq_toUnitInstance_optCost`: Section 3,
  reduction from `1 | jrp, s = 1, p_j = 1, r_j | F_max + c_Q` and distinct release dates.
- `Input.denseInput` (`D_I`) and `Input.associatedRegularInput` (`R_I`): Section 3.
- `greedySchedule`: Section 3, greedy release-date-order schedule for a fixed replenishment set.
- `regularInput` (`R_n`), `unitRegularInput`, and `Input.IsBounded`: Section 2.
- `Input.IsSparse`: Section 4, Definition 1.
- `twoJobInput`, `twoJobSolTwoRepl`, `twoJobSolTwoRepl_isFeasible`, `twoJobSolTwoRepl_cost`,
  `twoJobSolOneRepl`, `twoJobSolOneRepl_isFeasible`, `twoJobSolOneRepl_cost`,
  `twoJobSolTwoRepl_cost_le_oneRepl_iff`, and `optCost_twoJobInput`: Section 2, Example and
  Figure `fig:example`.
- `AgreesUpTo`, `IsOnlineOn`, `OnlineAlgorithm`, and `nonvacuity_problem_classes`: Section 2,
  causal online model with immediate end-of-input notification and problem-class witnesses.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_02748

/-! ### General Processing-Time Variant (`1 | jrp, s = 1, r_j | F_max + c_Q`) -/

/-- Instance of `1 | jrp, s = 1, r_j | F_max + c_Q` with positive integral processing times. -/
structure GeneralInstance (J : Type*) where
  /-- Release date of each job. -/
  releaseDate : J → ℤ
  /-- Processing time of each job. -/
  procTime : J → ℤ
  /-- Positive integral processing time (`p_j ≥ 1`). -/
  procTime_pos : ∀ j, 1 ≤ procTime j

/-- Schedule and nonempty replenishment set for an arbitrary job index type `J`. -/
structure GeneralSolution (J : Type*) where
  /-- Scheduled starting time of each job. -/
  startTime : J → ℤ
  /-- Finite set of replenishment times. -/
  replenishments : Finset ℤ
  /-- Nonemptiness of the replenishment set. -/
  replenishments_nonempty : replenishments.Nonempty

section GeneralBasic
variable {J : Type*}

/-- Feasibility of `sol` for `I`: each job has a replenishment in `[r_j, S_j]` and distinct jobs
do not overlap. -/
def GeneralSolution.IsFeasible (sol : GeneralSolution J) (I : GeneralInstance J) : Prop :=
  (∀ j, ∃ τ ∈ sol.replenishments, I.releaseDate j ≤ τ ∧ τ ≤ sol.startTime j) ∧
    ∀ j k, j ≠ k →
      sol.startTime j + I.procTime j ≤ sol.startTime k ∨
        sol.startTime k + I.procTime k ≤ sol.startTime j

theorem GeneralSolution.isFeasible_iff (sol : GeneralSolution J) (I : GeneralInstance J) :
    sol.IsFeasible I ↔
      (∀ j, ∃ τ ∈ sol.replenishments, I.releaseDate j ≤ τ ∧ τ ≤ sol.startTime j) ∧
        ∀ j k, j ≠ k →
          sol.startTime j + I.procTime j ≤ sol.startTime k ∨
            sol.startTime k + I.procTime k ≤ sol.startTime j := Iff.rfl
theorem GeneralSolution.releaseDate_le_startTime {sol : GeneralSolution J}
    {I : GeneralInstance J} (h : sol.IsFeasible I) (j : J) : I.releaseDate j ≤ sol.startTime j := by
  obtain ⟨_, -, h₁, h₂⟩ := h.1 j; exact le_trans h₁ h₂

/-- Completion time `C_j = S_j + p_j` of job `j`. -/
def GeneralSolution.completionTime (sol : GeneralSolution J) (I : GeneralInstance J) (j : J) :
    ℤ := sol.startTime j + I.procTime j

@[simp, grind =] theorem GeneralSolution.completionTime_def (sol : GeneralSolution J)
    (I : GeneralInstance J) (j : J) :
    sol.completionTime I j = sol.startTime j + I.procTime j := rfl

/-- Flow time `F_j = C_j - r_j` of job `j`. -/
def GeneralSolution.flowTime (sol : GeneralSolution J) (I : GeneralInstance J) (j : J) : ℤ :=
  sol.completionTime I j - I.releaseDate j

theorem GeneralSolution.flowTime_def (sol : GeneralSolution J) (I : GeneralInstance J) (j : J) :
    sol.flowTime I j = sol.completionTime I j - I.releaseDate j := rfl
theorem GeneralSolution.flowTime_eq (sol : GeneralSolution J) (I : GeneralInstance J) (j : J) :
    sol.flowTime I j = sol.startTime j + I.procTime j - I.releaseDate j := rfl
theorem GeneralSolution.one_le_flowTime_of_isFeasible {sol : GeneralSolution J}
    {I : GeneralInstance J} (h : sol.IsFeasible I) (j : J) : 1 ≤ sol.flowTime I j := by
  have := GeneralSolution.releaseDate_le_startTime h j
  have := I.procTime_pos j; rw [flowTime_eq]; omega

/-- Number of replenishments `q = |Q|` in a general solution. -/
def GeneralSolution.numReplenishments (sol : GeneralSolution J) : ℕ := sol.replenishments.card

@[simp] theorem GeneralSolution.numReplenishments_def (sol : GeneralSolution J) :
    sol.numReplenishments = sol.replenishments.card := rfl
theorem GeneralSolution.numReplenishments_pos (sol : GeneralSolution J) :
    0 < sol.numReplenishments := Finset.card_pos.mpr sol.replenishments_nonempty
theorem GeneralSolution.one_le_numReplenishments (sol : GeneralSolution J) :
    1 ≤ sol.numReplenishments := sol.numReplenishments_pos

/-- Replenishment cost `c_Q = K * q` for replenishment unit cost `K`. -/
def GeneralSolution.replenishmentCost (sol : GeneralSolution J) (K : ℤ) : ℤ :=
  K * (sol.numReplenishments : ℤ)

theorem GeneralSolution.replenishmentCost_def (sol : GeneralSolution J) (K : ℤ) :
    sol.replenishmentCost K = K * (sol.numReplenishments : ℤ) := rfl

/-- Every general instance on a finite index type admits a feasible solution. -/
theorem GeneralInstance.exists_feasible [Finite J] (I : GeneralInstance J) :
    ∃ sol : GeneralSolution J, sol.IsFeasible I := by
  classical
  cases isEmpty_or_nonempty J with
  | inl hemp => exact ⟨⟨I.releaseDate, {0}, Finset.singleton_nonempty 0⟩,
      ⟨fun j ↦ hemp.elim j, fun j ↦ hemp.elim j⟩⟩
  | inr _ =>
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
    have hn : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨e (Classical.arbitrary J), Finset.mem_univ _⟩
    let base : ℤ := Finset.univ.sup' hn (fun i ↦ I.releaseDate (e.symm i))
    let M : ℤ := Finset.univ.sup' hn (fun i ↦ I.procTime (e.symm i))
    have hM_le : ∀ j, I.procTime j ≤ M := fun j ↦ by
      simpa using Finset.le_sup' (fun i : Fin n ↦ I.procTime (e.symm i)) (Finset.mem_univ (e j))
    have hM : 0 ≤ M := by
      linarith [I.procTime_pos (Classical.arbitrary J), hM_le (Classical.arbitrary J)]
    have hsep : ∀ a b, (e a).1 < (e b).1 →
        base + ((e a).1 : ℤ) * M + I.procTime a ≤ base + ((e b).1 : ℤ) * M := fun a b hab ↦ by
      have := mul_le_mul_of_nonneg_right (by omega : ((e a).1 : ℤ) + 1 ≤ (e b).1) hM
      linarith [add_one_mul ((e a).1 : ℤ) M, hM_le a]
    refine ⟨⟨fun j ↦ base + ((e j).1 : ℤ) * M, {base}, Finset.singleton_nonempty base⟩, ?_⟩
    rw [GeneralSolution.isFeasible_iff]
    refine ⟨fun j ↦ ⟨base, Finset.mem_singleton_self base, by
        simpa using Finset.le_sup' (fun i : Fin n ↦ I.releaseDate (e.symm i))
          (Finset.mem_univ (e j)),
        le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) hM)⟩, fun j k hjk ↦ ?_⟩
    rcases lt_or_gt_of_ne (fun h ↦ hjk (e.injective (Fin.ext h))) with hlt | hgt
    · exact Or.inl (hsep j k hlt)
    · exact Or.inr (hsep k j hgt)
end GeneralBasic

section GeneralFin
variable {J : Type*} [Fintype J] [Nonempty J]

/-- Maximum flow time `F_max = max_{j ∈ J} F_j` of a general solution. -/
def GeneralSolution.maxFlowTime (sol : GeneralSolution J) (I : GeneralInstance J) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ sol.flowTime I j)

theorem GeneralSolution.maxFlowTime_def (sol : GeneralSolution J) (I : GeneralInstance J) :
    sol.maxFlowTime I = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ sol.flowTime I j) := rfl
theorem GeneralSolution.flowTime_le_maxFlowTime (sol : GeneralSolution J)
    (I : GeneralInstance J) (j : J) : sol.flowTime I j ≤ sol.maxFlowTime I :=
  Finset.le_sup' (fun k ↦ sol.flowTime I k) (Finset.mem_univ j)
theorem GeneralSolution.exists_flowTime_eq_maxFlowTime (sol : GeneralSolution J)
    (I : GeneralInstance J) : ∃ j : J, sol.flowTime I j = sol.maxFlowTime I := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := J)) (fun k ↦ sol.flowTime I k)
  exact ⟨j, hj.symm⟩
theorem GeneralSolution.maxFlowTime_le_iff (sol : GeneralSolution J) (I : GeneralInstance J)
    {M : ℤ} : sol.maxFlowTime I ≤ M ↔ ∀ j : J, sol.flowTime I j ≤ M :=
  ⟨fun h j ↦ le_trans (sol.flowTime_le_maxFlowTime I j) h, fun h ↦ Finset.sup'_le _ _ fun j _ ↦ h j⟩
theorem GeneralSolution.one_le_maxFlowTime {sol : GeneralSolution J} {I : GeneralInstance J}
    (h : sol.IsFeasible I) : 1 ≤ sol.maxFlowTime I := by
  obtain ⟨j⟩ := ‹Nonempty J›
  exact le_trans (GeneralSolution.one_le_flowTime_of_isFeasible h j)
    (sol.flowTime_le_maxFlowTime I j)

/-- Total cost `cost(S, Q) = c_Q + F_max` of a general solution. -/
def GeneralSolution.cost (sol : GeneralSolution J) (I : GeneralInstance J) (K : ℤ) : ℤ :=
  sol.replenishmentCost K + sol.maxFlowTime I

theorem GeneralSolution.cost_def (sol : GeneralSolution J) (I : GeneralInstance J) (K : ℤ) :
    sol.cost I K = sol.replenishmentCost K + sol.maxFlowTime I := rfl
theorem GeneralSolution.cost_eq (sol : GeneralSolution J) (I : GeneralInstance J) (K : ℤ) :
    sol.cost I K = K * (sol.numReplenishments : ℤ) + sol.maxFlowTime I := rfl

private lemma generalCostSet_nonempty (I : GeneralInstance J) (K : ℤ) :
    { c : ℤ | ∃ sol : GeneralSolution J, sol.IsFeasible I ∧ sol.cost I K = c }.Nonempty := by
  obtain ⟨sol, hsol⟩ := I.exists_feasible; exact ⟨sol.cost I K, sol, hsol, rfl⟩
private lemma generalCostSet_bddBelow (I : GeneralInstance J) {K : ℤ} (hK : 1 ≤ K) :
    BddBelow { c : ℤ | ∃ sol : GeneralSolution J, sol.IsFeasible I ∧ sol.cost I K = c } := by
  refine ⟨K + 1, ?_⟩
  rintro _ ⟨sol, hsol, rfl⟩; rw [GeneralSolution.cost_eq]
  have hq : (1 : ℤ) ≤ sol.numReplenishments := Int.ofNat_le.mpr sol.one_le_numReplenishments
  have hkq : K ≤ K * (sol.numReplenishments : ℤ) := by nlinarith
  linarith [GeneralSolution.one_le_maxFlowTime hsol]

/-- Offline optimal cost `OPT(I)` of a general instance `I` under replenishment cost `K`. -/
noncomputable def GeneralInstance.optCost (I : GeneralInstance J) (K : ℤ) : ℤ :=
  sInf { c : ℤ | ∃ sol : GeneralSolution J, sol.IsFeasible I ∧ sol.cost I K = c }

theorem GeneralInstance.optCost_def (I : GeneralInstance J) (K : ℤ) :
    I.optCost K = sInf { c : ℤ | ∃ sol : GeneralSolution J, sol.IsFeasible I ∧ sol.cost I K = c } :=
  rfl
theorem GeneralInstance.optCost_le_cost (I : GeneralInstance J) {K : ℤ} (hK : 1 ≤ K)
    {sol : GeneralSolution J} (hsol : sol.IsFeasible I) : I.optCost K ≤ sol.cost I K :=
  csInf_le (generalCostSet_bddBelow I hK) ⟨sol, hsol, rfl⟩
theorem GeneralInstance.exists_feasible_cost_eq_optCost (I : GeneralInstance J) {K : ℤ}
    (hK : 1 ≤ K) : ∃ sol : GeneralSolution J, sol.IsFeasible I ∧ sol.cost I K = I.optCost K :=
  Int.csInf_mem (generalCostSet_nonempty I K) (generalCostSet_bddBelow I hK)
theorem GeneralInstance.le_optCost_iff (I : GeneralInstance J) {K : ℤ} (hK : 1 ≤ K) {c : ℤ} :
    c ≤ I.optCost K ↔ ∀ sol : GeneralSolution J, sol.IsFeasible I → c ≤ sol.cost I K :=
  ⟨fun hc sol hsol ↦ le_trans hc (I.optCost_le_cost hK hsol),
   fun h ↦ le_csInf (generalCostSet_nonempty I K) (by rintro _ ⟨sol, hsol, rfl⟩; exact h sol hsol)⟩
theorem GeneralInstance.add_one_le_optCost (I : GeneralInstance J) {K : ℤ} (hK : 1 ≤ K) :
    K + 1 ≤ I.optCost K := by
  obtain ⟨sol, hsol, hcost⟩ := I.exists_feasible_cost_eq_optCost hK
  rw [← hcost, GeneralSolution.cost_eq]
  have hq : (1 : ℤ) ≤ sol.numReplenishments := Int.ofNat_le.mpr sol.one_le_numReplenishments
  have hkq : K ≤ K * (sol.numReplenishments : ℤ) := by nlinarith
  linarith [GeneralSolution.one_le_maxFlowTime hsol]
end GeneralFin

/-! ### Unit Processing-Time Variant (`1 | jrp, s = 1, p_j = 1, r_j | F_max + c_Q`) -/

/-- Instance of `1 | jrp, s = 1, p_j = 1, r_j | F_max + c_Q` with arbitrary release dates. -/
structure UnitInstance (J : Type*) where
  /-- Release date of each job. -/
  releaseDate : J → ℤ

section UnitBasic
variable {J : Type*}

/-- View a unit-processing-time instance as a general instance with `procTime ≡ 1`. -/
def UnitInstance.toGeneralInstance (I : UnitInstance J) : GeneralInstance J where
  releaseDate := I.releaseDate
  procTime := fun _ ↦ 1
  procTime_pos := fun _ ↦ le_rfl

@[simp] theorem UnitInstance.toGeneralInstance_releaseDate (I : UnitInstance J) (j : J) :
    I.toGeneralInstance.releaseDate j = I.releaseDate j := rfl
@[simp] theorem UnitInstance.toGeneralInstance_procTime (I : UnitInstance J) (j : J) :
    I.toGeneralInstance.procTime j = 1 := rfl
end UnitBasic

section UnitFin
variable {J : Type*} [Fintype J] [Nonempty J]

/-- Offline optimal cost `OPT(I)` of a unit processing-time instance. -/
noncomputable def UnitInstance.optCost (I : UnitInstance J) (K : ℤ) : ℤ :=
  I.toGeneralInstance.optCost K

theorem UnitInstance.optCost_def (I : UnitInstance J) (K : ℤ) :
    I.optCost K = I.toGeneralInstance.optCost K := rfl
theorem UnitInstance.optCost_le_cost (I : UnitInstance J) {K : ℤ} (hK : 1 ≤ K)
    {sol : GeneralSolution J} (hsol : sol.IsFeasible I.toGeneralInstance) :
    I.optCost K ≤ sol.cost I.toGeneralInstance K :=
  I.toGeneralInstance.optCost_le_cost hK hsol
theorem UnitInstance.exists_feasible_cost_eq_optCost (I : UnitInstance J) {K : ℤ} (hK : 1 ≤ K) :
    ∃ sol : GeneralSolution J,
      sol.IsFeasible I.toGeneralInstance ∧ sol.cost I.toGeneralInstance K = I.optCost K :=
  I.toGeneralInstance.exists_feasible_cost_eq_optCost hK
theorem UnitInstance.le_optCost_iff (I : UnitInstance J) {K : ℤ} (hK : 1 ≤ K) {c : ℤ} :
    c ≤ I.optCost K ↔ ∀ sol : GeneralSolution J, sol.IsFeasible I.toGeneralInstance →
      c ≤ sol.cost I.toGeneralInstance K :=
  I.toGeneralInstance.le_optCost_iff hK
theorem UnitInstance.add_one_le_optCost (I : UnitInstance J) {K : ℤ} (hK : 1 ≤ K) :
    K + 1 ≤ I.optCost K := I.toGeneralInstance.add_one_le_optCost hK
end UnitFin

/-! ### Distinct-Release-Date Problem (`1 | jrp, s = 1, p_j = 1, distinct r_j | F_max + c_Q`) -/

/-- Input for `1 | jrp, s = 1, p_j = 1, distinct r_j | F_max + c_Q`, given by its nonempty
finite set of distinct integral release dates. -/
@[ext]
structure Input where
  /-- Nonempty finite set of distinct job release dates. -/
  jobs : Finset ℤ
  /-- Nonemptiness of the job set. -/
  nonempty : jobs.Nonempty

section MainProblem

/-- Nonemptiness of the job subtype of an input. -/
instance Input.instNonemptyJobs (I : Input) : Nonempty I.jobs := I.nonempty.to_subtype

/-- Number of jobs `n = |I|` in an input. -/
def Input.numJobs (I : Input) : ℕ := I.jobs.card

theorem Input.numJobs_def (I : Input) : I.numJobs = I.jobs.card := rfl
theorem Input.numJobs_pos (I : Input) : 0 < I.numJobs := Finset.card_pos.mpr I.nonempty
theorem Input.one_le_numJobs (I : Input) : 1 ≤ I.numJobs := I.numJobs_pos
theorem Input.card_jobs (I : Input) : Fintype.card I.jobs = I.numJobs := Fintype.card_coe I.jobs

/-- Release dates of `I` listed in strictly increasing order. -/
def Input.sortedJobs (I : Input) : List ℤ := I.jobs.sort (· ≤ ·)

theorem Input.sortedJobs_def (I : Input) : I.sortedJobs = I.jobs.sort (· ≤ ·) := rfl
theorem Input.length_sortedJobs (I : Input) : I.sortedJobs.length = I.numJobs :=
  I.jobs.length_sort (· ≤ ·)
theorem Input.mem_sortedJobs_iff (I : Input) {r : ℤ} : r ∈ I.sortedJobs ↔ r ∈ I.jobs :=
  I.jobs.mem_sort (· ≤ ·)

/-- The `i`-th job release date (`0`-indexed) of `I` in strictly increasing order. -/
def Input.releaseDate (I : Input) (i : Fin I.numJobs) : ℤ := I.jobs.orderEmbOfFin rfl i

theorem Input.releaseDate_def (I : Input) (i : Fin I.numJobs) :
    I.releaseDate i = I.jobs.orderEmbOfFin rfl i := rfl
theorem Input.releaseDate_eq_sortedJobs_getElem (I : Input) (i : Fin I.numJobs) :
    I.releaseDate i = I.sortedJobs[i.1]'(by rw [I.length_sortedJobs]; exact i.2) :=
  Finset.orderEmbOfFin_apply I.jobs rfl i
theorem Input.strictMono_releaseDate (I : Input) : StrictMono I.releaseDate :=
  (I.jobs.orderEmbOfFin rfl).strictMono
theorem Input.releaseDate_lt_releaseDate_iff (I : Input) {i j : Fin I.numJobs} :
    I.releaseDate i < I.releaseDate j ↔ i < j := I.strictMono_releaseDate.lt_iff_lt
theorem Input.releaseDate_le_releaseDate_iff (I : Input) {i j : Fin I.numJobs} :
    I.releaseDate i ≤ I.releaseDate j ↔ i ≤ j := I.strictMono_releaseDate.le_iff_le
theorem Input.releaseDate_inj (I : Input) {i j : Fin I.numJobs} :
    I.releaseDate i = I.releaseDate j ↔ i = j := I.strictMono_releaseDate.injective.eq_iff
@[simp] theorem Input.releaseDate_mem (I : Input) (i : Fin I.numJobs) :
    I.releaseDate i ∈ I.jobs := Finset.orderEmbOfFin_mem I.jobs rfl i
theorem Input.range_releaseDate (I : Input) : Set.range I.releaseDate = (I.jobs : Set ℤ) :=
  Finset.range_orderEmbOfFin I.jobs rfl
theorem Input.image_releaseDate_univ (I : Input) : Finset.univ.image I.releaseDate = I.jobs :=
  Finset.image_orderEmbOfFin_univ I.jobs rfl
theorem Input.exists_releaseDate_eq (I : Input) {r : ℤ} (hr : r ∈ I.jobs) :
    ∃ i : Fin I.numJobs, I.releaseDate i = r := by
  have hr' : r ∈ (I.jobs : Set ℤ) := hr; rwa [← I.range_releaseDate] at hr'
theorem Input.releaseDate_unique (I : Input) {f : Fin I.numJobs → ℤ} (hf : ∀ i, f i ∈ I.jobs)
    (hmono : StrictMono f) : f = I.releaseDate := Finset.orderEmbOfFin_unique rfl hf hmono
theorem Input.releaseDate_eq_of_strictMono (I : Input) {n : ℕ} {f : Fin n → ℤ}
    (hmono : StrictMono f) (himg : Finset.univ.image f = I.jobs) :
    ∃ h : I.numJobs = n, ∀ i : Fin I.numJobs, I.releaseDate i = f ⟨i.1, h ▸ i.2⟩ := by
  have hcard : I.numJobs = n := by
    rw [Input.numJobs_def, ← himg, Finset.card_image_of_injective _ hmono.injective,
      Finset.card_univ, Fintype.card_fin]
  exact ⟨hcard, fun i ↦ (congrFun (I.releaseDate_unique (f := fun j ↦ f ⟨j.1, hcard ▸ j.2⟩)
    (fun j ↦ himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
    (fun a b hab ↦ hmono hab)) i).symm⟩

/-- Earliest job release date `t_min` in `I`. -/
def Input.minReleaseDate (I : Input) : ℤ := I.jobs.min' I.nonempty

theorem Input.minReleaseDate_def (I : Input) : I.minReleaseDate = I.jobs.min' I.nonempty := rfl
@[simp] theorem Input.minReleaseDate_mem (I : Input) : I.minReleaseDate ∈ I.jobs :=
  I.jobs.min'_mem I.nonempty
theorem Input.minReleaseDate_le (I : Input) {r : ℤ} (hr : r ∈ I.jobs) : I.minReleaseDate ≤ r :=
  I.jobs.min'_le r hr
theorem Input.le_minReleaseDate_iff (I : Input) {t : ℤ} :
    t ≤ I.minReleaseDate ↔ ∀ r ∈ I.jobs, t ≤ r := Finset.le_min'_iff I.jobs I.nonempty
theorem Input.releaseDate_zero_eq_min (I : Input) :
    I.releaseDate ⟨0, I.numJobs_pos⟩ = I.minReleaseDate :=
  Finset.orderEmbOfFin_zero rfl I.numJobs_pos

/-- Latest job release date in `I`. -/
def Input.maxReleaseDate (I : Input) : ℤ := I.jobs.max' I.nonempty

theorem Input.maxReleaseDate_def (I : Input) : I.maxReleaseDate = I.jobs.max' I.nonempty := rfl
@[simp] theorem Input.maxReleaseDate_mem (I : Input) : I.maxReleaseDate ∈ I.jobs :=
  I.jobs.max'_mem I.nonempty
theorem Input.le_maxReleaseDate (I : Input) {r : ℤ} (hr : r ∈ I.jobs) : r ≤ I.maxReleaseDate :=
  I.jobs.le_max' r hr
theorem Input.maxReleaseDate_le_iff (I : Input) {t : ℤ} :
    I.maxReleaseDate ≤ t ↔ ∀ r ∈ I.jobs, r ≤ t := Finset.max'_le_iff I.jobs I.nonempty
theorem Input.releaseDate_last_eq_max (I : Input) :
    I.releaseDate ⟨I.numJobs - 1, Nat.sub_lt I.numJobs_pos Nat.zero_lt_one⟩ = I.maxReleaseDate :=
  Finset.orderEmbOfFin_last rfl I.numJobs_pos
theorem Input.minReleaseDate_le_maxReleaseDate (I : Input) :
    I.minReleaseDate ≤ I.maxReleaseDate := I.minReleaseDate_le I.maxReleaseDate_mem
theorem Input.le_releaseDate_sub_releaseDate_of_le (I : Input) {i j : Fin I.numJobs}
    (hij : i ≤ j) : (j : ℤ) - (i : ℤ) ≤ I.releaseDate j - I.releaseDate i := by
  have haux : ∀ n m : ℕ, ∀ (hm : m < I.numJobs) (hn : n < I.numJobs), m ≤ n →
      (n : ℤ) - (m : ℤ) ≤ I.releaseDate ⟨n, hn⟩ - I.releaseDate ⟨m, hm⟩ := by
    intro n; induction n with
    | zero => intro m hm hn hle; have h0 : m = 0 := by omega
              subst h0; simp
    | succ n ih =>
      intro m hm hn hle; rcases Nat.lt_or_eq_of_le hle with hlt | rfl
      · have hn' := Nat.lt_of_succ_lt hn
        have ih' := ih m hm hn' (Nat.lt_succ_iff.mp hlt)
        have hstep : I.releaseDate ⟨n, hn'⟩ < I.releaseDate ⟨n + 1, hn⟩ :=
          I.strictMono_releaseDate (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
        omega
      · simp
  exact haux j.1 i.1 i.2 j.2 (Fin.le_iff_val_le_val.mp hij)
theorem Input.one_le_releaseDate_sub_of_lt (I : Input) {i j : Fin I.numJobs} (hij : i < j) :
    1 ≤ I.releaseDate j - I.releaseDate i := by
  have h := I.le_releaseDate_sub_releaseDate_of_le (le_of_lt hij)
  have hlt : (i : ℤ) < (j : ℤ) := Int.ofNat_lt.mpr (Fin.lt_def.mp hij); linarith

/-- Predicate stating that all job release dates in `I` are nonnegative. -/
def Input.IsNonneg (I : Input) : Prop := ∀ r ∈ I.jobs, 0 ≤ r

theorem Input.isNonneg_iff (I : Input) : I.IsNonneg ↔ ∀ r ∈ I.jobs, 0 ≤ r := Iff.rfl
theorem Input.isNonneg_iff_zero_le_minReleaseDate (I : Input) :
    I.IsNonneg ↔ 0 ≤ I.minReleaseDate := I.le_minReleaseDate_iff.symm

/-- View a distinct-release-date input `I` as a `UnitInstance` indexed by `I.jobs`. -/
def Input.toUnitInstance (I : Input) : UnitInstance I.jobs where releaseDate r := (r : ℤ)

@[simp] theorem Input.toUnitInstance_releaseDate (I : Input) (r : I.jobs) :
    I.toUnitInstance.releaseDate r = (r : ℤ) := rfl

/-- Dense input `D_I = [minReleaseDate, maxReleaseDate] ∩ ℤ` on the release-date span of `I`. -/
def Input.denseInput (I : Input) : Input where
  jobs := Finset.Icc I.minReleaseDate I.maxReleaseDate
  nonempty := ⟨I.minReleaseDate, Finset.mem_Icc.mpr ⟨le_rfl, I.minReleaseDate_le_maxReleaseDate⟩⟩

theorem Input.denseInput_jobs (I : Input) :
    I.denseInput.jobs = Finset.Icc I.minReleaseDate I.maxReleaseDate := rfl
@[simp] theorem Input.mem_denseInput_iff (I : Input) {r : ℤ} :
    r ∈ I.denseInput.jobs ↔ I.minReleaseDate ≤ r ∧ r ≤ I.maxReleaseDate := Finset.mem_Icc
theorem Input.subset_denseInput (I : Input) : I.jobs ⊆ I.denseInput.jobs := fun _ hr ↦
  I.mem_denseInput_iff.mpr ⟨I.minReleaseDate_le hr, I.le_maxReleaseDate hr⟩
theorem Input.minReleaseDate_denseInput (I : Input) :
    I.denseInput.minReleaseDate = I.minReleaseDate :=
  le_antisymm (I.denseInput.minReleaseDate_le (I.subset_denseInput I.minReleaseDate_mem))
    (I.denseInput.le_minReleaseDate_iff.mpr fun _ hr ↦ (I.mem_denseInput_iff.mp hr).1)
theorem Input.maxReleaseDate_denseInput (I : Input) :
    I.denseInput.maxReleaseDate = I.maxReleaseDate :=
  le_antisymm (I.denseInput.maxReleaseDate_le_iff.mpr fun _ hr ↦ (I.mem_denseInput_iff.mp hr).2)
    (I.denseInput.le_maxReleaseDate (I.subset_denseInput I.maxReleaseDate_mem))
theorem Input.numJobs_denseInput (I : Input) :
    I.denseInput.numJobs = (I.maxReleaseDate + 1 - I.minReleaseDate).toNat := by
  rw [Input.numJobs_def, Input.denseInput_jobs, Int.card_Icc]
theorem Input.releaseDate_denseInput (I : Input) (i : Fin I.denseInput.numJobs) :
    I.denseInput.releaseDate i = I.minReleaseDate + (i : ℤ) := by
  let n := (I.maxReleaseDate + 1 - I.minReleaseDate).toNat
  have hn : (n : ℤ) = I.maxReleaseDate + 1 - I.minReleaseDate :=
    Int.toNat_of_nonneg (by linarith [I.minReleaseDate_le_maxReleaseDate])
  have hf_img : Finset.univ.image (fun k : Fin n ↦ I.minReleaseDate + (k : ℤ)) =
      I.denseInput.jobs := by
    ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_denseInput_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have hk' : (k : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr k.2; omega
    · have hto : ((r - I.minReleaseDate).toNat : ℤ) = r - I.minReleaseDate :=
        Int.toNat_of_nonneg (by omega)
      refine ⟨⟨(r - I.minReleaseDate).toNat, Int.ofNat_lt.mp (by omega)⟩, ?_⟩
      change I.minReleaseDate + ((r - I.minReleaseDate).toNat : ℤ) = r; omega
  exact (I.denseInput.releaseDate_eq_of_strictMono
    (fun _ _ hab ↦ Int.add_lt_add_left (Int.ofNat_lt.mpr hab) _) hf_img).2 i

/-- Schedule and nonempty replenishment set in the distinct-release-date problem. -/
@[ext]
structure Solution where
  /-- Starting time assigned to each release date `r`. -/
  startTime : ℤ → ℤ
  /-- Finite set of replenishment times. -/
  replenishments : Finset ℤ
  /-- Nonemptiness of the replenishment set. -/
  replenishments_nonempty : replenishments.Nonempty

/-- Feasibility of `sol` for `I`: each `r ∈ I.jobs` has a replenishment in `[r, sol.startTime r]`,
and distinct jobs do not overlap. -/
def Solution.IsFeasible (sol : Solution) (I : Input) : Prop :=
  (∀ r ∈ I.jobs, ∃ τ ∈ sol.replenishments, r ≤ τ ∧ τ ≤ sol.startTime r) ∧
    ∀ r₁ ∈ I.jobs, ∀ r₂ ∈ I.jobs, r₁ ≠ r₂ →
      sol.startTime r₁ + 1 ≤ sol.startTime r₂ ∨ sol.startTime r₂ + 1 ≤ sol.startTime r₁

theorem Solution.isFeasible_iff (sol : Solution) (I : Input) :
    sol.IsFeasible I ↔
      (∀ r ∈ I.jobs, ∃ τ ∈ sol.replenishments, r ≤ τ ∧ τ ≤ sol.startTime r) ∧
        ∀ r₁ ∈ I.jobs, ∀ r₂ ∈ I.jobs, r₁ ≠ r₂ →
          sol.startTime r₁ + 1 ≤ sol.startTime r₂ ∨ sol.startTime r₂ + 1 ≤ sol.startTime r₁ :=
  Iff.rfl
theorem Solution.non_overlapping_iff_injOn (sol : Solution) (I : Input) :
    (∀ r₁ ∈ I.jobs, ∀ r₂ ∈ I.jobs, r₁ ≠ r₂ →
        sol.startTime r₁ + 1 ≤ sol.startTime r₂ ∨ sol.startTime r₂ + 1 ≤ sol.startTime r₁) ↔
      Set.InjOn sol.startTime (I.jobs : Set ℤ) := by
  refine ⟨fun h r₁ hr₁ r₂ hr₂ heq ↦ by_contra fun hne ↦ ?_, fun hinj r₁ hr₁ r₂ hr₂ hne ↦ ?_⟩
  · rcases h r₁ hr₁ r₂ hr₂ hne with h1 | h2 <;> omega
  · have hneq : sol.startTime r₁ ≠ sol.startTime r₂ := fun heq ↦ hne (hinj hr₁ hr₂ heq); omega
theorem Solution.isFeasible_iff_injOn (sol : Solution) (I : Input) :
    sol.IsFeasible I ↔
      (∀ r ∈ I.jobs, ∃ τ ∈ sol.replenishments, r ≤ τ ∧ τ ≤ sol.startTime r) ∧
        Set.InjOn sol.startTime (I.jobs : Set ℤ) := by
  rw [Solution.isFeasible_iff, Solution.non_overlapping_iff_injOn]
theorem Solution.IsFeasible.subset {sol : Solution} {I I' : Input}
    (h : sol.IsFeasible I) (hsub : I'.jobs ⊆ I.jobs) : sol.IsFeasible I' := by
  rw [Solution.isFeasible_iff] at h ⊢
  exact ⟨fun r hr ↦ h.1 r (hsub hr), fun r₁ hr₁ r₂ hr₂ hne ↦ h.2 r₁ (hsub hr₁) r₂ (hsub hr₂) hne⟩
theorem Solution.IsFeasible.congr {sol₁ sol₂ : Solution} {I : Input} (h : sol₁.IsFeasible I)
    (hrep : sol₁.replenishments = sol₂.replenishments)
    (hst : ∀ r ∈ I.jobs, sol₁.startTime r = sol₂.startTime r) : sol₂.IsFeasible I := by
  rw [Solution.isFeasible_iff] at h ⊢
  refine ⟨fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ hne ↦ ?_⟩
  · obtain ⟨τ, hτ, h1, h2⟩ := h.1 r hr; exact ⟨τ, hrep ▸ hτ, h1, hst r hr ▸ h2⟩
  · rw [← hst r₁ hr₁, ← hst r₂ hr₂]; exact h.2 r₁ hr₁ r₂ hr₂ hne
theorem Solution.isFeasible_congr {sol₁ sol₂ : Solution} {I : Input}
    (hrep : sol₁.replenishments = sol₂.replenishments)
    (hst : ∀ r ∈ I.jobs, sol₁.startTime r = sol₂.startTime r) :
    sol₁.IsFeasible I ↔ sol₂.IsFeasible I :=
  ⟨fun h ↦ h.congr hrep hst, fun h ↦ h.congr hrep.symm fun r hr ↦ (hst r hr).symm⟩
theorem Solution.IsFeasible.le_startTime {sol : Solution} {I : Input}
    (h : sol.IsFeasible I) {r : ℤ} (hr : r ∈ I.jobs) : r ≤ sol.startTime r := by
  obtain ⟨_, -, h1, h2⟩ := (Solution.isFeasible_iff sol I).mp h |>.1 r hr; exact le_trans h1 h2

/-- Completion time `C_r = S_r + 1` of the job released at `r`. -/
def Solution.completionTime (sol : Solution) (r : ℤ) : ℤ := sol.startTime r + 1

@[simp, grind =] theorem Solution.completionTime_def (sol : Solution) (r : ℤ) :
    sol.completionTime r = sol.startTime r + 1 := rfl

/-- Flow time `F_r = C_r - r` of the job released at `r`. -/
def Solution.flowTime (sol : Solution) (r : ℤ) : ℤ := sol.completionTime r - r

theorem Solution.flowTime_def (sol : Solution) (r : ℤ) :
    sol.flowTime r = sol.completionTime r - r := rfl
theorem Solution.flowTime_eq (sol : Solution) (r : ℤ) :
    sol.flowTime r = sol.startTime r + 1 - r := rfl
theorem Solution.one_le_flowTime_of_isFeasible {sol : Solution} {I : Input}
    (h : sol.IsFeasible I) {r : ℤ} (hr : r ∈ I.jobs) : 1 ≤ sol.flowTime r := by
  have hle := Solution.IsFeasible.le_startTime h hr; rw [Solution.flowTime_eq]; linarith

/-- Maximum flow time `F_max = max_{r ∈ I} F_r` of `sol` on `I`. -/
def Solution.maxFlowTime (sol : Solution) (I : Input) : ℤ := I.jobs.sup' I.nonempty sol.flowTime

theorem Solution.maxFlowTime_def (sol : Solution) (I : Input) :
    sol.maxFlowTime I = I.jobs.sup' I.nonempty sol.flowTime := rfl
theorem Solution.flowTime_le_maxFlowTime (sol : Solution) {I : Input} {r : ℤ} (hr : r ∈ I.jobs) :
    sol.flowTime r ≤ sol.maxFlowTime I := Finset.le_sup' sol.flowTime hr
theorem Solution.exists_mem_flowTime_eq_maxFlowTime (sol : Solution) (I : Input) :
    ∃ r ∈ I.jobs, sol.flowTime r = sol.maxFlowTime I := by
  obtain ⟨r, hr, hmax⟩ := Finset.exists_mem_eq_sup' I.nonempty sol.flowTime
  exact ⟨r, hr, hmax.symm⟩
theorem Solution.maxFlowTime_le_iff (sol : Solution) (I : Input) {M : ℤ} :
    sol.maxFlowTime I ≤ M ↔ ∀ r ∈ I.jobs, sol.flowTime r ≤ M :=
  ⟨fun h _ hr ↦ le_trans (sol.flowTime_le_maxFlowTime hr) h,
   fun h ↦ Finset.sup'_le I.nonempty sol.flowTime h⟩
theorem Solution.one_le_maxFlowTime {sol : Solution} {I : Input} (h : sol.IsFeasible I) :
    1 ≤ sol.maxFlowTime I := by
  obtain ⟨r, hr⟩ := I.nonempty
  exact le_trans (Solution.one_le_flowTime_of_isFeasible h hr) (sol.flowTime_le_maxFlowTime hr)
theorem Solution.maxFlowTime_mono_subset (sol : Solution) {I I' : Input}
    (hsub : I'.jobs ⊆ I.jobs) : sol.maxFlowTime I' ≤ sol.maxFlowTime I :=
  (sol.maxFlowTime_le_iff I').mpr fun _ hr ↦ sol.flowTime_le_maxFlowTime (hsub hr)
theorem Solution.maxFlowTime_congr {sol₁ sol₂ : Solution} {I : Input}
    (hst : ∀ r ∈ I.jobs, sol₁.startTime r = sol₂.startTime r) :
    sol₁.maxFlowTime I = sol₂.maxFlowTime I := by
  apply le_antisymm <;> rw [Solution.maxFlowTime_le_iff] <;> intro r hr
  · exact (show sol₁.flowTime r = sol₂.flowTime r by simp [Solution.flowTime_eq, hst r hr]) ▸
      sol₂.flowTime_le_maxFlowTime hr
  · exact (show sol₂.flowTime r = sol₁.flowTime r by simp [Solution.flowTime_eq, hst r hr]) ▸
      sol₁.flowTime_le_maxFlowTime hr

/-- Number of replenishments `q = |Q|` in a solution. -/
def Solution.numReplenishments (sol : Solution) : ℕ := sol.replenishments.card

@[simp] theorem Solution.numReplenishments_def (sol : Solution) :
    sol.numReplenishments = sol.replenishments.card := rfl
theorem Solution.numReplenishments_pos (sol : Solution) : 0 < sol.numReplenishments :=
  Finset.card_pos.mpr sol.replenishments_nonempty
theorem Solution.one_le_numReplenishments (sol : Solution) : 1 ≤ sol.numReplenishments :=
  sol.numReplenishments_pos

/-- Replenishment cost `c_Q = K * q` of a solution. -/
def Solution.replenishmentCost (sol : Solution) (K : ℤ) : ℤ := K * (sol.numReplenishments : ℤ)

theorem Solution.replenishmentCost_def (sol : Solution) (K : ℤ) :
    sol.replenishmentCost K = K * (sol.numReplenishments : ℤ) := rfl

/-- Total cost `cost(S, Q) = c_Q + F_max` of `sol` on `I` for replenishment cost `K`. -/
def Solution.cost (sol : Solution) (I : Input) (K : ℤ) : ℤ :=
  sol.replenishmentCost K + sol.maxFlowTime I

theorem Solution.cost_def (sol : Solution) (I : Input) (K : ℤ) :
    sol.cost I K = sol.replenishmentCost K + sol.maxFlowTime I := rfl
theorem Solution.cost_eq (sol : Solution) (I : Input) (K : ℤ) :
    sol.cost I K = K * (sol.numReplenishments : ℤ) + sol.maxFlowTime I := rfl
theorem Solution.cost_mono_subset (sol : Solution) {I I' : Input}
    (hsub : I'.jobs ⊆ I.jobs) (K : ℤ) : sol.cost I' K ≤ sol.cost I K := by
  rw [Solution.cost_def, Solution.cost_def]; linarith [sol.maxFlowTime_mono_subset hsub]
theorem Solution.cost_congr {sol₁ sol₂ : Solution} {I : Input} (K : ℤ)
    (hrep : sol₁.replenishments = sol₂.replenishments)
    (hst : ∀ r ∈ I.jobs, sol₁.startTime r = sol₂.startTime r) :
    sol₁.cost I K = sol₂.cost I K := by
  rw [Solution.cost_eq, Solution.cost_eq, Solution.numReplenishments_def,
    Solution.numReplenishments_def, hrep, Solution.maxFlowTime_congr hst]
theorem Solution.add_one_le_cost_of_isFeasible {sol : Solution} {I : Input}
    {K : ℤ} (hK : 1 ≤ K) (hsol : sol.IsFeasible I) : K + 1 ≤ sol.cost I K := by
  rw [Solution.cost_eq]
  have hq : (1 : ℤ) ≤ sol.numReplenishments := Int.ofNat_le.mpr sol.one_le_numReplenishments
  have hkq : K ≤ K * (sol.numReplenishments : ℤ) := by nlinarith
  linarith [Solution.one_le_maxFlowTime hsol]

/-- `sol` is optimal for `(I, K)` if it is feasible for `I` and minimizes `cost`. -/
def Solution.IsOptimal (sol : Solution) (I : Input) (K : ℤ) : Prop :=
  sol.IsFeasible I ∧ ∀ sol' : Solution, sol'.IsFeasible I → sol.cost I K ≤ sol'.cost I K

theorem Solution.isOptimal_iff (sol : Solution) (I : Input) (K : ℤ) :
    sol.IsOptimal I K ↔
      sol.IsFeasible I ∧ ∀ sol' : Solution, sol'.IsFeasible I → sol.cost I K ≤ sol'.cost I K :=
  Iff.rfl

/-- Earliest replenishment time in `Q` at or after `r` (defaulting to `r` if none exists). -/
def nextReplenishment (Q : Finset ℤ) (r : ℤ) : ℤ :=
  if h : (Q.filter (r ≤ ·)).Nonempty then (Q.filter (r ≤ ·)).min' h else r

theorem nextReplenishment_def (Q : Finset ℤ) (r : ℤ) :
    nextReplenishment Q r =
      if h : (Q.filter (r ≤ ·)).Nonempty then (Q.filter (r ≤ ·)).min' h else r := rfl
theorem nextReplenishment_eq_min' {Q : Finset ℤ} {r : ℤ} (h : (Q.filter (r ≤ ·)).Nonempty) :
    nextReplenishment Q r = (Q.filter (r ≤ ·)).min' h := dite_eq_left h
theorem nextReplenishment_mem {Q : Finset ℤ} {r : ℤ} (h : ∃ τ ∈ Q, r ≤ τ) :
    nextReplenishment Q r ∈ Q := by
  obtain ⟨τ, hτ, hrτ⟩ := h
  have hne : (Q.filter (r ≤ ·)).Nonempty := ⟨τ, Finset.mem_filter.mpr ⟨hτ, hrτ⟩⟩
  rw [nextReplenishment_eq_min' hne]
  exact (Finset.mem_filter.mp ((Q.filter (r ≤ ·)).min'_mem hne)).1
theorem le_nextReplenishment (Q : Finset ℤ) (r : ℤ) : r ≤ nextReplenishment Q r := by
  by_cases hne : (Q.filter (r ≤ ·)).Nonempty
  · rw [nextReplenishment_eq_min' hne]
    exact (Finset.mem_filter.mp ((Q.filter (r ≤ ·)).min'_mem hne)).2
  · simp [nextReplenishment, hne]
theorem nextReplenishment_le {Q : Finset ℤ} {r τ : ℤ} (hτ : τ ∈ Q) (hrτ : r ≤ τ) :
    nextReplenishment Q r ≤ τ := by
  have hmem := Finset.mem_filter.mpr ⟨hτ, hrτ⟩
  rw [nextReplenishment_eq_min' ⟨τ, hmem⟩]; exact (Q.filter (r ≤ ·)).min'_le τ hmem
theorem nextReplenishment_mono (Q : Finset ℤ) {r₁ r₂ : ℤ} (hr : r₁ ≤ r₂)
    (h₂ : ∃ τ ∈ Q, r₂ ≤ τ) : nextReplenishment Q r₁ ≤ nextReplenishment Q r₂ :=
  nextReplenishment_le (nextReplenishment_mem h₂) (le_trans hr (le_nextReplenishment Q r₂))

/-- Canonical greedy schedule associated with replenishment set `Q`: schedules the jobs of `I`
in increasing release-date order as early as possible after the machine becomes idle and after
their earliest subsequent replenishment in `Q`. -/
def greedySchedule (I : Input) (Q : Finset ℤ) (hne : Q.Nonempty) : Solution where
  startTime r :=
    if hr : r ∈ I.jobs then
      Nat.rec (nextReplenishment Q (I.releaseDate ⟨0, I.numJobs_pos⟩))
        (fun k prev ↦ if hk : k + 1 < I.numJobs then
          max (prev + 1) (nextReplenishment Q (I.releaseDate ⟨k + 1, hk⟩)) else prev + 1)
        ((I.jobs.orderIsoOfFin rfl).symm ⟨r, hr⟩).1
    else r
  replenishments := Q
  replenishments_nonempty := hne

@[simp] theorem greedySchedule_replenishments (I : Input) (Q : Finset ℤ) (hne : Q.Nonempty) :
    (greedySchedule I Q hne).replenishments = Q := rfl
private lemma greedySchedule_startTime_releaseDate (I : Input) (Q : Finset ℤ) (hne : Q.Nonempty)
    (i : Fin I.numJobs) :
    (greedySchedule I Q hne).startTime (I.releaseDate i) =
      Nat.rec (nextReplenishment Q (I.releaseDate ⟨0, I.numJobs_pos⟩))
        (fun k prev ↦ if hk : k + 1 < I.numJobs then
          max (prev + 1) (nextReplenishment Q (I.releaseDate ⟨k + 1, hk⟩)) else prev + 1) i.1 := by
  have hmem := I.releaseDate_mem i
  have hiso : (I.jobs.orderIsoOfFin rfl).symm ⟨I.releaseDate i, hmem⟩ = i := by
    rw [show (⟨I.releaseDate i, hmem⟩ : I.jobs) = I.jobs.orderIsoOfFin rfl i from Subtype.ext rfl]
    exact (I.jobs.orderIsoOfFin rfl).symm_apply_apply i
  dsimp [greedySchedule]; rw [dite_eq_left hmem, hiso]
theorem greedySchedule_startTime_zero (I : Input) (Q : Finset ℤ) (hne : Q.Nonempty) :
    (greedySchedule I Q hne).startTime (I.releaseDate ⟨0, I.numJobs_pos⟩) =
      nextReplenishment Q (I.releaseDate ⟨0, I.numJobs_pos⟩) := by
  rw [greedySchedule_startTime_releaseDate]; rfl
theorem greedySchedule_startTime_succ (I : Input) (Q : Finset ℤ) (hne : Q.Nonempty)
    (k : ℕ) (hk : k + 1 < I.numJobs) :
    (greedySchedule I Q hne).startTime (I.releaseDate ⟨k + 1, hk⟩) =
      max ((greedySchedule I Q hne).startTime (I.releaseDate ⟨k, Nat.lt_of_succ_lt hk⟩) + 1)
        (nextReplenishment Q (I.releaseDate ⟨k + 1, hk⟩)) := by
  rw [greedySchedule_startTime_releaseDate, greedySchedule_startTime_releaseDate]
  exact dite_eq_left hk
theorem nextReplenishment_le_greedySchedule_startTime (I : Input) (Q : Finset ℤ)
    (hne : Q.Nonempty) (i : Fin I.numJobs) :
    nextReplenishment Q (I.releaseDate i) ≤
      (greedySchedule I Q hne).startTime (I.releaseDate i) := by
  rcases i with ⟨k, hk⟩
  cases k with
  | zero => rw [greedySchedule_startTime_zero]
  | succ k => rw [greedySchedule_startTime_succ I Q hne k hk]; exact le_max_right _ _
theorem greedySchedule_startTime_add_one_le (I : Input) (Q : Finset ℤ) (hne : Q.Nonempty)
    (k : ℕ) (hk : k + 1 < I.numJobs) :
    (greedySchedule I Q hne).startTime (I.releaseDate ⟨k, Nat.lt_of_succ_lt hk⟩) + 1 ≤
      (greedySchedule I Q hne).startTime (I.releaseDate ⟨k + 1, hk⟩) := by
  rw [greedySchedule_startTime_succ I Q hne k hk]; exact le_max_left _ _
theorem strictMono_greedySchedule_startTime (I : Input) (Q : Finset ℤ) (hne : Q.Nonempty) :
    StrictMono (fun i : Fin I.numJobs ↦ (greedySchedule I Q hne).startTime (I.releaseDate i)) := by
  have haux : ∀ n m : ℕ, ∀ (hm : m < I.numJobs) (hn : n < I.numJobs), m < n →
      (greedySchedule I Q hne).startTime (I.releaseDate ⟨m, hm⟩) <
        (greedySchedule I Q hne).startTime (I.releaseDate ⟨n, hn⟩) := by
    intro n; induction n with
    | zero => intro m _ _ hlt; omega
    | succ n ih =>
      intro m hm hn hlt
      have hstep := greedySchedule_startTime_add_one_le I Q hne n hn
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hmn | rfl
      · exact lt_trans (ih m hm (Nat.lt_of_succ_lt hn) hmn) (by omega)
      · omega
  intro i j hij; exact haux j.1 i.1 i.2 j.2 (Fin.lt_def.mp hij)
theorem strictMonoOn_greedySchedule_startTime (I : Input) (Q : Finset ℤ) (hne : Q.Nonempty) :
    StrictMonoOn (greedySchedule I Q hne).startTime (I.jobs : Set ℤ) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  obtain ⟨i, rfl⟩ := I.exists_releaseDate_eq hr₁
  obtain ⟨j, rfl⟩ := I.exists_releaseDate_eq hr₂
  exact strictMono_greedySchedule_startTime I Q hne (I.releaseDate_lt_releaseDate_iff.mp hlt)

/-- `greedySchedule I Q hne` is feasible whenever every job has a replenishment at or after its
release date. -/
theorem greedySchedule_isFeasible (I : Input) (Q : Finset ℤ) (hne : Q.Nonempty)
    (hcov : ∀ r ∈ I.jobs, ∃ τ ∈ Q, r ≤ τ) : (greedySchedule I Q hne).IsFeasible I := by
  rw [Solution.isFeasible_iff_injOn]
  refine ⟨fun r hr ↦ ?_, (strictMonoOn_greedySchedule_startTime I Q hne).injOn⟩
  obtain ⟨i, rfl⟩ := I.exists_releaseDate_eq hr
  exact ⟨nextReplenishment Q (I.releaseDate i),
    by simpa only [greedySchedule_replenishments] using nextReplenishment_mem (hcov _ hr),
    le_nextReplenishment Q (I.releaseDate i),
    nextReplenishment_le_greedySchedule_startTime I Q hne i⟩

theorem greedySchedule_isFeasible_of_maxReleaseDate_le (I : Input) (Q : Finset ℤ)
    (hne : Q.Nonempty) (hcov : ∃ τ ∈ Q, I.maxReleaseDate ≤ τ) :
    (greedySchedule I Q hne).IsFeasible I := by
  obtain ⟨τ, hτ, hle⟩ := hcov
  exact greedySchedule_isFeasible I Q hne fun r hr ↦ ⟨τ, hτ, le_trans (I.le_maxReleaseDate hr) hle⟩

/-- Every distinct-release-date input admits a feasible solution. -/
theorem Input.exists_feasible (I : Input) : ∃ sol : Solution, sol.IsFeasible I :=
  ⟨⟨id, I.jobs, I.nonempty⟩, (Solution.isFeasible_iff_injOn ⟨id, I.jobs, I.nonempty⟩ I).mpr
    ⟨fun r hr ↦ ⟨r, hr, le_rfl, le_rfl⟩, fun _ _ _ _ h ↦ h⟩⟩

private lemma inputCostSet_nonempty (I : Input) (K : ℤ) :
    { c : ℤ | ∃ sol : Solution, sol.IsFeasible I ∧ sol.cost I K = c }.Nonempty := by
  obtain ⟨sol, hsol⟩ := I.exists_feasible; exact ⟨sol.cost I K, sol, hsol, rfl⟩
private lemma inputCostSet_bddBelow (I : Input) {K : ℤ} (hK : 1 ≤ K) :
    BddBelow { c : ℤ | ∃ sol : Solution, sol.IsFeasible I ∧ sol.cost I K = c } :=
  ⟨K + 1, by rintro _ ⟨sol, hsol, rfl⟩; exact Solution.add_one_le_cost_of_isFeasible hK hsol⟩

/-- Offline optimal cost `OPT(I)` of input `I` under replenishment cost `K`. -/
noncomputable def Input.optCost (I : Input) (K : ℤ) : ℤ :=
  sInf { c : ℤ | ∃ sol : Solution, sol.IsFeasible I ∧ sol.cost I K = c }

theorem Input.optCost_def (I : Input) (K : ℤ) :
    I.optCost K = sInf { c : ℤ | ∃ sol : Solution, sol.IsFeasible I ∧ sol.cost I K = c } := rfl
theorem Input.optCost_le_cost (I : Input) {K : ℤ} (hK : 1 ≤ K) {sol : Solution}
    (hsol : sol.IsFeasible I) : I.optCost K ≤ sol.cost I K :=
  csInf_le (inputCostSet_bddBelow I hK) ⟨sol, hsol, rfl⟩
theorem Input.exists_isOptimal (I : Input) {K : ℤ} (hK : 1 ≤ K) :
    ∃ sol : Solution, sol.IsOptimal I K := by
  obtain ⟨sol, hsol, hcost⟩ :=
    Int.csInf_mem (inputCostSet_nonempty I K) (inputCostSet_bddBelow I hK)
  exact ⟨sol, hsol, fun sol' hsol' ↦ by
    have hopt : I.optCost K = sol.cost I K := hcost.symm
    rw [← hopt]; exact I.optCost_le_cost hK hsol'⟩
theorem Input.isOptimal_iff_cost_eq_optCost (I : Input) {K : ℤ} (hK : 1 ≤ K) {sol : Solution} :
    sol.IsOptimal I K ↔ sol.IsFeasible I ∧ sol.cost I K = I.optCost K := by
  refine ⟨fun ⟨hfeas, hmin⟩ ↦ ⟨hfeas, le_antisymm ?_ (I.optCost_le_cost hK hfeas)⟩,
    fun ⟨hfeas, heq⟩ ↦ ⟨hfeas, fun sol' hsol' ↦ heq ▸ I.optCost_le_cost hK hsol'⟩⟩
  obtain ⟨sol', hsol', hcost'⟩ :=
    Int.csInf_mem (inputCostSet_nonempty I K) (inputCostSet_bddBelow I hK)
  exact le_trans (hmin sol' hsol') (le_of_eq hcost')
theorem Input.le_optCost_iff (I : Input) {K : ℤ} (hK : 1 ≤ K) {c : ℤ} :
    c ≤ I.optCost K ↔ ∀ sol : Solution, sol.IsFeasible I → c ≤ sol.cost I K :=
  ⟨fun hc sol hsol ↦ le_trans hc (I.optCost_le_cost hK hsol),
   fun h ↦ le_csInf (inputCostSet_nonempty I K) (by rintro _ ⟨sol, hsol, rfl⟩; exact h sol hsol)⟩
theorem Input.add_one_le_optCost (I : Input) {K : ℤ} (hK : 1 ≤ K) : K + 1 ≤ I.optCost K :=
  (I.le_optCost_iff hK).mpr fun _ hsol ↦ Solution.add_one_le_cost_of_isFeasible hK hsol

private lemma sup'_univ_coe_eq_sup' (I : Input) (f : ℤ → ℤ) :
    Finset.univ.sup' Finset.univ_nonempty (fun j : I.jobs ↦ f j.1) = I.jobs.sup' I.nonempty f :=
  le_antisymm (Finset.sup'_le _ _ fun j _ ↦ Finset.le_sup' f j.2)
    (Finset.sup'_le _ _ fun r hr ↦
      Finset.le_sup' (fun j : I.jobs ↦ f j.1) (Finset.mem_univ (⟨r, hr⟩ : I.jobs)))

/-- `OPT(I)` in the distinct-release-date formulation equals `OPT(I.toUnitInstance)`. -/
theorem Input.optCost_eq_toUnitInstance_optCost (I : Input) (K : ℤ) :
    I.optCost K = I.toUnitInstance.optCost K := by
  rw [Input.optCost_def, UnitInstance.optCost_def, GeneralInstance.optCost_def]
  congr 1; ext c; constructor
  · rintro ⟨sol, hsol, rfl⟩
    refine ⟨⟨fun j ↦ sol.startTime j.1, sol.replenishments, sol.replenishments_nonempty⟩, ?_, ?_⟩
    · rw [Solution.isFeasible_iff] at hsol; rw [GeneralSolution.isFeasible_iff]
      exact ⟨fun j ↦ hsol.1 j.1 j.2,
        fun j k hjk ↦ by simpa using hsol.2 j.1 j.2 k.1 k.2 (fun h ↦ hjk (Subtype.ext h))⟩
    · rw [GeneralSolution.cost_eq, Solution.cost_eq, GeneralSolution.numReplenishments_def,
        Solution.numReplenishments_def, GeneralSolution.maxFlowTime_def, Solution.maxFlowTime_def]
      congr 1; exact sup'_univ_coe_eq_sup' I sol.flowTime
  · rintro ⟨gsol, hgsol, rfl⟩; classical
    let sol : Solution := ⟨fun r ↦ if hr : r ∈ I.jobs then gsol.startTime ⟨r, hr⟩ else r,
      gsol.replenishments, gsol.replenishments_nonempty⟩
    refine ⟨sol, ?_, ?_⟩
    · rw [GeneralSolution.isFeasible_iff] at hgsol; rw [Solution.isFeasible_iff]
      exact ⟨fun r hr ↦ by
          obtain ⟨τ, hτ, h1, h2⟩ := hgsol.1 ⟨r, hr⟩
          exact ⟨τ, hτ, h1, by simpa [sol, hr] using h2⟩,
        fun r₁ hr₁ r₂ hr₂ hne ↦ by
          simpa [sol, hr₁, hr₂] using
            hgsol.2 ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ (fun h ↦ hne (congrArg Subtype.val h))⟩
    · rw [Solution.cost_eq, GeneralSolution.cost_eq, Solution.numReplenishments_def,
        GeneralSolution.numReplenishments_def, Solution.maxFlowTime_def,
        GeneralSolution.maxFlowTime_def, ← sup'_univ_coe_eq_sup' I sol.flowTime]
      congr 1; apply congrArg (Finset.univ.sup' Finset.univ_nonempty)
      ext j; simp [sol, Solution.flowTime_eq, GeneralSolution.flowTime_eq, j.2]

end MainProblem

/-! ### Special Input Classes and Two-Job Example -/

section SpecialInputs

/-- The `p`-regular input `R_n` on `n` jobs with release dates `0, p, ..., (n - 1)p`. -/
def regularInput (n : ℕ) (p : ℤ) (hn : 1 ≤ n) (_hp : 1 ≤ p) : Input where
  jobs := (Finset.range n).image (fun k : ℕ ↦ (k : ℤ) * p)
  nonempty := ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, by simp⟩⟩

@[simp] theorem regularInput_jobs (n : ℕ) (p : ℤ) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    (regularInput n p hn hp).jobs = (Finset.range n).image (fun k : ℕ ↦ (k : ℤ) * p) := rfl
theorem mem_regularInput_iff (n : ℕ) (p : ℤ) (hn : 1 ≤ n) (hp : 1 ≤ p) {r : ℤ} :
    r ∈ (regularInput n p hn hp).jobs ↔ ∃ k < n, (k : ℤ) * p = r := by simp [regularInput_jobs]
private lemma mul_right_injective_of_pos (p : ℤ) (hp : 1 ≤ p) :
    Function.Injective (fun k : ℕ ↦ (k : ℤ) * p) := fun _ _ hab ↦
  Nat.cast_injective (mul_right_cancel₀ (by omega : p ≠ 0) hab)
theorem numJobs_regularInput (n : ℕ) (p : ℤ) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    (regularInput n p hn hp).numJobs = n := by
  rw [Input.numJobs_def, regularInput_jobs,
    Finset.card_image_of_injective _ (mul_right_injective_of_pos p hp), Finset.card_range]
theorem releaseDate_regularInput (n : ℕ) (p : ℤ) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (i : Fin (regularInput n p hn hp).numJobs) :
    (regularInput n p hn hp).releaseDate i = (i.1 : ℤ) * p := by
  have hf_img : Finset.univ.image (fun k : Fin n ↦ (k.1 : ℤ) * p) =
      (regularInput n p hn hp).jobs := by
    ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_regularInput_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, k.2, hk⟩, fun ⟨k, hkn, hk⟩ ↦ ⟨⟨k, hkn⟩, hk⟩⟩
  exact ((regularInput n p hn hp).releaseDate_eq_of_strictMono
    (fun _ _ hab ↦ mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hab) (by omega)) hf_img).2 i
theorem minReleaseDate_regularInput (n : ℕ) (p : ℤ) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    (regularInput n p hn hp).minReleaseDate = 0 := by
  rw [← (regularInput n p hn hp).releaseDate_zero_eq_min, releaseDate_regularInput]; simp
theorem maxReleaseDate_regularInput (n : ℕ) (p : ℤ) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    (regularInput n p hn hp).maxReleaseDate = ((n : ℤ) - 1) * p := by
  rw [← (regularInput n p hn hp).releaseDate_last_eq_max, releaseDate_regularInput]
  dsimp; rw [numJobs_regularInput, Int.ofNat_sub hn, Nat.cast_one]
theorem isNonneg_regularInput (n : ℕ) (p : ℤ) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    (regularInput n p hn hp).IsNonneg := by
  rw [Input.isNonneg_iff_zero_le_minReleaseDate, minReleaseDate_regularInput]

/-- The `1`-regular input on `n` jobs with release dates `0, 1, ..., n - 1`. -/
def unitRegularInput (n : ℕ) (hn : 1 ≤ n) : Input := regularInput n 1 hn le_rfl

theorem unitRegularInput_def (n : ℕ) (hn : 1 ≤ n) :
    unitRegularInput n hn = regularInput n 1 hn le_rfl := rfl
theorem mem_unitRegularInput_iff (n : ℕ) (hn : 1 ≤ n) {r : ℤ} :
    r ∈ (unitRegularInput n hn).jobs ↔ 0 ≤ r ∧ r < n := by
  rw [unitRegularInput_def, mem_regularInput_iff]
  exact ⟨fun ⟨k, _, hk⟩ ↦ by omega, fun ⟨_, _⟩ ↦ ⟨r.toNat, by omega, by omega⟩⟩
theorem numJobs_unitRegularInput (n : ℕ) (hn : 1 ≤ n) :
    (unitRegularInput n hn).numJobs = n := numJobs_regularInput n 1 hn le_rfl
theorem releaseDate_unitRegularInput (n : ℕ) (hn : 1 ≤ n)
    (i : Fin (unitRegularInput n hn).numJobs) :
    (unitRegularInput n hn).releaseDate i = (i.1 : ℤ) :=
  (releaseDate_regularInput n 1 hn le_rfl i).trans (mul_one _)
theorem minReleaseDate_unitRegularInput (n : ℕ) (hn : 1 ≤ n) :
    (unitRegularInput n hn).minReleaseDate = 0 := minReleaseDate_regularInput n 1 hn le_rfl
theorem maxReleaseDate_unitRegularInput (n : ℕ) (hn : 1 ≤ n) :
    (unitRegularInput n hn).maxReleaseDate = (n : ℤ) - 1 := by
  rw [unitRegularInput_def, maxReleaseDate_regularInput, mul_one]
theorem isNonneg_unitRegularInput (n : ℕ) (hn : 1 ≤ n) :
    (unitRegularInput n hn).IsNonneg := isNonneg_regularInput n 1 hn le_rfl

/-- An input `I` is `p`-bounded if consecutive sorted release dates differ by at most `p`. -/
def Input.IsBounded (I : Input) (p : ℤ) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < I.numJobs),
    I.releaseDate ⟨k + 1, hk⟩ - I.releaseDate ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ p

theorem Input.isBounded_def (I : Input) (p : ℤ) :
    I.IsBounded p ↔ ∀ (k : ℕ) (hk : k + 1 < I.numJobs),
      I.releaseDate ⟨k + 1, hk⟩ - I.releaseDate ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ p := Iff.rfl
theorem Input.isBounded_iff (I : Input) (p : ℤ) :
    I.IsBounded p ↔ ∀ (k : ℕ) (hk : k + 1 < I.numJobs),
      I.releaseDate ⟨k + 1, hk⟩ - I.releaseDate ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ p := Iff.rfl
theorem Input.IsBounded.mono {I : Input} {p q : ℤ} (h : I.IsBounded p) (hpq : p ≤ q) :
    I.IsBounded q := fun k hk ↦ le_trans (h k hk) hpq
theorem Input.releaseDate_sub_le {I : Input} {p : ℤ} (hb : I.IsBounded p)
    {i j : Fin I.numJobs} (hij : i ≤ j) :
    I.releaseDate j - I.releaseDate i ≤ ((j : ℤ) - (i : ℤ)) * p := by
  have haux : ∀ n m : ℕ, ∀ (hm : m < I.numJobs) (hn : n < I.numJobs), m ≤ n →
      I.releaseDate ⟨n, hn⟩ - I.releaseDate ⟨m, hm⟩ ≤ ((n : ℤ) - (m : ℤ)) * p := by
    intro n; induction n with
    | zero => intro m hm hn hle; have h0 : m = 0 := by omega
              subst h0; simp
    | succ n ih =>
      intro m hm hn hle; rcases Nat.lt_or_eq_of_le hle with hlt | rfl
      · have ih' := ih m hm (Nat.lt_of_succ_lt hn) (Nat.lt_succ_iff.mp hlt)
        have hstep := hb n hn
        have hcast : ((n + 1 : ℕ) : ℤ) - (m : ℤ) = (n : ℤ) - (m : ℤ) + 1 := by omega
        linarith [show (((n + 1 : ℕ) : ℤ) - (m : ℤ)) * p = ((n : ℤ) - (m : ℤ)) * p + p by
          rw [hcast, add_one_mul]]
      · simp
  exact haux j.1 i.1 i.2 j.2 (Fin.le_iff_val_le_val.mp hij)
theorem isBounded_regularInput (n : ℕ) (p : ℤ) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    (regularInput n p hn hp).IsBounded p := by
  rw [Input.isBounded_iff]; intro k hk
  rw [releaseDate_regularInput, releaseDate_regularInput, Nat.cast_add, Nat.cast_one, add_one_mul]
  linarith
theorem isBounded_unitRegularInput (n : ℕ) (hn : 1 ≤ n) :
    (unitRegularInput n hn).IsBounded 1 := isBounded_regularInput n 1 hn le_rfl
theorem isBounded_denseInput (I : Input) : I.denseInput.IsBounded 1 := by
  rw [Input.isBounded_iff]; intro k hk
  rw [I.releaseDate_denseInput, I.releaseDate_denseInput]; dsimp; linarith

/-- Associated `p`-regular input `R_I` on `[minReleaseDate, maxReleaseDate]` with release dates
`I.minReleaseDate + k * p ≤ I.maxReleaseDate`. -/
def Input.associatedRegularInput (I : Input) (p : ℤ) (_hp : 1 ≤ p) : Input where
  jobs := (Finset.range ((I.maxReleaseDate - I.minReleaseDate).toNat / p.toNat + 1)).image
    (fun k : ℕ ↦ I.minReleaseDate + (k : ℤ) * p)
  nonempty := ⟨I.minReleaseDate,
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩⟩

theorem Input.associatedRegularInput_jobs (I : Input) (p : ℤ) (hp : 1 ≤ p) :
    (I.associatedRegularInput p hp).jobs =
      (Finset.range ((I.maxReleaseDate - I.minReleaseDate).toNat / p.toNat + 1)).image
        (fun k : ℕ ↦ I.minReleaseDate + (k : ℤ) * p) := rfl
theorem Input.mem_associatedRegularInput_iff (I : Input) (p : ℤ) (hp : 1 ≤ p) {r : ℤ} :
    r ∈ (I.associatedRegularInput p hp).jobs ↔
      ∃ k : ℕ, I.minReleaseDate + (k : ℤ) * p ≤ I.maxReleaseDate ∧
        I.minReleaseDate + (k : ℤ) * p = r := by
  rw [Input.associatedRegularInput_jobs, Finset.mem_image]
  have hd : ((I.maxReleaseDate - I.minReleaseDate).toNat : ℤ) =
      I.maxReleaseDate - I.minReleaseDate :=
    Int.toNat_of_nonneg (sub_nonneg.mpr I.minReleaseDate_le_maxReleaseDate)
  have hq : (p.toNat : ℤ) = p := Int.toNat_of_nonneg (by omega)
  have hq_pos : 0 < p.toNat := by omega
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hq_pos] at hk
    have hk' := Int.ofNat_le.mpr hk; rw [Nat.cast_mul, hq, hd] at hk'
    exact ⟨k, by linarith, rfl⟩
  · rintro ⟨k, hle, rfl⟩
    refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hq_pos).mpr ?_)),
      rfl⟩
    rw [← Int.ofNat_le, Nat.cast_mul, hq, hd]; linarith
theorem Input.numJobs_associatedRegularInput (I : Input) (p : ℤ) (hp : 1 ≤ p) :
    (I.associatedRegularInput p hp).numJobs =
      (I.maxReleaseDate - I.minReleaseDate).toNat / p.toNat + 1 := by
  have hinj : Function.Injective (fun k : ℕ ↦ I.minReleaseDate + (k : ℤ) * p) :=
    fun _ _ hab ↦ mul_right_injective_of_pos p hp (add_left_cancel hab)
  rw [Input.numJobs_def, Input.associatedRegularInput_jobs,
    Finset.card_image_of_injective _ hinj, Finset.card_range]
theorem Input.releaseDate_associatedRegularInput (I : Input) (p : ℤ) (hp : 1 ≤ p)
    (i : Fin (I.associatedRegularInput p hp).numJobs) :
    (I.associatedRegularInput p hp).releaseDate i = I.minReleaseDate + (i.1 : ℤ) * p := by
  let m := (I.maxReleaseDate - I.minReleaseDate).toNat / p.toNat + 1
  have hf_img : Finset.univ.image (fun k : Fin m ↦ I.minReleaseDate + (k.1 : ℤ) * p) =
      (I.associatedRegularInput p hp).jobs := by
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Input.associatedRegularInput_jobs]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, Finset.mem_range.mpr k.2, hk⟩,
      fun ⟨k, hk, h⟩ ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, h⟩⟩
  exact ((I.associatedRegularInput p hp).releaseDate_eq_of_strictMono
    (fun _ _ hab ↦ Int.add_lt_add_left
      (mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hab) (by omega : 0 < p)) _) hf_img).2 i
theorem Input.minReleaseDate_associatedRegularInput (I : Input) (p : ℤ) (hp : 1 ≤ p) :
    (I.associatedRegularInput p hp).minReleaseDate = I.minReleaseDate := by
  rw [← (I.associatedRegularInput p hp).releaseDate_zero_eq_min,
    I.releaseDate_associatedRegularInput]; simp
theorem Input.maxReleaseDate_associatedRegularInput_le (I : Input) (p : ℤ) (hp : 1 ≤ p) :
    (I.associatedRegularInput p hp).maxReleaseDate ≤ I.maxReleaseDate := by
  rw [(I.associatedRegularInput p hp).maxReleaseDate_le_iff]
  intro r hr; obtain ⟨k, hle, rfl⟩ := (I.mem_associatedRegularInput_iff p hp).mp hr; exact hle
theorem Input.isBounded_associatedRegularInput (I : Input) (p : ℤ) (hp : 1 ≤ p) :
    (I.associatedRegularInput p hp).IsBounded p := by
  rw [Input.isBounded_iff]; intro k hk
  rw [I.releaseDate_associatedRegularInput, I.releaseDate_associatedRegularInput,
    Nat.cast_add, Nat.cast_one, add_one_mul]; linarith
theorem Input.isNonneg_associatedRegularInput (I : Input) {p : ℤ} (hp : 1 ≤ p)
    (h : I.IsNonneg) : (I.associatedRegularInput p hp).IsNonneg := by
  rw [Input.isNonneg_iff_zero_le_minReleaseDate, I.minReleaseDate_associatedRegularInput]
  exact (I.isNonneg_iff_zero_le_minReleaseDate).mp h

/-- An input `I` is `K`-sparse if `r_{k+2} - r_{k+1} ≥ K(k + 1)` (`r_{j+1} - r_j ≥ K j` in
1-based indexing) for every consecutive pair of sorted release dates. -/
def Input.IsSparse (I : Input) (K : ℤ) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < I.numJobs),
    K * ((k : ℤ) + 1) ≤ I.releaseDate ⟨k + 1, hk⟩ - I.releaseDate ⟨k, Nat.lt_of_succ_lt hk⟩

theorem Input.isSparse_iff (I : Input) (K : ℤ) :
    I.IsSparse K ↔ ∀ (k : ℕ) (hk : k + 1 < I.numJobs),
      K * ((k : ℤ) + 1) ≤ I.releaseDate ⟨k + 1, hk⟩ - I.releaseDate ⟨k, Nat.lt_of_succ_lt hk⟩ :=
  Iff.rfl

/-- Two-job input `{0, t}` for `t ≥ 1`. -/
def twoJobInput (t : ℤ) (_ht : 1 ≤ t) : Input where
  jobs := {0, t}
  nonempty := Finset.insert_nonempty 0 {t}

@[simp] theorem twoJobInput_jobs (t : ℤ) (ht : 1 ≤ t) : (twoJobInput t ht).jobs = {0, t} := rfl
theorem mem_twoJobInput_iff (t : ℤ) (ht : 1 ≤ t) {r : ℤ} :
    r ∈ (twoJobInput t ht).jobs ↔ r = 0 ∨ r = t := by simp [twoJobInput_jobs]
theorem numJobs_twoJobInput (t : ℤ) (ht : 1 ≤ t) : (twoJobInput t ht).numJobs = 2 := by
  rw [Input.numJobs_def, twoJobInput_jobs, Finset.card_pair (by omega)]
theorem minReleaseDate_twoJobInput (t : ℤ) (ht : 1 ≤ t) :
    (twoJobInput t ht).minReleaseDate = 0 :=
  le_antisymm ((twoJobInput t ht).minReleaseDate_le ((mem_twoJobInput_iff t ht).mpr (Or.inl rfl)))
    ((twoJobInput t ht).le_minReleaseDate_iff.mpr fun r hr ↦ by
      rcases (mem_twoJobInput_iff t ht).mp hr with rfl | rfl <;> omega)
theorem maxReleaseDate_twoJobInput (t : ℤ) (ht : 1 ≤ t) :
    (twoJobInput t ht).maxReleaseDate = t :=
  le_antisymm ((twoJobInput t ht).maxReleaseDate_le_iff.mpr fun r hr ↦ by
      rcases (mem_twoJobInput_iff t ht).mp hr with rfl | rfl <;> omega)
    ((twoJobInput t ht).le_maxReleaseDate ((mem_twoJobInput_iff t ht).mpr (Or.inr rfl)))
theorem releaseDate_twoJobInput_zero (t : ℤ) (ht : 1 ≤ t) :
    (twoJobInput t ht).releaseDate ⟨0, (twoJobInput t ht).numJobs_pos⟩ = 0 := by
  rw [(twoJobInput t ht).releaseDate_zero_eq_min, minReleaseDate_twoJobInput]
theorem releaseDate_twoJobInput_one (t : ℤ) (ht : 1 ≤ t) :
    (twoJobInput t ht).releaseDate
      ⟨1, by rw [numJobs_twoJobInput]; exact Nat.one_lt_two⟩ = t := by
  have hlt : (twoJobInput t ht).numJobs - 1 < (twoJobInput t ht).numJobs :=
    Nat.sub_lt (twoJobInput t ht).numJobs_pos Nat.zero_lt_one
  have hlast : (⟨1, by rw [numJobs_twoJobInput]; exact Nat.one_lt_two⟩ :
      Fin (twoJobInput t ht).numJobs) = ⟨(twoJobInput t ht).numJobs - 1, hlt⟩ := by
    apply Fin.ext; change 1 = (twoJobInput t ht).numJobs - 1; rw [numJobs_twoJobInput]
  rw [hlast, (twoJobInput t ht).releaseDate_last_eq_max, maxReleaseDate_twoJobInput]
theorem isNonneg_twoJobInput (t : ℤ) (ht : 1 ≤ t) : (twoJobInput t ht).IsNonneg := by
  rw [Input.isNonneg_iff_zero_le_minReleaseDate, minReleaseDate_twoJobInput]

/-- Exact offline optimal cost `OPT({0, t}) = min(K + t + 1, 2K + 1)` for `{0, t}` (`t ≥ 1`). -/
theorem optCost_twoJobInput {K t : ℤ} (hK : 1 ≤ K) (ht : 1 ≤ t) :
    (twoJobInput t ht).optCost K = min (K + t + 1) (2 * K + 1) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · let sol₁ : Solution := ⟨fun r ↦ if r = 0 then t else t + 1, {t}, Finset.singleton_nonempty t⟩
      have hfeas₁ : sol₁.IsFeasible (twoJobInput t ht) := (Solution.isFeasible_iff _ _).mpr
        ⟨fun r hr ↦ by
            rcases (mem_twoJobInput_iff t ht).mp hr with rfl | hrt
            · exact ⟨t, Finset.mem_singleton_self t, by omega, by simp [sol₁]⟩
            · exact ⟨t, Finset.mem_singleton_self t, by omega,
                by simp [sol₁, hrt, show t ≠ 0 by omega]⟩,
         fun r₁ hr₁ r₂ hr₂ hne ↦ by
           dsimp [sol₁]
           rcases (mem_twoJobInput_iff t ht).mp hr₁ with rfl | h1 <;>
             rcases (mem_twoJobInput_iff t ht).mp hr₂ with rfl | h2
           · exact absurd rfl hne
           · simp [h2, show t ≠ 0 by omega]
           · simp [h1, show t ≠ 0 by omega]
           · exact absurd (h1.trans h2.symm) hne⟩
      have hmax₁ : sol₁.maxFlowTime (twoJobInput t ht) = t + 1 := le_antisymm
        ((sol₁.maxFlowTime_le_iff _).mpr fun r hr ↦ by
          rcases (mem_twoJobInput_iff t ht).mp hr with rfl | hrt
          · simp [sol₁, Solution.flowTime_eq]
          · simp [sol₁, Solution.flowTime_eq, hrt, show t ≠ 0 by omega]; omega)
        (by simpa [sol₁, Solution.flowTime_eq] using
          sol₁.flowTime_le_maxFlowTime ((mem_twoJobInput_iff t ht).mpr (Or.inl rfl)))
      have hcost₁ : sol₁.cost (twoJobInput t ht) K = K + t + 1 := by
        rw [Solution.cost_eq, Solution.numReplenishments_def, Finset.card_singleton, hmax₁]
        norm_num; linarith
      linarith [(twoJobInput t ht).optCost_le_cost hK hfeas₁]
    · let sol₂ : Solution := ⟨id, {0, t}, Finset.insert_nonempty 0 {t}⟩
      have hfeas₂ : sol₂.IsFeasible (twoJobInput t ht) := (Solution.isFeasible_iff_injOn sol₂ _).mpr
        ⟨fun r hr ↦ ⟨r, hr, le_rfl, le_rfl⟩, fun _ _ _ _ h ↦ h⟩
      have hmax₂ : sol₂.maxFlowTime (twoJobInput t ht) = 1 := le_antisymm
        ((sol₂.maxFlowTime_le_iff _).mpr fun _ _ ↦ by simp [sol₂, Solution.flowTime_eq])
        (Solution.one_le_maxFlowTime hfeas₂)
      have hcost₂ : sol₂.cost (twoJobInput t ht) K = 2 * K + 1 := by
        rw [Solution.cost_eq, Solution.numReplenishments_def, Finset.card_pair (by omega), hmax₂]
        norm_num; linarith
      linarith [(twoJobInput t ht).optCost_le_cost hK hfeas₂]
  · rw [(twoJobInput t ht).le_optCost_iff hK]; intro sol hsol; rw [Solution.cost_eq]
    by_cases hq : 2 ≤ sol.numReplenishments
    · have hqZ : (2 : ℤ) ≤ sol.numReplenishments := Int.ofNat_le.mpr hq
      have hf := Solution.one_le_maxFlowTime hsol; exact le_trans (min_le_right _ _) (by nlinarith)
    · have hq1 : sol.replenishments.card = 1 := by
        have := sol.one_le_numReplenishments; rw [← Solution.numReplenishments_def]; omega
      obtain ⟨τ, hrep⟩ := Finset.card_eq_one.mp hq1; rw [Solution.isFeasible_iff] at hsol
      obtain ⟨τ₁, hτ₁, h1t, -⟩ := hsol.1 t ((mem_twoJobInput_iff t ht).mpr (Or.inr rfl))
      obtain ⟨τ₀, hτ₀, -, h0s⟩ := hsol.1 0 ((mem_twoJobInput_iff t ht).mpr (Or.inl rfl))
      rw [hrep, Finset.mem_singleton] at hτ₁ hτ₀; subst τ₁ τ₀
      have hflow0 : t + 1 ≤ sol.flowTime 0 := by rw [Solution.flowTime_eq]; omega
      have hmax := le_trans hflow0
        (sol.flowTime_le_maxFlowTime ((mem_twoJobInput_iff t ht).mpr (Or.inl rfl)))
      have hqZ : (sol.numReplenishments : ℤ) = 1 := by
        rw [Solution.numReplenishments_def, hrep, Finset.card_singleton]; rfl
      rw [hqZ]; exact le_trans (min_le_left _ _) (by linarith)

/-- Two-replenishment solution `(S, Q)` for `{0, t}` (`0 ≤ τ₁ < t`) from Section 2 Example and
Figure `fig:example`, with `Q = {τ₁, t}`, `S₀ = τ₁`, and `S_t = t`. -/
def twoJobSolTwoRepl (τ₁ t : ℤ) : Solution where
  startTime r := if r = 0 then τ₁ else t
  replenishments := {τ₁, t}
  replenishments_nonempty := Finset.insert_nonempty τ₁ {t}

@[simp] theorem twoJobSolTwoRepl_startTime (τ₁ t r : ℤ) :
    (twoJobSolTwoRepl τ₁ t).startTime r = if r = 0 then τ₁ else t := rfl
@[simp] theorem twoJobSolTwoRepl_replenishments (τ₁ t : ℤ) :
    (twoJobSolTwoRepl τ₁ t).replenishments = {τ₁, t} := rfl

theorem twoJobSolTwoRepl_isFeasible {τ₁ t : ℤ} (hτ₁_nn : 0 ≤ τ₁) (hτ₁_lt : τ₁ < t) :
    (twoJobSolTwoRepl τ₁ t).IsFeasible (twoJobInput t (by omega)) := by
  rw [Solution.isFeasible_iff]
  refine ⟨fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ hne ↦ ?_⟩
  · rcases (mem_twoJobInput_iff t (by omega)).mp hr with rfl | hrt
    · exact ⟨τ₁, Finset.mem_insert_self τ₁ {t}, hτ₁_nn, by simp⟩
    · exact ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self t), by omega,
        by simp [hrt, show t ≠ 0 by omega]⟩
  · rcases (mem_twoJobInput_iff t (by omega)).mp hr₁ with rfl | h1 <;>
      rcases (mem_twoJobInput_iff t (by omega)).mp hr₂ with rfl | h2
    · exact absurd rfl hne
    · simp [h2, show t ≠ 0 by omega]; omega
    · simp [h1, show t ≠ 0 by omega]; omega
    · exact absurd (h1.trans h2.symm) hne

theorem twoJobSolTwoRepl_cost {τ₁ t K : ℤ} (hτ₁_nn : 0 ≤ τ₁) (hτ₁_lt : τ₁ < t) :
    (twoJobSolTwoRepl τ₁ t).cost (twoJobInput t (by omega)) K = 2 * K + τ₁ + 1 := by
  have hmax : (twoJobSolTwoRepl τ₁ t).maxFlowTime (twoJobInput t (by omega)) = τ₁ + 1 := by
    apply le_antisymm
    · rw [Solution.maxFlowTime_le_iff]; intro r hr
      rcases (mem_twoJobInput_iff t (by omega)).mp hr with rfl | hrt
      · simp [Solution.flowTime_eq]
      · simp [Solution.flowTime_eq, hrt, show t ≠ 0 by omega]; omega
    · simpa [Solution.flowTime_eq] using
        (twoJobSolTwoRepl τ₁ t).flowTime_le_maxFlowTime
          ((mem_twoJobInput_iff t (by omega)).mpr (Or.inl rfl))
  rw [Solution.cost_eq, Solution.numReplenishments_def, twoJobSolTwoRepl_replenishments,
    Finset.card_pair (by omega), hmax]
  norm_num; linarith

/-- Single-replenishment solution `(S', Q')` for `{0, t}` (`t ≥ 1`) from Section 2 Example and
Figure `fig:example`, with `Q' = {t}`, `S'₀ = t`, and `S'_t = t + 1`. -/
def twoJobSolOneRepl (t : ℤ) : Solution where
  startTime r := if r = 0 then t else t + 1
  replenishments := {t}
  replenishments_nonempty := Finset.singleton_nonempty t

@[simp] theorem twoJobSolOneRepl_startTime (t r : ℤ) :
    (twoJobSolOneRepl t).startTime r = if r = 0 then t else t + 1 := rfl
@[simp] theorem twoJobSolOneRepl_replenishments (t : ℤ) :
    (twoJobSolOneRepl t).replenishments = {t} := rfl

theorem twoJobSolOneRepl_isFeasible {t : ℤ} (ht : 1 ≤ t) :
    (twoJobSolOneRepl t).IsFeasible (twoJobInput t ht) := by
  rw [Solution.isFeasible_iff]
  refine ⟨fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ hne ↦ ?_⟩
  · rcases (mem_twoJobInput_iff t ht).mp hr with rfl | hrt
    · exact ⟨t, Finset.mem_singleton_self t, by omega, by simp⟩
    · exact ⟨t, Finset.mem_singleton_self t, by omega, by simp [hrt, show t ≠ 0 by omega]⟩
  · rcases (mem_twoJobInput_iff t ht).mp hr₁ with rfl | h1 <;>
      rcases (mem_twoJobInput_iff t ht).mp hr₂ with rfl | h2
    · exact absurd rfl hne
    · simp [h2, show t ≠ 0 by omega]
    · simp [h1, show t ≠ 0 by omega]
    · exact absurd (h1.trans h2.symm) hne

theorem twoJobSolOneRepl_cost {t K : ℤ} (ht : 1 ≤ t) :
    (twoJobSolOneRepl t).cost (twoJobInput t ht) K = K + t + 1 := by
  have hmax : (twoJobSolOneRepl t).maxFlowTime (twoJobInput t ht) = t + 1 := by
    apply le_antisymm
    · rw [Solution.maxFlowTime_le_iff]; intro r hr
      rcases (mem_twoJobInput_iff t ht).mp hr with rfl | hrt
      · simp [Solution.flowTime_eq]
      · simp [Solution.flowTime_eq, hrt, show t ≠ 0 by omega]; omega
    · simpa [Solution.flowTime_eq] using
        (twoJobSolOneRepl t).flowTime_le_maxFlowTime ((mem_twoJobInput_iff t ht).mpr (Or.inl rfl))
  rw [Solution.cost_eq, Solution.numReplenishments_def, twoJobSolOneRepl_replenishments,
    Finset.card_singleton, hmax]
  norm_num; linarith

theorem twoJobSolTwoRepl_cost_le_oneRepl_iff {τ₁ t K : ℤ} (hτ₁_nn : 0 ≤ τ₁) (hτ₁_lt : τ₁ < t) :
    (twoJobSolTwoRepl τ₁ t).cost (twoJobInput t (by omega)) K ≤
      (twoJobSolOneRepl t).cost (twoJobInput t (by omega)) K ↔ K ≤ t - τ₁ := by
  rw [twoJobSolTwoRepl_cost hτ₁_nn hτ₁_lt, twoJobSolOneRepl_cost (by omega)]
  omega

end SpecialInputs

/-! ### Causal Deterministic Online Algorithm Model -/

section OnlineModel

/-- Two inputs agree up to time `t` if they have the same jobs released by `t` and agree on
whether the last job has arrived by `t`. -/
def AgreesUpTo (t : ℤ) (I₁ I₂ : Input) : Prop :=
  I₁.jobs.filter (· ≤ t) = I₂.jobs.filter (· ≤ t) ∧
    (I₁.maxReleaseDate ≤ t ↔ I₂.maxReleaseDate ≤ t)

theorem agreesUpTo_iff (t : ℤ) (I₁ I₂ : Input) : AgreesUpTo t I₁ I₂ ↔
    I₁.jobs.filter (· ≤ t) = I₂.jobs.filter (· ≤ t) ∧
      (I₁.maxReleaseDate ≤ t ↔ I₂.maxReleaseDate ≤ t) := Iff.rfl
@[refl] theorem agreesUpTo_refl (t : ℤ) (I : Input) : AgreesUpTo t I I := ⟨rfl, Iff.rfl⟩
@[symm] theorem agreesUpTo_symm {t : ℤ} {I₁ I₂ : Input} (h : AgreesUpTo t I₁ I₂) :
    AgreesUpTo t I₂ I₁ := ⟨h.1.symm, h.2.symm⟩
theorem agreesUpTo_trans {t : ℤ} {I₁ I₂ I₃ : Input}
    (h₁ : AgreesUpTo t I₁ I₂) (h₂ : AgreesUpTo t I₂ I₃) : AgreesUpTo t I₁ I₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
theorem AgreesUpTo.mem_iff_of_le {t : ℤ} {I₁ I₂ : Input} (h : AgreesUpTo t I₁ I₂)
    {r : ℤ} (hr : r ≤ t) : r ∈ I₁.jobs ↔ r ∈ I₂.jobs := by
  have hf := Finset.ext_iff.mp h.1 r; simpa only [Finset.mem_filter, and_iff_left hr] using hf
theorem AgreesUpTo.eq_of_maxReleaseDate_le {t : ℤ} {I₁ I₂ : Input}
    (h : AgreesUpTo t I₁ I₂) (hle : I₁.maxReleaseDate ≤ t) : I₁ = I₂ := by
  have hle₂ := h.2.mp hle
  ext r; exact ⟨fun hr ↦ (h.mem_iff_of_le (le_trans (I₁.le_maxReleaseDate hr) hle)).mp hr,
    fun hr ↦ (h.mem_iff_of_le (le_trans (I₂.le_maxReleaseDate hr) hle₂)).mpr hr⟩
theorem AgreesUpTo.mono {s t : ℤ} (hst : s ≤ t) {I₁ I₂ : Input} (h : AgreesUpTo t I₁ I₂) :
    AgreesUpTo s I₁ I₂ := by
  refine ⟨?_, ?_⟩
  · ext r; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hr, hrs⟩ ↦ ⟨(h.mem_iff_of_le (le_trans hrs hst)).mp hr, hrs⟩,
      fun ⟨hr, hrs⟩ ↦ ⟨(h.mem_iff_of_le (le_trans hrs hst)).mpr hr, hrs⟩⟩
  · exact ⟨fun h1 ↦ (h.eq_of_maxReleaseDate_le (le_trans h1 hst)) ▸ h1,
      fun h2 ↦ ((agreesUpTo_symm h).eq_of_maxReleaseDate_le (le_trans h2 hst)) ▸ h2⟩

/-- `run : ℤ → Input → Solution` is a causal deterministic online algorithm on `C` if it outputs
feasible solutions for `K ≥ 1`, `I ∈ C`, and prefix decisions at or before `t` depend only on
`AgreesUpTo t`. -/
def IsOnlineOn (C : Set Input) (run : ℤ → Input → Solution) : Prop :=
  (∀ ⦃K : ℤ⦄, 1 ≤ K → ∀ ⦃I : Input⦄, I ∈ C → (run K I).IsFeasible I) ∧
    ∀ ⦃K : ℤ⦄, 1 ≤ K → ∀ ⦃t : ℤ⦄ ⦃I₁ I₂ : Input⦄,
      I₁ ∈ C → I₂ ∈ C → AgreesUpTo t I₁ I₂ →
        (run K I₁).replenishments.filter (· ≤ t) =
          (run K I₂).replenishments.filter (· ≤ t) ∧
        ∀ r ∈ I₁.jobs, r ≤ t →
          ((run K I₁).startTime r ≤ t ↔ (run K I₂).startTime r ≤ t) ∧
          ((run K I₁).startTime r ≤ t → (run K I₁).startTime r = (run K I₂).startTime r)

theorem isOnlineOn_iff (C : Set Input) (run : ℤ → Input → Solution) :
    IsOnlineOn C run ↔
      (∀ ⦃K : ℤ⦄, 1 ≤ K → ∀ ⦃I : Input⦄, I ∈ C → (run K I).IsFeasible I) ∧
        ∀ ⦃K : ℤ⦄, 1 ≤ K → ∀ ⦃t : ℤ⦄ ⦃I₁ I₂ : Input⦄,
          I₁ ∈ C → I₂ ∈ C → AgreesUpTo t I₁ I₂ →
            (run K I₁).replenishments.filter (· ≤ t) =
              (run K I₂).replenishments.filter (· ≤ t) ∧
            ∀ r ∈ I₁.jobs, r ≤ t →
              ((run K I₁).startTime r ≤ t ↔ (run K I₂).startTime r ≤ t) ∧
              ((run K I₁).startTime r ≤ t → (run K I₁).startTime r = (run K I₂).startTime r) :=
  Iff.rfl
theorem IsOnlineOn.mono {C₁ C₂ : Set Input} {run : ℤ → Input → Solution}
    (hsub : C₁ ⊆ C₂) (h : IsOnlineOn C₂ run) : IsOnlineOn C₁ run :=
  ⟨fun _ hK _ hI ↦ h.1 hK (hsub hI), fun _ hK _ _ _ hI₁ hI₂ hag ↦ h.2 hK (hsub hI₁) (hsub hI₂) hag⟩
theorem IsOnlineOn.isFeasible {C : Set Input} {run : ℤ → Input → Solution}
    (h : IsOnlineOn C run) {K : ℤ} (hK : 1 ≤ K) {I : Input} (hI : I ∈ C) :
    (run K I).IsFeasible I := h.1 hK hI
theorem IsOnlineOn.replenishments_filter_eq {C : Set Input} {run : ℤ → Input → Solution}
    (h : IsOnlineOn C run) {K : ℤ} (hK : 1 ≤ K) {t : ℤ} {I₁ I₂ : Input}
    (hI₁ : I₁ ∈ C) (hI₂ : I₂ ∈ C) (hag : AgreesUpTo t I₁ I₂) :
    (run K I₁).replenishments.filter (· ≤ t) =
      (run K I₂).replenishments.filter (· ≤ t) := (h.2 hK hI₁ hI₂ hag).1
theorem IsOnlineOn.mem_replenishments_of_le {C : Set Input} {run : ℤ → Input → Solution}
    (h : IsOnlineOn C run) {K : ℤ} (hK : 1 ≤ K) {t : ℤ} {I₁ I₂ : Input}
    (hI₁ : I₁ ∈ C) (hI₂ : I₂ ∈ C) (hag : AgreesUpTo t I₁ I₂)
    {τ : ℤ} (hτ : τ ∈ (run K I₁).replenishments) (hτt : τ ≤ t) :
    τ ∈ (run K I₂).replenishments := by
  have hf := Finset.ext_iff.mp (h.replenishments_filter_eq hK hI₁ hI₂ hag) τ
  rw [Finset.mem_filter, Finset.mem_filter] at hf; exact (hf.mp ⟨hτ, hτt⟩).1
theorem IsOnlineOn.startTime_le_iff {C : Set Input} {run : ℤ → Input → Solution}
    (h : IsOnlineOn C run) {K : ℤ} (hK : 1 ≤ K) {t : ℤ} {I₁ I₂ : Input}
    (hI₁ : I₁ ∈ C) (hI₂ : I₂ ∈ C) (hag : AgreesUpTo t I₁ I₂)
    {r : ℤ} (hr : r ∈ I₁.jobs) (hrt : r ≤ t) :
    (run K I₁).startTime r ≤ t ↔ (run K I₂).startTime r ≤ t := ((h.2 hK hI₁ hI₂ hag).2 r hr hrt).1
theorem IsOnlineOn.startTime_eq {C : Set Input} {run : ℤ → Input → Solution}
    (h : IsOnlineOn C run) {K : ℤ} (hK : 1 ≤ K) {t : ℤ} {I₁ I₂ : Input}
    (hI₁ : I₁ ∈ C) (hI₂ : I₂ ∈ C) (hag : AgreesUpTo t I₁ I₂)
    {r : ℤ} (hr : r ∈ I₁.jobs) (hrt : r ≤ t) (hs : (run K I₁).startTime r ≤ t) :
    (run K I₁).startTime r = (run K I₂).startTime r := ((h.2 hK hI₁ hI₂ hag).2 r hr hrt).2 hs

/-- Global causal deterministic online algorithm defined on all inputs. -/
structure OnlineAlgorithm where
  /-- Solution returned on replenishment cost `K` and input `I`. -/
  run : ℤ → Input → Solution
  /-- Every returned solution is feasible when `1 ≤ K`. -/
  feasible : ∀ ⦃K : ℤ⦄, 1 ≤ K → ∀ I : Input, (run K I).IsFeasible I
  /-- Decisions at or before `t` depend only on `AgreesUpTo t`. -/
  causal : ∀ ⦃K : ℤ⦄, 1 ≤ K → ∀ ⦃t : ℤ⦄ ⦃I₁ I₂ : Input⦄, AgreesUpTo t I₁ I₂ →
    (run K I₁).replenishments.filter (· ≤ t) = (run K I₂).replenishments.filter (· ≤ t) ∧
      ∀ r ∈ I₁.jobs, r ≤ t →
        ((run K I₁).startTime r ≤ t ↔ (run K I₂).startTime r ≤ t) ∧
        ((run K I₁).startTime r ≤ t → (run K I₁).startTime r = (run K I₂).startTime r)

theorem OnlineAlgorithm.isOnlineOn (alg : OnlineAlgorithm) (C : Set Input) : IsOnlineOn C alg.run :=
  ⟨fun _ hK I _ ↦ alg.feasible hK I, fun _ hK _ _ _ _ _ hag ↦ alg.causal hK hag⟩
theorem OnlineAlgorithm.isFeasible (alg : OnlineAlgorithm) {K : ℤ} (hK : 1 ≤ K) (I : Input) :
    (alg.run K I).IsFeasible I := alg.feasible hK I
theorem OnlineAlgorithm.replenishments_filter_eq (alg : OnlineAlgorithm) {K : ℤ} (hK : 1 ≤ K)
    {t : ℤ} {I₁ I₂ : Input} (hag : AgreesUpTo t I₁ I₂) :
    (alg.run K I₁).replenishments.filter (· ≤ t) =
      (alg.run K I₂).replenishments.filter (· ≤ t) := (alg.causal hK hag).1
theorem OnlineAlgorithm.mem_replenishments_of_le (alg : OnlineAlgorithm) {K : ℤ} (hK : 1 ≤ K)
    {t : ℤ} {I₁ I₂ : Input} (hag : AgreesUpTo t I₁ I₂)
    {τ : ℤ} (hτ : τ ∈ (alg.run K I₁).replenishments) (hτt : τ ≤ t) :
    τ ∈ (alg.run K I₂).replenishments :=
  (alg.isOnlineOn Set.univ).mem_replenishments_of_le hK (Set.mem_univ I₁) (Set.mem_univ I₂)
    hag hτ hτt
theorem OnlineAlgorithm.startTime_le_iff (alg : OnlineAlgorithm) {K : ℤ} (hK : 1 ≤ K)
    {t : ℤ} {I₁ I₂ : Input} (hag : AgreesUpTo t I₁ I₂) {r : ℤ} (hr : r ∈ I₁.jobs) (hrt : r ≤ t) :
    (alg.run K I₁).startTime r ≤ t ↔ (alg.run K I₂).startTime r ≤ t :=
  ((alg.causal hK hag).2 r hr hrt).1
theorem OnlineAlgorithm.startTime_eq (alg : OnlineAlgorithm) {K : ℤ} (hK : 1 ≤ K)
    {t : ℤ} {I₁ I₂ : Input} (hag : AgreesUpTo t I₁ I₂)
    {r : ℤ} (hr : r ∈ I₁.jobs) (hrt : r ≤ t) (hs : (alg.run K I₁).startTime r ≤ t) :
    (alg.run K I₁).startTime r = (alg.run K I₂).startTime r := ((alg.causal hK hag).2 r hr hrt).2 hs

/-- `run` is `c`-competitive on `C` if it is online on `C` and for every `K ≥ 1`, `I ∈ C` its
cost is at most `c * OPT(I)`. -/
def IsCompetitiveOn (C : Set Input) (run : ℤ → Input → Solution) (c : ℝ) : Prop :=
  IsOnlineOn C run ∧ ∀ ⦃K : ℤ⦄, 1 ≤ K → ∀ ⦃I : Input⦄, I ∈ C →
    ((run K I).cost I K : ℝ) ≤ c * (I.optCost K : ℝ)

theorem isCompetitiveOn_iff (C : Set Input) (run : ℤ → Input → Solution) (c : ℝ) :
    IsCompetitiveOn C run c ↔ IsOnlineOn C run ∧
      ∀ ⦃K : ℤ⦄, 1 ≤ K → ∀ ⦃I : Input⦄, I ∈ C →
        ((run K I).cost I K : ℝ) ≤ c * (I.optCost K : ℝ) := Iff.rfl
theorem IsCompetitiveOn.mono {C₁ C₂ : Set Input} {run : ℤ → Input → Solution} {c : ℝ}
    (hsub : C₁ ⊆ C₂) (h : IsCompetitiveOn C₂ run c) : IsCompetitiveOn C₁ run c :=
  ⟨h.1.mono hsub, fun _ hK _ hI ↦ h.2 hK (hsub hI)⟩
theorem IsCompetitiveOn.isOnlineOn {C : Set Input} {run : ℤ → Input → Solution} {c : ℝ}
    (h : IsCompetitiveOn C run c) : IsOnlineOn C run := h.1
theorem IsCompetitiveOn.cost_le {C : Set Input} {run : ℤ → Input → Solution} {c : ℝ}
    (h : IsCompetitiveOn C run c) {K : ℤ} (hK : 1 ≤ K) {I : Input} (hI : I ∈ C) :
    ((run K I).cost I K : ℝ) ≤ c * (I.optCost K : ℝ) := h.2 hK hI

/-- A global online algorithm is `c`-competitive if it is `c`-competitive on `Set.univ`. -/
def OnlineAlgorithm.IsCompetitive (alg : OnlineAlgorithm) (c : ℝ) : Prop :=
  IsCompetitiveOn Set.univ alg.run c

theorem OnlineAlgorithm.isCompetitive_def (alg : OnlineAlgorithm) (c : ℝ) :
    alg.IsCompetitive c ↔ IsCompetitiveOn Set.univ alg.run c := Iff.rfl
theorem OnlineAlgorithm.isCompetitive_iff (alg : OnlineAlgorithm) (c : ℝ) :
    alg.IsCompetitive c ↔
      ∀ ⦃K : ℤ⦄, 1 ≤ K → ∀ I : Input, ((alg.run K I).cost I K : ℝ) ≤ c * (I.optCost K : ℝ) :=
  ⟨fun h _ hK I ↦ h.2 hK (Set.mem_univ I), fun h ↦ ⟨alg.isOnlineOn Set.univ, fun _ hK I _ ↦ h hK I⟩⟩
theorem OnlineAlgorithm.IsCompetitive.cost_le {alg : OnlineAlgorithm} {c : ℝ}
    (h : alg.IsCompetitive c) {K : ℤ} (hK : 1 ≤ K) (I : Input) :
    ((alg.run K I).cost I K : ℝ) ≤ c * (I.optCost K : ℝ) := h.2 hK (Set.mem_univ I)

/-- Non-vacuity witness for `OnlineAlgorithm`: replenishes and schedules every job at arrival. -/
def immediateOnlineAlgorithm : OnlineAlgorithm where
  run _ I := ⟨id, I.jobs, I.nonempty⟩
  feasible _ _ I := (Solution.isFeasible_iff_injOn ⟨id, I.jobs, I.nonempty⟩ I).mpr
    ⟨fun r hr ↦ ⟨r, hr, le_rfl, le_rfl⟩, fun _ _ _ _ h ↦ h⟩
  causal _ _ _ _ _ hag := ⟨hag.1, fun _ _ _ ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩⟩

@[simp] theorem immediateOnlineAlgorithm_startTime (K : ℤ) (I : Input) (r : ℤ) :
    (immediateOnlineAlgorithm.run K I).startTime r = r := rfl
@[simp] theorem immediateOnlineAlgorithm_replenishments (K : ℤ) (I : Input) :
    (immediateOnlineAlgorithm.run K I).replenishments = I.jobs := rfl

theorem immediateOnlineAlgorithm_cost (K : ℤ) (I : Input) :
    (immediateOnlineAlgorithm.run K I).cost I K = K * (I.numJobs : ℤ) + 1 := by
  rw [Solution.cost_eq, Solution.numReplenishments_def, immediateOnlineAlgorithm_replenishments,
    ← Input.numJobs_def]
  have hmax : (immediateOnlineAlgorithm.run K I).maxFlowTime I = 1 :=
    le_antisymm ((Solution.maxFlowTime_le_iff _ _).mpr fun _ _ ↦ by simp [Solution.flowTime_eq])
      (Solution.one_le_maxFlowTime (immediateOnlineAlgorithm.isFeasible le_rfl I))
  rw [hmax]

/-- Simultaneous non-vacuity witness on concrete `≥ 2`-job non-degenerate inputs (`K = 2`,
`p = 2`), including non-unit processing times in `GeneralInstance`, a `2`-bounded regular input,
a `2`-sparse input with an optimal solution, and `2`-competitiveness of
`immediateOnlineAlgorithm` on `2`-job inputs. -/
theorem nonvacuity_problem_classes :
    (∃ (I : GeneralInstance (Fin 2)) (sol : GeneralSolution (Fin 2)),
      I.releaseDate 0 = 0 ∧ I.releaseDate 1 = 1 ∧
        I.procTime 0 = 2 ∧ I.procTime 1 = 3 ∧ sol.IsFeasible I) ∧
    ((regularInput 3 2 (by omega) (by omega)).IsNonneg ∧
      (regularInput 3 2 (by omega) (by omega)).IsBounded 2 ∧
      (regularInput 3 2 (by omega) (by omega)).numJobs = 3) ∧
    ((twoJobInput 2 (by omega)).IsNonneg ∧
      (twoJobInput 2 (by omega)).IsSparse 2 ∧
      (twoJobInput 2 (by omega)).numJobs = 2 ∧
      (twoJobSolOneRepl 2).IsOptimal (twoJobInput 2 (by omega)) 2) ∧
    IsOnlineOn Set.univ immediateOnlineAlgorithm.run ∧
    IsCompetitiveOn {I : Input | I.numJobs = 2} immediateOnlineAlgorithm.run 2 := by
  let Ig : GeneralInstance (Fin 2) :=
    { releaseDate := fun i ↦ if i = 0 then 0 else 1
      procTime := fun i ↦ if i = 0 then 2 else 3
      procTime_pos := fun _ ↦ by split_ifs <;> omega }
  let solg : GeneralSolution (Fin 2) :=
    { startTime := fun i ↦ if i = 0 then 0 else 2
      replenishments := {0, 1}
      replenishments_nonempty := Finset.insert_nonempty 0 {1} }
  have hIg : solg.IsFeasible Ig := by
    rw [GeneralSolution.isFeasible_iff]
    refine ⟨fun j ↦ ?_, fun j k hne ↦ ?_⟩
    · by_cases hj : j = 0
      · exact ⟨0, Finset.mem_insert_self 0 {1}, by simp [Ig, hj], by simp [solg, hj]⟩
      · exact ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1),
          by simp [Ig, hj], by simp [solg, hj]⟩
    · by_cases hj : j = 0 <;> by_cases hk : k = 0
      · exact absurd (hj.trans hk.symm) hne
      · left; simp [Ig, solg, hj, hk]
      · right; simp [Ig, solg, hj, hk]
      · exact absurd (Fin.ext (by omega)) hne
  refine ⟨⟨Ig, solg, by simp [Ig], by simp [Ig], by simp [Ig], by simp [Ig], hIg⟩,
    ⟨isNonneg_regularInput 3 2 (by omega) (by omega),
      isBounded_regularInput 3 2 (by omega) (by omega),
      numJobs_regularInput 3 2 (by omega) (by omega)⟩,
    ⟨isNonneg_twoJobInput 2 (by omega), ?_, numJobs_twoJobInput 2 (by omega), ?_⟩,
    immediateOnlineAlgorithm.isOnlineOn Set.univ,
    ⟨immediateOnlineAlgorithm.isOnlineOn _, fun K hK I hI ↦ ?_⟩⟩
  · rw [Input.isSparse_iff]
    intro k hk
    have hk0 : k = 0 := by
      have hcard : (twoJobInput 2 (by omega)).numJobs = 2 := numJobs_twoJobInput 2 (by omega)
      omega
    subst hk0
    have h0 := releaseDate_twoJobInput_zero 2 (by omega)
    have h1 := releaseDate_twoJobInput_one 2 (by omega)
    have hi0 : (⟨0, Nat.lt_of_succ_lt hk⟩ : Fin (twoJobInput 2 (by omega)).numJobs) =
        ⟨0, (twoJobInput 2 (by omega)).numJobs_pos⟩ := rfl
    have hi1 : (⟨1, hk⟩ : Fin (twoJobInput 2 (by omega)).numJobs) =
        ⟨1, by rw [numJobs_twoJobInput]; exact Nat.one_lt_two⟩ := rfl
    rw [hi0, hi1, h0, h1]
    norm_num
  · rw [(twoJobInput 2 (by omega)).isOptimal_iff_cost_eq_optCost (by omega)]
    refine ⟨twoJobSolOneRepl_isFeasible (by omega), ?_⟩
    rw [twoJobSolOneRepl_cost (by omega), optCost_twoJobInput (by omega) (by omega)]
    norm_num
  · have hnum : I.numJobs = 2 := hI
    have hcost : (immediateOnlineAlgorithm.run K I).cost I K = 2 * K + 1 := by
      rw [immediateOnlineAlgorithm_cost, hnum]; norm_num; linarith
    have hopt : K + 1 ≤ I.optCost K := I.add_one_le_optCost hK
    have hle : (immediateOnlineAlgorithm.run K I).cost I K ≤ 2 * I.optCost K := by omega
    have hleR : (((immediateOnlineAlgorithm.run K I).cost I K : ℤ) : ℝ) ≤
        ((2 * I.optCost K : ℤ) : ℝ) := Int.cast_le.mpr hle
    simpa [Int.cast_mul] using hleR

end OnlineModel

end Papers.arxiv_2208_02748
