module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man Xiao, Xiaoqiao Liu, Weidong Li, Xin
   Chen, Malgorzata Sterna, Jacek Blazewicz, "Online and semi-online scheduling on two
   hierarchical machines with a common due date to maximize the total early work",
   arXiv:2209.08704 (v1), https://arxiv.org/abs/2209.08704v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Scheduling.EarlyWork
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hierarchical Two-Machine Early Work Problem Definitions and Lemma 1

Formalizes Section 2 (`main.tex`, lines 205–230) for
$P2 \mid GoS, online, d_j = d, \Delta \mid \max(X)$: the two hierarchical machines $M_1, M_2$,
job processing times and hierarchies $g_j \in \{1, 2\}$, feasible schedules respecting the
grade-of-service constraint, machine loads $L_1, L_2$, total early work
$X = \min\{L_1, d\} + \min\{L_2, d\}$ (bridged to `Scheduling.parallelEarlyWork`), optimal
offline early work $C^{OPT}$, Lemma 1 ($C^{OPT} \le \min\{T, 2d\} \le d + T / 2$),
non-anticipative online and semi-online algorithm interfaces (including state-machine
constructors), and competitive ratio definitions.

## Main declarations

- **Machines, jobs & valid instances**: `Machine`, `Hierarchy`, `Job`, `Job.IsValid`,
  `IsValidInstance`, `totalProc`, `totalProcByHierarchy`, and `totalProc_eq_add_hierarchy`.
- **Feasible schedules, loads & early work**: `IsFeasibleSchedule`, `machineLoad`, `earlyWork`,
  `earlyWork_eq_parallelEarlyWork`, `machineLoad_m1_add_machineLoad_m2`, and
  `machineLoad_m2_le_totalProcHigh`.
- **Optimal offline value & Lemma 1**: `optEarlyWork`, `earlyWork_le_optEarlyWork`,
  `exists_feasible_earlyWork_eq_optEarlyWork`, `optEarlyWork_le_of_forall`,
  `optEarlyWork_le_d_add_totalProcHigh`, `lemma1_optEarlyWork_le_min`,
  `lemma1_min_le_d_add_half_total`, `lemma1`, and `competitiveRatio_reduction_of_schedule`.
- **Online & semi-online models**: `OnlineAlgorithm`, `OnlineAlgorithm.ofStateMachine`,
  `SemiOnlineTotalAlgorithm`, `SemiOnlineTotalAlgorithm.ofStateMachine`,
  `SemiOnlineMaxAlgorithm`, `SemiOnlineMaxHierarchyAlgorithm`,
  `SemiOnlineMaxHierarchyAlgorithm.ofStateMachine`, `IsValidTotalInstance`,
  `IsValidMaxInstance`, `IsValidMaxHierarchyInstance`, `HasCompetitiveRatioAtMost`, and
  `HasCompetitiveRatioAtLeast`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (lines 205–221): `Machine`, `Hierarchy`, `Job`, `IsFeasibleSchedule`, `machineLoad`,
  `earlyWork`, `optEarlyWork`.
- Lemma 1 (lines 223–227): `lemma1_optEarlyWork_le_min`, `lemma1_min_le_d_add_half_total`,
  `lemma1`.
- Section 1 & Section 2 (lines 57–60, 229–230): `OnlineAlgorithm`,
  `SemiOnlineTotalAlgorithm`, `SemiOnlineMaxAlgorithm`, `SemiOnlineMaxHierarchyAlgorithm`,
  `HasCompetitiveRatioAtMost`, `HasCompetitiveRatioAtLeast`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_08704

/-! ### Machines, jobs, and valid instances -/

/-- The two parallel machines: `m1` (general machine) and `m2` (high-hierarchy machine). -/
inductive Machine where
  | m1
  | m2
  deriving DecidableEq, Repr, Inhabited

instance : Fintype Machine where
  elems := {.m1, .m2}
  complete m := by cases m <;> simp

@[simp]
lemma machine_card : Fintype.card Machine = 2 := rfl

/-- Job hierarchy level: `low` ($g_j = 1$, restricted to $M_1$) and `high` ($g_j = 2$,
eligible for both $M_1$ and $M_2$). -/
inductive Hierarchy where
  | low
  | high
  deriving DecidableEq, Repr, Inhabited

instance : Fintype Hierarchy where
  elems := {.low, .high}
  complete g := by cases g <;> simp

/-- A job $J_j = (p_j, g_j)$ with processing time `proc` and hierarchy `hierarchy`. -/
@[ext]
structure Job where
  /-- Processing time $p_j$. -/
  proc : ℝ
  /-- Hierarchy level $g_j \in \{1, 2\}$. -/
  hierarchy : Hierarchy

/-- Standard job validity under common due date `d`: $0 \le p_j \le d$. -/
def Job.IsValid (d : ℝ) (j : Job) : Prop :=
  0 ≤ j.proc ∧ j.proc ≤ d

@[simp]
lemma Job.isValid_iff (d : ℝ) (j : Job) : j.IsValid d ↔ 0 ≤ j.proc ∧ j.proc ≤ d := by
  simp [Job.IsValid]

/-- Validity of a job sequence `J` under common due date `d`: $d > 0$ and $0 \le p_j \le d$
for every job $J_j \in J$. -/
def IsValidInstance (d : ℝ) (J : List Job) : Prop :=
  0 < d ∧ ∀ j ∈ J, j.IsValid d

lemma isValidInstance_iff (d : ℝ) (J : List Job) :
    IsValidInstance d J ↔ 0 < d ∧ ∀ j ∈ J, j.IsValid d := by
  simp [IsValidInstance]

lemma IsValidInstance.pos_dueDate {d : ℝ} {J : List Job} (h : IsValidInstance d J) :
    0 < d := h.1

lemma IsValidInstance.job_valid {d : ℝ} {J : List Job} (h : IsValidInstance d J)
    {j : Job} (hj : j ∈ J) : j.IsValid d := h.2 j hj

/-- Total processing time $T = \sum_{j=1}^n p_j$ of a job sequence `J`. -/
def totalProc (J : List Job) : ℝ :=
  (J.map Job.proc).sum

lemma totalProc_def (J : List Job) : totalProc J = (J.map Job.proc).sum := by
  simp [totalProc]

@[simp]
lemma totalProc_nil : totalProc [] = 0 := by
  simp [totalProc]

@[simp]
lemma totalProc_cons (j : Job) (J : List Job) : totalProc (j :: J) = j.proc + totalProc J := by
  simp [totalProc]

lemma totalProc_append (J₁ J₂ : List Job) :
    totalProc (J₁ ++ J₂) = totalProc J₁ + totalProc J₂ := by
  simp [totalProc]

lemma totalProc_nonneg {d : ℝ} {J : List Job} (h : IsValidInstance d J) : 0 ≤ totalProc J := by
  induction J with
  | nil => simp
  | cons j js ih =>
    rw [totalProc_cons]
    have hj : 0 ≤ j.proc := (h.job_valid (List.mem_cons_self ..)).1
    have hjs : IsValidInstance d js := ⟨h.1, fun k hk ↦ h.2 k (List.mem_cons_of_mem j hk)⟩
    exact add_nonneg hj (ih hjs)

/-- Total processing time $T_g$ of jobs in `J` with hierarchy `g`. -/
def totalProcByHierarchy (g : Hierarchy) (J : List Job) : ℝ :=
  ((J.filter (fun j ↦ decide (j.hierarchy = g))).map Job.proc).sum

@[simp]
lemma totalProcByHierarchy_nil (g : Hierarchy) : totalProcByHierarchy g [] = 0 := by
  simp [totalProcByHierarchy]

@[simp]
lemma totalProcByHierarchy_cons_eq {g : Hierarchy} {j : Job} (hj : j.hierarchy = g)
    (J : List Job) :
    totalProcByHierarchy g (j :: J) = j.proc + totalProcByHierarchy g J := by
  simp [totalProcByHierarchy, hj]

@[simp]
lemma totalProcByHierarchy_cons_ne {g : Hierarchy} {j : Job} (hj : j.hierarchy ≠ g)
    (J : List Job) :
    totalProcByHierarchy g (j :: J) = totalProcByHierarchy g J := by
  simp [totalProcByHierarchy, hj]

lemma totalProcByHierarchy_append (g : Hierarchy) (J₁ J₂ : List Job) :
    totalProcByHierarchy g (J₁ ++ J₂) =
      totalProcByHierarchy g J₁ + totalProcByHierarchy g J₂ := by
  simp [totalProcByHierarchy]

lemma totalProcByHierarchy_nonneg (g : Hierarchy) {d : ℝ} {J : List Job}
    (h : IsValidInstance d J) : 0 ≤ totalProcByHierarchy g J := by
  induction J with
  | nil => simp
  | cons j js ih =>
    have hj : 0 ≤ j.proc := (h.job_valid (List.mem_cons_self ..)).1
    have hjs : IsValidInstance d js := ⟨h.1, fun k hk ↦ h.2 k (List.mem_cons_of_mem j hk)⟩
    by_cases hg : j.hierarchy = g
    · rw [totalProcByHierarchy_cons_eq hg]
      exact add_nonneg hj (ih hjs)
    · rw [totalProcByHierarchy_cons_ne hg]
      exact ih hjs

/-- Decomposition $T = T_1 + T_2$ of total processing time by hierarchy. -/
theorem totalProc_eq_add_hierarchy (J : List Job) :
    totalProc J = totalProcByHierarchy .low J + totalProcByHierarchy .high J := by
  induction J with
  | nil => simp
  | cons j js ih =>
    cases hg : j.hierarchy
    · rw [totalProc_cons, totalProcByHierarchy_cons_eq hg,
        totalProcByHierarchy_cons_ne (by simp [hg]), ih]
      ring
    · rw [totalProc_cons, totalProcByHierarchy_cons_ne (by simp [hg]),
        totalProcByHierarchy_cons_eq hg, ih]
      ring

/-! ### Feasible schedules, machine loads, and total early work -/

/-- A machine assignment `σ : List Machine` is feasible for job sequence `J` if it has the same
length and assigns every `low`-hierarchy job ($g_j = 1$) to `Machine.m1`. -/
def IsFeasibleSchedule (J : List Job) (σ : List Machine) : Prop :=
  σ.length = J.length ∧
    ∀ (k : ℕ) (hkJ : k < J.length) (hkσ : k < σ.length),
      (J[k]).hierarchy = .low → σ[k] = .m1

lemma isFeasibleSchedule_iff (J : List Job) (σ : List Machine) :
    IsFeasibleSchedule J σ ↔
      σ.length = J.length ∧
        ∀ (k : ℕ) (hkJ : k < J.length) (hkσ : k < σ.length),
          (J[k]).hierarchy = .low → σ[k] = .m1 := by
  simp [IsFeasibleSchedule]

lemma isFeasibleSchedule_nil : IsFeasibleSchedule [] [] := ⟨rfl, fun _ hk ↦ by simp at hk⟩

lemma isFeasibleSchedule_cons {j : Job} {J : List Job} {m : Machine} {σ : List Machine}
    (hm : j.hierarchy = .low → m = .m1) (hσ : IsFeasibleSchedule J σ) :
    IsFeasibleSchedule (j :: J) (m :: σ) := by
  refine ⟨by simp [hσ.1], fun k hkJ hkσ hlow ↦ ?_⟩
  cases k with
  | zero => exact hm hlow
  | succ k' =>
    exact hσ.2 k' (Nat.lt_of_succ_lt_succ hkJ) (Nat.lt_of_succ_lt_succ hkσ) hlow

lemma isFeasibleSchedule_append {J₁ J₂ : List Job} {σ₁ σ₂ : List Machine}
    (h₁ : IsFeasibleSchedule J₁ σ₁) (h₂ : IsFeasibleSchedule J₂ σ₂) :
    IsFeasibleSchedule (J₁ ++ J₂) (σ₁ ++ σ₂) := by
  refine ⟨by simp [h₁.1, h₂.1], fun k hkJ hkσ hlow ↦ ?_⟩
  by_cases hlt : k < J₁.length
  · have hlt' : k < σ₁.length := h₁.1 ▸ hlt
    rw [List.getElem_append_left hlt']
    rw [List.getElem_append_left hlt] at hlow
    exact h₁.2 k hlt hlt' hlow
  · have hge : J₁.length ≤ k := Nat.le_of_not_lt hlt
    have hge' : σ₁.length ≤ k := h₁.1 ▸ hge
    rw [List.getElem_append_right hge']
    rw [List.getElem_append_right hge] at hlow
    have h1len := h₁.1
    have h2len := h₂.1
    simp only [List.length_append] at hkJ hkσ
    have hidx : k - σ₁.length = k - J₁.length := by omega
    simp only [hidx]
    exact h₂.2 (k - J₁.length) (by omega) (by omega) hlow

lemma isFeasibleSchedule_all_m1 (J : List Job) :
    IsFeasibleSchedule J (List.replicate J.length .m1) := by
  refine ⟨List.length_replicate, fun k hkJ hkσ _ ↦ ?_⟩
  simp

/-- Load $L_i$ of machine `m` under job sequence `J` and machine assignment `σ`. -/
def machineLoad (m : Machine) : List Job → List Machine → ℝ
  | [], _ => 0
  | _, [] => 0
  | j :: js, s :: ss => (if s = m then j.proc else 0) + machineLoad m js ss

@[simp]
lemma machineLoad_nil_left (m : Machine) (σ : List Machine) : machineLoad m [] σ = 0 := by
  cases σ <;> simp [machineLoad]

@[simp]
lemma machineLoad_nil_right (m : Machine) (J : List Job) : machineLoad m J [] = 0 := by
  cases J <;> simp [machineLoad]

@[simp]
lemma machineLoad_cons (m : Machine) (j : Job) (J : List Job) (s : Machine) (σ : List Machine) :
    machineLoad m (j :: J) (s :: σ) =
      (if s = m then j.proc else 0) + machineLoad m J σ := by
  simp [machineLoad]

lemma machineLoad_append (m : Machine) {J₁ J₂ : List Job} {σ₁ σ₂ : List Machine}
    (hlen : σ₁.length = J₁.length) :
    machineLoad m (J₁ ++ J₂) (σ₁ ++ σ₂) = machineLoad m J₁ σ₁ + machineLoad m J₂ σ₂ := by
  induction J₁ generalizing σ₁ with
  | nil =>
    cases σ₁ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons j js ih =>
    cases σ₁ with
    | nil => simp at hlen
    | cons s ss =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append, machineLoad_cons, ih hlen]
      ring

lemma machineLoad_nonneg (m : Machine) {d : ℝ} {J : List Job} (h : IsValidInstance d J)
    (σ : List Machine) : 0 ≤ machineLoad m J σ := by
  induction J generalizing σ with
  | nil => simp
  | cons j js ih =>
    cases σ with
    | nil => simp
    | cons s ss =>
      rw [machineLoad_cons]
      have hj : 0 ≤ j.proc := (h.job_valid (List.mem_cons_self ..)).1
      have hjs : IsValidInstance d js := ⟨h.1, fun k hk ↦ h.2 k (List.mem_cons_of_mem j hk)⟩
      refine add_nonneg ?_ (ih hjs ss)
      split_ifs <;> linarith

/-- Conservation of processing time across both machines: $L_1 + L_2 = T$. -/
theorem machineLoad_m1_add_machineLoad_m2 {J : List Job} {σ : List Machine}
    (hlen : σ.length = J.length) :
    machineLoad .m1 J σ + machineLoad .m2 J σ = totalProc J := by
  induction J generalizing σ with
  | nil =>
    cases σ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons j js ih =>
    cases σ with
    | nil => simp at hlen
    | cons s ss =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [machineLoad_cons, machineLoad_cons, totalProc_cons, ← ih hlen]
      cases s <;> simp <;> ring

/-- In any feasible schedule, machine $M_2$ processes only high-hierarchy jobs ($g_j = 2$),
so $L_2 \le T_2$. -/
theorem machineLoad_m2_le_totalProcHigh {d : ℝ} {J : List Job} (hval : IsValidInstance d J)
    {σ : List Machine} (hfeas : IsFeasibleSchedule J σ) :
    machineLoad .m2 J σ ≤ totalProcByHierarchy .high J := by
  induction J generalizing σ with
  | nil => simp
  | cons j js ih =>
    cases σ with
    | nil => simp [IsFeasibleSchedule] at hfeas
    | cons s ss =>
      have hj : 0 ≤ j.proc := (hval.job_valid (List.mem_cons_self ..)).1
      have hjs_val : IsValidInstance d js :=
        ⟨hval.1, fun k hk ↦ hval.2 k (List.mem_cons_of_mem j hk)⟩
      have hss_feas : IsFeasibleSchedule js ss :=
        ⟨by simpa using hfeas.1,
          fun k hkJ hkσ hlow ↦ hfeas.2 (k + 1) (Nat.succ_lt_succ hkJ) (Nat.succ_lt_succ hkσ) hlow⟩
      have ih_bound := ih hjs_val hss_feas
      rw [machineLoad_cons]
      cases hg : j.hierarchy
      · have hs : s = .m1 := hfeas.2 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hg
        rw [totalProcByHierarchy_cons_ne (by simp [hg]), hs]
        simp only [reduceCtorEq, ↓reduceIte, zero_add]
        exact ih_bound
      · rw [totalProcByHierarchy_cons_eq hg]
        cases s <;> simp <;> linarith

/-- In any feasible schedule, $T_1 \le L_1$. -/
theorem totalProcLow_le_machineLoad_m1 {d : ℝ} {J : List Job} (hval : IsValidInstance d J)
    {σ : List Machine} (hfeas : IsFeasibleSchedule J σ) :
    totalProcByHierarchy .low J ≤ machineLoad .m1 J σ := by
  have h1 := machineLoad_m1_add_machineLoad_m2 hfeas.1
  have h2 := totalProc_eq_add_hierarchy J
  have h3 := machineLoad_m2_le_totalProcHigh hval hfeas
  linarith

/-- Total early work $X = \min\{L_1, d\} + \min\{L_2, d\}$ of schedule `σ` on job list `J`. -/
def earlyWork (d : ℝ) (J : List Job) (σ : List Machine) : ℝ :=
  min (machineLoad .m1 J σ) d + min (machineLoad .m2 J σ) d

lemma earlyWork_def (d : ℝ) (J : List Job) (σ : List Machine) :
    earlyWork d J σ = min (machineLoad .m1 J σ) d + min (machineLoad .m2 J σ) d := by
  simp [earlyWork]

private lemma machineLoad_eq_filter_sum (m : Machine) {J : List Job} {σ : List Machine}
    (hlen : σ.length = J.length) :
    machineLoad m J σ =
      ∑ i ∈ Finset.univ.filter (fun i : Fin J.length ↦ σ.getD i.1 .m1 = m), (J[i.1]).proc := by
  induction J generalizing σ with
  | nil =>
    cases σ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons j js ih =>
    cases σ with
    | nil => simp at hlen
    | cons s ss =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [machineLoad_cons, ih hlen]
      simp only [Finset.sum_filter, List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.getElem_cons_zero,
        List.getElem_cons_succ, Fin.val_zero, Fin.val_succ]

/-- Bridge to `Scheduling.parallelEarlyWork` on `Machine` and `Fin J.length`. -/
theorem earlyWork_eq_parallelEarlyWork (d : ℝ) {J : List Job} {σ : List Machine}
    (hlen : σ.length = J.length) :
    earlyWork d J σ =
      Scheduling.parallelEarlyWork d
        (fun i : Fin J.length ↦ (J[i.1]).proc)
        (fun i : Fin J.length ↦ σ.getD i.1 .m1) := by
  rw [earlyWork_def, Scheduling.parallelEarlyWork_apply]
  have huniv : (Finset.univ : Finset Machine) = {.m1, .m2} := by
    ext m; cases m <;> simp
  rw [huniv, Finset.sum_pair (by decide), machineLoad_eq_filter_sum .m1 hlen,
    machineLoad_eq_filter_sum .m2 hlen]

lemma earlyWork_nonneg {d : ℝ} {J : List Job} (h : IsValidInstance d J) (σ : List Machine) :
    0 ≤ earlyWork d J σ := by
  rw [earlyWork_def]
  exact add_nonneg (le_min (machineLoad_nonneg .m1 h σ) h.1.le)
    (le_min (machineLoad_nonneg .m2 h σ) h.1.le)

lemma earlyWork_le_totalProc (d : ℝ) {J : List Job} {σ : List Machine}
    (hlen : σ.length = J.length) :
    earlyWork d J σ ≤ totalProc J := by
  rw [earlyWork_def, ← machineLoad_m1_add_machineLoad_m2 hlen]
  exact add_le_add (min_le_left _ _) (min_le_left _ _)

lemma earlyWork_le_two_mul_d (d : ℝ) (J : List Job) (σ : List Machine) :
    earlyWork d J σ ≤ 2 * d := by
  rw [earlyWork_def]
  linarith [min_le_right (machineLoad .m1 J σ) d, min_le_right (machineLoad .m2 J σ) d]

lemma earlyWork_eq_two_mul_d_of_le {d : ℝ} {J : List Job} {σ : List Machine}
    (h1 : d ≤ machineLoad .m1 J σ) (h2 : d ≤ machineLoad .m2 J σ) :
    earlyWork d J σ = 2 * d := by
  rw [earlyWork_def, min_eq_right h1, min_eq_right h2]
  ring

lemma earlyWork_eq_totalProc_of_le {d : ℝ} {J : List Job} {σ : List Machine}
    (hlen : σ.length = J.length) (h1 : machineLoad .m1 J σ ≤ d)
    (h2 : machineLoad .m2 J σ ≤ d) :
    earlyWork d J σ = totalProc J := by
  rw [earlyWork_def, min_eq_left h1, min_eq_left h2, machineLoad_m1_add_machineLoad_m2 hlen]

lemma earlyWork_eq_d_add_m2_of_lt {d : ℝ} {J : List Job} {σ : List Machine}
    (h1 : d ≤ machineLoad .m1 J σ) (h2 : machineLoad .m2 J σ ≤ d) :
    earlyWork d J σ = d + machineLoad .m2 J σ := by
  rw [earlyWork_def, min_eq_right h1, min_eq_left h2]

lemma earlyWork_eq_d_add_m1_of_lt {d : ℝ} {J : List Job} {σ : List Machine}
    (h1 : machineLoad .m1 J σ ≤ d) (h2 : d ≤ machineLoad .m2 J σ) :
    earlyWork d J σ = d + machineLoad .m1 J σ := by
  rw [earlyWork_def, min_eq_left h1, min_eq_right h2, add_comm]

/-! ### Optimal criterion value $C^{OPT}$ and Lemma 1 -/

private abbrev FeasibleAssign (J : List Job) :=
  { a : Fin J.length → Machine // ∀ i : Fin J.length, (J[i.1]).hierarchy = .low → a i = .m1 }

private noncomputable instance instFintypeFeasibleAssign (J : List Job) :
    Fintype (FeasibleAssign J) :=
  Subtype.fintype _

private instance instNonemptyFeasibleAssign (J : List Job) : Nonempty (FeasibleAssign J) :=
  ⟨⟨fun _ ↦ .m1, fun _ _ ↦ rfl⟩⟩

private lemma feasibleSchedule_ofFn {J : List Job} (a : FeasibleAssign J) :
    IsFeasibleSchedule J (List.ofFn a.1) := by
  refine ⟨List.length_ofFn, fun k hkJ _ hlow ↦ ?_⟩
  rw [List.getElem_ofFn]
  exact a.2 ⟨k, hkJ⟩ hlow

private lemma ofFn_getD_eq {J : List Job} {σ : List Machine} (hlen : σ.length = J.length) :
    List.ofFn (fun i : Fin J.length ↦ σ.getD i.1 .m1) = σ := by
  apply List.ext_getElem (by simp [hlen])
  intro k hk1 hk2
  simp [List.getD, hk2]

/-- Optimal offline criterion value
$C^{OPT}(d, J) = \max_{\sigma \text{ feasible}} X(d, J, \sigma)$. -/
noncomputable def optEarlyWork (d : ℝ) (J : List Job) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a : FeasibleAssign J ↦ earlyWork d J (List.ofFn a.1))

/-- Every feasible schedule achieves early work at most `optEarlyWork d J`. -/
theorem earlyWork_le_optEarlyWork {d : ℝ} {J : List Job} {σ : List Machine}
    (hfeas : IsFeasibleSchedule J σ) :
    earlyWork d J σ ≤ optEarlyWork d J := by
  let a : FeasibleAssign J :=
    ⟨fun i : Fin J.length ↦ σ.getD i.1 .m1, fun i hlow ↦ by
      have hi : i.1 < σ.length := by rw [hfeas.1]; exact i.2
      simp only [List.getD, hi, getElem?_pos, Option.getD_some]
      exact hfeas.2 i.1 i.2 hi hlow⟩
  have heq : List.ofFn a.1 = σ := ofFn_getD_eq hfeas.1
  rw [← heq]
  exact Finset.le_sup' (f := fun b : FeasibleAssign J ↦ earlyWork d J (List.ofFn b.1))
    (Finset.mem_univ a)

/-- There exists a feasible schedule attaining `optEarlyWork d J`. -/
theorem exists_feasible_earlyWork_eq_optEarlyWork (d : ℝ) (J : List Job) :
    ∃ σ : List Machine, IsFeasibleSchedule J σ ∧ earlyWork d J σ = optEarlyWork d J := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun b : FeasibleAssign J ↦ earlyWork d J (List.ofFn b.1))
  exact ⟨List.ofFn a.1, feasibleSchedule_ofFn a, ha.symm⟩

/-- Upper bound on `optEarlyWork d J` from a uniform upper bound over all feasible schedules. -/
theorem optEarlyWork_le_of_forall {d : ℝ} {J : List Job} {B : ℝ}
    (hB : ∀ σ : List Machine, IsFeasibleSchedule J σ → earlyWork d J σ ≤ B) :
    optEarlyWork d J ≤ B := by
  obtain ⟨σ, hfeas, heq⟩ := exists_feasible_earlyWork_eq_optEarlyWork d J
  rw [← heq]
  exact hB σ hfeas

theorem optEarlyWork_nonneg {d : ℝ} {J : List Job} (h : IsValidInstance d J) :
    0 ≤ optEarlyWork d J :=
  (earlyWork_nonneg h _).trans (earlyWork_le_optEarlyWork (isFeasibleSchedule_all_m1 J))

/-- Since machine $M_2$ can process only high-hierarchy jobs, $C^{OPT} \le d + T_2$. -/
theorem optEarlyWork_le_d_add_totalProcHigh {d : ℝ} {J : List Job} (hval : IsValidInstance d J) :
    optEarlyWork d J ≤ d + totalProcByHierarchy .high J := by
  refine optEarlyWork_le_of_forall fun σ hfeas ↦ ?_
  rw [earlyWork_def]
  have h1 : min (machineLoad .m1 J σ) d ≤ d := min_le_right _ _
  have h2 : min (machineLoad .m2 J σ) d ≤ totalProcByHierarchy .high J :=
    (min_le_left _ _).trans (machineLoad_m2_le_totalProcHigh hval hfeas)
  linarith

/-- **Lemma 1** (first inequality): $C^{OPT} \le \min\{T, 2d\}$. -/
theorem lemma1_optEarlyWork_le_min (d : ℝ) (J : List Job) :
    optEarlyWork d J ≤ min (totalProc J) (2 * d) := by
  obtain ⟨σ, hfeas, heq⟩ := exists_feasible_earlyWork_eq_optEarlyWork d J
  rw [← heq, earlyWork_eq_parallelEarlyWork d hfeas.1]
  have h := Scheduling.parallelEarlyWork_le_min_sum_card_nsmul d
    (fun i : Fin J.length ↦ (J[i.1]).proc)
    (fun i : Fin J.length ↦ σ.getD i.1 .m1)
  have hsum : ∀ L : List Job, (∑ i : Fin L.length, (L[i.1]).proc) = totalProc L := by
    intro L
    induction L with
    | nil => simp
    | cons j js ih =>
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ, totalProc_cons]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ih]
  have hcard : Fintype.card Machine • d = 2 * d := by
    rw [machine_card, nsmul_eq_mul]
    norm_num
  rwa [hsum J, hcard] at h

/-- **Lemma 1** (second inequality): $\min\{T, 2d\} \le d + T / 2$. -/
theorem lemma1_min_le_d_add_half_total (d T : ℝ) :
    min T (2 * d) ≤ d + T / 2 := by
  by_cases h : T ≤ 2 * d
  · rw [min_eq_left h]
    linarith
  · push Not at h
    rw [min_eq_right h.le]
    linarith

/-- **Lemma 1**: In $P2 \mid GoS, online, d_j = d \mid \max(X)$, the optimal criterion value
$C^{OPT}$ satisfies $C^{OPT} \le \min\{T, 2d\} \le d + T / 2$. -/
theorem lemma1 (d : ℝ) (J : List Job) :
    optEarlyWork d J ≤ min (totalProc J) (2 * d) ∧
      min (totalProc J) (2 * d) ≤ d + totalProc J / 2 :=
  ⟨lemma1_optEarlyWork_le_min d J, lemma1_min_le_d_add_half_total d (totalProc J)⟩

/-- Common optimality reduction used in Theorems 3, 5, 7, and 9: if $r \ge 1$ and either
(a) $\min\{L_1, L_2\} \ge d$, (b) $\max\{L_1, L_2\} \le d$, or (c) $L_1 > d > L_2$ with
$L_2 = T_2$, then $C^{OPT} \le r \cdot X(d, J, \sigma)$. -/
theorem competitiveRatio_reduction_of_schedule {d r : ℝ} {J : List Job} {σ : List Machine}
    (hval : IsValidInstance d J) (hfeas : IsFeasibleSchedule J σ) (hr : 1 ≤ r)
    (hmain :
      (machineLoad .m1 J σ > d ∧ machineLoad .m2 J σ < d ∧
        machineLoad .m2 J σ < totalProcByHierarchy .high J →
        optEarlyWork d J ≤ r * earlyWork d J σ) ∧
      (machineLoad .m2 J σ > d ∧ machineLoad .m1 J σ < d →
        optEarlyWork d J ≤ r * earlyWork d J σ)) :
    optEarlyWork d J ≤ r * earlyWork d J σ := by
  have hew_nonneg : 0 ≤ earlyWork d J σ := earlyWork_nonneg hval σ
  have hone : earlyWork d J σ ≤ r * earlyWork d J σ := by nlinarith
  by_cases h1ge : d ≤ machineLoad .m1 J σ
  · by_cases h2ge : d ≤ machineLoad .m2 J σ
    · have hopt : optEarlyWork d J ≤ 2 * d :=
        (lemma1_optEarlyWork_le_min d J).trans (min_le_right _ _)
      rw [earlyWork_eq_two_mul_d_of_le h1ge h2ge] at hone ⊢
      linarith
    · push Not at h2ge
      by_cases h1eq : machineLoad .m1 J σ = d
      · have hopt : optEarlyWork d J ≤ totalProc J :=
          (lemma1_optEarlyWork_le_min d J).trans (min_le_left _ _)
        rw [earlyWork_eq_totalProc_of_le hfeas.1 h1eq.le h2ge.le] at hone ⊢
        linarith
      · have h1gt : d < machineLoad .m1 J σ := lt_of_le_of_ne h1ge (Ne.symm h1eq)
        have h2leT2 : machineLoad .m2 J σ ≤ totalProcByHierarchy .high J :=
          machineLoad_m2_le_totalProcHigh hval hfeas
        by_cases h2eqT2 : machineLoad .m2 J σ = totalProcByHierarchy .high J
        · have hopt : optEarlyWork d J ≤ d + totalProcByHierarchy .high J :=
            optEarlyWork_le_d_add_totalProcHigh hval
          have hew : earlyWork d J σ = d + totalProcByHierarchy .high J := by
            rw [earlyWork_eq_d_add_m2_of_lt h1gt.le h2ge.le, h2eqT2]
          rw [hew] at hone ⊢
          linarith
        · exact hmain.1 ⟨h1gt, h2ge, lt_of_le_of_ne h2leT2 h2eqT2⟩
  · push Not at h1ge
    by_cases h2le : machineLoad .m2 J σ ≤ d
    · have hopt : optEarlyWork d J ≤ totalProc J :=
        (lemma1_optEarlyWork_le_min d J).trans (min_le_left _ _)
      rw [earlyWork_eq_totalProc_of_le hfeas.1 h1ge.le h2le] at hone ⊢
      linarith
    · push Not at h2le
      exact hmain.2 ⟨h2le, h1ge⟩

/-! ### Online and semi-online algorithm interfaces and competitive ratio -/

/-- A deterministic online scheduling algorithm for $P2 \mid GoS, online, d_j = d \mid \max(X)$:
for any due date `d` and job sequence `J`, it produces a feasible schedule `assign d J`
without anticipating future jobs (`(assign d (J₁ ++ J₂)).take J₁.length = assign d J₁`). -/
structure OnlineAlgorithm where
  /-- Schedule produced for due date `d` and arriving job list `J`. -/
  assign : ℝ → List Job → List Machine
  /-- Every produced schedule respects the hierarchy constraint. -/
  feasible : ∀ d J, IsFeasibleSchedule J (assign d J)
  /-- Non-anticipativity: decisions on prefix `J₁` do not depend on subsequent jobs `J₂`. -/
  nonanticipative : ∀ d J₁ J₂, (assign d (J₁ ++ J₂)).take J₁.length = assign d J₁

private def runStateMachine {S : Type*} (step : ℝ → S → Job → Machine × S) :
    ℝ → S → List Job → List Machine × S
  | _, s, [] => ([], s)
  | d, s, j :: js =>
    let res := step d s j
    let rest := runStateMachine step d res.2 js
    (res.1 :: rest.1, rest.2)

private lemma runStateMachine_length {S : Type*} (step : ℝ → S → Job → Machine × S)
    (d : ℝ) (s : S) (J : List Job) :
    (runStateMachine step d s J).1.length = J.length := by
  induction J generalizing s with
  | nil => simp [runStateMachine]
  | cons j js ih => simp [runStateMachine, ih]

private lemma runStateMachine_append {S : Type*} (step : ℝ → S → Job → Machine × S)
    (d : ℝ) (s : S) (J₁ J₂ : List Job) :
    runStateMachine step d s (J₁ ++ J₂) =
      let r₁ := runStateMachine step d s J₁
      let r₂ := runStateMachine step d r₁.2 J₂
      (r₁.1 ++ r₂.1, r₂.2) := by
  induction J₁ generalizing s with
  | nil => simp [runStateMachine]
  | cons j js ih => simp [runStateMachine, ih]

private lemma runStateMachine_feasible {S : Type*} (step : ℝ → S → Job → Machine × S)
    (hstep : ∀ d s j, j.hierarchy = .low → (step d s j).1 = .m1)
    (d : ℝ) (s : S) (J : List Job) :
    IsFeasibleSchedule J (runStateMachine step d s J).1 := by
  induction J generalizing s with
  | nil => exact isFeasibleSchedule_nil
  | cons j js ih =>
    simp only [runStateMachine]
    exact isFeasibleSchedule_cons (hstep d s j) (ih _)

/-- Construct a non-anticipative `OnlineAlgorithm` from a deterministic state machine
`(init, step)`. -/
def OnlineAlgorithm.ofStateMachine {S : Type*} (init : ℝ → S)
    (step : ℝ → S → Job → Machine × S)
    (hstep : ∀ d s j, j.hierarchy = .low → (step d s j).1 = .m1) :
    OnlineAlgorithm where
  assign d J := (runStateMachine step d (init d) J).1
  feasible d J := runStateMachine_feasible step hstep d (init d) J
  nonanticipative d J₁ J₂ := by
    rw [runStateMachine_append]
    simp [runStateMachine_length]

@[simp]
lemma OnlineAlgorithm.ofStateMachine_assign_nil {S : Type*} (init : ℝ → S)
    (step : ℝ → S → Job → Machine × S)
    (hstep : ∀ d s j, j.hierarchy = .low → (step d s j).1 = .m1) (d : ℝ) :
    (OnlineAlgorithm.ofStateMachine init step hstep).assign d [] = [] := by
  simp [OnlineAlgorithm.ofStateMachine, runStateMachine]

@[simp]
lemma OnlineAlgorithm.ofStateMachine_assign_cons {S : Type*} (init : ℝ → S)
    (step : ℝ → S → Job → Machine × S)
    (hstep : ∀ d s j, j.hierarchy = .low → (step d s j).1 = .m1)
    (d : ℝ) (j : Job) (js : List Job) :
    (OnlineAlgorithm.ofStateMachine init step hstep).assign d (j :: js) =
      (step d (init d) j).1 ::
        (OnlineAlgorithm.ofStateMachine (fun d' ↦ (step d' (init d') j).2) step hstep).assign
          d js := by
  simp [OnlineAlgorithm.ofStateMachine, runStateMachine]

/-- A semi-online algorithm knowing the total processing time $T$ in advance
($P2 \mid GoS, online, d_j = d, T \mid \max(X)$). -/
structure SemiOnlineTotalAlgorithm where
  /-- Schedule produced given due date `d`, known total processing time `T`, and job list `J`. -/
  assign : ℝ → ℝ → List Job → List Machine
  /-- Every produced schedule respects the hierarchy constraint. -/
  feasible : ∀ d T J, IsFeasibleSchedule J (assign d T J)
  /-- Non-anticipativity in the arriving job sequence for fixed `(d, T)`. -/
  nonanticipative : ∀ d T J₁ J₂, (assign d T (J₁ ++ J₂)).take J₁.length = assign d T J₁

/-- Construct a `SemiOnlineTotalAlgorithm` from a state machine parameterized by `(d, T)`. -/
def SemiOnlineTotalAlgorithm.ofStateMachine {S : Type*} (init : ℝ → ℝ → S)
    (step : ℝ → ℝ → S → Job → Machine × S)
    (hstep : ∀ d T s j, j.hierarchy = .low → (step d T s j).1 = .m1) :
    SemiOnlineTotalAlgorithm where
  assign d T J := (runStateMachine (fun _ s j ↦ step d T s j) d (init d T) J).1
  feasible d T J :=
    runStateMachine_feasible (fun _ s j ↦ step d T s j) (fun _ s j ↦ hstep d T s j) d (init d T) J
  nonanticipative d T J₁ J₂ := by
    rw [runStateMachine_append]
    simp [runStateMachine_length]

@[simp]
lemma SemiOnlineTotalAlgorithm.ofStateMachine_assign_nil {S : Type*} (init : ℝ → ℝ → S)
    (step : ℝ → ℝ → S → Job → Machine × S)
    (hstep : ∀ d T s j, j.hierarchy = .low → (step d T s j).1 = .m1) (d T : ℝ) :
    (SemiOnlineTotalAlgorithm.ofStateMachine init step hstep).assign d T [] = [] := by
  simp [SemiOnlineTotalAlgorithm.ofStateMachine, runStateMachine]

@[simp]
lemma SemiOnlineTotalAlgorithm.ofStateMachine_assign_cons {S : Type*} (init : ℝ → ℝ → S)
    (step : ℝ → ℝ → S → Job → Machine × S)
    (hstep : ∀ d T s j, j.hierarchy = .low → (step d T s j).1 = .m1)
    (d T : ℝ) (j : Job) (js : List Job) :
    (SemiOnlineTotalAlgorithm.ofStateMachine init step hstep).assign d T (j :: js) =
      (step d T (init d T) j).1 ::
        (SemiOnlineTotalAlgorithm.ofStateMachine
          (fun d' T' ↦ (step d' T' (init d' T') j).2) step hstep).assign d T js := by
  simp [SemiOnlineTotalAlgorithm.ofStateMachine, runStateMachine]

/-- A semi-online algorithm knowing the maximum processing time $p_{\max}$ in advance
($P2 \mid GoS, online, d_j = d, p_{\max} \mid \max(X)$). -/
structure SemiOnlineMaxAlgorithm where
  /-- Schedule produced given due date `d`, known maximum processing time `pmax`, and jobs `J`. -/
  assign : ℝ → ℝ → List Job → List Machine
  /-- Every produced schedule respects the hierarchy constraint. -/
  feasible : ∀ d pmax J, IsFeasibleSchedule J (assign d pmax J)
  /-- Non-anticipativity in the arriving job sequence for fixed `(d, pmax)`. -/
  nonanticipative : ∀ d pmax J₁ J₂,
    (assign d pmax (J₁ ++ J₂)).take J₁.length = assign d pmax J₁

/-- A semi-online algorithm knowing the maximum processing time $p_{\max, k}$ together with the
hierarchy $k \in \{1, 2\}$ of the longest job
($P2 \mid GoS, online, d_j = d, p_{\max, k} \mid \max(X)$). -/
structure SemiOnlineMaxHierarchyAlgorithm where
  /-- Schedule produced given due date `d`, known maximum processing time `pmax`, and jobs `J`. -/
  assign : ℝ → ℝ → List Job → List Machine
  /-- Every produced schedule respects the hierarchy constraint. -/
  feasible : ∀ d pmax J, IsFeasibleSchedule J (assign d pmax J)
  /-- Non-anticipativity in the arriving job sequence for fixed `(d, pmax)`. -/
  nonanticipative : ∀ d pmax J₁ J₂,
    (assign d pmax (J₁ ++ J₂)).take J₁.length = assign d pmax J₁

/-- Construct a `SemiOnlineMaxHierarchyAlgorithm` from a state machine parameterized by
`(d, pmax)`. -/
def SemiOnlineMaxHierarchyAlgorithm.ofStateMachine {S : Type*} (init : ℝ → ℝ → S)
    (step : ℝ → ℝ → S → Job → Machine × S)
    (hstep : ∀ d pmax s j, j.hierarchy = .low → (step d pmax s j).1 = .m1) :
    SemiOnlineMaxHierarchyAlgorithm where
  assign d pmax J := (runStateMachine (fun _ s j ↦ step d pmax s j) d (init d pmax) J).1
  feasible d pmax J :=
    runStateMachine_feasible (fun _ s j ↦ step d pmax s j)
      (fun _ s j ↦ hstep d pmax s j) d (init d pmax) J
  nonanticipative d pmax J₁ J₂ := by
    rw [runStateMachine_append]
    simp [runStateMachine_length]

@[simp]
lemma SemiOnlineMaxHierarchyAlgorithm.ofStateMachine_assign_nil {S : Type*} (init : ℝ → ℝ → S)
    (step : ℝ → ℝ → S → Job → Machine × S)
    (hstep : ∀ d pmax s j, j.hierarchy = .low → (step d pmax s j).1 = .m1) (d pmax : ℝ) :
    (SemiOnlineMaxHierarchyAlgorithm.ofStateMachine init step hstep).assign d pmax [] = [] := by
  simp [SemiOnlineMaxHierarchyAlgorithm.ofStateMachine, runStateMachine]

@[simp]
lemma SemiOnlineMaxHierarchyAlgorithm.ofStateMachine_assign_cons {S : Type*} (init : ℝ → ℝ → S)
    (step : ℝ → ℝ → S → Job → Machine × S)
    (hstep : ∀ d pmax s j, j.hierarchy = .low → (step d pmax s j).1 = .m1)
    (d pmax : ℝ) (j : Job) (js : List Job) :
    (SemiOnlineMaxHierarchyAlgorithm.ofStateMachine init step hstep).assign d pmax (j :: js) =
      (step d pmax (init d pmax) j).1 ::
        (SemiOnlineMaxHierarchyAlgorithm.ofStateMachine
          (fun d' pmax' ↦ (step d' pmax' (init d' pmax') j).2) step hstep).assign
          d pmax js := by
  simp [SemiOnlineMaxHierarchyAlgorithm.ofStateMachine, runStateMachine]

/-- Valid instance for $P2 \mid GoS, online, d_j = d, T \mid \max(X)$: total processing time
equals `T`. -/
def IsValidTotalInstance (d T : ℝ) (J : List Job) : Prop :=
  IsValidInstance d J ∧ totalProc J = T

lemma isValidTotalInstance_iff (d T : ℝ) (J : List Job) :
    IsValidTotalInstance d T J ↔ IsValidInstance d J ∧ totalProc J = T := by
  simp [IsValidTotalInstance]

/-- Valid instance for $P2 \mid GoS, online, d_j = d, p_{\max} \mid \max(X)$: every job has
$p_j \le p_{\max} \le d$ and at least one job attains $p_j = p_{\max}$. -/
def IsValidMaxInstance (d pmax : ℝ) (J : List Job) : Prop :=
  IsValidInstance d J ∧ pmax ≤ d ∧ (∀ j ∈ J, j.proc ≤ pmax) ∧ ∃ j ∈ J, j.proc = pmax

lemma isValidMaxInstance_iff (d pmax : ℝ) (J : List Job) :
    IsValidMaxInstance d pmax J ↔
      IsValidInstance d J ∧ pmax ≤ d ∧ (∀ j ∈ J, j.proc ≤ pmax) ∧ ∃ j ∈ J, j.proc = pmax := by
  simp [IsValidMaxInstance]

/-- Valid instance for $P2 \mid GoS, online, d_j = d, p_{\max, k} \mid \max(X)$: every job has
$p_j \le p_{\max} \le d$ and at least one job of hierarchy `k` attains $p_j = p_{\max}$. -/
def IsValidMaxHierarchyInstance (k : Hierarchy) (d pmax : ℝ) (J : List Job) : Prop :=
  IsValidInstance d J ∧ pmax ≤ d ∧ (∀ j ∈ J, j.proc ≤ pmax) ∧
    ∃ j ∈ J, j.hierarchy = k ∧ j.proc = pmax

lemma isValidMaxHierarchyInstance_iff (k : Hierarchy) (d pmax : ℝ) (J : List Job) :
    IsValidMaxHierarchyInstance k d pmax J ↔
      IsValidInstance d J ∧ pmax ≤ d ∧ (∀ j ∈ J, j.proc ≤ pmax) ∧
        ∃ j ∈ J, j.hierarchy = k ∧ j.proc = pmax := by
  simp [IsValidMaxHierarchyInstance]

/-- An online algorithm `alg` has competitive ratio at most `r` on pure online instances if
$C^{OPT}(d, J) \le r \cdot C^{alg}(d, J)$ for every valid instance `(d, J)`. -/
def HasCompetitiveRatioAtMost (alg : OnlineAlgorithm) (r : ℝ) : Prop :=
  ∀ d J, IsValidInstance d J → optEarlyWork d J ≤ r * earlyWork d J (alg.assign d J)

lemma hasCompetitiveRatioAtMost_iff (alg : OnlineAlgorithm) (r : ℝ) :
    HasCompetitiveRatioAtMost alg r ↔
      ∀ d J, IsValidInstance d J → optEarlyWork d J ≤ r * earlyWork d J (alg.assign d J) := by
  simp [HasCompetitiveRatioAtMost]

/-- An online algorithm `alg` has competitive ratio at least `δ` on pure online instances if
every valid upper bound `r` satisfies `δ ≤ r`. -/
def HasCompetitiveRatioAtLeast (alg : OnlineAlgorithm) (δ : ℝ) : Prop :=
  ∀ r : ℝ, HasCompetitiveRatioAtMost alg r → δ ≤ r

lemma hasCompetitiveRatioAtLeast_iff (alg : OnlineAlgorithm) (δ : ℝ) :
    HasCompetitiveRatioAtLeast alg δ ↔ ∀ r : ℝ, HasCompetitiveRatioAtMost alg r → δ ≤ r := by
  simp [HasCompetitiveRatioAtLeast]

end Papers.arxiv_2209_08704
