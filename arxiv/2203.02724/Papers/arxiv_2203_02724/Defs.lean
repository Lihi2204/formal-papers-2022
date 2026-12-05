module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuto Mitsunobu, Reiji Suda, Vorapong
   Suppakitpaisarn, "Worst-Case Analysis of LPT Scheduling on Small Number of Non-Identical
   Processors", arXiv:2203.02724, https://arxiv.org/abs/2203.02724. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Processor Scheduling Instances, LPT Schedules, and Normalization

This module formalizes the scheduling model `Q || C_max`, the Longest Processing Time (LPT)
algorithm, optimal and worst-case LPT makespans, approximation ratio `ρ_I`, minimality
(Definition 1), domination (Definition 2), and WLOG normalization from Sections 1–2 of
Mitsunobu–Suda–Suppakitpaisarn (`arXiv:2203.02724`).

## Main definitions

* `Papers.arxiv_2203_02724.Instance`: a uniform-processor scheduling instance
  `I = (m, n, s, t)`.
* `Papers.arxiv_2203_02724.makespan`, `optMakespan`, `IsOptimal`: makespan and optimality.
* `Papers.arxiv_2203_02724.IsLPTSchedule`, `IsLPTOrdered`, `lptMakespan`, `approxRatio`:
  valid LPT schedules (allowing arbitrary tie-breaking), worst-case LPT makespan, and
  approximation ratio `ρ_I = LPT(I) / OPT(I)`.
* `Papers.arxiv_2203_02724.IsMinimal`: minimality (Definition 1 of `arXiv:2203.02724`).
* `Papers.arxiv_2203_02724.Dominates`: processor domination (Definition 2 of
  `arXiv:2203.02724`).
* `Papers.arxiv_2203_02724.IsNormalized`: normalized instance with `OPT(I) = 1`, antitone
  speeds and task sizes, and `t(n) = 1`.

## Main results

* `Papers.arxiv_2203_02724.exists_optAssignment_antitone`: existence of an optimal schedule
  with non-increasing processor workloads when speeds are non-increasing.
* `Papers.arxiv_2203_02724.exists_minimal_of_approxRatio_gt`: any instance exceeding a bound
  `B` yields a minimal instance of no larger size exceeding `B`.
* `Papers.arxiv_2203_02724.exists_canonical_minimal`: WLOG normalization of any minimal
  instance preserving `IsMinimal` and `approxRatio`, together with canonical LPT and optimal
  schedules.
-/

public section

namespace Papers.arxiv_2203_02724

/-- An instance `I = (m, n, s, t)` of makespan minimization on `m` uniform processors and `n`
tasks (Section 2.1 of `arXiv:2203.02724`). -/
@[ext]
structure Instance (m n : ℕ) where
  /-- Speed `s(p) > 0` of processor `p`. -/
  speed : Fin m → ℝ
  /-- Size `t(i) ≥ 0` of task `i`. -/
  size : Fin n → ℝ
  /-- Every processor has strictly positive speed. -/
  speed_pos : ∀ p, 0 < speed p
  /-- Every task has nonnegative size. -/
  size_nonneg : ∀ i, 0 ≤ size i

/-- The set of tasks `T_I(p) = {i | A(i) = p}` assigned to processor `p` under schedule `A`. -/
def taskSet {m n : ℕ} (A : Fin n → Fin m) (p : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ A i = p)

/-- The workload `w_I(p) = ∑_{i ∈ T_I(p)} t(i)` assigned to processor `p` under `A`. -/
def workload {m n : ℕ} (I : Instance m n) (A : Fin n → Fin m) (p : Fin m) : ℝ :=
  ∑ i ∈ taskSet A p, I.size i

/-- The completion time `w_I(p) / s(p)` of processor `p` under schedule `A`. -/
noncomputable def completionTime {m n : ℕ} (I : Instance m n) (A : Fin n → Fin m) (p : Fin m) :
    ℝ :=
  workload I A p / I.speed p

/-- The makespan `max_p (w_I(p) / s(p))` of schedule `A` (and `0` when `m = 0`). -/
noncomputable def makespan {m n : ℕ} (I : Instance m n) (A : Fin n → Fin m) : ℝ :=
  if h : 0 < m then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (completionTime I A)
  else 0

/-- The optimal makespan `OPT(I) = min_A makespan I A` (and `0` when `m = 0`). -/
noncomputable def optMakespan {m n : ℕ} (I : Instance m n) : ℝ :=
  if h : 0 < m then
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨fun _ ↦ ⟨0, h⟩⟩) (makespan I)
  else 0

/-- A schedule `A` is optimal for `I` if its makespan attains `OPT(I)`. -/
def IsOptimal {m n : ℕ} (I : Instance m n) (A : Fin n → Fin m) : Prop :=
  makespan I A = optMakespan I

/-- The workload of processor `p` accumulated from tasks strictly preceding step `k` in task
order `σ`. -/
def prefixWorkload {m n : ℕ} (I : Instance m n) (A : Fin n → Fin m)
    (σ : Equiv.Perm (Fin n)) (k : Fin n) (p : Fin m) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k ∧ A (σ j) = p), I.size (σ j)

/-- Schedule `A` is produced by the LPT algorithm processing tasks in order `σ` (Section 1 of
`arXiv:2203.02724`): `σ` orders tasks by non-increasing size, and at each step `k`, task `σ k`
is assigned to a processor minimizing the resulting completion time. -/
def IsLPTScheduleWith {m n : ℕ} (I : Instance m n) (A : Fin n → Fin m)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  Antitone (I.size ∘ σ) ∧
    ∀ (k : Fin n) (p : Fin m),
      (prefixWorkload I A σ k (A (σ k)) + I.size (σ k)) / I.speed (A (σ k)) ≤
        (prefixWorkload I A σ k p + I.size (σ k)) / I.speed p

/-- Schedule `A` is a valid LPT schedule for `I` (for some non-increasing task order and some
tie-breaking choices). -/
def IsLPTSchedule {m n : ℕ} (I : Instance m n) (A : Fin n → Fin m) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), IsLPTScheduleWith I A σ

/-- Schedule `A` is a valid LPT schedule processing tasks in index order `0, 1, …, n - 1`. -/
def IsLPTOrdered {m n : ℕ} (I : Instance m n) (A : Fin n → Fin m) : Prop :=
  IsLPTScheduleWith I A (Equiv.refl (Fin n))

/-- The worst-case LPT makespan `LPT(I)` over all valid LPT schedules of `I`. -/
noncomputable def lptMakespan {m n : ℕ} (I : Instance m n) : ℝ :=
  sSup (makespan I '' {A : Fin n → Fin m | IsLPTSchedule I A})

/-- The approximation ratio `ρ_I = LPT(I) / OPT(I)`. -/
noncomputable def approxRatio {m n : ℕ} (I : Instance m n) : ℝ :=
  lptMakespan I / optMakespan I

/-- An instance `I = (m, n, s, t)` is minimal (Definition 1 of `arXiv:2203.02724`) if `m, n > 0`,
`OPT(I) > 0`, and every smaller instance `J = (m', n', s', t')` with `m' ≤ m`, `n' ≤ n`,
`(m', n') ≠ (m, n)`, `m', n' > 0`, and `OPT(J) > 0` satisfies `ρ_J < ρ_I`. -/
def IsMinimal {m n : ℕ} (I : Instance m n) : Prop :=
  0 < m ∧ 0 < n ∧ 0 < optMakespan I ∧
    ∀ (m' n' : ℕ), m' ≤ m → n' ≤ n → (m', n') ≠ (m, n) →
      ∀ (J : Instance m' n'), 0 < m' → 0 < n' → 0 < optMakespan J →
        approxRatio J < approxRatio I

/-- An instance `I = (m, n, s, t)` is normalized if `m, n > 0`, `OPT(I) = 1`, speeds and task
sizes are non-increasing, and the smallest task has size `t(n) = 1` (Section 2.1 of
`arXiv:2203.02724`). -/
def IsNormalized {m n : ℕ} (I : Instance m n) : Prop :=
  0 < m ∧ ∃ hn : 0 < n, optMakespan I = 1 ∧ Antitone I.speed ∧ Antitone I.size ∧
    I.size ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 1

/-- The set `T'_I(p) = T_I(p) \ {n}` of tasks assigned to processor `p` by LPT schedule `A`
excluding the final task `n - 1` (Section 2.1 of `arXiv:2203.02724`). -/
def lptWithoutLast {m n : ℕ} (A : Fin n → Fin m) (p : Fin m) : Finset (Fin n) :=
  (taskSet A p).filter (fun i ↦ i.val + 1 < n)

/-- The workload `w'_I(p) = ∑_{i ∈ T'_I(p)} t(i)` of processor `p` in the LPT schedule before
assigning the final task (Section 2.1 of `arXiv:2203.02724`). -/
def workloadWithoutLast {m n : ℕ} (I : Instance m n) (A : Fin n → Fin m) (p : Fin m) : ℝ :=
  ∑ i ∈ lptWithoutLast A p, I.size i

/-- Processor `p` dominates processor `q` (Definition 2 of `arXiv:2203.02724`) if `s(p) ≤ s(q)`
and there is a map `f : T*_I(q) → T'_I(p)` with `∑_{f(j) = i} t(j) ≤ t(i)` for every
`i ∈ T'_I(p)`. -/
def Dominates {m n : ℕ} (I : Instance m n) (A A_opt : Fin n → Fin m) (p q : Fin m) : Prop :=
  I.speed p ≤ I.speed q ∧
    ∃ f : Fin n → Fin n,
      (∀ j ∈ taskSet A_opt q, f j ∈ lptWithoutLast A p) ∧
      (∀ i ∈ lptWithoutLast A p,
        ∑ j ∈ (taskSet A_opt q).filter (fun j ↦ f j = i), I.size j ≤ I.size i)

/-- Reindex the tasks of an instance by a permutation `σ`. -/
def Instance.reindexTasks {m n : ℕ} (I : Instance m n) (σ : Equiv.Perm (Fin n)) :
    Instance m n where
  speed := I.speed
  size := I.size ∘ σ
  speed_pos := I.speed_pos
  size_nonneg i := I.size_nonneg (σ i)

/-- Reindex the processors of an instance by a permutation `π`. -/
def Instance.reindexProcs {m n : ℕ} (I : Instance m n) (π : Equiv.Perm (Fin m)) :
    Instance m n where
  speed := I.speed ∘ π
  size := I.size
  speed_pos p := I.speed_pos (π p)
  size_nonneg := I.size_nonneg

/-- Scale processor speeds by `c_s > 0` and task sizes by `c_t > 0`. -/
def Instance.scale {m n : ℕ} (I : Instance m n) {c_s c_t : ℝ} (hcs : 0 < c_s)
    (hct : 0 < c_t) : Instance m n where
  speed p := c_s * I.speed p
  size i := c_t * I.size i
  speed_pos p := mul_pos hcs (I.speed_pos p)
  size_nonneg i := mul_nonneg hct.le (I.size_nonneg i)

section BasicAPI

variable {m n : ℕ}

/-- Semantic characterization of `workload` as a sum over `taskSet`. -/
theorem workload_eq_sum (I : Instance m n) (A : Fin n → Fin m) (p : Fin m) :
    workload I A p = ∑ i ∈ taskSet A p, I.size i := by rfl

/-- Semantic characterization of `workloadWithoutLast` as a sum over `lptWithoutLast`. -/
theorem workloadWithoutLast_eq_sum (I : Instance m n) (A : Fin n → Fin m) (p : Fin m) :
    workloadWithoutLast I A p = ∑ i ∈ lptWithoutLast A p, I.size i := by rfl

/-- Semantic characterization of `completionTime` as `workload / speed`. -/
theorem completionTime_eq_div (I : Instance m n) (A : Fin n → Fin m) (p : Fin m) :
    completionTime I A p = workload I A p / I.speed p := by rfl

/-- Semantic characterization of `approxRatio` as `lptMakespan / optMakespan`. -/
theorem approxRatio_eq_div (I : Instance m n) :
    approxRatio I = lptMakespan I / optMakespan I := by rfl

/-- Semantic characterization of `IsOptimal`. -/
theorem isOptimal_iff (I : Instance m n) (A : Fin n → Fin m) :
    IsOptimal I A ↔ makespan I A = optMakespan I := by rfl

/-- Semantic characterization of `IsLPTSchedule`. -/
theorem isLPTSchedule_iff (I : Instance m n) (A : Fin n → Fin m) :
    IsLPTSchedule I A ↔ ∃ σ : Equiv.Perm (Fin n), IsLPTScheduleWith I A σ := by rfl

/-- Semantic characterization of `IsLPTScheduleWith`. -/
theorem isLPTScheduleWith_iff (I : Instance m n) (A : Fin n → Fin m)
    (σ : Equiv.Perm (Fin n)) :
    IsLPTScheduleWith I A σ ↔
      Antitone (I.size ∘ σ) ∧
        ∀ (k : Fin n) (p : Fin m),
          (prefixWorkload I A σ k (A (σ k)) + I.size (σ k)) / I.speed (A (σ k)) ≤
            (prefixWorkload I A σ k p + I.size (σ k)) / I.speed p := by rfl

/-- Semantic formula for `prefixWorkload`. -/
theorem prefixWorkload_eq_sum (I : Instance m n) (A : Fin n → Fin m)
    (σ : Equiv.Perm (Fin n)) (k : Fin n) (p : Fin m) :
    prefixWorkload I A σ k p =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k ∧ A (σ j) = p), I.size (σ j) := by rfl

/-- Semantic characterization of `IsLPTOrdered`. -/
theorem isLPTOrdered_iff (I : Instance m n) (A : Fin n → Fin m) :
    IsLPTOrdered I A ↔
      Antitone I.size ∧
        ∀ (k : Fin n) (p : Fin m),
          (prefixWorkload I A (Equiv.refl (Fin n)) k (A k) + I.size k) / I.speed (A k) ≤
            (prefixWorkload I A (Equiv.refl (Fin n)) k p + I.size k) / I.speed p := by rfl

/-- Semantic characterization of `IsMinimal`. -/
theorem isMinimal_iff (I : Instance m n) :
    IsMinimal I ↔
      0 < m ∧ 0 < n ∧ 0 < optMakespan I ∧
        ∀ (m' n' : ℕ), m' ≤ m → n' ≤ n → (m', n') ≠ (m, n) →
          ∀ (J : Instance m' n'), 0 < m' → 0 < n' → 0 < optMakespan J →
            approxRatio J < approxRatio I := by rfl

/-- Semantic characterization of `IsNormalized`. -/
theorem isNormalized_iff (I : Instance m n) :
    IsNormalized I ↔
      0 < m ∧ ∃ hn : 0 < n, optMakespan I = 1 ∧ Antitone I.speed ∧ Antitone I.size ∧
        I.size ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 1 := by rfl

/-- Semantic characterization of `Dominates`. -/
theorem dominates_iff (I : Instance m n) (A A_opt : Fin n → Fin m) (p q : Fin m) :
    Dominates I A A_opt p q ↔
      I.speed p ≤ I.speed q ∧
        ∃ f : Fin n → Fin n,
          (∀ j ∈ taskSet A_opt q, f j ∈ lptWithoutLast A p) ∧
          (∀ i ∈ lptWithoutLast A p,
            ∑ j ∈ (taskSet A_opt q).filter (fun j ↦ f j = i), I.size j ≤ I.size i) := by rfl

/-- Any ordered LPT schedule is a valid LPT schedule. -/
theorem IsLPTOrdered.toIsLPTSchedule {I : Instance m n} {A : Fin n → Fin m}
    (h : IsLPTOrdered I A) : IsLPTSchedule I A :=
  ⟨Equiv.refl (Fin n), h⟩

/-- Monotonicity: each task assigned to processor `p` has size at most `workload I A p`. -/
theorem size_le_workload (I : Instance m n) (A : Fin n → Fin m) {p : Fin m} {j : Fin n}
    (hj : j ∈ taskSet A p) : I.size j ≤ workload I A p :=
  Finset.single_le_sum (fun i _ ↦ I.size_nonneg i) hj

/-- If `lptWithoutLast A p = ∅`, then `workloadWithoutLast I A p = 0`. -/
theorem workloadWithoutLast_eq_zero_of_empty (I : Instance m n) (A : Fin n → Fin m) {p : Fin m}
    (hemp : lptWithoutLast A p = ∅) : workloadWithoutLast I A p = 0 := by
  simp [workloadWithoutLast, hemp]

/-- If `taskSet A p = ∅`, then `workload I A p = 0`. -/
theorem workload_eq_zero_of_empty (I : Instance m n) (A : Fin n → Fin m) {p : Fin m}
    (hemp : taskSet A p = ∅) : workload I A p = 0 := by
  simp [workload, hemp]

@[simp]
theorem mem_taskSet {A : Fin n → Fin m} {p : Fin m} {i : Fin n} :
    i ∈ taskSet A p ↔ A i = p := by
  simp [taskSet]

@[simp]
theorem mem_lptWithoutLast {A : Fin n → Fin m} {p : Fin m} {i : Fin n} :
    i ∈ lptWithoutLast A p ↔ A i = p ∧ i.val + 1 < n := by
  simp [lptWithoutLast, taskSet]

theorem workload_nonneg (I : Instance m n) (A : Fin n → Fin m) (p : Fin m) :
    0 ≤ workload I A p :=
  Finset.sum_nonneg fun i _ ↦ I.size_nonneg i

theorem workloadWithoutLast_nonneg (I : Instance m n) (A : Fin n → Fin m) (p : Fin m) :
    0 ≤ workloadWithoutLast I A p :=
  Finset.sum_nonneg fun i _ ↦ I.size_nonneg i

theorem completionTime_nonneg (I : Instance m n) (A : Fin n → Fin m) (p : Fin m) :
    0 ≤ completionTime I A p :=
  div_nonneg (workload_nonneg I A p) (I.speed_pos p).le

/-- The sum of workloads across all processors equals the sum of all task sizes. -/
theorem sum_workload (I : Instance m n) (A : Fin n → Fin m) :
    ∑ p : Fin m, workload I A p = ∑ i : Fin n, I.size i := by
  classical
  unfold workload taskSet
  rw [← Finset.sum_fiberwise_of_maps_to (g := A) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]

/-- The sum of cardinalities of `taskSet A p` equals `n`. -/
theorem sum_card_taskSet (A : Fin n → Fin m) :
    ∑ p : Fin m, (taskSet A p).card = n := by
  classical
  unfold taskSet
  have h := Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ)
    (t := Finset.univ) (g := A)
  simpa using h

/-- The sum of cardinalities of `lptWithoutLast A p` equals `n - 1` when `0 < n`. -/
theorem sum_card_lptWithoutLast (A : Fin n → Fin m) (hn : 0 < n) :
    ∑ p : Fin m, (lptWithoutLast A p).card = n - 1 := by
  classical
  have hpart : ∑ p : Fin m, (lptWithoutLast A p).card =
      (Finset.univ.filter (fun i : Fin n ↦ i.val + 1 < n)).card := by
    have h := Finset.sum_card_fiberwise_eq_card_filter
      (s := Finset.univ.filter (fun i : Fin n ↦ i.val + 1 < n))
      (t := Finset.univ) (g := A)
    simp only [Finset.mem_univ, Finset.filter_true] at h
    rw [← h]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    ext i
    simp [lptWithoutLast, taskSet, and_comm]
  rw [hpart]
  have hcompl : Finset.univ.filter (fun i : Fin n ↦ i.val + 1 < n) =
      Finset.univ.erase ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq,
      Fin.ext_iff]
    have hi := i.isLt
    omega
  rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- The sum of `workloadWithoutLast` across all processors equals the sum of all task sizes
excluding the last task `n - 1`. -/
theorem sum_workloadWithoutLast (I : Instance m n) (A : Fin n → Fin m) (hn : 0 < n) :
    ∑ p : Fin m, workloadWithoutLast I A p =
      (∑ i : Fin n, I.size i) - I.size ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val + 1 < n)
  have h1 : ∑ p : Fin m, workloadWithoutLast I A p = ∑ i ∈ s, I.size i := by
    have h := Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.univ) (g := A)
      (f := I.size) (fun _ _ ↦ Finset.mem_univ _)
    rw [← h]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    unfold workloadWithoutLast
    congr 1
    ext i
    simp [s, lptWithoutLast, taskSet, and_comm]
  rw [h1]
  have hs : s = Finset.univ.erase ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
    ext i
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq,
      Fin.ext_iff]
    have hi := i.isLt
    omega
  rw [hs, Finset.sum_erase_eq_sub (Finset.mem_univ _)]

/-- Explicit formula for `prefixWorkload` under the identity task order `Equiv.refl`. -/
theorem prefixWorkload_refl (I : Instance m n) (A : Fin n → Fin m) (k : Fin n) (p : Fin m) :
    prefixWorkload I A (Equiv.refl (Fin n)) k p =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k ∧ A j = p), I.size j := by
  unfold prefixWorkload
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext j
  rw [Finset.mem_filter, Finset.mem_filter]
  simp

/-- For `k = last`, `prefixWorkload` with `Equiv.refl` equals `workloadWithoutLast`. -/
theorem prefixWorkload_refl_last (I : Instance m n) (A : Fin n → Fin m) (hn : 0 < n)
    (p : Fin m) :
    prefixWorkload I A (Equiv.refl (Fin n)) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ p =
      workloadWithoutLast I A p := by
  rw [prefixWorkload_refl]
  unfold workloadWithoutLast
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_lptWithoutLast, Fin.lt_def]
  omega

/-- Relationship between `workload` and `workloadWithoutLast` at the final task. -/
theorem workload_eq_workloadWithoutLast_add (I : Instance m n) (A : Fin n → Fin m)
    (hn : 0 < n) (p : Fin m) :
    workload I A p = workloadWithoutLast I A p +
      if A ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = p then
        I.size ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      else 0 := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hsub : lptWithoutLast A p = (taskSet A p).erase last := by
    ext i
    simp only [mem_lptWithoutLast, Finset.mem_erase, mem_taskSet, ne_eq, Fin.ext_iff, last]
    omega
  unfold workloadWithoutLast workload
  rw [hsub]
  split_ifs with h
  · have hmem : last ∈ taskSet A p := mem_taskSet.mpr h
    rw [Finset.sum_erase_add _ _ hmem]
  · have hnot : last ∉ taskSet A p := by simpa [mem_taskSet] using h
    rw [Finset.erase_eq_of_notMem hnot, add_zero]

theorem completionTime_le_makespan (I : Instance m n) (A : Fin n → Fin m) (p : Fin m) :
    completionTime I A p ≤ makespan I A := by
  have hm : 0 < m := Fin.pos p
  unfold makespan
  simp only [hm, ↓reduceDIte]
  exact Finset.le_sup' (completionTime I A) (Finset.mem_univ p)

theorem makespan_nonneg (I : Instance m n) (A : Fin n → Fin m) : 0 ≤ makespan I A := by
  by_cases hm : 0 < m
  · exact le_trans (completionTime_nonneg I A ⟨0, hm⟩) (completionTime_le_makespan I A ⟨0, hm⟩)
  · simp [makespan, hm]

theorem makespan_le_iff {I : Instance m n} {A : Fin n → Fin m} (hm : 0 < m) {c : ℝ} :
    makespan I A ≤ c ↔ ∀ p : Fin m, completionTime I A p ≤ c := by
  unfold makespan
  simp only [hm, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

theorem exists_completionTime_eq_makespan (I : Instance m n) (A : Fin n → Fin m) (hm : 0 < m) :
    ∃ p : Fin m, completionTime I A p = makespan I A := by
  unfold makespan
  simp only [hm, ↓reduceDIte]
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (completionTime I A)
  exact ⟨p, hp.symm⟩

theorem workload_le_makespan_mul_speed (I : Instance m n) (A : Fin n → Fin m) (p : Fin m) :
    workload I A p ≤ makespan I A * I.speed p := by
  have h := completionTime_le_makespan I A p
  unfold completionTime at h
  exact (div_le_iff₀ (I.speed_pos p)).mp h

theorem optMakespan_le (I : Instance m n) (A : Fin n → Fin m) :
    optMakespan I ≤ makespan I A := by
  by_cases hm : 0 < m
  · unfold optMakespan
    simp only [hm, ↓reduceDIte]
    exact Finset.inf'_le (makespan I) (Finset.mem_univ A)
  · simp [optMakespan, makespan, hm]

theorem exists_optAssignment (I : Instance m n) (hm : 0 < m) :
    ∃ A : Fin n → Fin m, IsOptimal I A := by
  unfold IsOptimal optMakespan
  simp only [hm, ↓reduceDIte]
  obtain ⟨A, _, hA⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ⟨fun _ ↦ ⟨0, hm⟩⟩) (makespan I)
  exact ⟨A, hA.symm⟩

theorem optMakespan_nonneg (I : Instance m n) : 0 ≤ optMakespan I := by
  by_cases hm : 0 < m
  · obtain ⟨A, hA⟩ := exists_optAssignment I hm
    rw [← hA]
    exact makespan_nonneg I A
  · simp [optMakespan, hm]

theorem le_optMakespan_iff {I : Instance m n} (hm : 0 < m) {c : ℝ} :
    c ≤ optMakespan I ↔ ∀ A : Fin n → Fin m, c ≤ makespan I A := by
  unfold optMakespan
  simp only [hm, ↓reduceDIte, Finset.le_inf'_iff, Finset.mem_univ, forall_const]

/-- Lower bound on `OPT(I)`: total task size divided by total processor speed. -/
theorem sum_size_le_optMakespan_mul_sum_speed (I : Instance m n) (hm : 0 < m) :
    ∑ i : Fin n, I.size i ≤ optMakespan I * ∑ p : Fin m, I.speed p := by
  obtain ⟨A, hA⟩ := exists_optAssignment I hm
  rw [← sum_workload I A, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [← hA]
  exact workload_le_makespan_mul_speed I A p

/-- If `I` has a task of strictly positive size (and `m > 0`), then `OPT(I) > 0`. -/
theorem optMakespan_pos_of_size_pos (I : Instance m n) (hm : 0 < m) {i : Fin n}
    (hi : 0 < I.size i) : 0 < optMakespan I := by
  obtain ⟨A, hA⟩ := exists_optAssignment I hm
  rw [← hA]
  have hw : I.size i ≤ workload I A (A i) :=
    Finset.single_le_sum (fun j _ ↦ I.size_nonneg j) (mem_taskSet.mpr rfl)
  have hc : 0 < completionTime I A (A i) :=
    div_pos (lt_of_lt_of_le hi hw) (I.speed_pos (A i))
  exact lt_of_lt_of_le hc (completionTime_le_makespan I A (A i))

/-- Existence of an optimal schedule with non-increasing processor workloads when processor
speeds are non-increasing (Section 2.1 of `arXiv:2203.02724`). -/
theorem exists_optAssignment_antitone (I : Instance m n) (hm : 0 < m)
    (hs : Antitone I.speed) :
    ∃ A : Fin n → Fin m, IsOptimal I A ∧ Antitone (workload I A) := by
  obtain ⟨A₀, hA₀⟩ := exists_optAssignment I hm
  let w : Fin m → ℝ := workload I A₀
  let π : Equiv.Perm (Fin m) := Tuple.sort (OrderDual.toDual ∘ w)
  have hw_anti : Antitone (w ∘ π) := by
    intro p q hpq
    exact Tuple.monotone_sort (OrderDual.toDual ∘ w) hpq
  let A : Fin n → Fin m := π.symm ∘ A₀
  have htask : ∀ p : Fin m, taskSet A p = taskSet A₀ (π p) := by
    intro p
    ext i
    simp [A, taskSet, Equiv.symm_apply_eq]
  have hwork : ∀ p : Fin m, workload I A p = w (π p) := by
    intro p
    change ∑ i ∈ taskSet A p, I.size i = ∑ i ∈ taskSet A₀ (π p), I.size i
    rw [htask p]
  refine ⟨A, ?_, ?_⟩
  · apply le_antisymm _ (optMakespan_le I A)
    rw [← hA₀, makespan_le_iff hm]
    intro p
    -- By pigeonhole, some `k ≤ p` satisfies `p ≤ π k`.
    have hex : ∃ k : Fin m, k ≤ p ∧ p ≤ π k := by
      by_contra hno
      push Not at hno
      let S : Finset (Fin m) := Finset.univ.filter (fun k : Fin m ↦ k ≤ p)
      let T : Finset (Fin m) := Finset.univ.filter (fun q : Fin m ↦ q < p)
      have hmaps : ∀ k ∈ S, π k ∈ T := by
        intro k hk
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hno k hk
      have hcard_le : S.card ≤ T.card :=
        Finset.card_le_card_of_injOn π hmaps (fun _ _ _ _ h ↦ π.injective h)
      have hS : S.card = p.val + 1 := by
        have hEq : S = Finset.Iic p := by ext k; simp [S]
        rw [hEq, Fin.card_Iic]
      have hT : T.card = p.val := by
        have hEq : T = Finset.Iio p := by ext q; simp [T]
        rw [hEq, Fin.card_Iio]
      omega
    obtain ⟨k, hkp, hpk⟩ := hex
    have hw_le : w (π p) ≤ w (π k) := hw_anti hkp
    have hs_le : I.speed (π k) ≤ I.speed p := hs hpk
    have hcomp : completionTime I A p ≤ completionTime I A₀ (π k) := by
      unfold completionTime
      rw [hwork p]
      calc w (π p) / I.speed p
          ≤ w (π k) / I.speed p :=
            div_le_div_of_nonneg_right hw_le (I.speed_pos p).le
        _ ≤ w (π k) / I.speed (π k) :=
            div_le_div_of_nonneg_left (workload_nonneg I A₀ (π k)) (I.speed_pos (π k)) hs_le
    exact le_trans hcomp (completionTime_le_makespan I A₀ (π k))
  · intro p q hpq
    rw [hwork p, hwork q]
    exact hw_anti hpq

end BasicAPI

section LPTAndInvariance

variable {m n : ℕ}

private theorem sum_filter_castSucc {k : ℕ} (P : Fin (k + 1) → Prop) [DecidablePred P]
    (f : Fin (k + 1) → ℝ) (hlast : ¬ P (Fin.last k)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ P i.castSucc), f i.castSucc =
      ∑ j ∈ Finset.univ.filter P, f j := by
  refine Finset.sum_bij (fun i _ ↦ i.castSucc) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro a _ b _ h; exact Fin.castSucc_injective k h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hne : j ≠ Fin.last k := fun h ↦ hlast (h ▸ hj)
    refine ⟨j.castPred hne, ?_, Fin.castSucc_castPred j hne⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_castPred]
    exact hj
  · intro i _; rfl

/-- Every instance with `m > 0` and antitone task sizes admits an ordered LPT schedule. -/
theorem exists_lptOrdered (I : Instance m n) (hm : 0 < m) (ht : Antitone I.size) :
    ∃ A : Fin n → Fin m, IsLPTOrdered I A := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, ht, fun k ↦ Fin.elim0 k⟩
  | succ k ih =>
    let I_prev : Instance m k :=
      { speed := I.speed
        size := fun i ↦ I.size i.castSucc
        speed_pos := I.speed_pos
        size_nonneg := fun i ↦ I.size_nonneg i.castSucc }
    have ht_prev : Antitone I_prev.size := fun a b hab ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hab)
    obtain ⟨A_prev, _, hA_prev⟩ := ih I_prev ht_prev
    let f : Fin m → ℝ := fun p ↦
      (workload I_prev A_prev p + I.size (Fin.last k)) / I.speed p
    obtain ⟨p_last, _, hp_last⟩ :=
      Finset.exists_min_image Finset.univ f (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
    let A : Fin (k + 1) → Fin m := Fin.snoc A_prev p_last
    refine ⟨A, ht, fun j p ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have hpw : ∀ q : Fin m,
          prefixWorkload I A (Equiv.refl _) (Fin.last k) q = workload I_prev A_prev q := by
        intro q
        rw [prefixWorkload_refl]
        unfold workload taskSet
        rw [← sum_filter_castSucc (fun b : Fin (k + 1) ↦ b < Fin.last k ∧ A b = q) I.size
          (fun h ↦ lt_irrefl _ h.1)]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext a
        simp [A, Fin.castSucc_lt_last]
      have hAlast : A (Fin.last k) = p_last := by simp [A]
      simp only [Equiv.refl_apply, hAlast, hpw]
      exact hp_last p (Finset.mem_univ p)
    · have hpw : ∀ q : Fin m,
          prefixWorkload I A (Equiv.refl _) i.castSucc q =
            prefixWorkload I_prev A_prev (Equiv.refl _) i q := by
        intro q
        rw [prefixWorkload_refl, prefixWorkload_refl]
        rw [← sum_filter_castSucc (fun b : Fin (k + 1) ↦ b < i.castSucc ∧ A b = q) I.size
          (fun h ↦ not_lt.mpr (Fin.le_last _) h.1)]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext a
        simp [A, Fin.castSucc_lt_castSucc_iff]
      have hAi : A i.castSucc = A_prev i := by simp [A]
      simp only [Equiv.refl_apply, hAi, hpw]
      exact hA_prev i p

/-- Behavior of `taskSet`, `workload`, `makespan`, `optMakespan`, and `IsLPTScheduleWith`
under task permutation `σ`. -/
theorem workload_reindexTasks (I : Instance m n) (σ : Equiv.Perm (Fin n)) (A : Fin n → Fin m)
    (p : Fin m) :
    workload (I.reindexTasks σ) (A ∘ σ) p = workload I A p := by
  unfold workload taskSet Instance.reindexTasks
  refine Finset.sum_bij (fun i _ ↦ σ i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro a _ b _ h
    exact σ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply]
    exact hj
  · intro i _
    rfl

theorem makespan_reindexTasks (I : Instance m n) (σ : Equiv.Perm (Fin n)) (A : Fin n → Fin m) :
    makespan (I.reindexTasks σ) (A ∘ σ) = makespan I A := by
  have hc : completionTime (I.reindexTasks σ) (A ∘ σ) = completionTime I A := by
    funext p
    unfold completionTime
    rw [workload_reindexTasks]
    rfl
  unfold makespan
  rw [hc]

theorem optMakespan_reindexTasks (I : Instance m n) (σ : Equiv.Perm (Fin n)) :
    optMakespan (I.reindexTasks σ) = optMakespan I := by
  by_cases hm : 0 < m
  · apply le_antisymm
    · obtain ⟨A, hA⟩ := exists_optAssignment I hm
      rw [← hA, ← makespan_reindexTasks I σ A]
      exact optMakespan_le (I.reindexTasks σ) (A ∘ σ)
    · obtain ⟨A, hA⟩ := exists_optAssignment (I.reindexTasks σ) hm
      have hA' : A = (A ∘ σ.symm) ∘ σ := by
        funext i; simp
      rw [← hA, hA', makespan_reindexTasks]
      exact optMakespan_le I (A ∘ σ.symm)
  · simp [optMakespan, hm]

theorem isLPTScheduleWith_reindexTasks_iff (I : Instance m n) (σ τ : Equiv.Perm (Fin n))
    (A : Fin n → Fin m) :
    IsLPTScheduleWith (I.reindexTasks σ) (A ∘ σ) τ ↔ IsLPTScheduleWith I A (τ.trans σ) := by
  rfl

theorem isLPTSchedule_reindexTasks_iff (I : Instance m n) (σ : Equiv.Perm (Fin n))
    (A : Fin n → Fin m) :
    IsLPTSchedule (I.reindexTasks σ) (A ∘ σ) ↔ IsLPTSchedule I A := by
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨τ.trans σ, (isLPTScheduleWith_reindexTasks_iff I σ τ A).mp hτ⟩
  · rintro ⟨τ, hτ⟩
    refine ⟨τ.trans σ.symm, (isLPTScheduleWith_reindexTasks_iff I σ (τ.trans σ.symm) A).mpr ?_⟩
    simpa [Equiv.trans_assoc] using hτ

/-- Every instance with `m > 0` admits at least one valid LPT schedule. -/
theorem exists_lptSchedule (I : Instance m n) (hm : 0 < m) :
    ∃ A : Fin n → Fin m, IsLPTSchedule I A := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort (OrderDual.toDual ∘ I.size)
  have ht : Antitone (I.reindexTasks σ).size := fun a b hab ↦
    Tuple.monotone_sort (OrderDual.toDual ∘ I.size) hab
  obtain ⟨A_ord, hA_ord⟩ := exists_lptOrdered (I.reindexTasks σ) hm ht
  refine ⟨A_ord ∘ σ.symm, (isLPTSchedule_reindexTasks_iff I σ (A_ord ∘ σ.symm)).mp ?_⟩
  have heq : (A_ord ∘ σ.symm) ∘ σ = A_ord := by funext i; simp
  rw [heq]
  exact ⟨Equiv.refl _, hA_ord⟩

/-- Every valid LPT schedule has makespan at most `LPT(I)`. -/
theorem makespan_le_lptMakespan {I : Instance m n} {A : Fin n → Fin m}
    (hA : IsLPTSchedule I A) : makespan I A ≤ lptMakespan I := by
  unfold lptMakespan
  have hfin : (makespan I '' {B : Fin n → Fin m | IsLPTSchedule I B}).Finite :=
    (Set.toFinite _).image _
  exact le_csSup hfin.bddAbove ⟨A, hA, rfl⟩

/-- When `m > 0`, some valid LPT schedule achieves `LPT(I)`. -/
theorem exists_lptSchedule_eq_lptMakespan (I : Instance m n) (hm : 0 < m) :
    ∃ A : Fin n → Fin m, IsLPTSchedule I A ∧ makespan I A = lptMakespan I := by
  obtain ⟨A₀, hA₀⟩ := exists_lptSchedule I hm
  let S : Set ℝ := makespan I '' {B : Fin n → Fin m | IsLPTSchedule I B}
  have hfin : S.Finite := (Set.toFinite _).image _
  have hne : S.Nonempty := ⟨makespan I A₀, A₀, hA₀, rfl⟩
  have hmem : sSup S ∈ S := by
    have hfs : hfin.toFinset.Nonempty := by simpa [Set.Finite.mem_toFinset] using hne
    obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image hfin.toFinset id hfs
    have hxS : x ∈ S := (Set.Finite.mem_toFinset hfin).mp hx
    have hle : sSup S ≤ x := csSup_le hne fun y hy ↦
      hxmax y ((Set.Finite.mem_toFinset hfin).mpr hy)
    have hge : x ≤ sSup S := le_csSup hfin.bddAbove hxS
    rw [le_antisymm hle hge]
    exact hxS
  obtain ⟨A, hA, hAm⟩ := hmem
  exact ⟨A, hA, hAm⟩

theorem optMakespan_le_lptMakespan (I : Instance m n) (hm : 0 < m) :
    optMakespan I ≤ lptMakespan I := by
  obtain ⟨A, hA⟩ := exists_lptSchedule I hm
  exact le_trans (optMakespan_le I A) (makespan_le_lptMakespan hA)

theorem one_le_approxRatio (I : Instance m n) (hm : 0 < m) (hopt : 0 < optMakespan I) :
    1 ≤ approxRatio I := by
  unfold approxRatio
  rw [one_le_div hopt]
  exact optMakespan_le_lptMakespan I hm

theorem lptMakespan_reindexTasks (I : Instance m n) (σ : Equiv.Perm (Fin n)) :
    lptMakespan (I.reindexTasks σ) = lptMakespan I := by
  unfold lptMakespan
  congr 1
  ext r
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨A ∘ σ.symm, (isLPTSchedule_reindexTasks_iff I σ (A ∘ σ.symm)).mp ?_, ?_⟩
    · simpa [Function.comp_assoc] using hA
    · rw [← makespan_reindexTasks I σ (A ∘ σ.symm)]
      have hcomp : (A ∘ σ.symm) ∘ σ = A := by funext i; simp
      rw [hcomp]
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A ∘ σ, (isLPTSchedule_reindexTasks_iff I σ A).mpr hA,
      makespan_reindexTasks I σ A⟩

theorem approxRatio_reindexTasks (I : Instance m n) (σ : Equiv.Perm (Fin n)) :
    approxRatio (I.reindexTasks σ) = approxRatio I := by
  unfold approxRatio
  rw [lptMakespan_reindexTasks, optMakespan_reindexTasks]

/-- Processor permutation invariance. -/
theorem workload_reindexProcs (I : Instance m n) (π : Equiv.Perm (Fin m)) (A : Fin n → Fin m)
    (p : Fin m) :
    workload (I.reindexProcs π) (π.symm ∘ A) p = workload I A (π p) := by
  unfold workload taskSet Instance.reindexProcs
  congr 1
  ext i
  simp [Equiv.symm_apply_eq]

theorem makespan_reindexProcs (I : Instance m n) (π : Equiv.Perm (Fin m)) (A : Fin n → Fin m) :
    makespan (I.reindexProcs π) (π.symm ∘ A) = makespan I A := by
  by_cases hm : 0 < m
  · apply le_antisymm
    · rw [makespan_le_iff hm]
      intro p
      unfold completionTime
      rw [workload_reindexProcs]
      exact completionTime_le_makespan I A (π p)
    · rw [makespan_le_iff hm]
      intro q
      have h := completionTime_le_makespan (I.reindexProcs π) (π.symm ∘ A) (π.symm q)
      unfold completionTime at h ⊢
      rw [workload_reindexProcs] at h
      simpa [Instance.reindexProcs] using h
  · simp [makespan, hm]

theorem optMakespan_reindexProcs (I : Instance m n) (π : Equiv.Perm (Fin m)) :
    optMakespan (I.reindexProcs π) = optMakespan I := by
  by_cases hm : 0 < m
  · apply le_antisymm
    · obtain ⟨A, hA⟩ := exists_optAssignment I hm
      rw [← hA, ← makespan_reindexProcs I π A]
      exact optMakespan_le (I.reindexProcs π) (π.symm ∘ A)
    · obtain ⟨A, hA⟩ := exists_optAssignment (I.reindexProcs π) hm
      have hA' : A = π.symm ∘ (π ∘ A) := by funext i; simp
      rw [← hA, hA', makespan_reindexProcs]
      exact optMakespan_le I (π ∘ A)
  · simp [optMakespan, hm]

theorem isLPTScheduleWith_reindexProcs_iff (I : Instance m n) (π : Equiv.Perm (Fin m))
    (A : Fin n → Fin m) (σ : Equiv.Perm (Fin n)) :
    IsLPTScheduleWith (I.reindexProcs π) (π.symm ∘ A) σ ↔ IsLPTScheduleWith I A σ := by
  have hpw : ∀ k p, prefixWorkload (I.reindexProcs π) (π.symm ∘ A) σ k p =
      prefixWorkload I A σ k (π p) := by
    intro k p
    unfold prefixWorkload Instance.reindexProcs
    congr 1
    ext j
    simp [Equiv.symm_apply_eq]
  unfold IsLPTScheduleWith
  constructor
  · rintro ⟨hanti, hmin⟩
    refine ⟨hanti, fun k q ↦ ?_⟩
    have h := hmin k (π.symm q)
    rw [hpw, hpw] at h
    simpa [Instance.reindexProcs] using h
  · rintro ⟨hanti, hmin⟩
    refine ⟨hanti, fun k p ↦ ?_⟩
    rw [hpw, hpw]
    simpa [Instance.reindexProcs] using hmin k (π p)

theorem isLPTSchedule_reindexProcs_iff (I : Instance m n) (π : Equiv.Perm (Fin m))
    (A : Fin n → Fin m) :
    IsLPTSchedule (I.reindexProcs π) (π.symm ∘ A) ↔ IsLPTSchedule I A :=
  exists_congr fun σ ↦ isLPTScheduleWith_reindexProcs_iff I π A σ

theorem lptMakespan_reindexProcs (I : Instance m n) (π : Equiv.Perm (Fin m)) :
    lptMakespan (I.reindexProcs π) = lptMakespan I := by
  unfold lptMakespan
  congr 1
  ext r
  constructor
  · rintro ⟨A, hA, rfl⟩
    have hcomp : π.symm ∘ (π ∘ A) = A := by funext i; simp
    refine ⟨π ∘ A, (isLPTSchedule_reindexProcs_iff I π (π ∘ A)).mp ?_, ?_⟩
    · rwa [hcomp]
    · rw [← makespan_reindexProcs I π (π ∘ A), hcomp]
  · rintro ⟨A, hA, rfl⟩
    exact ⟨π.symm ∘ A, (isLPTSchedule_reindexProcs_iff I π A).mpr hA,
      makespan_reindexProcs I π A⟩

theorem approxRatio_reindexProcs (I : Instance m n) (π : Equiv.Perm (Fin m)) :
    approxRatio (I.reindexProcs π) = approxRatio I := by
  unfold approxRatio
  rw [lptMakespan_reindexProcs, optMakespan_reindexProcs]

/-- Scaling invariance. -/
theorem workload_scale (I : Instance m n) {c_s c_t : ℝ} (hcs : 0 < c_s) (hct : 0 < c_t)
    (A : Fin n → Fin m) (p : Fin m) :
    workload (I.scale hcs hct) A p = c_t * workload I A p := by
  unfold workload Instance.scale
  rw [← Finset.mul_sum]

theorem completionTime_scale (I : Instance m n) {c_s c_t : ℝ} (hcs : 0 < c_s) (hct : 0 < c_t)
    (A : Fin n → Fin m) (p : Fin m) :
    completionTime (I.scale hcs hct) A p = (c_t / c_s) * completionTime I A p := by
  unfold completionTime
  rw [workload_scale]
  dsimp [Instance.scale]
  ring

theorem makespan_scale (I : Instance m n) {c_s c_t : ℝ} (hcs : 0 < c_s) (hct : 0 < c_t)
    (A : Fin n → Fin m) :
    makespan (I.scale hcs hct) A = (c_t / c_s) * makespan I A := by
  have hpos : 0 < c_t / c_s := div_pos hct hcs
  by_cases hm : 0 < m
  · apply le_antisymm
    · rw [makespan_le_iff hm]
      intro p
      rw [completionTime_scale]
      exact mul_le_mul_of_nonneg_left (completionTime_le_makespan I A p) hpos.le
    · obtain ⟨p, hp⟩ := exists_completionTime_eq_makespan I A hm
      rw [← hp, ← completionTime_scale I hcs hct A p]
      exact completionTime_le_makespan (I.scale hcs hct) A p
  · simp [makespan, hm]

theorem optMakespan_scale (I : Instance m n) {c_s c_t : ℝ} (hcs : 0 < c_s) (hct : 0 < c_t) :
    optMakespan (I.scale hcs hct) = (c_t / c_s) * optMakespan I := by
  have hpos : 0 < c_t / c_s := div_pos hct hcs
  by_cases hm : 0 < m
  · apply le_antisymm
    · obtain ⟨A, hA⟩ := exists_optAssignment I hm
      rw [← hA, ← makespan_scale I hcs hct A]
      exact optMakespan_le (I.scale hcs hct) A
    · obtain ⟨A, hA⟩ := exists_optAssignment (I.scale hcs hct) hm
      rw [← hA, makespan_scale]
      exact mul_le_mul_of_nonneg_left (optMakespan_le I A) hpos.le
  · simp [optMakespan, hm]

theorem isLPTScheduleWith_scale_iff (I : Instance m n) {c_s c_t : ℝ} (hcs : 0 < c_s)
    (hct : 0 < c_t) (A : Fin n → Fin m) (σ : Equiv.Perm (Fin n)) :
    IsLPTScheduleWith (I.scale hcs hct) A σ ↔ IsLPTScheduleWith I A σ := by
  have hpos : 0 < c_t / c_s := div_pos hct hcs
  have hpw : ∀ k p, prefixWorkload (I.scale hcs hct) A σ k p =
      c_t * prefixWorkload I A σ k p := by
    intro k p
    unfold prefixWorkload Instance.scale
    rw [← Finset.mul_sum]
  have hfrac : ∀ k p,
      (prefixWorkload (I.scale hcs hct) A σ k p + (I.scale hcs hct).size (σ k)) /
        (I.scale hcs hct).speed p =
      (c_t / c_s) * ((prefixWorkload I A σ k p + I.size (σ k)) / I.speed p) := by
    intro k p
    rw [hpw]
    dsimp [Instance.scale]
    ring
  unfold IsLPTScheduleWith
  constructor
  · rintro ⟨hanti, hmin⟩
    refine ⟨fun a b hab ↦ ?_, fun k p ↦ ?_⟩
    · have h := hanti hab
      dsimp [Instance.scale] at h
      exact le_of_mul_le_mul_left h hct
    · have h := hmin k p
      rw [hfrac, hfrac] at h
      exact le_of_mul_le_mul_left h hpos
  · rintro ⟨hanti, hmin⟩
    refine ⟨fun a b hab ↦ ?_, fun k p ↦ ?_⟩
    · dsimp [Instance.scale]
      exact mul_le_mul_of_nonneg_left (hanti hab) hct.le
    · rw [hfrac, hfrac]
      exact mul_le_mul_of_nonneg_left (hmin k p) hpos.le

theorem isLPTSchedule_scale_iff (I : Instance m n) {c_s c_t : ℝ} (hcs : 0 < c_s)
    (hct : 0 < c_t) (A : Fin n → Fin m) :
    IsLPTSchedule (I.scale hcs hct) A ↔ IsLPTSchedule I A :=
  exists_congr fun σ ↦ isLPTScheduleWith_scale_iff I hcs hct A σ

theorem lptMakespan_scale (I : Instance m n) (hm : 0 < m) {c_s c_t : ℝ} (hcs : 0 < c_s)
    (hct : 0 < c_t) :
    lptMakespan (I.scale hcs hct) = (c_t / c_s) * lptMakespan I := by
  have hpos : 0 < c_t / c_s := div_pos hct hcs
  apply le_antisymm
  · obtain ⟨A, hA, hAm⟩ := exists_lptSchedule_eq_lptMakespan (I.scale hcs hct) hm
    rw [← hAm, makespan_scale]
    exact mul_le_mul_of_nonneg_left
      (makespan_le_lptMakespan ((isLPTSchedule_scale_iff I hcs hct A).mp hA)) hpos.le
  · obtain ⟨A, hA, hAm⟩ := exists_lptSchedule_eq_lptMakespan I hm
    rw [← hAm, ← makespan_scale I hcs hct A]
    exact makespan_le_lptMakespan ((isLPTSchedule_scale_iff I hcs hct A).mpr hA)

theorem approxRatio_scale (I : Instance m n) (hm : 0 < m) {c_s c_t : ℝ} (hcs : 0 < c_s)
    (hct : 0 < c_t) :
    approxRatio (I.scale hcs hct) = approxRatio I := by
  have hne : c_t / c_s ≠ 0 := (div_pos hct hcs).ne'
  unfold approxRatio
  rw [lptMakespan_scale I hm hcs hct, optMakespan_scale I hcs hct,
    mul_div_mul_left _ _ hne]

theorem isMinimal_reindexTasks {I : Instance m n} (σ : Equiv.Perm (Fin n)) (h : IsMinimal I) :
    IsMinimal (I.reindexTasks σ) := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · rw [optMakespan_reindexTasks]; exact h.2.2.1
  · intro m' n' hm' hn' hne J hm'0 hn'0 hoptJ
    rw [approxRatio_reindexTasks]
    exact h.2.2.2 m' n' hm' hn' hne J hm'0 hn'0 hoptJ

theorem isMinimal_reindexProcs {I : Instance m n} (π : Equiv.Perm (Fin m)) (h : IsMinimal I) :
    IsMinimal (I.reindexProcs π) := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · rw [optMakespan_reindexProcs]; exact h.2.2.1
  · intro m' n' hm' hn' hne J hm'0 hn'0 hoptJ
    rw [approxRatio_reindexProcs]
    exact h.2.2.2 m' n' hm' hn' hne J hm'0 hn'0 hoptJ

theorem isMinimal_scale {I : Instance m n} {c_s c_t : ℝ} (hcs : 0 < c_s) (hct : 0 < c_t)
    (h : IsMinimal I) : IsMinimal (I.scale hcs hct) := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · rw [optMakespan_scale]
    exact mul_pos (div_pos hct hcs) h.2.2.1
  · intro m' n' hm' hn' hne J hm'0 hn'0 hoptJ
    rw [approxRatio_scale I h.1 hcs hct]
    exact h.2.2.2 m' n' hm' hn' hne J hm'0 hn'0 hoptJ

/-- Any single-processor instance has approximation ratio `1` (provided `OPT(I) > 0`). -/
theorem approxRatio_one_proc {n : ℕ} (I : Instance 1 n) (hopt : 0 < optMakespan I) :
    approxRatio I = 1 := by
  have hall : ∀ A B : Fin n → Fin 1, A = B := fun A B ↦ by
    funext i; exact Subsingleton.elim _ _
  obtain ⟨A_opt, hA_opt⟩ := exists_optAssignment I Nat.one_pos
  obtain ⟨A_lpt, _, hA_lpt⟩ := exists_lptSchedule_eq_lptMakespan I Nat.one_pos
  have heq : lptMakespan I = optMakespan I := by
    rw [← hA_lpt, ← hA_opt, hall A_lpt A_opt]
  unfold approxRatio
  rw [heq, div_self hopt.ne']

/-- The canonical `(1, 1)` unit instance has `OPT = 1` and `ρ = 1`. -/
def unitInstance : Instance 1 1 where
  speed := fun _ ↦ 1
  size := fun _ ↦ 1
  speed_pos := fun _ ↦ by norm_num
  size_nonneg := fun _ ↦ by norm_num

theorem optMakespan_unitInstance : optMakespan unitInstance = 1 := by
  obtain ⟨A, hA⟩ := exists_optAssignment unitInstance Nat.one_pos
  have hts : taskSet A 0 = {0} := by
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [taskSet, Subsingleton.elim (A 0) 0]
  rw [← hA]
  apply le_antisymm
  · rw [makespan_le_iff Nat.one_pos]
    intro p
    have hp : p = 0 := Subsingleton.elim p 0
    subst hp
    simp [completionTime, workload, hts, unitInstance]
  · have h1 : completionTime unitInstance A 0 = 1 := by
      simp [completionTime, workload, hts, unitInstance]
    rw [← h1]
    exact completionTime_le_makespan unitInstance A 0

theorem approxRatio_unitInstance : approxRatio unitInstance = 1 :=
  approxRatio_one_proc unitInstance (by rw [optMakespan_unitInstance]; norm_num)

/-- Every minimal instance with `(m, n) ≠ (1, 1)` has strictly greater than `1` approximation
ratio. -/
theorem one_lt_approxRatio_of_minimal {I : Instance m n} (hmin : IsMinimal I)
    (hne : (m, n) ≠ (1, 1)) : 1 < approxRatio I := by
  have h := hmin.2.2.2 1 1 hmin.1 hmin.2.1 (Ne.symm hne) unitInstance
    Nat.one_pos Nat.one_pos (by rw [optMakespan_unitInstance]; norm_num)
  rwa [approxRatio_unitInstance] at h

/-- If there exists an instance `(m₀, n₀)` with `ρ_{I₀} > B`, then there exists a minimal
instance `(m, n)` with `m ≤ m₀`, `n ≤ n₀`, and `ρ_I > B`. -/
theorem exists_minimal_of_approxRatio_gt {m₀ n₀ : ℕ} (I₀ : Instance m₀ n₀)
    (hm₀ : 0 < m₀) (hn₀ : 0 < n₀) (hopt₀ : 0 < optMakespan I₀) {B : ℝ}
    (hB : B < approxRatio I₀) :
    ∃ (m n : ℕ) (I : Instance m n), m ≤ m₀ ∧ n ≤ n₀ ∧ IsMinimal I ∧ B < approxRatio I := by
  classical
  let P : ℕ → Prop := fun s ↦
    ∃ (m n : ℕ) (I : Instance m n), m + n = s ∧ m ≤ m₀ ∧ n ≤ n₀ ∧
      0 < m ∧ 0 < n ∧ 0 < optMakespan I ∧ B < approxRatio I
  have hexP : ∃ s, P s := ⟨m₀ + n₀, m₀, n₀, I₀, rfl, le_rfl, le_rfl, hm₀, hn₀, hopt₀, hB⟩
  obtain ⟨m, n, I, hsum, hm_le, hn_le, hm, hn, hopt, hI⟩ := Nat.find_spec hexP
  refine ⟨m, n, I, hm_le, hn_le, ⟨hm, hn, hopt, ?_⟩, hI⟩
  intro m' n' hm' hn' hne J hm'0 hn'0 hoptJ
  have hlt_sum : m' + n' < Nat.find hexP := by
    have hne' : m' < m ∨ n' < n := by
      by_contra hall
      push Not at hall
      exact hne (Prod.ext (le_antisymm hm' hall.1) (le_antisymm hn' hall.2))
    omega
  have hnot : ¬ P (m' + n') := Nat.find_min hexP hlt_sum
  by_contra hge
  push Not at hge
  exact hnot ⟨m', n', J, rfl, le_trans hm' hm_le, le_trans hn' hn_le, hm'0, hn'0, hoptJ,
    lt_of_lt_of_le hI hge⟩

/-- In any minimal instance with antitone task sizes, every task has strictly positive size. -/
theorem size_pos_of_minimal {I : Instance m n} {A : Fin n → Fin m} (hmin : IsMinimal I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I) :
    ∀ i : Fin n, 0 < I.size i := by
  have hm := hmin.1
  have hn := hmin.2.1
  have hopt := hmin.2.2.1
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  suffices hlast : 0 < I.size last by
    intro i
    have hle : i ≤ last := by
      change i.val ≤ n - 1
      omega
    exact lt_of_lt_of_le hlast (hord.1 hle)
  by_contra hle
  push Not at hle
  have hzero : I.size last = 0 := le_antisymm hle (I.size_nonneg last)
  rcases Nat.eq_or_lt_of_le hn with hn1 | hn2
  · have hall0 : ∀ i : Fin n, I.size i = 0 := fun i ↦ by
      have hi : i = last := by
        ext; change i.val = n - 1; omega
      rw [hi, hzero]
    have hA0 : makespan I A = 0 := by
      apply le_antisymm _ (makespan_nonneg I A)
      rw [makespan_le_iff hm]
      intro p
      simp [completionTime, workload, hall0]
    have := optMakespan_le I A
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk : 0 < k := by omega
    let J : Instance m k :=
      { speed := I.speed
        size := fun i ↦ I.size i.castSucc
        speed_pos := I.speed_pos
        size_nonneg := fun i ↦ I.size_nonneg i.castSucc }
    let A_J : Fin k → Fin m := fun i ↦ A i.castSucc
    have hwork_eq : ∀ p : Fin m, workload J A_J p = workload I A p := by
      intro p
      rw [workload_eq_workloadWithoutLast_add I A hn p, hzero]
      simp only [ite_self, add_zero]
      have hset : lptWithoutLast A p =
          Finset.univ.filter (fun j : Fin (k + 1) ↦ A j = p ∧ j.val + 1 < k + 1) := by
        ext j; simp [mem_lptWithoutLast]
      unfold workload workloadWithoutLast taskSet
      rw [hset, ← sum_filter_castSucc (fun j : Fin (k + 1) ↦ A j = p ∧ j.val + 1 < k + 1) I.size
        (fun h ↦ by simp [Fin.val_last] at h)]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A_J, Fin.val_castSucc]
      exact ⟨fun h ↦ ⟨h, by omega⟩, fun h ↦ h.1⟩
    have hmk_eq : makespan J A_J = makespan I A := by
      have hc : completionTime J A_J = completionTime I A := by
        funext p; unfold completionTime; rw [hwork_eq]
      unfold makespan; rw [hc]
    have hopt_eq : optMakespan J = optMakespan I := by
      apply le_antisymm
      · obtain ⟨B, hB⟩ := exists_optAssignment I hm
        let B_J : Fin k → Fin m := fun i ↦ B i.castSucc
        have hle' : makespan J B_J ≤ makespan I B := by
          rw [makespan_le_iff hm]
          intro p
          refine le_trans ?_ (completionTime_le_makespan I B p)
          unfold completionTime workload taskSet
          refine div_le_div_of_nonneg_right ?_ (I.speed_pos p).le
          have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ B_J i = p), J.size i =
              ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ B j = p ∧ j.val + 1 < k + 1),
                I.size j := by
            rw [← sum_filter_castSucc (fun j : Fin (k + 1) ↦ B j = p ∧ j.val + 1 < k + 1) I.size
              (fun h ↦ by simp [Fin.val_last] at h)]
            refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, B_J, Fin.val_castSucc]
            exact ⟨fun h ↦ ⟨h, by omega⟩, fun h ↦ h.1⟩
          rw [h1]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ I.size_nonneg i)
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj.1
        rw [← hB]
        exact le_trans (optMakespan_le J B_J) hle'
      · obtain ⟨B, hB⟩ := exists_optAssignment J hm
        let B' : Fin (k + 1) → Fin m := Fin.snoc B ⟨0, hm⟩
        have hwk : ∀ p : Fin m, workload I B' p = workload J B p := by
          intro p
          rw [workload_eq_workloadWithoutLast_add I B' hn p, hzero]
          simp only [ite_self, add_zero]
          have hset : lptWithoutLast B' p =
              Finset.univ.filter (fun j : Fin (k + 1) ↦ B' j = p ∧ j.val + 1 < k + 1) := by
            ext j; simp [mem_lptWithoutLast]
          unfold workloadWithoutLast workload taskSet
          rw [hset, ← sum_filter_castSucc
            (fun j : Fin (k + 1) ↦ B' j = p ∧ j.val + 1 < k + 1) I.size
            (fun h ↦ by simp [Fin.val_last] at h)]
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, B', Fin.snoc_castSucc,
            Fin.val_castSucc]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
        have hmk : makespan I B' = makespan J B := by
          have hc : completionTime I B' = completionTime J B := by
            funext p; unfold completionTime; rw [hwk]
          unfold makespan; rw [hc]
        rw [← hB, ← hmk]
        exact optMakespan_le I B'
    have hAJ_lpt : IsLPTOrdered J A_J := by
      refine ⟨fun a b hab ↦ hord.1 (Fin.castSucc_le_castSucc_iff.mpr hab), fun i p ↦ ?_⟩
      have hpw : ∀ q : Fin m,
          prefixWorkload J A_J (Equiv.refl _) i q =
            prefixWorkload I A (Equiv.refl _) i.castSucc q := by
        intro q
        rw [prefixWorkload_refl, prefixWorkload_refl]
        rw [← sum_filter_castSucc (fun b : Fin (k + 1) ↦ b < i.castSucc ∧ A b = q) I.size
          (fun h ↦ not_lt.mpr (Fin.le_last _) h.1)]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext a
        simp [A_J, Fin.castSucc_lt_castSucc_iff]
      simp only [Equiv.refl_apply, hpw]
      exact hord.2 i.castSucc p
    have hlpt_ge : lptMakespan I ≤ lptMakespan J := by
      rw [← hmax, ← hmk_eq]
      exact makespan_le_lptMakespan ⟨Equiv.refl _, hAJ_lpt⟩
    have hratio_ge : approxRatio I ≤ approxRatio J := by
      unfold approxRatio
      rw [hopt_eq]
      exact div_le_div_of_nonneg_right hlpt_ge hopt.le
    have hlt := hmin.2.2.2 m k le_rfl (Nat.le_succ k) (by simp) J hm hk
      (by rw [hopt_eq]; exact hopt)
    linarith

/-- Helper key for canonical processor sorting: first task assigned in `T'_I(p)` (or `n` if
empty). -/
def firstTaskKey {m n : ℕ} (A : Fin n → Fin m) (p : Fin m) : ℕ :=
  if h : (lptWithoutLast A p).Nonempty then ((lptWithoutLast A p).min' h).val else n

/-- WLOG canonical normalization of any minimal instance `I` (Section 2.1 of
`arXiv:2203.02724`): produces a minimal normalized instance `I'` with identical approximation
ratio, an ordered worst-case LPT schedule `A` with canonical first-task ordering across
processors, and an optimal schedule `A_opt` with antitone processor workloads. -/
theorem exists_canonical_minimal {I : Instance m n} (hmin : IsMinimal I) :
    ∃ (I' : Instance m n) (A A_opt : Fin n → Fin m),
      IsMinimal I' ∧ IsNormalized I' ∧ approxRatio I' = approxRatio I ∧
      IsLPTOrdered I' A ∧ makespan I' A = lptMakespan I' ∧
      IsOptimal I' A_opt ∧ Antitone (workload I' A_opt) ∧
      (∀ p q : Fin m, p < q → I'.speed p = I'.speed q →
        firstTaskKey A p ≤ firstTaskKey A q) := by
  have hm := hmin.1
  have hn := hmin.2.1
  -- Step 1: pick a worst-case LPT schedule and reindex tasks so it is ordered.
  obtain ⟨A₀, ⟨σ, hσ⟩, hA₀_max⟩ := exists_lptSchedule_eq_lptMakespan I hm
  let I₁ := I.reindexTasks σ
  let A₁ : Fin n → Fin m := A₀ ∘ σ
  have hmin₁ : IsMinimal I₁ := isMinimal_reindexTasks σ hmin
  have hord₁ : IsLPTOrdered I₁ A₁ := by
    unfold IsLPTOrdered
    exact (isLPTScheduleWith_reindexTasks_iff I σ (Equiv.refl _) A₀).mpr (by simpa using hσ)
  have hmax₁ : makespan I₁ A₁ = lptMakespan I₁ := by
    rw [makespan_reindexTasks, lptMakespan_reindexTasks, hA₀_max]
  -- Step 2: permute processors by decreasing speed, breaking ties by `firstTaskKey`.
  let key : Fin m → ℝᵒᵈ ×ₗ ℕ := fun p ↦ toLex (OrderDual.toDual (I₁.speed p), firstTaskKey A₁ p)
  let π : Equiv.Perm (Fin m) := Tuple.sort key
  let I₂ := I₁.reindexProcs π
  let A₂ : Fin n → Fin m := π.symm ∘ A₁
  have hmin₂ : IsMinimal I₂ := isMinimal_reindexProcs π hmin₁
  have hord₂ : IsLPTOrdered I₂ A₂ :=
    (isLPTScheduleWith_reindexProcs_iff I₁ π A₁ (Equiv.refl _)).mpr hord₁
  have hmax₂ : makespan I₂ A₂ = lptMakespan I₂ := by
    rw [makespan_reindexProcs, lptMakespan_reindexProcs, hmax₁]
  have hspeed₂_anti : Antitone I₂.speed := by
    intro p q hpq
    have hmono := Tuple.monotone_sort key hpq
    rcases (Prod.Lex.le_iff).mp hmono with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq.symm
  have hkey_eq : ∀ p : Fin m, firstTaskKey A₂ p = firstTaskKey A₁ (π p) := by
    intro p
    have hset : lptWithoutLast A₂ p = lptWithoutLast A₁ (π p) := by
      ext i
      simp [A₂, mem_lptWithoutLast, Equiv.symm_apply_eq]
    unfold firstTaskKey
    simp only [hset]
  have htie₂ : ∀ p q : Fin m, p < q → I₂.speed p = I₂.speed q →
      firstTaskKey A₂ p ≤ firstTaskKey A₂ q := by
    intro p q hpq hsp
    have hmono := Tuple.monotone_sort key hpq.le
    rcases (Prod.Lex.le_iff).mp hmono with hlt | ⟨_, hle⟩
    · exact absurd hsp (ne_of_gt hlt)
    · rw [hkey_eq, hkey_eq]; exact hle
  -- Step 3: scale speeds and task sizes so `OPT = 1` and `size(last) = 1`.
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hlast_pos : 0 < I₂.size last := size_pos_of_minimal hmin₂ hord₂ hmax₂ last
  have hopt₂_pos : 0 < optMakespan I₂ := hmin₂.2.2.1
  let c_t : ℝ := (I₂.size last)⁻¹
  let c_s : ℝ := optMakespan I₂ * (I₂.size last)⁻¹
  have hct : 0 < c_t := inv_pos.mpr hlast_pos
  have hcs : 0 < c_s := mul_pos hopt₂_pos hct
  let I₃ := I₂.scale hcs hct
  have hmin₃ : IsMinimal I₃ := isMinimal_scale hcs hct hmin₂
  have hord₃ : IsLPTOrdered I₃ A₂ :=
    (isLPTScheduleWith_scale_iff I₂ hcs hct A₂ (Equiv.refl _)).mpr hord₂
  have hmax₃ : makespan I₃ A₂ = lptMakespan I₃ := by
    rw [makespan_scale, lptMakespan_scale I₂ hm hcs hct, hmax₂]
  have hopt₃ : optMakespan I₃ = 1 := by
    rw [optMakespan_scale]
    dsimp [c_s, c_t]
    field_simp [hlast_pos.ne', hopt₂_pos.ne']
  have hspeed₃_anti : Antitone I₃.speed := fun p q hpq ↦
    mul_le_mul_of_nonneg_left (hspeed₂_anti hpq) hcs.le
  have hsize₃_last : I₃.size last = 1 := by
    dsimp [I₃, Instance.scale, c_t]
    exact inv_mul_cancel₀ hlast_pos.ne'
  have hnorm₃ : IsNormalized I₃ := ⟨hm, hn, hopt₃, hspeed₃_anti, hord₃.1, hsize₃_last⟩
  have hratio₃ : approxRatio I₃ = approxRatio I := by
    rw [approxRatio_scale I₂ hm hcs hct, approxRatio_reindexProcs, approxRatio_reindexTasks]
  have htie₃ : ∀ p q : Fin m, p < q → I₃.speed p = I₃.speed q →
      firstTaskKey A₂ p ≤ firstTaskKey A₂ q := by
    intro p q hpq hsp
    dsimp [I₃, Instance.scale] at hsp
    exact htie₂ p q hpq (mul_left_cancel₀ hcs.ne' hsp)
  -- Step 4: choose an optimal schedule with antitone workloads.
  obtain ⟨A_opt, hoptA, hantiA⟩ := exists_optAssignment_antitone I₃ hm hspeed₃_anti
  exact ⟨I₃, A₂, A_opt, hmin₃, hnorm₃, hratio₃, hord₃, hmax₃, hoptA, hantiA, htie₃⟩

/-- When every processor has a nonempty `T'_I(p)` under a canonically ordered LPT schedule on a
normalized minimal instance, the first task assigned to processor `p` is strictly increasing
in `p`. -/
theorem firstTask_strictMono {I : Instance m n} {A : Fin n → Fin m}
    (hnorm : IsNormalized I) (hord : IsLPTOrdered I A)
    (htie : ∀ p q : Fin m, p < q → I.speed p = I.speed q →
      firstTaskKey A p ≤ firstTaskKey A q)
    (hne : ∀ p : Fin m, (lptWithoutLast A p).Nonempty) :
    StrictMono (fun p : Fin m ↦ (lptWithoutLast A p).min' (hne p)) := by
  obtain ⟨_, hn, _, hspeed, hsize, hlast⟩ := hnorm
  intro p q hpq
  let kp := (lptWithoutLast A p).min' (hne p)
  let kq := (lptWithoutLast A q).min' (hne q)
  have hkp_mem : kp ∈ lptWithoutLast A p := Finset.min'_mem _ _
  have hkq_mem : kq ∈ lptWithoutLast A q := Finset.min'_mem _ _
  have hne_k : kp ≠ kq := by
    intro h
    have h1 := (mem_lptWithoutLast.mp hkp_mem).1
    have h2 := (mem_lptWithoutLast.mp hkq_mem).1
    rw [h] at h1
    exact absurd (h1.symm.trans h2) (ne_of_lt hpq)
  rcases eq_or_lt_of_le (hspeed hpq.le) with hsp_eq | hsp_lt
  · have hle := htie p q hpq hsp_eq.symm
    simp only [firstTaskKey, hne p, hne q, ↓reduceDIte] at hle
    exact lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr hle) hne_k
  · -- `s(q) < s(p)`: if `kq < kp`, both `p` and `q` were empty when `kq` was assigned.
    by_contra hnot
    push Not at hnot
    have hkq_lt_kp : kq < kp := lt_of_le_of_ne hnot hne_k.symm
    have hpw_q : prefixWorkload I A (Equiv.refl _) kq q = 0 := by
      rw [prefixWorkload_refl]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      have hj' := hj.2
      have hkq_lt : kq.val + 1 < n := (mem_lptWithoutLast.mp hkq_mem).2
      have hj_mem : j ∈ lptWithoutLast A q := by
        rw [mem_lptWithoutLast]
        exact ⟨hj'.2, by have := hj'.1; omega⟩
      exact absurd (Finset.min'_le _ j hj_mem) (not_le.mpr hj'.1)
    have hpw_p : prefixWorkload I A (Equiv.refl _) kq p = 0 := by
      rw [prefixWorkload_refl]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      have hj' := hj.2
      have hkq_lt : kq.val + 1 < n := (mem_lptWithoutLast.mp hkq_mem).2
      have hj_mem : j ∈ lptWithoutLast A p := by
        rw [mem_lptWithoutLast]
        exact ⟨hj'.2, by have := hj'.1; omega⟩
      have hge := Finset.min'_le _ j hj_mem
      exact absurd (lt_trans hj'.1 hkq_lt_kp) (not_lt.mpr hge)
    have hmin := hord.2 kq p
    have hAq : A kq = q := (mem_lptWithoutLast.mp hkq_mem).1
    simp only [Equiv.refl_apply, hAq, hpw_q, hpw_p, zero_add] at hmin
    have htkq_pos : 0 < I.size kq := by
      have hle : kq ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
        change kq.val ≤ n - 1; omega
      have h1 := hsize hle
      rw [hlast] at h1
      linarith
    have hstrict : I.size kq / I.speed p < I.size kq / I.speed q :=
      div_lt_div_of_pos_left htkq_pos (I.speed_pos q) hsp_lt
    linarith

end LPTAndInvariance

end Papers.arxiv_2203_02724
