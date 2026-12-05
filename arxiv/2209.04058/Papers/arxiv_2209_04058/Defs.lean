module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Balkanski, Vasilis Gkatzelis, Xizhi
   Tan, "Strategyproof Scheduling with Predictions", arXiv:2209.04058,
   https://arxiv.org/abs/2209.04058. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Mechanism.Scheduling.UnrelatedMachines
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Strategyproof Scheduling with Predictions

Shared definitions and weighted-greedy mechanism infrastructure for the Lean 4 formalization of
Eric Balkanski, Vasilis Gkatzelis, and Xizhi Tan, *"Strategyproof Scheduling with Predictions"*
(`arXiv:2209.04058`, Section 2 `sec:prelims`, `main.tex:241-267`).

The unrelated-machine scheduling model (`IsNonnegProfile`, `IsPositiveProfile`, `rowLoad`, `load`,
`totalWork`, `makespan`, `optMakespan`, `Mechanism`, `Mechanism.utility`, `Mechanism.IsDSIC`,
`Mechanism.IsDSICOn`, `Mechanism.IsIR`, `Mechanism.HasApproxRatioOn`) is reused directly from
`CslibFrontier.GameTheory.Mechanism.Scheduling.UnrelatedMachines`.

## Main definitions

* `Papers.arxiv_2209_04058.AllocRule`, `IsMonotoneOn`, `IsMonotone`: allocation rules and the
  monotonicity property (`main.tex:249-252`).
* `Papers.arxiv_2209_04058.IsImplementableOn`, `IsImplementable`: existence of a payment rule
  making an allocation rule strategyproof (DSIC).
* `Papers.arxiv_2209_04058.PredictionMechanism`, `PredictionMechanism.IsStrategyproofOn`,
  `PredictionMechanism.IsConsistentOn`, `PredictionMechanism.IsRobustOn`, `predictionError`,
  `PredictionMechanism.HasErrorApproxOn`: learning-augmented scheduling mechanisms, consistency,
  robustness, prediction error `η(p, p̂)`, and error-dependent approximation guarantees
  (`main.tex:258-266`).
* `Papers.arxiv_2209_04058.IsApproxSchedulingAlg`, `optSchedule`: `α`-approximate makespan
  minimization algorithms and an exact (`α = 1`) optimal scheduling oracle.
* `Papers.arxiv_2209_04058.weightedMinAlloc`, `weightedMinMechanism`: general weighted-greedy
  allocation with arbitrary fixed job-wise machine tie-breaking priority and its explicit
  weighted second-price payment rule, reused across all three mechanisms of the paper.

## Main results

* `Papers.arxiv_2209_04058.weightedMinAlloc_eq_iff`, `weightedMinAlloc_le`: exact
  characterization of weighted-greedy job assignment with tie-breaking priority.
* `Papers.arxiv_2209_04058.weightedMinAlloc_isMonotone`, `weightedMinMechanism_isDSIC`,
  `weightedMinMechanism_isIR`: monotonicity, dominant-strategy incentive compatibility, and
  individual rationality for every positive-weight scaled-greedy mechanism.
-/

public section

namespace Papers.arxiv_2209_04058

open Cslib.GameTheory.Scheduling

/-! ### Allocation rules, monotonicity, and implementability -/

section MonotonicityDefs

variable {Machine Job : Type*}

/-- A deterministic **allocation rule** for unrelated-machine scheduling maps a reported
processing-time matrix `p : Machine → Job → ℝ` to a schedule `Job → Machine`. -/
public abbrev AllocRule (Machine Job : Type*) :=
  (Machine → Job → ℝ) → (Job → Machine)

/-- Indicator `1` if job `j` is assigned to machine `i` under schedule `σ`, and `0` otherwise. -/
@[expose] def allocInd [DecidableEq Machine] (σ : Job → Machine) (i : Machine) (j : Job) : ℝ :=
  if σ j = i then 1 else 0

/-- The set of jobs assigned to machine `i` under schedule `σ`. -/
@[expose] def assignedJobs [Fintype Job] [DecidableEq Machine] (σ : Job → Machine)
    (i : Machine) : Finset Job :=
  Finset.univ.filter fun j ↦ σ j = i

theorem mem_assignedJobs [Fintype Job] [DecidableEq Machine] {σ : Job → Machine}
    {i : Machine} {j : Job} : j ∈ assignedJobs σ i ↔ σ j = i := by
  simp [assignedJobs]

theorem rowLoad_eq_sum_assignedJobs [Fintype Job] [DecidableEq Machine] (i : Machine)
    (row : Job → ℝ) (σ : Job → Machine) :
    rowLoad i row σ = ∑ j ∈ assignedJobs σ i, row j := rfl

theorem load_eq_sum_assignedJobs [Fintype Job] [DecidableEq Machine] (p : Machine → Job → ℝ)
    (σ : Job → Machine) (i : Machine) :
    load p σ i = ∑ j ∈ assignedJobs σ i, p i j := rfl

/-- The **Monotonicity Property** on row domains `D` (`main.tex:249-252`): fixing all other
machines' processing times `p_{-i}` in `D`, for any two reports `r, r' ∈ D i` of machine `i` with
resulting schedules `σ, σ'`, `∑ j, (x(i,j) - x'(i,j)) * (r j - r' j) ≤ 0`. -/
@[expose] def IsMonotoneOn [Fintype Job] [DecidableEq Machine] (x : AllocRule Machine Job)
    (D : Machine → Set (Job → ℝ)) : Prop :=
  ∀ (i : Machine) (p : Machine → Job → ℝ) (r r' : Job → ℝ),
    (∀ k, k ≠ i → p k ∈ D k) → r ∈ D i → r' ∈ D i →
      ∑ j : Job,
        (allocInd (x (Function.update p i r)) i j - allocInd (x (Function.update p i r')) i j) *
          (r j - r' j) ≤ 0

/-- The **Monotonicity Property** on all real processing-time profiles (`main.tex:249-252`). -/
@[expose] def IsMonotone [Fintype Job] [DecidableEq Machine] (x : AllocRule Machine Job) : Prop :=
  ∀ (i : Machine) (p : Machine → Job → ℝ) (r r' : Job → ℝ),
    ∑ j : Job,
      (allocInd (x (Function.update p i r)) i j - allocInd (x (Function.update p i r')) i j) *
        (r j - r' j) ≤ 0

theorem isMonotoneOn_univ_iff [Fintype Job] [DecidableEq Machine] {x : AllocRule Machine Job} :
    IsMonotoneOn x (fun _ ↦ Set.univ) ↔ IsMonotone x := by
  simp only [IsMonotoneOn, IsMonotone, Set.mem_univ, forall_const]

/-- Rewriting the monotonicity inner-product sum as a difference of `rowLoad` differences. -/
theorem sum_allocInd_sub_mul_eq_rowLoad [Fintype Job] [DecidableEq Machine]
    (i : Machine) (σ σ' : Job → Machine) (r r' : Job → ℝ) :
    ∑ j : Job, (allocInd σ i j - allocInd σ' i j) * (r j - r' j) =
      (rowLoad i r σ - rowLoad i r σ') - (rowLoad i r' σ - rowLoad i r' σ') := by
  have hrow : ∀ (τ : Job → Machine) (u : Job → ℝ),
      rowLoad i u τ = ∑ j : Job, allocInd τ i j * u j := fun τ u ↦ by
    simp only [rowLoad, allocInd, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hrow σ r, hrow σ' r, hrow σ r', hrow σ' r']
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- An allocation rule `x` is **implementable on `D`** if there exists a payment rule `ρ` such that
`(x, ρ)` is strategyproof (DSIC) on row domains `D`. -/
@[expose] def IsImplementableOn [Fintype Job] [DecidableEq Machine] (x : AllocRule Machine Job)
    (D : Machine → Set (Job → ℝ)) : Prop :=
  ∃ ρ : (Machine → Job → ℝ) → Machine → ℝ, (⟨x, ρ⟩ : Mechanism Machine Job).IsDSICOn D

/-- An allocation rule `x` is **implementable** if there exists a payment rule `ρ` such that
`(x, ρ)` is strategyproof (DSIC) on all real processing-time profiles. -/
@[expose] def IsImplementable [Fintype Job] [DecidableEq Machine] (x : AllocRule Machine Job) :
    Prop :=
  ∃ ρ : (Machine → Job → ℝ) → Machine → ℝ, (⟨x, ρ⟩ : Mechanism Machine Job).IsDSIC

theorem isImplementableOn_univ_iff [Fintype Job] [DecidableEq Machine]
    {x : AllocRule Machine Job} :
    IsImplementableOn x (fun _ ↦ Set.univ) ↔ IsImplementable x := by
  constructor
  · rintro ⟨ρ, hρ⟩
    exact ⟨ρ, fun i b r ↦ hρ i b r (fun _ ↦ Set.mem_univ _) (Set.mem_univ _)⟩
  · rintro ⟨ρ, hρ⟩
    exact ⟨ρ, hρ.isDSICOn _⟩

/-- The domain of strictly positive processing-time rows (`∀ j, 0 < r j`). -/
@[expose] def posRowDomain (Job : Type*) : Set (Job → ℝ) :=
  {r : Job → ℝ | ∀ j, 0 < r j}

/-- The domain of nonnegative processing-time rows (`∀ j, 0 ≤ r j`). -/
@[expose] def nonnegRowDomain (Job : Type*) : Set (Job → ℝ) :=
  {r : Job → ℝ | ∀ j, 0 ≤ r j}

theorem isPositiveProfile_iff_rows {p : Machine → Job → ℝ} :
    IsPositiveProfile p ↔ ∀ i, p i ∈ posRowDomain Job := Iff.rfl

theorem isNonnegProfile_iff_rows {p : Machine → Job → ℝ} :
    IsNonnegProfile p ↔ ∀ i, p i ∈ nonnegRowDomain Job := Iff.rfl

end MonotonicityDefs

/-! ### Learning-augmented scheduling mechanisms, consistency, robustness, and error -/

section LearningAugmented

variable {Machine Job : Type*}

/-- A deterministic **learning-augmented scheduling mechanism** takes a predicted processing-time
matrix `p̂ : Machine → Job → ℝ` and produces a direct-revelation scheduling mechanism
`Mechanism Machine Job` (`main.tex:258`). -/
public abbrev PredictionMechanism (Machine Job : Type*) :=
  (Machine → Job → ℝ) → Mechanism Machine Job

/-- A deterministic **learning-augmented allocation rule** `x(p, p̂)` taking predicted matrix `p̂`
and reported matrix `p` to a schedule `Job → Machine`. -/
public abbrev PredictionAllocRule (Machine Job : Type*) :=
  (Machine → Job → ℝ) → AllocRule Machine Job

/-- The allocation rule underlying a `PredictionMechanism`. -/
@[expose] def PredictionMechanism.allocRule (PM : PredictionMechanism Machine Job) :
    PredictionAllocRule Machine Job :=
  fun pHat p ↦ (PM pHat).alloc p

/-- A learning-augmented scheduling mechanism `PM` is **strategyproof on domain `D`** if for every
prediction `p̂` whose rows lie in `D`, the induced mechanism `PM p̂` is DSIC on `D`. -/
@[expose] def PredictionMechanism.IsStrategyproofOn [Fintype Job] [DecidableEq Machine]
    (PM : PredictionMechanism Machine Job) (D : Machine → Set (Job → ℝ)) : Prop :=
  ∀ pHat, (∀ i, pHat i ∈ D i) → (PM pHat).IsDSICOn D

/-- A learning-augmented scheduling mechanism `PM` is **strategyproof** if for every prediction
`p̂`, the induced mechanism `PM p̂` is DSIC across all real processing-time profiles. -/
@[expose] def PredictionMechanism.IsStrategyproof [Fintype Job] [DecidableEq Machine]
    (PM : PredictionMechanism Machine Job) : Prop :=
  ∀ pHat, (PM pHat).IsDSIC

theorem PredictionMechanism.IsStrategyproof.isStrategyproofOn [Fintype Job] [DecidableEq Machine]
    {PM : PredictionMechanism Machine Job} (h : PM.IsStrategyproof)
    (D : Machine → Set (Job → ℝ)) : PM.IsStrategyproofOn D :=
  fun pHat _ ↦ (h pHat).isDSICOn D

/-- **`α`-consistency** on profiles satisfying `P` (`main.tex:259`): when the prediction is exact
(`p̂ = p`), the makespan is at most `α * optMakespan p`. -/
@[expose] def PredictionMechanism.IsConsistentOn [Fintype Machine] [Nonempty Machine]
    [DecidableEq Machine] [Fintype Job] (PM : PredictionMechanism Machine Job)
    (P : (Machine → Job → ℝ) → Prop) (α : ℝ) : Prop :=
  ∀ p, P p → makespan p ((PM p).alloc p) ≤ α * optMakespan p

/-- **`β`-robustness** on profiles satisfying `P` (`main.tex:260-261`): for any actual instance
`p` and predicted instance `p̂` satisfying `P`, the makespan is at most `β * optMakespan p`. -/
@[expose] def PredictionMechanism.IsRobustOn [Fintype Machine] [Nonempty Machine]
    [DecidableEq Machine] [Fintype Job] (PM : PredictionMechanism Machine Job)
    (P : (Machine → Job → ℝ) → Prop) (β : ℝ) : Prop :=
  ∀ p pHat, P p → P pHat → makespan p ((PM pHat).alloc p) ≤ β * optMakespan p

/-- The **prediction error** `η(p, p̂) = max_{i, j} max(p̂(i,j)/p(i,j), p(i,j)/p̂(i,j))`
(`main.tex:262-263`), equal to `1` when `Job` is empty. -/
noncomputable def predictionError [Fintype Machine] [Nonempty Machine] [Fintype Job]
    (p pHat : Machine → Job → ℝ) : ℝ :=
  if hJ : (Finset.univ : Finset Job).Nonempty then
    (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product hJ)
      fun ij : Machine × Job ↦ max (pHat ij.1 ij.2 / p ij.1 ij.2) (p ij.1 ij.2 / pHat ij.1 ij.2)
  else 1

theorem one_le_predictionError [Fintype Machine] [Nonempty Machine] [Fintype Job]
    {p pHat : Machine → Job → ℝ} (hp : IsPositiveProfile p) (hpHat : IsPositiveProfile pHat) :
    1 ≤ predictionError p pHat := by
  unfold predictionError
  split_ifs with hJ
  · obtain ⟨i⟩ := ‹Nonempty Machine›
    obtain ⟨j, hj⟩ := hJ
    refine le_trans ?_
      (Finset.le_sup' (f := fun ij : Machine × Job ↦
        max (pHat ij.1 ij.2 / p ij.1 ij.2) (p ij.1 ij.2 / pHat ij.1 ij.2))
        (show (i, j) ∈ (Finset.univ : Finset Machine) ×ˢ (Finset.univ : Finset Job) from
          Finset.mem_product.mpr ⟨Finset.mem_univ i, hj⟩))
    rcases le_total (p i j) (pHat i j) with hle | hle
    · exact le_trans ((one_le_div (hp i j)).mpr hle) (le_max_left _ _)
    · exact le_trans ((one_le_div (hpHat i j)).mpr hle) (le_max_right _ _)
  · exact le_rfl

theorem predictionError_self [Fintype Machine] [Nonempty Machine] [Fintype Job]
    {p : Machine → Job → ℝ} (hp : IsPositiveProfile p) :
    predictionError p p = 1 := by
  refine le_antisymm ?_ (one_le_predictionError hp hp)
  unfold predictionError
  split_ifs with hJ
  · refine Finset.sup'_le _ _ fun ij _ ↦ ?_
    have hne : p ij.1 ij.2 ≠ 0 := (hp ij.1 ij.2).ne'
    simp [div_self hne]
  · exact le_rfl

theorem predictionError_le_iff [Fintype Machine] [Nonempty Machine] [Fintype Job]
    {p pHat : Machine → Job → ℝ} {η : ℝ} (hη : 1 ≤ η) :
    predictionError p pHat ≤ η ↔
      ∀ i j, pHat i j / p i j ≤ η ∧ p i j / pHat i j ≤ η := by
  unfold predictionError
  split_ifs with hJ
  · simp only [Finset.sup'_le_iff, Finset.mem_product, Finset.mem_univ, and_self, forall_const,
      max_le_iff, Prod.forall]
  · simp only [hη, true_iff]
    intro i j
    exact absurd ⟨j, Finset.mem_univ j⟩ hJ

theorem le_predictionError_mul [Fintype Machine] [Nonempty Machine] [Fintype Job]
    {p pHat : Machine → Job → ℝ} (hp : IsPositiveProfile p) (hpHat : IsPositiveProfile pHat)
    (i : Machine) (j : Job) :
    p i j ≤ predictionError p pHat * pHat i j ∧ pHat i j ≤ predictionError p pHat * p i j := by
  have h1 := one_le_predictionError hp hpHat
  have hle := (predictionError_le_iff h1).mp le_rfl i j
  exact ⟨(div_le_iff₀ (hpHat i j)).mp hle.2, (div_le_iff₀ (hp i j)).mp hle.1⟩

/-- **Error-dependent approximation ratio** (`main.tex:264-265`): whenever `p, p̂` satisfy `P` and
`predictionError p p̂ ≤ η`, the makespan is at most `ratio * optMakespan p`. -/
@[expose] def PredictionMechanism.HasErrorApproxOn [Fintype Machine] [Nonempty Machine]
    [DecidableEq Machine] [Fintype Job] (PM : PredictionMechanism Machine Job)
    (P : (Machine → Job → ℝ) → Prop) (η ratio : ℝ) : Prop :=
  ∀ p pHat, P p → P pHat → predictionError p pHat ≤ η →
    makespan p ((PM pHat).alloc p) ≤ ratio * optMakespan p

/-- An **`α`-approximation scheduling algorithm** `algo` on profiles satisfying `P`: for every
`p` with `P p`, `makespan p (algo p) ≤ α * optMakespan p`. -/
@[expose] def IsApproxSchedulingAlg [Fintype Machine] [Nonempty Machine] [DecidableEq Machine]
    [Fintype Job] (algo : AllocRule Machine Job) (P : (Machine → Job → ℝ) → Prop)
    (α : ℝ) : Prop :=
  ∀ p, P p → makespan p (algo p) ≤ α * optMakespan p

/-- An exact (`1`-approximate) makespan-minimizing scheduling algorithm obtained by choosing an
optimal schedule achieving `optMakespan p`. -/
noncomputable def optSchedule [Fintype Machine] [Nonempty Machine] [DecidableEq Machine]
    [Fintype Job] : AllocRule Machine Job :=
  fun p ↦ (exists_makespan_eq_optMakespan p).choose

theorem makespan_optSchedule [Fintype Machine] [Nonempty Machine] [DecidableEq Machine]
    [Fintype Job] (p : Machine → Job → ℝ) :
    makespan p (optSchedule p) = optMakespan p :=
  (exists_makespan_eq_optMakespan p).choose_spec

theorem optSchedule_isApprox [Fintype Machine] [Nonempty Machine] [DecidableEq Machine]
    [Fintype Job] (P : (Machine → Job → ℝ) → Prop) :
    IsApproxSchedulingAlg (optSchedule (Machine := Machine) (Job := Job)) P 1 := by
  intro p _
  rw [makespan_optSchedule, one_mul]

/-- If `Job` is nonempty and `p` is strictly positive, `0 < optMakespan p`. -/
theorem optMakespan_pos [Fintype Machine] [Nonempty Machine] [DecidableEq Machine] [Fintype Job]
    [Nonempty Job] {p : Machine → Job → ℝ} (hp : IsPositiveProfile p) :
    0 < optMakespan p := by
  obtain ⟨σ, hσ⟩ := exists_makespan_eq_optMakespan p
  obtain ⟨j₀⟩ := ‹Nonempty Job›
  rw [← hσ]
  calc 0 < p (σ j₀) j₀ := hp (σ j₀) j₀
    _ ≤ ∑ j with σ j = σ j₀, p (σ j₀) j :=
        Finset.single_le_sum (fun j _ ↦ (hp (σ j₀) j).le) (by simp)
    _ = load p σ (σ j₀) := rfl
    _ ≤ makespan p σ := load_le_makespan p σ (σ j₀)

/-- If `Job` is nonempty and `p` is strictly positive, `0 < makespan p σ` for every schedule `σ`. -/
theorem makespan_pos [Fintype Machine] [Nonempty Machine] [DecidableEq Machine] [Fintype Job]
    [Nonempty Job] {p : Machine → Job → ℝ} (hp : IsPositiveProfile p) (σ : Job → Machine) :
    0 < makespan p σ :=
  (optMakespan_pos hp).trans_le (optMakespan_le_makespan p σ)

/-- On nonnegative profiles, `p (σ j) j ≤ makespan p σ`. -/
theorem entry_le_makespan [Fintype Machine] [Nonempty Machine] [DecidableEq Machine] [Fintype Job]
    {p : Machine → Job → ℝ} (hp : IsNonnegProfile p) (σ : Job → Machine) (j : Job) :
    p (σ j) j ≤ makespan p σ := by
  refine le_trans ?_ (load_le_makespan p σ (σ j))
  exact Finset.single_le_sum (fun l _ ↦ hp (σ j) l) (by simp)

end LearningAugmented

/-! ### Weighted-greedy allocations with fixed tie-breaking and explicit DSIC payments -/

section WeightedMin

variable {Machine Job : Type*}

/-- Machine `i` wins job `j` under scaling weights `r` and fixed tie-breaking rank `prio : Machine
→ ℕ` (smaller `prio` breaks ties first, then smaller `Machine` index) if `r i j * p i j` is
minimum and `i` beats every tied machine under `(prio, id)`. -/
@[expose] def WeightedWins [LinearOrder Machine] (r : Machine → Job → ℝ)
    (prio : Job → Machine → ℕ) (p : Machine → Job → ℝ) (j : Job) (i : Machine) : Prop :=
  ∀ k : Machine, k ≠ i →
    r i j * p i j ≤ r k j * p k j ∧
      (prio j k < prio j i ∨ (prio j k = prio j i ∧ k < i) →
        r i j * p i j < r k j * p k j)

theorem WeightedWins.unique [LinearOrder Machine] {r : Machine → Job → ℝ}
    {prio : Job → Machine → ℕ} {p : Machine → Job → ℝ} {j : Job} {i₁ i₂ : Machine}
    (h₁ : WeightedWins r prio p j i₁) (h₂ : WeightedWins r prio p j i₂) : i₁ = i₂ := by
  by_contra hne
  have h12 := h₁ i₂ (Ne.symm hne)
  have h21 := h₂ i₁ hne
  rcases lt_trichotomy (prio j i₁) (prio j i₂) with hlt | heq | hgt
  · exact absurd (h21.2 (Or.inl hlt)) (not_lt.mpr h12.1)
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (h21.2 (Or.inr ⟨heq, hlt⟩)) (not_lt.mpr h12.1)
    · exact absurd (h12.2 (Or.inr ⟨heq.symm, hgt⟩)) (not_lt.mpr h21.1)
  · exact absurd (h12.2 (Or.inl hgt)) (not_lt.mpr h21.1)

theorem exists_weightedWins [LinearOrder Machine] [Finite Machine] [Nonempty Machine]
    (r : Machine → Job → ℝ) (prio : Job → Machine → ℕ) (p : Machine → Job → ℝ) (j : Job) :
    ∃ i : Machine, WeightedWins r prio p j i := by
  have := Fintype.ofFinite Machine
  let minVal : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ r k j * p k j)
  let M : Finset Machine := Finset.univ.filter fun k ↦ r k j * p k j = minVal
  have hM : M.Nonempty := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k ↦ r k j * p k j)
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩
  let minPrio : ℕ := M.inf' hM (prio j)
  let M' : Finset Machine := M.filter fun k ↦ prio j k = minPrio
  have hM' : M'.Nonempty := by
    obtain ⟨k, hk, hpk⟩ := Finset.exists_mem_eq_inf' hM (prio j)
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hpk.symm⟩⟩
  let i₀ : Machine := M'.min' hM'
  have hi₀M' : i₀ ∈ M' := Finset.min'_mem M' hM'
  have hi₀M : i₀ ∈ M := (Finset.mem_filter.mp hi₀M').1
  have hi₀Val : r i₀ j * p i₀ j = minVal := (Finset.mem_filter.mp hi₀M).2
  have hi₀Prio : prio j i₀ = minPrio := (Finset.mem_filter.mp hi₀M').2
  refine ⟨i₀, fun k hki ↦ ?_⟩
  have hle : r i₀ j * p i₀ j ≤ r k j * p k j := by
    rw [hi₀Val]
    exact Finset.inf'_le (fun m ↦ r m j * p m j) (Finset.mem_univ k)
  refine ⟨hle, fun hbetter ↦ hle.lt_of_ne fun heq ↦ ?_⟩
  have hkM : k ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq.symm.trans hi₀Val⟩
  have hkPrio_ge : minPrio ≤ prio j k := Finset.inf'_le (prio j) hkM
  rcases hbetter with hplt | ⟨hpeq, hklt⟩
  · omega
  · have hkM' : k ∈ M' := Finset.mem_filter.mpr ⟨hkM, hpeq.trans hi₀Prio⟩
    exact not_le.mpr hklt (Finset.min'_le M' k hkM')

/-- **Weighted-greedy allocation rule**: assigns each job `j` to the unique machine minimizing
`r i j * p i j`, breaking ties first by smaller `prio j i` and then by smaller `Machine` index. -/
noncomputable def weightedMinAlloc [LinearOrder Machine] [Finite Machine] [Nonempty Machine]
    (r : Machine → Job → ℝ) (prio : Job → Machine → ℕ) : AllocRule Machine Job :=
  fun p j ↦ (exists_weightedWins r prio p j).choose

theorem weightedWins_weightedMinAlloc [LinearOrder Machine] [Finite Machine] [Nonempty Machine]
    (r : Machine → Job → ℝ) (prio : Job → Machine → ℕ) (p : Machine → Job → ℝ) (j : Job) :
    WeightedWins r prio p j (weightedMinAlloc r prio p j) :=
  (exists_weightedWins r prio p j).choose_spec

theorem weightedMinAlloc_eq_iff [LinearOrder Machine] [Finite Machine] [Nonempty Machine]
    {r : Machine → Job → ℝ} {prio : Job → Machine → ℕ} {p : Machine → Job → ℝ}
    {j : Job} {i : Machine} :
    weightedMinAlloc r prio p j = i ↔ WeightedWins r prio p j i :=
  ⟨fun h ↦ h ▸ weightedWins_weightedMinAlloc r prio p j,
    fun h ↦ (weightedWins_weightedMinAlloc r prio p j).unique h⟩

theorem weightedMinAlloc_le [LinearOrder Machine] [Finite Machine] [Nonempty Machine]
    (r : Machine → Job → ℝ) (prio : Job → Machine → ℕ) (p : Machine → Job → ℝ)
    (j : Job) (k : Machine) :
    r (weightedMinAlloc r prio p j) j * p (weightedMinAlloc r prio p j) j ≤ r k j * p k j := by
  rcases eq_or_ne k (weightedMinAlloc r prio p j) with rfl | hne
  · exact le_rfl
  · exact (weightedWins_weightedMinAlloc r prio p j k hne).1

theorem weightedMinAlloc_lt_of_prio_lt [LinearOrder Machine] [Finite Machine] [Nonempty Machine]
    {r : Machine → Job → ℝ} {prio : Job → Machine → ℕ} {p : Machine → Job → ℝ}
    {j : Job} {k : Machine} (hprio : prio j k < prio j (weightedMinAlloc r prio p j)) :
    r (weightedMinAlloc r prio p j) j * p (weightedMinAlloc r prio p j) j < r k j * p k j := by
  have hne : k ≠ weightedMinAlloc r prio p j := fun h ↦ by rw [h] at hprio; exact lt_irrefl _ hprio
  exact (weightedWins_weightedMinAlloc r prio p j k hne).2 (Or.inl hprio)

/-- Weighted second-lowest threshold `(min_{k ≠ i} r k j * p k j) / r i j`, equal to `0` when
`Machine` is a subsingleton. -/
noncomputable def weightedThreshold [Fintype Machine] [DecidableEq Machine]
    (r : Machine → Job → ℝ) (p : Machine → Job → ℝ) (i : Machine) (j : Job) : ℝ :=
  if h : (Finset.univ.erase i).Nonempty then
    ((Finset.univ.erase i).inf' h fun k ↦ r k j * p k j) / r i j
  else 0

theorem weightedThreshold_update [Fintype Machine] [DecidableEq Machine]
    (r : Machine → Job → ℝ) (p : Machine → Job → ℝ) (i : Machine) (row : Job → ℝ) (j : Job) :
    weightedThreshold r (Function.update p i row) i j = weightedThreshold r p i j := by
  unfold weightedThreshold
  split_ifs with h
  · congr 1
    exact Finset.inf'_congr h rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  · rfl

private theorem erase_univ_nonempty [Fintype Machine] [DecidableEq Machine] [Nontrivial Machine]
    (i : Machine) : (Finset.univ.erase i).Nonempty := by
  obtain ⟨k, hki⟩ := exists_ne i
  exact ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩

theorem le_weightedThreshold_of_eq [LinearOrder Machine] [Fintype Machine] [Nontrivial Machine]
    {r : Machine → Job → ℝ} (hr : ∀ k j, 0 < r k j) {p : Machine → Job → ℝ}
    {i : Machine} {j : Job} {prio : Job → Machine → ℕ}
    (hwin : weightedMinAlloc r prio p j = i) :
    p i j ≤ weightedThreshold r p i j := by
  have hne := erase_univ_nonempty i
  unfold weightedThreshold
  rw [dite_eq_left hne, le_div_iff₀ (hr i j), Finset.le_inf'_iff]
  intro k _
  rw [mul_comm, ← hwin]
  exact weightedMinAlloc_le r prio p j k

theorem weightedThreshold_le_of_ne [LinearOrder Machine] [Fintype Machine] [Nontrivial Machine]
    {r : Machine → Job → ℝ} (hr : ∀ k j, 0 < r k j) {p : Machine → Job → ℝ}
    {i : Machine} {j : Job} {prio : Job → Machine → ℕ}
    (hlose : weightedMinAlloc r prio p j ≠ i) :
    weightedThreshold r p i j ≤ p i j := by
  have hne := erase_univ_nonempty i
  unfold weightedThreshold
  rw [dite_eq_left hne, div_le_iff₀ (hr i j)]
  calc (Finset.univ.erase i).inf' hne (fun k ↦ r k j * p k j)
      ≤ r (weightedMinAlloc r prio p j) j * p (weightedMinAlloc r prio p j) j :=
        Finset.inf'_le (fun k ↦ r k j * p k j)
          (Finset.mem_erase.mpr ⟨hlose, Finset.mem_univ _⟩)
    _ ≤ r i j * p i j := weightedMinAlloc_le r prio p j i
    _ = p i j * r i j := mul_comm _ _

/-- The **weighted-greedy mechanism** pairing `weightedMinAlloc r prio` with weighted second-price
compensation `∑_{j : alloc p j = i} weightedThreshold r p i j`. -/
@[expose] noncomputable def weightedMinMechanism [LinearOrder Machine] [Fintype Machine]
    [Nonempty Machine] [Fintype Job] (r : Machine → Job → ℝ)
    (prio : Job → Machine → ℕ) : Mechanism Machine Job where
  alloc := weightedMinAlloc r prio
  pay p i := ∑ j with weightedMinAlloc r prio p j = i, weightedThreshold r p i j

/-- Every weighted-greedy mechanism with strictly positive scalars `r(i,j) > 0` and fixed
tie-breaking priority `prio` is dominant-strategy incentive compatible (DSIC) across all real
processing-time profiles. -/
theorem weightedMinMechanism_isDSIC [LinearOrder Machine] [Fintype Machine] [Nonempty Machine]
    [Fintype Job] {r : Machine → Job → ℝ} (hr : ∀ k j, 0 < r k j)
    (prio : Job → Machine → ℕ) :
    (weightedMinMechanism r prio).IsDSIC := by
  rcases subsingleton_or_nontrivial Machine with hsub | hnontriv
  · intro i b row
    have hall : ∀ t : Machine → Job → ℝ, weightedMinAlloc r prio t = fun _ ↦ i := fun t ↦ by
      funext j
      exact Subsingleton.elim _ _
    simp only [Mechanism.utility, weightedMinMechanism, hall, weightedThreshold_update, le_rfl]
  · intro i b row
    set b' := Function.update b i row
    have hrewrite : ∀ t : Machine → Job → ℝ,
        (weightedMinMechanism r prio).utility i row t =
          ∑ j : Job,
            if weightedMinAlloc r prio t j = i then weightedThreshold r t i j - row j else 0 := by
      intro t
      simp only [Mechanism.utility, weightedMinMechanism, rowLoad, Finset.sum_filter,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hrewrite b, hrewrite b']
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [weightedThreshold_update]
    by_cases hwin' : weightedMinAlloc r prio b' j = i
    · have hle : row j ≤ weightedThreshold r b i j := by
        simpa [b', weightedThreshold_update] using le_weightedThreshold_of_eq hr hwin'
      split_ifs <;> linarith
    · have hge : weightedThreshold r b i j ≤ row j := by
        simpa [b', weightedThreshold_update] using weightedThreshold_le_of_ne hr hwin'
      split_ifs <;> linarith

/-- Every weighted-greedy mechanism with strictly positive scalars is individually rational when
there are at least two machines (`[Nontrivial Machine]`). -/
theorem weightedMinMechanism_isIR [LinearOrder Machine] [Fintype Machine] [Nontrivial Machine]
    [Fintype Job] {r : Machine → Job → ℝ} (hr : ∀ k j, 0 < r k j)
    (prio : Job → Machine → ℕ) :
    (weightedMinMechanism r prio).IsIR := by
  intro i p
  rw [Mechanism.utility, weightedMinMechanism, rowLoad]
  dsimp only
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun j hj ↦ ?_
  have := le_weightedThreshold_of_eq hr (Finset.mem_filter.mp hj).2
  linarith

/-- Every weighted-greedy allocation rule with strictly positive scalars `r(i,j) > 0` satisfies
the Monotonicity Property (`main.tex:249-252`) coordinatewise and globally. -/
theorem weightedMinAlloc_isMonotone [LinearOrder Machine] [Finite Machine] [Nonempty Machine]
    [Fintype Job] {r : Machine → Job → ℝ} (hr : ∀ k j, 0 < r k j)
    (prio : Job → Machine → ℕ) :
    IsMonotone (weightedMinAlloc r prio) := by
  have := Fintype.ofFinite Machine
  intro i p row row'
  rw [sum_allocInd_sub_mul_eq_rowLoad]
  have hw := (weightedMinMechanism_isDSIC hr prio).isDSICOn (fun _ ↦ Set.univ)
    |>.rowLoad_sub_le (i := i) (b := p) (r := row) (r' := row')
      (fun _ ↦ Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
  dsimp only [weightedMinMechanism] at hw
  linarith

end WeightedMin

end Papers.arxiv_2209_04058
