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

public import Papers.arxiv_2205_02351.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Little-Preemptive Distributions and Section 4.1 Construction

This module formalizes the little-preemptive distribution concepts and the positive schedule
constructions of Section 4.1 (`main.tex:417-459`) of Nodari Vakhania,
*On Preemptive Scheduling of Unrelated Machines Using Linear Programming* (`arXiv:2205.02351`),
together with sharp repaired preemption bounds:

* `littlePreemptiveSchedule`: literal Section 4.1 schedule construction (scheduling each
  preempted job across its machines in ascending machine-index order from time `0`, then packing
  entire jobs around each machine's unique preempted slot).
* `rightAlignedLittlePreemptiveSchedule`: right-aligned refinement placing each preempted job's
  final part at `[C - t_{i,j}, C)`.
* `section_4_1_littlePreemptive_feasible` and `section_4_1_littlePreemptive_optimal`:
  feasibility, distribution preservation, makespan `≤ C`, global optimality when `d.LP2Optimal C`,
  and the sharp bound `≤ 2 (m - 1)` preemptions for the literal procedure.
* `section_4_1_rightAligned_feasible` and `section_4_1_rightAligned_optimal`: sharp bound
  `≤ 2 m - 3` preemptions for `m ≥ 2` and global optimality when `d.LP2Optimal C`.

Counterexamples to `main.tex:429-430` and the `2 m - 4` preemption bound, as well as Section 4.2
(both positive and negative results), live in `Papers.«arxiv-2205.02351».LittlePreemptiveSec42`.

## Main definitions

* `Distribution.IsPreemptedJob`, `Distribution.IsPreemptedPart`,
  `Distribution.AtMostOnePreemptedPerMachine`, `Distribution.activeMachinesCard`,
  `Distribution.distPreemptions`, `Distribution.preemptedPartCount`.
* `preemptedPartStart`, `littlePreemptiveSchedule`, `rightAlignedLittlePreemptiveSchedule`.

## Main results

* `section_4_1_littlePreemptive_feasible`, `section_4_1_littlePreemptive_optimal`,
  `section_4_1_rightAligned_feasible`, `section_4_1_rightAligned_optimal`.
* `littlePreemptiveSchedule_activeSet_preempted`: exact active interval of a preempted part.
-/

public section

namespace Papers.arxiv_2205_02351

open Finset

/-! ### Little-preemptive distribution predicates -/

namespace Distribution

variable {M J : Type*} [Fintype M] {inst : UnrelatedInstance M J}

/-- A job `j` is **preempted** in distribution `d` if it receives strictly positive processing
time on at least two distinct machines. -/
def IsPreemptedJob (d : Distribution inst) (j : J) : Prop :=
  ∃ i₁ i₂ : M, i₁ ≠ i₂ ∧ 0 < d.timeMatrix i₁ j ∧ 0 < d.timeMatrix i₂ j

/-- `(i, j)` is a **preempted job part** in distribution `d` if `j` is preempted and machine `i`
processes a strictly positive part of `j`. -/
def IsPreemptedPart (d : Distribution inst) (i : M) (j : J) : Prop :=
  d.IsPreemptedJob j ∧ 0 < d.timeMatrix i j

/-- A distribution has **at most one preempted job part per machine** (`main.tex:430, 446, 483`). -/
def AtMostOnePreemptedPerMachine (d : Distribution inst) : Prop :=
  ∀ (i : M) (j₁ j₂ : J), d.IsPreemptedPart i j₁ → d.IsPreemptedPart i j₂ → j₁ = j₂

/-- Number of machines receiving strictly positive processing time for job `j` in `d`. -/
noncomputable def activeMachinesCard (d : Distribution inst) (j : J) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : M => 0 < d.timeMatrix i j).card

/-- Number of preemptions inherent in distribution `d`: `∑_j (|M_+(j)| - 1)`. -/
noncomputable def distPreemptions [Fintype J] (d : Distribution inst) : ℕ :=
  ∑ j : J, (d.activeMachinesCard j - 1)

/-- Total number of preempted job parts in distribution `d`. -/
noncomputable def preemptedPartCount [Fintype J] (d : Distribution inst) : ℕ := by
  classical
  exact ∑ j : J, if d.IsPreemptedJob j then d.activeMachinesCard j else 0

theorem isPreemptedJob_iff (d : Distribution inst) (j : J) :
    d.IsPreemptedJob j ↔
      ∃ i₁ i₂ : M, i₁ ≠ i₂ ∧ 0 < d.timeMatrix i₁ j ∧ 0 < d.timeMatrix i₂ j := by rfl

theorem isPreemptedPart_iff (d : Distribution inst) (i : M) (j : J) :
    d.IsPreemptedPart i j ↔ d.IsPreemptedJob j ∧ 0 < d.timeMatrix i j := by rfl

theorem atMostOnePreemptedPerMachine_iff (d : Distribution inst) :
    d.AtMostOnePreemptedPerMachine ↔
      ∀ (i : M) (j₁ j₂ : J), d.IsPreemptedPart i j₁ → d.IsPreemptedPart i j₂ → j₁ = j₂ := by rfl

theorem activeMachinesCard_eq (d : Distribution inst) (j : J)
    [DecidablePred fun i : M => 0 < d.timeMatrix i j] :
    d.activeMachinesCard j = (Finset.univ.filter fun i : M => 0 < d.timeMatrix i j).card := by
  classical
  unfold activeMachinesCard
  congr 1
  exact Finset.filter_congr_decidable _ _ _

theorem distPreemptions_eq_sum [Fintype J] (d : Distribution inst) :
    d.distPreemptions = ∑ j : J, (d.activeMachinesCard j - 1) := by rfl

theorem preemptedPartCount_eq_sum [Fintype J] (d : Distribution inst)
    [DecidablePred d.IsPreemptedJob] :
    d.preemptedPartCount = ∑ j : J, if d.IsPreemptedJob j then d.activeMachinesCard j else 0 := by
  classical
  unfold preemptedPartCount
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : d.IsPreemptedJob j <;> simp [h]

theorem eq_zero_of_not_isPreemptedJob {d : Distribution inst} {j : J}
    (hnp : ¬ d.IsPreemptedJob j) {i₁ i₂ : M} (hpos : 0 < d.timeMatrix i₁ j) (hne : i₁ ≠ i₂) :
    d.timeMatrix i₂ j = 0 := by
  by_contra hnz
  have hpos2 : 0 < d.timeMatrix i₂ j := lt_of_le_of_ne (d.timeMatrix_nonneg i₂ j) (Ne.symm hnz)
  exact hnp ⟨i₁, i₂, hne, hpos, hpos2⟩

theorem two_le_activeMachinesCard_iff (d : Distribution inst) (j : J) :
    2 ≤ d.activeMachinesCard j ↔ d.IsPreemptedJob j := by
  classical
  unfold activeMachinesCard IsPreemptedJob
  have h21 : 2 ≤ (Finset.univ.filter fun i : M => 0 < d.timeMatrix i j).card ↔
      1 < (Finset.univ.filter fun i : M => 0 < d.timeMatrix i j).card := by omega
  rw [h21, Finset.one_lt_card_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i₁, i₂, h1, h2, hne⟩; exact ⟨i₁, i₂, hne, h1, h2⟩
  · rintro ⟨i₁, i₂, hne, h1, h2⟩; exact ⟨i₁, i₂, h1, h2, hne⟩

end Distribution

/-! ### Shifting packed blocks around a single reserved hole `[a, b)` -/

section ShiftAvoiding

variable {M J : Type*}

private noncomputable def shiftBlock (a b : ℝ) (_hab : a ≤ b) (bk : Block M J) : List (Block M J) :=
  if h₁ : bk.stop ≤ a then
    [bk]
  else if h₂ : a ≤ bk.start then
    [⟨bk.machine, bk.job, bk.start + (b - a), bk.stop + (b - a), by linarith [bk.start_lt_stop]⟩]
  else
    [⟨bk.machine, bk.job, bk.start, a, by linarith⟩,
     ⟨bk.machine, bk.job, b, bk.stop + (b - a), by linarith [bk.start_lt_stop]⟩]

private lemma shiftBlock_mem_props {a b : ℝ} (hab : a ≤ b) (bk : Block M J) {c : Block M J}
    (hc : c ∈ shiftBlock a b hab bk) :
    c.machine = bk.machine ∧ c.job = bk.job ∧ bk.start ≤ c.start ∧
      c.stop ≤ bk.stop + (b - a) ∧ Disjoint c.interval (Set.Ico a b) := by
  unfold shiftBlock at hc
  split_ifs at hc with h₁ h₂
  · simp only [List.mem_singleton] at hc; subst hc
    refine ⟨rfl, rfl, le_rfl, by linarith, ?_⟩
    rw [Block.interval_eq, Set.disjoint_iff]
    rintro x ⟨⟨_, hx2⟩, ⟨hx3, _⟩⟩; linarith
  · simp only [List.mem_singleton] at hc; subst hc
    refine ⟨rfl, rfl, by linarith, le_rfl, ?_⟩
    rw [Block.interval_eq, Set.disjoint_iff]
    rintro x ⟨⟨hx1, _⟩, ⟨_, hx4⟩⟩; linarith
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine ⟨rfl, rfl, le_rfl, by linarith, ?_⟩
      rw [Block.interval_eq, Set.disjoint_iff]
      rintro x ⟨⟨_, hx2⟩, ⟨hx3, _⟩⟩; linarith
    · refine ⟨rfl, rfl, by linarith, le_rfl, ?_⟩
      rw [Block.interval_eq, Set.disjoint_iff]
      rintro x ⟨⟨hx1, _⟩, ⟨_, hx4⟩⟩; linarith

private lemma shiftBlock_disjoint_self {a b : ℝ} (hab : a ≤ b) (bk : Block M J) :
    ∀ x y : Fin (shiftBlock a b hab bk).length, x ≠ y →
      Disjoint ((shiftBlock a b hab bk)[x]).interval ((shiftBlock a b hab bk)[y]).interval := by
  intro x y hxy
  refine Schedule.pairwise_of_listPairwise (R := fun _ _ => True) (fun _ _ _ => trivial)
    ?_ x y hxy trivial
  unfold shiftBlock
  split_ifs with h₁ h₂
  · simp
  · simp
  · simp only [List.pairwise_cons, List.Pairwise.nil, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true]
    intro _
    rw [Block.interval_eq, Block.interval_eq,
      disjoint_Ico_iff (by linarith) (by linarith [bk.start_lt_stop])]
    exact Or.inl hab

private lemma shiftBlock_stop_le_start {a b : ℝ} (hab : a ≤ b) {bk₁ bk₂ : Block M J}
    (hle : bk₁.stop ≤ bk₂.start) {c₁ c₂ : Block M J}
    (hc₁ : c₁ ∈ shiftBlock a b hab bk₁) (hc₂ : c₂ ∈ shiftBlock a b hab bk₂) :
    c₁.stop ≤ c₂.start := by
  by_cases h₁ : bk₁.stop ≤ a
  · have hc₁_stop : c₁.stop ≤ bk₁.stop := by
      unfold shiftBlock at hc₁
      simp only [h₁, ↓reduceDIte, List.mem_singleton] at hc₁
      rw [hc₁]
    have hc₂_start := (shiftBlock_mem_props hab bk₂ hc₂).2.2.1
    linarith
  · push Not at h₁
    have h₂ : a ≤ bk₂.start := by linarith
    have hc₁_stop := (shiftBlock_mem_props hab bk₁ hc₁).2.2.2.1
    have hc₂_start : bk₂.start + (b - a) ≤ c₂.start := by
      unfold shiftBlock at hc₂
      have hnot : ¬ bk₂.stop ≤ a := by linarith [bk₂.start_lt_stop]
      simp only [hnot, h₂, ↓reduceDIte, List.mem_singleton] at hc₂
      rw [hc₂]
    linarith

private lemma shiftBlock_disjoint_of_disjoint {a b : ℝ} (hab : a ≤ b) {bk₁ bk₂ : Block M J}
    (hdisj : Disjoint bk₁.interval bk₂.interval) {c₁ c₂ : Block M J}
    (hc₁ : c₁ ∈ shiftBlock a b hab bk₁) (hc₂ : c₂ ∈ shiftBlock a b hab bk₂) :
    Disjoint c₁.interval c₂.interval := by
  rw [Block.interval_eq, Block.interval_eq, disjoint_Ico_iff bk₁.start_lt_stop bk₂.start_lt_stop]
    at hdisj
  rw [Block.interval_eq, Block.interval_eq, disjoint_Ico_iff c₁.start_lt_stop c₂.start_lt_stop]
  rcases hdisj with h1 | h2
  · exact Or.inl (shiftBlock_stop_le_start hab h1 hc₁ hc₂)
  · exact Or.inr (shiftBlock_stop_le_start hab h2 hc₂ hc₁)

private lemma shiftBlock_duration {a b : ℝ} (hab : a ≤ b) (bk : Block M J) :
    intervalListDuration ((shiftBlock a b hab bk).map fun c => (c.start, c.stop)) =
      bk.stop - bk.start := by
  unfold shiftBlock
  split_ifs with h₁ h₂
  · simp
  · simp
  · simp; ring

private lemma shiftBlock_length_le_two {a b : ℝ} (hab : a ≤ b) (bk : Block M J) :
    (shiftBlock a b hab bk).length ≤ 2 := by
  unfold shiftBlock
  split_ifs <;> simp

private lemma shiftBlock_length_eq_one_of_not_straddle {a b : ℝ} (hab : a ≤ b) (bk : Block M J)
    (h : ¬ (bk.start < a ∧ a < bk.stop)) :
    (shiftBlock a b hab bk).length = 1 := by
  unfold shiftBlock
  by_cases h₁ : bk.stop ≤ a
  · simp [h₁]
  · by_cases h₂ : a ≤ bk.start
    · simp [h₁, h₂]
    · exfalso; exact h ⟨by linarith, by linarith⟩

/-- Pairwise relation-guarded disjointness across `List.flatMap` of block lists. -/
theorem pairwise_flatMap_rel {α : Type*} {R : Block M J → Block M J → Prop}
    (hRs : ∀ x y, R x y → R y x) (f : α → List (Block M J)) (L : List α)
    (hself : ∀ x ∈ L, ∀ u v : Fin (f x).length, u ≠ v →
      R (f x)[u] (f x)[v] → Disjoint ((f x)[u]).interval ((f x)[v]).interval)
    (hcross : ∀ u v : Fin L.length, u ≠ v → ∀ c₁ ∈ f L[u], ∀ c₂ ∈ f L[v],
      R c₁ c₂ → Disjoint c₁.interval c₂.interval) :
    ∀ u v : Fin (L.flatMap f).length, u ≠ v →
      R (L.flatMap f)[u] (L.flatMap f)[v] →
      Disjoint ((L.flatMap f)[u]).interval ((L.flatMap f)[v]).interval := by
  induction L with
  | nil => intro u; exact Fin.elim0 u
  | cons x tl ih =>
    simp only [List.flatMap_cons]
    refine Schedule.pairwise_blocks_append hRs
      (fun u v huv hR => hself x List.mem_cons_self u v huv hR) ?_ ?_
    · refine ih (fun y hy => hself y (List.mem_cons_of_mem _ hy)) ?_
      intro i j hij c₁ hc₁ c₂ hc₂ hR
      exact hcross ⟨i.1 + 1, by simp [i.isLt]⟩ ⟨j.1 + 1, by simp [j.isLt]⟩
        (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
        c₁ hc₁ c₂ hc₂ hR
    · intro c₁ hc₁ c₂ hc₂ hR
      obtain ⟨y, hy, hc₂y⟩ := List.mem_flatMap.mp hc₂
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      exact hcross ⟨0, by simp⟩ ⟨k + 1, by simp [hk]⟩ (by simp [Fin.ext_iff]) c₁ hc₁ c₂ hc₂y hR

private lemma pairwise_flatMap_disjoint {α : Type*} (f : α → List (Block M J)) (L : List α)
    (hself : ∀ x ∈ L, ∀ u v : Fin (f x).length, u ≠ v →
      Disjoint ((f x)[u]).interval ((f x)[v]).interval)
    (hcross : ∀ u v : Fin L.length, u ≠ v → ∀ c₁ ∈ f L[u], ∀ c₂ ∈ f L[v],
      Disjoint c₁.interval c₂.interval) :
    ∀ u v : Fin (L.flatMap f).length, u ≠ v →
      Disjoint ((L.flatMap f)[u]).interval ((L.flatMap f)[v]).interval :=
  fun u v huv => pairwise_flatMap_rel (R := fun _ _ => True) (fun _ _ _ => trivial) f L
    (fun x hx u v huv _ => hself x hx u v huv)
    (fun u v huv c₁ hc₁ c₂ hc₂ _ => hcross u v huv c₁ hc₁ c₂ hc₂) u v huv trivial

end ShiftAvoiding

/-! ### Section 4.1: Schedule construction for simultaneously released jobs -/

section Section41

variable {M J : Type*} [Fintype M] [LinearOrder M] [Fintype J]

/-- Start time of a preempted part `(i, j)` in Section 4.1 (`rightAlign = false` uses literal
cumulative prefix sums `∑_{i' < i} t_{i', j}`; `rightAlign = true` aligns the last machine of
each preempted job to finish at `C`). -/
noncomputable def preemptedPartStart {inst : UnrelatedInstance M J} (d : Distribution inst)
    (C : ℝ) (rightAlign : Bool) (i : M) (j : J) : ℝ := by
  classical
  exact if rightAlign && ∀ i' : M, i < i' → d.timeMatrix i' j = 0 then
    C - d.timeMatrix i j
  else
    ∑ i' ∈ Finset.univ.filter (fun i' : M => i' < i), d.timeMatrix i' j

omit [Fintype J] in
theorem preemptedPartStart_false_eq {inst : UnrelatedInstance M J} (d : Distribution inst)
    (C : ℝ) (i : M) (j : J) :
    preemptedPartStart d C false i j =
      ∑ i' ∈ Finset.univ.filter (fun i' : M => i' < i), d.timeMatrix i' j := by
  classical
  unfold preemptedPartStart
  simp

private lemma preemptedPartStart_bounds {inst : UnrelatedInstance M J} {d : Distribution inst}
    {C : ℝ} (hLP2 : d.LP2Feasible C) (rightAlign : Bool) (i : M) (j : J) :
    0 ≤ preemptedPartStart d C rightAlign i j ∧
      preemptedPartStart d C rightAlign i j + d.timeMatrix i j ≤ C := by
  classical
  have hjl : d.jobLoad j ≤ C := ((Distribution.lp2Feasible_iff d C).mp hLP2).2.2 j
  rw [Distribution.jobLoad_eq_sum] at hjl
  unfold preemptedPartStart
  split_ifs with hlast
  · have hle : d.timeMatrix i j ≤ C :=
      (Finset.single_le_sum (fun k _ => d.timeMatrix_nonneg k j) (Finset.mem_univ i)).trans hjl
    exact ⟨by linarith, by linarith⟩
  · have hnn : 0 ≤ ∑ i' ∈ Finset.univ.filter (fun i' : M => i' < i), d.timeMatrix i' j :=
      Finset.sum_nonneg fun k _ => d.timeMatrix_nonneg k j
    have hnotin : i ∉ Finset.univ.filter (fun i' : M => i' < i) := by simp
    have hsum_le :
        (∑ i' ∈ Finset.univ.filter (fun i' : M => i' < i), d.timeMatrix i' j) +
          d.timeMatrix i j ≤ ∑ i' : M, d.timeMatrix i' j := by
      rw [add_comm, ← Finset.sum_insert (f := fun k => d.timeMatrix k j) hnotin]
      exact Finset.sum_le_univ_sum_of_nonneg fun k => d.timeMatrix_nonneg k j
    exact ⟨hnn, by linarith⟩

private lemma preemptedPart_stop_le_start_of_lt {inst : UnrelatedInstance M J}
    {d : Distribution inst} {C : ℝ} (hLP2 : d.LP2Feasible C) (rightAlign : Bool)
    {i₁ i₂ : M} {j : J} (hlt : i₁ < i₂)
    (hpos₂ : 0 < d.timeMatrix i₂ j) :
    preemptedPartStart d C rightAlign i₁ j + d.timeMatrix i₁ j ≤
      preemptedPartStart d C rightAlign i₂ j := by
  classical
  have hjl : d.jobLoad j ≤ C := ((Distribution.lp2Feasible_iff d C).mp hLP2).2.2 j
  rw [Distribution.jobLoad_eq_sum] at hjl
  have hnotlast₁ : ¬ ∀ i' : M, i₁ < i' → d.timeMatrix i' j = 0 := by
    intro h; linarith [h i₂ hlt]
  have hs₁ : preemptedPartStart d C rightAlign i₁ j =
      ∑ i' ∈ Finset.univ.filter (fun i' : M => i' < i₁), d.timeMatrix i' j := by
    unfold preemptedPartStart
    simp [hnotlast₁]
  rw [hs₁]
  have hsub : insert i₁ (Finset.univ.filter (fun i' : M => i' < i₁)) ⊆
      Finset.univ.filter (fun i' : M => i' < i₂) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with rfl | hk'
    · exact hlt
    · exact hk'.trans hlt
  have hnotin₁ : i₁ ∉ Finset.univ.filter (fun i' : M => i' < i₁) := by simp
  have hsum_le :
      (∑ i' ∈ Finset.univ.filter (fun i' : M => i' < i₁), d.timeMatrix i' j) +
        d.timeMatrix i₁ j ≤
      ∑ i' ∈ Finset.univ.filter (fun i' : M => i' < i₂), d.timeMatrix i' j := by
    rw [add_comm, ← Finset.sum_insert (f := fun k => d.timeMatrix k j) hnotin₁]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => d.timeMatrix_nonneg k j
  unfold preemptedPartStart
  split_ifs with hlast₂
  · have hnotin₂ : i₂ ∉ Finset.univ.filter (fun i' : M => i' < i₂) := by simp
    have hsum_tot :
        (∑ i' ∈ Finset.univ.filter (fun i' : M => i' < i₂), d.timeMatrix i' j) +
          d.timeMatrix i₂ j ≤ ∑ i' : M, d.timeMatrix i' j := by
      rw [add_comm, ← Finset.sum_insert (f := fun k => d.timeMatrix k j) hnotin₂]
      exact Finset.sum_le_univ_sum_of_nonneg fun k => d.timeMatrix_nonneg k j
    linarith
  · exact hsum_le

private noncomputable def entireListOn {inst : UnrelatedInstance M J} (d : Distribution inst)
    (i : M) : List (J × ℝ) := by
  classical
  exact ((Finset.univ.filter fun j : J => ¬ d.IsPreemptedJob j ∧ 0 < d.timeMatrix i j).toList).map
    fun j => (j, d.timeMatrix i j)

omit [LinearOrder M] in
private lemma entireListOn_props {inst : UnrelatedInstance M J} (d : Distribution inst) (i : M)
    [DecidablePred fun j : J => ¬ d.IsPreemptedJob j ∧ 0 < d.timeMatrix i j] :
    (∀ p ∈ entireListOn d i, 0 < p.2 ∧ ¬ d.IsPreemptedJob p.1 ∧ d.timeMatrix i p.1 = p.2) ∧
    ((entireListOn d i).map Prod.fst).Nodup ∧
    (∀ j : J, (j, d.timeMatrix i j) ∈ entireListOn d i ↔
      ¬ d.IsPreemptedJob j ∧ 0 < d.timeMatrix i j) ∧
    ((entireListOn d i).map Prod.snd).sum =
      ∑ j ∈ Finset.univ.filter (fun j : J => ¬ d.IsPreemptedJob j ∧ 0 < d.timeMatrix i j),
        d.timeMatrix i j := by
  let s := Finset.univ.filter fun j : J => ¬ d.IsPreemptedJob j ∧ 0 < d.timeMatrix i j
  have h1 : ∀ p ∈ entireListOn d i,
      0 < p.2 ∧ ¬ d.IsPreemptedJob p.1 ∧ d.timeMatrix i p.1 = p.2 := by
    intro p hp
    simp only [entireListOn, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    obtain ⟨j, ⟨hnp, hpos⟩, rfl⟩ := hp
    exact ⟨hpos, hnp, rfl⟩
  have h2 : ((entireListOn d i).map Prod.fst).Nodup := by
    unfold entireListOn
    rw [List.map_map]
    have : (Prod.fst ∘ fun j : J => (j, d.timeMatrix i j)) = id := rfl
    rw [this, List.map_id]
    exact Finset.nodup_toList _
  have h3 : ∀ j : J, (j, d.timeMatrix i j) ∈ entireListOn d i ↔
      ¬ d.IsPreemptedJob j ∧ 0 < d.timeMatrix i j := by
    intro j
    simp only [entireListOn, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨j', hj', rfl, _⟩; exact hj'
    · intro hj; exact ⟨j, hj, rfl, rfl⟩
  have h4 : ((entireListOn d i).map Prod.snd).sum = ∑ j ∈ s, d.timeMatrix i j := by
    classical
    unfold entireListOn
    rw [List.map_map]
    change ((Finset.toList _).map fun j => d.timeMatrix i j).sum = _
    rw [← List.sum_toFinset _ (Finset.nodup_toList _)]
    congr 1
    ext j
    simp [s]
  exact ⟨h1, h2, h3, h4⟩

private noncomputable def machineBlocks41 {inst : UnrelatedInstance M J} (d : Distribution inst)
    (C : ℝ) (rightAlign : Bool) (i : M) : List (Block M J) := by
  classical
  let raw := Schedule.packBlocks i 0 (entireListOn d i)
  exact if h : ∃ j : J, d.IsPreemptedPart i j then
    let j₀ := Classical.choose h
    have hj₀ : d.IsPreemptedPart i j₀ := Classical.choose_spec h
    let a := preemptedPartStart d C rightAlign i j₀
    let b := a + d.timeMatrix i j₀
    ⟨i, j₀, a, b, by linarith [hj₀.2]⟩ ::
      raw.flatMap (shiftBlock a b (by linarith [hj₀.2]))
  else
    raw

/-- Schedule from the Section 4.1 procedure (`main.tex:433-454`) when `rightAlign = false`,
or its right-aligned refinement (placing each preempted job's final part at `[C - t_{i,j}, C)`)
when `rightAlign = true`. -/
noncomputable def littlePreemptiveScheduleGen {inst : UnrelatedInstance M J} (d : Distribution inst)
    (C : ℝ) (rightAlign : Bool) : Schedule M J :=
  ⟨(Finset.univ : Finset M).toList.flatMap (machineBlocks41 d C rightAlign)⟩

/-- Literal Section 4.1 schedule construction (`main.tex:433-454`). -/
noncomputable def littlePreemptiveSchedule {inst : UnrelatedInstance M J} (d : Distribution inst)
    (C : ℝ) : Schedule M J :=
  littlePreemptiveScheduleGen d C false

/-- Right-aligned Section 4.1 schedule construction (achieving the sharp `2 m - 3` preemption
bound for `m ≥ 2`). -/
noncomputable def rightAlignedLittlePreemptiveSchedule {inst : UnrelatedInstance M J}
    (d : Distribution inst) (C : ℝ) : Schedule M J :=
  littlePreemptiveScheduleGen d C true

omit [Fintype M] [LinearOrder M] [Fintype J] in
private lemma fin_disj_of_eq {L₁ L₂ : List (Block M J)} (h : L₁ = L₂)
    (h₂ : ∀ u v : Fin L₂.length, u ≠ v → Disjoint (L₂[u]).interval (L₂[v]).interval) :
    ∀ u v : Fin L₁.length, u ≠ v → Disjoint (L₁[u]).interval (L₁[v]).interval := by
  subst h; exact h₂

private lemma machineBlocks41_props {inst : UnrelatedInstance M J} {d : Distribution inst}
    {C : ℝ} (hLP2 : d.LP2Feasible C) (h1 : d.AtMostOnePreemptedPerMachine)
    (rightAlign : Bool) (i : M)
    [DecidableEq J] [DecidablePred fun j : J => ¬ d.IsPreemptedJob j]
    [Decidable (∃ j : J, d.IsPreemptedPart i j ∧
      0 < preemptedPartStart d C rightAlign i j ∧
      preemptedPartStart d C rightAlign i j + d.timeMatrix i j < C)] :
    (∀ b ∈ machineBlocks41 d C rightAlign i,
      b.machine = i ∧ 0 ≤ b.start ∧ b.stop ≤ C ∧ 0 < d.timeMatrix i b.job ∧
      (d.IsPreemptedJob b.job →
        b.start = preemptedPartStart d C rightAlign i b.job ∧
        b.stop = b.start + d.timeMatrix i b.job)) ∧
    (∀ u v : Fin (machineBlocks41 d C rightAlign i).length, u ≠ v →
      Disjoint ((machineBlocks41 d C rightAlign i)[u]).interval
        ((machineBlocks41 d C rightAlign i)[v]).interval) ∧
    (∀ j : J,
      intervalListDuration
        (((machineBlocks41 d C rightAlign i).filter fun b => decide (b.job = j)).map
          fun b => (b.start, b.stop)) = d.timeMatrix i j) ∧
    (∀ j : J, d.IsPreemptedJob j →
      ((machineBlocks41 d C rightAlign i).filter fun b => decide (b.job = j)).length ≤ 1) ∧
    (∑ j ∈ Finset.univ.filter (fun j : J => ¬ d.IsPreemptedJob j),
      (((machineBlocks41 d C rightAlign i).filter fun b => decide (b.job = j)).length - 1) ≤
      if ∃ j : J, d.IsPreemptedPart i j ∧
          0 < preemptedPartStart d C rightAlign i j ∧
          preemptedPartStart d C rightAlign i j + d.timeMatrix i j < C
      then 1 else 0) := by
  classical
  obtain ⟨hL_mem, hL_nodup, hL_iff, hL_sum⟩ := entireListOn_props d i
  have hL_pos : ∀ p ∈ entireListOn d i, 0 < p.2 := fun p hp => (hL_mem p hp).1
  let raw := Schedule.packBlocks i 0 (entireListOn d i)
  have hraw_disj := Schedule.packBlocks_disjoint (m := i) (t := 0) hL_pos
  have hraw_mem := Schedule.packBlocks_mem_props (m := i) (t := 0) hL_pos
  have hml : d.machineLoad i ≤ C := ((Distribution.lp2Feasible_iff d C).mp hLP2).2.1 i
  rw [Distribution.machineLoad_eq_sum] at hml
  by_cases hex : ∃ j : J, d.IsPreemptedPart i j
  · set j₀ := Classical.choose hex
    have hj₀ : d.IsPreemptedPart i j₀ := Classical.choose_spec hex
    set a := preemptedPartStart d C rightAlign i j₀
    set b := a + d.timeMatrix i j₀
    have hab : a ≤ b := by linarith [hj₀.2]
    have hbounds := preemptedPartStart_bounds hLP2 rightAlign i j₀
    have hent_sum_le : ((entireListOn d i).map Prod.snd).sum + d.timeMatrix i j₀ ≤ C := by
      rw [hL_sum]
      have hnotin : j₀ ∉ Finset.univ.filter
          (fun j : J => ¬ d.IsPreemptedJob j ∧ 0 < d.timeMatrix i j) := by
        simp [hj₀.1]
      have hle : (∑ j ∈ Finset.univ.filter
            (fun j : J => ¬ d.IsPreemptedJob j ∧ 0 < d.timeMatrix i j), d.timeMatrix i j) +
            d.timeMatrix i j₀ ≤ ∑ j : J, d.timeMatrix i j := by
        rw [add_comm, ← Finset.sum_insert (f := fun j => d.timeMatrix i j) hnotin]
        exact Finset.sum_le_univ_sum_of_nonneg fun j => d.timeMatrix_nonneg i j
      linarith
    let b₀ : Block M J := ⟨i, j₀, a, b, by linarith [hj₀.2]⟩
    let shifted := raw.flatMap (shiftBlock a b hab)
    have hmb_eq : machineBlocks41 d C rightAlign i = b₀ :: shifted := by
      unfold machineBlocks41
      simp only [hex, ↓reduceDIte]
      rfl
    have hshift_props : ∀ c ∈ shifted,
        c.machine = i ∧ 0 ≤ c.start ∧ c.stop ≤ C ∧ ¬ d.IsPreemptedJob c.job ∧
        0 < d.timeMatrix i c.job ∧ Disjoint c.interval (Set.Ico a b) := by
      intro c hc
      obtain ⟨bk, hbk, hcbk⟩ := List.mem_flatMap.mp hc
      obtain ⟨hbm, hbs, hbe, dur, hdur_mem, _⟩ := hraw_mem bk hbk
      obtain ⟨hcm, hcj, hcs, hce, hdisj⟩ := shiftBlock_mem_props hab bk hcbk
      obtain ⟨hdpos, hnp, htm⟩ := hL_mem (bk.job, dur) hdur_mem
      have hstop_le : c.stop ≤ C := by linarith [hbounds.1, hbounds.2, hent_sum_le]
      refine ⟨hcm.trans hbm, by linarith, hstop_le, hcj ▸ hnp, hcj ▸ (htm ▸ hdpos), hdisj⟩
    have hshift_disj : ∀ u v : Fin shifted.length, u ≠ v →
        Disjoint (shifted[u]).interval (shifted[v]).interval :=
      pairwise_flatMap_disjoint (shiftBlock a b hab) raw
        (fun bk _ => shiftBlock_disjoint_self hab bk)
        (fun u v huv c₁ hc₁ c₂ hc₂ =>
          shiftBlock_disjoint_of_disjoint hab (hraw_disj u v huv) hc₁ hc₂)
    have hdisj_all : ∀ u v : Fin (b₀ :: shifted).length, u ≠ v →
        Disjoint ((b₀ :: shifted)[u]).interval ((b₀ :: shifted)[v]).interval := by
      change ∀ u v : Fin ([b₀] ++ shifted).length, u ≠ v →
        Disjoint (([b₀] ++ shifted)[u]).interval (([b₀] ++ shifted)[v]).interval
      intro u v huv
      exact Schedule.pairwise_blocks_append (R := fun _ _ => True) (fun _ _ _ => trivial)
        (fun x y hxy _ => by
          have hx := x.isLt; have hy := y.isLt; simp only [List.length_singleton] at hx hy
          exact absurd (Fin.ext (by omega)) hxy)
        (fun x y hxy _ => hshift_disj x y hxy)
        (fun c₁ hc₁ c₂ hc₂ _ => by
          simp only [List.mem_singleton] at hc₁; subst hc₁
          rw [Block.interval_eq]
          exact (hshift_props c₂ hc₂).2.2.2.2.2.symm) u v huv trivial
    have hfilt_gen : ∀ (L : List (Block M J)) (j : J),
        (L.flatMap (shiftBlock a b hab)).filter (fun c => decide (c.job = j)) =
          (L.filter fun bk => decide (bk.job = j)).flatMap (shiftBlock a b hab) := by
      intro L j
      induction L with
      | nil => simp
      | cons bk tl ih =>
        simp only [List.flatMap_cons, List.filter_append, List.filter_cons]
        have hcongr : (shiftBlock a b hab bk).filter (fun c => decide (c.job = j)) =
            if bk.job = j then shiftBlock a b hab bk else [] := by
          split_ifs with hj
          · rw [List.filter_eq_self]
            intro c hc
            simp [(shiftBlock_mem_props hab bk hc).2.1, hj]
          · rw [List.filter_eq_nil_iff]
            intro c hc hdec
            exact hj ((shiftBlock_mem_props hab bk hc).2.1.symm.trans (of_decide_eq_true hdec))
        by_cases hj : bk.job = j <;> simp [hcongr, hj, ih]
    have hfilt_shift : ∀ j : J,
        shifted.filter (fun c => decide (c.job = j)) =
          (raw.filter fun bk => decide (bk.job = j)).flatMap (shiftBlock a b hab) :=
      fun j => hfilt_gen raw j
    refine ⟨?_, fin_disj_of_eq hmb_eq hdisj_all, ?_, ?_, ?_⟩
    · rw [hmb_eq]
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hcs
      · exact ⟨rfl, hbounds.1, hbounds.2, hj₀.2, fun _ => ⟨rfl, rfl⟩⟩
      · obtain ⟨hm, hs, he, hnp, hpos, _⟩ := hshift_props c hcs
        exact ⟨hm, hs, he, hpos, fun hp => absurd hp hnp⟩
    · rw [hmb_eq]
      intro j
      rw [List.filter_cons]
      by_cases hjj0 : j₀ = j
      · subst hjj0
        have hnone : ∀ dur, (j₀, dur) ∉ entireListOn d i := fun dur hd =>
          (hL_mem (j₀, dur) hd).2.1 hj₀.1
        have hraw0 : raw.filter (fun b => decide (b.job = j₀)) = [] :=
          (Schedule.packBlocks_filter_job (m := i) (t := 0) hL_pos hL_nodup j₀).2 hnone
        have hbj0 : b₀.job = j₀ := rfl
        simp only [hbj0, decide_true, ↓reduceIte, hfilt_shift, hraw0, List.flatMap_nil,
          List.map_singleton, intervalListDuration_cons, intervalListDuration_nil, add_zero]
        dsimp only [b₀, b]; ring
      · have hbj0 : b₀.job ≠ j := hjj0
        simp only [decide_eq_false hbj0, Bool.false_eq_true, ↓reduceIte, hfilt_shift]
        by_cases hnp : ¬ d.IsPreemptedJob j ∧ 0 < d.timeMatrix i j
        · have hmem : (j, d.timeMatrix i j) ∈ entireListOn d i := (hL_iff j).mpr hnp
          obtain ⟨s, hs⟩ :=
            (Schedule.packBlocks_filter_job (m := i) (t := 0) hL_pos hL_nodup j).1 _ hmem
          rw [hs, List.flatMap_singleton, shiftBlock_duration hab]
          ring
        · have htm0 : d.timeMatrix i j = 0 := by
            by_cases hpos : 0 < d.timeMatrix i j
            · have hp : d.IsPreemptedJob j := by tauto
              exact absurd (h1 i j₀ j hj₀ ⟨hp, hpos⟩) hjj0
            · exact le_antisymm (not_lt.mp hpos) (d.timeMatrix_nonneg i j)
          have hnone : ∀ dur, (j, dur) ∉ entireListOn d i := fun dur hd => by
            obtain ⟨hdpos, _, htm⟩ := hL_mem (j, dur) hd; linarith
          have hraw0 :=
            (Schedule.packBlocks_filter_job (m := i) (t := 0) hL_pos hL_nodup j).2 hnone
          rw [hraw0, List.flatMap_nil, List.map_nil, intervalListDuration_nil, htm0]
    · rw [hmb_eq]
      intro j hpj
      have hnone : ∀ dur, (j, dur) ∉ entireListOn d i := fun dur hd =>
        (hL_mem (j, dur) hd).2.1 hpj
      have hraw0 := (Schedule.packBlocks_filter_job (m := i) (t := 0) hL_pos hL_nodup j).2 hnone
      rw [List.filter_cons, hfilt_shift, hraw0, List.flatMap_nil]
      by_cases hjj0 : b₀.job = j <;> simp [hjj0]
    · rw [hmb_eq]
      have hent_ne : ∀ j ∈ Finset.univ.filter (fun j : J => ¬ d.IsPreemptedJob j), j₀ ≠ j := by
        intro j hj hEq; subst hEq
        exact (Finset.mem_filter.mp hj).2 hj₀.1
      let Pstr : J → Prop := fun j => ∃ bk ∈ raw, bk.job = j ∧ bk.start < a ∧ a < bk.stop
      have hlen_ent : ∀ j ∈ Finset.univ.filter (fun j : J => ¬ d.IsPreemptedJob j),
          ((b₀ :: shifted).filter fun c => decide (c.job = j)).length - 1 ≤
            if Pstr j then 1 else 0 := by
        intro j hj
        have hnp : ¬ d.IsPreemptedJob j := (Finset.mem_filter.mp hj).2
        rw [List.filter_cons]
        have hbj0 : b₀.job ≠ j := hent_ne j hj
        simp only [decide_eq_false hbj0, Bool.false_eq_true, ↓reduceIte, hfilt_shift]
        by_cases hpos : 0 < d.timeMatrix i j
        · have hmem : (j, d.timeMatrix i j) ∈ entireListOn d i := (hL_iff j).mpr ⟨hnp, hpos⟩
          obtain ⟨s, hs⟩ :=
            (Schedule.packBlocks_filter_job (m := i) (t := 0) hL_pos hL_nodup j).1 _ hmem
          let bk : Block M J := ⟨i, j, s, s + d.timeMatrix i j, by linarith⟩
          have hbk_mem : bk ∈ raw := by
            have : bk ∈ raw.filter (fun c => decide (c.job = j)) := by rw [hs]; simp [bk]
            exact (List.mem_filter.mp this).1
          rw [hs, List.flatMap_singleton]
          by_cases hstr : bk.start < a ∧ a < bk.stop
          · have hhex : Pstr j := ⟨bk, hbk_mem, rfl, hstr.1, hstr.2⟩
            simp only [hhex, ↓reduceIte]
            have hle2 := shiftBlock_length_le_two hab bk
            exact Nat.sub_le_of_le_add (by omega)
          · have h1len := shiftBlock_length_eq_one_of_not_straddle hab bk hstr
            rw [h1len]; simp
        · have hnone : ∀ dur, (j, dur) ∉ entireListOn d i := fun dur hd => by
            obtain ⟨hdpos, _, htm⟩ := hL_mem (j, dur) hd; linarith
          have hraw0 :=
            (Schedule.packBlocks_filter_job (m := i) (t := 0) hL_pos hL_nodup j).2 hnone
          rw [hraw0, List.flatMap_nil, List.length_nil]
          simp
      have huniq_straddle : ∀ j₁ j₂ : J, Pstr j₁ → Pstr j₂ → j₁ = j₂ := by
        rintro j₁ j₂ ⟨bk₁, hmem₁, hjb₁, hs₁, he₁⟩ ⟨bk₂, hmem₂, hjb₂, hs₂, he₂⟩
        by_contra hne
        obtain ⟨k₁, hk₁, heq₁⟩ := List.getElem_of_mem hmem₁
        obtain ⟨k₂, hk₂, heq₂⟩ := List.getElem_of_mem hmem₂
        have hk_ne : (⟨k₁, hk₁⟩ : Fin raw.length) ≠ ⟨k₂, hk₂⟩ := by
          intro h
          have : raw[k₁] = raw[k₂] := by
            have hval := congrArg Fin.val h; dsimp at hval; simp [hval]
          rw [heq₁, heq₂] at this
          exact hne (hjb₁.symm.trans ((congrArg Block.job this).trans hjb₂))
        have hdisj := hraw_disj ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hk_ne
        change Disjoint (raw[k₁]'hk₁).interval (raw[k₂]'hk₂).interval at hdisj
        rw [heq₁, heq₂, Block.interval_eq, Block.interval_eq] at hdisj
        exact Set.disjoint_iff.mp hdisj ⟨⟨hs₁.le, he₁⟩, ⟨hs₂.le, he₂⟩⟩
      have hstraddle_implies : ∀ j : J, Pstr j → 0 < a ∧ b < C := by
        rintro j ⟨bk, hmem, _, hs, he⟩
        obtain ⟨_, h0s, hstop, _, _, _⟩ := hraw_mem bk hmem
        exact ⟨by linarith, by linarith⟩
      calc ∑ j ∈ Finset.univ.filter (fun j : J => ¬ d.IsPreemptedJob j),
              (((b₀ :: shifted).filter fun c => decide (c.job = j)).length - 1)
          ≤ ∑ j ∈ Finset.univ.filter (fun j : J => ¬ d.IsPreemptedJob j),
              if Pstr j then 1 else 0 := Finset.sum_le_sum hlen_ent
        _ ≤ if ∃ j : J, d.IsPreemptedPart i j ∧
                0 < preemptedPartStart d C rightAlign i j ∧
                preemptedPartStart d C rightAlign i j + d.timeMatrix i j < C
            then 1 else 0 := by
          by_cases hhas : ∃ j ∈ Finset.univ.filter (fun j : J => ¬ d.IsPreemptedJob j), Pstr j
          · obtain ⟨jstar, _, hjstar_p⟩ := hhas
            obtain ⟨ha0, hbC⟩ := hstraddle_implies jstar hjstar_p
            have hrhs : ∃ j : J, d.IsPreemptedPart i j ∧
                0 < preemptedPartStart d C rightAlign i j ∧
                preemptedPartStart d C rightAlign i j + d.timeMatrix i j < C :=
              ⟨j₀, hj₀, ha0, hbC⟩
            simp only [hrhs, ↓reduceIte, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, smul_eq_mul, mul_one]
            exact Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ =>
              huniq_straddle j₁ j₂ (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
          · push Not at hhas
            have hzero : ∑ j ∈ Finset.univ.filter (fun j : J => ¬ d.IsPreemptedJob j),
                (if Pstr j then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun j hj => by simp [hhas j hj]
            rw [hzero]
            exact Nat.zero_le _
  · have hmb_eq : machineBlocks41 d C rightAlign i = raw := by
      unfold machineBlocks41
      simp only [hex, ↓reduceDIte]
      rfl
    push Not at hex
    have hent_sum_le : ((entireListOn d i).map Prod.snd).sum ≤ C := by
      rw [hL_sum]
      exact (Finset.sum_le_univ_sum_of_nonneg fun j => d.timeMatrix_nonneg i j).trans hml
    refine ⟨?_, fin_disj_of_eq hmb_eq hraw_disj, ?_, ?_, ?_⟩
    · rw [hmb_eq]
      intro c hc
      obtain ⟨hm, hs, he, dur, hdur_mem, _⟩ := hraw_mem c hc
      obtain ⟨hdpos, hnp, htm⟩ := hL_mem (c.job, dur) hdur_mem
      exact ⟨hm, hs, by linarith, htm ▸ hdpos, fun hp => absurd hp hnp⟩
    · rw [hmb_eq]
      intro j
      by_cases hpos : 0 < d.timeMatrix i j
      · have hnp : ¬ d.IsPreemptedJob j := fun hp => hex j ⟨hp, hpos⟩
        have hmem : (j, d.timeMatrix i j) ∈ entireListOn d i := (hL_iff j).mpr ⟨hnp, hpos⟩
        obtain ⟨s, hs⟩ :=
          (Schedule.packBlocks_filter_job (m := i) (t := 0) hL_pos hL_nodup j).1 _ hmem
        rw [hs, List.map_singleton, intervalListDuration_cons, intervalListDuration_nil]
        ring
      · have htm0 : d.timeMatrix i j = 0 :=
          le_antisymm (not_lt.mp hpos) (d.timeMatrix_nonneg i j)
        have hnone : ∀ dur, (j, dur) ∉ entireListOn d i := fun dur hd => by
          obtain ⟨hdpos, _, htm⟩ := hL_mem (j, dur) hd; linarith
        have hraw0 := (Schedule.packBlocks_filter_job (m := i) (t := 0) hL_pos hL_nodup j).2 hnone
        rw [hraw0, List.map_nil, intervalListDuration_nil, htm0]
    · rw [hmb_eq]
      intro j hpj
      have hnone : ∀ dur, (j, dur) ∉ entireListOn d i := fun dur hd =>
        (hL_mem (j, dur) hd).2.1 hpj
      have hraw0 := (Schedule.packBlocks_filter_job (m := i) (t := 0) hL_pos hL_nodup j).2 hnone
      rw [hraw0]; simp
    · rw [hmb_eq]
      have hzero : ∀ j ∈ Finset.univ.filter (fun j : J => ¬ d.IsPreemptedJob j),
          (raw.filter fun b => decide (b.job = j)).length - 1 = 0 := by
        intro j hj
        have hnp : ¬ d.IsPreemptedJob j := (Finset.mem_filter.mp hj).2
        by_cases hpos : 0 < d.timeMatrix i j
        · have hmem : (j, d.timeMatrix i j) ∈ entireListOn d i := (hL_iff j).mpr ⟨hnp, hpos⟩
          obtain ⟨s, hs⟩ :=
            (Schedule.packBlocks_filter_job (m := i) (t := 0) hL_pos hL_nodup j).1 _ hmem
          rw [hs]; simp
        · have hnone : ∀ dur, (j, dur) ∉ entireListOn d i := fun dur hd => by
            obtain ⟨hdpos, _, htm⟩ := hL_mem (j, dur) hd; linarith
          have hraw0 :=
            (Schedule.packBlocks_filter_job (m := i) (t := 0) hL_pos hL_nodup j).2 hnone
          rw [hraw0]; simp
      rw [Finset.sum_eq_zero hzero]
      exact Nat.zero_le _

private lemma littlePreemptiveScheduleGen_core {inst : UnrelatedInstance M J}
    (hsim : inst.SimultaneousRelease) {d : Distribution inst} {C : ℝ}
    (hLP2 : d.LP2Feasible C) (h1 : d.AtMostOnePreemptedPerMachine) (rightAlign : Bool)
    [DecidablePred fun i : M => ∃ j : J, d.IsPreemptedPart i j ∧
      0 < preemptedPartStart d C rightAlign i j ∧
      preemptedPartStart d C rightAlign i j + d.timeMatrix i j < C] :
    (littlePreemptiveScheduleGen d C rightAlign).IsFeasible inst ∧
    (littlePreemptiveScheduleGen d C rightAlign).RespectsDistribution d ∧
    (littlePreemptiveScheduleGen d C rightAlign).makespan ≤ C ∧
    (littlePreemptiveScheduleGen d C rightAlign).preemptions ≤
      d.distPreemptions +
        (Finset.univ.filter fun i : M =>
          ∃ j : J, d.IsPreemptedPart i j ∧
            0 < preemptedPartStart d C rightAlign i j ∧
            preemptedPartStart d C rightAlign i j + d.timeMatrix i j < C).card := by
  classical
  let S := littlePreemptiveScheduleGen d C rightAlign
  let Ms := (Finset.univ : Finset M).toList
  have hMs_nodup : Ms.Nodup := Finset.nodup_toList Finset.univ
  have hmb := fun i => machineBlocks41_props hLP2 h1 rightAlign i
  have hdisj_all : ∀ u v : Fin S.blocks.length, u ≠ v →
      (S.blocks[u]).machine = (S.blocks[v]).machine ∨ (S.blocks[u]).job = (S.blocks[v]).job →
      Disjoint (S.blocks[u]).interval (S.blocks[v]).interval := by
    refine pairwise_flatMap_rel (R := fun x y => x.machine = y.machine ∨ x.job = y.job)
      (fun _ _ h => h.imp Eq.symm Eq.symm)
      (machineBlocks41 d C rightAlign) Ms
      (fun i _ u v huv _ => (hmb i).2.1 u v huv) ?_
    intro u v huv c₁ hc₁ c₂ hc₂ hmj
    have hi_ne : Ms[u] ≠ Ms[v] := fun heq =>
      huv ((List.nodup_iff_injective_getElem.mp hMs_nodup) heq)
    have hc1 := (hmb Ms[u]).1 c₁ hc₁
    have hc2 := (hmb Ms[v]).1 c₂ hc₂
    rcases hmj with hm | hj
    · exact absurd (hc1.1.symm.trans (hm.trans hc2.1)) hi_ne
    · have hpj : d.IsPreemptedJob c₁.job :=
        ⟨Ms[u], Ms[v], hi_ne, hc1.2.2.2.1, hj ▸ hc2.2.2.2.1⟩
      obtain ⟨hs1, he1⟩ := hc1.2.2.2.2 hpj
      obtain ⟨hs2, he2⟩ := hc2.2.2.2.2 (hj ▸ hpj)
      rw [Block.interval_eq, Block.interval_eq, disjoint_Ico_iff c₁.start_lt_stop c₂.start_lt_stop]
      rcases lt_or_gt_of_ne hi_ne with hlt | hgt
      · exact Or.inl (by
          rw [he1, hs1, hs2, ← hj]
          exact preemptedPart_stop_le_start_of_lt hLP2 rightAlign hlt (hj ▸ hc2.2.2.2.1))
      · exact Or.inr (by
          rw [he2, hs2, hs1, hj]
          exact preemptedPart_stop_le_start_of_lt hLP2 rightAlign hgt (hj.symm ▸ hc1.2.2.2.1))
  have hvalid : S.IsValid inst := by
    refine ⟨fun u v huv hm => hdisj_all u v huv (Or.inl hm),
      fun u v huv hj => hdisj_all u v huv (Or.inr hj), ?_, ?_⟩
    · intro b hb
      obtain ⟨i, _, hbi⟩ := List.mem_flatMap.mp hb
      rw [(UnrelatedInstance.simultaneousRelease_iff inst).mp hsim b.job]
      exact ((hmb i).1 b hbi).2.1
    · intro b hb
      obtain ⟨i, _, hbi⟩ := List.mem_flatMap.mp hb
      have hprop := (hmb i).1 b hbi
      intro htop
      have h0 : d.timeMatrix b.machine b.job = 0 := by
        rw [Distribution.timeMatrix_eq, d.zero_of_top _ _ htop, zero_mul]
      linarith [hprop.1 ▸ hprop.2.2.2.1]
  have hinter_eq : ∀ i j,
      S.blocks.filter (fun b => decide (b.machine = i ∧ b.job = j)) =
        (machineBlocks41 d C rightAlign i).filter (fun b => decide (b.job = j)) := by
    intro i j
    have hflat : S.blocks.filter (fun b => decide (b.machine = i ∧ b.job = j)) =
        Ms.flatMap fun i' =>
          (machineBlocks41 d C rightAlign i').filter
            fun b => decide (b.machine = i ∧ b.job = j) := by
      simp [S, littlePreemptiveScheduleGen, Ms, List.filter_flatMap]
    rw [hflat]
    have hother : ∀ i' : M, i' ≠ i →
        (machineBlocks41 d C rightAlign i').filter
          (fun b => decide (b.machine = i ∧ b.job = j)) = [] := by
      intro i' hne
      rw [List.filter_eq_nil_iff]
      intro b hb hdec
      exact hne (((hmb i').1 b hb).1.symm.trans (of_decide_eq_true hdec).1)
    have hsame : (machineBlocks41 d C rightAlign i).filter
        (fun b => decide (b.machine = i ∧ b.job = j)) =
        (machineBlocks41 d C rightAlign i).filter (fun b => decide (b.job = j)) :=
      List.filter_congr fun b hb => by simp [((hmb i).1 b hb).1]
    have hmem_i : i ∈ Ms := Finset.mem_toList.mpr (Finset.mem_univ i)
    have hgen : ∀ L : List M, L.Nodup → i ∈ L →
        (L.flatMap fun i' =>
          (machineBlocks41 d C rightAlign i').filter
            fun b => decide (b.machine = i ∧ b.job = j)) =
        (machineBlocks41 d C rightAlign i).filter (fun b => decide (b.job = j)) := by
      intro L hnd hmem
      induction L with
      | nil => simp at hmem
      | cons x tl ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.flatMap_cons]
        rcases List.mem_cons.mp hmem with hxi | htl
        · subst hxi
          have htl_nil : (tl.flatMap fun i' =>
              (machineBlocks41 d C rightAlign i').filter
                fun b => decide (b.machine = i ∧ b.job = j)) = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro y hy
            exact hother y fun h => hnd.1 (h ▸ hy)
          rw [hsame, htl_nil, List.append_nil]
        · have hne : x ≠ i := fun h => hnd.1 (h ▸ htl)
          rw [hother x hne, List.nil_append]
          exact ih hnd.2 htl
    exact hgen Ms hMs_nodup hmem_i
  have hresp : S.RespectsDistribution d := by
    rw [Schedule.respectsDistribution_iff]
    intro i j
    rw [Schedule.timeSpent_eq_duration, Schedule.intervalsOn_eq_filter_map, hinter_eq i j]
    exact (hmb i).2.2.1 j
  have hfeas : S.IsFeasible inst := by
    refine ⟨hvalid, fun j => ?_⟩
    have hsum := d.sum_eq_one j
    convert hsum using 2 with i
    rw [(Schedule.respectsDistribution_iff S d).mp hresp i j,
      ← Distribution.x_eq_timeMatrix_mul_rate]
  have hm : S.makespan ≤ C := by
    rw [Schedule.makespan_le_iff]
    refine ⟨((Distribution.lp2Feasible_iff d C).mp hLP2).1, fun b hb => ?_⟩
    obtain ⟨i, _, hbi⟩ := List.mem_flatMap.mp hb
    exact ((hmb i).1 b hbi).2.2.1
  have hparts_le : ∀ i j, S.partsOn i j ≤
      ((machineBlocks41 d C rightAlign i).filter fun b => decide (b.job = j)).length := by
    intro i j
    calc S.partsOn i j ≤ (S.intervalsOn i j).length := S.partsOn_le_length_intervalsOn i j
      _ = ((machineBlocks41 d C rightAlign i).filter fun b => decide (b.job = j)).length := by
        rw [Schedule.intervalsOn_eq_filter_map, List.length_map, hinter_eq i j]
  have hpreempt : S.preemptions ≤ d.distPreemptions +
      (Finset.univ.filter fun i : M =>
        ∃ j : J, d.IsPreemptedPart i j ∧
          0 < preemptedPartStart d C rightAlign i j ∧
          preemptedPartStart d C rightAlign i j + d.timeMatrix i j < C).card := by
    rw [Schedule.preemptions_eq_sum]
    have hsplit : ∑ j : J, (S.jobParts j - 1) =
        (∑ j ∈ Finset.univ.filter (fun j : J => d.IsPreemptedJob j), (S.jobParts j - 1)) +
        (∑ j ∈ Finset.univ.filter (fun j : J => ¬ d.IsPreemptedJob j), (S.jobParts j - 1)) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    rw [hsplit]
    have hpre_part : ∑ j ∈ Finset.univ.filter (fun j : J => d.IsPreemptedJob j),
        (S.jobParts j - 1) ≤ d.distPreemptions := by
      unfold Distribution.distPreemptions
      calc ∑ j ∈ Finset.univ.filter (fun j : J => d.IsPreemptedJob j), (S.jobParts j - 1)
          ≤ ∑ j ∈ Finset.univ.filter (fun j : J => d.IsPreemptedJob j),
              (d.activeMachinesCard j - 1) := by
            apply Finset.sum_le_sum
            intro j hj
            have hpj : d.IsPreemptedJob j := (Finset.mem_filter.mp hj).2
            have hjp : S.jobParts j ≤ d.activeMachinesCard j := by
              rw [Schedule.jobParts_eq_sum]
              unfold Distribution.activeMachinesCard
              calc ∑ i : M, S.partsOn i j
                  = ∑ i ∈ Finset.univ.filter (fun i : M => 0 < d.timeMatrix i j),
                      S.partsOn i j := by
                    rw [Finset.sum_filter]
                    apply Finset.sum_congr rfl
                    intro i _
                    split_ifs with hpos
                    · rfl
                    · have htm0 : d.timeMatrix i j = 0 :=
                        le_antisymm (not_lt.mp hpos) (d.timeMatrix_nonneg i j)
                      exact Schedule.partsOn_eq_zero_of_timeSpent_eq_zero
                        (by rw [(Schedule.respectsDistribution_iff S d).mp hresp i j, htm0])
                _ ≤ ∑ i ∈ Finset.univ.filter (fun i : M => 0 < d.timeMatrix i j), 1 :=
                    Finset.sum_le_sum fun i _ => (hparts_le i j).trans ((hmb i).2.2.2.1 j hpj)
                _ = (Finset.univ.filter (fun i : M => 0 < d.timeMatrix i j)).card := by simp
            omega
        _ ≤ ∑ j : J, (d.activeMachinesCard j - 1) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hent_part : ∑ j ∈ Finset.univ.filter (fun j : J => ¬ d.IsPreemptedJob j),
        (S.jobParts j - 1) ≤
        (Finset.univ.filter fun i : M =>
          ∃ j : J, d.IsPreemptedPart i j ∧
            0 < preemptedPartStart d C rightAlign i j ∧
            preemptedPartStart d C rightAlign i j + d.timeMatrix i j < C).card := by
      have hterm : ∀ j ∈ Finset.univ.filter (fun j : J => ¬ d.IsPreemptedJob j),
          S.jobParts j - 1 ≤
            ∑ i : M,
              (((machineBlocks41 d C rightAlign i).filter
                fun b => decide (b.job = j)).length - 1) := by
        intro j hj
        have hnp : ¬ d.IsPreemptedJob j := (Finset.mem_filter.mp hj).2
        have hex : ∃ i₀ : M, 0 < d.timeMatrix i₀ j := by
          by_contra hall
          push Not at hall
          have h0 : ∑ i : M, d.x i j = 0 := Finset.sum_eq_zero fun i _ => by
            have htm0 : d.timeMatrix i j = 0 := le_antisymm (hall i) (d.timeMatrix_nonneg i j)
            rw [d.x_eq_timeMatrix_mul_rate i j, htm0, zero_mul]
          linarith [d.sum_eq_one j]
        obtain ⟨i₀, hi₀⟩ := hex
        have hjp_eq : S.jobParts j = S.partsOn i₀ j := by
          rw [Schedule.jobParts_eq_sum, Finset.sum_eq_single i₀]
          · intro i _ hne
            have htm0 : d.timeMatrix i j = 0 :=
              Distribution.eq_zero_of_not_isPreemptedJob hnp hi₀ hne.symm
            exact Schedule.partsOn_eq_zero_of_timeSpent_eq_zero
              (by rw [(Schedule.respectsDistribution_iff S d).mp hresp i j, htm0])
          · intro h; exact absurd (Finset.mem_univ i₀) h
        calc S.jobParts j - 1 = S.partsOn i₀ j - 1 := by rw [hjp_eq]
          _ ≤ ((machineBlocks41 d C rightAlign i₀).filter
                fun b => decide (b.job = j)).length - 1 :=
              Nat.sub_le_sub_right (hparts_le i₀ j) 1
          _ ≤ ∑ i : M,
              (((machineBlocks41 d C rightAlign i).filter
                fun b => decide (b.job = j)).length - 1) :=
              Finset.single_le_sum (f := fun i : M =>
                ((machineBlocks41 d C rightAlign i).filter
                  fun b => decide (b.job = j)).length - 1)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
      calc ∑ j ∈ Finset.univ.filter (fun j : J => ¬ d.IsPreemptedJob j), (S.jobParts j - 1)
          ≤ ∑ j ∈ Finset.univ.filter (fun j : J => ¬ d.IsPreemptedJob j),
              ∑ i : M,
                (((machineBlocks41 d C rightAlign i).filter
                  fun b => decide (b.job = j)).length - 1) := Finset.sum_le_sum hterm
        _ = ∑ i : M, ∑ j ∈ Finset.univ.filter (fun j : J => ¬ d.IsPreemptedJob j),
              (((machineBlocks41 d C rightAlign i).filter
                fun b => decide (b.job = j)).length - 1) := Finset.sum_comm
        _ ≤ ∑ i : M, if ∃ j : J, d.IsPreemptedPart i j ∧
                0 < preemptedPartStart d C rightAlign i j ∧
                preemptedPartStart d C rightAlign i j + d.timeMatrix i j < C
              then 1 else 0 := Finset.sum_le_sum fun i _ => (hmb i).2.2.2.2
        _ = (Finset.univ.filter fun i : M =>
              ∃ j : J, d.IsPreemptedPart i j ∧
                0 < preemptedPartStart d C rightAlign i j ∧
                preemptedPartStart d C rightAlign i j + d.timeMatrix i j < C).card := by
            simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              smul_eq_mul, mul_one]
    omega
  exact ⟨hfeas, hresp, hm, hpreempt⟩

/-- Exact active interval of a preempted job part `(i, j)` in `littlePreemptiveSchedule d C`. -/
theorem littlePreemptiveSchedule_activeSet_preempted {inst : UnrelatedInstance M J}
    (hsim : inst.SimultaneousRelease) {d : Distribution inst} {C : ℝ}
    (hLP2 : d.LP2Feasible C) (h1 : d.AtMostOnePreemptedPerMachine)
    {i : M} {j : J} (hp : d.IsPreemptedPart i j) :
    (littlePreemptiveSchedule d C).activeSet i j =
      Set.Ico (preemptedPartStart d C false i j)
        (preemptedPartStart d C false i j + d.timeMatrix i j) := by
  classical
  obtain ⟨hfeas, hresp, _, _⟩ := littlePreemptiveScheduleGen_core hsim hLP2 h1 false
  apply hfeas.toIsValid.activeSet_eq_Ico_of_timeSpent_eq (by linarith [hp.2])
  · intro b hb hbm hbj
    obtain ⟨i', _, hbi'⟩ := List.mem_flatMap.mp hb
    have hprop := (machineBlocks41_props hLP2 h1 false i').1 b hbi'
    have hi' : i' = i := hprop.1.symm.trans hbm
    subst hi'; subst hbj
    obtain ⟨hs, he⟩ := hprop.2.2.2.2 hp.1
    exact ⟨hs.symm.le, by linarith⟩
  · rw [(Schedule.respectsDistribution_iff _ d).mp hresp i j]; ring

private lemma count_preempted_machines {inst : UnrelatedInstance M J} {d : Distribution inst}
    (h1 : d.AtMostOnePreemptedPerMachine)
    [DecidablePred fun j : J => d.IsPreemptedJob j]
    [DecidablePred fun i : M => ∃ j : J, d.IsPreemptedPart i j] :
    let P := Finset.univ.filter fun j : J => d.IsPreemptedJob j
    let K := Finset.univ.filter fun i : M => ∃ j : J, d.IsPreemptedPart i j
    (∑ j ∈ P, d.activeMachinesCard j) = K.card ∧
    d.distPreemptions = K.card - P.card ∧
    P.card ≤ K.card := by
  classical
  intro P K
  have hfib : K.card = ∑ j ∈ P, (K.filter fun i => 0 < d.timeMatrix i j).card := by
    have hdisj :
        (P : Set J).PairwiseDisjoint (fun j => K.filter fun i => 0 < d.timeMatrix i j) := by
      intro j₁ hj₁ j₂ hj₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      exact hne (h1 i j₁ j₂ ⟨(Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hi₁).2⟩
        ⟨(Finset.mem_filter.mp hj₂).2, (Finset.mem_filter.mp hi₂).2⟩)
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, P, K]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j, hj.1, ⟨⟨j, hj⟩, hj.2⟩⟩
    · rintro ⟨j, _, ⟨hK, _⟩⟩; exact hK
  have hcard_eq : ∀ j ∈ P,
      (K.filter fun i => 0 < d.timeMatrix i j).card = d.activeMachinesCard j := by
    intro j hj
    unfold Distribution.activeMachinesCard
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, K]
    exact ⟨fun h => h.2, fun hpos => ⟨⟨j, (Finset.mem_filter.mp hj).2, hpos⟩, hpos⟩⟩
  have hsumK : ∑ j ∈ P, d.activeMachinesCard j = K.card := by
    rw [hfib]
    exact (Finset.sum_congr rfl fun j hj => hcard_eq j hj).symm
  have hge2 : ∀ j ∈ P, 2 ≤ d.activeMachinesCard j := fun j hj => by
    dsimp only [P] at hj
    exact (d.two_le_activeMachinesCard_iff j).mpr (Finset.mem_filter.mp hj).2
  have hge1 : ∀ j ∈ P, 1 ≤ d.activeMachinesCard j := fun j hj => le_trans (by omega) (hge2 j hj)
  have hP_le_K : P.card ≤ K.card := by
    rw [← hsumK]
    calc P.card = ∑ _ ∈ P, 1 := by simp
      _ ≤ ∑ j ∈ P, d.activeMachinesCard j := Finset.sum_le_sum hge1
  have hdp : d.distPreemptions = K.card - P.card := by
    unfold Distribution.distPreemptions
    have hsplit : ∑ j : J, (d.activeMachinesCard j - 1) =
        ∑ j ∈ P, (d.activeMachinesCard j - 1) := by
      rw [← Finset.sum_subset (Finset.subset_univ P)]
      intro j _ hjP
      have hnp : ¬ d.IsPreemptedJob j := by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hjP; exact hjP
      have hlt2 : ¬ 2 ≤ d.activeMachinesCard j := fun h =>
        hnp ((d.two_le_activeMachinesCard_iff j).mp h)
      omega
    rw [hsplit]
    have hsub : (∑ j ∈ P, (d.activeMachinesCard j - 1)) + P.card = K.card := by
      rw [← hsumK, show P.card = ∑ _ ∈ P, 1 by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj => Nat.sub_add_cancel (hge1 j hj)
    omega
  exact ⟨hsumK, hdp, hP_le_K⟩

/-- **Section 4.1 (literal construction, `main.tex:433-458`, sharp bound `2 m - 2`)**: for
simultaneously released jobs and an LP2-feasible distribution with at most one preempted job part
per machine, the literal Section 4.1 procedure constructs a feasible schedule respecting `d` of
makespan `≤ C` with at most `2 (m - 1)` preemptions. -/
theorem section_4_1_littlePreemptive_feasible {inst : UnrelatedInstance M J}
    (hsim : inst.SimultaneousRelease) {d : Distribution inst} {C : ℝ}
    (hLP2 : d.LP2Feasible C) (h1 : d.AtMostOnePreemptedPerMachine) :
    (littlePreemptiveSchedule d C).IsFeasible inst ∧
    (littlePreemptiveSchedule d C).RespectsDistribution d ∧
    (littlePreemptiveSchedule d C).makespan ≤ C ∧
    (littlePreemptiveSchedule d C).preemptions ≤ 2 * (Fintype.card M - 1) := by
  classical
  obtain ⟨hfeas, hresp, hm, hpre⟩ := littlePreemptiveScheduleGen_core hsim hLP2 h1 false
  refine ⟨hfeas, hresp, hm, hpre.trans ?_⟩
  let P := Finset.univ.filter fun j : J => d.IsPreemptedJob j
  let K := Finset.univ.filter fun i : M => ∃ j : J, d.IsPreemptedPart i j
  let S_pos := Finset.univ.filter fun i : M =>
    ∃ j : J, d.IsPreemptedPart i j ∧
      0 < preemptedPartStart d C false i j ∧
      preemptedPartStart d C false i j + d.timeMatrix i j < C
  obtain ⟨_, hdp, hPK⟩ := count_preempted_machines h1
  have hsub : S_pos ⊆ K := fun i hi => by
    obtain ⟨j, hj, _, _⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, hj⟩
  have hfirst_inj : ∀ j ∈ P, ∃ i ∈ K \ S_pos, d.IsPreemptedPart i j := by
    intro j hj
    have hpj : d.IsPreemptedJob j := (Finset.mem_filter.mp hj).2
    let A := Finset.univ.filter fun i : M => 0 < d.timeMatrix i j
    have hne : A.Nonempty := by
      obtain ⟨i₁, _, _, hpos, _⟩ := hpj
      exact ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hpos⟩⟩
    let i_min := A.min' hne
    have hmin_pos : 0 < d.timeMatrix i_min j :=
      (Finset.mem_filter.mp (Finset.min'_mem A hne)).2
    have hmin_lt : ∀ i' : M, i' < i_min → d.timeMatrix i' j = 0 := by
      intro i' hlt
      by_contra hnz
      have hpos' : 0 < d.timeMatrix i' j :=
        lt_of_le_of_ne (d.timeMatrix_nonneg i' j) (Ne.symm hnz)
      have hle := Finset.min'_le A i' (Finset.mem_filter.mpr ⟨Finset.mem_univ i', hpos'⟩)
      exact not_lt_of_ge hle hlt
    have hstart0 : preemptedPartStart d C false i_min j = 0 := by
      rw [preemptedPartStart_false_eq]
      exact Finset.sum_eq_zero fun i' hi' => hmin_lt i' (Finset.mem_filter.mp hi').2
    refine ⟨i_min,
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hpj, hmin_pos⟩, ?_⟩,
      hpj, hmin_pos⟩
    intro hmem
    obtain ⟨j', hj', hpos_s, _⟩ := (Finset.mem_filter.mp hmem).2
    have hEq : j' = j := h1 i_min j' j hj' ⟨hpj, hmin_pos⟩
    subst hEq
    linarith
  have hP_le_diff : P.card ≤ (K \ S_pos).card := by
    by_cases hPe : P.Nonempty
    · obtain ⟨j₀, hj₀⟩ := hPe
      let i₀ := Classical.choose (hfirst_inj j₀ hj₀)
      let g : J → M := fun j => if hj : j ∈ P then Classical.choose (hfirst_inj j hj) else i₀
      refine Finset.card_le_card_of_injOn g (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ heq => ?_)
      · rw [Finset.mem_coe]
        have hj' : j ∈ P := hj
        simp only [g, hj', ↓reduceDIte]
        exact (Classical.choose_spec (hfirst_inj j hj')).1
      · have hj₁' : j₁ ∈ P := hj₁
        have hj₂' : j₂ ∈ P := hj₂
        simp only [g, hj₁', hj₂', ↓reduceDIte] at heq
        have hsp1 := (Classical.choose_spec (hfirst_inj j₁ hj₁')).2
        have hsp2 := (Classical.choose_spec (hfirst_inj j₂ hj₂')).2
        rw [heq] at hsp1
        exact h1 _ j₁ j₂ hsp1 hsp2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hPe, Finset.card_empty]; exact Nat.zero_le _
  have hS_le : S_pos.card ≤ K.card - P.card := by
    have hdiff := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have hK_le : K.card ≤ Fintype.card M := Finset.card_le_univ K
  change d.distPreemptions = K.card - P.card at hdp
  change P.card ≤ K.card at hPK
  change d.distPreemptions + S_pos.card ≤ 2 * (Fintype.card M - 1)
  rw [hdp]
  by_cases hP0 : P.card = 0
  · have hK0 : K.card = 0 := by
      have hEmpty : P = ∅ := Finset.card_eq_zero.mp hP0
      have hKempty : K = ∅ := by
        ext i; simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_exists]
        intro j hj
        have : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.1⟩
        rw [hEmpty] at this; exact Finset.notMem_empty j this
      simp [hKempty]
    omega
  · omega

/-- **Section 4.1 (right-aligned refinement, sharp bound `2 m - 3`)**: right-aligning the final
part of each preempted job to finish at `C` produces a feasible schedule respecting `d` of
makespan `≤ C` with at most `2 m - 3` preemptions (for `m ≥ 2`). -/
theorem section_4_1_rightAligned_feasible {inst : UnrelatedInstance M J}
    (hsim : inst.SimultaneousRelease) {d : Distribution inst} {C : ℝ}
    (hLP2 : d.LP2Feasible C) (h1 : d.AtMostOnePreemptedPerMachine)
    (hm2 : 2 ≤ Fintype.card M) :
    (rightAlignedLittlePreemptiveSchedule d C).IsFeasible inst ∧
    (rightAlignedLittlePreemptiveSchedule d C).RespectsDistribution d ∧
    (rightAlignedLittlePreemptiveSchedule d C).makespan ≤ C ∧
    (rightAlignedLittlePreemptiveSchedule d C).preemptions ≤ 2 * Fintype.card M - 3 := by
  classical
  obtain ⟨hfeas, hresp, hm, hpre⟩ := littlePreemptiveScheduleGen_core hsim hLP2 h1 true
  refine ⟨hfeas, hresp, hm, hpre.trans ?_⟩
  let P := Finset.univ.filter fun j : J => d.IsPreemptedJob j
  let K := Finset.univ.filter fun i : M => ∃ j : J, d.IsPreemptedPart i j
  let S_int := Finset.univ.filter fun i : M =>
    ∃ j : J, d.IsPreemptedPart i j ∧
      0 < preemptedPartStart d C true i j ∧
      preemptedPartStart d C true i j + d.timeMatrix i j < C
  obtain ⟨_, hdp, hPK⟩ := count_preempted_machines h1
  have hsub : S_int ⊆ K := fun i hi => by
    obtain ⟨j, hj, _, _⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, hj⟩
  have htwo : ∀ j ∈ P, ∃ i₁ i₂ : M, i₁ < i₂ ∧
      i₁ ∈ K \ S_int ∧ i₂ ∈ K \ S_int ∧
      d.IsPreemptedPart i₁ j ∧ d.IsPreemptedPart i₂ j := by
    intro j hj
    have hpj : d.IsPreemptedJob j := (Finset.mem_filter.mp hj).2
    let A := Finset.univ.filter fun i : M => 0 < d.timeMatrix i j
    have hne : A.Nonempty := by
      obtain ⟨i₁, _, _, hpos, _⟩ := hpj
      exact ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hpos⟩⟩
    let i_min := A.min' hne
    let i_max := A.max' hne
    have hmin_pos : 0 < d.timeMatrix i_min j := (Finset.mem_filter.mp (Finset.min'_mem A hne)).2
    have hmax_pos : 0 < d.timeMatrix i_max j := (Finset.mem_filter.mp (Finset.max'_mem A hne)).2
    have hlt : i_min < i_max := by
      have hcard : 2 ≤ A.card := (d.two_le_activeMachinesCard_iff j).mpr hpj
      have hne_mm : i_min ≠ i_max := by
        intro heq
        have hsub1 : A ⊆ {i_min} := fun x hx => by
          rw [Finset.mem_singleton]
          exact le_antisymm (heq ▸ Finset.le_max' A x hx) (Finset.min'_le A x hx)
        have := Finset.card_le_card hsub1
        simp at this; omega
      exact lt_of_le_of_ne (Finset.min'_le A i_max (Finset.max'_mem A hne)) hne_mm
    have hnotlast : ¬ ∀ i' : M, i_min < i' → d.timeMatrix i' j = 0 := fun h =>
      by linarith [h i_max hlt]
    have hmin_start : preemptedPartStart d C true i_min j = 0 := by
      unfold preemptedPartStart
      simp only [Bool.true_and, hnotlast, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_eq_zero fun i' hi' => ?_
      by_contra hnz
      have hpos' : 0 < d.timeMatrix i' j :=
        lt_of_le_of_ne (d.timeMatrix_nonneg i' j) (Ne.symm hnz)
      have hle := Finset.min'_le A i' (Finset.mem_filter.mpr ⟨Finset.mem_univ i', hpos'⟩)
      exact not_lt_of_ge hle (Finset.mem_filter.mp hi').2
    have hislast : ∀ i' : M, i_max < i' → d.timeMatrix i' j = 0 := by
      intro i' hgt
      by_contra hnz
      have hpos' : 0 < d.timeMatrix i' j :=
        lt_of_le_of_ne (d.timeMatrix_nonneg i' j) (Ne.symm hnz)
      have hle := Finset.le_max' A i' (Finset.mem_filter.mpr ⟨Finset.mem_univ i', hpos'⟩)
      exact not_lt_of_ge hle hgt
    have hmax_stop : preemptedPartStart d C true i_max j + d.timeMatrix i_max j = C := by
      unfold preemptedPartStart
      simp only [Bool.true_and, decide_eq_true hislast, ↓reduceIte]
      ring
    refine ⟨i_min, i_max, hlt,
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hpj, hmin_pos⟩, ?_⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hpj, hmax_pos⟩, ?_⟩,
      ⟨hpj, hmin_pos⟩, ⟨hpj, hmax_pos⟩⟩
    · intro hmem
      obtain ⟨j', hj', hpos_s, _⟩ := (Finset.mem_filter.mp hmem).2
      have hEq : j' = j := h1 i_min j' j hj' ⟨hpj, hmin_pos⟩
      subst hEq; linarith
    · intro hmem
      obtain ⟨j', hj', _, hlt_C⟩ := (Finset.mem_filter.mp hmem).2
      have hEq : j' = j := h1 i_max j' j hj' ⟨hpj, hmax_pos⟩
      subst hEq; linarith
  have h2P_le : 2 * P.card ≤ (K \ S_int).card := by
    let pairSet : J → Finset M := fun j =>
      if hj : j ∈ P then
        {Classical.choose (htwo j hj), Classical.choose (Classical.choose_spec (htwo j hj))}
      else ∅
    have hdisj : (P : Set J).PairwiseDisjoint pairSet := by
      intro j₁ hj₁ j₂ hj₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      have hj₁' : j₁ ∈ P := hj₁
      have hj₂' : j₂ ∈ P := hj₂
      simp only [pairSet, hj₁', hj₂', ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
        at hi₁ hi₂
      have hp1 : d.IsPreemptedPart i j₁ := by
        rcases hi₁ with rfl | rfl
        · exact (Classical.choose_spec (Classical.choose_spec (htwo j₁ hj₁'))).2.2.2.1
        · exact (Classical.choose_spec (Classical.choose_spec (htwo j₁ hj₁'))).2.2.2.2
      have hp2 : d.IsPreemptedPart i j₂ := by
        rcases hi₂ with rfl | rfl
        · exact (Classical.choose_spec (Classical.choose_spec (htwo j₂ hj₂'))).2.2.2.1
        · exact (Classical.choose_spec (Classical.choose_spec (htwo j₂ hj₂'))).2.2.2.2
      exact hne (h1 i j₁ j₂ hp1 hp2)
    have hsub_u : P.biUnion pairSet ⊆ K \ S_int := by
      intro i hi
      obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
      simp only [pairSet, hj, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hij
      rcases hij with rfl | rfl
      · exact (Classical.choose_spec (Classical.choose_spec (htwo j hj))).2.1
      · exact (Classical.choose_spec (Classical.choose_spec (htwo j hj))).2.2.1
    have hcard_pair : ∀ j ∈ P, (pairSet j).card = 2 := by
      intro j hj
      simp only [pairSet, hj, ↓reduceDIte]
      exact Finset.card_pair
        (ne_of_lt (Classical.choose_spec (Classical.choose_spec (htwo j hj))).1)
    calc 2 * P.card = ∑ _ ∈ P, 2 := by simp [mul_comm]
      _ = ∑ j ∈ P, (pairSet j).card := Finset.sum_congr rfl fun j hj => (hcard_pair j hj).symm
      _ = (P.biUnion pairSet).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (K \ S_int).card := Finset.card_le_card hsub_u
  have hS_le : S_int.card ≤ K.card - 2 * P.card := by
    have hdiff := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have hK_le : K.card ≤ Fintype.card M := Finset.card_le_univ K
  change d.distPreemptions = K.card - P.card at hdp
  change P.card ≤ K.card at hPK
  change d.distPreemptions + S_int.card ≤ 2 * Fintype.card M - 3
  rw [hdp]
  by_cases hP0 : P.card = 0
  · have hK0 : K.card = 0 := by
      have hEmpty : P = ∅ := Finset.card_eq_zero.mp hP0
      have hKempty : K = ∅ := by
        ext i; simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_exists]
        intro j hj
        have : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.1⟩
        rw [hEmpty] at this; exact Finset.notMem_empty j this
      simp [hKempty]
    omega
  · omega

/-- **Section 4.1 optimality (literal construction)**: when `d` is `LP2`-optimal with value `C`,
`littlePreemptiveSchedule d C` is globally optimal for `R | pmtn | C_max`. -/
theorem section_4_1_littlePreemptive_optimal {inst : UnrelatedInstance M J}
    (hsim : inst.SimultaneousRelease) {d : Distribution inst} {C : ℝ}
    (hOpt : d.LP2Optimal C) (h1 : d.AtMostOnePreemptedPerMachine) :
    (littlePreemptiveSchedule d C).IsOptimal inst := by
  obtain ⟨hLP2, hmin⟩ := (Distribution.lp2Optimal_iff d C).mp hOpt
  obtain ⟨hfeas, _, hm, _⟩ := section_4_1_littlePreemptive_feasible hsim hLP2 h1
  refine (Schedule.isOptimal_iff inst _).mpr ⟨hfeas, fun S' hS' => ?_⟩
  exact hm.trans (hmin (Schedule.toDistribution hS') S'.makespan
    (Schedule.lp2Feasible_toDistribution hS'))

/-- **Section 4.1 optimality (right-aligned construction)**: when `d` is `LP2`-optimal with value
`C`, `rightAlignedLittlePreemptiveSchedule d C` is globally optimal for `R | pmtn | C_max`. -/
theorem section_4_1_rightAligned_optimal {inst : UnrelatedInstance M J}
    (hsim : inst.SimultaneousRelease) {d : Distribution inst} {C : ℝ}
    (hOpt : d.LP2Optimal C) (h1 : d.AtMostOnePreemptedPerMachine)
    (hm2 : 2 ≤ Fintype.card M) :
    (rightAlignedLittlePreemptiveSchedule d C).IsOptimal inst := by
  obtain ⟨hLP2, hmin⟩ := (Distribution.lp2Optimal_iff d C).mp hOpt
  obtain ⟨hfeas, _, hm, _⟩ := section_4_1_rightAligned_feasible hsim hLP2 h1 hm2
  refine (Schedule.isOptimal_iff inst _).mpr ⟨hfeas, fun S' hS' => ?_⟩
  exact hm.trans (hmin (Schedule.toDistribution hS') S'.makespan
    (Schedule.lp2Feasible_toDistribution hS'))

end Section41

end Papers.arxiv_2205_02351
