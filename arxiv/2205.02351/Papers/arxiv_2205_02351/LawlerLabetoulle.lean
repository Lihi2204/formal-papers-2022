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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2205_02351.ScaledSchedule

/-!
# Lawler–Labetoulle Algorithm and Example 4 (Section 7)

This module formalizes Section 7 of Nodari Vakhania, *On Preemptive Scheduling of Unrelated
Machines Using Linear Programming* (`arXiv:2205.02351`), including the Birkhoff–von Neumann proof
of the Lawler–Labetoulle (1978) theorem for simultaneously released jobs and the worked analysis
of Example 4 / Table 1. Section 7.1 (non-simultaneous release times) lives in
`Papers.«arxiv-2205.02351».ExtendedProcedure`.

## Main definitions

* `Papers.«arxiv-2205.02351».ExtendedStep`, `IsPartialMatching`, `compileStepsBlocks`: shared
  partial-matching slice compiler used for both Section 7 and Section 7.1 schedules.
* `Papers.«arxiv-2205.02351».IsDecrementingSet`: Lawler–Labetoulle decrementing set of positive
  entries forming a partial matching that covers every tight row and tight column (`main.tex:868`).
* `Papers.«arxiv-2205.02351».ex4Inst`, `ex4Dist`: Section 7 Example 4 (`main.tex:951-1054`).

## Main results

* `exists_decrementingSet`: existence of a decrementing set for any feasible time matrix via
  Birkhoff–von Neumann decomposition on a padded `(M ⊕ J) × (M ⊕ J)` doubly stochastic matrix.
* `lawlerLabetoulle_exists_schedule`, `lawlerLabetoulle_optimal`: for simultaneous release times,
  every `LP2`-feasible (resp. `LP2`-optimal) distribution admits a feasible (resp. globally
  optimal) preemptive schedule respecting it (`main.tex:863-911`).
* `ex4_table1_optimal_and_splits`, `ex4_no_noSplit_schedule_respecting_dist`: exact verification
  of Example 4 / Table 1 (`main.tex:951-1054`), plus a proof that no makespan-18 schedule
  respecting `ex4Dist` is `IsNoSplit`.
-/

public section

namespace Papers.arxiv_2205_02351

open Finset

/-! ### Shared slice compiler for partial-matching schedules -/

/-- A single step `(matching, duration)` of a decrementing-set schedule: executes each `(i, j)` in
`matching` simultaneously for length `duration > 0`. -/
@[ext]
structure ExtendedStep (M J : Type*) where
  /-- Partial matching of `(machine, job)` pairs scheduled during this step. -/
  matching : Finset (M × J)
  /-- Step duration `δ^h`. -/
  duration : ℝ

/-- Predicate stating that `D` is a partial matching between machines `M` and jobs `J`. -/
def IsPartialMatching {M J : Type*} (D : Finset (M × J)) : Prop :=
  (∀ p ∈ D, ∀ q ∈ D, p.1 = q.1 → p = q) ∧
  (∀ p ∈ D, ∀ q ∈ D, p.2 = q.2 → p = q)

/-- Characterization of `IsPartialMatching`. -/
theorem isPartialMatching_iff {M J : Type*} (D : Finset (M × J)) :
    IsPartialMatching D ↔
      (∀ p ∈ D, ∀ q ∈ D, p.1 = q.1 → p = q) ∧ (∀ p ∈ D, ∀ q ∈ D, p.2 = q.2 → p = q) :=
  Iff.rfl

/-- Convert a list of `(machine, job)` pairs into simultaneous execution blocks on `[t, t + δ)`. -/
noncomputable def sliceBlocks {M J : Type*}
    (D : List (M × J)) (t δ : ℝ) (hδ : 0 < δ) : List (Block M J) :=
  D.map fun p => ⟨p.1, p.2, t, t + δ, by linarith⟩

/-- Membership characterization for `sliceBlocks`. -/
theorem sliceBlocks_mem_iff {M J : Type*} {D : List (M × J)} {t δ : ℝ} {hδ : 0 < δ}
    {b : Block M J} :
    b ∈ sliceBlocks D t δ hδ ↔
      ∃ p ∈ D, b = ⟨p.1, p.2, t, t + δ, by linarith⟩ := by
  simp [sliceBlocks, eq_comm]

private lemma sliceBlocks_disjoint {M J : Type*} {D : List (M × J)} {t δ : ℝ} (hδ : 0 < δ)
    (hnd : D.Nodup)
    (hm : ∀ p ∈ D, ∀ q ∈ D, p.1 = q.1 ∨ p.2 = q.2 → p = q) :
    ∀ a b : Fin (sliceBlocks D t δ hδ).length, a ≠ b →
      ((sliceBlocks D t δ hδ)[a]).machine = ((sliceBlocks D t δ hδ)[b]).machine ∨
        ((sliceBlocks D t δ hδ)[a]).job = ((sliceBlocks D t δ hδ)[b]).job →
      Disjoint ((sliceBlocks D t δ hδ)[a]).interval ((sliceBlocks D t δ hδ)[b]).interval := by
  intro a b hab hmj
  exfalso
  have hlen : (sliceBlocks D t δ hδ).length = D.length := List.length_map _
  have ha' : a.1 < D.length := hlen ▸ a.isLt
  have hb' : b.1 < D.length := hlen ▸ b.isLt
  have hget : ∀ (k : ℕ) (hk : k < (sliceBlocks D t δ hδ).length),
      (sliceBlocks D t δ hδ)[k]'hk =
        ⟨(D[k]'(hlen ▸ hk)).1, (D[k]'(hlen ▸ hk)).2, t, t + δ, by linarith⟩ := by
    intro k hk
    dsimp only [sliceBlocks] at hk ⊢
    exact List.getElem_map _
  have hgeta :
      (sliceBlocks D t δ hδ)[a] = ⟨(D[a.1]'ha').1, (D[a.1]'ha').2, t, t + δ, by linarith⟩ :=
    hget a.1 a.isLt
  have hgetb :
      (sliceBlocks D t δ hδ)[b] = ⟨(D[b.1]'hb').1, (D[b.1]'hb').2, t, t + δ, by linarith⟩ :=
    hget b.1 b.isLt
  rw [hgeta, hgetb] at hmj
  have heq := hm _ (List.getElem_mem ha') _ (List.getElem_mem hb') hmj
  have hidx : (⟨a.1, ha'⟩ : Fin D.length) = ⟨b.1, hb'⟩ :=
    List.nodup_iff_injective_getElem.mp hnd heq
  have hval : a.1 = b.1 := congrArg (fun x : Fin D.length => x.1) hidx
  exact hab (Fin.ext hval)

private lemma sliceBlocks_filter_pair {M J : Type*} [DecidableEq M] [DecidableEq J]
    {D : List (M × J)} {t δ : ℝ} (hδ : 0 < δ) (hnd : D.Nodup) (i : M) (j : J) :
    intervalListDuration
      (((sliceBlocks D t δ hδ).filter fun b => decide (b.machine = i ∧ b.job = j)).map
        fun b => (b.start, b.stop)) = if (i, j) ∈ D then δ else 0 := by
  induction D with
  | nil => simp [sliceBlocks, intervalListDuration_nil]
  | cons p tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [sliceBlocks, List.map_cons, List.filter_cons, List.mem_cons]
    by_cases hp : p = (i, j)
    · subst hp
      have hnot : (i, j) ∉ tl := hnd.1
      have hnil :
          ((tl.map fun q : M × J =>
              (⟨q.1, q.2, t, t + δ, by linarith⟩ : Block M J)).filter
            fun b => decide (b.machine = i ∧ b.job = j)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb hdec
        simp only [List.mem_map] at hb
        obtain ⟨q, hq, rfl⟩ := hb
        obtain ⟨h1, h2⟩ := of_decide_eq_true hdec
        dsimp at h1 h2
        exact hnot ((Prod.ext h1.symm h2.symm : (i, j) = q) ▸ hq)
      simp only [and_self, decide_true, ↓reduceIte, List.map_cons, hnil, List.map_nil,
        intervalListDuration_cons, intervalListDuration_nil, add_zero, add_sub_cancel_left,
        true_or]
    · have hdec : decide (p.1 = i ∧ p.2 = j) = false := by
        rw [decide_eq_false_iff_not]
        rintro ⟨h1, h2⟩
        exact hp (Prod.ext h1 h2)
      have hne : ¬ (i, j) = p := fun h => hp h.symm
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, hne, false_or]
      exact ih hnd.2

/-- Recursively compile a list of positive-duration partial-matching steps starting at time `t`
into a list of execution blocks. -/
noncomputable def compileStepsBlocks {M J : Type*} :
    (t : ℝ) → (steps : List (ExtendedStep M J)) → (∀ s ∈ steps, 0 < s.duration) → List (Block M J)
  | _, [], _ => []
  | t, s :: tl, hpos =>
    sliceBlocks s.matching.toList t s.duration (hpos s List.mem_cons_self) ++
      compileStepsBlocks (t + s.duration) tl (fun s' hs' => hpos s' (List.mem_cons_of_mem _ hs'))

/-- Equation lemma for `compileStepsBlocks` on the empty list. -/
theorem compileStepsBlocks_nil {M J : Type*} (t : ℝ)
    (hpos : ∀ s ∈ ([] : List (ExtendedStep M J)), 0 < s.duration) :
    compileStepsBlocks t [] hpos = [] := by
  rfl

/-- Equation lemma for `compileStepsBlocks` on a cons list. -/
theorem compileStepsBlocks_cons {M J : Type*} (t : ℝ) (s : ExtendedStep M J)
    (tl : List (ExtendedStep M J)) (hpos : ∀ s' ∈ s :: tl, 0 < s'.duration) :
    compileStepsBlocks t (s :: tl) hpos =
      sliceBlocks s.matching.toList t s.duration (hpos s List.mem_cons_self) ++
        compileStepsBlocks (t + s.duration) tl
          (fun s' hs' => hpos s' (List.mem_cons_of_mem _ hs')) := by
  rfl

/-- Every block emitted by `compileStepsBlocks` starts at or after `t` and finishes by
`t + ∑ s.duration`. -/
theorem compileStepsBlocks_mem_bounds {M J : Type*} (t : ℝ)
    (steps : List (ExtendedStep M J)) (hpos : ∀ s ∈ steps, 0 < s.duration) :
    ∀ b ∈ compileStepsBlocks t steps hpos,
      t ≤ b.start ∧ b.stop ≤ t + (steps.map ExtendedStep.duration).sum := by
  induction steps generalizing t with
  | nil => intro _ hb; cases hb
  | cons s tl ih =>
    intro b hb
    simp only [compileStepsBlocks, List.mem_append, List.map_cons, List.sum_cons] at hb ⊢
    rcases hb with hb1 | hb2
    · obtain ⟨p, _, rfl⟩ := sliceBlocks_mem_iff.mp hb1
      have htl_nonneg : 0 ≤ (tl.map ExtendedStep.duration).sum :=
        List.sum_nonneg fun x hx => by
          simp only [List.mem_map] at hx
          obtain ⟨s', hs', rfl⟩ := hx
          exact (hpos s' (List.mem_cons_of_mem _ hs')).le
      exact ⟨le_rfl, by linarith⟩
    · obtain ⟨hs, he⟩ := ih (t + s.duration) (fun s' hs' => hpos s' (List.mem_cons_of_mem _ hs'))
        b hb2
      have hsd := hpos s List.mem_cons_self
      exact ⟨by linarith, by linarith⟩

/-- If the last step of `steps` has a nonempty matching, some emitted block stops at
`t + ∑ s.duration`. -/
theorem compileStepsBlocks_exists_stop_eq {M J : Type*} (t : ℝ)
    (steps : List (ExtendedStep M J)) (hpos : ∀ s ∈ steps, 0 < s.duration)
    (s_last : ExtendedStep M J) (hlast : steps.getLast? = some s_last)
    (hne : s_last.matching.Nonempty) :
    ∃ b ∈ compileStepsBlocks t steps hpos,
      b.stop = t + (steps.map ExtendedStep.duration).sum := by
  induction steps generalizing t with
  | nil => simp at hlast
  | cons s tl ih =>
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      obtain ⟨p, hp⟩ := hne
      refine ⟨⟨p.1, p.2, t, t + s.duration, by linarith [hpos s List.mem_cons_self]⟩, ?_, by simp⟩
      rw [compileStepsBlocks_cons, List.mem_append]
      exact Or.inl (sliceBlocks_mem_iff.mpr ⟨p, Finset.mem_toList.mpr hp, rfl⟩)
    | cons s' tl' =>
      have hlast' : (s' :: tl').getLast? = some s_last := by
        simpa [List.getLast?_cons_cons] using hlast
      obtain ⟨b, hb, hstop⟩ := ih (t + s.duration)
        (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) hlast'
      refine ⟨b, ?_, ?_⟩
      · rw [compileStepsBlocks_cons, List.mem_append]
        exact Or.inr hb
      · simp only [List.map_cons, List.sum_cons] at hstop ⊢
        linarith

/-- Blocks emitted by `compileStepsBlocks` are pairwise conflict-free whenever every step is a
partial matching. -/
theorem compileStepsBlocks_disjoint {M J : Type*} (t : ℝ)
    (steps : List (ExtendedStep M J)) (hpos : ∀ s ∈ steps, 0 < s.duration)
    (hpm : ∀ s ∈ steps, IsPartialMatching s.matching) :
    ∀ a b : Fin (compileStepsBlocks t steps hpos).length, a ≠ b →
      ((compileStepsBlocks t steps hpos)[a]).machine =
        ((compileStepsBlocks t steps hpos)[b]).machine ∨
      ((compileStepsBlocks t steps hpos)[a]).job =
        ((compileStepsBlocks t steps hpos)[b]).job →
      Disjoint ((compileStepsBlocks t steps hpos)[a]).interval
        ((compileStepsBlocks t steps hpos)[b]).interval := by
  induction steps generalizing t with
  | nil => intro a; exact Fin.elim0 a
  | cons s tl ih =>
    simp only [compileStepsBlocks]
    apply Schedule.pairwise_blocks_append (R := fun x y => x.machine = y.machine ∨ x.job = y.job)
      (fun _ _ h => h.imp Eq.symm Eq.symm)
    · refine sliceBlocks_disjoint (hpos s List.mem_cons_self) (Finset.nodup_toList _) ?_
      intro p hp q hq hmj
      have hp' := Finset.mem_toList.mp hp
      have hq' := Finset.mem_toList.mp hq
      have hsp := hpm s List.mem_cons_self
      rcases hmj with h1 | h2
      · exact hsp.1 p hp' q hq' h1
      · exact hsp.2 p hp' q hq' h2
    · exact ih (t + s.duration) (fun s' hs' => hpos s' (List.mem_cons_of_mem _ hs'))
        (fun s' hs' => hpm s' (List.mem_cons_of_mem _ hs'))
    · intro f hf g hg _
      obtain ⟨p, _, rfl⟩ := sliceBlocks_mem_iff.mp hf
      obtain ⟨hgs, _⟩ := compileStepsBlocks_mem_bounds (t + s.duration) tl _ g hg
      rw [Block.interval_eq, Block.interval_eq,
        disjoint_Ico_iff (by dsimp; linarith [hpos s List.mem_cons_self]) g.start_lt_stop]
      exact Or.inl hgs

/-- Total time spent on `(i, j)` in a schedule compiled from `steps` equals the sum of step
durations containing `(i, j)`. -/
theorem compileStepsBlocks_timeSpent {M J : Type*} [DecidableEq M] [DecidableEq J] (t : ℝ)
    (steps : List (ExtendedStep M J)) (hpos : ∀ s ∈ steps, 0 < s.duration) (i : M) (j : J) :
    (⟨compileStepsBlocks t steps hpos⟩ : Schedule M J).timeSpent i j =
      (steps.map fun s => if (i, j) ∈ s.matching then s.duration else 0).sum := by
  rw [Schedule.timeSpent_eq_duration, Schedule.intervalsOn_eq_filter_map]
  induction steps generalizing t with
  | nil => simp [compileStepsBlocks, intervalListDuration_nil]
  | cons s tl ih =>
    simp only [compileStepsBlocks, List.filter_append, List.map_append, intervalListDuration_append,
      List.map_cons, List.sum_cons]
    rw [sliceBlocks_filter_pair (hpos s List.mem_cons_self) (Finset.nodup_toList _),
      ih (t + s.duration) (fun s' hs' => hpos s' (List.mem_cons_of_mem _ hs'))]
    simp only [Finset.mem_toList]

/-! ### Section 7: Lawler–Labetoulle (1978) via Birkhoff–von Neumann -/

/-- A **decrementing set** (`main.tex:868-878`) for a processing-time matrix `T : M → J → ℝ` and
target bound `C`: a partial matching of positive entries `T i j > 0` that covers every tight row
(`∑ j, T i j = C`) and every tight column (`∑ i, T i j = C`). -/
def IsDecrementingSet {M J : Type*} [Fintype M] [Fintype J]
    (T : M → J → ℝ) (C : ℝ) (D : Finset (M × J)) : Prop :=
  (∀ p ∈ D, 0 < T p.1 p.2) ∧
  IsPartialMatching D ∧
  (∀ i : M, ∑ j : J, T i j = C → ∃ j : J, (i, j) ∈ D) ∧
  (∀ j : J, ∑ i : M, T i j = C → ∃ i : M, (i, j) ∈ D)

private noncomputable def paddedMatrix {M J : Type*} [Fintype M] [Fintype J]
    [DecidableEq M] [DecidableEq J] (T : M → J → ℝ) (C : ℝ) : Matrix (M ⊕ J) (M ⊕ J) ℝ
  | Sum.inl i, Sum.inl i' => if i = i' then (C - ∑ j : J, T i j) / C else 0
  | Sum.inl i, Sum.inr j => T i j / C
  | Sum.inr j, Sum.inl i => T i j / C
  | Sum.inr j, Sum.inr j' => if j = j' then (C - ∑ i : M, T i j) / C else 0

private lemma paddedMatrix_symm {M J : Type*} [Fintype M] [Fintype J]
    [DecidableEq M] [DecidableEq J] (T : M → J → ℝ) (C : ℝ) (x y : M ⊕ J) :
    paddedMatrix T C x y = paddedMatrix T C y x := by
  cases x <;> cases y
  · dsimp [paddedMatrix]; split_ifs <;> simp_all
  · rfl
  · rfl
  · dsimp [paddedMatrix]; split_ifs <;> simp_all

private lemma paddedMatrix_mem_doublyStochastic {M J : Type*} [Fintype M] [Fintype J]
    [DecidableEq M] [DecidableEq J] {T : M → J → ℝ} {C : ℝ}
    (hC : 0 < C) (hnn : ∀ i j, 0 ≤ T i j)
    (hrow : ∀ i, ∑ j : J, T i j ≤ C) (hcol : ∀ j, ∑ i : M, T i j ≤ C) :
    paddedMatrix T C ∈ doublyStochastic ℝ (M ⊕ J) := by
  rw [mem_doublyStochastic_iff_sum]
  have hrow_one : ∀ x : M ⊕ J, ∑ y : M ⊕ J, paddedMatrix T C x y = 1 := by
    intro x
    rw [Fintype.sum_sum_type]
    cases x with
    | inl i =>
      simp only [paddedMatrix, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_div]
      field_simp [hC.ne']
      ring
    | inr j =>
      simp only [paddedMatrix, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_div]
      field_simp [hC.ne']
      ring
  refine ⟨fun x y => ?_, hrow_one, fun y => ?_⟩
  · cases x with
    | inl i =>
      cases y with
      | inl i' =>
        dsimp [paddedMatrix]
        split_ifs
        · exact div_nonneg (sub_nonneg.mpr (hrow i)) hC.le
        · exact le_rfl
      | inr j => exact div_nonneg (hnn i j) hC.le
    | inr j =>
      cases y with
      | inl i => exact div_nonneg (hnn i j) hC.le
      | inr j' =>
        dsimp [paddedMatrix]
        split_ifs
        · exact div_nonneg (sub_nonneg.mpr (hcol j)) hC.le
        · exact le_rfl
  · simp_rw [paddedMatrix_symm T C _ y]
    exact hrow_one y

private lemma permMatrix_apply_eq {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (x y : α) :
    (σ.permMatrix ℝ) x y = if σ x = y then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

private lemma sum_permMatrix_apply {α : Type*} [Fintype α] [DecidableEq α]
    (w : Equiv.Perm α → ℝ) (x y : α) :
    (∑ τ : Equiv.Perm α, w τ • τ.permMatrix ℝ) x y =
      ∑ τ : Equiv.Perm α, w τ * (if τ x = y then 1 else 0) := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, permMatrix_apply_eq]

private lemma perm_matching_isDecrementingSet {M J : Type*} [Fintype M] [Fintype J]
    [DecidableEq M] [DecidableEq J] {T : M → J → ℝ} {C : ℝ} (hC : 0 < C)
    {w : Equiv.Perm (M ⊕ J) → ℝ} (hw_nn : ∀ τ, 0 ≤ w τ)
    (hw_eq : ∑ τ : Equiv.Perm (M ⊕ J), w τ • τ.permMatrix ℝ = paddedMatrix T C)
    {σ : Equiv.Perm (M ⊕ J)} (hσ : 0 < w σ) :
    IsDecrementingSet T C
      (Finset.univ.filter fun p : M × J => σ (Sum.inl p.1) = Sum.inr p.2) := by
  have hge_entry : ∀ x y : M ⊕ J, σ x = y → w σ ≤ paddedMatrix T C x y := by
    intro x y hxy
    have hval := congrFun (congrFun hw_eq x) y
    rw [sum_permMatrix_apply] at hval
    rw [← hval]
    have hmem : σ ∈ (Finset.univ : Finset (Equiv.Perm (M ⊕ J))) := Finset.mem_univ σ
    have hle := Finset.single_le_sum (f := fun τ : Equiv.Perm (M ⊕ J) =>
        w τ * if τ x = y then (1 : ℝ) else 0)
      (fun τ _ => mul_nonneg (hw_nn τ) (by split_ifs <;> norm_num)) hmem
    simpa [hxy] using hle
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hle := hge_entry (Sum.inl p.1) (Sum.inr p.2) hp
    dsimp [paddedMatrix] at hle
    have hpos : 0 < T p.1 p.2 / C := lt_of_lt_of_le hσ hle
    exact (div_pos_iff_of_pos_right hC).mp hpos
  · intro p hp q hq h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have h2 : p.2 = q.2 := Sum.inr.inj (hp.symm.trans (h1 ▸ hq))
    exact Prod.ext h1 h2
  · intro p hp q hq h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have h1 : p.1 = q.1 := Sum.inl.inj (σ.injective (hp.trans (h2 ▸ hq.symm)))
    exact Prod.ext h1 h2
  · intro i htight
    cases h : σ (Sum.inl i) with
    | inr j => exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    | inl i' =>
      exfalso
      have hle := hge_entry (Sum.inl i) (Sum.inl i') h
      dsimp [paddedMatrix] at hle
      rw [htight, sub_self, zero_div, ite_self] at hle
      linarith
  · intro j htight
    cases h : σ.symm (Sum.inr j) with
    | inl i =>
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa using (congrArg σ h).symm
    | inr j' =>
      exfalso
      have hσj : σ (Sum.inr j') = Sum.inr j := by simpa using congrArg σ h.symm
      have hle := hge_entry (Sum.inr j') (Sum.inr j) hσj
      have hzero : paddedMatrix T C (Sum.inr j') (Sum.inr j) = 0 := by
        dsimp [paddedMatrix]
        split_ifs with heq
        · subst heq; rw [htight, sub_self, zero_div]
        · rfl
      rw [hzero] at hle
      linarith

/-- **Existence of a Lawler–Labetoulle decrementing set (`main.tex:868-878`)**: for any
nonnegative time matrix `T : M → J → ℝ` with row and column sums bounded by `C > 0`, there exists
a decrementing set `D` covering every tight row and tight column. -/
theorem exists_decrementingSet {M J : Type*} [Fintype M] [Fintype J]
    {T : M → J → ℝ} {C : ℝ}
    (hC : 0 < C) (hnn : ∀ i j, 0 ≤ T i j)
    (hrow : ∀ i, ∑ j : J, T i j ≤ C) (hcol : ∀ j, ∑ i : M, T i j ≤ C) :
    ∃ D : Finset (M × J), IsDecrementingSet T C D := by
  classical
  have hds := paddedMatrix_mem_doublyStochastic hC hnn hrow hcol
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hds
  have hex : ∃ σ : Equiv.Perm (M ⊕ J), 0 < w σ := by
    by_contra hall
    push Not at hall
    have hle : ∑ σ : Equiv.Perm (M ⊕ J), w σ ≤ 0 := Finset.sum_nonpos fun σ _ => hall σ
    linarith
  obtain ⟨σ, hσ⟩ := hex
  exact ⟨_, perm_matching_isDecrementingSet hC hw_nn hw_eq hσ⟩

/-- **Lawler–Labetoulle (1978) constructive scheduling theorem (`main.tex:863-911`)**: under
simultaneous release times (`r_j = 0`), every `LP2`-feasible distribution `(d, C)` is respected by
a feasible preemptive schedule of makespan at most `C`. -/
theorem lawlerLabetoulle_exists_schedule {M J : Type*} [Fintype M] [Fintype J]
    {inst : UnrelatedInstance M J}
    (hsim : inst.SimultaneousRelease) {d : Distribution inst} {C : ℝ}
    (hfeas : d.LP2Feasible C) :
    ∃ S : Schedule M J, S.IsFeasible inst ∧ S.RespectsDistribution d ∧ S.makespan ≤ C := by
  classical
  obtain ⟨hC0, hrow, hcol⟩ := (Distribution.lp2Feasible_iff d C).mp hfeas
  rcases eq_or_lt_of_le hC0 with rfl | hC
  · have hzero : ∀ i j, d.timeMatrix i j = 0 := fun i j => by
      have h1 : 0 ≤ d.timeMatrix i j := d.timeMatrix_nonneg i j
      have h2 : d.timeMatrix i j ≤ ∑ j' : J, d.timeMatrix i j' :=
        Finset.single_le_sum (fun j' _ => d.timeMatrix_nonneg i j') (Finset.mem_univ j)
      have h3 := hrow i
      rw [Distribution.machineLoad_eq_sum] at h3
      linarith
    refine ⟨⟨[]⟩, ⟨⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a, (fun _ h => by cases h),
        (fun _ h => by cases h)⟩, fun j => ?_⟩, ?_, ?_⟩
    · have hsum := d.sum_eq_one j
      convert hsum using 2 with i
      have ht0 : (⟨[]⟩ : Schedule M J).timeSpent i j = 0 := by
        rw [Schedule.timeSpent_eq_duration, Schedule.intervalsOn_eq_filter_map]
        simp [intervalListDuration_nil]
      rw [ht0, ← hzero i j, ← Distribution.x_eq_timeMatrix_mul_rate]
    · rw [Schedule.respectsDistribution_iff]
      intro i j
      rw [hzero i j, Schedule.timeSpent_eq_duration, Schedule.intervalsOn_eq_filter_map]
      simp [intervalListDuration_nil]
    · rw [Schedule.makespan_le_iff]
      exact ⟨le_rfl, fun _ h => by cases h⟩
  · have hrow' : ∀ i, ∑ j : J, d.timeMatrix i j ≤ C := fun i => by
      simpa [Distribution.machineLoad_eq_sum] using hrow i
    have hcol' : ∀ j, ∑ i : M, d.timeMatrix i j ≤ C := fun j => by
      simpa [Distribution.jobLoad_eq_sum] using hcol j
    have hds := paddedMatrix_mem_doublyStochastic hC d.timeMatrix_nonneg hrow' hcol'
    obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hds
    let posPerms : Finset (Equiv.Perm (M ⊕ J)) := Finset.univ.filter fun σ => 0 < w σ
    let mkStep : Equiv.Perm (M ⊕ J) → ExtendedStep M J := fun σ =>
      ⟨Finset.univ.filter fun p : M × J => σ (Sum.inl p.1) = Sum.inr p.2, C * w σ⟩
    let steps : List (ExtendedStep M J) := posPerms.toList.map mkStep
    have hsteps_pos : ∀ s ∈ steps, 0 < s.duration := by
      intro s hs
      simp only [steps, List.mem_map, Finset.mem_toList, posPerms, Finset.mem_filter,
        Finset.mem_univ, true_and] at hs
      obtain ⟨σ, hσ, rfl⟩ := hs
      exact mul_pos hC hσ
    have hsteps_pm : ∀ s ∈ steps, IsPartialMatching s.matching := by
      intro s hs
      simp only [steps, List.mem_map, Finset.mem_toList, posPerms, Finset.mem_filter,
        Finset.mem_univ, true_and] at hs
      obtain ⟨σ, hσ, rfl⟩ := hs
      exact (perm_matching_isDecrementingSet hC hw_nn hw_eq hσ).2.1
    let S : Schedule M J := ⟨compileStepsBlocks 0 steps hsteps_pos⟩
    have hdisj := compileStepsBlocks_disjoint 0 steps hsteps_pos hsteps_pm
    have hstep_compat : ∀ s ∈ steps, ∀ p ∈ s.matching, inst.proc p.1 p.2 ≠ ⊤ := by
      intro s hs p hp htop
      simp only [steps, List.mem_map, Finset.mem_toList, posPerms, Finset.mem_filter,
        Finset.mem_univ, true_and] at hs
      obtain ⟨σ, hσ, rfl⟩ := hs
      have hpos_t := (perm_matching_isDecrementingSet hC hw_nn hw_eq hσ).1 p hp
      have hzero_t := d.timeMatrix_eq_zero_of_top htop
      linarith
    have hvalid : S.IsValid inst := by
      refine ⟨fun a b hab hm => hdisj a b hab (Or.inl hm),
        fun a b hab hj => hdisj a b hab (Or.inr hj), ?_, ?_⟩
      · intro b hb
        rw [(UnrelatedInstance.simultaneousRelease_iff inst).mp hsim b.job]
        exact (compileStepsBlocks_mem_bounds 0 steps hsteps_pos b hb).1
      · intro b hb
        suffices ∀ (t : ℝ) (L : List (ExtendedStep M J)) (hp : ∀ s ∈ L, 0 < s.duration),
            (∀ s ∈ L, ∀ p ∈ s.matching, inst.proc p.1 p.2 ≠ ⊤) →
            ∀ b' ∈ compileStepsBlocks t L hp, inst.proc b'.machine b'.job ≠ ⊤ from
          this 0 steps hsteps_pos hstep_compat b hb
        intro t L hp hc b' hb'
        induction L generalizing t with
        | nil => cases hb'
        | cons s tl ih =>
          simp only [compileStepsBlocks, List.mem_append] at hb'
          rcases hb' with h1 | h2
          · obtain ⟨p, hp', rfl⟩ := sliceBlocks_mem_iff.mp h1
            exact hc s List.mem_cons_self p (Finset.mem_toList.mp hp')
          · exact ih (t + s.duration) _ (fun s' hs' => hc s' (List.mem_cons_of_mem _ hs')) h2
    have hsum_dur : (steps.map ExtendedStep.duration).sum = C := by
      have hmap : steps.map ExtendedStep.duration = posPerms.toList.map fun σ => C * w σ := by
        simp [steps, mkStep, List.map_map]
      rw [hmap, ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset,
        ← Finset.mul_sum]
      have hsum_pos : ∑ σ ∈ posPerms, w σ = ∑ σ : Equiv.Perm (M ⊕ J), w σ := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro σ _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact le_antisymm hnot (hw_nn σ)
      rw [hsum_pos, hw_sum, mul_one]
    have hresp : S.RespectsDistribution d := by
      rw [Schedule.respectsDistribution_iff]
      intro i j
      rw [compileStepsBlocks_timeSpent]
      have hmap :
          (steps.map fun s => if (i, j) ∈ s.matching then s.duration else 0) =
            posPerms.toList.map fun σ =>
              if σ (Sum.inl i) = Sum.inr j then C * w σ else 0 := by
        simp [steps, mkStep, List.map_map]
      rw [hmap, ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
      have hsum_all :
          (∑ σ ∈ posPerms, if σ (Sum.inl i) = Sum.inr j then C * w σ else 0) =
            ∑ σ : Equiv.Perm (M ⊕ J), C * (w σ * if σ (Sum.inl i) = Sum.inr j then 1 else 0) := by
        symm
        rw [← Finset.sum_subset (Finset.filter_subset (fun σ : Equiv.Perm (M ⊕ J) => 0 < w σ)
            Finset.univ)]
        · refine Finset.sum_congr rfl fun σ _ => ?_
          split_ifs <;> ring
        · intro σ _ hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          have hw0 : w σ = 0 := le_antisymm hnot (hw_nn σ)
          simp [hw0]
      rw [hsum_all, ← Finset.mul_sum, ← sum_permMatrix_apply, hw_eq]
      dsimp [paddedMatrix]
      field_simp [hC.ne']
    have hSfeas : S.IsFeasible inst := by
      refine ⟨hvalid, fun j => ?_⟩
      have hsum := d.sum_eq_one j
      convert hsum using 2 with i
      rw [(Schedule.respectsDistribution_iff S d).mp hresp i j,
        ← Distribution.x_eq_timeMatrix_mul_rate]
    have hms : S.makespan ≤ C := by
      rw [Schedule.makespan_le_iff]
      refine ⟨hC.le, fun b hb => ?_⟩
      have hle := (compileStepsBlocks_mem_bounds 0 steps hsteps_pos b hb).2
      linarith [hsum_dur]
    exact ⟨S, hSfeas, hresp, hms⟩

/-- **Lawler–Labetoulle (1978) global optimality theorem (`main.tex:863-911`)**: under simultaneous
release times, every `LP2`-optimal distribution `(d, C)` is respected by a globally optimal
preemptive schedule of makespan `C`. -/
theorem lawlerLabetoulle_optimal {M J : Type*} [Fintype M] [Fintype J]
    {inst : UnrelatedInstance M J}
    (hsim : inst.SimultaneousRelease) {d : Distribution inst} {C : ℝ}
    (hopt : d.LP2Optimal C) :
    ∃ S : Schedule M J, S.IsOptimal inst ∧ S.RespectsDistribution d ∧ S.makespan = C := by
  obtain ⟨hfeas, hmin⟩ := (Distribution.lp2Optimal_iff d C).mp hopt
  obtain ⟨S, hSfeas, hresp, hms⟩ := lawlerLabetoulle_exists_schedule hsim hfeas
  have hlb : ∀ S' : Schedule M J, S'.IsFeasible inst → C ≤ S'.makespan := fun S' hS' =>
    hmin (Schedule.toDistribution hS') S'.makespan (Schedule.lp2Feasible_toDistribution hS')
  have heq : S.makespan = C := le_antisymm hms (hlb S hSfeas)
  exact ⟨S, (Schedule.isOptimal_iff inst S).mpr ⟨hSfeas, fun S' hS' => heq.le.trans (hlb S' hS')⟩,
    hresp, heq⟩

/-! ### Section 7, Example 4 and Table 1 (`main.tex:951-1054`) -/

private lemma fin4_cases_ll (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma fin5_cases_ll (j : Fin 5) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
  fin_cases j <;> simp

private def ex4Compat (i : Fin 4) (j : Fin 5) : Bool :=
  if (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ (j = 0 ∨ j = 4)) ∨
      (i = 2 ∧ (j = 0 ∨ j = 1)) ∨ (i = 3 ∧ (j = 0 ∨ j = 3)) then true else false

/-- **Section 7, Example 4 (`main.tex:951-962`)**: 4 machines (`1..4`), 5 simultaneously released
jobs (`2..6`), with processing times `p_{*,2} = 18` on machines `2,3,4`, `p_{*,3} = 18` on
machines `1,3`, `p_{1,4} = p_{2,6} = 13`, and `p_{4,5} = 10`. -/
def ex4Inst : UnrelatedInstance (Fin 4) (Fin 5) where
  release _ := 0
  release_nonneg _ := le_rfl
  proc i j :=
    if i = 0 then if j = 1 then (18 : ℝ) else if j = 2 then (13 : ℝ) else ⊤
    else if i = 1 then if j = 0 then (18 : ℝ) else if j = 4 then (13 : ℝ) else ⊤
    else if i = 2 then if j = 0 then (18 : ℝ) else if j = 1 then (18 : ℝ) else ⊤
    else if j = 0 then (18 : ℝ) else if j = 3 then (10 : ℝ) else ⊤
  proc_pos i j := by
    rcases fin4_cases_ll i with rfl | rfl | rfl | rfl <;>
      rcases fin5_cases_ll j with rfl | rfl | rfl | rfl | rfl <;>
      first | exact WithTop.coe_lt_top _ | exact WithTop.coe_lt_coe.mpr (by norm_num)

/-- Optimal `LP2` distribution for Example 4 (`main.tex:956-958`, Table 1):
`t_{13}=5, t_{14}=13, t_{22}=5, t_{26}=13, t_{32}=5, t_{33}=13, t_{42}=8, t_{45}=10`. -/
noncomputable def ex4Dist : Distribution ex4Inst where
  x i j :=
    if i = 0 ∧ j = 1 then 5 / 18
    else if i = 0 ∧ j = 2 then 1
    else if i = 1 ∧ j = 0 then 5 / 18
    else if i = 1 ∧ j = 4 then 1
    else if i = 2 ∧ j = 0 then 5 / 18
    else if i = 2 ∧ j = 1 then 13 / 18
    else if i = 3 ∧ j = 0 then 8 / 18
    else if i = 3 ∧ j = 3 then 1
    else 0
  nonneg i j := by
    rcases fin4_cases_ll i with rfl | rfl | rfl | rfl <;>
      rcases fin5_cases_ll j with rfl | rfl | rfl | rfl | rfl <;> norm_num
  sum_eq_one j := by
    rw [Fin.sum_univ_four]
    rcases fin5_cases_ll j with rfl | rfl | rfl | rfl | rfl <;> norm_num
  zero_of_top i j h := by
    rcases fin4_cases_ll i with rfl | rfl | rfl | rfl <;>
      rcases fin5_cases_ll j with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd h (by simp [ex4Inst])

private def ex4MatrixN (i : Fin 4) (j : Fin 5) : ℕ :=
  if i = 0 ∧ j = 1 then 5
  else if i = 0 ∧ j = 2 then 13
  else if i = 1 ∧ j = 0 then 5
  else if i = 1 ∧ j = 4 then 13
  else if i = 2 ∧ j = 0 then 5
  else if i = 2 ∧ j = 1 then 13
  else if i = 3 ∧ j = 0 then 8
  else if i = 3 ∧ j = 3 then 10
  else 0

private lemma ex4Dist_timeMatrix (i : Fin 4) (j : Fin 5) :
    ex4Dist.timeMatrix i j = (ex4MatrixN i j : ℝ) / ((1 : ℕ) : ℝ) := by
  rcases fin4_cases_ll i with rfl | rfl | rfl | rfl <;>
    rcases fin5_cases_ll j with rfl | rfl | rfl | rfl | rfl <;>
    first
    | (rw [ex4Dist.timeMatrix_eq_zero_of_top rfl]; simp [ex4MatrixN])
    | (rw [Distribution.timeMatrix_eq, ex4Inst.procReal_coe (p := 18) rfl]
       dsimp [ex4Dist, ex4MatrixN]; norm_num)
    | (rw [Distribution.timeMatrix_eq, ex4Inst.procReal_coe (p := 13) rfl]
       dsimp [ex4Dist, ex4MatrixN]; norm_num)
    | (rw [Distribution.timeMatrix_eq, ex4Inst.procReal_coe (p := 10) rfl]
       dsimp [ex4Dist, ex4MatrixN]; norm_num)

private def ex4Table1Blocks : List (ScaledBlock 4 5) :=
  -- Iteration 1 (δ¹ = 5, [0, 5)): D¹ = {(0,1), (1,4), (2,0), (3,3)}
  [⟨0, 1, 0, 5⟩, ⟨1, 4, 0, 5⟩, ⟨2, 0, 0, 5⟩, ⟨3, 3, 0, 5⟩,
  -- Iteration 2 (δ² = 8, [5, 13)): D² = {(0,2), (1,4), (2,1), (3,0)}
   ⟨0, 2, 5, 13⟩, ⟨1, 4, 5, 13⟩, ⟨2, 1, 5, 13⟩, ⟨3, 0, 5, 13⟩,
  -- Iteration 3 (δ³ = 5, [13, 18)): D³ = {(0,2), (1,0), (2,1), (3,3)}
   ⟨0, 2, 13, 18⟩, ⟨1, 0, 13, 18⟩, ⟨2, 1, 13, 18⟩, ⟨3, 3, 13, 18⟩]

/-- **Section 7, Example 4 / Table 1 (`main.tex:951-1054`)**: `ex4Dist` is `LP2`-optimal at value
`18`, and the 3-step Lawler–Labetoulle schedule of Table 1 (`δ = 5, 8, 5`) is globally optimal
with makespan `18`, respects `ex4Dist`, and splits Job 5 on Machine 4 (`¬ IsNoSplit`). -/
theorem ex4_table1_optimal_and_splits :
    ex4Dist.LP2Optimal 18 ∧
    ∃ S : Schedule (Fin 4) (Fin 5),
      S.IsOptimal ex4Inst ∧ S.RespectsDistribution ex4Dist ∧ ¬ S.IsNoSplit ∧ S.makespan = 18 := by
  have hlb : ∀ (d' : Distribution ex4Inst) (C' : ℝ), d'.LP2Feasible C' → 18 ≤ C' := by
    intro d' C' h'
    have hj0 := ((Distribution.lp2Feasible_iff d' C').mp h').2.2 0
    rw [Distribution.jobLoad_eq_sum, Fin.sum_univ_four] at hj0
    have hz00 : d'.x 0 0 = 0 := d'.zero_of_top 0 0 rfl
    have ht00 : d'.timeMatrix 0 0 = 0 := d'.timeMatrix_eq_zero_of_top rfl
    have hsum : d'.x 1 0 + d'.x 2 0 + d'.x 3 0 = 1 := by
      have hs := d'.sum_eq_one 0; rw [Fin.sum_univ_four] at hs; linarith
    have hp1 : d'.timeMatrix 1 0 = d'.x 1 0 * 18 := by
      rw [Distribution.timeMatrix_eq, ex4Inst.procReal_coe (p := 18) rfl]
    have hp2 : d'.timeMatrix 2 0 = d'.x 2 0 * 18 := by
      rw [Distribution.timeMatrix_eq, ex4Inst.procReal_coe (p := 18) rfl]
    have hp3 : d'.timeMatrix 3 0 = d'.x 3 0 * 18 := by
      rw [Distribution.timeMatrix_eq, ex4Inst.procReal_coe (p := 18) rfl]
    linarith
  have hlp2 : ex4Dist.LP2Feasible 18 := by
    rw [Distribution.lp2Feasible_iff]
    refine ⟨by norm_num, fun i => ?_, fun j => ?_⟩
    · rw [Distribution.machineLoad_eq_sum, Fin.sum_univ_five]
      rcases fin4_cases_ll i with rfl | rfl | rfl | rfl <;>
        (simp only [ex4Dist_timeMatrix, ex4MatrixN]; norm_num)
    · rw [Distribution.jobLoad_eq_sum, Fin.sum_univ_four]
      rcases fin5_cases_ll j with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [ex4Dist_timeMatrix, ex4MatrixN]; norm_num)
  have hopt : ex4Dist.LP2Optimal 18 := (Distribution.lp2Optimal_iff _ _).mpr ⟨hlp2, hlb⟩
  have hrel : ∀ j : Fin 5, ex4Inst.release j = ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := fun _ => by
    simp [ex4Inst]
  have hcompat : ∀ i j, ex4Compat i j = true → ex4Inst.proc i j ≠ ⊤ := by
    intro i j hc
    rcases fin4_cases_ll i with rfl | rfl | rfl | rfl <;>
      rcases fin5_cases_ll j with rfl | rfl | rfl | rfl | rfl <;>
      simp [ex4Compat, ex4Inst] at hc ⊢
  have hv : scaledBlocksValid ex4Table1Blocks (fun _ => 0) ex4Compat = true := by decide
  have hmat : scaledBlocksMatchesMatrix ex4Table1Blocks ex4MatrixN = true := by decide
  have hmak : scaledBlocksMakespanLe ex4Table1Blocks 18 = true := by decide
  obtain ⟨hfeas, hresp, hms⟩ := scaledBlocksToSchedule_sound (d := ex4Dist) Nat.one_pos
    hrel hcompat ex4Dist_timeMatrix hv hmat hmak
  let S := scaledBlocksToSchedule 1 Nat.one_pos ex4Table1Blocks
    (scaledBlocksValid_start_lt_stop hv)
  have hS_lb : ∀ S' : Schedule (Fin 4) (Fin 5), S'.IsFeasible ex4Inst → 18 ≤ S'.makespan :=
    fun S' hS' => hlb (Schedule.toDistribution hS') S'.makespan
      (Schedule.lp2Feasible_toDistribution hS')
  have hms18 : S.makespan = 18 := le_antisymm (by simpa using hms) (hS_lb S hfeas)
  have hnot_ns : ¬ S.IsNoSplit := by
    refine not_isNoSplit_of_gap 3 3 (t₁ := 2) (t₂ := 9) (t₃ := 15) (by norm_num) (by norm_num)
      (mem_scaledBlocksToSchedule_activeSet (b := ⟨3, 3, 0, 5⟩)
        (by simp [ex4Table1Blocks]) (by norm_num))
      (mem_scaledBlocksToSchedule_activeSet (b := ⟨3, 3, 13, 18⟩)
        (by simp [ex4Table1Blocks]) (by norm_num))
      (not_mem_scaledBlocksToSchedule_activeSet fun b hb hm hj => ?_)
    simp only [ex4Table1Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (left; linarith) | (right; linarith) | simp at hm hj
  exact ⟨hopt, S, (Schedule.isOptimal_iff ex4Inst S).mpr ⟨hfeas, fun S' hS' => by
      linarith [hS_lb S' hS']⟩, hresp, hnot_ns, hms18⟩

/-- **Structural note on Example 4 (`main.tex:961-962, 1051-1054`)**: no feasible makespan-18
schedule respecting `ex4Dist` can be `IsNoSplit` — every makespan-18 schedule respecting `ex4Dist`
must split at least one job part on some machine (so any makespan-18 schedule respecting `ex4Dist`,
including Fig. 6c as well as Table 1 / Fig. 6d, has `¬ IsNoSplit`). -/
theorem ex4_no_noSplit_schedule_respecting_dist {S : Schedule (Fin 4) (Fin 5)}
    (hS : S.IsFeasible ex4Inst) (hresp : S.RespectsDistribution ex4Dist)
    (hms : S.makespan ≤ 18) : ¬ S.IsNoSplit := by
  intro hns
  have hr := (Schedule.respectsDistribution_iff S ex4Dist).mp hresp
  have ht : ∀ i j, S.timeSpent i j = (ex4MatrixN i j : ℝ) := fun i j => by
    rw [hr i j, ex4Dist_timeMatrix]; simp
  have hns_oc : ∀ i j, (S.activeSet i j).OrdConnected := fun i j =>
    (Schedule.isNoSplit_iff S).mp hns i j
  -- Helper: on any machine `i` with exactly two positive jobs `j1 ≠ j2` whose durations sum to 18,
  -- `j1` must occupy either `[0, d1)` or `[18 - d1, 18)`.
  have htwo_end : ∀ (i : Fin 4) (j1 j2 : Fin 5) (d1 d2 : ℝ),
      0 < d1 → 0 < d2 → d1 + d2 = 18 → j1 ≠ j2 →
      S.timeSpent i j1 = d1 → S.timeSpent i j2 = d2 →
      (∀ j', j' ≠ j1 → j' ≠ j2 → S.timeSpent i j' = 0) →
      S.activeSet i j1 = Set.Ico 0 d1 ∨ S.activeSet i j1 = Set.Ico (18 - d1) 18 := by
    intro i j1 j2 d1 d2 hd1 hd2 hsum hne ht1 ht2 hzero
    obtain ⟨a, ha⟩ :=
      hS.toIsValid.exists_eq_Ico_of_ordConnected_activeSet (hns_oc i j1) (by linarith)
    rw [ht1] at ha
    have hcov : S.machineActiveSet i = Set.Ico 0 18 := by
      apply hS.toIsValid.machineActiveSet_eq_Ico_of_sum_timeSpent_eq (by norm_num)
      · intro b hb _
        exact ⟨(ex4Inst.release_nonneg b.job).trans (hS.toIsValid.release_le b hb),
          (Schedule.stop_le_makespan hb).trans hms⟩
      · have hsplit : ∑ j' : Fin 5, S.timeSpent i j' = S.timeSpent i j1 + S.timeSpent i j2 := by
          rw [← Finset.sum_subset (Finset.subset_univ ({j1, j2} : Finset (Fin 5)))]
          · rw [Finset.sum_pair hne]
          · intro j' _ hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            exact hzero j' hnot.1 hnot.2
        linarith
    have ha_ge : 0 ≤ a := by
      have hm : a ∈ S.activeSet i j1 := by rw [ha]; exact ⟨le_rfl, by linarith⟩
      obtain ⟨b, hb, _, _, hxp⟩ := Schedule.mem_activeSet_iff.mp hm
      linarith [ex4Inst.release_nonneg b.job, hS.toIsValid.release_le b hb, hxp.1]
    have ha_le : a + d1 ≤ 18 := by
      by_contra hgt; push Not at hgt
      have hmid : (max a 18 + (a + d1)) / 2 ∈ S.activeSet i j1 := by
        rw [ha]
        exact ⟨by linarith [le_max_left a 18, max_lt (by linarith : a < a + d1) hgt],
          by linarith [max_lt (by linarith : a < a + d1) hgt]⟩
      obtain ⟨b, hb, _, _, hxp⟩ := Schedule.mem_activeSet_iff.mp hmid
      linarith [(Schedule.stop_le_makespan hb).trans hms, hxp.2, le_max_right a 18]
    by_cases ha0 : a = 0
    · left; rw [ha, ha0, zero_add]
    · by_cases ha18 : a + d1 = 18
      · right; rw [ha, ha18, show a = 18 - d1 by linarith]
      · exfalso
        have hmem_j2 : ∀ x ∈ Set.Ico (0 : ℝ) 18, x ∉ Set.Ico a (a + d1) →
            x ∈ S.activeSet i j2 := by
          intro x hx hnot
          have hxm : x ∈ S.machineActiveSet i := by rw [hcov]; exact hx
          obtain ⟨b, hb, hbm, hxp⟩ := Schedule.mem_machineActiveSet_iff.mp hxm
          have hbj : b.job = j2 := by
            by_contra hne2
            have hmem : x ∈ S.activeSet i b.job :=
              Schedule.mem_activeSet_iff.mpr ⟨b, hb, hbm, rfl, hxp⟩
            by_cases hb1 : b.job = j1
            · rw [hb1, ha] at hmem; exact hnot hmem
            · rw [Schedule.activeSet_eq_empty_of_timeSpent_eq_zero (hzero b.job hb1 hne2)] at hmem
              exact hmem
          exact Schedule.mem_activeSet_iff.mpr ⟨b, hb, hbm, hbj, hxp⟩
        have h0_in : (0 : ℝ) ∈ S.activeSet i j2 :=
          hmem_j2 0 ⟨le_rfl, by norm_num⟩ fun h => by
            have : 0 < a := lt_of_le_of_ne ha_ge (Ne.symm ha0); linarith [h.1]
        have had_in : a + d1 ∈ S.activeSet i j2 :=
          hmem_j2 (a + d1) ⟨by linarith, lt_of_le_of_ne ha_le ha18⟩ fun h => by linarith [h.2]
        have ha_in_2 : a ∈ S.activeSet i j2 := (hns_oc i j2).out h0_in had_in ⟨ha_ge, by linarith⟩
        have ha_in_1 : a ∈ S.activeSet i j1 := by rw [ha]; exact ⟨le_rfl, by linarith⟩
        exact Set.disjoint_iff.mp (hS.toIsValid.activeSet_disjoint_of_ne_job i hne)
          ⟨ha_in_1, ha_in_2⟩
  -- Machines 1, 2, 3 each execute Job 0 alongside one other job summing to 18:
  have hM1 := htwo_end 1 0 4 5 13 (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by simp [ht, ex4MatrixN]) (by simp [ht, ex4MatrixN])
    (fun j' h0 h4 => by rcases fin5_cases_ll j' with rfl | rfl | rfl | rfl | rfl <;>
      simp [ht, ex4MatrixN] at h0 h4 ⊢)
  have hM2 := htwo_end 2 0 1 5 13 (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by simp [ht, ex4MatrixN]) (by simp [ht, ex4MatrixN])
    (fun j' h0 h1 => by rcases fin5_cases_ll j' with rfl | rfl | rfl | rfl | rfl <;>
      simp [ht, ex4MatrixN] at h0 h1 ⊢)
  have hM3 := htwo_end 3 0 3 8 10 (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by simp [ht, ex4MatrixN]) (by simp [ht, ex4MatrixN])
    (fun j' h0 h3 => by rcases fin5_cases_ll j' with rfl | rfl | rfl | rfl | rfl <;>
      simp [ht, ex4MatrixN] at h0 h3 ⊢)
  have hd12 := hS.toIsValid.activeSet_disjoint_of_ne_machine (by decide : (1 : Fin 4) ≠ 2) 0
  have hd13 := hS.toIsValid.activeSet_disjoint_of_ne_machine (by decide : (1 : Fin 4) ≠ 3) 0
  have hd23 := hS.toIsValid.activeSet_disjoint_of_ne_machine (by decide : (2 : Fin 4) ≠ 3) 0
  rcases hM1 with h1 | h1 <;> rcases hM2 with h2 | h2 <;> rcases hM3 with h3 | h3
  · rw [h1, h2, disjoint_Ico_iff (by norm_num) (by norm_num)] at hd12
    rcases hd12 with h | h <;> linarith
  · rw [h1, h2, disjoint_Ico_iff (by norm_num) (by norm_num)] at hd12
    rcases hd12 with h | h <;> linarith
  · rw [h1, h3, disjoint_Ico_iff (by norm_num) (by norm_num)] at hd13
    rcases hd13 with h | h <;> linarith
  · rw [h2, h3, disjoint_Ico_iff (by norm_num) (by norm_num)] at hd23
    rcases hd23 with h | h <;> linarith
  · rw [h2, h3, disjoint_Ico_iff (by norm_num) (by norm_num)] at hd23
    rcases hd23 with h | h <;> linarith
  · rw [h1, h3, disjoint_Ico_iff (by norm_num) (by norm_num)] at hd13
    rcases hd13 with h | h <;> linarith
  · rw [h1, h2, disjoint_Ico_iff (by norm_num) (by norm_num)] at hd12
    rcases hd12 with h | h <;> linarith
  · rw [h1, h2, disjoint_Ico_iff (by norm_num) (by norm_num)] at hd12
    rcases hd12 with h | h <;> linarith

end Papers.arxiv_2205_02351
