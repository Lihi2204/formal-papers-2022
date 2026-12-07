module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Cao, Benjamin Lu Davis, Wanchaloem
   Wunkaew, Xinyu Chang, "Elevator Optimization: Application of Spatial Process and Gibbs Random
   Field Approaches for Dumbwaiter Modeling and Multi-Dumbwaiter Systems", arXiv:2209.12401,
   https://arxiv.org/abs/2209.12401v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Order.WithBot
public import Papers.arxiv_2209_12401.Defs

import all Papers.arxiv_2209_12401.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Fold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dumbwaiter Systems, Sweep Dominance, and Multi-Dumbwaiter Passenger Allocation

Formalizes Sections 2–4, 5.5, and 7 of Cao, Davis, Wunkaew, and Chang (`arXiv:2209.12401`) on
the shared carriers from `Papers.arxiv_2209_12401.Defs`:
- multiple-user positive-sum utility systems (`IsPositiveSumSystem`,
  `IsMultipleUserPositiveSumSystem`, `IsMultipleUserPositiveSumSystem.two_le_card`);
- single-elevator uncapacitated FIFO dumbwaiter systems (`ElevatorCall`, `DumbwaiterSystem`,
  `dumbwaiterRouteLength`, `sequentialPathLength`, `DumbwaiterSystem.routeLength`,
  `DumbwaiterSystem.routeLength_eq_sequentialPathLength`);
- the "slightly intelligent waitress" monotonic sweep lemma (`waitressSweepLength`,
  `waitressSweepLength_eq_max_abs_diff`, `waitressSweepLength_le_dumbwaiter_three`,
  `waitressSweepLength_lt_dumbwaiter_three_iff`, permutation optimality
  `listRange_le_sequentialPathLength_perm`, `waitressSweepLength_le_perm`, and achievability
  `exists_perm_sequentialPathLength_eq_waitressSweepLength`);
- multi-dumbwaiter systems (`MultiDumbwaiterSystem`, `balancedPassengerAllocation`), exact equal
  allocation under `m ∣ A`, necessity of `m ∣ A` (`not_exists_equal_allocation_five_two`),
  general balanced allocation for `A ≤ m * n`, and reduction to `m` dumbwaiter subsystems.
-/

public section

namespace Papers.arxiv_2209_12401

open Finset

/-! ### Section 2: Multiple-User Positive-Sum Systems -/

section PositiveSum

variable {ι : Type*}

/-- Non-vacuity witness: a 3-user utility profile `(2, 2, -1)` is a multiple-user positive-sum
system with aggregate utility `3 > 0`. -/
theorem exists_multipleUserPositiveSumSystem :
    ∃ u : Fin 3 → ℝ, IsMultipleUserPositiveSumSystem Finset.univ u := by
  refine ⟨![2, 2, -1], (isMultipleUserPositiveSumSystem_iff Finset.univ _).mpr ⟨?_, ⟨2,
    Finset.mem_univ 2, by norm_num⟩⟩⟩
  simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  norm_num

/-- In a multiple-user positive-sum system, at least one user strictly gains (`0 < u j`). -/
theorem IsMultipleUserPositiveSumSystem.exists_pos {users : Finset ι} {u : ι → ℝ}
    (h : IsMultipleUserPositiveSumSystem users u) :
    ∃ j ∈ users, 0 < u j := by
  rcases (isMultipleUserPositiveSumSystem_iff users u).mp h with ⟨hpos, _⟩
  by_contra! hnonpos
  have hle : ∑ i ∈ users, u i ≤ 0 := Finset.sum_nonpos hnonpos
  linarith [hpos]

/-- In a multiple-user positive-sum system, removing a negatively affected user `i` leaves a
strictly positive aggregate utility across the remaining users. -/
theorem IsMultipleUserPositiveSumSystem.sum_erase_pos {users : Finset ι} {u : ι → ℝ}
    [DecidableEq ι] (h : IsMultipleUserPositiveSumSystem users u) {i : ι}
    (hi : i ∈ users) (hui : u i < 0) :
    0 < ∑ j ∈ users.erase i, u j := by
  rcases (isMultipleUserPositiveSumSystem_iff users u).mp h with ⟨hpos, _⟩
  have hsplit : ∑ j ∈ users.erase i, u j + u i = ∑ j ∈ users, u j :=
    Finset.sum_erase_add users u hi
  linarith [hpos]

/-- In a multiple-user positive-sum system, the negatively affected users form a strict proper
subset of `users` ("at the cost of a few users", `main.tex:94-96`). -/
theorem IsMultipleUserPositiveSumSystem.neg_users_ssubset {users : Finset ι} {u : ι → ℝ}
    [DecidablePred fun i ↦ u i < 0] (h : IsMultipleUserPositiveSumSystem users u) :
    users.filter (fun i ↦ u i < 0) ⊂ users := by
  obtain ⟨j, hj, huj⟩ := h.exists_pos
  exact Finset.filter_ssubset.mpr ⟨j, hj, not_lt.mpr huj.le⟩

/-- Any multiple-user positive-sum system contains at least two distinct users: one with strictly
negative utility (`u i < 0`) and one with strictly positive utility (`0 < u j`, `main.tex:94-96`).
-/
theorem IsMultipleUserPositiveSumSystem.two_le_card {users : Finset ι} {u : ι → ℝ}
    (h : IsMultipleUserPositiveSumSystem users u) : 2 ≤ users.card := by
  obtain ⟨_, i, hi, hui⟩ := (isMultipleUserPositiveSumSystem_iff users u).mp h
  obtain ⟨j, hj, huj⟩ := h.exists_pos
  have hij : i ≠ j := fun heq ↦ by
    subst heq
    linarith
  exact Finset.one_lt_card.mpr ⟨i, hi, j, hj, hij⟩

end PositiveSum

/-! ### Sections 3–4: Dumbwaiter System Model and Route Length API -/

section Dumbwaiter

private theorem trajectory_nil_aux {Floor : Type*} :
    ElevatorCall.trajectory ([] : List (ElevatorCall Floor)) = [] :=
  rfl

@[simp]
theorem ElevatorCall.trajectory_nil {Floor : Type*} :
    ElevatorCall.trajectory ([] : List (ElevatorCall Floor)) = [] :=
  trajectory_nil_aux

private theorem trajectory_cons_aux {Floor : Type*}
    (c : ElevatorCall Floor) (rest : List (ElevatorCall Floor)) :
    ElevatorCall.trajectory (c :: rest) =
      c.origin :: c.destination :: ElevatorCall.trajectory rest :=
  rfl

@[simp]
theorem ElevatorCall.trajectory_cons {Floor : Type*}
    (c : ElevatorCall Floor) (rest : List (ElevatorCall Floor)) :
    ElevatorCall.trajectory (c :: rest) =
      c.origin :: c.destination :: ElevatorCall.trajectory rest :=
  trajectory_cons_aux c rest

private theorem dumbwaiterRouteLength_nil_aux {Floor : Type*} [Dist Floor] :
    dumbwaiterRouteLength ([] : List (ElevatorCall Floor)) = 0 :=
  rfl

@[simp]
theorem dumbwaiterRouteLength_nil {Floor : Type*} [Dist Floor] :
    dumbwaiterRouteLength ([] : List (ElevatorCall Floor)) = 0 :=
  dumbwaiterRouteLength_nil_aux

@[simp]
theorem dumbwaiterRouteLength_singleton {Floor : Type*} [Dist Floor] (c : ElevatorCall Floor) :
    dumbwaiterRouteLength [c] = dist c.origin c.destination :=
  ElevatorCall.legDistance_apply c

@[simp]
theorem dumbwaiterRouteLength_cons_cons {Floor : Type*} [Dist Floor]
    (c₁ c₂ : ElevatorCall Floor) (rest : List (ElevatorCall Floor)) :
    dumbwaiterRouteLength (c₁ :: c₂ :: rest) =
      dist c₁.origin c₁.destination + dist c₁.destination c₂.origin +
        dumbwaiterRouteLength (c₂ :: rest) := by
  have h : dumbwaiterRouteLength (c₁ :: c₂ :: rest) =
      c₁.legDistance + dist c₁.destination c₂.origin + dumbwaiterRouteLength (c₂ :: rest) :=
    rfl
  rw [h, ElevatorCall.legDistance_apply]

private theorem sequentialPathLength_nil_aux : sequentialPathLength [] = 0 :=
  rfl

@[simp]
theorem sequentialPathLength_nil : sequentialPathLength [] = 0 :=
  sequentialPathLength_nil_aux

private theorem sequentialPathLength_singleton_aux (x : ℝ) : sequentialPathLength [x] = 0 :=
  rfl

@[simp]
theorem sequentialPathLength_singleton (x : ℝ) : sequentialPathLength [x] = 0 :=
  sequentialPathLength_singleton_aux x

private theorem sequentialPathLength_cons_cons_aux (x y : ℝ) (rest : List ℝ) :
    sequentialPathLength (x :: y :: rest) = |y - x| + sequentialPathLength (y :: rest) :=
  rfl

@[simp]
theorem sequentialPathLength_cons_cons (x y : ℝ) (rest : List ℝ) :
    sequentialPathLength (x :: y :: rest) = |y - x| + sequentialPathLength (y :: rest) :=
  sequentialPathLength_cons_cons_aux x y rest

private theorem routeLength_nil_aux {Floor : Type*} [Dist Floor]
    (sys : DumbwaiterSystem Floor) :
    sys.routeLength [] = 0 :=
  rfl

@[simp]
theorem DumbwaiterSystem.routeLength_nil {Floor : Type*} [Dist Floor]
    (sys : DumbwaiterSystem Floor) :
    sys.routeLength [] = 0 :=
  routeLength_nil_aux sys

private theorem routeLength_cons_aux {Floor : Type*} [Dist Floor]
    (sys : DumbwaiterSystem Floor) (c : ElevatorCall Floor) (rest : List (ElevatorCall Floor)) :
    sys.routeLength (c :: rest) =
      dist sys.initialFloor c.origin + dumbwaiterRouteLength (c :: rest) :=
  rfl

@[simp]
theorem DumbwaiterSystem.routeLength_cons {Floor : Type*} [Dist Floor]
    (sys : DumbwaiterSystem Floor) (c : ElevatorCall Floor) (rest : List (ElevatorCall Floor)) :
    sys.routeLength (c :: rest) =
      dist sys.initialFloor c.origin + dumbwaiterRouteLength (c :: rest) :=
  routeLength_cons_aux sys c rest

/-- Sequential path length is always nonnegative. -/
theorem sequentialPathLength_nonneg : ∀ xs : List ℝ, 0 ≤ sequentialPathLength xs
  | [] => by simp
  | [_] => by simp
  | _ :: y :: rest => by
    rw [sequentialPathLength_cons_cons]
    exact add_nonneg (abs_nonneg _) (sequentialPathLength_nonneg (y :: rest))

/-- Direct FIFO dumbwaiter route length is nonnegative on any pseudo-metric floor space. -/
theorem dumbwaiterRouteLength_nonneg {Floor : Type*} [PseudoMetricSpace Floor] :
    ∀ calls : List (ElevatorCall Floor), 0 ≤ dumbwaiterRouteLength calls
  | [] => by simp
  | [_] => by
    rw [dumbwaiterRouteLength_singleton]
    exact dist_nonneg
  | c₁ :: c₂ :: rest => by
    rw [dumbwaiterRouteLength_cons_cons]
    exact add_nonneg (add_nonneg dist_nonneg dist_nonneg)
      (dumbwaiterRouteLength_nonneg (c₂ :: rest))

/-- On real floors, `dumbwaiterRouteLength calls` coincides with `sequentialPathLength` along
the visited floor trajectory `X₁ → Y₁ → X₂ → Y₂ → ⋯`. -/
theorem dumbwaiterRouteLength_eq_sequentialPathLength :
    ∀ calls : List (ElevatorCall ℝ),
      dumbwaiterRouteLength calls = sequentialPathLength (ElevatorCall.trajectory calls)
  | [] => by simp
  | [c] => by
    simp [Real.dist_eq, abs_sub_comm]
  | c₁ :: c₂ :: rest => by
    have ih := dumbwaiterRouteLength_eq_sequentialPathLength (c₂ :: rest)
    simp only [dumbwaiterRouteLength_cons_cons, ElevatorCall.trajectory_cons,
      sequentialPathLength_cons_cons, Real.dist_eq] at ih ⊢
    rw [abs_sub_comm c₁.origin c₁.destination, abs_sub_comm c₁.destination c₂.origin, ih]
    ring

/-- Starting from `sys.initialFloor`, `sys.routeLength calls` coincides with
`sequentialPathLength` along the visited trajectory `sys.initialFloor :: trajectory calls`
(`main.tex:107-127, 173-178`). -/
theorem DumbwaiterSystem.routeLength_eq_sequentialPathLength
    (sys : DumbwaiterSystem ℝ) (calls : List (ElevatorCall ℝ)) :
    sys.routeLength calls =
      sequentialPathLength (sys.initialFloor :: ElevatorCall.trajectory calls) := by
  cases calls with
  | nil => simp
  | cons c rest =>
    rw [DumbwaiterSystem.routeLength_cons, ElevatorCall.trajectory_cons,
      sequentialPathLength_cons_cons, dumbwaiterRouteLength_eq_sequentialPathLength,
      ElevatorCall.trajectory_cons, Real.dist_eq, abs_sub_comm]

/-- The direct call-to-call route length never exceeds the full system route length starting
from `sys.initialFloor`. -/
theorem dumbwaiterRouteLength_le_sys_routeLength {Floor : Type*} [PseudoMetricSpace Floor]
    (sys : DumbwaiterSystem Floor) :
    ∀ calls : List (ElevatorCall Floor), dumbwaiterRouteLength calls ≤ sys.routeLength calls
  | [] => by simp
  | c :: rest => by
    rw [DumbwaiterSystem.routeLength_cons]
    exact le_add_of_nonneg_left dist_nonneg

/-- Non-vacuity witness for single-elevator `DumbwaiterSystem` and nontrivial calls on `ℝ`. -/
theorem exists_dumbwaiterSystem_and_calls :
    ∃ (sys : DumbwaiterSystem ℝ) (calls : List (ElevatorCall ℝ)),
      sys.numElevators = 1 ∧ sys.capacity = ⊤ ∧ sys.numAlternativeTransports = 0 ∧
      calls ≠ [] ∧ 0 < dumbwaiterRouteLength calls := by
  let c₁ : ElevatorCall ℝ := ⟨1, 4, by norm_num⟩
  let c₂ : ElevatorCall ℝ := ⟨2, 7, by norm_num⟩
  refine ⟨{ initialFloor := 0 }, [c₁, c₂], rfl, rfl, rfl, by simp, ?_⟩
  simp [c₁, c₂, Real.dist_eq]
  norm_num

end Dumbwaiter

/-! ### Section 5.5: Slightly Intelligent Waitress Sweep Lemma -/

section IntelligentWaitress

/-- The sweep range of three points equals the maximum pairwise absolute difference
`max {|xa - xb|, |xb - xc|, |xc - xa|}`. -/
theorem waitressSweepLength_eq_max_abs_diff (xa xb xc : ℝ) :
    waitressSweepLength xa xb xc = max (max |xa - xb| |xb - xc|) |xc - xa| := by
  simp only [waitressSweepLength_def, max_def, min_def]
  rcases abs_cases (xa - xb) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (xb - xc) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases (xc - xa) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rw [h1, h2, h3] <;>
    split_ifs <;>
    linarith

/-- **Slightly Intelligent Waitress Lemma**: for any three floors `xa, xb, xc ∈ ℝ`, the
monotonic sweep path length never exceeds the unscheduled dumbwaiter path length
`|xc - xb| + |xb - xa|`. -/
theorem waitressSweepLength_le_dumbwaiter_three (xa xb xc : ℝ) :
    waitressSweepLength xa xb xc ≤ |xc - xb| + |xb - xa| := by
  rw [waitressSweepLength_eq_max_abs_diff]
  refine max_le (max_le ?_ ?_) ?_
  · rw [abs_sub_comm]
    exact le_add_of_nonneg_left (abs_nonneg (xc - xb))
  · rw [abs_sub_comm]
    exact le_add_of_nonneg_right (abs_nonneg (xb - xa))
  · calc
      |xc - xa| = |(xc - xb) + (xb - xa)| := by ring_nf
      _ ≤ |xc - xb| + |xb - xa| := abs_add_le _ _

/-- The slightly intelligent waitress achieves a strictly shorter path than the dumbwaiter if
and only if `xb` is not monotonically between `xa` and `xc` (the dumbwaiter reverses direction
at `xb`). -/
theorem waitressSweepLength_lt_dumbwaiter_three_iff (xa xb xc : ℝ) :
    waitressSweepLength xa xb xc < |xc - xb| + |xb - xa| ↔
      (xb < xa ∧ xb < xc) ∨ (xa < xb ∧ xc < xb) := by
  simp only [waitressSweepLength_def, max_def, min_def]
  constructor
  · intro h
    rcases abs_cases (xc - xb) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (xb - xa) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rw [h1, h2] at h <;>
      split_ifs at h <;>
      first
      | exact Or.inl ⟨by linarith, by linarith⟩
      | exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨hba, hbc⟩ | ⟨hab, hcb⟩)
    · rcases abs_cases (xc - xb) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases abs_cases (xb - xa) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rw [h1, h2] <;>
        split_ifs <;>
        linarith
    · rcases abs_cases (xc - xb) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases abs_cases (xb - xa) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rw [h1, h2] <;>
        split_ifs <;>
        linarith

/-- On two consecutive real calls `c₁, c₂`, the waitress sweep on `(c₁.origin, c₁.destination,
c₂.origin)` never exceeds `dumbwaiterRouteLength [c₁, c₂]`. -/
theorem waitressSweepLength_le_dumbwaiterRouteLength (c₁ c₂ : ElevatorCall ℝ) :
    waitressSweepLength c₁.origin c₁.destination c₂.origin ≤
      dumbwaiterRouteLength [c₁, c₂] := by
  rw [dumbwaiterRouteLength_cons_cons, dumbwaiterRouteLength_singleton]
  simp only [Real.dist_eq]
  have hle := waitressSweepLength_le_dumbwaiter_three c₁.origin c₁.destination c₂.origin
  rw [abs_sub_comm c₂.origin c₁.destination, abs_sub_comm c₁.destination c₁.origin] at hle
  linarith [abs_nonneg (c₂.origin - c₂.destination)]

private theorem foldl_max_eq_max (l : List ℝ) (a b : ℝ) :
    l.foldl max (max a b) = max a (l.foldl max b) := by
  induction l generalizing a b with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.foldl_cons]
    rw [max_assoc a b z, ih]

private theorem foldl_min_eq_min (l : List ℝ) (a b : ℝ) :
    l.foldl min (min a b) = min a (l.foldl min b) := by
  induction l generalizing a b with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.foldl_cons]
    rw [min_assoc a b z, ih]

private theorem le_foldl_max (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons z zs ih =>
    simp only [List.foldl_cons]
    exact (le_max_left a z).trans (ih _)

private theorem foldl_min_le (l : List ℝ) (a : ℝ) : l.foldl min a ≤ a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons z zs ih =>
    simp only [List.foldl_cons]
    exact (ih _).trans (min_le_left a z)

/-- General `k`-call sweep dominance: for any nonempty list of real positions, the range
`max xs - min xs` never exceeds the sequential path length `∑ |x_{i+1} - x_i|`. -/
theorem listRange_le_sequentialPathLength :
    ∀ (x : ℝ) (xs : List ℝ),
      xs.foldl max x - xs.foldl min x ≤ sequentialPathLength (x :: xs)
  | x, [] => by simp
  | x, y :: rest => by
    have ih := listRange_le_sequentialPathLength y rest
    have hmax : (y :: rest).foldl max x = max x (rest.foldl max y) := by
      simp only [List.foldl_cons]
      exact foldl_max_eq_max rest x y
    have hmin : (y :: rest).foldl min x = min x (rest.foldl min y) := by
      simp only [List.foldl_cons]
      exact foldl_min_eq_min rest x y
    have hyM : y ≤ rest.foldl max y := le_foldl_max rest y
    have hym : rest.foldl min y ≤ y := foldl_min_le rest y
    rw [hmax, hmin, sequentialPathLength_cons_cons]
    rcases le_total x y with hxy | hyx
    · have hM : max x (rest.foldl max y) = rest.foldl max y :=
        max_eq_right (hxy.trans hyM)
      rw [hM, abs_of_nonneg (sub_nonneg.mpr hxy)]
      rcases le_total x (rest.foldl min y) with hxm | hmx
      · rw [min_eq_left hxm]
        linarith
      · rw [min_eq_right hmx]
        linarith
    · have hm : min x (rest.foldl min y) = rest.foldl min y :=
        min_eq_right (hym.trans hyx)
      rw [hm, abs_of_nonpos (sub_nonpos.mpr hyx)]
      rcases le_total x (rest.foldl max y) with hxM | hMx
      · rw [max_eq_right hxM]
        linarith
      · rw [max_eq_left hMx]
        linarith

private theorem foldl_max_eq_of_perm_cons {x y : ℝ} {xs ys : List ℝ}
    (hperm : (y :: ys).Perm (x :: xs)) :
    ys.foldl max y = xs.foldl max x := by
  let m : ℝ := min x y
  have hm1 : (y :: ys).foldl max m = ys.foldl max y := by
    rw [List.foldl_cons, max_eq_right (min_le_right x y)]
  have hm2 : (x :: xs).foldl max m = xs.foldl max x := by
    rw [List.foldl_cons, max_eq_right (min_le_left x y)]
  rw [← hm1, ← hm2]
  exact hperm.foldl_eq m

private theorem foldl_min_eq_of_perm_cons {x y : ℝ} {xs ys : List ℝ}
    (hperm : (y :: ys).Perm (x :: xs)) :
    ys.foldl min y = xs.foldl min x := by
  let M : ℝ := max x y
  have hM1 : (y :: ys).foldl min M = ys.foldl min y := by
    rw [List.foldl_cons, min_eq_right (le_max_right x y)]
  have hM2 : (x :: xs).foldl min M = xs.foldl min x := by
    rw [List.foldl_cons, min_eq_right (le_max_left x y)]
  rw [← hM1, ← hM2]
  exact hperm.foldl_eq M

/-- Permutation-invariant sweep dominance: for any permutation `π` of a nonempty list `x :: xs`,
the range `max (x :: xs) - min (x :: xs)` never exceeds `sequentialPathLength π`. -/
theorem listRange_le_sequentialPathLength_perm {x : ℝ} {xs π : List ℝ}
    (hperm : π.Perm (x :: xs)) :
    xs.foldl max x - xs.foldl min x ≤ sequentialPathLength π := by
  cases π with
  | nil => simp at hperm
  | cons y ys =>
    rw [← foldl_max_eq_of_perm_cons hperm, ← foldl_min_eq_of_perm_cons hperm]
    exact listRange_le_sequentialPathLength y ys

/-- For any permutation `π` of `[xa, xb, xc]`, the waitress sweep length never exceeds
`sequentialPathLength π`. -/
theorem waitressSweepLength_le_perm {xa xb xc : ℝ} {π : List ℝ}
    (hperm : π.Perm [xa, xb, xc]) :
    waitressSweepLength xa xb xc ≤ sequentialPathLength π := by
  have hrange : waitressSweepLength xa xb xc =
      ([xb, xc] : List ℝ).foldl max xa - ([xb, xc] : List ℝ).foldl min xa := by
    simp [waitressSweepLength_def]
  rw [hrange]
  exact listRange_le_sequentialPathLength_perm hperm

private theorem monotone_triple_sequentialPathLength {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    sequentialPathLength [u, v, w] = waitressSweepLength u v w := by
  rw [sequentialPathLength_cons_cons, sequentialPathLength_cons_cons,
    sequentialPathLength_singleton, waitressSweepLength_def]
  have huw : u ≤ w := huv.trans hvw
  have hmax : max (max u v) w = w := by rw [max_eq_right huv, max_eq_right hvw]
  have hmin : min (min u v) w = u := by rw [min_eq_left huv, min_eq_left huw]
  rw [hmax, hmin, abs_of_nonneg (sub_nonneg.mpr huv), abs_of_nonneg (sub_nonneg.mpr hvw)]
  ring

private theorem waitressSweepLength_swap_12 (a b c : ℝ) :
    waitressSweepLength a b c = waitressSweepLength b a c := by
  simp only [waitressSweepLength_def, max_comm a b, min_comm a b]

private theorem waitressSweepLength_swap_23 (a b c : ℝ) :
    waitressSweepLength a b c = waitressSweepLength a c b := by
  simp only [waitressSweepLength_def, max_assoc, min_assoc, max_comm b c, min_comm b c]

/-- For any three calls `xa, xb, xc ∈ ℝ`, there exists a monotonic permutation `π` of
`[xa, xb, xc]` whose sequential path length equals `waitressSweepLength xa xb xc`. -/
theorem exists_perm_sequentialPathLength_eq_waitressSweepLength (xa xb xc : ℝ) :
    ∃ π : List ℝ, π.Perm [xa, xb, xc] ∧
      sequentialPathLength π = waitressSweepLength xa xb xc := by
  rcases le_total xa xb with hab | hba
  · rcases le_total xb xc with hbc | hcb
    · refine ⟨[xa, xb, xc], List.Perm.refl _, monotone_triple_sequentialPathLength hab hbc⟩
    · rcases le_total xa xc with hac | hca
      · refine ⟨[xa, xc, xb], (List.Perm.swap xb xc []).cons xa, ?_⟩
        rw [monotone_triple_sequentialPathLength hac hcb, waitressSweepLength_swap_23]
      · refine ⟨[xc, xa, xb], ?_, ?_⟩
        · exact ((List.Perm.swap xc xa [xb]).symm).trans ((List.Perm.swap xb xc []).cons xa)
        · rw [monotone_triple_sequentialPathLength hca hab, waitressSweepLength_swap_12,
            waitressSweepLength_swap_23]
  · rcases le_total xa xc with hac | hca
    · refine ⟨[xb, xa, xc], List.Perm.swap xa xb [xc], ?_⟩
      rw [monotone_triple_sequentialPathLength hba hac, waitressSweepLength_swap_12]
    · rcases le_total xb xc with hbc | hcb
      · refine ⟨[xb, xc, xa], ?_, ?_⟩
        · exact (List.Perm.cons xb (List.Perm.swap xa xc [])).trans (List.Perm.swap xa xb [xc])
        · rw [monotone_triple_sequentialPathLength hbc hca, waitressSweepLength_swap_23,
            waitressSweepLength_swap_12]
      · refine ⟨[xc, xb, xa], ?_, ?_⟩
        · exact (List.Perm.swap xb xc [xa]).trans
            ((List.Perm.cons xb (List.Perm.swap xa xc [])).trans (List.Perm.swap xa xb [xc]))
        · rw [monotone_triple_sequentialPathLength hcb hba, waitressSweepLength_swap_12,
            waitressSweepLength_swap_23, waitressSweepLength_swap_12]

/-- **Slightly Intelligent Waitress Strategy Dominance**: there exists a permutation strategy
`strat xa xb xc` achieving the minimal sweep length `waitressSweepLength xa xb xc` across all
permutations of `[xa, xb, xc]`, never exceeding the dumbwaiter path `|xc - xb| + |xb - xa|`,
and strictly beating the dumbwaiter whenever `xb` is a local extremum (`xb < xa, xc` or
`xa, xc < xb`). -/
theorem exists_waitress_strategy_beats_dumbwaiter :
    ∃ strat : ℝ → ℝ → ℝ → List ℝ, ∀ xa xb xc : ℝ,
      (strat xa xb xc).Perm [xa, xb, xc] ∧
      sequentialPathLength (strat xa xb xc) = waitressSweepLength xa xb xc ∧
      sequentialPathLength (strat xa xb xc) ≤ |xc - xb| + |xb - xa| ∧
      (∀ π : List ℝ, π.Perm [xa, xb, xc] →
        sequentialPathLength (strat xa xb xc) ≤ sequentialPathLength π) ∧
      (((xb < xa ∧ xb < xc) ∨ (xa < xb ∧ xc < xb)) →
        sequentialPathLength (strat xa xb xc) < |xc - xb| + |xb - xa|) := by
  refine ⟨fun xa xb xc ↦
    Classical.choose (exists_perm_sequentialPathLength_eq_waitressSweepLength xa xb xc),
    fun xa xb xc ↦ ?_⟩
  obtain ⟨hperm, hlen⟩ :=
    Classical.choose_spec (exists_perm_sequentialPathLength_eq_waitressSweepLength xa xb xc)
  exact ⟨hperm, hlen, hlen ▸ waitressSweepLength_le_dumbwaiter_three xa xb xc,
    fun π hπ ↦ hlen ▸ waitressSweepLength_le_perm hπ,
    fun hdir ↦ hlen ▸ (waitressSweepLength_lt_dumbwaiter_three_iff xa xb xc).mpr hdir⟩

end IntelligentWaitress

/-! ### Section 7: Multi-Dumbwaiter Systems and Passenger Distribution -/

section MultiDumbwaiter

/-- The balanced allocation assigns all `A` passengers across the `m` elevators whenever
`0 < m`. -/
theorem sum_balancedPassengerAllocation (A : ℕ) {m : ℕ} (hm : 0 < m) :
    ∑ i : Fin m, balancedPassengerAllocation A m i = A := by
  have hmod : A % m < m := Nat.mod_lt A hm
  simp only [balancedPassengerAllocation_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_boole]
  have hcard : (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < A % m).card = A % m := by
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
    have himg : (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < A % m).map
        ⟨Fin.val, Fin.val_injective⟩ = Finset.range (A % m) := by
      ext k
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hk
        exact ⟨⟨k, hk.trans hmod⟩, hk, rfl⟩
    rw [himg, Finset.card_range]
  rw [hcard, Nat.cast_id]
  linarith [Nat.div_add_mod A m]

/-- Any two elevators under `balancedPassengerAllocation` differ in passenger load by at most
`1`. -/
theorem balancedPassengerAllocation_diff_le_one (A m : ℕ) (i j : Fin m) :
    balancedPassengerAllocation A m i ≤ balancedPassengerAllocation A m j + 1 := by
  rw [balancedPassengerAllocation_def, balancedPassengerAllocation_def]
  split_ifs <;> omega

/-- When `A ≤ m * n`, every elevator under `balancedPassengerAllocation` receives at most `n`
passengers (respecting the per-elevator capacity limit). -/
theorem balancedPassengerAllocation_le_capacity_of_le_mul {A m n : ℕ}
    (hcap : A ≤ m * n) (i : Fin m) :
    balancedPassengerAllocation A m i ≤ n := by
  rw [balancedPassengerAllocation_def]
  split_ifs with hlt
  · have hdiv : A / m < n := by
      by_contra hge
      push Not at hge
      have h1 : m * n ≤ m * (A / m) := Nat.mul_le_mul_left m hge
      have h2 : m * (A / m) + A % m = A := Nat.div_add_mod A m
      omega
    omega
  · exact Nat.div_le_of_le_mul (by linarith [mul_comm m n])

/-- Feasibility characterization: there exists a passenger allocation across `m` elevators
respecting per-elevator capacity `n` if and only if `A ≤ m * n` (for `0 < m`). -/
theorem exists_allocation_le_capacity_iff (A : ℕ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (∃ alloc : Fin m → ℕ, (∑ i, alloc i = A) ∧ ∀ i, alloc i ≤ n) ↔ A ≤ m * n := by
  constructor
  · rintro ⟨alloc, hsum, hle⟩
    calc
      A = ∑ i : Fin m, alloc i := hsum.symm
      _ ≤ ∑ _ : Fin m, n := Finset.sum_le_sum fun i _ ↦ hle i
      _ = m * n := by simp
  · intro hcap
    exact ⟨balancedPassengerAllocation A m, sum_balancedPassengerAllocation A hm,
      balancedPassengerAllocation_le_capacity_of_le_mul hcap⟩

/-- Exact equal-allocation characterization: for `0 < m`, there exists an equal passenger
allocation `alloc : Fin m → ℕ` summing to `A` with `alloc i ≤ n` for all `i` if and only if
`m ∣ A` and `A ≤ m * n`. -/
theorem exists_equal_allocation_iff (A : ℕ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (∃ alloc : Fin m → ℕ, (∑ i, alloc i = A) ∧ (∀ i, alloc i ≤ n) ∧ (∀ i j, alloc i = alloc j)) ↔
      (m ∣ A ∧ A ≤ m * n) := by
  constructor
  · rintro ⟨alloc, hsum, hle, heq⟩
    let i0 : Fin m := ⟨0, hm⟩
    have hsum_eq : ∑ i : Fin m, alloc i = m * alloc i0 := by
      calc
        ∑ i : Fin m, alloc i = ∑ _ : Fin m, alloc i0 :=
          Finset.sum_congr rfl fun i _ ↦ heq i i0
        _ = m * alloc i0 := by simp
    refine ⟨⟨alloc i0, by linarith⟩, ?_⟩
    calc
      A = m * alloc i0 := by linarith
      _ ≤ m * n := Nat.mul_le_mul_left m (hle i0)
  · rintro ⟨hdvd, hcap⟩
    refine ⟨balancedPassengerAllocation A m, sum_balancedPassengerAllocation A hm,
      balancedPassengerAllocation_le_capacity_of_le_mul hcap, fun i j ↦ ?_⟩
    have hmod : A % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
    simp [balancedPassengerAllocation_def, hmod]

/-- Exact equal distribution (`Theorem 7.1`): when `m ∣ A` and `A ≤ m * n`, every elevator
receives the exact equal load `A / m ≤ n` with `m * (A / m) = A`. -/
theorem equalPassengerAllocation_of_dvd {A m n : ℕ} (hdvd : m ∣ A)
    (hcap : A ≤ m * n) (i : Fin m) :
    balancedPassengerAllocation A m i = A / m ∧
      balancedPassengerAllocation A m i ≤ n ∧
      m * balancedPassengerAllocation A m i = A := by
  have hmod : A % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have heq : balancedPassengerAllocation A m i = A / m := by
    simp [balancedPassengerAllocation_def, hmod]
  refine ⟨heq, heq ▸ Nat.div_le_of_le_mul (by linarith [mul_comm m n]), ?_⟩
  rw [heq]
  exact Nat.mul_div_cancel' hdvd

/-- **Exact Equal Multi-Dumbwaiter Reduction (`Theorem 7.1`)**: when `sys.numElevators ∣ A` and
`A ≤ sys.totalCapacity`, `A` passengers divide equally into `sys.numElevators` loads
`alloc i = A / sys.numElevators ≤ sys.elevatorCapacity`, inducing `m` independent
`DumbwaiterSystem` subsystems. -/
theorem multiDumbwaiter_equal_reduces_to_dumbwaiters {Floor : Type*}
    (sys : MultiDumbwaiterSystem Floor) (initialFloor : Fin sys.numElevators → Floor)
    {A : ℕ} (hdvd : sys.numElevators ∣ A) (hcap : A ≤ sys.totalCapacity) :
    ∃ (alloc : Fin sys.numElevators → ℕ)
      (subsystems : Fin sys.numElevators → DumbwaiterSystem Floor),
      (∑ i, alloc i = A) ∧
      (∀ i, alloc i = A / sys.numElevators) ∧
      (∀ i, alloc i ≤ sys.elevatorCapacity) ∧
      (∀ i, (subsystems i).numElevators = 1 ∧ (subsystems i).capacity = ⊤ ∧
        (subsystems i).numAlternativeTransports = 0) := by
  rw [MultiDumbwaiterSystem.totalCapacity_def] at hcap
  refine ⟨balancedPassengerAllocation A sys.numElevators,
    fun i ↦ { initialFloor := initialFloor i,
              numAlternativeTransports := sys.numAlternativeTransports,
              sole_transport := sys.sole_transport },
    sum_balancedPassengerAllocation A sys.numElevators_pos,
    fun i ↦ (equalPassengerAllocation_of_dvd hdvd hcap i).1,
    fun i ↦ (equalPassengerAllocation_of_dvd hdvd hcap i).2.1,
    fun _ ↦ ⟨rfl, rfl, sys.sole_transport⟩⟩

/-- **Balanced Multi-Dumbwaiter Reduction Theorem**: for any `A ≤ sys.totalCapacity`, balanced
allocation partitions the `A` passengers into `m` within-capacity groups
(`alloc i ≤ sys.elevatorCapacity`) differing by at most `1`, inducing `m` independent
single-elevator `DumbwaiterSystem` instances. -/
theorem multiDumbwaiter_reduces_to_dumbwaiters {Floor : Type*}
    (sys : MultiDumbwaiterSystem Floor) (initialFloor : Fin sys.numElevators → Floor)
    {A : ℕ} (hcap : A ≤ sys.totalCapacity) :
    ∃ (alloc : Fin sys.numElevators → ℕ)
      (subsystems : Fin sys.numElevators → DumbwaiterSystem Floor),
      (∑ i, alloc i = A) ∧
      (∀ i, alloc i ≤ sys.elevatorCapacity) ∧
      (∀ i j, alloc i ≤ alloc j + 1) ∧
      (∀ i, (subsystems i).numElevators = 1 ∧ (subsystems i).capacity = ⊤ ∧
        (subsystems i).numAlternativeTransports = 0) := by
  rw [MultiDumbwaiterSystem.totalCapacity_def] at hcap
  refine ⟨balancedPassengerAllocation A sys.numElevators,
    fun i ↦ { initialFloor := initialFloor i,
              numAlternativeTransports := sys.numAlternativeTransports,
              sole_transport := sys.sole_transport },
    sum_balancedPassengerAllocation A sys.numElevators_pos,
    balancedPassengerAllocation_le_capacity_of_le_mul hcap,
    balancedPassengerAllocation_diff_le_one A sys.numElevators,
    fun _ ↦ ⟨rfl, rfl, sys.sole_transport⟩⟩

/-- Non-vacuity witness for an overpopulated multi-dumbwaiter system (`m = 2`, `n = 4`, `A = 6`):
`n < A`, `A ≤ sys.totalCapacity`, and `m ∣ A`, yielding equal loads of `3 ≤ 4` passengers per
elevator. -/
theorem exists_multiDumbwaiterSystem_overpopulated :
    ∃ (sys : MultiDumbwaiterSystem ℝ) (A : ℕ),
      sys.elevatorCapacity < A ∧ A ≤ sys.totalCapacity ∧ sys.numElevators ∣ A ∧
      ∀ i : Fin sys.numElevators, balancedPassengerAllocation A sys.numElevators i = 3 := by
  refine ⟨{ numElevators := 2, numElevators_pos := by decide, elevatorCapacity := 4 },
    6, by decide, ?_, by decide, fun i ↦ ?_⟩
  · rw [MultiDumbwaiterSystem.totalCapacity_def]
    decide
  · simp only [balancedPassengerAllocation_def]
    fin_cases i <;> decide

/-- Counterexample for exact equal integer distribution without divisibility
(Section 7, `main.tex:394-398`): `A = 5` passengers cannot be divided equally into `m = 2`
elevators of capacity `n = 3` (`¬ ∃ k : ℕ, 2 * k = 5` and no equal allocation exists), whereas
`balancedPassengerAllocation 5 2` assigns `![3, 2]`. -/
theorem not_exists_equal_allocation_five_two :
    (¬ ∃ k : ℕ, 2 * k = 5) ∧
      (¬ ∃ alloc : Fin 2 → ℕ,
        (∑ i, alloc i = 5) ∧ (∀ i, alloc i ≤ 3) ∧ (∀ i j, alloc i = alloc j)) ∧
      balancedPassengerAllocation 5 2 0 = 3 ∧
      balancedPassengerAllocation 5 2 1 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    omega
  · rw [(exists_equal_allocation_iff 5 (by decide) 3).not]
    decide
  · simp [balancedPassengerAllocation_def]
  · simp [balancedPassengerAllocation_def]

end MultiDumbwaiter

end Papers.arxiv_2209_12401
