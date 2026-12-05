module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Themis Gouleakis, Konstantinos Lakis,
   Golnoosh Shahkarami, "Learning-Augmented Algorithms for Online TSP on the Line",
   arXiv:2206.00655, https://arxiv.org/abs/2206.00655. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2206_00655.OptTheory

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generic Causal Event-Driven Plan Executor

This module provides a reusable event-driven trajectory builder `runPlanTraj` for online TSP
algorithms defined via per-release-time move plans (`FARFIRST`, `NEARFIRST`, `PIVOT`, and
known-`n` algorithms).

## Main definitions

* `StepPlanner`: a causal move-plan specification returning a finite list of unit-speed target
  positions given `(t, pos, O_rel, unrel, reqPos)`.
* `execTargetsPos`, `execTargetsClipped`, `execTargetsFull`: canonical unit-speed evaluation
  and waypoint generation for target lists.
* `runPlanWaypoints`, `runPlanTraj`: builds the `Waypoints` and `Trajectory` of a `StepPlanner`
  on an instance `Q`.

## Main results

* `runPlanTraj_causal`: any `StepPlanner` automatically induces a causal online trajectory.
* `runPlanWaypoints_induction`: step-by-step invariant induction across all release times,
  yielding the final state at `lastRel Q`, exact finish time/position, and serving guarantees.
-/

namespace Papers.arxiv_2206_00655

public section

/-- A causal step planner for instances of size `n`: given current time `t`, position `x`,
released unserved indices `O`, strictly unreleased indices `U`, and the position map `reqPos`,
returns a list of target positions to visit consecutively at unit speed. -/
public structure StepPlanner (n : ℕ) where
  /-- Move-plan target list. -/
  targets : ℝ → ℝ → Finset (Fin (n + 1)) → Finset (Fin (n + 1)) → (Fin (n + 1) → ℝ) → List ℝ
  /-- Causality: depends on `reqPos` only on released unserved indices `O`. -/
  local_pos : ∀ t x O U f₁ f₂, (∀ i ∈ O, f₁ i = f₂ i) →
    targets t x O U f₁ = targets t x O U f₂

/-! ### Target-list execution primitives -/

/-- Canonical unit-speed position at time `u ≥ t` when executing target list `ys` from `(t, x)`
and holding at the last target upon completion. -/
@[expose] public noncomputable def execTargetsPos (t x : ℝ) : List ℝ → ℝ → ℝ
  | [], _ => x
  | y :: ys, u =>
    if u ≤ t + |y - x| then
      if x ≤ y then x + (u - t) else x - (u - t)
    else
      execTargetsPos (t + |y - x|) y ys u

/-- Execute unit-speed moves from `(t, x)` through `ys`, clipped at time `tMax` (`t ≤ tMax`),
holding constant if `ys` finishes before `tMax`. -/
@[expose] public noncomputable def execTargetsClipped (t x tMax : ℝ) : List ℝ → List (ℝ × ℝ)
  | [] => [(tMax, x)]
  | y :: ys =>
    if t + |y - x| ≤ tMax then
      (t + |y - x|, y) :: execTargetsClipped (t + |y - x|) y tMax ys
    else
      [(tMax, if x ≤ y then x + (tMax - t) else x - (tMax - t))]

/-- Execute unit-speed moves from `(t, x)` through `ys` to completion. -/
@[expose] public noncomputable def execTargetsFull (t x : ℝ) : List ℝ → List (ℝ × ℝ)
  | [] => []
  | y :: ys =>
    (t + |y - x|, y) :: execTargetsFull (t + |y - x|) y ys

/-- Total travel time of a target list starting from `x`. -/
@[expose] public noncomputable def targetsLength (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | y :: ys => |y - x| + targetsLength y ys

/-- Whether `y` lies on some segment of a non-empty waypoint list. -/
@[expose] public def hitsSegList (y : ℝ) : List (ℝ × ℝ) → Prop
  | [] => False
  | [a] => y = a.2
  | a :: b :: rest => (min a.2 b.2 ≤ y ∧ y ≤ max a.2 b.2) ∨ hitsSegList y (b :: rest)

public theorem execTargetsPos_nil (t x u : ℝ) : execTargetsPos t x [] u = x := rfl

public theorem execTargetsPos_cons (t x y : ℝ) (ys : List ℝ) (u : ℝ) :
    execTargetsPos t x (y :: ys) u =
      if u ≤ t + |y - x| then
        if x ≤ y then x + (u - t) else x - (u - t)
      else
        execTargetsPos (t + |y - x|) y ys u := rfl

public theorem execTargetsClipped_nil (t x tMax : ℝ) :
    execTargetsClipped t x tMax [] = [(tMax, x)] := rfl

public theorem execTargetsClipped_cons (t x tMax y : ℝ) (ys : List ℝ) :
    execTargetsClipped t x tMax (y :: ys) =
      if t + |y - x| ≤ tMax then
        (t + |y - x|, y) :: execTargetsClipped (t + |y - x|) y tMax ys
      else
        [(tMax, if x ≤ y then x + (tMax - t) else x - (tMax - t))] := rfl

public theorem execTargetsFull_nil (t x : ℝ) : execTargetsFull t x [] = [] := rfl

public theorem execTargetsFull_cons (t x y : ℝ) (ys : List ℝ) :
    execTargetsFull t x (y :: ys) =
      (t + |y - x|, y) :: execTargetsFull (t + |y - x|) y ys := rfl

public theorem targetsLength_nil (x : ℝ) : targetsLength x [] = 0 := rfl

public theorem targetsLength_cons (x y : ℝ) (ys : List ℝ) :
    targetsLength x (y :: ys) = |y - x| + targetsLength y ys := rfl

public theorem hitsSegList_nil (y : ℝ) : hitsSegList y [] = False := rfl

public theorem hitsSegList_singleton (y : ℝ) (a : ℝ × ℝ) : hitsSegList y [a] = (y = a.2) := rfl

public theorem hitsSegList_cons (y : ℝ) (a b : ℝ × ℝ) (rest : List (ℝ × ℝ)) :
    hitsSegList y (a :: b :: rest) =
      ((min a.2 b.2 ≤ y ∧ y ≤ max a.2 b.2) ∨ hitsSegList y (b :: rest)) := rfl

public theorem execTargetsClipped_nonempty (t x tMax : ℝ) (ys : List ℝ) :
    execTargetsClipped t x tMax ys ≠ [] := by
  cases ys with
  | nil => simp [execTargetsClipped]
  | cons y ys' =>
    by_cases h : t + |y - x| ≤ tMax <;> simp [execTargetsClipped, h]

private theorem execTargetsClipped_chain (t x tMax : ℝ) (ys : List ℝ) (hle : t ≤ tMax) :
    ((t, x) :: execTargetsClipped t x tMax ys).IsChain
      (fun a b => a.1 ≤ b.1 ∧ |b.2 - a.2| ≤ b.1 - a.1) := by
  induction ys generalizing t x with
  | nil =>
    simp only [execTargetsClipped]
    exact List.IsChain.cons_cons ⟨hle, by simp [hle]⟩ (List.IsChain.singleton _)
  | cons y ys' ih =>
    by_cases h1 : t + |y - x| ≤ tMax
    · simp only [execTargetsClipped, h1, ↓reduceIte]
      have hstep : t ≤ t + |y - x| ∧ |y - x| ≤ (t + |y - x|) - t :=
        ⟨by linarith [abs_nonneg (y - x)], by linarith⟩
      exact List.IsChain.cons_cons hstep (ih (t + |y - x|) y h1)
    · simp only [execTargetsClipped, h1, ↓reduceIte]
      have hdiff : |(if x ≤ y then x + (tMax - t) else x - (tMax - t)) - x| = tMax - t := by
        split_ifs
        · rw [add_sub_cancel_left, abs_of_nonneg (sub_nonneg.mpr hle)]
        · rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact List.IsChain.cons_cons ⟨hle, le_of_eq hdiff⟩ (List.IsChain.singleton _)

public theorem execTargetsClipped_last_time (t x tMax : ℝ) (ys : List ℝ) :
    ((execTargetsClipped t x tMax ys).getLast (execTargetsClipped_nonempty t x tMax ys)).1 =
      tMax := by
  induction ys generalizing t x with
  | nil => rfl
  | cons y ys' ih =>
    by_cases h1 : t + |y - x| ≤ tMax
    · have heq : execTargetsClipped t x tMax (y :: ys') =
          (t + |y - x|, y) :: execTargetsClipped (t + |y - x|) y tMax ys' := by
        simp [execTargetsClipped, h1]
      simp only [heq, List.getLast_cons (execTargetsClipped_nonempty _ _ _ _)]
      exact ih (t + |y - x|) y
    · have heq : execTargetsClipped t x tMax (y :: ys') =
          [(tMax, if x ≤ y then x + (tMax - t) else x - (tMax - t))] := by
        simp [execTargetsClipped, h1]
      simp only [heq, List.getLast_singleton]

public theorem execTargetsPos_self (t x : ℝ) (ys : List ℝ) :
    execTargetsPos t x ys t = x := by
  cases ys with
  | nil => rfl
  | cons y ys' =>
    have hle : t ≤ t + |y - x| := by linarith [abs_nonneg (y - x)]
    simp [execTargetsPos, hle]

public theorem execTargetsClipped_last_pos (t x tMax : ℝ) (ys : List ℝ) (hle : t ≤ tMax) :
    ((execTargetsClipped t x tMax ys).getLast (execTargetsClipped_nonempty t x tMax ys)).2 =
      execTargetsPos t x ys tMax := by
  induction ys generalizing t x with
  | nil => rfl
  | cons y ys' ih =>
    by_cases h1 : t + |y - x| ≤ tMax
    · have heq : execTargetsClipped t x tMax (y :: ys') =
          (t + |y - x|, y) :: execTargetsClipped (t + |y - x|) y tMax ys' := by
        simp [execTargetsClipped, h1]
      simp only [heq, List.getLast_cons (execTargetsClipped_nonempty _ _ _ _)]
      rw [ih (t + |y - x|) y h1]
      by_cases h2 : tMax ≤ t + |y - x|
      · have hteq : tMax = t + |y - x| := le_antisymm h2 h1
        rw [hteq, execTargetsPos_self]
        simp only [execTargetsPos, le_refl, ↓reduceIte, add_sub_cancel_left]
        by_cases hxy : x ≤ y
        · simp only [hxy, ↓reduceIte, abs_of_nonneg (sub_nonneg.mpr hxy)]; ring
        · simp only [hxy, ↓reduceIte, abs_of_neg (sub_neg.mpr (lt_of_not_ge hxy))]; ring
      · conv_rhs => unfold execTargetsPos
        simp only [h2, ↓reduceIte]
    · have heq : execTargetsClipped t x tMax (y :: ys') =
          [(tMax, if x ≤ y then x + (tMax - t) else x - (tMax - t))] := by
        simp [execTargetsClipped, h1]
      have h2 : tMax ≤ t + |y - x| := le_of_lt (lt_of_not_ge h1)
      simp only [heq, List.getLast_singleton, execTargetsPos, h2, ↓reduceIte]

private theorem execTargetsFull_chain (t x : ℝ) (ys : List ℝ) :
    ((t, x) :: execTargetsFull t x ys).IsChain
      (fun a b => a.1 ≤ b.1 ∧ |b.2 - a.2| ≤ b.1 - a.1) := by
  induction ys generalizing t x with
  | nil => exact List.IsChain.singleton _
  | cons y ys' ih =>
    simp only [execTargetsFull]
    have hstep : t ≤ t + |y - x| ∧ |y - x| ≤ (t + |y - x|) - t :=
      ⟨by linarith [abs_nonneg (y - x)], by linarith⟩
    exact List.IsChain.cons_cons hstep (ih (t + |y - x|) y)

public theorem execTargetsFull_last_time (t x : ℝ) (ys : List ℝ) :
    (((t, x) :: execTargetsFull t x ys).getLast (List.cons_ne_nil _ _)).1 =
      t + targetsLength x ys := by
  induction ys generalizing t x with
  | nil => simp [execTargetsFull, targetsLength]
  | cons y ys' ih =>
    simp only [execTargetsFull, targetsLength]
    have hne : (t + |y - x|, y) :: execTargetsFull (t + |y - x|) y ys' ≠ [] :=
      List.cons_ne_nil _ _
    rw [List.getLast_cons hne, ih (t + |y - x|) y]
    ring

public theorem execTargetsFull_last_pos (t x : ℝ) (ys : List ℝ) :
    (((t, x) :: execTargetsFull t x ys).getLast (List.cons_ne_nil _ _)).2 =
      ys.getLastD x := by
  induction ys generalizing t x with
  | nil => simp [execTargetsFull]
  | cons y ys' ih =>
    simp only [execTargetsFull]
    have hne : (t + |y - x|, y) :: execTargetsFull (t + |y - x|) y ys' ≠ [] :=
      List.cons_ne_nil _ _
    rw [List.getLast_cons hne, ih (t + |y - x|) y]
    cases ys' with
    | nil => rfl
    | cons z zs => rfl

private theorem linInterp_unit_speed_of_mem {t x y u : ℝ} (hu1 : t ≤ u) (hu2 : u ≤ t + |y - x|) :
    linInterp t x (t + |y - x|) y u = if x ≤ y then x + (u - t) else x - (u - t) := by
  rw [linInterp_eq_ite]
  by_cases heq : t = t + |y - x|
  · have h0 : |y - x| = 0 := by linarith
    have hxy : y = x := sub_eq_zero.mp (abs_eq_zero.mp h0)
    have hut : u = t := le_antisymm (by linarith) hu1
    subst hxy; subst hut
    simp
  · have hdpos : 0 < |y - x| := lt_of_le_of_ne (abs_nonneg _) (fun h => heq (by linarith))
    have hdiff : t + |y - x| - t = |y - x| := add_sub_cancel_left t |y - x|
    simp only [heq, ↓reduceIte, hdiff]
    by_cases hxy : x ≤ y
    · simp only [hxy, ↓reduceIte]
      rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      have hne : y - x ≠ 0 := by
        intro h; rw [h, abs_zero] at hdpos; exact lt_irrefl 0 hdpos
      field_simp [hne]
    · simp only [hxy, ↓reduceIte]
      have hlt : y < x := lt_of_not_ge hxy
      rw [abs_of_neg (sub_neg.mpr hlt)]
      have hne : x - y ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      have hneg : -(y - x) = x - y := by ring
      rw [hneg]
      field_simp [hne]
      ring

private theorem linInterp_clipped_unit_speed {t x y tMax u : ℝ}
    (hle : t ≤ tMax) (hu1 : t ≤ u) (hu2 : u ≤ tMax) :
    linInterp t x tMax (if x ≤ y then x + (tMax - t) else x - (tMax - t)) u =
      if x ≤ y then x + (u - t) else x - (u - t) := by
  rw [linInterp_eq_ite]
  by_cases heq : t = tMax
  · have hut : u = t := le_antisymm (by linarith) hu1
    subst heq; subst hut
    simp
  · have hne : tMax - t ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    simp only [heq, ↓reduceIte]
    split_ifs
    · rw [add_sub_cancel_left]; field_simp [hne]
    · rw [sub_sub_cancel_left]; field_simp [hne]; ring

/-- On any clipped execution block in `W.pts`, `W.toTrajectory.pos u` equals `execTargetsPos`. -/
public theorem Waypoints.pos_of_execTargetsClipped (W : Waypoints)
    (p₁ p₂ : List (ℝ × ℝ)) {t x tMax : ℝ} {ys : List ℝ}
    (heq : W.pts = p₁ ++ (t, x) :: execTargetsClipped t x tMax ys ++ p₂)
    {u : ℝ} (hu1 : t ≤ u) (hu2 : u ≤ tMax) :
    W.toTrajectory.pos u = execTargetsPos t x ys u := by
  induction ys generalizing p₁ t x with
  | nil =>
    simp only [execTargetsClipped, execTargetsPos] at heq ⊢
    have hadj := W.pos_of_adj p₁ p₂ (by simpa using heq) hu1 hu2
    rw [hadj, linInterp_self]
  | cons y ys' ih =>
    by_cases h1 : t + |y - x| ≤ tMax
    · have hclip : execTargetsClipped t x tMax (y :: ys') =
          (t + |y - x|, y) :: execTargetsClipped (t + |y - x|) y tMax ys' := by
        simp [execTargetsClipped, h1]
      rw [hclip] at heq
      unfold execTargetsPos
      by_cases hu_mid : u ≤ t + |y - x|
      · simp only [hu_mid, ↓reduceIte]
        have hadj := W.pos_of_adj p₁
          (execTargetsClipped (t + |y - x|) y tMax ys' ++ p₂)
          (by simpa [List.append_assoc] using heq) hu1 hu_mid
        rw [hadj, linInterp_unit_speed_of_mem hu1 hu_mid]
      · simp only [hu_mid, ↓reduceIte]
        exact ih (p₁ ++ [(t, x)]) (by simpa [List.append_assoc] using heq)
          (le_of_not_ge hu_mid)
    · have hlt : tMax < t + |y - x| := lt_of_not_ge h1
      have hclip : execTargetsClipped t x tMax (y :: ys') =
          [(tMax, if x ≤ y then x + (tMax - t) else x - (tMax - t))] := by
        simp [execTargetsClipped, h1]
      rw [hclip] at heq
      have hu_mid : u ≤ t + |y - x| := hu2.trans (le_of_lt hlt)
      simp only [execTargetsPos, hu_mid, ↓reduceIte]
      have hadj := W.pos_of_adj p₁ p₂ (by simpa [List.append_assoc] using heq) hu1 hu2
      rw [hadj, linInterp_clipped_unit_speed (hu1.trans hu2) hu1 hu2]

/-- On a trailing full execution block in `W.pts`, `W.toTrajectory.pos u` equals
`execTargetsPos`. -/
public theorem Waypoints.pos_of_execTargetsFull (W : Waypoints)
    (p₁ : List (ℝ × ℝ)) {t x : ℝ} {ys : List ℝ}
    (heq : W.pts = p₁ ++ (t, x) :: execTargetsFull t x ys)
    {u : ℝ} (hu1 : t ≤ u) :
    W.toTrajectory.pos u = execTargetsPos t x ys u := by
  induction ys generalizing p₁ t x with
  | nil =>
    simp only [execTargetsFull, execTargetsPos] at heq ⊢
    have hlast : W.pts.getLast W.nonempty = (t, x) := by
      have hne' : p₁ ++ [(t, x)] ≠ [] := by simp
      have h1 : W.pts.getLast W.nonempty = (p₁ ++ [(t, x)]).getLast hne' := by
        simp [heq]
      rw [h1, List.getLast_append_singleton]
    have hpos := W.pos_of_last_le (t := u) (by rw [hlast]; exact hu1)
    rwa [hlast] at hpos
  | cons y ys' ih =>
    simp only [execTargetsFull] at heq
    unfold execTargetsPos
    by_cases hu_mid : u ≤ t + |y - x|
    · simp only [hu_mid, ↓reduceIte]
      have hadj := W.pos_of_adj p₁ (execTargetsFull (t + |y - x|) y ys')
        (by simpa [List.append_assoc] using heq) hu1 hu_mid
      rw [hadj, linInterp_unit_speed_of_mem hu1 hu_mid]
    · simp only [hu_mid, ↓reduceIte]
      exact ih (p₁ ++ [(t, x)]) (by simpa [List.append_assoc] using heq) (le_of_not_ge hu_mid)

/-! ### Sorted release-time schedule and event stepper -/

/-- Sorted list of distinct release times of `Q` (always starting with `0`). -/
@[expose] public noncomputable def releaseTimes {n : ℕ} (Q : Instance n) : List ℝ :=
  (Finset.univ.image (fun i => (Q.req i).rel)).sort (· ≤ ·)

public theorem zero_mem_releaseTimes {n : ℕ} (Q : Instance n) : (0 : ℝ) ∈ releaseTimes Q := by
  unfold releaseTimes
  rw [Finset.mem_sort]
  exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by rw [Q.req_zero]; rfl⟩

public theorem releaseTimes_nonempty {n : ℕ} (Q : Instance n) : releaseTimes Q ≠ [] := by
  intro h
  have := zero_mem_releaseTimes Q
  simp [h] at this

public theorem releaseTimes_head {n : ℕ} (Q : Instance n) :
    (releaseTimes Q).head (releaseTimes_nonempty Q) = 0 := by
  have hsorted : (releaseTimes Q).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hmem0 := zero_mem_releaseTimes Q
  have hhead_mem : (releaseTimes Q).head (releaseTimes_nonempty Q) ∈ releaseTimes Q :=
    List.head_mem (releaseTimes_nonempty Q)
  have hge0 : 0 ≤ (releaseTimes Q).head (releaseTimes_nonempty Q) := by
    have hmem' : (releaseTimes Q).head (releaseTimes_nonempty Q) ∈
        (Finset.univ.image (fun i => (Q.req i).rel)).sort (· ≤ ·) := hhead_mem
    rw [Finset.mem_sort, Finset.mem_image] at hmem'
    rcases hmem' with ⟨i, _, hi⟩
    rw [← hi]
    exact (Q.req i).rel_nonneg
  have hle0 : (releaseTimes Q).head (releaseTimes_nonempty Q) ≤ 0 := by
    have haux : ∀ (l : List ℝ) (hne : l ≠ []), l.Pairwise (· ≤ ·) → (0 : ℝ) ∈ l →
        l.head hne ≤ 0 := by
      intro l hne hp h0
      cases l with
      | nil => exact absurd rfl hne
      | cons a as =>
        simp only [List.head_cons]
        rcases List.mem_cons.mp h0 with rfl | hmem_as
        · exact le_rfl
        · exact (List.pairwise_cons.mp hp).1 0 hmem_as
    exact haux (releaseTimes Q) (releaseTimes_nonempty Q) hsorted hmem0
  exact le_antisymm hle0 hge0

public theorem releaseTimes_pairwise_lt {n : ℕ} (Q : Instance n) :
    (releaseTimes Q).Pairwise (· < ·) := by
  have hsorted : (releaseTimes Q).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnodup : (releaseTimes Q).Nodup := Finset.sort_nodup _ _
  exact List.Pairwise.imp₂ (fun _ _ hle hne => lt_of_le_of_ne hle hne) hsorted hnodup

public theorem releaseTimes_chain_lt {n : ℕ} (Q : Instance n) :
    (releaseTimes Q).IsChain (· < ·) :=
  (releaseTimes_pairwise_lt Q).isChain

public theorem mem_releaseTimes_iff {n : ℕ} (Q : Instance n) (t : ℝ) :
    t ∈ releaseTimes Q ↔ ∃ i : Fin (n + 1), (Q.req i).rel = t := by
  unfold releaseTimes
  rw [Finset.mem_sort, Finset.mem_image]
  simp

/-- Mark requests released at `≤ t` whose position is hit by the segment list `segs`. -/
@[expose] public noncomputable def updateServed {n : ℕ} (Q : Instance n) (t : ℝ)
    (S : Finset (Fin (n + 1))) (segs : List (ℝ × ℝ)) : Finset (Fin (n + 1)) := by
  classical
  exact S ∪ Finset.univ.filter (fun i => (Q.req i).rel ≤ t ∧ hitsSegList (Q.req i).pos segs)

/-- Indices of requests released at `≤ t` not yet in `S`. -/
@[expose] public noncomputable def relUnservIdx {n : ℕ} (Q : Instance n) (t : ℝ)
    (S : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun i => (Q.req i).rel ≤ t ∧ i ∉ S)

/-- Indices of requests strictly unreleased at time `t` (`t < rel`). -/
@[expose] public noncomputable def unrelIdx {n : ℕ} (Q : Instance n) (t : ℝ) :
    Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun i => t < (Q.req i).rel)

public theorem mem_relUnservIdx {n : ℕ} (Q : Instance n) (t : ℝ)
    (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    i ∈ relUnservIdx Q t S ↔ (Q.req i).rel ≤ t ∧ i ∉ S := by
  classical
  unfold relUnservIdx
  simp

public theorem mem_unrelIdx {n : ℕ} (Q : Instance n) (t : ℝ) (i : Fin (n + 1)) :
    i ∈ unrelIdx Q t ↔ t < (Q.req i).rel := by
  classical
  unfold unrelIdx
  simp

public theorem mem_updateServed {n : ℕ} (Q : Instance n) (t : ℝ)
    (S : Finset (Fin (n + 1))) (segs : List (ℝ × ℝ)) (i : Fin (n + 1)) :
    i ∈ updateServed Q t S segs ↔
      i ∈ S ∨ ((Q.req i).rel ≤ t ∧ hitsSegList (Q.req i).pos segs) := by
  classical
  unfold updateServed
  simp

private noncomputable def runPlanGo {n : ℕ} (Q : Instance n) (P : StepPlanner n)
    (t x : ℝ) (S : Finset (Fin (n + 1))) : List ℝ → List (ℝ × ℝ)
  | [] =>
    let S' := updateServed Q t S [(t, x)]
    let O := relUnservIdx Q t S'
    let U := unrelIdx Q t
    execTargetsFull t x (P.targets t x O U (fun i => (Q.req i).pos))
  | tNext :: rest =>
    let S' := updateServed Q t S [(t, x)]
    let O := relUnservIdx Q t S'
    let U := unrelIdx Q t
    let ys := P.targets t x O U (fun i => (Q.req i).pos)
    let seg := execTargetsClipped t x tNext ys
    let xNext := (seg.getLast (execTargetsClipped_nonempty t x tNext ys)).2
    let SNext := updateServed Q t S' ((t, x) :: seg)
    seg ++ runPlanGo Q P tNext xNext SNext rest

private theorem chain_append_joined {R : (ℝ × ℝ) → (ℝ × ℝ) → Prop} :
    ∀ (l₁ : List (ℝ × ℝ)) (hne : l₁ ≠ []) (l₂ : List (ℝ × ℝ)),
      l₁.IsChain R →
      ((l₁.getLast hne) :: l₂).IsChain R →
      (l₁ ++ l₂).IsChain R
  | [], hne, _, _, _ => absurd rfl hne
  | [a], _, l₂, _, hc2 => by
    simp only [List.getLast_singleton] at hc2
    simpa using hc2
  | a :: b :: bs, _, l₂, hc1, hc2 => by
    have hne_b : b :: bs ≠ [] := List.cons_ne_nil _ _
    rw [List.getLast_cons hne_b] at hc2
    cases hc1 with
    | cons_cons hab hrest =>
      exact List.IsChain.cons_cons hab (chain_append_joined (b :: bs) hne_b l₂ hrest hc2)

private theorem runPlanGo_chain {n : ℕ} (Q : Instance n) (P : StepPlanner n) :
    ∀ (ts : List ℝ) (t x : ℝ) (S : Finset (Fin (n + 1))),
      (t :: ts).IsChain (· < ·) →
      ((t, x) :: runPlanGo Q P t x S ts).IsChain
        (fun a b => a.1 ≤ b.1 ∧ |b.2 - a.2| ≤ b.1 - a.1)
  | [], t, x, S, _ => by
    simp only [runPlanGo]
    exact execTargetsFull_chain t x _
  | tNext :: rest, t, x, S, hlt => by
    have ht_lt : t < tNext := by
      cases hlt with | cons_cons h _ => exact h
    have hrest_lt : (tNext :: rest).IsChain (· < ·) := by
      cases hlt with | cons_cons _ h => exact h
    simp only [runPlanGo]
    classical
    set S' := updateServed Q t S [(t, x)]
    set ys := P.targets t x (relUnservIdx Q t S') (unrelIdx Q t) (fun i => (Q.req i).pos)
    set seg := execTargetsClipped t x tNext ys
    have hne : seg ≠ [] := execTargetsClipped_nonempty t x tNext ys
    have hseg_chain : ((t, x) :: seg).IsChain
        (fun a b => a.1 ≤ b.1 ∧ |b.2 - a.2| ≤ b.1 - a.1) :=
      execTargetsClipped_chain t x tNext ys (le_of_lt ht_lt)
    have hlast_t : (seg.getLast hne).1 = tNext := execTargetsClipped_last_time t x tNext ys
    set xNext := (seg.getLast hne).2
    have hpair : seg.getLast hne = (tNext, xNext) := Prod.ext hlast_t rfl
    have htail_chain := runPlanGo_chain Q P rest tNext xNext
      (updateServed Q t S' ((t, x) :: seg)) hrest_lt
    have hne' : ((t, x) :: seg) ≠ [] := List.cons_ne_nil _ _
    have hgl : ((t, x) :: seg).getLast hne' = (tNext, xNext) := by
      rw [List.getLast_cons hne, hpair]
    have h2 : (((t, x) :: seg).getLast hne' ::
        runPlanGo Q P tNext xNext (updateServed Q t S' ((t, x) :: seg)) rest).IsChain
        (fun a b => a.1 ≤ b.1 ∧ |b.2 - a.2| ≤ b.1 - a.1) := by
      rw [hgl]; exact htail_chain
    have hjoined := chain_append_joined ((t, x) :: seg) hne' _ hseg_chain h2
    simpa [List.cons_append] using hjoined

/-- Build the `Waypoints` of a `StepPlanner` on `Q`. -/
public noncomputable def runPlanWaypoints {n : ℕ} (Q : Instance n) (P : StepPlanner n) :
    Waypoints where
  pts := (0, 0) :: runPlanGo Q P 0 0 ∅ (releaseTimes Q).tail
  nonempty := List.cons_ne_nil _ _
  head_zero := rfl
  chain := by
    apply runPlanGo_chain Q P (releaseTimes Q).tail 0 0 ∅
    have hlt := releaseTimes_chain_lt Q
    cases h : releaseTimes Q with
    | nil => exact absurd h (releaseTimes_nonempty Q)
    | cons a as =>
      have ha : a = 0 := by
        have hh := releaseTimes_head Q
        simp only [h, List.head_cons] at hh
        exact hh
      subst ha
      simpa [h] using hlt

/-- Trajectory produced by `StepPlanner` `P` on `Q`. -/
public noncomputable def runPlanTraj {n : ℕ} (Q : Instance n) (P : StepPlanner n) : Trajectory :=
  (runPlanWaypoints Q P).toTrajectory

/-- `runPlanTraj` visits every waypoint in `(runPlanWaypoints Q P).pts`. -/
public theorem runPlanTraj_pos_of_mem {n : ℕ} (Q : Instance n) (P : StepPlanner n)
    {pt : ℝ × ℝ} (hp : pt ∈ (runPlanWaypoints Q P).pts) :
    (runPlanTraj Q P).pos pt.1 = pt.2 :=
  (runPlanWaypoints Q P).pos_of_mem hp

/-! ### Serving soundness and causal equivalence -/

private theorem adj_chain_le {a b : ℝ × ℝ} :
    ∀ (l₁ l₂ : List (ℝ × ℝ)),
      (l₁ ++ a :: b :: l₂).IsChain (fun u v => u.1 ≤ v.1 ∧ |v.2 - u.2| ≤ v.1 - u.1) →
      a.1 ≤ b.1
  | [], _, h => by cases h with | cons_cons hab _ => exact hab.1
  | _ :: xs, l₂, h => adj_chain_le xs l₂ (List.IsChain.tail h)

private theorem served_of_hitsSegList {W : Waypoints}
    (p₁ p₂ : List (ℝ × ℝ)) {segs : List (ℝ × ℝ)}
    (heq : W.pts = p₁ ++ segs ++ p₂)
    {q : Request} {tEnd : ℝ}
    (hge : ∀ p ∈ segs, q.rel ≤ p.1)
    (hle : ∀ p ∈ segs, p.1 ≤ tEnd)
    (hhit : hitsSegList q.pos segs) :
    q.ServedBy W.toTrajectory tEnd := by
  induction segs generalizing p₁ with
  | nil => exact False.elim hhit
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [hitsSegList] at hhit
      have hmem : a ∈ W.pts := by rw [heq]; simp
      exact ⟨a.1, hge a List.mem_cons_self, hle a List.mem_cons_self,
        (W.pos_of_mem hmem).trans hhit.symm⟩
    | cons b bs =>
      rcases hhit with hmid | htail
      · have ha_mem : a ∈ W.pts := by rw [heq]; simp
        have hb_mem : b ∈ W.pts := by rw [heq]; simp
        have hba : a.1 ≤ b.1 := by
          have hc : (p₁ ++ a :: b :: bs ++ p₂).IsChain
              (fun u v => u.1 ≤ v.1 ∧ |v.2 - u.2| ≤ v.1 - u.1) := by
            rw [← heq]; exact W.chain
          exact adj_chain_le p₁ (bs ++ p₂) (by simpa [List.append_assoc] using hc)
        have ha_rel : q.rel ≤ a.1 := hge a List.mem_cons_self
        have hb_end : b.1 ≤ tEnd := hle b (List.mem_cons_of_mem _ List.mem_cons_self)
        have hy : min (W.toTrajectory.pos a.1) (W.toTrajectory.pos b.1) ≤ q.pos ∧
            q.pos ≤ max (W.toTrajectory.pos a.1) (W.toTrajectory.pos b.1) := by
          rw [W.pos_of_mem ha_mem, W.pos_of_mem hb_mem]; exact hmid
        rcases W.toTrajectory.exists_pos_between (q.rel_nonneg.trans ha_rel) hba hy with
          ⟨s, ⟨hs1, hs2⟩, hspos⟩
        exact ⟨s, ha_rel.trans hs1, hs2.trans hb_end, hspos⟩
      · exact ih (p₁ ++ [a]) (by simpa [List.append_assoc] using heq)
          (fun p hp => hge p (List.mem_cons_of_mem _ hp))
          (fun p hp => hle p (List.mem_cons_of_mem _ hp)) htail

private theorem execTargetsClipped_times_mem (t x tMax : ℝ) (ys : List ℝ) (hle : t ≤ tMax) :
    ∀ p ∈ (t, x) :: execTargetsClipped t x tMax ys, t ≤ p.1 ∧ p.1 ≤ tMax := by
  induction ys generalizing t x with
  | nil =>
    intro p hp
    simp only [execTargetsClipped, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  | cons y ys' ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨le_rfl, hle⟩
    · by_cases h1 : t + |y - x| ≤ tMax
      · have hclip : execTargetsClipped t x tMax (y :: ys') =
            (t + |y - x|, y) :: execTargetsClipped (t + |y - x|) y tMax ys' := by
          simp [execTargetsClipped, h1]
        rw [hclip] at hp'
        rcases ih (t + |y - x|) y h1 p hp' with ⟨hge, hle'⟩
        exact ⟨by linarith [abs_nonneg (y - x)], hle'⟩
      · have hclip : execTargetsClipped t x tMax (y :: ys') =
            [(tMax, if x ≤ y then x + (tMax - t) else x - (tMax - t))] := by
          simp [execTargetsClipped, h1]
        rw [hclip, List.mem_singleton] at hp'
        rw [hp']
        exact ⟨hle, le_rfl⟩

private theorem execTargetsFull_times_mem (t x : ℝ) (ys : List ℝ) :
    ∀ p ∈ (t, x) :: execTargetsFull t x ys, t ≤ p.1 ∧ p.1 ≤ t + targetsLength x ys := by
  have hlen_nn : ∀ a (l : List ℝ), 0 ≤ targetsLength a l := by
    intro a l
    induction l generalizing a with
    | nil => simp [targetsLength]
    | cons u us ihu => simp only [targetsLength]; linarith [abs_nonneg (u - a), ihu u]
  induction ys generalizing t x with
  | nil =>
    intro p hp
    simp only [execTargetsFull, targetsLength, List.mem_singleton] at hp ⊢
    rw [hp]; exact ⟨le_rfl, by linarith⟩
  | cons y ys' ih =>
    intro p hp
    simp only [execTargetsFull, targetsLength] at hp ⊢
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨le_rfl, by linarith [abs_nonneg (y - x), hlen_nn y ys']⟩
    · rcases ih (t + |y - x|) y p hp' with ⟨hge, hle⟩
      exact ⟨by linarith [abs_nonneg (y - x)], by linarith⟩

/-! ### Causality theorem for `runPlanTraj` -/

private theorem list_eq_of_pairwise_lt_ext :
    ∀ (l₁ l₂ : List ℝ), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, _, hmem => by
    have := (hmem b).mpr List.mem_cons_self
    simp at this
  | a :: as, [], _, _, hmem => by
    have := (hmem a).mp List.mem_cons_self
    simp at this
  | a :: as, b :: bs, h1, h2, hmem => by
    have h1' := List.pairwise_cons.mp h1
    have h2' := List.pairwise_cons.mp h2
    have hab : a = b := by
      have ha_in : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
      have hb_in : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
      rcases List.mem_cons.mp ha_in with rfl | ha_bs
      · rfl
      · rcases List.mem_cons.mp hb_in with rfl | hb_as
        · rfl
        · exfalso; exact lt_irrefl a ((h1'.1 b hb_as).trans (h2'.1 a ha_bs))
    subst hab
    congr 1
    apply list_eq_of_pairwise_lt_ext as bs h1'.2 h2'.2
    intro x
    constructor
    · intro hx
      have hxa : a < x := h1'.1 x hx
      have hx_in : x ∈ a :: bs := (hmem x).mp (List.mem_cons_of_mem _ hx)
      rcases List.mem_cons.mp hx_in with rfl | h
      · exact absurd hxa (lt_irrefl _)
      · exact h
    · intro hx
      have hxa : a < x := h2'.1 x hx
      have hx_in : x ∈ a :: as := (hmem x).mpr (List.mem_cons_of_mem _ hx)
      rcases List.mem_cons.mp hx_in with rfl | h
      · exact absurd hxa (lt_irrefl _)
      · exact h

private theorem releaseTimes_agree_prefix {n : ℕ} {Q₁ Q₂ : Instance n} {tCut : ℝ}
    (hagree : ∀ i, ((Q₁.req i).rel ≤ tCut ∨ (Q₂.req i).rel ≤ tCut) → Q₁.req i = Q₂.req i) :
    (releaseTimes Q₁).filter (fun r => decide (r ≤ tCut)) =
      (releaseTimes Q₂).filter (fun r => decide (r ≤ tCut)) := by
  apply list_eq_of_pairwise_lt_ext
  · exact (releaseTimes_pairwise_lt Q₁).filter _
  · exact (releaseTimes_pairwise_lt Q₂).filter _
  · intro r
    simp only [List.mem_filter, decide_eq_true_eq, mem_releaseTimes_iff]
    constructor
    · rintro ⟨⟨i, hi⟩, hr⟩
      have heq := hagree i (Or.inl (hi.trans_le hr))
      exact ⟨⟨i, by rw [← heq, hi]⟩, hr⟩
    · rintro ⟨⟨i, hi⟩, hr⟩
      have heq := hagree i (Or.inr (hi.trans_le hr))
      exact ⟨⟨i, by rw [heq, hi]⟩, hr⟩

private theorem runPlanGo_causal_aux {n : ℕ} (Q₁ Q₂ : Instance n) (P : StepPlanner n)
    {tCut : ℝ}
    (hagree : ∀ i, ((Q₁.req i).rel ≤ tCut ∨ (Q₂.req i).rel ≤ tCut) → Q₁.req i = Q₂.req i)
    (W₁ W₂ : Waypoints) :
    ∀ (ts₁ ts₂ : List ℝ) (p₁ p₂ : List (ℝ × ℝ)) (t x : ℝ) (S : Finset (Fin (n + 1))),
      t ≤ tCut →
      ts₁.filter (fun r => decide (r ≤ tCut)) = ts₂.filter (fun r => decide (r ≤ tCut)) →
      (t :: ts₁).IsChain (· < ·) →
      (t :: ts₂).IsChain (· < ·) →
      W₁.pts = p₁ ++ (t, x) :: runPlanGo Q₁ P t x S ts₁ →
      W₂.pts = p₂ ++ (t, x) :: runPlanGo Q₂ P t x S ts₂ →
      W₁.toTrajectory.pos tCut = W₂.toTrajectory.pos tCut := by
  intro ts₁
  induction ts₁ with
  | nil =>
    intro ts₂ p₁ p₂ t x S ht hfilt _ hlt₂ hW₁ hW₂
    have hS' : updateServed Q₁ t S [(t, x)] = updateServed Q₂ t S [(t, x)] := by
      ext i
      rw [mem_updateServed, mem_updateServed]
      constructor <;> rintro (h | ⟨hrel, hhit⟩)
      · exact Or.inl h
      · have heq := hagree i (Or.inl (hrel.trans ht))
        exact Or.inr ⟨by rw [← heq]; exact hrel, by rw [← heq]; exact hhit⟩
      · exact Or.inl h
      · have heq := hagree i (Or.inr (hrel.trans ht))
        exact Or.inr ⟨by rw [heq]; exact hrel, by rw [heq]; exact hhit⟩
    have hU : unrelIdx Q₁ t = unrelIdx Q₂ t := by
      ext i
      rw [mem_unrelIdx, mem_unrelIdx]
      constructor <;> intro h <;> by_contra hle <;> push Not at hle
      · have heq := hagree i (Or.inr (hle.trans ht))
        rw [heq] at h; linarith
      · have heq := hagree i (Or.inl (hle.trans ht))
        rw [← heq] at h; linarith
    have hO : relUnservIdx Q₁ t (updateServed Q₁ t S [(t, x)]) =
        relUnservIdx Q₂ t (updateServed Q₂ t S [(t, x)]) := by
      rw [hS']
      ext i
      rw [mem_relUnservIdx, mem_relUnservIdx]
      constructor <;> rintro ⟨h1, h2⟩
      · have heq := hagree i (Or.inl (h1.trans ht))
        exact ⟨by rw [← heq]; exact h1, h2⟩
      · have heq := hagree i (Or.inr (h1.trans ht))
        exact ⟨by rw [heq]; exact h1, h2⟩
    have hys : P.targets t x
        (relUnservIdx Q₁ t (updateServed Q₁ t S [(t, x)]))
        (unrelIdx Q₁ t) (fun i => (Q₁.req i).pos) =
      P.targets t x
        (relUnservIdx Q₂ t (updateServed Q₂ t S [(t, x)]))
        (unrelIdx Q₂ t) (fun i => (Q₂.req i).pos) := by
      rw [hO, hU]
      apply P.local_pos
      intro i hi
      rw [mem_relUnservIdx] at hi
      have heq := hagree i (Or.inr (hi.1.trans ht))
      rw [heq]
    simp only [runPlanGo] at hW₁
    have hp1 := W₁.pos_of_execTargetsFull p₁ hW₁ ht
    cases ts₂ with
    | nil =>
      simp only [runPlanGo] at hW₂
      have hp2 := W₂.pos_of_execTargetsFull p₂ hW₂ ht
      rw [hp1, hp2, hys]
    | cons t₂ r₂ =>
      have ht₂_gt : tCut < t₂ := by
        by_contra hle
        push Not at hle
        simp only [List.filter_nil, List.filter_cons, decide_eq_true_eq, hle, ↓reduceIte] at hfilt
        exact List.cons_ne_nil _ _ hfilt.symm
      simp only [runPlanGo] at hW₂
      have hp2 := W₂.pos_of_execTargetsClipped p₂ _ (by simpa [List.append_assoc] using hW₂)
        ht (le_of_lt ht₂_gt)
      rw [hp1, hp2, hys]
  | cons t₁ r₁ ih =>
    intro ts₂ p₁ p₂ t x S ht hfilt hlt₁ hlt₂ hW₁ hW₂
    have hS' : updateServed Q₁ t S [(t, x)] = updateServed Q₂ t S [(t, x)] := by
      ext i
      rw [mem_updateServed, mem_updateServed]
      constructor <;> rintro (h | ⟨hrel, hhit⟩)
      · exact Or.inl h
      · have heq := hagree i (Or.inl (hrel.trans ht))
        exact Or.inr ⟨by rw [← heq]; exact hrel, by rw [← heq]; exact hhit⟩
      · exact Or.inl h
      · have heq := hagree i (Or.inr (hrel.trans ht))
        exact Or.inr ⟨by rw [heq]; exact hrel, by rw [heq]; exact hhit⟩
    have hU : unrelIdx Q₁ t = unrelIdx Q₂ t := by
      ext i
      rw [mem_unrelIdx, mem_unrelIdx]
      constructor <;> intro h <;> by_contra hle <;> push Not at hle
      · have heq := hagree i (Or.inr (hle.trans ht))
        rw [heq] at h; linarith
      · have heq := hagree i (Or.inl (hle.trans ht))
        rw [← heq] at h; linarith
    have hO : relUnservIdx Q₁ t (updateServed Q₁ t S [(t, x)]) =
        relUnservIdx Q₂ t (updateServed Q₂ t S [(t, x)]) := by
      rw [hS']
      ext i
      rw [mem_relUnservIdx, mem_relUnservIdx]
      constructor <;> rintro ⟨h1, h2⟩
      · have heq := hagree i (Or.inl (h1.trans ht))
        exact ⟨by rw [← heq]; exact h1, h2⟩
      · have heq := hagree i (Or.inr (h1.trans ht))
        exact ⟨by rw [heq]; exact h1, h2⟩
    have hys : P.targets t x
        (relUnservIdx Q₁ t (updateServed Q₁ t S [(t, x)]))
        (unrelIdx Q₁ t) (fun i => (Q₁.req i).pos) =
      P.targets t x
        (relUnservIdx Q₂ t (updateServed Q₂ t S [(t, x)]))
        (unrelIdx Q₂ t) (fun i => (Q₂.req i).pos) := by
      rw [hO, hU]
      apply P.local_pos
      intro i hi
      rw [mem_relUnservIdx] at hi
      have heq := hagree i (Or.inr (hi.1.trans ht))
      rw [heq]
    by_cases ht₁ : t₁ ≤ tCut
    · cases ts₂ with
      | nil =>
        simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, ht₁, ↓reduceIte] at hfilt
        exact absurd hfilt (List.cons_ne_nil _ _)
      | cons t₂ r₂ =>
        by_cases ht₂ : t₂ ≤ tCut
        · simp only [List.filter_cons, decide_eq_true_eq, ht₁, ht₂, ↓reduceIte,
            List.cons.injEq] at hfilt
          rcases hfilt with ⟨rfl, hfilt_r⟩
          simp only [runPlanGo] at hW₁ hW₂
          set ys₁ := P.targets t x
            (relUnservIdx Q₁ t (updateServed Q₁ t S [(t, x)]))
            (unrelIdx Q₁ t) (fun i => (Q₁.req i).pos)
          set seg := execTargetsClipped t x t₁ ys₁
          have hseg_ne := execTargetsClipped_nonempty t x t₁ ys₁
          have hseg_last_t := execTargetsClipped_last_time t x t₁ ys₁
          set xNext := (seg.getLast hseg_ne).2
          have hseg_eq : seg = seg.dropLast ++ [(t₁, xNext)] := by
            have h := List.dropLast_append_getLast hseg_ne
            have hgl : seg.getLast hseg_ne = (t₁, xNext) := Prod.ext hseg_last_t rfl
            rw [← hgl]; exact h.symm
          have hSNext : updateServed Q₁ t (updateServed Q₁ t S [(t, x)]) ((t, x) :: seg) =
              updateServed Q₂ t (updateServed Q₂ t S [(t, x)]) ((t, x) :: seg) := by
            rw [hS']
            ext i
            simp only [mem_updateServed]
            constructor <;> rintro (h | ⟨hrel, hhit⟩)
            · exact Or.inl h
            · have heq := hagree i (Or.inl (hrel.trans ht))
              exact Or.inr ⟨by rw [← heq]; exact hrel, by rw [← heq]; exact hhit⟩
            · exact Or.inl h
            · have heq := hagree i (Or.inr (hrel.trans ht))
              exact Or.inr ⟨by rw [heq]; exact hrel, by rw [heq]; exact hhit⟩
          have hseg_split : ∀ (tail : List (ℝ × ℝ)),
              seg ++ tail = seg.dropLast ++ (t₁, xNext) :: tail := fun tail => by
            conv_lhs => rw [hseg_eq]
            simp [List.append_assoc]
          have hW₁' : W₁.pts = (p₁ ++ (t, x) :: seg.dropLast) ++ (t₁, xNext) ::
              runPlanGo Q₁ P t₁ xNext
                (updateServed Q₁ t (updateServed Q₁ t S [(t, x)]) ((t, x) :: seg)) r₁ := by
            change W₁.pts = p₁ ++ (t, x) :: (seg ++
              runPlanGo Q₁ P t₁ xNext
                (updateServed Q₁ t (updateServed Q₁ t S [(t, x)]) ((t, x) :: seg)) r₁) at hW₁
            rw [hW₁, hseg_split]
            simp [List.append_assoc]
          have hW₂' : W₂.pts = (p₂ ++ (t, x) :: seg.dropLast) ++ (t₁, xNext) ::
              runPlanGo Q₂ P t₁ xNext
                (updateServed Q₁ t (updateServed Q₁ t S [(t, x)]) ((t, x) :: seg)) r₂ := by
            rw [hW₂, ← hys]
            change p₂ ++ (t, x) :: (seg ++
              runPlanGo Q₂ P t₁ xNext
                (updateServed Q₂ t (updateServed Q₂ t S [(t, x)]) ((t, x) :: seg)) r₂) = _
            rw [← hSNext, hseg_split]
            simp [List.append_assoc]
          have hlt₁' : (t₁ :: r₁).IsChain (· < ·) := by cases hlt₁ with | cons_cons _ h => exact h
          have hlt₂' : (t₁ :: r₂).IsChain (· < ·) := by cases hlt₂ with | cons_cons _ h => exact h
          exact ih r₂ (p₁ ++ (t, x) :: seg.dropLast) (p₂ ++ (t, x) :: seg.dropLast) t₁ xNext
            (updateServed Q₁ t (updateServed Q₁ t S [(t, x)]) ((t, x) :: seg))
            ht₁ hfilt_r hlt₁' hlt₂' hW₁' hW₂'
        · have htail_gt : ∀ z ∈ r₂, ¬ z ≤ tCut := by
            have hpair : (t₂ :: r₂).Pairwise (· < ·) := by
              have hc : (t₂ :: r₂).IsChain (· < ·) := by cases hlt₂ with | cons_cons _ h => exact h
              exact List.isChain_iff_pairwise.mp hc
            intro z hz hle
            have hltz : t₂ < z := (List.pairwise_cons.mp hpair).1 z hz
            exact ht₂ (le_of_lt (lt_of_lt_of_le hltz hle))
          have hnil : (t₂ :: r₂).filter (fun r => decide (r ≤ tCut)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hzr
            · simp [ht₂]
            · simp [htail_gt z hzr]
          rw [hnil] at hfilt
          simp only [List.filter_cons, decide_eq_true_eq, ht₁, ↓reduceIte] at hfilt
          exact absurd hfilt (List.cons_ne_nil _ _)
    · have ht₁_gt : tCut < t₁ := lt_of_not_ge ht₁
      simp only [runPlanGo] at hW₁
      have hp1 := W₁.pos_of_execTargetsClipped p₁ _ (by simpa [List.append_assoc] using hW₁)
        ht (le_of_lt ht₁_gt)
      cases ts₂ with
      | nil =>
        simp only [runPlanGo] at hW₂
        have hp2 := W₂.pos_of_execTargetsFull p₂ hW₂ ht
        rw [hp1, hp2, hys]
      | cons t₂ r₂ =>
        have ht₂_gt : tCut < t₂ := by
          by_contra hle
          push Not at hle
          have htail_gt : ∀ z ∈ r₁, ¬ z ≤ tCut := by
            have hpair : (t₁ :: r₁).Pairwise (· < ·) := by
              have hc : (t₁ :: r₁).IsChain (· < ·) := by cases hlt₁ with | cons_cons _ h => exact h
              exact List.isChain_iff_pairwise.mp hc
            intro z hz hle'
            have hltz : t₁ < z := (List.pairwise_cons.mp hpair).1 z hz
            exact ht₁ (le_of_lt (lt_of_lt_of_le hltz hle'))
          have hnil : (t₁ :: r₁).filter (fun r => decide (r ≤ tCut)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hzr
            · simp [ht₁]
            · simp [htail_gt z hzr]
          rw [hnil] at hfilt
          simp only [List.filter_cons, decide_eq_true_eq, hle, ↓reduceIte] at hfilt
          exact absurd hfilt.symm (List.cons_ne_nil _ _)
        simp only [runPlanGo] at hW₂
        have hp2 := W₂.pos_of_execTargetsClipped p₂ _ (by simpa [List.append_assoc] using hW₂)
          ht (le_of_lt ht₂_gt)
        rw [hp1, hp2, hys]

/-- Any `StepPlanner` produces a causal online trajectory. -/
public theorem runPlanTraj_causal {n : ℕ} (P : StepPlanner n)
    (Q₁ Q₂ : Instance n) {tCut : ℝ} (htCut : 0 ≤ tCut)
    (hagree : ∀ i, ((Q₁.req i).rel ≤ tCut ∨ (Q₂.req i).rel ≤ tCut) → Q₁.req i = Q₂.req i) :
    (runPlanTraj Q₁ P).pos tCut = (runPlanTraj Q₂ P).pos tCut := by
  have hfilt := releaseTimes_agree_prefix hagree
  have hlt₁ := releaseTimes_chain_lt Q₁
  have hlt₂ := releaseTimes_chain_lt Q₂
  have h1 : releaseTimes Q₁ = 0 :: (releaseTimes Q₁).tail := by
    cases h : releaseTimes Q₁ with
    | nil => exact absurd h (releaseTimes_nonempty Q₁)
    | cons a as =>
      have ha : a = 0 := by
        have hh := releaseTimes_head Q₁; simp only [h, List.head_cons] at hh; exact hh
      subst ha; rfl
  have h2 : releaseTimes Q₂ = 0 :: (releaseTimes Q₂).tail := by
    cases h : releaseTimes Q₂ with
    | nil => exact absurd h (releaseTimes_nonempty Q₂)
    | cons a as =>
      have ha : a = 0 := by
        have hh := releaseTimes_head Q₂; simp only [h, List.head_cons] at hh; exact hh
      subst ha; rfl
  rw [h1] at hfilt hlt₁
  rw [h2] at hfilt hlt₂
  simp only [List.filter_cons, decide_eq_true_eq, htCut, ↓reduceIte, List.cons.injEq] at hfilt
  exact runPlanGo_causal_aux Q₁ Q₂ P hagree (runPlanWaypoints Q₁ P) (runPlanWaypoints Q₂ P)
    (releaseTimes Q₁).tail (releaseTimes Q₂).tail [] [] 0 0 ∅ htCut hfilt.2 hlt₁ hlt₂ rfl rfl

/-! ### Step-by-step invariant induction across release times -/

/-- Exact release-time induction theorem for `runPlanWaypoints`:
given an invariant `Inv t x S` preserved across every release interval `[t, tNext]` (where `t`
and `tNext` are consecutive distinct release times with no release strictly between them),
returns the final state `(lastRel Q, xLast, SLast)` satisfying `Inv`, exact serving of every
`i ∈ SLast` by `lastRel Q`, and the final suffix of `W.pts` starting at `(lastRel Q, xLast)`. -/
public theorem runPlanWaypoints_induction {n : ℕ} (Q : Instance n) (P : StepPlanner n)
    (Inv : ℝ → ℝ → Finset (Fin (n + 1)) → Prop)
    (hinit : Inv 0 0 ∅)
    (hstep : ∀ (t tNext x : ℝ) (S : Finset (Fin (n + 1))),
      0 ≤ t → t < tNext →
      (∀ i : Fin (n + 1), t < (Q.req i).rel → tNext ≤ (Q.req i).rel) →
      (∃ i : Fin (n + 1), (Q.req i).rel = tNext) →
      Inv t x S →
      let S' := updateServed Q t S [(t, x)]
      let O := relUnservIdx Q t S'
      let U := unrelIdx Q t
      let ys := P.targets t x O U (fun i => (Q.req i).pos)
      let seg := execTargetsClipped t x tNext ys
      let xNext := (seg.getLast (execTargetsClipped_nonempty t x tNext ys)).2
      let SNext := updateServed Q t S' ((t, x) :: seg)
      Inv tNext xNext SNext) :
    ∃ (xLast : ℝ) (SLast : Finset (Fin (n + 1))) (pref : List (ℝ × ℝ)),
      Inv (lastRel Q) xLast SLast ∧
      (∀ i ∈ SLast, (Q.req i).ServedBy (runPlanTraj Q P) (lastRel Q)) ∧
      (let S' := updateServed Q (lastRel Q) SLast [(lastRel Q, xLast)]
       let O := relUnservIdx Q (lastRel Q) S'
       let U := unrelIdx Q (lastRel Q)
       let ys := P.targets (lastRel Q) xLast O U (fun i => (Q.req i).pos)
       (runPlanWaypoints Q P).pts =
         pref ++ (lastRel Q, xLast) :: execTargetsFull (lastRel Q) xLast ys ∧
       (∀ i ∈ S', (Q.req i).ServedBy (runPlanTraj Q P) (lastRel Q)) ∧
       (∀ i : Fin (n + 1), hitsSegList (Q.req i).pos
           ((lastRel Q, xLast) :: execTargetsFull (lastRel Q) xLast ys) →
         (Q.req i).ServedBy (runPlanTraj Q P) (lastRel Q + targetsLength xLast ys))) := by
  have hgo : ∀ (ts : List ℝ) (p : List (ℝ × ℝ)) (t x : ℝ) (S : Finset (Fin (n + 1))),
      0 ≤ t → t ≤ lastRel Q →
      (t :: ts).IsChain (· < ·) →
      (∀ r, r ∈ ts ↔ t < r ∧ ∃ i : Fin (n + 1), (Q.req i).rel = r) →
      (runPlanWaypoints Q P).pts = p ++ (t, x) :: runPlanGo Q P t x S ts →
      Inv t x S →
      (∀ i ∈ S, (Q.req i).ServedBy (runPlanTraj Q P) t) →
      ∃ (xLast : ℝ) (SLast : Finset (Fin (n + 1))) (pref : List (ℝ × ℝ)),
        Inv (lastRel Q) xLast SLast ∧
        (∀ i ∈ SLast, (Q.req i).ServedBy (runPlanTraj Q P) (lastRel Q)) ∧
        (let S' := updateServed Q (lastRel Q) SLast [(lastRel Q, xLast)]
         let O := relUnservIdx Q (lastRel Q) S'
         let U := unrelIdx Q (lastRel Q)
         let ys := P.targets (lastRel Q) xLast O U (fun i => (Q.req i).pos)
         (runPlanWaypoints Q P).pts =
           pref ++ (lastRel Q, xLast) :: execTargetsFull (lastRel Q) xLast ys ∧
         (∀ i ∈ S', (Q.req i).ServedBy (runPlanTraj Q P) (lastRel Q)) ∧
         (∀ i : Fin (n + 1), hitsSegList (Q.req i).pos
             ((lastRel Q, xLast) :: execTargetsFull (lastRel Q) xLast ys) →
           (Q.req i).ServedBy (runPlanTraj Q P) (lastRel Q + targetsLength xLast ys))) := by
    intro ts
    induction ts with
    | nil =>
      intro p t x S ht ht_le _ hts hW hInv hServ
      have ht_last : t = lastRel Q := by
        have hge : lastRel Q ≤ t := by
          obtain ⟨i, hi⟩ := exists_eq_lastRel Q
          by_contra hlt
          push Not at hlt
          have := (hts (lastRel Q)).mpr ⟨hlt, i, hi⟩
          simp at this
        exact le_antisymm ht_le hge
      subst ht_last
      simp only [runPlanGo] at hW
      set tL := lastRel Q
      set S' := updateServed Q tL S [(tL, x)]
      set O := relUnservIdx Q tL S'
      set U := unrelIdx Q tL
      set ys := P.targets tL x O U (fun i => (Q.req i).pos)
      refine ⟨x, S, p, hInv, hServ, hW, ?_, ?_⟩
      · intro i hi
        rw [mem_updateServed] at hi
        rcases hi with hS | ⟨hrel, hpos⟩
        · exact hServ i hS
        · simp only [hitsSegList] at hpos
          have hmem : (tL, x) ∈ (runPlanWaypoints Q P).pts := by rw [hW]; simp
          exact ⟨tL, hrel, le_rfl, ((runPlanWaypoints Q P).pos_of_mem hmem).trans hpos.symm⟩
      · intro i hhit
        refine served_of_hitsSegList p [] (by simpa using hW) ?_ ?_ hhit
        · intro pt hpt
          exact (rel_le_lastRel Q i).trans (execTargetsFull_times_mem tL x ys pt hpt).1
        · intro pt hpt
          exact (execTargetsFull_times_mem tL x ys pt hpt).2
    | cons tNext rest ih =>
      intro p t x S ht _ hlt hts hW hInv hServ
      have ht_lt : t < tNext := by cases hlt with | cons_cons h _ => exact h
      have hrest_lt : (tNext :: rest).IsChain (· < ·) := by
        cases hlt with | cons_cons _ h => exact h
      have htNext_ex : ∃ i : Fin (n + 1), (Q.req i).rel = tNext :=
        ((hts tNext).mp List.mem_cons_self).2
      have htNext_le : tNext ≤ lastRel Q := by
        rcases htNext_ex with ⟨i, hi⟩
        rw [← hi]; exact rel_le_lastRel Q i
      have hno_mid : ∀ i : Fin (n + 1), t < (Q.req i).rel → tNext ≤ (Q.req i).rel := by
        intro i hi
        have hmem := (hts (Q.req i).rel).mpr ⟨hi, i, rfl⟩
        rcases List.mem_cons.mp hmem with heq | hmem_r
        · exact le_of_eq heq.symm
        · have hpair : (tNext :: rest).Pairwise (· < ·) := List.isChain_iff_pairwise.mp hrest_lt
          exact le_of_lt ((List.pairwise_cons.mp hpair).1 _ hmem_r)
      have hInv_next := hstep t tNext x S ht ht_lt hno_mid htNext_ex hInv
      simp only [runPlanGo] at hW
      set S' := updateServed Q t S [(t, x)]
      set O := relUnservIdx Q t S'
      set U := unrelIdx Q t
      set ys := P.targets t x O U (fun i => (Q.req i).pos)
      set seg := execTargetsClipped t x tNext ys
      have hseg_ne := execTargetsClipped_nonempty t x tNext ys
      have hseg_last_t := execTargetsClipped_last_time t x tNext ys
      set xNext := (seg.getLast hseg_ne).2
      set SNext := updateServed Q t S' ((t, x) :: seg)
      have hseg_eq : seg = seg.dropLast ++ [(tNext, xNext)] := by
        have h := List.dropLast_append_getLast hseg_ne
        have hgl : seg.getLast hseg_ne = (tNext, xNext) := Prod.ext hseg_last_t rfl
        rw [← hgl]; exact h.symm
      have hW_seg : (runPlanWaypoints Q P).pts =
          p ++ (t, x) :: (seg ++ runPlanGo Q P tNext xNext SNext rest) := hW
      have hseg_split : seg ++ runPlanGo Q P tNext xNext SNext rest =
          seg.dropLast ++ (tNext, xNext) :: runPlanGo Q P tNext xNext SNext rest := by
        conv_lhs => rw [hseg_eq]
        simp [List.append_assoc]
      have hW' : (runPlanWaypoints Q P).pts =
          (p ++ (t, x) :: seg.dropLast) ++ (tNext, xNext) ::
            runPlanGo Q P tNext xNext SNext rest := by
        rw [hW_seg, hseg_split]
        simp [List.append_assoc]
      have hServ_next : ∀ i ∈ SNext, (Q.req i).ServedBy (runPlanTraj Q P) tNext := by
        intro i hi
        rw [mem_updateServed, mem_updateServed] at hi
        rcases hi with (hS | ⟨hrel, hpos⟩) | ⟨hrel, hhit⟩
        · exact (hServ i hS).mono (le_of_lt ht_lt)
        · simp only [hitsSegList] at hpos
          have hmem : (t, x) ∈ (runPlanWaypoints Q P).pts := by rw [hW_seg]; simp
          exact ⟨t, hrel, le_of_lt ht_lt,
            ((runPlanWaypoints Q P).pos_of_mem hmem).trans hpos.symm⟩
        · refine served_of_hitsSegList p (runPlanGo Q P tNext xNext SNext rest)
            (by simpa [List.append_assoc] using hW_seg) ?_ ?_ hhit
          · intro pt hpt
            exact hrel.trans (execTargetsClipped_times_mem t x tNext ys (le_of_lt ht_lt) pt hpt).1
          · intro pt hpt
            exact (execTargetsClipped_times_mem t x tNext ys (le_of_lt ht_lt) pt hpt).2
      have hrest_iff : ∀ r, r ∈ rest ↔ tNext < r ∧ ∃ i : Fin (n + 1), (Q.req i).rel = r := by
        intro r
        have hpair : (tNext :: rest).Pairwise (· < ·) := List.isChain_iff_pairwise.mp hrest_lt
        constructor
        · intro hr
          have hgt : tNext < r := (List.pairwise_cons.mp hpair).1 r hr
          exact ⟨hgt, ((hts r).mp (List.mem_cons_of_mem _ hr)).2⟩
        · rintro ⟨hgt, hex⟩
          have hmem := (hts r).mpr ⟨ht_lt.trans hgt, hex⟩
          rcases List.mem_cons.mp hmem with rfl | hr
          · exact absurd hgt (lt_irrefl _)
          · exact hr
      exact ih (p ++ (t, x) :: seg.dropLast) tNext xNext SNext (ht.trans (le_of_lt ht_lt))
        htNext_le hrest_lt hrest_iff hW' hInv_next hServ_next
  have hrt : releaseTimes Q = 0 :: (releaseTimes Q).tail := by
    cases h : releaseTimes Q with
    | nil => exact absurd h (releaseTimes_nonempty Q)
    | cons a as =>
      have ha : a = 0 := by
        have hh := releaseTimes_head Q
        simp only [h, List.head_cons] at hh
        exact hh
      subst ha; rfl
  have hlt0 : (0 :: (releaseTimes Q).tail).IsChain (· < ·) := by
    rw [← hrt]; exact releaseTimes_chain_lt Q
  have htail_iff : ∀ r, r ∈ (releaseTimes Q).tail ↔
      0 < r ∧ ∃ i : Fin (n + 1), (Q.req i).rel = r := by
    intro r
    have hpair : (0 :: (releaseTimes Q).tail).Pairwise (· < ·) := List.isChain_iff_pairwise.mp hlt0
    constructor
    · intro hr
      have hgt : 0 < r := (List.pairwise_cons.mp hpair).1 r hr
      have hmem : r ∈ releaseTimes Q := by rw [hrt]; exact List.mem_cons_of_mem _ hr
      exact ⟨hgt, (mem_releaseTimes_iff Q r).mp hmem⟩
    · rintro ⟨hgt, hex⟩
      have hmem : r ∈ releaseTimes Q := (mem_releaseTimes_iff Q r).mpr hex
      rw [hrt] at hmem
      rcases List.mem_cons.mp hmem with rfl | hr
      · exact absurd hgt (lt_irrefl _)
      · exact hr
  exact hgo (releaseTimes Q).tail [] 0 0 ∅ le_rfl (lastRel_nonneg Q) hlt0 htail_iff rfl hinit
    (fun _ hi => by simp at hi)

private theorem hitsSegList_of_pos_on_clipped {t x tNext u y : ℝ} {ys : List ℝ}
    (hu1 : t ≤ u) (hu2 : u ≤ tNext) (hpos : execTargetsPos t x ys u = y) :
    hitsSegList y ((t, x) :: execTargetsClipped t x tNext ys) := by
  induction ys generalizing t x with
  | nil =>
    simp only [execTargetsPos] at hpos
    subst hpos
    simp only [execTargetsClipped, hitsSegList, min_self, max_self, le_rfl, and_self, true_or]
  | cons z zs ih =>
    by_cases h1 : t + |z - x| ≤ tNext
    · have hclip : execTargetsClipped t x tNext (z :: zs) =
          (t + |z - x|, z) :: execTargetsClipped (t + |z - x|) z tNext zs := by
        simp [execTargetsClipped, h1]
      rw [hclip]
      unfold execTargetsPos at hpos
      by_cases hu_mid : u ≤ t + |z - x|
      · simp only [hu_mid, ↓reduceIte] at hpos
        subst hpos
        left
        by_cases hxz : x ≤ z
        · simp only [hxz, ↓reduceIte]
          rw [abs_of_nonneg (sub_nonneg.mpr hxz)] at hu_mid
          rw [min_eq_left hxz, max_eq_right hxz]
          exact ⟨by linarith, by linarith⟩
        · push Not at hxz
          simp only [not_le.mpr hxz, ↓reduceIte]
          rw [abs_of_neg (sub_neg.mpr hxz)] at hu_mid
          rw [min_eq_right (le_of_lt hxz), max_eq_left (le_of_lt hxz)]
          exact ⟨by linarith, by linarith⟩
      · simp only [hu_mid, ↓reduceIte] at hpos
        right
        exact ih (le_of_not_ge hu_mid) hpos
    · have hlt : tNext < t + |z - x| := lt_of_not_ge h1
      have hclip : execTargetsClipped t x tNext (z :: zs) =
          [(tNext, if x ≤ z then x + (tNext - t) else x - (tNext - t))] := by
        simp [execTargetsClipped, h1]
      rw [hclip]
      have hu_mid : u ≤ t + |z - x| := hu2.trans (le_of_lt hlt)
      simp only [execTargetsPos, hu_mid, ↓reduceIte] at hpos
      subst hpos
      left
      by_cases hxz : x ≤ z
      · simp only [hxz, ↓reduceIte]
        have hle' : x ≤ x + (tNext - t) := by linarith
        rw [min_eq_left hle', max_eq_right hle']
        exact ⟨by linarith, by linarith⟩
      · simp only [hxz, ↓reduceIte]
        have hle' : x - (tNext - t) ≤ x := by linarith
        rw [min_eq_right hle', max_eq_left hle']
        exact ⟨by linarith, by linarith⟩

/-- Strengthened release-time induction for `runPlanWaypoints` exposing the exact trajectory
`execTargetsPos` and exact `ServedBy` equivalence on every release interval `[t, tNext]`
and on `[lastRel Q, ∞)`. -/
public theorem runPlanWaypoints_induction_exact {n : ℕ} (Q : Instance n) (P : StepPlanner n)
    (Inv : ℝ → ℝ → Finset (Fin (n + 1)) → Prop)
    (hinit : Inv 0 0 ∅)
    (hstep : ∀ (t tNext x : ℝ) (S : Finset (Fin (n + 1))),
      0 ≤ t → t < tNext →
      (∀ i : Fin (n + 1), t < (Q.req i).rel → tNext ≤ (Q.req i).rel) →
      (∃ i : Fin (n + 1), (Q.req i).rel = tNext) →
      Inv t x S →
      let S' := updateServed Q t S [(t, x)]
      let O := relUnservIdx Q t S'
      let U := unrelIdx Q t
      let ys := P.targets t x O U (fun i => (Q.req i).pos)
      let seg := execTargetsClipped t x tNext ys
      let xNext := (seg.getLast (execTargetsClipped_nonempty t x tNext ys)).2
      let SNext := updateServed Q t S' ((t, x) :: seg)
      (∀ u : ℝ, t ≤ u → u ≤ tNext → (runPlanTraj Q P).pos u = execTargetsPos t x ys u) →
      (∀ i : Fin (n + 1), (Q.req i).ServedBy (runPlanTraj Q P) t ↔ i ∈ S') →
      Inv tNext xNext SNext) :
    ∃ (xLast : ℝ) (SLast : Finset (Fin (n + 1))),
      Inv (lastRel Q) xLast SLast ∧
      (let S' := updateServed Q (lastRel Q) SLast [(lastRel Q, xLast)]
       let O := relUnservIdx Q (lastRel Q) S'
       let U := unrelIdx Q (lastRel Q)
       let ys := P.targets (lastRel Q) xLast O U (fun i => (Q.req i).pos)
       (∀ i : Fin (n + 1), (Q.req i).ServedBy (runPlanTraj Q P) (lastRel Q) ↔ i ∈ S') ∧
       (∀ u : ℝ, lastRel Q ≤ u →
         (runPlanTraj Q P).pos u = execTargetsPos (lastRel Q) xLast ys u)) := by
  have hgo : ∀ (ts : List ℝ) (p : List (ℝ × ℝ)) (t x : ℝ) (S : Finset (Fin (n + 1))),
      0 ≤ t → t ≤ lastRel Q →
      (t :: ts).IsChain (· < ·) →
      (∀ r, r ∈ ts ↔ t < r ∧ ∃ i : Fin (n + 1), (Q.req i).rel = r) →
      (runPlanWaypoints Q P).pts = p ++ (t, x) :: runPlanGo Q P t x S ts →
      Inv t x S →
      (∀ i : Fin (n + 1), (Q.req i).ServedBy (runPlanTraj Q P) t ↔
        i ∈ updateServed Q t S [(t, x)]) →
      ∃ (xLast : ℝ) (SLast : Finset (Fin (n + 1))),
        Inv (lastRel Q) xLast SLast ∧
        (let S' := updateServed Q (lastRel Q) SLast [(lastRel Q, xLast)]
         let O := relUnservIdx Q (lastRel Q) S'
         let U := unrelIdx Q (lastRel Q)
         let ys := P.targets (lastRel Q) xLast O U (fun i => (Q.req i).pos)
         (∀ i : Fin (n + 1), (Q.req i).ServedBy (runPlanTraj Q P) (lastRel Q) ↔ i ∈ S') ∧
         (∀ u : ℝ, lastRel Q ≤ u →
           (runPlanTraj Q P).pos u = execTargetsPos (lastRel Q) xLast ys u)) := by
    intro ts
    induction ts with
    | nil =>
      intro p t x S _ ht_le _ hts hW hInv hServIff
      have ht_last : t = lastRel Q := by
        have hge : lastRel Q ≤ t := by
          obtain ⟨i, hi⟩ := exists_eq_lastRel Q
          by_contra hlt; push Not at hlt
          have hmem : lastRel Q ∈ ([] : List ℝ) := (hts _).mpr ⟨hlt, i, hi⟩
          simp at hmem
        exact le_antisymm ht_le hge
      subst ht_last
      simp only [runPlanGo] at hW
      refine ⟨x, S, hInv, hServIff, fun u hu => ?_⟩
      exact (runPlanWaypoints Q P).pos_of_execTargetsFull p hW hu
    | cons tNext rest ih =>
      intro p t x S ht _ hlt hts hW hInv hServIff
      have ht_lt : t < tNext := by cases hlt with | cons_cons h _ => exact h
      have hrest_lt : (tNext :: rest).IsChain (· < ·) := by
        cases hlt with | cons_cons _ h => exact h
      have htNext_ex : ∃ i : Fin (n + 1), (Q.req i).rel = tNext :=
        ((hts tNext).mp List.mem_cons_self).2
      have htNext_le : tNext ≤ lastRel Q := by
        rcases htNext_ex with ⟨i, hi⟩; rw [← hi]; exact rel_le_lastRel Q i
      have hno_mid : ∀ i : Fin (n + 1), t < (Q.req i).rel → tNext ≤ (Q.req i).rel := by
        intro i hi
        have hmem := (hts (Q.req i).rel).mpr ⟨hi, i, rfl⟩
        rcases List.mem_cons.mp hmem with rfl | hmem_r
        · exact le_rfl
        · have hpair : (tNext :: rest).Pairwise (· < ·) := List.isChain_iff_pairwise.mp hrest_lt
          exact le_of_lt ((List.pairwise_cons.mp hpair).1 _ hmem_r)
      simp only [runPlanGo] at hW
      set S' := updateServed Q t S [(t, x)]
      set O := relUnservIdx Q t S'
      set U := unrelIdx Q t
      set ys := P.targets t x O U (fun i => (Q.req i).pos)
      set seg := execTargetsClipped t x tNext ys
      have hseg_ne := execTargetsClipped_nonempty t x tNext ys
      have hseg_last_t := execTargetsClipped_last_time t x tNext ys
      set xNext := (seg.getLast hseg_ne).2
      set SNext := updateServed Q t S' ((t, x) :: seg)
      have hW_seg : (runPlanWaypoints Q P).pts =
          p ++ (t, x) :: (seg ++ runPlanGo Q P tNext xNext SNext rest) := hW
      have hpos_on : ∀ u : ℝ, t ≤ u → u ≤ tNext →
          (runPlanTraj Q P).pos u = execTargetsPos t x ys u := by
        intro u hu1 hu2
        exact (runPlanWaypoints Q P).pos_of_execTargetsClipped p
          (runPlanGo Q P tNext xNext SNext rest)
          (by simpa [List.append_assoc] using hW_seg) hu1 hu2
      have hInv_next := hstep t tNext x S ht ht_lt hno_mid htNext_ex hInv hpos_on hServIff
      have hseg_eq : seg = seg.dropLast ++ [(tNext, xNext)] := by
        have h := List.dropLast_append_getLast hseg_ne
        have hgl : seg.getLast hseg_ne = (tNext, xNext) := Prod.ext hseg_last_t rfl
        rw [← hgl]; exact h.symm
      have hseg_split : seg ++ runPlanGo Q P tNext xNext SNext rest =
          seg.dropLast ++ (tNext, xNext) :: runPlanGo Q P tNext xNext SNext rest := by
        conv_lhs => rw [hseg_eq]; simp [List.append_assoc]
      have hW' : (runPlanWaypoints Q P).pts =
          (p ++ (t, x) :: seg.dropLast) ++ (tNext, xNext) ::
            runPlanGo Q P tNext xNext SNext rest := by
        rw [hW_seg, hseg_split]; simp [List.append_assoc]
      have hpos_tNext : (runPlanTraj Q P).pos tNext = xNext := by
        have hmem : (tNext, xNext) ∈ (runPlanWaypoints Q P).pts := by rw [hW']; simp
        exact runPlanTraj_pos_of_mem Q P hmem
      have hServIff_next : ∀ i : Fin (n + 1), (Q.req i).ServedBy (runPlanTraj Q P) tNext ↔
          i ∈ updateServed Q tNext SNext [(tNext, xNext)] := by
        intro i
        constructor
        · rintro ⟨s, hs1, hs2, hs3⟩
          rw [mem_updateServed]
          rcases le_or_gt s t with hst | hst
          · left
            rw [mem_updateServed]
            exact Or.inl ((hServIff i).mp ⟨s, hs1, hst, hs3⟩)
          · rcases lt_or_eq_of_le hs2 with hlt_s | rfl
            · left
              have hrel_t : (Q.req i).rel ≤ t := by
                by_contra hgt; push Not at hgt; linarith [hno_mid i hgt]
              rw [mem_updateServed]
              right
              refine ⟨hrel_t, ?_⟩
              have hps := hpos_on s (le_of_lt hst) (le_of_lt hlt_s)
              rw [hs3] at hps
              exact hitsSegList_of_pos_on_clipped (le_of_lt hst) (le_of_lt hlt_s) hps.symm
            · right
              refine ⟨hs1, ?_⟩
              simp only [hitsSegList]
              rw [← hs3, hpos_tNext]
        · intro hi
          rw [mem_updateServed, mem_updateServed] at hi
          rcases hi with (hS' | ⟨hrel, hhit⟩) | ⟨hrel, hhit⟩
          · exact ((hServIff i).mpr hS').mono (le_of_lt ht_lt)
          · refine served_of_hitsSegList p (runPlanGo Q P tNext xNext SNext rest)
              (by simpa [List.append_assoc] using hW_seg) ?_ ?_ hhit
            · intro pt hpt
              exact hrel.trans (execTargetsClipped_times_mem t x tNext ys (le_of_lt ht_lt) pt hpt).1
            · intro pt hpt
              exact (execTargetsClipped_times_mem t x tNext ys (le_of_lt ht_lt) pt hpt).2
          · simp only [hitsSegList] at hhit
            exact ⟨tNext, hrel, le_rfl, hpos_tNext.trans hhit.symm⟩
      have hrest_iff : ∀ r, r ∈ rest ↔ tNext < r ∧ ∃ i : Fin (n + 1), (Q.req i).rel = r := by
        intro r
        have hpair : (tNext :: rest).Pairwise (· < ·) := List.isChain_iff_pairwise.mp hrest_lt
        constructor
        · intro hr
          have hgt : tNext < r := (List.pairwise_cons.mp hpair).1 r hr
          exact ⟨hgt, ((hts r).mp (List.mem_cons_of_mem _ hr)).2⟩
        · rintro ⟨hgt, hex⟩
          have hmem := (hts r).mpr ⟨ht_lt.trans hgt, hex⟩
          rcases List.mem_cons.mp hmem with rfl | hr
          · exact absurd hgt (lt_irrefl _)
          · exact hr
      exact ih (p ++ (t, x) :: seg.dropLast) tNext xNext SNext (ht.trans (le_of_lt ht_lt))
        htNext_le hrest_lt hrest_iff hW' hInv_next hServIff_next
  have hrt : releaseTimes Q = 0 :: (releaseTimes Q).tail := by
    cases h : releaseTimes Q with
    | nil => exact absurd h (releaseTimes_nonempty Q)
    | cons a as =>
      have ha : a = 0 := by
        have hh := releaseTimes_head Q
        simp only [h, List.head_cons] at hh; exact hh
      subst ha; rfl
  have hlt0 : (0 :: (releaseTimes Q).tail).IsChain (· < ·) := by
    rw [← hrt]; exact releaseTimes_chain_lt Q
  have htail_iff : ∀ r, r ∈ (releaseTimes Q).tail ↔
      0 < r ∧ ∃ i : Fin (n + 1), (Q.req i).rel = r := by
    intro r
    have hpair : (0 :: (releaseTimes Q).tail).Pairwise (· < ·) := List.isChain_iff_pairwise.mp hlt0
    constructor
    · intro hr
      have hgt : 0 < r := (List.pairwise_cons.mp hpair).1 r hr
      have hmem : r ∈ releaseTimes Q := by rw [hrt]; exact List.mem_cons_of_mem _ hr
      exact ⟨hgt, (mem_releaseTimes_iff Q r).mp hmem⟩
    · rintro ⟨hgt, hex⟩
      have hmem : r ∈ releaseTimes Q := (mem_releaseTimes_iff Q r).mpr hex
      rw [hrt] at hmem
      rcases List.mem_cons.mp hmem with rfl | hr
      · exact absurd hgt (lt_irrefl _)
      · exact hr
  have hServ0 : ∀ i : Fin (n + 1), (Q.req i).ServedBy (runPlanTraj Q P) 0 ↔
      i ∈ updateServed Q 0 ∅ [(0, 0)] := by
    intro i
    rw [mem_updateServed]
    simp only [Finset.notMem_empty, false_or, hitsSegList]
    constructor
    · rintro ⟨s, hs1, hs2, hs3⟩
      have hs0 : s = 0 := le_antisymm hs2 ((Q.req i).rel_nonneg.trans hs1)
      subst hs0
      exact ⟨hs1, by rw [← hs3, (runPlanTraj Q P).pos_zero]⟩
    · rintro ⟨hrel, hpos⟩
      exact ⟨0, hrel, le_rfl, (runPlanTraj Q P).pos_zero.trans hpos.symm⟩
  exact hgo (releaseTimes Q).tail [] 0 0 ∅ le_rfl (lastRel_nonneg Q) hlt0 htail_iff rfl hinit hServ0

end

end Papers.arxiv_2206_00655
