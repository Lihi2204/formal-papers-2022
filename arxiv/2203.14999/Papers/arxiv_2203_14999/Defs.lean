module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Partial Skew Motzkin
   Paths", arXiv:2203.14999 (v1), https://arxiv.org/abs/2203.14999. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Definitions for Partial Skew Motzkin Paths

This file formalizes the combinatorial objects of Helmut Prodinger, *Partial Skew Motzkin Paths*
(`arXiv:2203.14999v1`), Sections 1, 2, 3, and 5:

- `SkewMotzkinStep`: the four steps `up` $(1, 1)$, `down` $(1, -1)$, `level` $(1, 0)$, and
  `left` $(-1, -1)$.
- Geometric lattice walk `walkPoints` starting at $(0, 0)$, non-negativity `IsNonNegHeight`,
  non-self-intersection `IsNonSelfIntersecting`, and the equivalence
  `nodup_walkPoints_iff_noUpLeftAdjacent` showing that non-self-intersection is equivalent to
  forbidding adjacent `(up, left)` and `(left, up)` pairs (`main.tex:119-123`).
- The four-layer state diagram (`Layer`, Figure 1 `schoas`, `main.tex:127-215`) and the exact
  combinatorial counts `fCount`, `gCount`, `hCount`, `kCount`, `partialSkewMotzkinCount`,
  `skewMotzkinCount`, and `allPartialSkewMotzkinCount`, together with the Section 2 recurrences
  (`main.tex:226-231`).
- Weighted path counts `fWeighted`, `gWeighted`, `hWeighted`, `kWeighted` marking flat and left
  steps, and their Section 3 recurrences (`main.tex:334-337`).
- Path height `pathHeight`, bounded-height counts `fBoundedCount`, ..., `boundedSkewMotzkinCount`,
  tail counts `gtHeightSkewMotzkinCount`, total height sum `totalHeightSum`, average height
  `avgHeight`, and the Section 5 bounded-height recurrences (`main.tex:384-388`).
-/

public section

namespace Papers.arxiv_2203_14999

/-! ### Steps and Geometric Walks -/

/-- The four steps of a skew Motzkin path: up `(1, 1)`, down `(1, -1)`, level/flat `(1, 0)`,
and left/red `(-1, -1)`. -/
inductive SkewMotzkinStep : Type
  | up
  | down
  | level
  | left
  deriving DecidableEq, Repr

/-- Horizontal displacement `Δx` of a skew Motzkin step. -/
def SkewMotzkinStep.dx : SkewMotzkinStep → ℤ
  | .up => 1
  | .down => 1
  | .level => 1
  | .left => -1

/-- Vertical displacement `Δy` of a skew Motzkin step. -/
def SkewMotzkinStep.dy : SkewMotzkinStep → ℤ
  | .up => 1
  | .down => -1
  | .level => 0
  | .left => -1

@[simp] theorem SkewMotzkinStep.dx_up : SkewMotzkinStep.up.dx = 1 := by rfl
@[simp] theorem SkewMotzkinStep.dx_down : SkewMotzkinStep.down.dx = 1 := by rfl
@[simp] theorem SkewMotzkinStep.dx_level : SkewMotzkinStep.level.dx = 1 := by rfl
@[simp] theorem SkewMotzkinStep.dx_left : SkewMotzkinStep.left.dx = -1 := by rfl

@[simp] theorem SkewMotzkinStep.dy_up : SkewMotzkinStep.up.dy = 1 := by rfl
@[simp] theorem SkewMotzkinStep.dy_down : SkewMotzkinStep.down.dy = -1 := by rfl
@[simp] theorem SkewMotzkinStep.dy_level : SkewMotzkinStep.level.dy = 0 := by rfl
@[simp] theorem SkewMotzkinStep.dy_left : SkewMotzkinStep.left.dy = -1 := by rfl

/-- The four layers of states in Figure 1 (`schoas`, `main.tex:127-215`):
`f` (initial or reached by an up-step), `g` (down-step), `h` (level/blue step),
and `k` (left/red step). -/
inductive Layer : Type
  | f
  | g
  | h
  | k
  deriving DecidableEq, Repr

/-- Step-to-layer assignment for a nonempty path's final step. -/
def SkewMotzkinStep.toLayer : SkewMotzkinStep → Layer
  | .up => .f
  | .down => .g
  | .level => .h
  | .left => .k

@[simp] theorem SkewMotzkinStep.toLayer_up : SkewMotzkinStep.up.toLayer = .f := by rfl
@[simp] theorem SkewMotzkinStep.toLayer_down : SkewMotzkinStep.down.toLayer = .g := by rfl
@[simp] theorem SkewMotzkinStep.toLayer_level : SkewMotzkinStep.level.toLayer = .h := by rfl
@[simp] theorem SkewMotzkinStep.toLayer_left : SkewMotzkinStep.left.toLayer = .k := by rfl

/-- Apply a single step to a lattice point. -/
def stepPoint (p : ℤ × ℤ) (s : SkewMotzkinStep) : ℤ × ℤ :=
  (p.1 + s.dx, p.2 + s.dy)

@[simp] theorem stepPoint_apply (p : ℤ × ℤ) (s : SkewMotzkinStep) :
    stepPoint p s = (p.1 + s.dx, p.2 + s.dy) := by rfl

/-- The list of lattice points visited by a step sequence starting from `p`. -/
def walkPointsFrom : ℤ × ℤ → List SkewMotzkinStep → List (ℤ × ℤ)
  | p, [] => [p]
  | p, s :: rest => p :: walkPointsFrom (stepPoint p s) rest

@[simp] theorem walkPointsFrom_nil (p : ℤ × ℤ) : walkPointsFrom p [] = [p] := by rfl
@[simp] theorem walkPointsFrom_cons (p : ℤ × ℤ) (s : SkewMotzkinStep)
    (rest : List SkewMotzkinStep) :
    walkPointsFrom p (s :: rest) = p :: walkPointsFrom (stepPoint p s) rest := by rfl

/-- The list of lattice points visited by a step sequence starting at `(0, 0)`. -/
def walkPoints (w : List SkewMotzkinStep) : List (ℤ × ℤ) :=
  walkPointsFrom (0, 0) w

theorem walkPoints_def (w : List SkewMotzkinStep) :
    walkPoints w = walkPointsFrom (0, 0) w := by rfl

/-- The final lattice point reached by a step sequence starting from `p`. -/
def endPointFrom : ℤ × ℤ → List SkewMotzkinStep → ℤ × ℤ
  | p, [] => p
  | p, s :: rest => endPointFrom (stepPoint p s) rest

@[simp] theorem endPointFrom_nil (p : ℤ × ℤ) : endPointFrom p [] = p := by rfl
@[simp] theorem endPointFrom_cons (p : ℤ × ℤ) (s : SkewMotzkinStep)
    (rest : List SkewMotzkinStep) :
    endPointFrom p (s :: rest) = endPointFrom (stepPoint p s) rest := by rfl

/-- The final lattice point reached by a step sequence starting from `(0, 0)`. -/
def endPoint (w : List SkewMotzkinStep) : ℤ × ℤ :=
  endPointFrom (0, 0) w

theorem endPoint_def (w : List SkewMotzkinStep) :
    endPoint w = endPointFrom (0, 0) w := by rfl

@[simp] theorem endPoint_nil : endPoint [] = (0, 0) := by rfl

theorem endPointFrom_append (p : ℤ × ℤ) (w₁ w₂ : List SkewMotzkinStep) :
    endPointFrom p (w₁ ++ w₂) = endPointFrom (endPointFrom p w₁) w₂ := by
  induction w₁ generalizing p with
  | nil => rfl
  | cons s rest ih => simp [ih]

@[simp] theorem endPoint_append_singleton (w : List SkewMotzkinStep) (s : SkewMotzkinStep) :
    endPoint (w ++ [s]) = stepPoint (endPoint w) s := by
  simp [endPoint, endPointFrom_append]

theorem walkPointsFrom_append_singleton (p : ℤ × ℤ) (w : List SkewMotzkinStep)
    (s : SkewMotzkinStep) :
    walkPointsFrom p (w ++ [s]) = walkPointsFrom p w ++ [stepPoint (endPointFrom p w) s] := by
  induction w generalizing p with
  | nil => simp
  | cons t rest ih => simp [ih]

@[simp] theorem walkPoints_append_singleton (w : List SkewMotzkinStep) (s : SkewMotzkinStep) :
    walkPoints (w ++ [s]) = walkPoints w ++ [stepPoint (endPoint w) s] :=
  walkPointsFrom_append_singleton (0, 0) w s

theorem endPointFrom_mem_walkPointsFrom (p : ℤ × ℤ) (w : List SkewMotzkinStep) :
    endPointFrom p w ∈ walkPointsFrom p w := by
  induction w generalizing p with
  | nil => simp
  | cons s rest ih => simp [ih]

theorem endPoint_mem_walkPoints (w : List SkewMotzkinStep) :
    endPoint w ∈ walkPoints w :=
  endPointFrom_mem_walkPointsFrom (0, 0) w

/-- No adjacent `(up, left)` or `(left, up)` steps occur in `w`. -/
def NoUpLeftAdjacent : List SkewMotzkinStep → Prop
  | [] => True
  | [_] => True
  | s₁ :: s₂ :: rest =>
      ¬ (s₁ = .up ∧ s₂ = .left) ∧ ¬ (s₁ = .left ∧ s₂ = .up) ∧ NoUpLeftAdjacent (s₂ :: rest)

@[simp] theorem noUpLeftAdjacent_nil : NoUpLeftAdjacent [] := by trivial
@[simp] theorem noUpLeftAdjacent_singleton (s : SkewMotzkinStep) :
    NoUpLeftAdjacent [s] := by trivial
@[simp] theorem noUpLeftAdjacent_cons_cons (s₁ s₂ : SkewMotzkinStep)
    (rest : List SkewMotzkinStep) :
    NoUpLeftAdjacent (s₁ :: s₂ :: rest) ↔
      ¬ (s₁ = .up ∧ s₂ = .left) ∧ ¬ (s₁ = .left ∧ s₂ = .up) ∧ NoUpLeftAdjacent (s₂ :: rest) := by
  rfl

instance instDecidableNoUpLeftAdjacent : DecidablePred NoUpLeftAdjacent := fun w => by
  induction w with
  | nil => exact isTrue noUpLeftAdjacent_nil
  | cons s₁ rest ih =>
    cases rest with
    | nil => exact isTrue (noUpLeftAdjacent_singleton s₁)
    | cons s₂ rest' =>
      let _ := ih
      exact decidable_of_iff' _ (noUpLeftAdjacent_cons_cons s₁ s₂ rest')

private theorem diag_mono_of_mem_walkPointsFrom {p q : ℤ × ℤ} {w : List SkewMotzkinStep}
    (hq : q ∈ walkPointsFrom p w) : p.1 - p.2 ≤ q.1 - q.2 := by
  induction w generalizing p with
  | nil =>
    simp only [walkPointsFrom_nil, List.mem_singleton] at hq
    subst hq; exact le_rfl
  | cons s rest ih =>
    simp only [walkPointsFrom_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact le_rfl
    · have h1 := ih hq
      cases s <;> simp [stepPoint] at h1 ⊢ <;> omega

private theorem y_gt_of_mem_walkPointsFrom_up {p q : ℤ × ℤ} {w : List SkewMotzkinStep}
    (hno : NoUpLeftAdjacent (.up :: w)) (hq : q ∈ walkPointsFrom (stepPoint p .up) w)
    (hdiag : q.1 - q.2 = p.1 - p.2) : p.2 < q.2 := by
  induction w generalizing p with
  | nil =>
    simp only [walkPointsFrom_nil, List.mem_singleton] at hq
    subst hq; simp [stepPoint]
  | cons s rest ih =>
    simp only [walkPointsFrom_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simp [stepPoint]
    · simp only [noUpLeftAdjacent_cons_cons] at hno
      cases s with
      | up =>
        have hdiag' : q.1 - q.2 = (stepPoint p .up).1 - (stepPoint p .up).2 := by
          simp [stepPoint] at hdiag ⊢; omega
        have hlt := ih hno.2.2 hq hdiag'
        simp [stepPoint] at hlt ⊢; omega
      | left => simp at hno
      | level =>
        have hmono := diag_mono_of_mem_walkPointsFrom hq
        simp [stepPoint] at hmono; omega
      | down =>
        have hmono := diag_mono_of_mem_walkPointsFrom hq
        simp [stepPoint] at hmono; omega

private theorem y_lt_of_mem_walkPointsFrom_left {p q : ℤ × ℤ} {w : List SkewMotzkinStep}
    (hno : NoUpLeftAdjacent (.left :: w)) (hq : q ∈ walkPointsFrom (stepPoint p .left) w)
    (hdiag : q.1 - q.2 = p.1 - p.2) : q.2 < p.2 := by
  induction w generalizing p with
  | nil =>
    simp only [walkPointsFrom_nil, List.mem_singleton] at hq
    subst hq; simp [stepPoint]
  | cons s rest ih =>
    simp only [walkPointsFrom_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simp [stepPoint]
    · simp only [noUpLeftAdjacent_cons_cons] at hno
      cases s with
      | left =>
        have hdiag' : q.1 - q.2 = (stepPoint p .left).1 - (stepPoint p .left).2 := by
          simp [stepPoint] at hdiag ⊢; omega
        have hlt := ih hno.2.2 hq hdiag'
        simp [stepPoint] at hlt ⊢; omega
      | up => simp at hno
      | level =>
        have hmono := diag_mono_of_mem_walkPointsFrom hq
        simp [stepPoint] at hmono; omega
      | down =>
        have hmono := diag_mono_of_mem_walkPointsFrom hq
        simp [stepPoint] at hmono; omega

private theorem nodup_walkPointsFrom_iff_noUpLeftAdjacent (p : ℤ × ℤ)
    (w : List SkewMotzkinStep) :
    (walkPointsFrom p w).Nodup ↔ NoUpLeftAdjacent w := by
  induction w generalizing p with
  | nil => simp
  | cons s rest ih =>
    constructor
    · intro hnd
      simp only [walkPointsFrom_cons, List.nodup_cons] at hnd
      have hrest : NoUpLeftAdjacent rest := (ih (stepPoint p s)).mp hnd.2
      cases rest with
      | nil => simp
      | cons s₂ rest' =>
        refine ⟨?_, ?_, hrest⟩
        · rintro ⟨rfl, rfl⟩
          apply hnd.1
          simp only [walkPointsFrom_cons, List.mem_cons]
          right
          have heq : stepPoint (stepPoint p .up) .left = p := by
            ext <;> simp [stepPoint]
          rw [heq]
          cases rest' <;> simp
        · rintro ⟨rfl, rfl⟩
          apply hnd.1
          simp only [walkPointsFrom_cons, List.mem_cons]
          right
          have heq : stepPoint (stepPoint p .left) .up = p := by
            ext <;> simp [stepPoint]
          rw [heq]
          cases rest' <;> simp
    · intro hno
      simp only [walkPointsFrom_cons, List.nodup_cons]
      have hrest : NoUpLeftAdjacent rest := by
        cases rest with
        | nil => trivial
        | cons s₂ rest' => exact hno.2.2
      refine ⟨?_, (ih (stepPoint p s)).mpr hrest⟩
      intro hmem
      cases s with
      | level =>
        have hmono := diag_mono_of_mem_walkPointsFrom hmem
        simp [stepPoint] at hmono
      | down =>
        have hmono := diag_mono_of_mem_walkPointsFrom hmem
        simp [stepPoint] at hmono; omega
      | up =>
        have hlt := y_gt_of_mem_walkPointsFrom_up hno hmem rfl
        omega
      | left =>
        have hlt := y_lt_of_mem_walkPointsFrom_left hno hmem rfl
        omega

/-- **Geometric equivalence (`main.tex:119-123`)**: a skew Motzkin step sequence starting at
`(0, 0)` visits no lattice point twice if and only if no `left` step immediately follows or
precedes an `up` step. -/
theorem nodup_walkPoints_iff_noUpLeftAdjacent (w : List SkewMotzkinStep) :
    (walkPoints w).Nodup ↔ NoUpLeftAdjacent w :=
  nodup_walkPointsFrom_iff_noUpLeftAdjacent (0, 0) w

/-- A step sequence stays in the upper half-plane `y ≥ 0`. -/
def IsNonNegHeight (w : List SkewMotzkinStep) : Prop :=
  ∀ p ∈ walkPoints w, 0 ≤ p.2

theorem isNonNegHeight_iff (w : List SkewMotzkinStep) :
    IsNonNegHeight w ↔ ∀ p ∈ walkPoints w, 0 ≤ p.2 := by rfl

instance instDecidableIsNonNegHeight : DecidablePred IsNonNegHeight := fun w =>
  decidable_of_iff' _ (isNonNegHeight_iff w)

/-- A step sequence is non-self-intersecting (visits every lattice point at most once). -/
def IsNonSelfIntersecting (w : List SkewMotzkinStep) : Prop :=
  (walkPoints w).Nodup

theorem isNonSelfIntersecting_iff (w : List SkewMotzkinStep) :
    IsNonSelfIntersecting w ↔ (walkPoints w).Nodup := by rfl

instance instDecidableIsNonSelfIntersecting : DecidablePred IsNonSelfIntersecting := fun w =>
  decidable_of_iff' _ (isNonSelfIntersecting_iff w)

/-- A **partial skew Motzkin path** (`main.tex:118-123`): stays on or above the `x`-axis and
does not intersect itself. -/
def IsPartialSkewMotzkin (w : List SkewMotzkinStep) : Prop :=
  IsNonNegHeight w ∧ IsNonSelfIntersecting w

theorem isPartialSkewMotzkin_iff (w : List SkewMotzkinStep) :
    IsPartialSkewMotzkin w ↔ IsNonNegHeight w ∧ IsNonSelfIntersecting w := by rfl

instance instDecidableIsPartialSkewMotzkin : DecidablePred IsPartialSkewMotzkin := fun w =>
  decidable_of_iff' _ (isPartialSkewMotzkin_iff w)

/-- A **skew Motzkin path** (`main.tex:84-87`): a partial skew Motzkin path returning to the
`x`-axis at the end. -/
def IsSkewMotzkin (w : List SkewMotzkinStep) : Prop :=
  IsPartialSkewMotzkin w ∧ (endPoint w).2 = 0

theorem isSkewMotzkin_iff (w : List SkewMotzkinStep) :
    IsSkewMotzkin w ↔ IsPartialSkewMotzkin w ∧ (endPoint w).2 = 0 := by rfl

instance instDecidableIsSkewMotzkin : DecidablePred IsSkewMotzkin := fun w =>
  decidable_of_iff' _ (isSkewMotzkin_iff w)

/-- The layer reached by `w` in the four-layer state diagram of Figure 1 (`main.tex:127-215`):
the empty path starts at layer `f`, and every nonempty path is in the layer of its final step. -/
def lastLayer (w : List SkewMotzkinStep) : Layer :=
  match w.getLast? with
  | none => .f
  | some s => s.toLayer

@[simp] theorem lastLayer_nil : lastLayer [] = .f := by rfl

@[simp] theorem lastLayer_append_singleton (w : List SkewMotzkinStep) (s : SkewMotzkinStep) :
    lastLayer (w ++ [s]) = s.toLayer := by
  simp [lastLayer]

/-- The height of a path: the maximum `y`-coordinate attained along `walkPoints w`. -/
def pathHeight (w : List SkewMotzkinStep) : ℕ :=
  (walkPoints w).foldr (fun p acc => max p.2.toNat acc) 0

@[simp] theorem pathHeight_nil : pathHeight [] = 0 := by rfl

private theorem foldr_max_le_iff (l : List (ℤ × ℤ)) (H : ℕ) :
    l.foldr (fun p acc => max p.2.toNat acc) 0 ≤ H ↔ ∀ p ∈ l, p.2.toNat ≤ H := by
  induction l with
  | nil => simp
  | cons p rest ih => simp [ih]

theorem pathHeight_le_iff {w : List SkewMotzkinStep} (hnn : IsNonNegHeight w) (H : ℕ) :
    pathHeight w ≤ H ↔ ∀ p ∈ walkPoints w, p.2 ≤ (H : ℤ) := by
  rw [pathHeight, foldr_max_le_iff]
  constructor
  · intro h p hp
    have hp0 := hnn p hp
    have := h p hp
    omega
  · intro h p hp
    have := h p hp
    omega

theorem pathHeight_append_singleton (w : List SkewMotzkinStep) (s : SkewMotzkinStep) :
    pathHeight (w ++ [s]) = max (pathHeight w) (stepPoint (endPoint w) s).2.toNat := by
  unfold pathHeight
  rw [walkPoints_append_singleton]
  induction walkPoints w with
  | nil => simp
  | cons p rest ih =>
    simp only [List.cons_append, List.foldr_cons, ih]
    omega

theorem endY_le_pathHeight {w : List SkewMotzkinStep} (hnn : IsNonNegHeight w) :
    (endPoint w).2 ≤ (pathHeight w : ℤ) :=
  (pathHeight_le_iff hnn (pathHeight w)).mp le_rfl (endPoint w) (endPoint_mem_walkPoints w)

theorem pathHeight_le_length {w : List SkewMotzkinStep} (hnn : IsNonNegHeight w) :
    pathHeight w ≤ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w s ih =>
    have hnn_w : IsNonNegHeight w := fun p hp =>
      hnn p (by rw [walkPoints_append_singleton]; exact List.mem_append_left _ hp)
    have hle := ih hnn_w
    have hend := endY_le_pathHeight hnn_w
    rw [pathHeight_append_singleton, List.length_append, List.length_singleton]
    have hstep : (stepPoint (endPoint w) s).2.toNat ≤ w.length + 1 := by
      cases s <;> simp [stepPoint] <;> omega
    omega

/-- Number of flat (`level`) steps in `w`. -/
def flatCount (w : List SkewMotzkinStep) : ℕ :=
  w.count .level

/-- Number of left (`left`, red) steps in `w`. -/
def leftCount (w : List SkewMotzkinStep) : ℕ :=
  w.count .left

@[simp] theorem flatCount_nil : flatCount [] = 0 := by rfl
@[simp] theorem leftCount_nil : leftCount [] = 0 := by rfl

@[simp] theorem flatCount_append_singleton (w : List SkewMotzkinStep) (s : SkewMotzkinStep) :
    flatCount (w ++ [s]) = flatCount w + if s = .level then 1 else 0 := by
  unfold flatCount
  rw [List.count_append, List.count_singleton]
  split_ifs <;> simp_all

@[simp] theorem leftCount_append_singleton (w : List SkewMotzkinStep) (s : SkewMotzkinStep) :
    leftCount (w ++ [s]) = leftCount w + if s = .left then 1 else 0 := by
  unfold leftCount
  rw [List.count_append, List.count_singleton]
  split_ifs <;> simp_all

/-! ### Transition Characterization for Right-Extension (`w ++ [s]`) -/

private theorem noUpLeftAdjacent_append_singleton (w : List SkewMotzkinStep)
    (s : SkewMotzkinStep) :
    NoUpLeftAdjacent (w ++ [s]) ↔
      NoUpLeftAdjacent w ∧
        (match w.getLast? with
         | none => True
         | some last => ¬ (last = .up ∧ s = .left) ∧ ¬ (last = .left ∧ s = .up)) := by
  induction w with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest' =>
      simp only [List.cons_append, noUpLeftAdjacent_cons_cons, List.getLast?_cons_cons] at ih ⊢
      rw [ih]
      tauto

/-- A step `s` is allowed after layer `l` in the four-layer state diagram (Figure 1,
`main.tex:127-215`): an `up` step cannot follow layer `k` (a left step), and a `left` step cannot
follow layer `f` (an up step, or the empty path at level `0`). -/
def layerAllowsStep (l : Layer) (s : SkewMotzkinStep) : Prop :=
  match l, s with
  | .k, .up => False
  | .f, .left => False
  | _, _ => True

theorem layerAllowsStep_iff (l : Layer) (s : SkewMotzkinStep) :
    layerAllowsStep l s ↔ ¬ (l = .k ∧ s = .up) ∧ ¬ (l = .f ∧ s = .left) := by
  cases l <;> cases s <;> simp [layerAllowsStep]

instance instDecidableLayerAllowsStep (l : Layer) (s : SkewMotzkinStep) :
    Decidable (layerAllowsStep l s) :=
  decidable_of_iff' _ (layerAllowsStep_iff l s)

/-- **State-diagram right-extension equivalence (Figure 1, `main.tex:127-215`)**:
appending a step `s` to a partial skew Motzkin path `w` yields a partial skew Motzkin path if and
only if the new endpoint stays at `y ≥ 0` and the transition `(lastLayer w, s)` is an edge of the
four-layer automaton. -/
theorem isPartialSkewMotzkin_append_singleton_iff (w : List SkewMotzkinStep)
    (s : SkewMotzkinStep) :
    IsPartialSkewMotzkin (w ++ [s]) ↔
      IsPartialSkewMotzkin w ∧ 0 ≤ (stepPoint (endPoint w) s).2 ∧
        layerAllowsStep (lastLayer w) s := by
  have hnn_iff : IsNonNegHeight (w ++ [s]) ↔
      IsNonNegHeight w ∧ 0 ≤ (stepPoint (endPoint w) s).2 := by
    simp only [IsNonNegHeight, walkPoints_append_singleton, List.mem_append, List.mem_singleton]
    constructor
    · intro h
      exact ⟨fun p hp => h p (Or.inl hp), h _ (Or.inr rfl)⟩
    · rintro ⟨h1, h2⟩ p (hp | rfl)
      · exact h1 p hp
      · exact h2
  have hnsi_iff : IsNonSelfIntersecting (w ++ [s]) ↔
      NoUpLeftAdjacent w ∧
        (match w.getLast? with
         | none => True
         | some last => ¬ (last = .up ∧ s = .left) ∧ ¬ (last = .left ∧ s = .up)) := by
    rw [IsNonSelfIntersecting, nodup_walkPoints_iff_noUpLeftAdjacent,
      noUpLeftAdjacent_append_singleton]
  have hw_nsi : IsNonSelfIntersecting w ↔ NoUpLeftAdjacent w :=
    nodup_walkPoints_iff_noUpLeftAdjacent w
  rw [IsPartialSkewMotzkin, IsPartialSkewMotzkin, hnn_iff, hnsi_iff, hw_nsi]
  cases hlast : w.getLast? with
  | none =>
    have hw_nil : w = [] := List.getLast?_eq_none_iff.mp hlast
    subst hw_nil
    cases s <;> simp [lastLayer, layerAllowsStep, stepPoint]
  | some last =>
    have hll : lastLayer w = last.toLayer := by simp [lastLayer, hlast]
    rw [hll]
    cases last <;> cases s <;> simp [layerAllowsStep] <;> tauto

/-! ### Finite Sets of Paths and Exact Counts -/

/-- All step sequences of length `n`. -/
def allStepLists : ℕ → Finset (List SkewMotzkinStep)
  | 0 => {[]}
  | n + 1 =>
      (allStepLists n).biUnion fun w =>
        {w ++ [.up], w ++ [.down], w ++ [.level], w ++ [.left]}

theorem mem_allStepLists_iff {n : ℕ} {w : List SkewMotzkinStep} :
    w ∈ allStepLists n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [allStepLists]
  | succ n ih =>
    simp only [allStepLists, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨w', hw', rfl | rfl | rfl | rfl⟩ <;> simp [ih.mp hw']
    · intro hlen
      cases w using List.reverseRecOn with
      | nil => simp at hlen
      | append_singleton w' s =>
        refine ⟨w', ih.mpr (by simpa using hlen), ?_⟩
        cases s <;> simp

/-- A partial skew Motzkin path in layer `l` ending at height `j`. -/
def IsLayerPath (w : List SkewMotzkinStep) (l : Layer) (j : ℕ) : Prop :=
  IsPartialSkewMotzkin w ∧ lastLayer w = l ∧ (endPoint w).2 = (j : ℤ)

theorem isLayerPath_iff (w : List SkewMotzkinStep) (l : Layer) (j : ℕ) :
    IsLayerPath w l j ↔ IsPartialSkewMotzkin w ∧ lastLayer w = l ∧ (endPoint w).2 = (j : ℤ) := by
  rfl

instance instDecidableIsLayerPath (l : Layer) (j : ℕ) :
    DecidablePred (fun w => IsLayerPath w l j) := fun w =>
  decidable_of_iff' _ (isLayerPath_iff w l j)

/-- The finite set of all partial skew Motzkin paths of length `n` in layer `l` ending at
height `j`. -/
def layerPaths (n : ℕ) (l : Layer) (j : ℕ) : Finset (List SkewMotzkinStep) :=
  (allStepLists n).filter fun w => IsLayerPath w l j

/-- The finite set of all partial skew Motzkin paths of length `n` ending at height `j`. -/
def partialSkewMotzkinPaths (n j : ℕ) : Finset (List SkewMotzkinStep) :=
  (allStepLists n).filter fun w => IsPartialSkewMotzkin w ∧ (endPoint w).2 = (j : ℤ)

/-- The finite set of all partial skew Motzkin paths of length `n` (any ending height). -/
def allPartialSkewMotzkinPaths (n : ℕ) : Finset (List SkewMotzkinStep) :=
  (allStepLists n).filter IsPartialSkewMotzkin

/-- The finite set of all skew Motzkin paths of length `n` (returning to height `0`). -/
def skewMotzkinPaths (n : ℕ) : Finset (List SkewMotzkinStep) :=
  (allStepLists n).filter IsSkewMotzkin

/-- Exact counts of partial skew Motzkin paths of length `n` ending at level `j` in each of the
four layers `f`, `g`, `h`, `k` (`main.tex:224-231`). -/
def fCount (n j : ℕ) : ℕ := (layerPaths n .f j).card
/-- Exact count of partial skew Motzkin paths of length `n` ending at level `j` in layer `g`. -/
def gCount (n j : ℕ) : ℕ := (layerPaths n .g j).card
/-- Exact count of partial skew Motzkin paths of length `n` ending at level `j` in layer `h`. -/
def hCount (n j : ℕ) : ℕ := (layerPaths n .h j).card
/-- Exact count of partial skew Motzkin paths of length `n` ending at level `j` in layer `k`. -/
def kCount (n j : ℕ) : ℕ := (layerPaths n .k j).card

/-- Number of partial skew Motzkin paths of length `n` ending at level `j`. -/
def partialSkewMotzkinCount (n j : ℕ) : ℕ := (partialSkewMotzkinPaths n j).card

/-- Number of skew Motzkin paths of length `n` (returning to the `x`-axis). -/
def skewMotzkinCount (n : ℕ) : ℕ := (skewMotzkinPaths n).card

/-- Total number of partial skew Motzkin paths of length `n` (ending at any level). -/
def allPartialSkewMotzkinCount (n : ℕ) : ℕ := (allPartialSkewMotzkinPaths n).card

theorem mem_layerPaths_iff {n j : ℕ} {l : Layer} {w : List SkewMotzkinStep} :
    w ∈ layerPaths n l j ↔ w.length = n ∧ IsLayerPath w l j := by
  simp [layerPaths, mem_allStepLists_iff]

theorem skewMotzkinPaths_eq_partialZero (n : ℕ) :
    skewMotzkinPaths n = partialSkewMotzkinPaths n 0 := by
  ext w; simp [skewMotzkinPaths, partialSkewMotzkinPaths, isSkewMotzkin_iff]

theorem skewMotzkinCount_eq_partialZero (n : ℕ) :
    skewMotzkinCount n = partialSkewMotzkinCount n 0 := by
  rw [skewMotzkinCount, partialSkewMotzkinCount, skewMotzkinPaths_eq_partialZero]

theorem partialSkewMotzkinCount_eq_sum (n j : ℕ) :
    partialSkewMotzkinCount n j = fCount n j + gCount n j + hCount n j + kCount n j := by
  unfold partialSkewMotzkinCount fCount gCount hCount kCount
  have hunion : partialSkewMotzkinPaths n j =
      ((layerPaths n .f j ∪ layerPaths n .g j) ∪ layerPaths n .h j) ∪ layerPaths n .k j := by
    ext w
    simp only [partialSkewMotzkinPaths, Finset.mem_union, Finset.mem_filter,
      mem_allStepLists_iff, mem_layerPaths_iff, isLayerPath_iff]
    constructor
    · rintro ⟨hw, hp, hy⟩
      cases hll : lastLayer w <;> simp [hw, hp, hy]
    · rintro (((⟨hw, hp, _, hy⟩ | ⟨hw, hp, _, hy⟩) | ⟨hw, hp, _, hy⟩) | ⟨hw, hp, _, hy⟩) <;>
        exact ⟨hw, hp, hy⟩
  have hdisj : ∀ l₁ l₂ : Layer, l₁ ≠ l₂ → Disjoint (layerPaths n l₁ j) (layerPaths n l₂ j) := by
    intro l₁ l₂ hne
    rw [Finset.disjoint_left]
    intro w h₁ h₂
    rw [mem_layerPaths_iff] at h₁ h₂
    exact hne (h₁.2.2.1.symm.trans h₂.2.2.1)
  rw [hunion, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint]
  · exact hdisj .f .g (by decide)
  · simp [hdisj .f .h (by decide), hdisj .g .h (by decide)]
  · simp [hdisj .f .k (by decide), hdisj .g .k (by decide), hdisj .h .k (by decide)]

theorem allPartialSkewMotzkinCount_eq_sum_range (n : ℕ) :
    allPartialSkewMotzkinCount n = ∑ j ∈ Finset.range (n + 1), partialSkewMotzkinCount n j := by
  unfold allPartialSkewMotzkinCount partialSkewMotzkinCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext w
    simp only [allPartialSkewMotzkinPaths, partialSkewMotzkinPaths, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_filter, mem_allStepLists_iff]
    constructor
    · rintro ⟨hlen, hp⟩
      have h0 : 0 ≤ (endPoint w).2 := hp.1 (endPoint w) (endPoint_mem_walkPoints w)
      have hle : (endPoint w).2 ≤ (n : ℤ) := by
        calc (endPoint w).2 ≤ (pathHeight w : ℤ) := endY_le_pathHeight hp.1
          _ ≤ (w.length : ℤ) := by exact_mod_cast pathHeight_le_length hp.1
          _ = (n : ℤ) := by rw [hlen]
      refine ⟨(endPoint w).2.toNat, by omega, hlen, hp, by omega⟩
    · rintro ⟨j, _, hlen, hp, _⟩
      exact ⟨hlen, hp⟩
  · intro j₁ _ j₂ _ hne
    change Disjoint (partialSkewMotzkinPaths n j₁) (partialSkewMotzkinPaths n j₂)
    rw [Finset.disjoint_left]
    intro w h₁ h₂
    simp only [partialSkewMotzkinPaths, Finset.mem_filter] at h₁ h₂
    exact hne (by omega)

theorem layerPaths_eq_empty_of_lt {n j : ℕ} (l : Layer) (hj : n < j) :
    layerPaths n l j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [mem_layerPaths_iff] at hw
  have hy : (endPoint w).2 = (j : ℤ) := hw.2.2.2
  have hle : (endPoint w).2 ≤ (n : ℤ) := by
    calc (endPoint w).2 ≤ (pathHeight w : ℤ) := endY_le_pathHeight hw.2.1.1
      _ ≤ (w.length : ℤ) := by exact_mod_cast pathHeight_le_length hw.2.1.1
      _ = (n : ℤ) := by rw [hw.1]
  omega

theorem fCount_eq_zero_of_lt {n j : ℕ} (hj : n < j) : fCount n j = 0 := by
  simp [fCount, layerPaths_eq_empty_of_lt .f hj]

theorem gCount_eq_zero_of_lt {n j : ℕ} (hj : n < j) : gCount n j = 0 := by
  simp [gCount, layerPaths_eq_empty_of_lt .g hj]

theorem hCount_eq_zero_of_lt {n j : ℕ} (hj : n < j) : hCount n j = 0 := by
  simp [hCount, layerPaths_eq_empty_of_lt .h hj]

theorem kCount_eq_zero_of_lt {n j : ℕ} (hj : n < j) : kCount n j = 0 := by
  simp [kCount, layerPaths_eq_empty_of_lt .k hj]

/-! ### Weighted Counts and Bounded-Height Counts -/

/-- Weighted sum over partial skew Motzkin paths of length `n` in layer `l` ending at level `j`,
marking flat steps by `t` and left (red) steps by `w` (`main.tex:330-338`). -/
def layerWeighted {R : Type*} [CommSemiring R] (t w : R) (n : ℕ) (l : Layer) (j : ℕ) : R :=
  ∑ p ∈ layerPaths n l j, t ^ flatCount p * w ^ leftCount p

/-- Weighted counts for the four layers (`Section 3`, `main.tex:334-337`). -/
def fWeighted {R : Type*} [CommSemiring R] (t w : R) (n j : ℕ) : R := layerWeighted t w n .f j
/-- Weighted count for layer `g`. -/
def gWeighted {R : Type*} [CommSemiring R] (t w : R) (n j : ℕ) : R := layerWeighted t w n .g j
/-- Weighted count for layer `h`. -/
def hWeighted {R : Type*} [CommSemiring R] (t w : R) (n j : ℕ) : R := layerWeighted t w n .h j
/-- Weighted count for layer `k`. -/
def kWeighted {R : Type*} [CommSemiring R] (t w : R) (n j : ℕ) : R := layerWeighted t w n .k j

theorem layerWeighted_one_one {R : Type*} [CommSemiring R] (n : ℕ) (l : Layer) (j : ℕ) :
    layerWeighted (1 : R) (1 : R) n l j = ((layerPaths n l j).card : R) := by
  simp [layerWeighted]

theorem layerWeighted_eq_zero_of_lt {R : Type*} [CommSemiring R] (t w : R)
    {n j : ℕ} (l : Layer) (hj : n < j) :
    layerWeighted t w n l j = 0 := by
  simp [layerWeighted, layerPaths_eq_empty_of_lt l hj]

/-- Partial skew Motzkin paths of length `n` in layer `l` ending at height `j` with height `≤ H`
(`Section 5`, `main.tex:380-390`). -/
def boundedLayerPaths (H n : ℕ) (l : Layer) (j : ℕ) : Finset (List SkewMotzkinStep) :=
  (layerPaths n l j).filter fun w => pathHeight w ≤ H

theorem mem_boundedLayerPaths_iff {H n j : ℕ} {l : Layer} {w : List SkewMotzkinStep} :
    w ∈ boundedLayerPaths H n l j ↔ w.length = n ∧ IsLayerPath w l j ∧ pathHeight w ≤ H := by
  simp only [boundedLayerPaths, Finset.mem_filter, mem_layerPaths_iff, and_assoc]

/-- Exact bounded-height counts for the four layers (`main.tex:384-388`). -/
def fBoundedCount (H n j : ℕ) : ℕ := (boundedLayerPaths H n .f j).card
/-- Bounded-height count for layer `g`. -/
def gBoundedCount (H n j : ℕ) : ℕ := (boundedLayerPaths H n .g j).card
/-- Bounded-height count for layer `h`. -/
def hBoundedCount (H n j : ℕ) : ℕ := (boundedLayerPaths H n .h j).card
/-- Bounded-height count for layer `k`. -/
def kBoundedCount (H n j : ℕ) : ℕ := (boundedLayerPaths H n .k j).card

/-- Skew Motzkin paths of length `n` with height `≤ H`. -/
def boundedSkewMotzkinPaths (H n : ℕ) : Finset (List SkewMotzkinStep) :=
  (skewMotzkinPaths n).filter fun w => pathHeight w ≤ H

/-- Number of skew Motzkin paths of length `n` with height `≤ H` (`[z^n] s[H]`, `main.tex:390`). -/
def boundedSkewMotzkinCount (H n : ℕ) : ℕ := (boundedSkewMotzkinPaths H n).card

/-- Number of skew Motzkin paths of length `n` with height `> H` (`[z^n] s[>H]`,
`main.tex:414`). -/
def gtHeightSkewMotzkinCount (H n : ℕ) : ℕ :=
  ((skewMotzkinPaths n).filter fun w => H < pathHeight w).card

/-- Sum of heights of all skew Motzkin paths of length `n`. -/
def totalHeightSum (n : ℕ) : ℕ :=
  ∑ w ∈ skewMotzkinPaths n, pathHeight w

/-- Average height of a skew Motzkin path of length `n` (`main.tex:455-458`). -/
noncomputable def avgHeight (n : ℕ) : ℝ :=
  (totalHeightSum n : ℝ) / (skewMotzkinCount n : ℝ)

theorem avgHeight_def (n : ℕ) :
    avgHeight n = (totalHeightSum n : ℝ) / (skewMotzkinCount n : ℝ) := by rfl

theorem boundedSkewMotzkinCount_eq_sum (H n : ℕ) :
    boundedSkewMotzkinCount H n =
      fBoundedCount H n 0 + gBoundedCount H n 0 + hBoundedCount H n 0 + kBoundedCount H n 0 := by
  unfold boundedSkewMotzkinCount fBoundedCount gBoundedCount hBoundedCount kBoundedCount
  have hunion : boundedSkewMotzkinPaths H n =
      ((boundedLayerPaths H n .f 0 ∪ boundedLayerPaths H n .g 0) ∪ boundedLayerPaths H n .h 0) ∪
        boundedLayerPaths H n .k 0 := by
    ext w
    simp only [boundedSkewMotzkinPaths, skewMotzkinPaths, Finset.mem_union, Finset.mem_filter,
      mem_allStepLists_iff, isSkewMotzkin_iff, mem_boundedLayerPaths_iff, isLayerPath_iff]
    constructor
    · rintro ⟨⟨hw, hp, hy⟩, hH⟩
      cases hll : lastLayer w <;> simp [hw, hp, hy, hH]
    · rintro (((⟨hw, ⟨hp, _, hy⟩, hH⟩ | ⟨hw, ⟨hp, _, hy⟩, hH⟩) | ⟨hw, ⟨hp, _, hy⟩, hH⟩) |
        ⟨hw, ⟨hp, _, hy⟩, hH⟩) <;>
        exact ⟨⟨hw, hp, hy⟩, hH⟩
  have hdisj : ∀ l₁ l₂ : Layer, l₁ ≠ l₂ →
      Disjoint (boundedLayerPaths H n l₁ 0) (boundedLayerPaths H n l₂ 0) := by
    intro l₁ l₂ hne
    rw [Finset.disjoint_left]
    intro w h₁ h₂
    rw [mem_boundedLayerPaths_iff] at h₁ h₂
    exact hne (h₁.2.1.2.1.symm.trans h₂.2.1.2.1)
  rw [hunion, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint]
  · exact hdisj .f .g (by decide)
  · simp [hdisj .f .h (by decide), hdisj .g .h (by decide)]
  · simp [hdisj .f .k (by decide), hdisj .g .k (by decide), hdisj .h .k (by decide)]

theorem boundedSkewMotzkinCount_add_gtHeight (H n : ℕ) :
    boundedSkewMotzkinCount H n + gtHeightSkewMotzkinCount H n = skewMotzkinCount n := by
  unfold boundedSkewMotzkinCount gtHeightSkewMotzkinCount skewMotzkinCount boundedSkewMotzkinPaths
  have hdisj : Disjoint ((skewMotzkinPaths n).filter fun w => pathHeight w ≤ H)
      ((skewMotzkinPaths n).filter fun w => H < pathHeight w) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext w
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    by_cases hle : pathHeight w ≤ H
    · exact Or.inl ⟨h, hle⟩
    · exact Or.inr ⟨h, by omega⟩

theorem gtHeightSkewMotzkinCount_eq_sub (H n : ℕ) :
    gtHeightSkewMotzkinCount H n = skewMotzkinCount n - boundedSkewMotzkinCount H n := by
  have := boundedSkewMotzkinCount_add_gtHeight H n
  omega

theorem gtHeightSkewMotzkinCount_eq_zero_of_ge {H n : ℕ} (hHn : n ≤ H) :
    gtHeightSkewMotzkinCount H n = 0 := by
  unfold gtHeightSkewMotzkinCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw
  simp only [skewMotzkinPaths, Finset.mem_filter, mem_allStepLists_iff] at hw
  have hle := pathHeight_le_length hw.2.1.1
  omega

theorem totalHeightSum_eq_sum_gtHeight (n : ℕ) :
    totalHeightSum n = ∑ H ∈ Finset.range n, gtHeightSkewMotzkinCount H n := by
  unfold totalHeightSum gtHeightSkewMotzkinCount
  have hcard : ∀ H : ℕ, ((skewMotzkinPaths n).filter fun w => H < pathHeight w).card =
      ∑ w ∈ skewMotzkinPaths n, if H < pathHeight w then 1 else 0 := by
    intro H; rw [Finset.card_filter]
  simp_rw [hcard]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw => ?_
  simp only [skewMotzkinPaths, Finset.mem_filter, mem_allStepLists_iff] at hw
  have hle : pathHeight w ≤ n := by rw [← hw.1]; exact pathHeight_le_length hw.2.1.1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  have hfilt : (Finset.range n).filter (fun H => H < pathHeight w) =
      Finset.range (pathHeight w) := by
    ext H; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt, Finset.card_range]

/-! ### Exact Bijections & Recurrences for Sections 2, 3, and 5 -/

private theorem snoc_inj (s : SkewMotzkinStep) :
    Function.Injective (fun w : List SkewMotzkinStep => w ++ [s]) :=
  fun _ _ h => (List.append_inj_left' h rfl)

private theorem layerPaths_succ_eq_image (n j : ℕ) (s : SkewMotzkinStep) :
    layerPaths (n + 1) s.toLayer j =
      ((allStepLists n).filter fun w =>
        IsPartialSkewMotzkin w ∧ (endPoint w).2 + s.dy = (j : ℤ) ∧
          layerAllowsStep (lastLayer w) s).image (fun w => w ++ [s]) := by
  ext u
  simp only [mem_layerPaths_iff, isLayerPath_iff, Finset.mem_image, Finset.mem_filter,
    mem_allStepLists_iff]
  constructor
  · rintro ⟨hlen, hp, hll, hy⟩
    cases u using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton w s' =>
      rw [lastLayer_append_singleton] at hll
      have hs : s' = s := by cases s' <;> cases s <;> simp_all
      subst hs
      rw [isPartialSkewMotzkin_append_singleton_iff] at hp
      rw [endPoint_append_singleton, stepPoint_apply] at hy
      exact ⟨w, ⟨by simpa using hlen, hp.1, hy, hp.2.2⟩, rfl⟩
  · rintro ⟨w, ⟨hlen, hp, hy, hall⟩, rfl⟩
    refine ⟨by simp [hlen], ?_, lastLayer_append_singleton w s, ?_⟩
    · rw [isPartialSkewMotzkin_append_singleton_iff]
      refine ⟨hp, ?_, hall⟩
      simp [stepPoint, hy]
    · simp [stepPoint, hy]

private theorem boundedLayerPaths_succ_eq_image (H n j : ℕ) (s : SkewMotzkinStep) (hjH : j ≤ H) :
    boundedLayerPaths H (n + 1) s.toLayer j =
      ((allStepLists n).filter fun w =>
        IsPartialSkewMotzkin w ∧ pathHeight w ≤ H ∧ (endPoint w).2 + s.dy = (j : ℤ) ∧
          layerAllowsStep (lastLayer w) s).image (fun w => w ++ [s]) := by
  ext u
  simp only [mem_boundedLayerPaths_iff, isLayerPath_iff, Finset.mem_image, Finset.mem_filter,
    mem_allStepLists_iff]
  constructor
  · rintro ⟨hlen, ⟨hp, hll, hy⟩, hH⟩
    cases u using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton w s' =>
      rw [lastLayer_append_singleton] at hll
      have hs : s' = s := by cases s' <;> cases s <;> simp_all
      subst hs
      rw [isPartialSkewMotzkin_append_singleton_iff] at hp
      rw [endPoint_append_singleton, stepPoint_apply] at hy
      rw [pathHeight_append_singleton] at hH
      exact ⟨w, ⟨by simpa using hlen, hp.1, le_trans (le_max_left _ _) hH, hy, hp.2.2⟩, rfl⟩
  · rintro ⟨w, ⟨hlen, hp, hHw, hy, hall⟩, rfl⟩
    refine ⟨by simp [hlen], ⟨?_, lastLayer_append_singleton w s, ?_⟩, ?_⟩
    · rw [isPartialSkewMotzkin_append_singleton_iff]
      exact ⟨hp, by simp [stepPoint, hy], hall⟩
    · simp [stepPoint, hy]
    · rw [pathHeight_append_singleton]
      simp only [stepPoint_apply, hy]
      omega

private theorem layerWeighted_succ_of_step {R : Type*} [CommSemiring R] (t w : R)
    (n j : ℕ) (s : SkewMotzkinStep) :
    layerWeighted t w (n + 1) s.toLayer j =
      (if s = .level then t else 1) * (if s = .left then w else 1) *
        ∑ p ∈ (allStepLists n).filter (fun p =>
          IsPartialSkewMotzkin p ∧ (endPoint p).2 + s.dy = (j : ℤ) ∧
            layerAllowsStep (lastLayer p) s),
          t ^ flatCount p * w ^ leftCount p := by
  unfold layerWeighted
  rw [layerPaths_succ_eq_image, Finset.sum_image (fun _ _ _ _ h => snoc_inj s h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [flatCount_append_singleton, leftCount_append_singleton]
  cases s <;> simp [pow_succ] <;> ring

private theorem sum_filter_split_layers {R : Type*} [AddCommMonoid R] (n : ℕ)
    (P : List SkewMotzkinStep → Prop) [DecidablePred P]
    (g : List SkewMotzkinStep → R) :
    ∑ p ∈ (allStepLists n).filter P, g p =
      (∑ p ∈ (allStepLists n).filter (fun p => P p ∧ lastLayer p = .f), g p) +
      (∑ p ∈ (allStepLists n).filter (fun p => P p ∧ lastLayer p = .g), g p) +
      (∑ p ∈ (allStepLists n).filter (fun p => P p ∧ lastLayer p = .h), g p) +
      (∑ p ∈ (allStepLists n).filter (fun p => P p ∧ lastLayer p = .k), g p) := by
  have hunion : (allStepLists n).filter P =
      ((((allStepLists n).filter fun p => P p ∧ lastLayer p = .f) ∪
        ((allStepLists n).filter fun p => P p ∧ lastLayer p = .g)) ∪
        ((allStepLists n).filter fun p => P p ∧ lastLayer p = .h)) ∪
        ((allStepLists n).filter fun p => P p ∧ lastLayer p = .k) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ⟨h1, h2⟩; cases hll : lastLayer p <;> simp [h1, h2]
    · rintro (((⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) | ⟨h1, h2, _⟩) | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
  have hdisj : ∀ l₁ l₂ : Layer, l₁ ≠ l₂ →
      Disjoint ((allStepLists n).filter fun p => P p ∧ lastLayer p = l₁)
        ((allStepLists n).filter fun p => P p ∧ lastLayer p = l₂) := by
    intro l₁ l₂ hne
    rw [Finset.disjoint_left]
    intro p h₁ h₂
    simp only [Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.2.symm.trans h₂.2.2)
  rw [hunion, Finset.sum_union, Finset.sum_union, Finset.sum_union]
  · exact hdisj .f .g (by decide)
  · simp [hdisj .f .h (by decide), hdisj .g .h (by decide)]
  · simp [hdisj .f .k (by decide), hdisj .g .k (by decide), hdisj .h .k (by decide)]

/-! #### Section 3 weighted recurrences (`main.tex:334-337`) -/

private theorem layerPaths_zero_f_zero : layerPaths 0 .f 0 = {[]} := by
  ext p
  simp only [mem_layerPaths_iff, isLayerPath_iff, Finset.mem_singleton, List.length_eq_zero_iff]
  constructor
  · exact fun h => h.1
  · rintro rfl
    refine ⟨rfl, ⟨?_, ?_⟩, rfl, rfl⟩
    · simp [IsNonNegHeight, walkPoints]
    · simp [IsNonSelfIntersecting, walkPoints]

private theorem layerPaths_zero_ne_f (l : Layer) (hl : l ≠ .f) (j : ℕ) :
    layerPaths 0 l j = ∅ := by
  ext p
  simp only [mem_layerPaths_iff, isLayerPath_iff, Finset.notMem_empty, iff_false,
    List.length_eq_zero_iff]
  rintro ⟨rfl, _, hll, _⟩
  exact hl hll.symm

@[simp] theorem fWeighted_zero_zero {R : Type*} [CommSemiring R] (t w : R) :
    fWeighted t w 0 0 = 1 := by
  simp [fWeighted, layerWeighted, layerPaths_zero_f_zero]

@[simp] theorem fWeighted_zero_succ {R : Type*} [CommSemiring R] (t w : R) (j : ℕ) :
    fWeighted t w 0 (j + 1) = 0 :=
  layerWeighted_eq_zero_of_lt t w .f (Nat.zero_lt_succ j)

@[simp] theorem fWeighted_succ_zero {R : Type*} [CommSemiring R] (t w : R) (n : ℕ) :
    fWeighted t w (n + 1) 0 = 0 := by
  have h : layerPaths (n + 1) .f 0 = ∅ := by
    rw [show Layer.f = SkewMotzkinStep.up.toLayer from rfl,
      layerPaths_succ_eq_image n 0 .up, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
    intro p _ hp
    have h0 := hp.1.1 (endPoint p) (endPoint_mem_walkPoints p)
    simp at hp; omega
  simp [fWeighted, layerWeighted, h]

@[simp] theorem gWeighted_zero {R : Type*} [CommSemiring R] (t w : R) (j : ℕ) :
    gWeighted t w 0 j = 0 := by
  simp [gWeighted, layerWeighted, layerPaths_zero_ne_f .g (by decide) j]

@[simp] theorem hWeighted_zero {R : Type*} [CommSemiring R] (t w : R) (j : ℕ) :
    hWeighted t w 0 j = 0 := by
  simp [hWeighted, layerWeighted, layerPaths_zero_ne_f .h (by decide) j]

@[simp] theorem kWeighted_zero {R : Type*} [CommSemiring R] (t w : R) (j : ℕ) :
    kWeighted t w 0 j = 0 := by
  simp [kWeighted, layerWeighted, layerPaths_zero_ne_f .k (by decide) j]

/-- Section 3 recurrence for `f_{j+1}` (`main.tex:334`). -/
theorem fWeighted_succ_succ {R : Type*} [CommSemiring R] (t w : R) (n j : ℕ) :
    fWeighted t w (n + 1) (j + 1) =
      fWeighted t w n j + gWeighted t w n j + hWeighted t w n j := by
  have h := layerWeighted_succ_of_step t w n (j + 1) .up
  simp only [SkewMotzkinStep.toLayer_up, SkewMotzkinStep.dy_up, reduceCtorEq, ↓reduceIte,
    mul_one, one_mul] at h
  change fWeighted t w (n + 1) (j + 1) = _
  rw [fWeighted, h, sum_filter_split_layers]
  have hmatch : ∀ l : Layer, l ≠ .k → (allStepLists n).filter (fun p =>
      (IsPartialSkewMotzkin p ∧ (endPoint p).2 + 1 = ((j + 1 : ℕ) : ℤ) ∧
        layerAllowsStep (lastLayer p) .up) ∧ lastLayer p = l) = layerPaths n l j := by
    intro l hl; ext p
    simp only [Finset.mem_filter, mem_allStepLists_iff, mem_layerPaths_iff, isLayerPath_iff]
    constructor
    · rintro ⟨h1, ⟨hp, hy, _⟩, hll⟩; exact ⟨h1, hp, hll, by omega⟩
    · rintro ⟨h1, hp, hll, hy⟩
      refine ⟨h1, ⟨hp, by omega, ?_⟩, hll⟩
      cases l <;> simp_all [layerAllowsStep]
  have hk : (allStepLists n).filter (fun p =>
      (IsPartialSkewMotzkin p ∧ (endPoint p).2 + 1 = ((j + 1 : ℕ) : ℤ) ∧
        layerAllowsStep (lastLayer p) .up) ∧ lastLayer p = .k) = ∅ := by
    ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨_, ⟨_, _, hall⟩, hll⟩; simp [hll, layerAllowsStep] at hall
  rw [hmatch .f (by decide), hmatch .g (by decide), hmatch .h (by decide), hk,
    Finset.sum_empty, add_zero]
  rfl

/-- Section 3 recurrence for `g_j` (`main.tex:335`). -/
theorem gWeighted_succ {R : Type*} [CommSemiring R] (t w : R) (n j : ℕ) :
    gWeighted t w (n + 1) j =
      fWeighted t w n (j + 1) + gWeighted t w n (j + 1) +
        hWeighted t w n (j + 1) + kWeighted t w n (j + 1) := by
  have h := layerWeighted_succ_of_step t w n j .down
  simp only [SkewMotzkinStep.toLayer_down, SkewMotzkinStep.dy_down, reduceCtorEq, ↓reduceIte,
    mul_one, one_mul] at h
  change gWeighted t w (n + 1) j = _
  rw [gWeighted, h, sum_filter_split_layers]
  have hmatch : ∀ l : Layer, (allStepLists n).filter (fun p =>
      (IsPartialSkewMotzkin p ∧ (endPoint p).2 + -1 = (j : ℤ) ∧
        layerAllowsStep (lastLayer p) .down) ∧ lastLayer p = l) = layerPaths n l (j + 1) := by
    intro l; ext p
    simp only [Finset.mem_filter, mem_allStepLists_iff, mem_layerPaths_iff, isLayerPath_iff]
    constructor
    · rintro ⟨h1, ⟨hp, hy, _⟩, hll⟩; exact ⟨h1, hp, hll, by omega⟩
    · rintro ⟨h1, hp, hll, hy⟩
      refine ⟨h1, ⟨hp, by omega, ?_⟩, hll⟩
      cases l <;> simp [hll, layerAllowsStep]
  rw [hmatch .f, hmatch .g, hmatch .h, hmatch .k]
  rfl

/-- Section 3 recurrence for `h_j` (`main.tex:336`). -/
theorem hWeighted_succ {R : Type*} [CommSemiring R] (t w : R) (n j : ℕ) :
    hWeighted t w (n + 1) j =
      t * (fWeighted t w n j + gWeighted t w n j + hWeighted t w n j + kWeighted t w n j) := by
  have h := layerWeighted_succ_of_step t w n j .level
  simp only [SkewMotzkinStep.toLayer_level, SkewMotzkinStep.dy_level, ↓reduceIte,
    reduceCtorEq, mul_one] at h
  change hWeighted t w (n + 1) j = _
  rw [hWeighted, h, sum_filter_split_layers]
  have hmatch : ∀ l : Layer, (allStepLists n).filter (fun p =>
      (IsPartialSkewMotzkin p ∧ (endPoint p).2 + 0 = (j : ℤ) ∧
        layerAllowsStep (lastLayer p) .level) ∧ lastLayer p = l) = layerPaths n l j := by
    intro l; ext p
    simp only [Finset.mem_filter, mem_allStepLists_iff, mem_layerPaths_iff, isLayerPath_iff]
    constructor
    · rintro ⟨h1, ⟨hp, hy, _⟩, hll⟩; exact ⟨h1, hp, hll, by omega⟩
    · rintro ⟨h1, hp, hll, hy⟩
      refine ⟨h1, ⟨hp, by omega, ?_⟩, hll⟩
      cases l <;> simp [hll, layerAllowsStep]
  rw [hmatch .f, hmatch .g, hmatch .h, hmatch .k]
  rfl

/-- Section 3 recurrence for `k_j` (`main.tex:337`). -/
theorem kWeighted_succ {R : Type*} [CommSemiring R] (t w : R) (n j : ℕ) :
    kWeighted t w (n + 1) j =
      w * (gWeighted t w n (j + 1) + hWeighted t w n (j + 1) + kWeighted t w n (j + 1)) := by
  have h := layerWeighted_succ_of_step t w n j .left
  simp only [SkewMotzkinStep.toLayer_left, SkewMotzkinStep.dy_left, reduceCtorEq, ↓reduceIte,
    one_mul] at h
  change kWeighted t w (n + 1) j = _
  rw [kWeighted, h, sum_filter_split_layers]
  have hf : (allStepLists n).filter (fun p =>
      (IsPartialSkewMotzkin p ∧ (endPoint p).2 + -1 = (j : ℤ) ∧
        layerAllowsStep (lastLayer p) .left) ∧ lastLayer p = .f) = ∅ := by
    ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨_, ⟨_, _, hall⟩, hll⟩; simp [hll, layerAllowsStep] at hall
  have hmatch : ∀ l : Layer, l ≠ .f → (allStepLists n).filter (fun p =>
      (IsPartialSkewMotzkin p ∧ (endPoint p).2 + -1 = (j : ℤ) ∧
        layerAllowsStep (lastLayer p) .left) ∧ lastLayer p = l) = layerPaths n l (j + 1) := by
    intro l hl; ext p
    simp only [Finset.mem_filter, mem_allStepLists_iff, mem_layerPaths_iff, isLayerPath_iff]
    constructor
    · rintro ⟨h1, ⟨hp, hy, _⟩, hll⟩; exact ⟨h1, hp, hll, by omega⟩
    · rintro ⟨h1, hp, hll, hy⟩
      refine ⟨h1, ⟨hp, by omega, ?_⟩, hll⟩
      cases l <;> simp_all [layerAllowsStep]
  rw [hf, hmatch .g (by decide), hmatch .h (by decide), hmatch .k (by decide),
    Finset.sum_empty, zero_add]
  rfl

/-! #### Section 2 unweighted recurrences (`main.tex:226-231`) -/

@[simp] theorem fCount_zero_zero : fCount 0 0 = 1 := by
  simpa [fCount, fWeighted, layerWeighted_one_one] using fWeighted_zero_zero (R := ℕ) 1 1

@[simp] theorem fCount_zero_succ (j : ℕ) : fCount 0 (j + 1) = 0 := by
  simpa [fCount, fWeighted, layerWeighted_one_one] using fWeighted_zero_succ (R := ℕ) 1 1 j

@[simp] theorem fCount_succ_zero (n : ℕ) : fCount (n + 1) 0 = 0 := by
  simpa [fCount, fWeighted, layerWeighted_one_one] using fWeighted_succ_zero (R := ℕ) 1 1 n

@[simp] theorem gCount_zero (j : ℕ) : gCount 0 j = 0 := by
  simpa [gCount, gWeighted, layerWeighted_one_one] using gWeighted_zero (R := ℕ) 1 1 j

@[simp] theorem hCount_zero (j : ℕ) : hCount 0 j = 0 := by
  simpa [hCount, hWeighted, layerWeighted_one_one] using hWeighted_zero (R := ℕ) 1 1 j

@[simp] theorem kCount_zero (j : ℕ) : kCount 0 j = 0 := by
  simpa [kCount, kWeighted, layerWeighted_one_one] using kWeighted_zero (R := ℕ) 1 1 j

/-- Section 2 recurrence `f_{j+1} = z(f_j + g_j + h_j)` (`main.tex:227`). -/
theorem fCount_succ_succ (n j : ℕ) :
    fCount (n + 1) (j + 1) = fCount n j + gCount n j + hCount n j := by
  simpa [fCount, gCount, hCount, fWeighted, gWeighted, hWeighted, layerWeighted_one_one] using
    fWeighted_succ_succ (R := ℕ) 1 1 n j

/-- Section 2 recurrence `g_j = z(f_{j+1} + g_{j+1} + h_{j+1} + k_{j+1})` (`main.tex:228`). -/
theorem gCount_succ (n j : ℕ) :
    gCount (n + 1) j =
      fCount n (j + 1) + gCount n (j + 1) + hCount n (j + 1) + kCount n (j + 1) := by
  simpa [fCount, gCount, hCount, kCount, fWeighted, gWeighted, hWeighted, kWeighted,
    layerWeighted_one_one] using gWeighted_succ (R := ℕ) 1 1 n j

/-- Section 2 recurrence `h_j = z(f_j + g_j + h_j + k_j)` (`main.tex:229`). -/
theorem hCount_succ (n j : ℕ) :
    hCount (n + 1) j = fCount n j + gCount n j + hCount n j + kCount n j := by
  simpa [fCount, gCount, hCount, kCount, fWeighted, gWeighted, hWeighted, kWeighted,
    layerWeighted_one_one] using hWeighted_succ (R := ℕ) 1 1 n j

/-- Section 2 recurrence `k_j = z(g_{j+1} + h_{j+1} + k_{j+1})` (`main.tex:230`). -/
theorem kCount_succ (n j : ℕ) :
    kCount (n + 1) j = gCount n (j + 1) + hCount n (j + 1) + kCount n (j + 1) := by
  simpa [gCount, hCount, kCount, gWeighted, hWeighted, kWeighted, layerWeighted_one_one] using
    kWeighted_succ (R := ℕ) 1 1 n j

/-! #### Section 5 bounded-height recurrences (`main.tex:384-388`) -/

@[simp] theorem fBoundedCount_zero_zero (H : ℕ) : fBoundedCount H 0 0 = 1 := by
  have h : boundedLayerPaths H 0 .f 0 = {[]} := by
    simp [boundedLayerPaths, layerPaths_zero_f_zero]
  simp [fBoundedCount, h]

@[simp] theorem fBoundedCount_zero_succ (H j : ℕ) : fBoundedCount H 0 (j + 1) = 0 := by
  have h : boundedLayerPaths H 0 .f (j + 1) = ∅ := by
    simp [boundedLayerPaths, layerPaths_eq_empty_of_lt .f (Nat.zero_lt_succ j)]
  simp [fBoundedCount, h]

@[simp] theorem fBoundedCount_succ_zero (H n : ℕ) : fBoundedCount H (n + 1) 0 = 0 := by
  have h : boundedLayerPaths H (n + 1) .f 0 = ∅ := by
    rw [show Layer.f = SkewMotzkinStep.up.toLayer from rfl,
      boundedLayerPaths_succ_eq_image H n 0 .up (Nat.zero_le H), Finset.image_eq_empty,
      Finset.filter_eq_empty_iff]
    intro p _ hp
    have h0 := hp.1.1 (endPoint p) (endPoint_mem_walkPoints p)
    simp at hp; omega
  simp [fBoundedCount, h]

@[simp] theorem gBoundedCount_zero (H j : ℕ) : gBoundedCount H 0 j = 0 := by
  simp [gBoundedCount, boundedLayerPaths, layerPaths_zero_ne_f .g (by decide) j]

@[simp] theorem hBoundedCount_zero (H j : ℕ) : hBoundedCount H 0 j = 0 := by
  simp [hBoundedCount, boundedLayerPaths, layerPaths_zero_ne_f .h (by decide) j]

@[simp] theorem kBoundedCount_zero (H j : ℕ) : kBoundedCount H 0 j = 0 := by
  simp [kBoundedCount, boundedLayerPaths, layerPaths_zero_ne_f .k (by decide) j]

theorem boundedLayerPaths_eq_empty_of_gt {H n j : ℕ} (l : Layer) (hjH : H < j) :
    boundedLayerPaths H n l j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [mem_boundedLayerPaths_iff] at hw
  have hend := endY_le_pathHeight hw.2.1.1.1
  have hy : (endPoint w).2 = (j : ℤ) := hw.2.1.2.2
  have hH : pathHeight w ≤ H := hw.2.2
  omega

theorem gBoundedCount_top (H n : ℕ) : gBoundedCount H n H = 0 := by
  cases n with
  | zero => exact gBoundedCount_zero H H
  | succ n =>
    unfold gBoundedCount
    rw [show Layer.g = SkewMotzkinStep.down.toLayer from rfl,
      boundedLayerPaths_succ_eq_image H n H .down le_rfl, Finset.card_eq_zero,
      Finset.image_eq_empty, Finset.filter_eq_empty_iff]
    intro p _ hp
    have hend := endY_le_pathHeight hp.1.1
    simp at hp; omega

theorem kBoundedCount_top (H n : ℕ) : kBoundedCount H n H = 0 := by
  cases n with
  | zero => exact kBoundedCount_zero H H
  | succ n =>
    unfold kBoundedCount
    rw [show Layer.k = SkewMotzkinStep.left.toLayer from rfl,
      boundedLayerPaths_succ_eq_image H n H .left le_rfl, Finset.card_eq_zero,
      Finset.image_eq_empty, Finset.filter_eq_empty_iff]
    intro p _ hp
    have hend := endY_le_pathHeight hp.1.1
    simp at hp; omega

/-- Section 5 bounded-height recurrence for `f_{j+1}` (`0 ≤ j < H`, `main.tex:384`). -/
theorem fBoundedCount_succ_succ {H n j : ℕ} (hj : j < H) :
    fBoundedCount H (n + 1) (j + 1) =
      fBoundedCount H n j + gBoundedCount H n j + hBoundedCount H n j := by
  unfold fBoundedCount gBoundedCount hBoundedCount
  have h := boundedLayerPaths_succ_eq_image H n (j + 1) .up hj
  simp only [SkewMotzkinStep.toLayer_up, SkewMotzkinStep.dy_up] at h
  rw [h, Finset.card_image_of_injective _ (snoc_inj .up)]
  have hcard : ∀ S : Finset (List SkewMotzkinStep), S.card = ∑ _ ∈ S, (1 : ℕ) := by
    intro S; simp
  rw [hcard, sum_filter_split_layers]
  have hmatch : ∀ l : Layer, l ≠ .k → (allStepLists n).filter (fun p =>
      (IsPartialSkewMotzkin p ∧ pathHeight p ≤ H ∧ (endPoint p).2 + 1 = ((j + 1 : ℕ) : ℤ) ∧
        layerAllowsStep (lastLayer p) .up) ∧ lastLayer p = l) = boundedLayerPaths H n l j := by
    intro l hl; ext p
    simp only [Finset.mem_filter, mem_allStepLists_iff, mem_boundedLayerPaths_iff, isLayerPath_iff]
    constructor
    · rintro ⟨h1, ⟨hp, hH, hy, _⟩, hll⟩; exact ⟨h1, ⟨hp, hll, by omega⟩, hH⟩
    · rintro ⟨h1, ⟨hp, hll, hy⟩, hH⟩
      refine ⟨h1, ⟨hp, hH, by omega, ?_⟩, hll⟩
      cases l <;> simp_all [layerAllowsStep]
  have hk : (allStepLists n).filter (fun p =>
      (IsPartialSkewMotzkin p ∧ pathHeight p ≤ H ∧ (endPoint p).2 + 1 = ((j + 1 : ℕ) : ℤ) ∧
        layerAllowsStep (lastLayer p) .up) ∧ lastLayer p = .k) = ∅ := by
    ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨_, ⟨_, _, _, hall⟩, hll⟩; simp [hll, layerAllowsStep] at hall
  rw [hmatch .f (by decide), hmatch .g (by decide), hmatch .h (by decide), hk]
  simp

/-- Section 5 bounded-height recurrence for `g_j` (`0 ≤ j < H`, `main.tex:385`). -/
theorem gBoundedCount_succ {H n j : ℕ} (hj : j < H) :
    gBoundedCount H (n + 1) j =
      fBoundedCount H n (j + 1) + gBoundedCount H n (j + 1) +
        hBoundedCount H n (j + 1) + kBoundedCount H n (j + 1) := by
  unfold fBoundedCount gBoundedCount hBoundedCount kBoundedCount
  have h := boundedLayerPaths_succ_eq_image H n j .down hj.le
  simp only [SkewMotzkinStep.toLayer_down, SkewMotzkinStep.dy_down] at h
  rw [h, Finset.card_image_of_injective _ (snoc_inj .down)]
  have hcard : ∀ S : Finset (List SkewMotzkinStep), S.card = ∑ _ ∈ S, (1 : ℕ) := by
    intro S; simp
  rw [hcard, sum_filter_split_layers]
  have hmatch : ∀ l : Layer, (allStepLists n).filter (fun p =>
      (IsPartialSkewMotzkin p ∧ pathHeight p ≤ H ∧ (endPoint p).2 + -1 = (j : ℤ) ∧
        layerAllowsStep (lastLayer p) .down) ∧ lastLayer p = l) =
      boundedLayerPaths H n l (j + 1) := by
    intro l; ext p
    simp only [Finset.mem_filter, mem_allStepLists_iff, mem_boundedLayerPaths_iff, isLayerPath_iff]
    constructor
    · rintro ⟨h1, ⟨hp, hH, hy, _⟩, hll⟩; exact ⟨h1, ⟨hp, hll, by omega⟩, hH⟩
    · rintro ⟨h1, ⟨hp, hll, hy⟩, hH⟩
      refine ⟨h1, ⟨hp, hH, by omega, ?_⟩, hll⟩
      cases l <;> simp [hll, layerAllowsStep]
  rw [hmatch .f, hmatch .g, hmatch .h, hmatch .k]
  simp

/-- Section 5 bounded-height recurrence for `h_j` (`0 ≤ j ≤ H`, `main.tex:386`). -/
theorem hBoundedCount_succ {H n j : ℕ} (hj : j ≤ H) :
    hBoundedCount H (n + 1) j =
      fBoundedCount H n j + gBoundedCount H n j + hBoundedCount H n j + kBoundedCount H n j := by
  unfold fBoundedCount gBoundedCount hBoundedCount kBoundedCount
  have h := boundedLayerPaths_succ_eq_image H n j .level hj
  simp only [SkewMotzkinStep.toLayer_level, SkewMotzkinStep.dy_level] at h
  rw [h, Finset.card_image_of_injective _ (snoc_inj .level)]
  have hcard : ∀ S : Finset (List SkewMotzkinStep), S.card = ∑ _ ∈ S, (1 : ℕ) := by
    intro S; simp
  rw [hcard, sum_filter_split_layers]
  have hmatch : ∀ l : Layer, (allStepLists n).filter (fun p =>
      (IsPartialSkewMotzkin p ∧ pathHeight p ≤ H ∧ (endPoint p).2 + 0 = (j : ℤ) ∧
        layerAllowsStep (lastLayer p) .level) ∧ lastLayer p = l) = boundedLayerPaths H n l j := by
    intro l; ext p
    simp only [Finset.mem_filter, mem_allStepLists_iff, mem_boundedLayerPaths_iff, isLayerPath_iff]
    constructor
    · rintro ⟨h1, ⟨hp, hH, hy, _⟩, hll⟩; exact ⟨h1, ⟨hp, hll, by omega⟩, hH⟩
    · rintro ⟨h1, ⟨hp, hll, hy⟩, hH⟩
      refine ⟨h1, ⟨hp, hH, by omega, ?_⟩, hll⟩
      cases l <;> simp [hll, layerAllowsStep]
  rw [hmatch .f, hmatch .g, hmatch .h, hmatch .k]
  simp

/-- Section 5 bounded-height recurrence for `k_j` (`0 ≤ j < H`, `main.tex:387`). -/
theorem kBoundedCount_succ {H n j : ℕ} (hj : j < H) :
    kBoundedCount H (n + 1) j =
      gBoundedCount H n (j + 1) + hBoundedCount H n (j + 1) + kBoundedCount H n (j + 1) := by
  unfold gBoundedCount hBoundedCount kBoundedCount
  have h := boundedLayerPaths_succ_eq_image H n j .left hj.le
  simp only [SkewMotzkinStep.toLayer_left, SkewMotzkinStep.dy_left] at h
  rw [h, Finset.card_image_of_injective _ (snoc_inj .left)]
  have hcard : ∀ S : Finset (List SkewMotzkinStep), S.card = ∑ _ ∈ S, (1 : ℕ) := by
    intro S; simp
  rw [hcard, sum_filter_split_layers]
  have hf : (allStepLists n).filter (fun p =>
      (IsPartialSkewMotzkin p ∧ pathHeight p ≤ H ∧ (endPoint p).2 + -1 = (j : ℤ) ∧
        layerAllowsStep (lastLayer p) .left) ∧ lastLayer p = .f) = ∅ := by
    ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨_, ⟨_, _, _, hall⟩, hll⟩; simp [hll, layerAllowsStep] at hall
  have hmatch : ∀ l : Layer, l ≠ .f → (allStepLists n).filter (fun p =>
      (IsPartialSkewMotzkin p ∧ pathHeight p ≤ H ∧ (endPoint p).2 + -1 = (j : ℤ) ∧
        layerAllowsStep (lastLayer p) .left) ∧ lastLayer p = l) =
      boundedLayerPaths H n l (j + 1) := by
    intro l hl; ext p
    simp only [Finset.mem_filter, mem_allStepLists_iff, mem_boundedLayerPaths_iff, isLayerPath_iff]
    constructor
    · rintro ⟨h1, ⟨hp, hH, hy, _⟩, hll⟩; exact ⟨h1, ⟨hp, hll, by omega⟩, hH⟩
    · rintro ⟨h1, ⟨hp, hll, hy⟩, hH⟩
      refine ⟨h1, ⟨hp, hH, by omega, ?_⟩, hll⟩
      cases l <;> simp_all [layerAllowsStep]
  rw [hf, hmatch .g (by decide), hmatch .h (by decide), hmatch .k (by decide)]
  simp

/-! ### Positivity, Monotonicity, and Exponential Bounds -/

theorem skewMotzkinCount_zero : skewMotzkinCount 0 = 1 := by
  rw [skewMotzkinCount_eq_partialZero, partialSkewMotzkinCount_eq_sum]
  simp

theorem skewMotzkinCount_pos (n : ℕ) : 0 < skewMotzkinCount n := by
  induction n with
  | zero => rw [skewMotzkinCount_zero]; omega
  | succ n ih =>
    rw [skewMotzkinCount_eq_partialZero, partialSkewMotzkinCount_eq_sum] at ih ⊢
    have hh := hCount_succ n 0
    omega

theorem skewMotzkinCount_le_four_pow (n : ℕ) : skewMotzkinCount n ≤ 4 ^ n := by
  have hall : (allStepLists n).card ≤ 4 ^ n := by
    induction n with
    | zero => simp [allStepLists]
    | succ n ih =>
      have hbi : allStepLists (n + 1) = (allStepLists n).biUnion fun w =>
          {w ++ [.up], w ++ [.down], w ++ [.level], w ++ [.left]} := rfl
      calc (allStepLists (n + 1)).card
          ≤ ∑ _ ∈ allStepLists n, (4 : ℕ) := by
            rw [hbi]
            refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun w _ => ?_)
            exact (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
              (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
              (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ (by simp)
        _ = (allStepLists n).card * 4 := by simp
        _ ≤ 4 ^ n * 4 := Nat.mul_le_mul_right 4 ih
        _ = 4 ^ (n + 1) := by ring
  exact (Finset.card_filter_le _ _).trans hall

theorem totalHeightSum_le (n : ℕ) : totalHeightSum n ≤ n * skewMotzkinCount n := by
  unfold totalHeightSum skewMotzkinCount
  calc ∑ w ∈ skewMotzkinPaths n, pathHeight w
      ≤ ∑ _ ∈ skewMotzkinPaths n, n := by
        refine Finset.sum_le_sum fun w hw => ?_
        simp only [skewMotzkinPaths, Finset.mem_filter, mem_allStepLists_iff] at hw
        rw [← hw.1]
        exact pathHeight_le_length hw.2.1.1
    _ = (skewMotzkinPaths n).card * n := by simp
    _ = n * (skewMotzkinPaths n).card := Nat.mul_comm _ _

end Papers.arxiv_2203_14999
