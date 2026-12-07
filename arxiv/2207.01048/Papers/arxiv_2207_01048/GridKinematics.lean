module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Lion, Farhad Arbab, Carolyn
   Talcott, "A Formal Framework for Distributed Cyber-Physical Systems", arXiv:2207.01048,
   https://arxiv.org/abs/2207.01048. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Three-Robot Grid Kinematics

Discrete `3 × 2` grid transition semantics and trajectory lemmas supporting Section 4.3
(`main.tex:539-544, 631-684`, Table 4) of Benjamin Lion, Farhad Arbab, and Carolyn Talcott,
*A Formal Framework for Distributed Cyber-Physical Systems* (`arXiv:2207.01048`).
-/

public section

namespace Papers.arxiv_2207_01048

/-- Cardinal directions for roaming robots (`main.tex:35-38, 128`). -/
inductive Direction : Type
  /-- South (`S`). -/
  | south
  /-- West (`W`). -/
  | west
  /-- North (`N`). -/
  | north
  /-- East (`E`). -/
  | east
  deriving DecidableEq

/-- Initial grid state `μ` (`main.tex:543`): `μ(1) = (3, 0)`, `μ(2) = (2, 0)`, `μ(3) = (1, 0)`. -/
def sortingInitPos (i : ℕ) : ℤ × ℤ :=
  if i = 1 then (3, 0) else if i = 2 then (2, 0) else if i = 3 then (1, 0) else (0, 0)

/-- Unit grid displacement for cardinal direction `d`. -/
def dirDelta : Direction → ℤ × ℤ
  | .north => (0, 1)
  | .south => (0, -1)
  | .west => (-1, 0)
  | .east => (1, 0)

/-- Candidate grid cell after attempting `move i` from `pos i`. -/
def gridCand (move : ℕ → Option Direction) (pos : ℕ → ℤ × ℤ) (i : ℕ) : ℤ × ℤ :=
  match move i with
  | none => pos i
  | some d => ((pos i).1 + (dirDelta d).1, (pos i).2 + (dirDelta d).2)

private def otherRobotsClear (move : ℕ → Option Direction) (pos : ℕ → ℤ × ℤ)
    (i : ℕ) (c : ℤ × ℤ) : Bool :=
  (decide (i = 1) || (decide (pos 1 ≠ c) && decide (gridCand move pos 1 ≠ c))) &&
  (decide (i = 2) || (decide (pos 2 ≠ c) && decide (gridCand move pos 2 ≠ c))) &&
  (decide (i = 3) || (decide (pos 3 ≠ c) && decide (gridCand move pos 3 ≠ c)))

/-- Deterministic obstacle- and collision-aware transition on the `3 × 2` rectangle
`⟦1; 3⟧ × ⟦0; 1⟧` (`main.tex:540-544`): a move succeeds iff the target cell lies inside the
free rectangle and no other robot occupies or targets it; otherwise the robot is blocked and
remains at `pos i`. -/
def gridStep (move : ℕ → Option Direction) (pos : ℕ → ℤ × ℤ) (i : ℕ) : ℤ × ℤ :=
  let c := gridCand move pos i
  if (i = 1 ∨ i = 2 ∨ i = 3) ∧ (move i).isSome ∧
      (1 ≤ c.1 ∧ c.1 ≤ 3 ∧ 0 ≤ c.2 ∧ c.2 ≤ 1) ∧
      otherRobotsClear move pos i c = true
  then c else pos i

/-- Multi-step grid trajectory generated from `sortingInitPos` by
`move : ℕ → ℕ → Option Direction`. -/
def gridTraj (move : ℕ → ℕ → Option Direction) : ℕ → ℕ → ℤ × ℤ
  | 0 => sortingInitPos
  | k + 1 => gridStep (move k) (gridTraj move k)

private theorem otherRobotsClear_spec {move : ℕ → Option Direction} {pos : ℕ → ℤ × ℤ}
    {i j : ℕ} {c : ℤ × ℤ} (hclear : otherRobotsClear move pos i c = true)
    (hj : j = 1 ∨ j = 2 ∨ j = 3) (hij : j ≠ i) :
    pos j ≠ c ∧ gridCand move pos j ≠ c := by
  simp only [otherRobotsClear, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hclear
  rcases hj with rfl | rfl | rfl
  · rcases hclear.1.1 with rfl | h
    · exact absurd rfl hij
    · exact h
  · rcases hclear.1.2 with rfl | h
    · exact absurd rfl hij
    · exact h
  · rcases hclear.2 with rfl | h
    · exact absurd rfl hij
    · exact h

private theorem otherRobotsClear_iff {move : ℕ → Option Direction} {pos : ℕ → ℤ × ℤ}
    {i : ℕ} {c : ℤ × ℤ} :
    otherRobotsClear move pos i c = true ↔
      (i = 1 ∨ (pos 1 ≠ c ∧ gridCand move pos 1 ≠ c)) ∧
      (i = 2 ∨ (pos 2 ≠ c ∧ gridCand move pos 2 ≠ c)) ∧
      (i = 3 ∨ (pos 3 ≠ c ∧ gridCand move pos 3 ≠ c)) := by
  simp only [otherRobotsClear, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]

theorem sortingInitPos_def (i : ℕ) :
    sortingInitPos i =
      if i = 1 then (3, 0) else if i = 2 then (2, 0) else if i = 3 then (1, 0) else (0, 0) := by
  rfl

theorem dirDelta_north : dirDelta .north = (0, 1) := by rfl
theorem dirDelta_south : dirDelta .south = (0, -1) := by rfl
theorem dirDelta_west : dirDelta .west = (-1, 0) := by rfl
theorem dirDelta_east : dirDelta .east = (1, 0) := by rfl

theorem gridCand_none (move : ℕ → Option Direction) (pos : ℕ → ℤ × ℤ) (i : ℕ)
    (h : move i = none) : gridCand move pos i = pos i := by
  simp [gridCand, h]

theorem gridCand_some (move : ℕ → Option Direction) (pos : ℕ → ℤ × ℤ) (i : ℕ)
    (d : Direction) (h : move i = some d) :
    gridCand move pos i = ((pos i).1 + (dirDelta d).1, (pos i).2 + (dirDelta d).2) := by
  simp [gridCand, h]

theorem gridStep_def (move : ℕ → Option Direction) (pos : ℕ → ℤ × ℤ) (i : ℕ) :
    gridStep move pos i =
      let c := gridCand move pos i
      if (i = 1 ∨ i = 2 ∨ i = 3) ∧ (move i).isSome ∧
          (1 ≤ c.1 ∧ c.1 ≤ 3 ∧ 0 ≤ c.2 ∧ c.2 ≤ 1) ∧
          (i = 1 ∨ (pos 1 ≠ c ∧ gridCand move pos 1 ≠ c)) ∧
          (i = 2 ∨ (pos 2 ≠ c ∧ gridCand move pos 2 ≠ c)) ∧
          (i = 3 ∨ (pos 3 ≠ c ∧ gridCand move pos 3 ≠ c))
      then c else pos i := by
  dsimp only [gridStep]
  simp only [otherRobotsClear_iff]

theorem gridTraj_zero (move : ℕ → ℕ → Option Direction) :
    gridTraj move 0 = sortingInitPos := by
  rfl

theorem gridTraj_succ (move : ℕ → ℕ → Option Direction) (k : ℕ) :
    gridTraj move (k + 1) = gridStep (move k) (gridTraj move k) := by
  rfl

private theorem gridStep_disjoint {move : ℕ → Option Direction} {pos : ℕ → ℤ × ℤ}
    (hdisj : ∀ i j : ℕ, (i = 1 ∨ i = 2 ∨ i = 3) → (j = 1 ∨ j = 2 ∨ j = 3) →
      i ≠ j → pos i ≠ pos j)
    {i j : ℕ} (hi : i = 1 ∨ i = 2 ∨ i = 3) (hj : j = 1 ∨ j = 2 ∨ j = 3) (hij : i ≠ j) :
    gridStep move pos i ≠ gridStep move pos j := by
  dsimp only [gridStep]
  split_ifs with h1 h2 h3
  · exact (otherRobotsClear_spec h1.2.2.2 hj hij.symm).2.symm
  · exact (otherRobotsClear_spec h1.2.2.2 hj hij.symm).1.symm
  · exact (otherRobotsClear_spec h3.2.2.2 hi hij).1
  · exact hdisj i j hi hj hij

/-- Robots `1, 2, 3` remain at pairwise distinct cells along any `gridTraj`. -/
theorem gridTraj_disjoint (move : ℕ → ℕ → Option Direction) (k : ℕ) :
    ∀ i j : ℕ, (i = 1 ∨ i = 2 ∨ i = 3) → (j = 1 ∨ j = 2 ∨ j = 3) →
      i ≠ j → gridTraj move k i ≠ gridTraj move k j := by
  induction k with
  | zero =>
    intro i j hi hj hij
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      simp [gridTraj, sortingInitPos] at hij ⊢
  | succ k ih =>
    intro i j hi hj hij
    exact gridStep_disjoint ih hi hj hij

private theorem gridStep_inRect {move : ℕ → Option Direction} {pos : ℕ → ℤ × ℤ}
    (hrect : ∀ i : ℕ, (i = 1 ∨ i = 2 ∨ i = 3) →
      1 ≤ (pos i).1 ∧ (pos i).1 ≤ 3 ∧ 0 ≤ (pos i).2 ∧ (pos i).2 ≤ 1)
    {i : ℕ} (hi : i = 1 ∨ i = 2 ∨ i = 3) :
    1 ≤ (gridStep move pos i).1 ∧ (gridStep move pos i).1 ≤ 3 ∧
      0 ≤ (gridStep move pos i).2 ∧ (gridStep move pos i).2 ≤ 1 := by
  dsimp only [gridStep]
  split_ifs with h
  · exact h.2.2.1
  · exact hrect i hi

/-- Robots `1, 2, 3` remain inside the `3 × 2` free rectangle `⟦1; 3⟧ × ⟦0; 1⟧`. -/
theorem gridTraj_inRect (move : ℕ → ℕ → Option Direction) (k : ℕ) :
    ∀ i : ℕ, (i = 1 ∨ i = 2 ∨ i = 3) →
      1 ≤ (gridTraj move k i).1 ∧ (gridTraj move k i).1 ≤ 3 ∧
        0 ≤ (gridTraj move k i).2 ∧ (gridTraj move k i).2 ≤ 1 := by
  induction k with
  | zero =>
    intro i hi
    rcases hi with rfl | rfl | rfl <;> simp [gridTraj, sortingInitPos]
  | succ k ih =>
    intro i hi
    exact gridStep_inRect ih hi

/-- When robot `i` makes no move (`move i = none`), `gridStep` leaves its position unchanged. -/
theorem gridStep_eq_self_of_none {move : ℕ → Option Direction} {pos : ℕ → ℤ × ℤ}
    {i : ℕ} (hnone : move i = none) :
    gridStep move pos i = pos i := by
  simp [gridStep, hnone]

private theorem gridTraj_const_of_none {move : ℕ → ℕ → Option Direction} {i a : ℕ}
    (hnone : ∀ k : ℕ, a ≤ k → move k i = none) :
    ∀ k : ℕ, a ≤ k → gridTraj move k i = gridTraj move a i := by
  intro k hk
  induction k with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; rfl
  | succ k ih =>
    by_cases hEq : k + 1 = a
    · rw [hEq]
    · have hk' : a ≤ k := by omega
      rw [gridTraj, gridStep_eq_self_of_none (hnone k hk'), ih hk']

private theorem gridTraj_const_between {move : ℕ → ℕ → Option Direction} {i a b : ℕ}
    (hnone : ∀ k : ℕ, a ≤ k → k < b → move k i = none) :
    ∀ k : ℕ, a ≤ k → k ≤ b → gridTraj move k i = gridTraj move a i := by
  intro k hka hkb
  induction k with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; rfl
  | succ k ih =>
    by_cases hEq : k + 1 = a
    · rw [hEq]
    · have hk' : a ≤ k := by omega
      rw [gridTraj, gridStep_eq_self_of_none (hnone k hk' (by omega)), ih hk' (by omega)]

/-- Delaying robots `2` and `3` until after step `n₅` forces robot `1` to stall at `(1, 1)`
and never reach `(1, 0)`. -/
theorem delayed23_traj_spec {n₁ n₂ n₃ n₄ n₅ : ℕ}
    (hn : n₁ < n₂ ∧ n₂ < n₃ ∧ n₃ < n₄ ∧ n₄ < n₅)
    (move : ℕ → ℕ → Option Direction)
    (hm1 : ∀ k : ℕ, move k 1 =
      if k = n₁ then some .north
      else if k = n₂ then some .west
      else if k = n₃ then some .west
      else if k = n₄ then some .south
      else none)
    (hm23_le : ∀ k : ℕ, k ≤ n₅ → move k 2 = none ∧ move k 3 = none)
    (hm23_ge : ∀ k : ℕ, n₅ + 5 ≤ k → move k 2 = none ∧ move k 3 = none) :
    (∀ k : ℕ, gridTraj move k 1 ≠ (1, 0)) ∧
    (∀ k : ℕ, n₅ ≤ k → gridTraj move k 1 = (1, 1)) ∧
    (∀ k : ℕ, n₅ + 5 ≤ k → gridTraj move k 2 = gridTraj move (n₅ + 5) 2) ∧
    (∀ k : ℕ, n₅ + 5 ≤ k → gridTraj move k 3 = gridTraj move (n₅ + 5) 3) := by
  have h2_le : ∀ k : ℕ, k ≤ n₅ → gridTraj move k 2 = (2, 0) := fun k hk => by
    have := gridTraj_const_between (move := move) (i := 2) (a := 0) (b := n₅)
      (fun m _ hm => (hm23_le m (by omega)).1) k (Nat.zero_le k) hk
    simpa [gridTraj, sortingInitPos] using this
  have h3_le : ∀ k : ℕ, k ≤ n₅ → gridTraj move k 3 = (1, 0) := fun k hk => by
    have := gridTraj_const_between (move := move) (i := 3) (a := 0) (b := n₅)
      (fun m _ hm => (hm23_le m (by omega)).2) k (Nat.zero_le k) hk
    simpa [gridTraj, sortingInitPos] using this
  have h1_le_n1 : ∀ k : ℕ, k ≤ n₁ → gridTraj move k 1 = (3, 0) := fun k hk => by
    have := gridTraj_const_between (move := move) (i := 1) (a := 0) (b := n₁)
      (fun m _ hm => by rw [hm1]; split_ifs <;> first | rfl | omega) k (Nat.zero_le k) hk
    simpa [gridTraj, sortingInitPos] using this
  have h1_n1 : gridTraj move (n₁ + 1) 1 = (3, 1) := by
    have h1 := h1_le_n1 n₁ le_rfl
    have h2 := h2_le n₁ (by omega)
    have h3 := h3_le n₁ (by omega)
    have hm := hm23_le n₁ (by omega)
    simp [gridTraj, gridStep, gridCand, otherRobotsClear, dirDelta,
      hm1, h1, h2, h3, hm.1, hm.2]
  have h1_n1_n2 : ∀ k : ℕ, n₁ + 1 ≤ k → k ≤ n₂ → gridTraj move k 1 = (3, 1) := fun k hk1 hk2 => by
    have := gridTraj_const_between (move := move) (i := 1) (a := n₁ + 1) (b := n₂)
      (fun m hm _ => by rw [hm1]; split_ifs <;> first | rfl | omega) k hk1 hk2
    rwa [h1_n1] at this
  have h1_n2 : gridTraj move (n₂ + 1) 1 = (2, 1) := by
    have h1 := h1_n1_n2 n₂ (by omega) le_rfl
    have h2 := h2_le n₂ (by omega)
    have h3 := h3_le n₂ (by omega)
    have hm := hm23_le n₂ (by omega)
    have hne : n₂ ≠ n₁ := by omega
    simp [gridTraj, gridStep, gridCand, otherRobotsClear, dirDelta,
      hm1, h1, h2, h3, hm.1, hm.2, hne]
  have h1_n2_n3 : ∀ k : ℕ, n₂ + 1 ≤ k → k ≤ n₃ → gridTraj move k 1 = (2, 1) := fun k hk1 hk2 => by
    have := gridTraj_const_between (move := move) (i := 1) (a := n₂ + 1) (b := n₃)
      (fun m hm _ => by rw [hm1]; split_ifs <;> first | rfl | omega) k hk1 hk2
    rwa [h1_n2] at this
  have h1_n3 : gridTraj move (n₃ + 1) 1 = (1, 1) := by
    have h1 := h1_n2_n3 n₃ (by omega) le_rfl
    have h2 := h2_le n₃ (by omega)
    have h3 := h3_le n₃ (by omega)
    have hm := hm23_le n₃ (by omega)
    have hne1 : n₃ ≠ n₁ := by omega
    have hne2 : n₃ ≠ n₂ := by omega
    simp [gridTraj, gridStep, gridCand, otherRobotsClear, dirDelta,
      hm1, h1, h2, h3, hm.1, hm.2, hne1, hne2]
  have h1_n3_n4 : ∀ k : ℕ, n₃ + 1 ≤ k → k ≤ n₄ → gridTraj move k 1 = (1, 1) := fun k hk1 hk2 => by
    have := gridTraj_const_between (move := move) (i := 1) (a := n₃ + 1) (b := n₄)
      (fun m hm _ => by rw [hm1]; split_ifs <;> first | rfl | omega) k hk1 hk2
    rwa [h1_n3] at this
  have h1_n4 : gridTraj move (n₄ + 1) 1 = (1, 1) := by
    have h1 := h1_n3_n4 n₄ (by omega) le_rfl
    have h3 := h3_le n₄ (by omega)
    have hne1 : n₄ ≠ n₁ := by omega
    have hne2 : n₄ ≠ n₂ := by omega
    have hne3 : n₄ ≠ n₃ := by omega
    have hcand : gridCand (move n₄) (gridTraj move n₄) 1 = (1, 0) := by
      simp [gridCand, hm1, dirDelta, h1, hne1, hne2, hne3]
    have hnc : otherRobotsClear (move n₄) (gridTraj move n₄) 1 (1, 0) = false := by
      simp [otherRobotsClear, h3]
    simp [gridTraj, gridStep, hcand, hnc, h1]
  have h1_ge : ∀ k : ℕ, n₄ + 1 ≤ k → gridTraj move k 1 = (1, 1) := fun k hk => by
    have := gridTraj_const_of_none (move := move) (i := 1) (a := n₄ + 1)
      (fun m hm => by rw [hm1]; split_ifs <;> first | rfl | omega) k hk
    rwa [h1_n4] at this
  refine ⟨fun k => ?_, fun k hk => h1_ge k (by omega),
    gridTraj_const_of_none (fun k hk => (hm23_ge k hk).1),
    gridTraj_const_of_none (fun k hk => (hm23_ge k hk).2)⟩
  by_cases h1 : k ≤ n₁
  · rw [h1_le_n1 k h1]; decide
  · by_cases h2 : k ≤ n₂
    · rw [h1_n1_n2 k (by omega) h2]; decide
    · by_cases h3 : k ≤ n₃
      · rw [h1_n2_n3 k (by omega) h3]; decide
      · by_cases h4 : k ≤ n₄
        · rw [h1_n3_n4 k (by omega) h4]; decide
        · rw [h1_ge k (by omega)]; decide

/-- Concrete unconstrained-delay move schedule showing `C₁₂` fails without inter-step cadence:
`R(2)` moves `N(2)` at step `0` (before `N(1)` at step `1`), then stalls at `(2, 1)` until
step `6`, blocking `R(1)`'s two `W(1)` steps at `2, 3`. -/
@[expose] def unconstrainedFailMove (k i : ℕ) : Option Direction :=
  if i = 1 then
    if k = 1 then some .north else if k = 2 then some .west
    else if k = 3 then some .west else if k = 4 then some .south else none
  else if i = 2 then
    if k = 0 then some .north else if k = 6 then some .west
    else if k = 7 then some .south else if k = 8 then some .east else none
  else if i = 3 then
    if k = 6 then some .east else if k = 7 then some .east else none
  else none

theorem unconstrainedFailMove_eq_1 (k : ℕ) :
    unconstrainedFailMove k 1 =
      if k = 1 then some .north else if k = 2 then some .west
      else if k = 3 then some .west else if k = 4 then some .south else none := rfl

theorem unconstrainedFailMove_eq_2 (k : ℕ) :
    unconstrainedFailMove k 2 =
      if k = 0 then some .north else if k = 6 then some .west
      else if k = 7 then some .south else if k = 8 then some .east else none := rfl

theorem unconstrainedFailMove_eq_3 (k : ℕ) :
    unconstrainedFailMove k 3 =
      if k = 6 then some .east else if k = 7 then some .east else none := rfl

/-- Under `unconstrainedFailMove`, `R(1)` never reaches `(1, 0)` and stays at `(3, 0)` from
step `5` onward. -/
theorem unconstrainedFail_traj_spec :
    (∀ k : ℕ, gridTraj unconstrainedFailMove k 1 ≠ (1, 0)) ∧
    (∀ k : ℕ, 5 ≤ k → gridTraj unconstrainedFailMove k 1 = (3, 0)) ∧
    (∀ k : ℕ, 9 ≤ k →
      gridTraj unconstrainedFailMove k 2 = gridTraj unconstrainedFailMove 9 2) ∧
    (∀ k : ℕ, 8 ≤ k →
      gridTraj unconstrainedFailMove k 3 = gridTraj unconstrainedFailMove 8 3) := by
  have h1_ge5 : ∀ k : ℕ, 5 ≤ k → gridTraj unconstrainedFailMove k 1 = (3, 0) := by
    intro k hk
    have hc := gridTraj_const_of_none (move := unconstrainedFailMove) (i := 1) (a := 5)
      (fun m hm => by dsimp [unconstrainedFailMove]; split_ifs <;> first | rfl | omega) k hk
    have h5 : gridTraj unconstrainedFailMove 5 1 = (3, 0) := by decide
    rwa [h5] at hc
  refine ⟨fun k => ?_, h1_ge5,
    gridTraj_const_of_none
      (fun k hk => by dsimp [unconstrainedFailMove]; split_ifs <;> first | rfl | omega),
    gridTraj_const_of_none
      (fun k hk => by dsimp [unconstrainedFailMove]; split_ifs <;> first | rfl | omega)⟩
  by_cases hk : 5 ≤ k
  · rw [h1_ge5 k hk]; decide
  · interval_cases k <;> decide

/-- Under the coordinated cadence (`n₁ = m₁ + 1`, consecutive moves for each robot, and `R(3)`
released one period after `N(2)`), all three robots reach their sorted target positions
`(1, 0), (2, 0), (3, 0)`. -/
theorem coordinatedGood_traj_spec (m₁ : ℕ) (move : ℕ → ℕ → Option Direction)
    (hm1 : ∀ k : ℕ, move k 1 =
      if k = m₁ + 1 then some .north
      else if k = m₁ + 2 then some .west
      else if k = m₁ + 3 then some .west
      else if k = m₁ + 4 then some .south
      else none)
    (hm2 : ∀ k : ℕ, move k 2 =
      if k = m₁ then some .north
      else if k = m₁ + 1 then some .west
      else if k = m₁ + 2 then some .south
      else if k = m₁ + 3 then some .east
      else none)
    (hm3 : ∀ k : ℕ, move k 3 =
      if k = m₁ + 1 then some .east
      else if k = m₁ + 2 then some .east
      else none) :
    (∀ k : ℕ, m₁ + 5 ≤ k → gridTraj move k 1 = (1, 0)) ∧
    (∀ k : ℕ, m₁ + 4 ≤ k → gridTraj move k 2 = (2, 0)) ∧
    (∀ k : ℕ, m₁ + 3 ≤ k → gridTraj move k 3 = (3, 0)) := by
  have h1_m : gridTraj move m₁ 1 = (3, 0) := by
    have := gridTraj_const_between (move := move) (i := 1) (a := 0) (b := m₁)
      (fun k _ hk => by rw [hm1]; split_ifs <;> first | rfl | omega) m₁ (Nat.zero_le m₁) le_rfl
    simpa [gridTraj, sortingInitPos] using this
  have h2_m : gridTraj move m₁ 2 = (2, 0) := by
    have := gridTraj_const_between (move := move) (i := 2) (a := 0) (b := m₁)
      (fun k _ hk => by rw [hm2]; split_ifs <;> first | rfl | omega) m₁ (Nat.zero_le m₁) le_rfl
    simpa [gridTraj, sortingInitPos] using this
  have h3_m : gridTraj move m₁ 3 = (1, 0) := by
    have := gridTraj_const_between (move := move) (i := 3) (a := 0) (b := m₁)
      (fun k _ hk => by rw [hm3]; split_ifs <;> first | rfl | omega) m₁ (Nat.zero_le m₁) le_rfl
    simpa [gridTraj, sortingInitPos] using this
  have h1_1 : gridTraj move (m₁ + 1) 1 = (3, 0) := by
    have hm1m : move m₁ 1 = none := by simp [hm1]
    rw [gridTraj, gridStep_eq_self_of_none hm1m, h1_m]
  have h2_1 : gridTraj move (m₁ + 1) 2 = (2, 1) := by
    change gridStep (move m₁) (gridTraj move m₁) 2 = (2, 1)
    simp [gridStep, gridCand, otherRobotsClear, dirDelta, hm1, hm2, hm3, h1_m, h2_m, h3_m]
  have h3_1 : gridTraj move (m₁ + 1) 3 = (1, 0) := by
    have hm3m : move m₁ 3 = none := by simp [hm3]
    rw [gridTraj, gridStep_eq_self_of_none hm3m, h3_m]
  have h1_2 : gridTraj move (m₁ + 2) 1 = (3, 1) := by
    change gridStep (move (m₁ + 1)) (gridTraj move (m₁ + 1)) 1 = (3, 1)
    simp [gridStep, gridCand, otherRobotsClear, dirDelta, hm1, hm2, hm3, h1_1, h2_1, h3_1]
  have h2_2 : gridTraj move (m₁ + 2) 2 = (1, 1) := by
    change gridStep (move (m₁ + 1)) (gridTraj move (m₁ + 1)) 2 = (1, 1)
    simp [gridStep, gridCand, otherRobotsClear, dirDelta, hm1, hm2, hm3, h1_1, h2_1, h3_1]
  have h3_2 : gridTraj move (m₁ + 2) 3 = (2, 0) := by
    change gridStep (move (m₁ + 1)) (gridTraj move (m₁ + 1)) 3 = (2, 0)
    simp [gridStep, gridCand, otherRobotsClear, dirDelta, hm1, hm2, hm3, h1_1, h2_1, h3_1]
  have h1_3 : gridTraj move (m₁ + 3) 1 = (2, 1) := by
    change gridStep (move (m₁ + 2)) (gridTraj move (m₁ + 2)) 1 = (2, 1)
    simp [gridStep, gridCand, otherRobotsClear, dirDelta, hm1, hm2, hm3, h1_2, h2_2, h3_2]
  have h2_3 : gridTraj move (m₁ + 3) 2 = (1, 0) := by
    change gridStep (move (m₁ + 2)) (gridTraj move (m₁ + 2)) 2 = (1, 0)
    simp [gridStep, gridCand, otherRobotsClear, dirDelta, hm1, hm2, hm3, h1_2, h2_2, h3_2]
  have h3_3 : gridTraj move (m₁ + 3) 3 = (3, 0) := by
    change gridStep (move (m₁ + 2)) (gridTraj move (m₁ + 2)) 3 = (3, 0)
    simp [gridStep, gridCand, otherRobotsClear, dirDelta, hm1, hm2, hm3, h1_2, h2_2, h3_2]
  have h1_4 : gridTraj move (m₁ + 4) 1 = (1, 1) := by
    change gridStep (move (m₁ + 3)) (gridTraj move (m₁ + 3)) 1 = (1, 1)
    simp [gridStep, gridCand, otherRobotsClear, dirDelta, hm1, hm2, hm3, h1_3, h2_3, h3_3]
  have h2_4 : gridTraj move (m₁ + 4) 2 = (2, 0) := by
    change gridStep (move (m₁ + 3)) (gridTraj move (m₁ + 3)) 2 = (2, 0)
    simp [gridStep, gridCand, otherRobotsClear, dirDelta, hm1, hm2, hm3, h1_3, h2_3, h3_3]
  have h3_ge : ∀ k : ℕ, m₁ + 3 ≤ k → gridTraj move k 3 = (3, 0) := fun k hk => by
    have := gridTraj_const_of_none (move := move) (i := 3) (a := m₁ + 3)
      (fun m hm => by rw [hm3]; split_ifs <;> first | rfl | omega) k hk
    rwa [h3_3] at this
  have h2_ge : ∀ k : ℕ, m₁ + 4 ≤ k → gridTraj move k 2 = (2, 0) := fun k hk => by
    have := gridTraj_const_of_none (move := move) (i := 2) (a := m₁ + 4)
      (fun m hm => by rw [hm2]; split_ifs <;> first | rfl | omega) k hk
    rwa [h2_4] at this
  have h1_5 : gridTraj move (m₁ + 5) 1 = (1, 0) := by
    have h3_4 := h3_ge (m₁ + 4) (by omega)
    change gridStep (move (m₁ + 4)) (gridTraj move (m₁ + 4)) 1 = (1, 0)
    simp [gridStep, gridCand, otherRobotsClear, dirDelta, hm1, hm2, hm3, h1_4, h2_4, h3_4]
  have h1_ge : ∀ k : ℕ, m₁ + 5 ≤ k → gridTraj move k 1 = (1, 0) := fun k hk => by
    have := gridTraj_const_of_none (move := move) (i := 1) (a := m₁ + 5)
      (fun m hm => by rw [hm1]; split_ifs <;> first | rfl | omega) k hk
    rwa [h1_5] at this
  exact ⟨h1_ge, h2_ge, h3_ge⟩

end Papers.arxiv_2207_01048
