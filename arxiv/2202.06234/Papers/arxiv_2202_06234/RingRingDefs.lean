module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George Spahn, "Enumerating solutions to grid based puzzles with a fixed number of rows",
arXiv:2202.06234, https://arxiv.org/abs/2202.06234. Original paper copyright (c) 2022 George Spahn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Ring-Ring Definitions and Finite-State Automaton Transitions

This module defines the Ring-Ring rectangle-cover puzzle and the `k`-row finite-state transition
relation from Sections 1–2 and 4 of George Spahn's *Enumerating solutions to grid based puzzles with
a fixed number of rows* (`arXiv:2202.06234`).

A Ring-Ring solution on an $n \times k$ empty grid (`n` columns, `k` rows) is modeled genuinely as
a finite set `S : Finset (GridRect n k)` of axis-aligned rectangles `[c₁, c₂] × [r₁, r₂]` with
`c₁ < c₂` and `r₁ < r₂` such that at every grid cell `(c, r) : Fin n × Fin k`:

- no cell is left empty;
- no two rectangles share a corner, share a horizontal side, share a vertical side, or meet at a
  corner-edge T-junction;
- perpendicular crossing (one rectangle passing horizontally and another passing vertically through
  the same cell) is permitted.

## Main declarations

- `Papers.arxiv_2202_06234.RowPair`, `Papers.arxiv_2202_06234.GridRect`
- `Papers.arxiv_2202_06234.IsRingRingSolution`, `Papers.arxiv_2202_06234.RingRingSolution`,
  `Papers.arxiv_2202_06234.ringRingCount`
- `Papers.arxiv_2202_06234.IsRingRingState`, `Papers.arxiv_2202_06234.RingRingState`,
  `Papers.arxiv_2202_06234.emptyRingRingState`
- `Papers.arxiv_2202_06234.RingRingStep`, `Papers.arxiv_2202_06234.ringRingStep_comm`

## Source correspondence

- `main.tex` (Sections 1–2 and Section 4, lines 20–106, 112–114):
  definition of Ring-Ring solutions on an $n \times k$ empty grid and representation of active
  in-progress rectangles as disjoint 2-element subsets of the $k$ rows.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2202_06234

open Finset

@[expose] public section

section GridRectDef

/-- An ordered pair `(r₁, r₂)` of distinct rows in `Fin k` with `r₁ < r₂`, specifying the top and
bottom rows of a Ring-Ring rectangle. -/
@[ext]
structure RowPair (k : ℕ) where
  /-- Top row index of the rectangle. -/
  top : Fin k
  /-- Bottom row index of the rectangle. -/
  bot : Fin k
  /-- Strict ordering `top < bot` (every rectangle has height at least `2` cells). -/
  lt : top < bot
  deriving DecidableEq, Repr

/-- Fintype instance on `Papers.arxiv_2202_06234.RowPair k` via embedding into `Fin k × Fin k`.
-/
instance instFintypeRowPair (k : ℕ) : Fintype (RowPair k) :=
  Fintype.ofEquiv { p : Fin k × Fin k // p.1 < p.2 }
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p ↦ ⟨(p.top, p.bot), p.lt⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- An axis-aligned rectangle `[c₁, c₂] × [r₁, r₂]` on an `n × k` grid (`n` columns, `k` rows)
with `c₁ < c₂` and `r₁ < r₂`. -/
@[ext]
structure GridRect (n k : ℕ) where
  /-- Leftmost column index of the rectangle. -/
  left : Fin n
  /-- Rightmost column index of the rectangle. -/
  right : Fin n
  /-- Strict ordering `left < right` (every rectangle has width at least `2` cells). -/
  col_lt : left < right
  /-- Top and bottom row pair `(top, bot)` of the rectangle. -/
  rows : RowPair k
  deriving DecidableEq, Repr

/-- Fintype instance on `Papers.arxiv_2202_06234.GridRect n k`. -/
instance instFintypeGridRect (n k : ℕ) : Fintype (GridRect n k) :=
  Fintype.ofEquiv ({ p : Fin n × Fin n // p.1 < p.2 } × RowPair k)
    { toFun := fun p ↦ ⟨p.1.1.1, p.1.1.2, p.1.2, p.2⟩
      invFun := fun R ↦ ⟨⟨(R.left, R.right), R.col_lt⟩, R.rows⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Predicate that cell `(c, r)` is one of the four corners of rectangle `R`. -/
def GridRect.isCorner {n k : ℕ} (R : GridRect n k) (c : Fin n) (r : Fin k) : Prop :=
  (c = R.left ∨ c = R.right) ∧ (r = R.rows.top ∨ r = R.rows.bot)

/-- Definitional unfolding of `Papers.arxiv_2202_06234.GridRect.isCorner`. -/
theorem GridRect.isCorner_def {n k : ℕ} (R : GridRect n k) (c : Fin n) (r : Fin k) :
    R.isCorner c r = ((c = R.left ∨ c = R.right) ∧ (r = R.rows.top ∨ r = R.rows.bot)) := rfl

@[simp, grind =]
theorem GridRect.isCorner_iff {n k : ℕ} {R : GridRect n k} {c : Fin n} {r : Fin k} :
    R.isCorner c r ↔ (c = R.left ∨ c = R.right) ∧ (r = R.rows.top ∨ r = R.rows.bot) := Iff.rfl

instance instDecidableGridRectIsCorner {n k : ℕ} (R : GridRect n k) (c : Fin n) (r : Fin k) :
    Decidable (R.isCorner c r) := by
  unfold GridRect.isCorner
  infer_instance

/-- Predicate that rectangle `R` passes horizontally through the interior of a top or bottom side
at cell `(c, r)` (`R.left < c < R.right` and `r ∈ {R.rows.top, R.rows.bot}`). -/
def GridRect.isHorizPass {n k : ℕ} (R : GridRect n k) (c : Fin n) (r : Fin k) : Prop :=
  R.left < c ∧ c < R.right ∧ (r = R.rows.top ∨ r = R.rows.bot)

/-- Definitional unfolding of `Papers.arxiv_2202_06234.GridRect.isHorizPass`. -/
theorem GridRect.isHorizPass_def {n k : ℕ} (R : GridRect n k) (c : Fin n) (r : Fin k) :
    R.isHorizPass c r = (R.left < c ∧ c < R.right ∧ (r = R.rows.top ∨ r = R.rows.bot)) := rfl

@[simp, grind =]
theorem GridRect.isHorizPass_iff {n k : ℕ} {R : GridRect n k} {c : Fin n} {r : Fin k} :
    R.isHorizPass c r ↔ R.left < c ∧ c < R.right ∧ (r = R.rows.top ∨ r = R.rows.bot) := Iff.rfl

instance instDecidableGridRectIsHorizPass {n k : ℕ} (R : GridRect n k) (c : Fin n) (r : Fin k) :
    Decidable (R.isHorizPass c r) := by
  unfold GridRect.isHorizPass
  infer_instance

/-- Predicate that rectangle `R` passes vertically through the interior of a left or right side at
cell `(c, r)` (`c ∈ {R.left, R.right}` and `R.rows.top < r < R.rows.bot`). -/
def GridRect.isVertPass {n k : ℕ} (R : GridRect n k) (c : Fin n) (r : Fin k) : Prop :=
  (c = R.left ∨ c = R.right) ∧ R.rows.top < r ∧ r < R.rows.bot

/-- Definitional unfolding of `Papers.arxiv_2202_06234.GridRect.isVertPass`. -/
theorem GridRect.isVertPass_def {n k : ℕ} (R : GridRect n k) (c : Fin n) (r : Fin k) :
    R.isVertPass c r = ((c = R.left ∨ c = R.right) ∧ R.rows.top < r ∧ r < R.rows.bot) := rfl

@[simp, grind =]
theorem GridRect.isVertPass_iff {n k : ℕ} {R : GridRect n k} {c : Fin n} {r : Fin k} :
    R.isVertPass c r ↔ (c = R.left ∨ c = R.right) ∧ R.rows.top < r ∧ r < R.rows.bot := Iff.rfl

instance instDecidableGridRectIsVertPass {n k : ℕ} (R : GridRect n k) (c : Fin n) (r : Fin k) :
    Decidable (R.isVertPass c r) := by
  unfold GridRect.isVertPass
  infer_instance

/-- Predicate asserting that a finite collection `S : Finset (GridRect n k)` is a legal Ring-Ring
solution on an `n × k` empty grid: at every cell `(c, r)`, either exactly one rectangle has a
corner at `(c, r)` (and no rectangle passes horizontally or vertically through `(c, r)`), or no
rectangle has a corner at `(c, r)`, at most one passes horizontally, at most one passes vertically,
and at least one passes through `(c, r)`. -/
def IsRingRingSolution {n k : ℕ} (S : Finset (GridRect n k)) : Prop :=
  ∀ (c : Fin n) (r : Fin k),
    let nCor := (S.filter fun R ↦ R.isCorner c r).card
    let nH := (S.filter fun R ↦ R.isHorizPass c r).card
    let nV := (S.filter fun R ↦ R.isVertPass c r).card
    (nCor = 1 ∧ nH = 0 ∧ nV = 0) ∨ (nCor = 0 ∧ nH ≤ 1 ∧ nV ≤ 1 ∧ 1 ≤ nH + nV)

/-- Definitional unfolding of `Papers.arxiv_2202_06234.IsRingRingSolution`. -/
theorem isRingRingSolution_def {n k : ℕ} (S : Finset (GridRect n k)) :
    IsRingRingSolution S =
      ∀ (c : Fin n) (r : Fin k),
        let nCor := (S.filter fun R ↦ R.isCorner c r).card
        let nH := (S.filter fun R ↦ R.isHorizPass c r).card
        let nV := (S.filter fun R ↦ R.isVertPass c r).card
        (nCor = 1 ∧ nH = 0 ∧ nV = 0) ∨ (nCor = 0 ∧ nH ≤ 1 ∧ nV ≤ 1 ∧ 1 ≤ nH + nV) := rfl

instance instDecidableIsRingRingSolution {n k : ℕ} (S : Finset (GridRect n k)) :
    Decidable (IsRingRingSolution S) := by
  unfold IsRingRingSolution
  infer_instance

/-- The finite type of legal Ring-Ring solutions on an `n × k` grid (`n` columns, `k` rows). -/
def RingRingSolution (n k : ℕ) : Type :=
  { S : Finset (GridRect n k) // IsRingRingSolution S }

/-- Definitional unfolding of `Papers.arxiv_2202_06234.RingRingSolution`. -/
theorem ringRingSolution_def (n k : ℕ) :
    RingRingSolution n k = { S : Finset (GridRect n k) // IsRingRingSolution S } := rfl

instance instFintypeRingRingSolution (n k : ℕ) : Fintype (RingRingSolution n k) := by
  unfold RingRingSolution
  infer_instance

/-- The enumeration sequence $A_k(n)$ counting Ring-Ring solutions on an $n \times k$ empty grid
(`n` columns, `k` rows). -/
def ringRingCount (k n : ℕ) : ℕ :=
  Fintype.card (RingRingSolution n k)

/-- Definitional unfolding of `Papers.arxiv_2202_06234.ringRingCount`. -/
theorem ringRingCount_def (k n : ℕ) :
    ringRingCount k n = Fintype.card (RingRingSolution n k) := rfl

end GridRectDef

section RingRingAutomatonDefs

/-- Two row pairs are disjoint if their `{top, bot}` endpoints have no row in common. -/
def RowPair.Disjoint {k : ℕ} (p q : RowPair k) : Prop :=
  p.top ≠ q.top ∧ p.top ≠ q.bot ∧ p.bot ≠ q.top ∧ p.bot ≠ q.bot

/-- Definitional unfolding of `Papers.arxiv_2202_06234.RowPair.Disjoint`. -/
theorem RowPair.disjoint_def {k : ℕ} (p q : RowPair k) :
    p.Disjoint q = (p.top ≠ q.top ∧ p.top ≠ q.bot ∧ p.bot ≠ q.top ∧ p.bot ≠ q.bot) := rfl

@[simp, grind =]
theorem RowPair.disjoint_iff {k : ℕ} {p q : RowPair k} :
    p.Disjoint q ↔ p.top ≠ q.top ∧ p.top ≠ q.bot ∧ p.bot ≠ q.top ∧ p.bot ≠ q.bot := Iff.rfl

instance instDecidableRowPairDisjoint {k : ℕ} (p q : RowPair k) : Decidable (p.Disjoint q) := by
  unfold RowPair.Disjoint
  infer_instance

/-- A valid Ring-Ring state on `k` rows is a finite set of pairwise-disjoint `RowPair k`s
(equivalently, a set of disjoint 2-element subsets of the `k` rows). -/
def IsRingRingState {k : ℕ} (s : Finset (RowPair k)) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.Disjoint q

/-- Definitional unfolding of `Papers.arxiv_2202_06234.IsRingRingState`. -/
theorem isRingRingState_def {k : ℕ} (s : Finset (RowPair k)) :
    IsRingRingState s = ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.Disjoint q := rfl

@[simp, grind =]
theorem isRingRingState_iff {k : ℕ} {s : Finset (RowPair k)} :
    IsRingRingState s ↔ ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.Disjoint q := Iff.rfl

instance instDecidableIsRingRingState {k : ℕ} (s : Finset (RowPair k)) :
    Decidable (IsRingRingState s) := by
  unfold IsRingRingState
  infer_instance

/-- The finite state type of the `k`-row Ring-Ring automaton. -/
def RingRingState (k : ℕ) : Type :=
  { s : Finset (RowPair k) // IsRingRingState s }

/-- Definitional unfolding of `Papers.arxiv_2202_06234.RingRingState`. -/
theorem ringRingState_def (k : ℕ) :
    RingRingState k = { s : Finset (RowPair k) // IsRingRingState s } := rfl

instance instDecidableEqRingRingState (k : ℕ) : DecidableEq (RingRingState k) := by
  unfold RingRingState
  infer_instance

instance instFintypeRingRingState (k : ℕ) : Fintype (RingRingState k) := by
  unfold RingRingState
  infer_instance

/-- The empty state (no rectangles in progress), serving as both the start and accepting state. -/
def emptyRingRingState (k : ℕ) : RingRingState k :=
  ⟨∅, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩

/-- Definitional unfolding of `Papers.arxiv_2202_06234.emptyRingRingState`. -/
theorem emptyRingRingState_def (k : ℕ) :
    emptyRingRingState k = ⟨∅, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩ := rfl

@[simp, grind =]
theorem val_emptyRingRingState (k : ℕ) : (emptyRingRingState k).1 = ∅ := rfl

/-- Local cell legality for a single column transitioning from active state `s` to next state `s'`:
- Continuing rectangles `C = s ∩ s'` pass horizontally at rows `p.top` and `p.bot`.
- Ending rectangles `E = s \ s'` and starting rectangles `B = s' \ s` have corners at `p.top` and
  `p.bot` and pass vertically through rows strictly between `p.top` and `p.bot`.

A rectangle cannot both end and immediately start with the exact same row pair in the same column
because two corners cannot occupy the same cell, so `E = s \ s'`, `B = s' \ s`, and `C = s ∩ s'`
are uniquely determined by `(s, s')`. -/
def RingRingStep (k : ℕ) (s s' : RingRingState k) : Prop :=
  let C := s.1 ∩ s'.1
  let EB := (s.1 \ s'.1) ∪ (s'.1 \ s.1)
  ∀ r : Fin k,
    let nCor := (EB.filter fun p ↦ r = p.top ∨ r = p.bot).card
    let nH := (C.filter fun p ↦ r = p.top ∨ r = p.bot).card
    let nV := (EB.filter fun p ↦ p.top < r ∧ r < p.bot).card
    (nCor = 1 ∧ nH = 0 ∧ nV = 0) ∨ (nCor = 0 ∧ nH ≤ 1 ∧ nV ≤ 1 ∧ 1 ≤ nH + nV)

/-- Definitional unfolding of `Papers.arxiv_2202_06234.RingRingStep`. -/
theorem ringRingStep_def (k : ℕ) (s s' : RingRingState k) :
    RingRingStep k s s' =
      (let C := s.1 ∩ s'.1
       let EB := (s.1 \ s'.1) ∪ (s'.1 \ s.1)
       ∀ r : Fin k,
         let nCor := (EB.filter fun p ↦ r = p.top ∨ r = p.bot).card
         let nH := (C.filter fun p ↦ r = p.top ∨ r = p.bot).card
         let nV := (EB.filter fun p ↦ p.top < r ∧ r < p.bot).card
         (nCor = 1 ∧ nH = 0 ∧ nV = 0) ∨ (nCor = 0 ∧ nH ≤ 1 ∧ nV ≤ 1 ∧ 1 ≤ nH + nV)) := rfl

instance instDecidableRelRingRingStep (k : ℕ) : DecidableRel (RingRingStep k) := fun s s' ↦ by
  unfold RingRingStep
  infer_instance

/-- Symmetry of the Ring-Ring transition relation: reversing a grid left-to-right swaps starting
and ending rectangles while leaving `s ∩ s'` and `(s \ s') ∪ (s' \ s)` unchanged. -/
theorem ringRingStep_comm {k : ℕ} {s s' : RingRingState k} :
    RingRingStep k s s' ↔ RingRingStep k s' s := by
  simp only [ringRingStep_def, Finset.inter_comm, Finset.union_comm]

end RingRingAutomatonDefs

end

end Papers.arxiv_2202_06234
