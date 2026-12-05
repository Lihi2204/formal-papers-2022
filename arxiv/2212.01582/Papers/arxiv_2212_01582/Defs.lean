module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tiskin, "The Chv\'atal-Sankoff
   problem: Understanding random string comparison through stochastic processes",
   arXiv:2212.01582, https://arxiv.org/abs/2212.01582. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.EditDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core LCS Grid, Transposition Network, and Particle Evolution Carriers

This module defines the shared combinatorial and dynamical carriers for comparing finite and
semi-infinite words via longest common subsequence (LCS) grids, comparator transposition networks,
and doubly-infinite particle-hole diagonal evolutions:

- Probability complement `probCompl` ($\bar{z} = 1 - z$) and binary match/mismatch cell typing
  `matchCellType`.
- Directed $(m + 1) \times (n + 1)$ LCS grid steps `LCSGridStep` and monotone grid walks
  `LCSGridWalk`, together with the equivalence between maximum diagonal-edge count and
  `List.lcsLength`.
- Sorting comparator gates `comparatorGate`, binary particle-hole cell transitions `cellStep`,
  and rectangular transposition networks `rectSiteLeft` / `rectSiteTop` (specialized to finite word
  pairs in `lcsRectLeft` / `lcsRectTop`).
- Doubly-infinite anti-diagonal site configurations `SiteConfig`, step initial condition
  `stepInitConfig`, parity-exchanging symmetry and duality involutions (`shiftFlipConfig`,
  `revFlipConfig`, `dualSiteConfig`), alternating diagonal half-steps (`halfStepEven`,
  `halfStepOdd`, `diagStep`, `diagHalfSteps`), and the quarter-plane Chvátal–Sankoff model state
  (`csCellType`, `csHalfStepCells`, `csDiagHalfState`, `csDiagState`) bridged to the rectangular
  transposition network.

## Main declarations

- `Papers.arxiv_2212_01582.probCompl`, `Papers.arxiv_2212_01582.matchCellType`
- `Papers.arxiv_2212_01582.LCSGridStep`, `Papers.arxiv_2212_01582.LCSGridWalk`,
  `Papers.arxiv_2212_01582.isGreatest_lcsGridWalk_diagCount`
- `Papers.arxiv_2212_01582.comparatorGate`, `Papers.arxiv_2212_01582.cellStep`,
  `Papers.arxiv_2212_01582.rectSiteLeft`, `Papers.arxiv_2212_01582.rectSiteTop`,
  `Papers.arxiv_2212_01582.lcsRectLeft`, `Papers.arxiv_2212_01582.lcsRectTop`
- `Papers.arxiv_2212_01582.SiteConfig`, `Papers.arxiv_2212_01582.stepInitConfig`,
  `Papers.arxiv_2212_01582.shiftFlipConfig`, `Papers.arxiv_2212_01582.revFlipConfig`,
  `Papers.arxiv_2212_01582.dualSiteConfig`
- `Papers.arxiv_2212_01582.halfStepEven`, `Papers.arxiv_2212_01582.halfStepOdd`,
  `Papers.arxiv_2212_01582.diagStep`, `Papers.arxiv_2212_01582.diagHalfSteps`,
  `Papers.arxiv_2212_01582.csCellType`, `Papers.arxiv_2212_01582.csHalfStepCells`,
  `Papers.arxiv_2212_01582.csDiagHalfState`, `Papers.arxiv_2212_01582.csDiagState`

## Source correspondence

- `arXiv:2212.01582` (`cs-problem_jms.tex`):
  - Section 3 (*LCS grid*, *Sticky braids*, *Transposition networks*, lines 387–540):
    `matchCellType`, `LCSGridStep`, `LCSGridWalk`, `exists_lcsGridWalk_lcsLength`,
    `lcsGridWalk_le_lcsLength`, `isGreatest_lcsGridWalk_diagCount`, `comparatorGate`,
    `comparatorGate_idem`, `cellStep`, `cellStep_toNat_add`, `rectSiteLeft`, `rectSiteTop`,
    `lcsRectCellType`, `lcsRectLeft`, `lcsRectTop`.
  - Section 4 (*Model CS*, *Evolution*, *Duality*, lines 557–660):
    `SiteConfig`, `stepInitConfig`, `dualSiteConfig`, `dualSiteConfig_stepInitConfig`,
    `halfStepEven`, `halfStepOdd`, `diagStep`, `diagHalfSteps`, `csCellType`, `csHalfStepCells`,
    `csDiagHalfState`, `csDiagState`, `dualSiteConfig_csDiagState`,
    `csDiagHalfState_sub_one_eq_rectSiteLeft`, `csDiagHalfState_sub_eq_rectSiteTop`.
  - Section 5 (*Other notation*, line 705) and Section 7 (`def-alt`, lines 975–988):
    `probCompl`, `shiftFlipConfig`, `revFlipConfig`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_01582

/-! ### Section 1: Probability complement and binary match/mismatch conventions -/

/-- Complement $\bar{z} = 1 - z$ of a real number $z \in \mathbb{R}$, representing the
complementary probability when $z \in [0, 1]$. -/
def probCompl (z : ℝ) : ℝ := 1 - z

/-- Definitional unfolding of `probCompl` as $1 - z$. -/
@[grind =] lemma probCompl_def (z : ℝ) : probCompl z = 1 - z := by rfl

@[simp, grind =] lemma probCompl_zero : probCompl 0 = 1 := by simp [probCompl]

@[simp, grind =] lemma probCompl_one : probCompl 1 = 0 := by simp [probCompl]

/-- Double complementation on $\mathbb{R}$ is the identity: $\overline{\bar{z}} = z$. -/
@[simp, grind =] lemma probCompl_probCompl (z : ℝ) : probCompl (probCompl z) = z := by
  simp [probCompl]

@[simp, grind =] lemma add_probCompl (z : ℝ) : z + probCompl z = 1 := by simp [probCompl]

@[simp, grind =] lemma probCompl_add (z : ℝ) : probCompl z + z = 1 := by simp [probCompl]

@[simp, grind =] lemma probCompl_nonneg_iff {z : ℝ} : 0 ≤ probCompl z ↔ z ≤ 1 := sub_nonneg

@[simp, grind =] lemma probCompl_le_one_iff {z : ℝ} : probCompl z ≤ 1 ↔ 0 ≤ z := sub_le_self_iff 1

/-- If $z \le 1$, then its probability complement $\bar{z}$ is nonnegative. -/
lemma probCompl_nonneg {z : ℝ} (hz : z ≤ 1) : 0 ≤ probCompl z := sub_nonneg.mpr hz

/-- If $0 \le z$, then its probability complement $\bar{z}$ is at most $1$. -/
lemma probCompl_le_one {z : ℝ} (hz : 0 ≤ z) : probCompl z ≤ 1 := sub_le_self 1 hz

/-- The unit interval $[0, 1]$ is closed under `probCompl`. -/
lemma probCompl_mem_Icc {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    probCompl z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨probCompl_nonneg hz.2, probCompl_le_one hz.1⟩

/-- Binary cell type determined by comparing characters $a$ and $b$: `false` denotes a match cell
($a = b$, carrying a diagonal LCS grid edge and no comparator) and `true` denotes a mismatch cell
($a \ne b$, carrying a sorting comparator). -/
def matchCellType {α : Type*} [DecidableEq α] (a b : α) : Bool := decide (a ≠ b)

/-- Definitional unfolding of `matchCellType`. -/
@[grind =] lemma matchCellType_def {α : Type*} [DecidableEq α] (a b : α) :
    matchCellType a b = decide (a ≠ b) := by rfl

@[simp, grind =] lemma matchCellType_eq_false_iff {α : Type*} [DecidableEq α] {a b : α} :
    matchCellType a b = false ↔ a = b := by
  simp [matchCellType]

@[simp, grind =] lemma matchCellType_eq_true_iff {α : Type*} [DecidableEq α] {a b : α} :
    matchCellType a b = true ↔ a ≠ b := by
  simp [matchCellType]

@[simp, grind =] lemma matchCellType_self {α : Type*} [DecidableEq α] (a : α) :
    matchCellType a a = false := by
  simp

/-- Character comparison cell type is symmetric in its two character arguments. -/
lemma matchCellType_comm {α : Type*} [DecidableEq α] (a b : α) :
    matchCellType a b = matchCellType b a := by
  by_cases h : a = b
  · subst h; rfl
  · rw [matchCellType_eq_true_iff.mpr h, matchCellType_eq_true_iff.mpr (Ne.symm h)]

/-- On binary characters in `Bool`, `matchCellType` coincides with boolean disequality `bne`. -/
@[simp, grind =] lemma matchCellType_bool (a b : Bool) : matchCellType a b = bne a b := by
  cases a <;> cases b <;> rfl

/-! ### Section 2: LCS grid and monotone grid walks -/

/-- A single directed edge in the $(|a| + 1) \times (|b| + 1)$ LCS grid of finite words $a$ and
$b$, indexed by `(row, col)` coordinates and a boolean flag recording whether the step traverses a
diagonal match edge. -/
inductive LCSGridStep {α : Type*} (a b : List α) : ℕ × ℕ → ℕ × ℕ → Bool → Prop
  /-- Horizontal step rightwards from $(i, j)$ to $(i, j + 1)$ along row $i$. -/
  | right {i j : ℕ} (hi : i ≤ a.length) (hj : j < b.length) :
      LCSGridStep a b (i, j) (i, j + 1) false
  /-- Vertical step downwards from $(i, j)$ to $(i + 1, j)$ along column $j$. -/
  | down {i j : ℕ} (hi : i < a.length) (hj : j ≤ b.length) :
      LCSGridStep a b (i, j) (i + 1, j) false
  /-- Diagonal step from $(i, j)$ to $(i + 1, j + 1)$ across a matching cell $a_i = b_j$. -/
  | diag {i j : ℕ} (hi : i < a.length) (hj : j < b.length) (hmatch : a[i] = b[j]) :
      LCSGridStep a b (i, j) (i + 1, j + 1) true

/-- A directed walk in the LCS grid of $a$ and $b$ from node $p$ to node $q$ traversing exactly
$d$ diagonal match edges. -/
inductive LCSGridWalk {α : Type*} (a b : List α) : ℕ × ℕ → ℕ × ℕ → ℕ → Prop
  /-- Zero-edge walk at a valid grid node $p \in \{0, \dots, |a|\} \times \{0, \dots, |b|\}$. -/
  | nil (p : ℕ × ℕ) (hp1 : p.1 ≤ a.length) (hp2 : p.2 ≤ b.length) : LCSGridWalk a b p p 0
  /-- Prepend a single grid step onto a walk from $q$ to $r$, incrementing the diagonal count iff
  the step is diagonal. -/
  | cons {p q r : ℕ × ℕ} {isDiag : Bool} {d : ℕ} :
      LCSGridStep a b p q isDiag → LCSGridWalk a b q r d →
        LCSGridWalk a b p r (d + cond isDiag 1 0)

private lemma LCSGridStep.shift_down {α : Type*} (x : α) {a b : List α} {p q : ℕ × ℕ}
    {isDiag : Bool} (hs : LCSGridStep a b p q isDiag) :
    LCSGridStep (x :: a) b (p.1 + 1, p.2) (q.1 + 1, q.2) isDiag := by
  cases hs with
  | right hi hj => exact .right (Nat.succ_le_succ hi) hj
  | down hi hj => exact .down (Nat.succ_lt_succ hi) hj
  | diag hi hj hm => exact .diag (Nat.succ_lt_succ hi) hj (by simpa using hm)

private lemma LCSGridStep.shift_right {α : Type*} (y : α) {a b : List α} {p q : ℕ × ℕ}
    {isDiag : Bool} (hs : LCSGridStep a b p q isDiag) :
    LCSGridStep a (y :: b) (p.1, p.2 + 1) (q.1, q.2 + 1) isDiag := by
  cases hs with
  | right hi hj => exact .right hi (Nat.succ_lt_succ hj)
  | down hi hj => exact .down hi (Nat.succ_le_succ hj)
  | diag hi hj hm => exact .diag hi (Nat.succ_lt_succ hj) (by simpa using hm)

private lemma LCSGridWalk.shift_down {α : Type*} (x : α) {a b : List α} {p q : ℕ × ℕ} {d : ℕ}
    (hw : LCSGridWalk a b p q d) :
    LCSGridWalk (x :: a) b (p.1 + 1, p.2) (q.1 + 1, q.2) d := by
  induction hw with
  | nil p hp1 hp2 => exact .nil (p.1 + 1, p.2) (Nat.succ_le_succ hp1) hp2
  | cons hs _ ih => exact .cons (hs.shift_down x) ih

private lemma LCSGridWalk.shift_right {α : Type*} (y : α) {a b : List α} {p q : ℕ × ℕ} {d : ℕ}
    (hw : LCSGridWalk a b p q d) :
    LCSGridWalk a (y :: b) (p.1, p.2 + 1) (q.1, q.2 + 1) d := by
  induction hw with
  | nil p hp1 hp2 => exact .nil (p.1, p.2 + 1) hp1 (Nat.succ_le_succ hp2)
  | cons hs _ ih => exact .cons (hs.shift_right y) ih

private lemma lcsLength_le_cons_left {α : Type*} [DecidableEq α] (x : α) (u v : List α) :
    List.lcsLength u v ≤ List.lcsLength (x :: u) v := by
  rw [← List.length_lcs]
  exact List.length_le_lcsLength_of_sublist ((List.lcs_sublist_left u v).cons x)
    (List.lcs_sublist_right u v)

private lemma lcsLength_le_cons_right {α : Type*} [DecidableEq α] (u : List α) (y : α)
    (v : List α) : List.lcsLength u v ≤ List.lcsLength u (y :: v) := by
  rw [← List.length_lcs]
  exact List.length_le_lcsLength_of_sublist (List.lcs_sublist_left u v)
    ((List.lcs_sublist_right u v).cons y)

/-- There exists a monotone walk in the LCS grid of $a$ and $b$ from $(0, 0)$ to
$(|a|, |b|)$ traversing exactly `List.lcsLength a b` diagonal edges. -/
theorem exists_lcsGridWalk_lcsLength {α : Type*} [DecidableEq α] (a b : List α) :
    LCSGridWalk a b (0, 0) (a.length, b.length) (List.lcsLength a b) := by
  induction a generalizing b with
  | nil =>
    induction b with
    | nil => simpa using LCSGridWalk.nil (0, 0) (Nat.zero_le _) (Nat.zero_le _)
    | cons y v ih_v =>
      simpa using LCSGridWalk.cons
        (.right (Nat.zero_le _) (Nat.zero_lt_succ v.length)) (ih_v.shift_right y)
  | cons x u ih_u =>
    induction b with
    | nil =>
      simpa using LCSGridWalk.cons (.down (Nat.zero_lt_succ u.length) (Nat.zero_le _))
        ((ih_u []).shift_down x)
    | cons y v ih_v =>
      rw [List.lcsLength_cons_cons]
      split_ifs with hxy
      · exact .cons (.diag (Nat.zero_lt_succ u.length) (Nat.zero_lt_succ v.length)
          (by simpa using hxy)) (((ih_u v).shift_down x).shift_right y)
      · by_cases hle : List.lcsLength u (y :: v) ≤ List.lcsLength (x :: u) v
        · rw [max_eq_right hle]
          simpa using LCSGridWalk.cons
            (.right (Nat.zero_le _) (Nat.zero_lt_succ v.length)) (ih_v.shift_right y)
        · rw [max_eq_left (Nat.le_of_not_le hle)]
          simpa using LCSGridWalk.cons
            (.down (Nat.zero_lt_succ u.length) (Nat.zero_le _)) ((ih_u (y :: v)).shift_down x)

private lemma lcsGridWalk_le_lcsLength_drop {α : Type*} [DecidableEq α] {a b : List α}
    {p q : ℕ × ℕ} {d : ℕ} (hw : LCSGridWalk a b p q d) :
    d ≤ List.lcsLength (a.drop p.1) (b.drop p.2) := by
  induction hw with
  | nil _ _ _ => exact Nat.zero_le _
  | cons hs _ ih =>
    cases hs with
    | @right i j _ hj =>
      rw [List.drop_eq_getElem_cons hj]
      exact ih.trans (lcsLength_le_cons_right (a.drop i) b[j] (b.drop (j + 1)))
    | @down i j hi _ =>
      rw [List.drop_eq_getElem_cons hi]
      exact ih.trans (lcsLength_le_cons_left a[i] (a.drop (i + 1)) (b.drop j))
    | @diag i j hi hj hm =>
      rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, List.lcsLength_cons_cons]
      simp [hm, ih]

/-- Every monotone walk in the LCS grid of $a$ and $b$ from $(0, 0)$ to $(|a|, |b|)$ traverses at
most `List.lcsLength a b` diagonal edges. -/
theorem lcsGridWalk_le_lcsLength {α : Type*} [DecidableEq α] {a b : List α} {d : ℕ}
    (hw : LCSGridWalk a b (0, 0) (a.length, b.length) d) : d ≤ List.lcsLength a b := by
  simpa using lcsGridWalk_le_lcsLength_drop hw

/-- Grid-path characterization of longest common subsequence length: `List.lcsLength a b` is the
maximum number of diagonal match edges along a walk from $(0, 0)$ to $(|a|, |b|)$ in the LCS grid
of $a$ and $b$. -/
theorem isGreatest_lcsGridWalk_diagCount {α : Type*} [DecidableEq α] (a b : List α) :
    IsGreatest {d : ℕ | LCSGridWalk a b (0, 0) (a.length, b.length) d} (List.lcsLength a b) :=
  ⟨exists_lcsGridWalk_lcsLength a b, fun _ hw ↦ lcsGridWalk_le_lcsLength hw⟩

/-! ### Section 3: Comparator gates, sticky braids, and rectangular transposition networks -/

/-- Two-wire comparator gate over a linearly ordered carrier: a mismatch cell (`true`) sorts its
pair of inputs into `(min x y, max x y)`, whereas a match cell (`false`) transmits `(x, y)`
unchanged. -/
def comparatorGate {α : Type*} [LinearOrder α] (isMismatch : Bool) (x y : α) : α × α :=
  if isMismatch then (min x y, max x y) else (x, y)

/-- Definitional unfolding of `comparatorGate`. -/
@[grind =] lemma comparatorGate_def {α : Type*} [LinearOrder α] (isMismatch : Bool) (x y : α) :
    comparatorGate isMismatch x y = if isMismatch then (min x y, max x y) else (x, y) := by rfl

@[simp, grind =] lemma comparatorGate_false {α : Type*} [LinearOrder α] (x y : α) :
    comparatorGate false x y = (x, y) := by rfl

@[simp, grind =] lemma comparatorGate_true {α : Type*} [LinearOrder α] (x y : α) :
    comparatorGate true x y = (min x y, max x y) := by rfl

/-- When inputs satisfy $x \le y$, `comparatorGate` leaves `(x, y)` unchanged for both match and
mismatch cells. -/
lemma comparatorGate_of_le {α : Type*} [LinearOrder α] (c : Bool) {x y : α} (hxy : x ≤ y) :
    comparatorGate c x y = (x, y) := by
  cases c
  · rfl
  · simp [min_eq_left hxy, max_eq_right hxy]

/-- Sticky-braid ($0$-Hecke) idempotence of a mismatch comparator gate: sorting an already
comparator-sorted pair produces the same `(min x y, max x y)` output. -/
@[grind =] theorem comparatorGate_idem {α : Type*} [LinearOrder α] (x y : α) :
    comparatorGate true (comparatorGate true x y).1 (comparatorGate true x y).2 =
      comparatorGate true x y := by
  simpa only [comparatorGate_true] using comparatorGate_of_le true (min_le_max (a := x) (b := y))

/-- Binary transposition-network cell transition mapping `(leftEntry, topEntry)` to
`(bottomExit, rightExit)`, where `false` represents a hole ($\circ$) and `true` represents a
particle ($\bullet$). -/
def cellStep (cellType leftEntry topEntry : Bool) : Bool × Bool :=
  comparatorGate cellType leftEntry topEntry

/-- Definitional unfolding of `cellStep` as `comparatorGate` on `Bool`. -/
@[grind =] lemma cellStep_def (cellType leftEntry topEntry : Bool) :
    cellStep cellType leftEntry topEntry = comparatorGate cellType leftEntry topEntry := by rfl

@[simp, grind =] lemma cellStep_false_false (c : Bool) :
    cellStep c false false = (false, false) := by
  cases c <;> rfl

@[simp, grind =] lemma cellStep_false_true (c : Bool) :
    cellStep c false true = (false, true) := by
  cases c <;> rfl

@[simp, grind =] lemma cellStep_true_true (c : Bool) :
    cellStep c true true = (true, true) := by
  cases c <;> rfl

@[simp, grind =] lemma cellStep_false_true_false :
    cellStep false true false = (true, false) := by rfl

@[simp, grind =] lemma cellStep_true_true_false :
    cellStep true true false = (false, true) := by rfl

/-- A match cell (`false`) transmits `(leftEntry, topEntry)` directly to `(bottomExit, rightExit)`.
-/
lemma cellStep_match (x y : Bool) : cellStep false x y = (x, y) := by rfl

/-- A mismatch cell (`true`) sends `x && y` to `bottomExit` and `x || y` to `rightExit`. -/
lemma cellStep_mismatch (x y : Bool) : cellStep true x y = (x && y, x || y) := by
  cases x <;> cases y <;> rfl

/-- Particle conservation across any transposition-network cell: the number of exiting particles
equals the number of entering particles. -/
theorem cellStep_toNat_add (c x y : Bool) :
    (cellStep c x y).1.toNat + (cellStep c x y).2.toNat = x.toNat + y.toNat := by
  cases c <;> cases x <;> cases y <;> rfl

/-- Local cell duality: exchanging left and top entries while complementing particles and holes
exchanges bottom and right exits with simultaneous particle-hole complementation. -/
theorem cellStep_not_swap (c x y : Bool) :
    cellStep c (!y) (!x) = (!(cellStep c x y).2, !(cellStep c x y).1) := by
  cases c <;> cases x <;> cases y <;> rfl

private def rowLeft (rowCells : ℕ → Bool) (left0 : Bool) (topRow : ℕ → Bool) : ℕ → Bool
  | 0 => left0
  | j + 1 => (cellStep (rowCells j) (rowLeft rowCells left0 topRow j) (topRow j)).2

private def rowBot (rowCells : ℕ → Bool) (left0 : Bool) (topRow : ℕ → Bool) (j : ℕ) : Bool :=
  (cellStep (rowCells j) (rowLeft rowCells left0 topRow j) (topRow j)).1

/-- Horizontal-edge site value in a quarter-plane or rectangular transposition network:
`rectSiteTop cellTypes leftIn topIn i j` is the value on the horizontal edge between row $i - 1$
and row $i$ at column $j$ (the top entry of cell $(i, j)$). -/
def rectSiteTop (cellTypes : ℕ → ℕ → Bool) (leftIn topIn : ℕ → Bool) : ℕ → ℕ → Bool
  | 0 => topIn
  | i + 1 => rowBot (cellTypes i) (leftIn i) (rectSiteTop cellTypes leftIn topIn i)

/-- Vertical-edge site value in a quarter-plane or rectangular transposition network:
`rectSiteLeft cellTypes leftIn topIn i j` is the value on the vertical edge between column $j - 1$
and column $j$ at row $i$ (the left entry of cell $(i, j)$). -/
def rectSiteLeft (cellTypes : ℕ → ℕ → Bool) (leftIn topIn : ℕ → Bool) (i j : ℕ) : Bool :=
  rowLeft (cellTypes i) (leftIn i) (rectSiteTop cellTypes leftIn topIn i) j

@[simp, grind =] lemma rectSiteLeft_zero (cellTypes : ℕ → ℕ → Bool) (leftIn topIn : ℕ → Bool)
    (i : ℕ) : rectSiteLeft cellTypes leftIn topIn i 0 = leftIn i := by rfl

@[simp, grind =] lemma rectSiteTop_zero (cellTypes : ℕ → ℕ → Bool) (leftIn topIn : ℕ → Bool)
    (j : ℕ) : rectSiteTop cellTypes leftIn topIn 0 j = topIn j := by rfl

@[simp, grind =] lemma rectSiteTop_succ (cellTypes : ℕ → ℕ → Bool) (leftIn topIn : ℕ → Bool)
    (i j : ℕ) : rectSiteTop cellTypes leftIn topIn (i + 1) j =
      (cellStep (cellTypes i j) (rectSiteLeft cellTypes leftIn topIn i j)
        (rectSiteTop cellTypes leftIn topIn i j)).1 := by rfl

@[simp, grind =] lemma rectSiteLeft_succ (cellTypes : ℕ → ℕ → Bool) (leftIn topIn : ℕ → Bool)
    (i j : ℕ) : rectSiteLeft cellTypes leftIn topIn i (j + 1) =
      (cellStep (cellTypes i j) (rectSiteLeft cellTypes leftIn topIn i j)
        (rectSiteTop cellTypes leftIn topIn i j)).2 := by rfl

/-- Joint cell-step recurrence relating the bottom and right exit sites of cell $(i, j)$ to its
left and top entry sites. -/
theorem rectSite_cellStep (cellTypes : ℕ → ℕ → Bool) (leftIn topIn : ℕ → Bool) (i j : ℕ) :
    (rectSiteTop cellTypes leftIn topIn (i + 1) j, rectSiteLeft cellTypes leftIn topIn i (j + 1)) =
      cellStep (cellTypes i j) (rectSiteLeft cellTypes leftIn topIn i j)
        (rectSiteTop cellTypes leftIn topIn i j) := by rfl

/-- Locality of `rectSiteTop`: the horizontal site at $(i, j)$ depends only on cell types in
$\{0, \dots, i - 1\} \times \{0, \dots, j\}$, left inputs below $i$, and top inputs up to $j$. -/
theorem rectSiteTop_congr {c₁ c₂ : ℕ → ℕ → Bool} {l₁ l₂ t₁ t₂ : ℕ → Bool} {i j : ℕ}
    (hc : ∀ i' < i, ∀ j' ≤ j, c₁ i' j' = c₂ i' j')
    (hl : ∀ i' < i, l₁ i' = l₂ i') (ht : ∀ j' ≤ j, t₁ j' = t₂ j') :
    rectSiteTop c₁ l₁ t₁ i j = rectSiteTop c₂ l₂ t₂ i j := by
  induction i generalizing j with
  | zero => exact ht j le_rfl
  | succ i ih =>
    have hleft : ∀ k ≤ j, rectSiteLeft c₁ l₁ t₁ i k = rectSiteLeft c₂ l₂ t₂ i k := by
      intro k hk
      induction k with
      | zero => exact hl i (Nat.lt_succ_self i)
      | succ k ihk =>
        have hkj : k < j := Nat.lt_of_succ_le hk
        simp only [rectSiteLeft_succ, hc i (Nat.lt_succ_self i) k hkj.le, ihk hkj.le,
          ih (fun i' hi' j' hj' ↦ hc i' (Nat.lt_succ_of_lt hi') j' (hj'.trans hkj.le))
            (fun i' hi' ↦ hl i' (Nat.lt_succ_of_lt hi')) (fun j' hj' ↦ ht j' (hj'.trans hkj.le))]
    simp only [rectSiteTop_succ, hc i (Nat.lt_succ_self i) j le_rfl, hleft j le_rfl,
      ih (fun i' hi' j' hj' ↦ hc i' (Nat.lt_succ_of_lt hi') j' hj')
        (fun i' hi' ↦ hl i' (Nat.lt_succ_of_lt hi')) ht]

/-- Locality of `rectSiteLeft`: the vertical site at $(i, j)$ depends only on cell types in
$\{0, \dots, i\} \times \{0, \dots, j - 1\}$, left inputs up to $i$, and top inputs below $j$. -/
theorem rectSiteLeft_congr {c₁ c₂ : ℕ → ℕ → Bool} {l₁ l₂ t₁ t₂ : ℕ → Bool} {i j : ℕ}
    (hc : ∀ i' ≤ i, ∀ j' < j, c₁ i' j' = c₂ i' j')
    (hl : ∀ i' ≤ i, l₁ i' = l₂ i') (ht : ∀ j' < j, t₁ j' = t₂ j') :
    rectSiteLeft c₁ l₁ t₁ i j = rectSiteLeft c₂ l₂ t₂ i j := by
  induction j with
  | zero => exact hl i le_rfl
  | succ j ih =>
    simp only [rectSiteLeft_succ, hc i le_rfl j (Nat.lt_succ_self j),
      ih (fun i' hi' j' hj' ↦ hc i' hi' j' (Nat.lt_succ_of_lt hj'))
        (fun j' hj' ↦ ht j' (Nat.lt_succ_of_lt hj')),
      rectSiteTop_congr (fun i' hi' j' hj' ↦ hc i' hi'.le j' (Nat.lt_succ_of_le hj'))
        (fun i' hi' ↦ hl i' hi'.le) (fun j' hj' ↦ ht j' (Nat.lt_succ_of_le hj'))]

/-- Cell-type matrix associated to finite words $a$ and $b$, padded by match cells (`false`)
outside $\{0, \dots, |a| - 1\} \times \{0, \dots, |b| - 1\}$. -/
def lcsRectCellType {α : Type*} [DecidableEq α] (a b : List α) (i j : ℕ) : Bool :=
  if h : i < a.length ∧ j < b.length then matchCellType a[i] b[j] else false

@[grind =] lemma lcsRectCellType_def {α : Type*} [DecidableEq α] (a b : List α) (i j : ℕ) :
    lcsRectCellType a b i j =
      if h : i < a.length ∧ j < b.length then matchCellType a[i] b[j] else false := by rfl

@[simp, grind =] lemma lcsRectCellType_of_lt {α : Type*} [DecidableEq α] (a b : List α) {i j : ℕ}
    (hi : i < a.length) (hj : j < b.length) :
    lcsRectCellType a b i j = matchCellType a[i] b[j] := by
  simp [lcsRectCellType, hi, hj]

/-- Vertical-edge site value in the finite LCS transposition network of words $a$ and $b$ under the
step initial condition (particles entering on the left, holes entering at the top). -/
def lcsRectLeft {α : Type*} [DecidableEq α] (a b : List α) (i j : ℕ) : Bool :=
  rectSiteLeft (lcsRectCellType a b) (fun _ ↦ true) (fun _ ↦ false) i j

/-- Horizontal-edge site value in the finite LCS transposition network of words $a$ and $b$ under
the step initial condition (particles entering on the left, holes entering at the top). -/
def lcsRectTop {α : Type*} [DecidableEq α] (a b : List α) (i j : ℕ) : Bool :=
  rectSiteTop (lcsRectCellType a b) (fun _ ↦ true) (fun _ ↦ false) i j

@[grind =] lemma lcsRectLeft_def {α : Type*} [DecidableEq α] (a b : List α) (i j : ℕ) :
    lcsRectLeft a b i j =
      rectSiteLeft (lcsRectCellType a b) (fun _ ↦ true) (fun _ ↦ false) i j := by rfl

@[grind =] lemma lcsRectTop_def {α : Type*} [DecidableEq α] (a b : List α) (i j : ℕ) :
    lcsRectTop a b i j =
      rectSiteTop (lcsRectCellType a b) (fun _ ↦ true) (fun _ ↦ false) i j := by rfl

@[simp, grind =] lemma lcsRectLeft_zero {α : Type*} [DecidableEq α] (a b : List α) (i : ℕ) :
    lcsRectLeft a b i 0 = true := by rfl

@[simp, grind =] lemma lcsRectTop_zero {α : Type*} [DecidableEq α] (a b : List α) (j : ℕ) :
    lcsRectTop a b 0 j = false := by rfl

@[simp, grind =] lemma lcsRectTop_succ {α : Type*} [DecidableEq α] (a b : List α) (i j : ℕ) :
    lcsRectTop a b (i + 1) j =
      (cellStep (lcsRectCellType a b i j) (lcsRectLeft a b i j) (lcsRectTop a b i j)).1 := by rfl

@[simp, grind =] lemma lcsRectLeft_succ {α : Type*} [DecidableEq α] (a b : List α) (i j : ℕ) :
    lcsRectLeft a b i (j + 1) =
      (cellStep (lcsRectCellType a b i j) (lcsRectLeft a b i j) (lcsRectTop a b i j)).2 := by rfl

/-! ### Section 4: Doubly-infinite site configurations, duality, and diagonal evolution -/

/-- Doubly-infinite anti-diagonal particle-hole site configuration indexed by $\mathbb{Z}$, where
`false` denotes a hole ($\circ$) and `true` denotes a particle ($\bullet$). -/
abbrev SiteConfig : Type := ℤ → Bool

/-- Step initial condition on $\mathbb{Z}$: sites at negative indices hold particles (`true`) and
sites at nonnegative indices hold holes (`false`). -/
def stepInitConfig : SiteConfig := fun s ↦ decide (s < 0)

@[grind =] lemma stepInitConfig_def : stepInitConfig = fun s ↦ decide (s < 0) := by rfl

@[simp, grind =] lemma stepInitConfig_apply (s : ℤ) : stepInitConfig s = decide (s < 0) := by rfl

/-- Unit shift with simultaneous particle-hole exchange: $(\xi')_s = \neg \xi_{s + 1}$. -/
def shiftFlipConfig (ξ : SiteConfig) : SiteConfig := fun s ↦ !(ξ (s + 1))

@[grind =] lemma shiftFlipConfig_def (ξ : SiteConfig) :
    shiftFlipConfig ξ = fun s ↦ !(ξ (s + 1)) := by rfl

@[simp, grind =] lemma shiftFlipConfig_apply (ξ : SiteConfig) (s : ℤ) :
    shiftFlipConfig ξ s = !(ξ (s + 1)) := by rfl

/-- Reversal about $1 / 2$ with simultaneous particle-hole exchange:
$(\xi')_s = \neg \xi_{1 - s}$. -/
def revFlipConfig (ξ : SiteConfig) : SiteConfig := fun s ↦ !(ξ (1 - s))

@[grind =] lemma revFlipConfig_def (ξ : SiteConfig) :
    revFlipConfig ξ = fun s ↦ !(ξ (1 - s)) := by rfl

@[simp, grind =] lemma revFlipConfig_apply (ξ : SiteConfig) (s : ℤ) :
    revFlipConfig ξ s = !(ξ (1 - s)) := by rfl

@[simp, grind =] lemma revFlipConfig_revFlipConfig (ξ : SiteConfig) :
    revFlipConfig (revFlipConfig ξ) = ξ := by
  ext s; simp [show 1 - (1 - s) = s by ring]

/-- Reversal about $1 / 2$ with particle-hole exchange is an involution on `SiteConfig`. -/
lemma revFlipConfig_involutive : Function.Involutive revFlipConfig := revFlipConfig_revFlipConfig

/-- Main-diagonal reflection (about $-1 / 2$, exchanging $s < 0$ and $0 \le s$) with simultaneous
particle-hole exchange: $(\xi^*)_s = \neg \xi_{-1 - s}$. -/
def dualSiteConfig (ξ : SiteConfig) : SiteConfig := fun s ↦ !(ξ (-1 - s))

@[grind =] lemma dualSiteConfig_def (ξ : SiteConfig) :
    dualSiteConfig ξ = fun s ↦ !(ξ (-1 - s)) := by rfl

@[simp, grind =] lemma dualSiteConfig_apply (ξ : SiteConfig) (s : ℤ) :
    dualSiteConfig ξ s = !(ξ (-1 - s)) := by rfl

@[simp, grind =] lemma dualSiteConfig_dualSiteConfig (ξ : SiteConfig) :
    dualSiteConfig (dualSiteConfig ξ) = ξ := by
  ext s; simp [show -1 - (-1 - s) = s by ring]

/-- Configuration duality is an involution on `SiteConfig`. -/
lemma dualSiteConfig_involutive : Function.Involutive dualSiteConfig :=
  dualSiteConfig_dualSiteConfig

/-- The step initial condition is self-dual under main-diagonal reflection with particle-hole
exchange. -/
@[simp, grind =] theorem dualSiteConfig_stepInitConfig :
    dualSiteConfig stepInitConfig = stepInitConfig := by
  ext s
  simp only [dualSiteConfig_apply, stepInitConfig_apply]
  by_cases hs : s < 0
  · have hns : ¬ (-1 - s < 0) := by omega
    simp [hs, hns]
  · have hns : -1 - s < 0 := by omega
    simp [hs, hns]

/-- First (even) diagonal half-step applying `cellStep (c m)` to each adjacent `(odd, even)` site
pair `(2 * m - 1, 2 * m)` for $m \in \mathbb{Z}$. -/
def halfStepEven (c : ℤ → Bool) (ξ : SiteConfig) : SiteConfig :=
  fun s ↦
    if Even s then (cellStep (c (s / 2)) (ξ (s - 1)) (ξ s)).2
    else (cellStep (c ((s + 1) / 2)) (ξ s) (ξ (s + 1))).1

@[grind =] lemma halfStepEven_def (c : ℤ → Bool) (ξ : SiteConfig) (s : ℤ) :
    halfStepEven c ξ s =
      if Even s then (cellStep (c (s / 2)) (ξ (s - 1)) (ξ s)).2
      else (cellStep (c ((s + 1) / 2)) (ξ s) (ξ (s + 1))).1 := by rfl

@[simp, grind =] lemma halfStepEven_odd (c : ℤ → Bool) (ξ : SiteConfig) (m : ℤ) :
    halfStepEven c ξ (2 * m - 1) = (cellStep (c m) (ξ (2 * m - 1)) (ξ (2 * m))).1 := by
  have hnot : ¬ Even (2 * m - 1) := by rintro ⟨k, hk⟩; omega
  have h1 : 2 * m / 2 = m := by omega
  have h2 : 2 * m - 1 + 1 = 2 * m := by ring
  simp only [halfStepEven_def, hnot, ↓reduceIte, h2, h1]

@[simp, grind =] lemma halfStepEven_even (c : ℤ → Bool) (ξ : SiteConfig) (m : ℤ) :
    halfStepEven c ξ (2 * m) = (cellStep (c m) (ξ (2 * m - 1)) (ξ (2 * m))).2 := by
  have hev : Even (2 * m) := ⟨m, by ring⟩
  have h1 : 2 * m / 2 = m := by omega
  simp only [halfStepEven_def, hev, ↓reduceIte, h1]

/-- Action of `halfStepEven` on each paired `(2 * m - 1, 2 * m)` block equals `cellStep (c m)`. -/
theorem halfStepEven_pair (c : ℤ → Bool) (ξ : SiteConfig) (m : ℤ) :
    (halfStepEven c ξ (2 * m - 1), halfStepEven c ξ (2 * m)) =
      cellStep (c m) (ξ (2 * m - 1)) (ξ (2 * m)) := by simp

/-- Second (odd) diagonal half-step applying `cellStep (c m)` to each adjacent `(even, odd)` site
pair `(2 * m, 2 * m + 1)` for $m \in \mathbb{Z}$. -/
def halfStepOdd (c : ℤ → Bool) (ξ : SiteConfig) : SiteConfig :=
  fun s ↦
    if Even s then (cellStep (c (s / 2)) (ξ s) (ξ (s + 1))).1
    else (cellStep (c ((s - 1) / 2)) (ξ (s - 1)) (ξ s)).2

@[grind =] lemma halfStepOdd_def (c : ℤ → Bool) (ξ : SiteConfig) (s : ℤ) :
    halfStepOdd c ξ s =
      if Even s then (cellStep (c (s / 2)) (ξ s) (ξ (s + 1))).1
      else (cellStep (c ((s - 1) / 2)) (ξ (s - 1)) (ξ s)).2 := by rfl

@[simp, grind =] lemma halfStepOdd_even (c : ℤ → Bool) (ξ : SiteConfig) (m : ℤ) :
    halfStepOdd c ξ (2 * m) = (cellStep (c m) (ξ (2 * m)) (ξ (2 * m + 1))).1 := by
  have hev : Even (2 * m) := ⟨m, by ring⟩
  have h1 : 2 * m / 2 = m := by omega
  simp only [halfStepOdd_def, hev, ↓reduceIte, h1]

@[simp, grind =] lemma halfStepOdd_odd (c : ℤ → Bool) (ξ : SiteConfig) (m : ℤ) :
    halfStepOdd c ξ (2 * m + 1) = (cellStep (c m) (ξ (2 * m)) (ξ (2 * m + 1))).2 := by
  have hnot : ¬ Even (2 * m + 1) := by rintro ⟨k, hk⟩; omega
  have h1 : 2 * m / 2 = m := by omega
  have h2 : 2 * m + 1 - 1 = 2 * m := by ring
  simp only [halfStepOdd_def, hnot, ↓reduceIte, h2, h1]

/-- Action of `halfStepOdd` on each paired `(2 * m, 2 * m + 1)` block equals `cellStep (c m)`. -/
theorem halfStepOdd_pair (c : ℤ → Bool) (ξ : SiteConfig) (m : ℤ) :
    (halfStepOdd c ξ (2 * m), halfStepOdd c ξ (2 * m + 1)) =
      cellStep (c m) (ξ (2 * m)) (ξ (2 * m + 1)) := by simp

private lemma int_even_or_sub_one (s : ℤ) : (∃ m : ℤ, s = 2 * m) ∨ ∃ m : ℤ, s = 2 * m - 1 := by
  rcases Int.even_or_odd s with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact .inl ⟨m, by ring⟩
  · exact .inr ⟨m + 1, by ring⟩

private lemma int_even_or_add_one (s : ℤ) : (∃ m : ℤ, s = 2 * m) ∨ ∃ m : ℤ, s = 2 * m + 1 := by
  rcases Int.even_or_odd s with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact .inl ⟨m, by ring⟩
  · exact .inr ⟨m, rfl⟩

/-- Equivariance of `halfStepEven` under `dualSiteConfig`: reflecting sites and complementing
particle-hole values reflects cell indices via $m \mapsto -m$. -/
theorem dualSiteConfig_halfStepEven (c : ℤ → Bool) (ξ : SiteConfig) :
    dualSiteConfig (halfStepEven c ξ) = halfStepEven (fun m ↦ c (-m)) (dualSiteConfig ξ) := by
  ext s
  rcases int_even_or_sub_one s with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hrew : -1 - 2 * m = 2 * (-m) - 1 := by ring
    rw [dualSiteConfig_apply, hrew, halfStepEven_odd, halfStepEven_even]
    have h := congrArg Prod.snd (cellStep_not_swap (c (-m)) (ξ (2 * (-m) - 1)) (ξ (2 * (-m))))
    simpa [dualSiteConfig_apply, show -1 - (2 * m - 1) = 2 * (-m) by ring, hrew] using h.symm
  · have hrew : -1 - (2 * m - 1) = 2 * (-m) := by ring
    rw [dualSiteConfig_apply, hrew, halfStepEven_even, halfStepEven_odd]
    have h := congrArg Prod.fst (cellStep_not_swap (c (-m)) (ξ (2 * (-m) - 1)) (ξ (2 * (-m))))
    simpa [dualSiteConfig_apply, hrew, show -1 - 2 * m = 2 * (-m) - 1 by ring] using h.symm

/-- Equivariance of `halfStepOdd` under `dualSiteConfig`: reflecting sites and complementing
particle-hole values reflects cell indices via $m \mapsto -1 - m$. -/
theorem dualSiteConfig_halfStepOdd (c : ℤ → Bool) (ξ : SiteConfig) :
    dualSiteConfig (halfStepOdd c ξ) = halfStepOdd (fun m ↦ c (-1 - m)) (dualSiteConfig ξ) := by
  ext s
  rcases int_even_or_add_one s with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hrew : -1 - 2 * m = 2 * (-1 - m) + 1 := by ring
    rw [dualSiteConfig_apply, hrew, halfStepOdd_odd, halfStepOdd_even]
    have h := congrArg Prod.fst
      (cellStep_not_swap (c (-1 - m)) (ξ (2 * (-1 - m))) (ξ (2 * (-1 - m) + 1)))
    simpa [dualSiteConfig_apply, hrew, show -1 - (2 * m + 1) = 2 * (-1 - m) by ring] using h.symm
  · have hrew : -1 - (2 * m + 1) = 2 * (-1 - m) := by ring
    rw [dualSiteConfig_apply, hrew, halfStepOdd_even, halfStepOdd_odd]
    have h := congrArg Prod.snd
      (cellStep_not_swap (c (-1 - m)) (ξ (2 * (-1 - m))) (ξ (2 * (-1 - m) + 1)))
    simpa [dualSiteConfig_apply, hrew, show -1 - 2 * m = 2 * (-1 - m) + 1 by ring] using h.symm

/-- One full diagonal time step consisting of `halfStepEven` followed by `halfStepOdd`. -/
def diagStep (cEven cOdd : ℤ → Bool) (ξ : SiteConfig) : SiteConfig :=
  halfStepOdd cOdd (halfStepEven cEven ξ)

@[grind =] lemma diagStep_def (cEven cOdd : ℤ → Bool) (ξ : SiteConfig) :
    diagStep cEven cOdd ξ = halfStepOdd cOdd (halfStepEven cEven ξ) := by rfl

/-- Iterated diagonal evolution through $h$ half-steps driven by cell-type schedule `cells`. -/
def diagHalfSteps (cells : ℕ → ℤ → Bool) : ℕ → SiteConfig → SiteConfig
  | 0, ξ => ξ
  | h + 1, ξ =>
    if Even h then halfStepEven (cells h) (diagHalfSteps cells h ξ)
    else halfStepOdd (cells h) (diagHalfSteps cells h ξ)

@[simp, grind =] lemma diagHalfSteps_zero (cells : ℕ → ℤ → Bool) (ξ : SiteConfig) :
    diagHalfSteps cells 0 ξ = ξ := by rfl

@[grind =] lemma diagHalfSteps_succ (cells : ℕ → ℤ → Bool) (h : ℕ) (ξ : SiteConfig) :
    diagHalfSteps cells (h + 1) ξ =
      if Even h then halfStepEven (cells h) (diagHalfSteps cells h ξ)
      else halfStepOdd (cells h) (diagHalfSteps cells h ξ) := by rfl

@[simp, grind =] lemma diagHalfSteps_two_mul_add_one (cells : ℕ → ℤ → Bool) (t : ℕ)
    (ξ : SiteConfig) :
    diagHalfSteps cells (2 * t + 1) ξ =
      halfStepEven (cells (2 * t)) (diagHalfSteps cells (2 * t) ξ) := by
  have hev : Even (2 * t) := ⟨t, by ring⟩
  simp [diagHalfSteps, hev]

@[simp, grind =] lemma diagHalfSteps_two_mul_add_two (cells : ℕ → ℤ → Bool) (t : ℕ)
    (ξ : SiteConfig) :
    diagHalfSteps cells (2 * t + 2) ξ =
      halfStepOdd (cells (2 * t + 1)) (diagHalfSteps cells (2 * t + 1) ξ) := by
  have hnot : ¬ Even (2 * t + 1) := by rintro ⟨k, hk⟩; omega
  change (if Even (2 * t + 1) then _ else _) = _
  simp [hnot]

/-- Advancing `diagHalfSteps` from $2t$ to $2(t + 1)$ applies one full `diagStep`. -/
lemma diagHalfSteps_two_mul_succ (cells : ℕ → ℤ → Bool) (t : ℕ) (ξ : SiteConfig) :
    diagHalfSteps cells (2 * (t + 1)) ξ =
      diagStep (cells (2 * t)) (cells (2 * t + 1)) (diagHalfSteps cells (2 * t) ξ) := by
  change diagHalfSteps cells (2 * t + 2) ξ = _
  rw [diagHalfSteps_two_mul_add_two, diagHalfSteps_two_mul_add_one, diagStep_def]

/-- Quarter-plane Chvátal–Sankoff cell-type matrix for infinite binary words $a, b : \mathbb{N} \to
\mathrm{Bool}$. -/
def csCellType (a b : ℕ → Bool) (i j : ℕ) : Bool := matchCellType (a i) (b j)

@[grind =] lemma csCellType_def (a b : ℕ → Bool) (i j : ℕ) :
    csCellType a b i j = matchCellType (a i) (b j) := by rfl

/-- Embedding of quarter-plane `csCellType` cells into the diagonal half-step schedule: at half-step
$h$, cell index $m \in \mathbb{Z}$ addresses grid cell $(\lfloor h / 2 \rfloor - m,
\lfloor (h + 1) / 2 \rfloor + m)$ inside the nonnegative quadrant and defaults to `false` outside.
-/
def csHalfStepCells (a b : ℕ → Bool) (h : ℕ) (m : ℤ) : Bool :=
  let row : ℤ := (h / 2 : ℕ) - m
  let col : ℤ := ((h + 1) / 2 : ℕ) + m
  if 0 ≤ row ∧ 0 ≤ col then csCellType a b row.toNat col.toNat else false

@[grind =] lemma csHalfStepCells_def (a b : ℕ → Bool) (h : ℕ) (m : ℤ) :
    csHalfStepCells a b h m =
      let row : ℤ := (h / 2 : ℕ) - m
      let col : ℤ := ((h + 1) / 2 : ℕ) + m
      if 0 ≤ row ∧ 0 ≤ col then csCellType a b row.toNat col.toNat else false := by rfl

/-- At even half-step $h = 2t$, cell $m$ with $i + j = 2t$ and $j - i = 2m$ has type
`csCellType a b i j`. -/
lemma csHalfStepCells_even_eq {a b : ℕ → Bool} {t i j : ℕ} {m : ℤ}
    (hij : i + j = 2 * t) (hji : (j : ℤ) - (i : ℤ) = 2 * m) :
    csHalfStepCells a b (2 * t) m = csCellType a b i j := by
  have hdiv1 : (2 * t) / 2 = t := by omega
  have hdiv2 : (2 * t + 1) / 2 = t := by omega
  have hrow : (t : ℤ) - m = (i : ℤ) := by omega
  have hcol : (t : ℤ) + m = (j : ℤ) := by omega
  unfold csHalfStepCells
  rw [hdiv1, hdiv2]
  dsimp only
  rw [hrow, hcol]
  simp

/-- At odd half-step $h = 2t + 1$, cell $m$ with $i + j = 2t + 1$ and $j - i - 1 = 2m$ has type
`csCellType a b i j`. -/
lemma csHalfStepCells_odd_eq {a b : ℕ → Bool} {t i j : ℕ} {m : ℤ}
    (hij : i + j = 2 * t + 1) (hji : (j : ℤ) - (i : ℤ) - 1 = 2 * m) :
    csHalfStepCells a b (2 * t + 1) m = csCellType a b i j := by
  have hdiv1 : (2 * t + 1) / 2 = t := by omega
  have hdiv2 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  have hrow : (t : ℤ) - m = (i : ℤ) := by omega
  have hcol : ((t + 1 : ℕ) : ℤ) + m = (j : ℤ) := by omega
  unfold csHalfStepCells
  rw [hdiv1, hdiv2]
  dsimp only
  rw [hrow, hcol]
  simp

/-- Anti-diagonal site configuration of Model $\mathit{CS}$ after $h$ diagonal half-steps from the
step initial condition on infinite strings $a, b : \mathbb{N} \to \mathrm{Bool}$. -/
def csDiagHalfState (a b : ℕ → Bool) (h : ℕ) : SiteConfig :=
  diagHalfSteps (csHalfStepCells a b) h stepInitConfig

/-- Anti-diagonal site configuration of Model $\mathit{CS}$ after $n$ full diagonal time steps
($2n$ half-steps) from the step initial condition. -/
def csDiagState (a b : ℕ → Bool) (n : ℕ) : SiteConfig := csDiagHalfState a b (2 * n)

@[grind =] lemma csDiagHalfState_def (a b : ℕ → Bool) (h : ℕ) :
    csDiagHalfState a b h = diagHalfSteps (csHalfStepCells a b) h stepInitConfig := by rfl

@[grind =] lemma csDiagState_def (a b : ℕ → Bool) (n : ℕ) :
    csDiagState a b n = csDiagHalfState a b (2 * n) := by rfl

@[simp, grind =] lemma csDiagHalfState_zero (a b : ℕ → Bool) :
    csDiagHalfState a b 0 = stepInitConfig := by rfl

@[simp, grind =] lemma csDiagState_zero (a b : ℕ → Bool) :
    csDiagState a b 0 = stepInitConfig := by rfl

private lemma nat_even_or_odd_two_mul (h : ℕ) :
    (∃ t : ℕ, h = 2 * t) ∨ ∃ t : ℕ, h = 2 * t + 1 := by
  rcases Nat.even_or_odd h with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact .inl ⟨t, (two_mul t).symm⟩
  · exact .inr ⟨t, rfl⟩

/-- Main-diagonal duality of Model $\mathit{CS}$ at every half-step: dualizing the configuration on
$(a, b)$ yields the configuration on $(b, a)$. -/
theorem dualSiteConfig_csDiagHalfState (a b : ℕ → Bool) (h : ℕ) :
    dualSiteConfig (csDiagHalfState a b h) = csDiagHalfState b a h := by
  induction h with
  | zero => exact dualSiteConfig_stepInitConfig
  | succ h ih =>
    rcases nat_even_or_odd_two_mul h with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hcells : (fun m ↦ csHalfStepCells a b (2 * t) (-m)) = csHalfStepCells b a (2 * t) := by
        ext m
        have hd1 : (2 * t) / 2 = t := by omega
        have hd2 : (2 * t + 1) / 2 = t := by omega
        simp only [csHalfStepCells_def, hd1, hd2, sub_neg_eq_add, ← sub_eq_add_neg, csCellType_def,
          matchCellType_bool]
        split_ifs with h1 h2 h3
        · cases a (↑t + m).toNat <;> cases b (↑t - m).toNat <;> rfl
        · exfalso; omega
        · exfalso; omega
        · rfl
      rw [csDiagHalfState_def, diagHalfSteps_two_mul_add_one, ← csDiagHalfState_def,
        dualSiteConfig_halfStepEven, ih, hcells, csDiagHalfState_def,
        ← diagHalfSteps_two_mul_add_one, ← csDiagHalfState_def]
    · have hcells : (fun m ↦ csHalfStepCells a b (2 * t + 1) (-1 - m)) =
          csHalfStepCells b a (2 * t + 1) := by
        ext m
        have hd1 : (2 * t + 1) / 2 = t := by omega
        have hd2 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
        have hr1 : (t : ℤ) - (-1 - m) = ((t + 1 : ℕ) : ℤ) + m := by push_cast; ring
        have hr2 : ((t + 1 : ℕ) : ℤ) + (-1 - m) = (t : ℤ) - m := by push_cast; ring
        simp only [csHalfStepCells_def, hd1, hd2, hr1, hr2, csCellType_def, matchCellType_bool]
        split_ifs with h1 h2 h3
        · cases a (↑(t + 1) + m).toNat <;> cases b (↑t - m).toNat <;> rfl
        · exfalso; omega
        · exfalso; omega
        · rfl
      change dualSiteConfig (csDiagHalfState a b (2 * t + 2)) = csDiagHalfState b a (2 * t + 2)
      rw [csDiagHalfState_def, diagHalfSteps_two_mul_add_two, ← csDiagHalfState_def,
        dualSiteConfig_halfStepOdd, ih, hcells, csDiagHalfState_def,
        ← diagHalfSteps_two_mul_add_two, ← csDiagHalfState_def]

/-- Main-diagonal duality of Model $\mathit{CS}$ after $n$ full diagonal time steps. -/
theorem dualSiteConfig_csDiagState (a b : ℕ → Bool) (n : ℕ) :
    dualSiteConfig (csDiagState a b n) = csDiagState b a n :=
  dualSiteConfig_csDiagHalfState a b (2 * n)

private theorem csDiagHalfState_invariant (a b : ℕ → Bool) (h : ℕ) :
    (∀ s : ℤ, s < -(h : ℤ) → csDiagHalfState a b h s = true) ∧
    (∀ s : ℤ, (h : ℤ) ≤ s → csDiagHalfState a b h s = false) ∧
    (∀ i j : ℕ, i + j = h →
      csDiagHalfState a b h ((j : ℤ) - (i : ℤ) - 1) =
        rectSiteLeft (csCellType a b) (fun _ ↦ true) (fun _ ↦ false) i j) ∧
    (∀ i j : ℕ, i + j = h →
      csDiagHalfState a b h ((j : ℤ) - (i : ℤ)) =
        rectSiteTop (csCellType a b) (fun _ ↦ true) (fun _ ↦ false) i j) := by
  induction h with
  | zero =>
    refine ⟨fun s hs ↦ by simp [show s < 0 by omega],
      fun s hs ↦ by simp [show ¬ s < 0 by omega], ?_, ?_⟩
    · intro i j hij
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨by omega, by omega⟩
      rfl
    · intro i j hij
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨by omega, by omega⟩
      rfl
  | succ h ih =>
    rcases ih with ⟨ih_neg, ih_pos, ih_left, ih_top⟩
    rcases nat_even_or_odd_two_mul h with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hstep : csDiagHalfState a b (2 * t + 1) =
          halfStepEven (csHalfStepCells a b (2 * t)) (csDiagHalfState a b (2 * t)) :=
        diagHalfSteps_two_mul_add_one (csHalfStepCells a b) t stepInitConfig
      have hneg : ∀ s : ℤ, s < -((2 * t + 1 : ℕ) : ℤ) →
          csDiagHalfState a b (2 * t + 1) s = true := by
        intro s hs
        rw [hstep]
        rcases int_even_or_sub_one s with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rw [halfStepEven_even, ih_neg _ (by omega), ih_neg _ (by omega), cellStep_true_true]
        · rw [halfStepEven_odd, ih_neg _ (by omega), ih_neg _ (by omega), cellStep_true_true]
      have hpos : ∀ s : ℤ, ((2 * t + 1 : ℕ) : ℤ) ≤ s →
          csDiagHalfState a b (2 * t + 1) s = false := by
        intro s hs
        rw [hstep]
        rcases int_even_or_sub_one s with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rw [halfStepEven_even, ih_pos _ (by omega), ih_pos _ (by omega), cellStep_false_false]
        · rw [halfStepEven_odd, ih_pos _ (by omega), ih_pos _ (by omega), cellStep_false_false]
      refine ⟨hneg, hpos, ?_, ?_⟩
      · intro i j hij
        cases j with
        | zero =>
          obtain rfl : i = 2 * t + 1 := by omega
          simpa using hneg (0 - ((2 * t + 1 : ℕ) : ℤ) - 1) (by omega)
        | succ j' =>
          have hij' : i + j' = 2 * t := by omega
          let m : ℤ := (j' : ℤ) - (t : ℤ)
          have hm2 : ((j' + 1 : ℕ) : ℤ) - (i : ℤ) - 1 = 2 * m := by omega
          have hm1 : 2 * m - 1 = (j' : ℤ) - (i : ℤ) - 1 := by omega
          have hm0 : 2 * m = (j' : ℤ) - (i : ℤ) := by omega
          rw [hstep, hm2, halfStepEven_even, hm1, hm0, ih_left i j' hij', ih_top i j' hij',
            csHalfStepCells_even_eq hij' hm0.symm, rectSiteLeft_succ]
      · intro i j hij
        cases i with
        | zero =>
          obtain rfl : j = 2 * t + 1 := by omega
          simpa using hpos ((2 * t + 1 : ℕ) : ℤ) le_rfl
        | succ i' =>
          have hij' : i' + j = 2 * t := by omega
          let m : ℤ := (j : ℤ) - (t : ℤ)
          have hm1 : (j : ℤ) - ((i' + 1 : ℕ) : ℤ) = 2 * m - 1 := by omega
          have hm1' : 2 * m - 1 = (j : ℤ) - (i' : ℤ) - 1 := by omega
          have hm0 : 2 * m = (j : ℤ) - (i' : ℤ) := by omega
          rw [hstep, hm1, halfStepEven_odd, hm1', hm0, ih_left i' j hij', ih_top i' j hij',
            csHalfStepCells_even_eq hij' hm0.symm, rectSiteTop_succ]
    · have hstep : csDiagHalfState a b (2 * t + 1 + 1) =
          halfStepOdd (csHalfStepCells a b (2 * t + 1)) (csDiagHalfState a b (2 * t + 1)) :=
        diagHalfSteps_two_mul_add_two (csHalfStepCells a b) t stepInitConfig
      have hneg : ∀ s : ℤ, s < -((2 * t + 1 + 1 : ℕ) : ℤ) →
          csDiagHalfState a b (2 * t + 1 + 1) s = true := by
        intro s hs
        rw [hstep]
        rcases int_even_or_add_one s with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rw [halfStepOdd_even, ih_neg _ (by omega), ih_neg _ (by omega), cellStep_true_true]
        · rw [halfStepOdd_odd, ih_neg _ (by omega), ih_neg _ (by omega), cellStep_true_true]
      have hpos : ∀ s : ℤ, ((2 * t + 1 + 1 : ℕ) : ℤ) ≤ s →
          csDiagHalfState a b (2 * t + 1 + 1) s = false := by
        intro s hs
        rw [hstep]
        rcases int_even_or_add_one s with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rw [halfStepOdd_even, ih_pos _ (by omega), ih_pos _ (by omega), cellStep_false_false]
        · rw [halfStepOdd_odd, ih_pos _ (by omega), ih_pos _ (by omega), cellStep_false_false]
      refine ⟨hneg, hpos, ?_, ?_⟩
      · intro i j hij
        cases j with
        | zero =>
          obtain rfl : i = 2 * t + 1 + 1 := by omega
          simpa using hneg (0 - ((2 * t + 1 + 1 : ℕ) : ℤ) - 1) (by omega)
        | succ j' =>
          have hij' : i + j' = 2 * t + 1 := by omega
          let m : ℤ := (j' : ℤ) - (t : ℤ) - 1
          have hm1 : ((j' + 1 : ℕ) : ℤ) - (i : ℤ) - 1 = 2 * m + 1 := by omega
          have hm0 : 2 * m = (j' : ℤ) - (i : ℤ) - 1 := by omega
          have hm2 : 2 * m + 1 = (j' : ℤ) - (i : ℤ) := by omega
          rw [hstep, hm1, halfStepOdd_odd, hm2, hm0, ih_left i j' hij', ih_top i j' hij',
            csHalfStepCells_odd_eq hij' hm0.symm, rectSiteLeft_succ]
      · intro i j hij
        cases i with
        | zero =>
          obtain rfl : j = 2 * t + 1 + 1 := by omega
          simpa using hpos ((2 * t + 1 + 1 : ℕ) : ℤ) le_rfl
        | succ i' =>
          have hij' : i' + j = 2 * t + 1 := by omega
          let m : ℤ := (j : ℤ) - (t : ℤ) - 1
          have hm0 : (j : ℤ) - ((i' + 1 : ℕ) : ℤ) = 2 * m := by omega
          have hm0' : 2 * m = (j : ℤ) - (i' : ℤ) - 1 := by omega
          have hm1 : 2 * m + 1 = (j : ℤ) - (i' : ℤ) := by omega
          rw [hstep, hm0, halfStepOdd_even, hm1, hm0', ih_left i' j hij', ih_top i' j hij',
            csHalfStepCells_odd_eq hij' hm0'.symm, rectSiteTop_succ]

/-- Left of the active light-cone ($s < -h$), `csDiagHalfState a b h` remains occupied by particles
(`true`). -/
theorem csDiagHalfState_of_lt_neg (a b : ℕ → Bool) (h : ℕ) {s : ℤ} (hs : s < -(h : ℤ)) :
    csDiagHalfState a b h s = true :=
  (csDiagHalfState_invariant a b h).1 s hs

/-- At and to the right of $s = h$, `csDiagHalfState a b h` remains occupied by holes (`false`). -/
theorem csDiagHalfState_of_le (a b : ℕ → Bool) (h : ℕ) {s : ℤ} (hs : (h : ℤ) ≤ s) :
    csDiagHalfState a b h s = false :=
  (csDiagHalfState_invariant a b h).2.1 s hs

/-- Quarter-plane vertical-edge bridge: for $i + j = h$, site $j - i - 1$ of
`csDiagHalfState a b h` equals the vertical site `rectSiteLeft` at $(i, j)$. -/
theorem csDiagHalfState_sub_one_eq_rectSiteLeft (a b : ℕ → Bool) {i j h : ℕ} (hij : i + j = h) :
    csDiagHalfState a b h ((j : ℤ) - (i : ℤ) - 1) =
      rectSiteLeft (csCellType a b) (fun _ ↦ true) (fun _ ↦ false) i j :=
  (csDiagHalfState_invariant a b h).2.2.1 i j hij

/-- Quarter-plane horizontal-edge bridge: for $i + j = h$, site $j - i$ of `csDiagHalfState a b h`
equals the horizontal site `rectSiteTop` at $(i, j)$. -/
theorem csDiagHalfState_sub_eq_rectSiteTop (a b : ℕ → Bool) {i j h : ℕ} (hij : i + j = h) :
    csDiagHalfState a b h ((j : ℤ) - (i : ℤ)) =
      rectSiteTop (csCellType a b) (fun _ ↦ true) (fun _ ↦ false) i j :=
  (csDiagHalfState_invariant a b h).2.2.2 i j hij

end Papers.arxiv_2212_01582
