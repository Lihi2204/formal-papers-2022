module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Ulisse Pizzagalli, Rolf Krause,
   "AnyDijkstra, an algorithm to compute shortest paths on images with anytime properties",
   arXiv:2210.15421, https://arxiv.org/abs/2210.15421. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15421.Lattice

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# AnyDijkstra Relaxation Operators, State Machine, Locality, and Complexity

Formalization of the AnyDijkstra algorithm from
*AnyDijkstra, an algorithm to compute shortest paths on images with anytime properties*
(`arXiv:2210.15421`, `paper.md:33-63, 70-80`), including both the alternating vertical/horizontal
dynamic-programming operators over `WithTop ℝ` and the explicit `(BED, PRED, UPD)` state machine
with transposition and `U[]` active-set pruning.

## Main definitions

- `Papers.arxiv_2210_15421.initDist`, `Papers.arxiv_2210_15421.verticalRelax`,
  `Papers.arxiv_2210_15421.horizontalRelax`, `Papers.arxiv_2210_15421.anyDijkstraHalfStep`,
  `Papers.arxiv_2210_15421.anyDijkstraDist`: alternating vertical/horizontal relaxation
  operators and distance iterates.
- `Papers.arxiv_2210_15421.AnyDijkstraState`, `Papers.arxiv_2210_15421.initState`,
  `Papers.arxiv_2210_15421.stepColToward`, `Papers.arxiv_2210_15421.relaxColFrom`,
  `Papers.arxiv_2210_15421.verticalSweepState`, `Papers.arxiv_2210_15421.transposeState`,
  `Papers.arxiv_2210_15421.horizontalSweepState`,
  `Papers.arxiv_2210_15421.anyDijkstraHalfStepState`,
  `Papers.arxiv_2210_15421.anyDijkstraState`: full algorithmic `(BED, PRED, UPD)` state
  machine implementing lines 39–60 of `paper.md`.
- `Papers.arxiv_2210_15421.verticalSweepWork`, `Papers.arxiv_2210_15421.horizontalSweepWork`,
  `Papers.arxiv_2210_15421.anyDijkstraHalfStepWork`: per-sweep candidate evaluation counts.

## Main results

- `Papers.arxiv_2210_15421.horizontalRelax_eq_transpose_verticalRelax`: transpose duality
  between horizontal and vertical sweeps (`paper.md:59, 76`).
- `Papers.arxiv_2210_15421.verticalRelax_idempotent`,
  `Papers.arxiv_2210_15421.horizontalRelax_idempotent`: idempotence of directional sweeps.
- `Papers.arxiv_2210_15421.verticalRelax_col_locality`,
  `Papers.arxiv_2210_15421.verticalSweepState_col_locality`: column-wise independence enabling
  communication-free parallelization (`paper.md:33, 76-77`).
- `Papers.arxiv_2210_15421.anyDijkstraHalfStep_antitone`,
  `Papers.arxiv_2210_15421.anyDijkstraDist_antitone`,
  `Papers.arxiv_2210_15421.anyDijkstraDist_lt_top_of_pos`: anytime pointwise monotonicity and
  universal finite initialization after two half-steps / one full iteration (`paper.md:33, 72`).
- `Papers.arxiv_2210_15421.anyDijkstraHalfStepState_bed_eq`,
  `Papers.arxiv_2210_15421.anyDijkstraState_bed_eq`: exact equivalence between the `UPD`-pruned
  transposing `(BED, PRED, UPD)` state machine and full alternating relaxation.
- `Papers.arxiv_2210_15421.anyDijkstra_square_work_bound`: `O(k * n * √n)` operation-count
  bound on an `N × N` lattice (`n = N²` vertices, `paper.md:62, 128`).
-/

public section

namespace Papers.arxiv_2210_15421

/-! ### 1. Pure directional relaxation operators over `WithTop ℝ` -/

/-- Initial distance matrix `BED₀`: `0` at the source `s` and `⊤` (`+∞`) elsewhere
(`paper.md:44, 49`). -/
@[expose] def initDist {H W : ℕ} (s : Fin H × Fin W) : Fin H × Fin W → WithTop ℝ :=
  fun x ↦ if x = s then 0 else ⊤

@[simp]
theorem initDist_self {H W : ℕ} (s : Fin H × Fin W) : initDist s s = 0 := by
  simp [initDist]

theorem initDist_of_ne {H W : ℕ} {s x : Fin H × Fin W} (h : x ≠ s) :
    initDist s x = ⊤ := by
  simp [initDist, h]

theorem initDist_nonneg {H W : ℕ} (s x : Fin H × Fin W) :
    (0 : WithTop ℝ) ≤ initDist s x := by
  by_cases h : x = s
  · subst h; simp
  · rw [initDist_of_ne h]; exact le_top

/-- Vertical (column-wise) relaxation operator: for each vertex `(i, j)`, takes the minimum over
all rows `i'` in column `j` of `d(i', j) + colDist w j i' i`. -/
def verticalRelax {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (d : Fin H × Fin W → WithTop ℝ) : Fin H × Fin W → WithTop ℝ :=
  fun x ↦
    Finset.univ.inf' ⟨x.1, Finset.mem_univ x.1⟩ fun i' ↦
      d (i', x.2) + (colDist w x.2 i' x.1 : WithTop ℝ)

/-- Horizontal (row-wise) relaxation operator: for each vertex `(i, j)`, takes the minimum over
all columns `j'` in row `i` of `d(i, j') + rowDist w i j' j`. -/
def horizontalRelax {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (d : Fin H × Fin W → WithTop ℝ) : Fin H × Fin W → WithTop ℝ :=
  fun x ↦
    Finset.univ.inf' ⟨x.2, Finset.mem_univ x.2⟩ fun j' ↦
      d (x.1, j') + (rowDist w x.1 j' x.2 : WithTop ℝ)

theorem verticalRelax_le_add {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (d : Fin H × Fin W → WithTop ℝ) (i' : Fin H) (x : Fin H × Fin W) :
    verticalRelax w d x ≤ d (i', x.2) + (colDist w x.2 i' x.1 : WithTop ℝ) :=
  Finset.inf'_le _ (Finset.mem_univ i')

theorem le_verticalRelax_iff {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (d : Fin H × Fin W → WithTop ℝ) (x : Fin H × Fin W) (c : WithTop ℝ) :
    c ≤ verticalRelax w d x ↔
      ∀ i' : Fin H, c ≤ d (i', x.2) + (colDist w x.2 i' x.1 : WithTop ℝ) :=
  ⟨fun h i' ↦ h.trans (verticalRelax_le_add w d i' x),
    fun h ↦ Finset.le_inf' _ _ fun i' _ ↦ h i'⟩

theorem exists_verticalRelax_eq {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (d : Fin H × Fin W → WithTop ℝ) (x : Fin H × Fin W) :
    ∃ i' : Fin H, verticalRelax w d x = d (i', x.2) + (colDist w x.2 i' x.1 : WithTop ℝ) := by
  obtain ⟨i', -, hi'⟩ :=
    Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin H))) ⟨x.1, Finset.mem_univ x.1⟩
      (fun i' ↦ d (i', x.2) + (colDist w x.2 i' x.1 : WithTop ℝ))
  exact ⟨i', hi'⟩

theorem verticalRelax_le {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (d : Fin H × Fin W → WithTop ℝ) (x : Fin H × Fin W) :
    verticalRelax w d x ≤ d x := by
  have h := verticalRelax_le_add w d x.1 x
  simpa only [colDist_self, WithTop.coe_zero, add_zero, Prod.mk.eta] using h

theorem verticalRelax_mono {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    {d₁ d₂ : Fin H × Fin W → WithTop ℝ} (h : ∀ x, d₁ x ≤ d₂ x) (x : Fin H × Fin W) :
    verticalRelax w d₁ x ≤ verticalRelax w d₂ x := by
  rw [le_verticalRelax_iff]
  intro i'
  exact (verticalRelax_le_add w d₁ i' x).trans (add_le_add (h (i', x.2)) le_rfl)

/-- Transpose duality (`paper.md:59, 76`): horizontal relaxation on `L₄(H, W)` coincides with
vertical relaxation on the transposed lattice `L₄(W, H)`. -/
theorem horizontalRelax_eq_transpose_verticalRelax {H W : ℕ}
    (w : Sym2 (Fin H × Fin W) → ℝ) (d : Fin H × Fin W → WithTop ℝ) (x : Fin H × Fin W) :
    horizontalRelax w d x =
      verticalRelax (transposeWeight w) (fun y ↦ d (y.2, y.1)) (x.2, x.1) := by
  unfold horizontalRelax verticalRelax
  congr 1
  ext j'
  rw [rowDist_eq_colDist_transpose]

theorem horizontalRelax_le_add {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (d : Fin H × Fin W → WithTop ℝ) (j' : Fin W) (x : Fin H × Fin W) :
    horizontalRelax w d x ≤ d (x.1, j') + (rowDist w x.1 j' x.2 : WithTop ℝ) :=
  Finset.inf'_le _ (Finset.mem_univ j')

theorem le_horizontalRelax_iff {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (d : Fin H × Fin W → WithTop ℝ) (x : Fin H × Fin W) (c : WithTop ℝ) :
    c ≤ horizontalRelax w d x ↔
      ∀ j' : Fin W, c ≤ d (x.1, j') + (rowDist w x.1 j' x.2 : WithTop ℝ) :=
  ⟨fun h j' ↦ h.trans (horizontalRelax_le_add w d j' x),
    fun h ↦ Finset.le_inf' _ _ fun j' _ ↦ h j'⟩

theorem exists_horizontalRelax_eq {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (d : Fin H × Fin W → WithTop ℝ) (x : Fin H × Fin W) :
    ∃ j' : Fin W, horizontalRelax w d x = d (x.1, j') + (rowDist w x.1 j' x.2 : WithTop ℝ) := by
  obtain ⟨j', -, hj'⟩ :=
    Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin W))) ⟨x.2, Finset.mem_univ x.2⟩
      (fun j' ↦ d (x.1, j') + (rowDist w x.1 j' x.2 : WithTop ℝ))
  exact ⟨j', hj'⟩

theorem horizontalRelax_le {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (d : Fin H × Fin W → WithTop ℝ) (x : Fin H × Fin W) :
    horizontalRelax w d x ≤ d x := by
  have h := horizontalRelax_le_add w d x.2 x
  simpa only [rowDist_self, WithTop.coe_zero, add_zero, Prod.mk.eta] using h

theorem horizontalRelax_mono {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    {d₁ d₂ : Fin H × Fin W → WithTop ℝ} (h : ∀ x, d₁ x ≤ d₂ x) (x : Fin H × Fin W) :
    horizontalRelax w d₁ x ≤ horizontalRelax w d₂ x := by
  rw [le_horizontalRelax_iff]
  intro j'
  exact (horizontalRelax_le_add w d₁ j' x).trans (add_le_add (h (x.1, j')) le_rfl)

/-- Vertical relaxation is idempotent under nonnegative edge weights. -/
theorem verticalRelax_idempotent {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (d : Fin H × Fin W → WithTop ℝ) :
    verticalRelax w (verticalRelax w d) = verticalRelax w d := by
  ext x
  refine le_antisymm (verticalRelax_le w _ x) ?_
  rw [le_verticalRelax_iff]
  intro i'
  obtain ⟨i'', hi''⟩ := exists_verticalRelax_eq w d (i', x.2)
  rw [hi'', add_assoc, ← WithTop.coe_add]
  refine (verticalRelax_le_add w d i'' x).trans ?_
  exact add_le_add le_rfl (WithTop.coe_le_coe.mpr (colDist_triangle hw x.2 i'' i' x.1))

/-- Horizontal relaxation is idempotent under nonnegative edge weights. -/
theorem horizontalRelax_idempotent {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (d : Fin H × Fin W → WithTop ℝ) :
    horizontalRelax w (horizontalRelax w d) = horizontalRelax w d := by
  ext x
  rw [horizontalRelax_eq_transpose_verticalRelax, horizontalRelax_eq_transpose_verticalRelax]
  have hid := congrFun (verticalRelax_idempotent (isNonnegWeight_transpose hw)
    (fun y ↦ d (y.2, y.1))) (x.2, x.1)
  have hinner : (fun y : Fin W × Fin H ↦ horizontalRelax w d (y.2, y.1)) =
      verticalRelax (transposeWeight w) (fun y ↦ d (y.2, y.1)) := by
    ext y
    exact horizontalRelax_eq_transpose_verticalRelax w d (y.2, y.1)
  rw [hinner, hid]

/-- Column-wise locality (`paper.md:33, 76-77`): vertical relaxation at `(i, j)` depends solely
on distances and vertical edge weights inside column `j`. -/
theorem verticalRelax_col_locality {H W : ℕ} {w₁ w₂ : Sym2 (Fin H × Fin W) → ℝ}
    {d₁ d₂ : Fin H × Fin W → WithTop ℝ} (j : Fin W)
    (hd : ∀ i : Fin H, d₁ (i, j) = d₂ (i, j))
    (hw : ∀ i₁ i₂ : Fin H, colDist w₁ j i₁ i₂ = colDist w₂ j i₁ i₂)
    (i : Fin H) :
    verticalRelax w₁ d₁ (i, j) = verticalRelax w₂ d₂ (i, j) := by
  unfold verticalRelax
  congr 1
  ext i'
  rw [hd i', hw i' i]

/-- Row-wise locality: horizontal relaxation at `(i, j)` depends solely on distances and
horizontal edge weights inside row `i`. -/
theorem horizontalRelax_row_locality {H W : ℕ} {w₁ w₂ : Sym2 (Fin H × Fin W) → ℝ}
    {d₁ d₂ : Fin H × Fin W → WithTop ℝ} (i : Fin H)
    (hd : ∀ j : Fin W, d₁ (i, j) = d₂ (i, j))
    (hw : ∀ j₁ j₂ : Fin W, rowDist w₁ i j₁ j₂ = rowDist w₂ i j₁ j₂)
    (j : Fin W) :
    horizontalRelax w₁ d₁ (i, j) = horizontalRelax w₂ d₂ (i, j) := by
  unfold horizontalRelax
  congr 1
  ext j'
  rw [hd j', hw j' j]

/-! ### 2. Half-step and full-iteration distance sequences & anytime monotonicity -/

/-- Distance matrix after `m` half-steps (`0` = init, `1` = `1v`, `2` = `1h`, `3` = `2v`,
`4` = `2h`, ...). -/
def anyDijkstraHalfStep {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) : ℕ → Fin H × Fin W → WithTop ℝ
  | 0 => initDist s
  | m + 1 =>
    if Even m then verticalRelax w (anyDijkstraHalfStep w s m)
    else horizontalRelax w (anyDijkstraHalfStep w s m)

@[simp]
theorem anyDijkstraHalfStep_zero {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) : anyDijkstraHalfStep w s 0 = initDist s := by rfl

theorem anyDijkstraHalfStep_succ_even {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) {m : ℕ} (hm : Even m) :
    anyDijkstraHalfStep w s (m + 1) = verticalRelax w (anyDijkstraHalfStep w s m) := by
  simp [anyDijkstraHalfStep, hm]

theorem anyDijkstraHalfStep_succ_odd {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) {m : ℕ} (hm : ¬ Even m) :
    anyDijkstraHalfStep w s (m + 1) = horizontalRelax w (anyDijkstraHalfStep w s m) := by
  simp [anyDijkstraHalfStep, hm]

/-- One full AnyDijkstra iteration (`kv` followed by `kh`, `paper.md:115`): vertical relaxation
followed by horizontal relaxation. -/
def anyDijkstraIterStep {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (d : Fin H × Fin W → WithTop ℝ) : Fin H × Fin W → WithTop ℝ :=
  horizontalRelax w (verticalRelax w d)

/-- Distance matrix `BED` after `K` full iterations (vertical + horizontal per iteration,
as defined in Lemma 2, `paper.md:114-115`). -/
def anyDijkstraDist {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) (K : ℕ) : Fin H × Fin W → WithTop ℝ :=
  (anyDijkstraIterStep w)^[K] (initDist s)

@[simp]
theorem anyDijkstraDist_zero {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) : anyDijkstraDist w s 0 = initDist s := by rfl

theorem anyDijkstraDist_succ {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) (K : ℕ) :
    anyDijkstraDist w s (K + 1) =
      horizontalRelax w (verticalRelax w (anyDijkstraDist w s K)) := by
  simp only [anyDijkstraDist, Function.iterate_succ_apply', anyDijkstraIterStep]

/-- `K` full iterations equal `2 * K` alternating half-steps. -/
theorem anyDijkstraDist_eq_halfStep_two_mul {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) (K : ℕ) :
    anyDijkstraDist w s K = anyDijkstraHalfStep w s (2 * K) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have h2 : 2 * (K + 1) = (2 * K + 1) + 1 := by omega
    have hev : Even (2 * K) := even_two_mul K
    have hodd : ¬ Even (2 * K + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨K, rfl⟩
    rw [anyDijkstraDist_succ, ih, h2, anyDijkstraHalfStep_succ_odd w s hodd,
      anyDijkstraHalfStep_succ_even w s hev]

/-- Single-step pointwise decrease of half-step distances. -/
theorem anyDijkstraHalfStep_succ_le {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) (m : ℕ) (x : Fin H × Fin W) :
    anyDijkstraHalfStep w s (m + 1) x ≤ anyDijkstraHalfStep w s m x := by
  by_cases hm : Even m
  · rw [anyDijkstraHalfStep_succ_even w s hm]
    exact verticalRelax_le w _ x
  · rw [anyDijkstraHalfStep_succ_odd w s hm]
    exact horizontalRelax_le w _ x

/-- **Anytime monotonicity (half-steps)** (`paper.md:72`): tentative distances never increase
across half-steps. -/
theorem anyDijkstraHalfStep_antitone {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (x : Fin H × Fin W) :
    anyDijkstraHalfStep w s m₂ x ≤ anyDijkstraHalfStep w s m₁ x := by
  induction hm with
  | refl => exact le_rfl
  | @step k _ ih => exact (anyDijkstraHalfStep_succ_le w s k x).trans ih

/-- **Anytime monotonicity (full iterations)** (`paper.md:72`): tentative distances never
increase across full iterations. -/
theorem anyDijkstraDist_antitone {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (x : Fin H × Fin W) :
    anyDijkstraDist w s K₂ x ≤ anyDijkstraDist w s K₁ x := by
  rw [anyDijkstraDist_eq_halfStep_two_mul, anyDijkstraDist_eq_halfStep_two_mul]
  exact anyDijkstraHalfStep_antitone w s (by omega) x

/-- **Finite initialization after 2 half-steps (`1v` + `1h`, i.e., `K = 1`)** (`paper.md:33, 72`):
after the first two half-steps, every node on the lattice has a finite upper bound on its
shortest-path distance. -/
theorem anyDijkstraDist_one_le_vh {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s x : Fin H × Fin W) :
    anyDijkstraDist w s 1 x ≤
      ((colDist w s.2 s.1 x.1 + rowDist w x.1 s.2 x.2 : ℝ) : WithTop ℝ) := by
  rw [anyDijkstraDist_succ, anyDijkstraDist_zero]
  refine (horizontalRelax_le_add w _ s.2 x).trans ?_
  rw [WithTop.coe_add]
  refine add_le_add ?_ le_rfl
  have h1 := verticalRelax_le_add w (initDist s) s.1 (x.1, s.2)
  simpa only [Prod.mk.eta, initDist_self, zero_add] using h1

/-- Every vertex has finite tentative distance `< ⊤` after `K ≥ 1` full iterations (`≥ 2`
half-steps, `paper.md:33, 72`). -/
theorem anyDijkstraDist_lt_top_of_pos {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) {K : ℕ} (hK : 1 ≤ K) (x : Fin H × Fin W) :
    anyDijkstraDist w s K x < ⊤ :=
  lt_of_le_of_lt
    ((anyDijkstraDist_antitone w s hK x).trans (anyDijkstraDist_one_le_vh w s x))
    (WithTop.coe_lt_top _)

/-- Every vertex has finite tentative distance `< ⊤` after `m ≥ 2` half-steps
(`paper.md:33, 72`). -/
theorem anyDijkstraHalfStep_lt_top_of_two_le {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) {m : ℕ} (hm : 2 ≤ m) (x : Fin H × Fin W) :
    anyDijkstraHalfStep w s m x < ⊤ := by
  have h1 : anyDijkstraHalfStep w s m x ≤ anyDijkstraHalfStep w s 2 x :=
    anyDijkstraHalfStep_antitone w s hm x
  have h2 : anyDijkstraHalfStep w s 2 x = anyDijkstraDist w s 1 x := by
    rw [anyDijkstraDist_eq_halfStep_two_mul]
  rw [h2] at h1
  exact lt_of_le_of_lt h1 (anyDijkstraDist_lt_top_of_pos w s le_rfl x)

/-! ### 3. Full `(BED, PRED, UPD)` algorithmic state machine (`paper.md:39-60`) -/

/-- The explicit state of AnyDijkstra on an `H × W` lattice (`paper.md:44-46`):
best distances `bed` (`BED`), predecessors `pred` (`PRED`), and updated flags `upd` (`UPD`). -/
@[ext]
structure AnyDijkstraState (H W : ℕ) where
  /-- Best known distance `BED[i, j]` to each node (in `WithTop ℝ`, where `⊤ = +∞`). -/
  bed : Fin H × Fin W → WithTop ℝ
  /-- Predecessor `PRED[i, j]` on the best discovered path (`none` for uninitialized). -/
  pred : Fin H × Fin W → Option (Fin H × Fin W)
  /-- Update indicator `UPD[i, j]` marking nodes improved during the current sweep. -/
  upd : Fin H × Fin W → Bool

/-- Initial state (`paper.md:44-49`): `BED[S] = 0`, `PRED[S] = S`, `UPD[S] = true`, and
`BED = +∞`, `PRED = null`, `UPD = false` elsewhere. -/
@[expose] def initState {H W : ℕ} (s : Fin H × Fin W) : AnyDijkstraState H W where
  bed := initDist s
  pred x := if x = s then some s else none
  upd x := decide (x = s)

@[simp]
theorem initState_bed {H W : ℕ} (s : Fin H × Fin W) :
    (initState s).bed = initDist s := rfl

@[simp]
theorem initState_pred_self {H W : ℕ} (s : Fin H × Fin W) :
    (initState s).pred s = some s := by
  simp [initState]

theorem initState_pred_of_ne {H W : ℕ} {s x : Fin H × Fin W} (h : x ≠ s) :
    (initState s).pred x = none := by
  simp [initState, h]

/-- Adjacent vertical predecessor step from `x` toward `u` in the same column (`paper.md:56-57`):
`x + 1` when `x` is above `u` (`x.1 < u.1`), `x - 1` when `x` is below `u` (`u.1 < x.1`). -/
@[expose] def stepColToward {H W : ℕ} (x u : Fin H × Fin W) : Fin H × Fin W :=
  if h : x.1.val < u.1.val then
    (⟨x.1.val + 1, by omega⟩, x.2)
  else if h' : u.1.val < x.1.val then
    (⟨x.1.val - 1, by omega⟩, x.2)
  else
    x

theorem stepColToward_adj {H W : ℕ} {x u : Fin H × Fin W} (hne : x.1 ≠ u.1) :
    (latticeGraph H W).Adj (stepColToward x u) x := by
  unfold stepColToward
  by_cases hlt : x.1.val < u.1.val
  · simp only [hlt, ↓reduceDIte, latticeGraph_adj_iff]
    exact Or.inl ⟨Or.inr trivial, trivial⟩
  · have hgt : u.1.val < x.1.val := by
      have : x.1.val ≠ u.1.val := fun hv ↦ hne (Fin.ext hv)
      omega
    simp only [hlt, hgt, ↓reduceDIte, latticeGraph_adj_iff]
    exact Or.inl ⟨Or.inl (by omega), trivial⟩

theorem stepColToward_col {H W : ℕ} (x u : Fin H × Fin W) :
    (stepColToward x u).2 = x.2 := by
  unfold stepColToward
  split_ifs <;> rfl

/-- Row-index distance `|i - j|` on `ℕ`. -/
@[expose] def natRowDist (a b : ℕ) : ℕ :=
  (a - b) + (b - a)

@[simp]
theorem natRowDist_self (a : ℕ) : natRowDist a a = 0 := by
  simp [natRowDist]

theorem natRowDist_comm (a b : ℕ) : natRowDist a b = natRowDist b a := by
  simp [natRowDist, Nat.add_comm]

theorem natRowDist_eq_sub_of_le {a b : ℕ} (h : a ≤ b) : natRowDist a b = b - a := by
  unfold natRowDist
  omega

theorem natRowDist_le_of_step {a b c : ℕ} (h : a + 1 = b ∨ b + 1 = a) :
    natRowDist a c ≤ natRowDist b c + 1 := by
  unfold natRowDist
  omega

theorem stepColToward_dist_lt {H W : ℕ} {x u : Fin H × Fin W} (hne : x.1 ≠ u.1) :
    natRowDist (stepColToward x u).1.val u.1.val < natRowDist x.1.val u.1.val := by
  unfold stepColToward natRowDist
  by_cases hlt : x.1.val < u.1.val
  · simp only [hlt, ↓reduceDIte]
    omega
  · have hgt : u.1.val < x.1.val := by
      have : x.1.val ≠ u.1.val := fun hv ↦ hne (Fin.ext hv)
      omega
    simp only [hlt, hgt, ↓reduceDIte]
    omega

theorem colDist_stepColToward_add_edge {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    {x u : Fin H × Fin W} (hcol : x.2 = u.2) (hne : x.1 ≠ u.1) :
    colDist w u.2 u.1 (stepColToward x u).1 + w s(stepColToward x u, x) =
      colDist w u.2 u.1 x.1 := by
  have hadj := stepColToward_adj hne
  have hcol_p : (stepColToward x u).2 = u.2 := (stepColToward_col x u).trans hcol
  have hadj' : (latticeGraph H W).Adj ((stepColToward x u).1, u.2) (x.1, u.2) := by
    have hp : ((stepColToward x u).1, u.2) = stepColToward x u := Prod.ext rfl hcol_p.symm
    have hx : (x.1, u.2) = x := Prod.ext rfl hcol.symm
    rw [hp, hx]
    exact hadj
  have hedge : w s(stepColToward x u, x) = colDist w u.2 (stepColToward x u).1 x.1 := by
    rw [colDist_of_adj w hadj']
    have hp : ((stepColToward x u).1, u.2) = stepColToward x u := Prod.ext rfl hcol_p.symm
    have hx : (x.1, u.2) = x := Prod.ext rfl hcol.symm
    rw [hp, hx]
  rw [hedge]
  unfold stepColToward
  by_cases hlt : x.1.val < u.1.val
  · simp only [hlt, ↓reduceDIte]
    rw [colDist_comm w u.2 u.1 _, colDist_comm w u.2 _ x.1, colDist_comm w u.2 u.1 x.1]
    have hadd := colDist_add_of_le_of_le w u.2 (i₁ := x.1) (i₂ := ⟨x.1.val + 1, by omega⟩)
      (i₃ := u.1) (by dsimp only; omega) (by dsimp only; omega)
    linarith
  · have hgt : u.1.val < x.1.val := by
      have : x.1.val ≠ u.1.val := fun hv ↦ hne (Fin.ext hv)
      omega
    simp only [hlt, hgt, ↓reduceDIte]
    exact colDist_add_of_le_of_le w u.2 (i₁ := u.1) (i₂ := ⟨x.1.val - 1, by omega⟩)
      (i₃ := x.1) (by dsimp only; omega) (by dsimp only; omega)

/-- Relax all vertices `x` in the same column as a single source node `u` (`paper.md:52-58`). -/
noncomputable def relaxColFrom {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (st : AnyDijkstraState H W) (u : Fin H × Fin W) : AnyDijkstraState H W where
  bed x :=
    if x.2 = u.2 then
      min (st.bed x) (st.bed u + (colDist w u.2 u.1 x.1 : WithTop ℝ))
    else st.bed x
  pred x :=
    if x.2 = u.2 ∧ st.bed u + (colDist w u.2 u.1 x.1 : WithTop ℝ) < st.bed x then
      some (stepColToward x u)
    else st.pred x
  upd x :=
    if x.2 = u.2 ∧ st.bed u + (colDist w u.2 u.1 x.1 : WithTop ℝ) < st.bed x then
      true
    else st.upd x

theorem relaxColFrom_bed_eq_of_col_ne {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (st : AnyDijkstraState H W) (u x : Fin H × Fin W) (h : x.2 ≠ u.2) :
    (relaxColFrom w st u).bed x = st.bed x := by
  simp [relaxColFrom, h]

theorem relaxColFrom_bed_eq_of_col_eq {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (st : AnyDijkstraState H W) (u x : Fin H × Fin W) (h : x.2 = u.2) :
    (relaxColFrom w st u).bed x =
      min (st.bed x) (st.bed u + (colDist w u.2 u.1 x.1 : WithTop ℝ)) := by
  simp [relaxColFrom, h]

theorem relaxColFrom_pred_eq_of_lt {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (st : AnyDijkstraState H W) (u x : Fin H × Fin W)
    (hcol : x.2 = u.2) (hlt : st.bed u + (colDist w u.2 u.1 x.1 : WithTop ℝ) < st.bed x) :
    (relaxColFrom w st u).pred x = some (stepColToward x u) := by
  simp [relaxColFrom, hcol, hlt]

theorem relaxColFrom_pred_eq_of_not {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (st : AnyDijkstraState H W) (u x : Fin H × Fin W)
    (h : ¬ (x.2 = u.2 ∧ st.bed u + (colDist w u.2 u.1 x.1 : WithTop ℝ) < st.bed x)) :
    (relaxColFrom w st u).pred x = st.pred x := by
  simp [relaxColFrom, h]

theorem relaxColFrom_bed_le {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (st : AnyDijkstraState H W) (u x : Fin H × Fin W) :
    (relaxColFrom w st u).bed x ≤ st.bed x := by
  unfold relaxColFrom
  dsimp only
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- Relax a single column `j` over all active nodes `u` in column `j` (`paper.md:50-58`). -/
noncomputable def verticalSweepCol {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (active : Fin H × Fin W → Bool) (j : Fin W) (st : AnyDijkstraState H W) :
    AnyDijkstraState H W :=
  ((List.finRange H).filter fun i ↦ active (i, j)).foldl
    (fun acc i ↦ relaxColFrom w acc (i, j)) st

theorem verticalSweepCol_eq_foldl {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (active : Fin H × Fin W → Bool) (j : Fin W) (st : AnyDijkstraState H W) :
    verticalSweepCol w active j st =
      ((List.finRange H).filter fun i ↦ active (i, j)).foldl
        (fun acc i ↦ relaxColFrom w acc (i, j)) st := by rfl

/-- Full vertical sweep across all columns `j ∈ Fin W`, resetting `upd` before relaxing each
column from its `active` nodes (`paper.md:50-58`). -/
noncomputable def verticalSweepState {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (active : Fin H × Fin W → Bool) (st : AnyDijkstraState H W) :
    AnyDijkstraState H W :=
  (List.finRange W).foldl
    (fun acc j ↦ verticalSweepCol w active j acc)
    { st with upd := fun _ ↦ false }

theorem verticalSweepState_eq_foldl {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (active : Fin H × Fin W → Bool) (st : AnyDijkstraState H W) :
    verticalSweepState w active st =
      (List.finRange W).foldl
        (fun acc j ↦ verticalSweepCol w active j acc)
        { st with upd := fun _ ↦ false } := by rfl

/-- Transpose the `BED`, `PRED`, and `UPD` matrices (`paper.md:59, 76`). -/
@[expose] def transposeState {H W : ℕ} (st : AnyDijkstraState H W) :
    AnyDijkstraState W H where
  bed y := st.bed (y.2, y.1)
  pred y := (st.pred (y.2, y.1)).map (transposeCoord H W)
  upd y := st.upd (y.2, y.1)

theorem transposeState_bed {H W : ℕ} (st : AnyDijkstraState H W) (y : Fin W × Fin H) :
    (transposeState st).bed y = st.bed (y.2, y.1) := rfl

theorem transposeState_pred {H W : ℕ} (st : AnyDijkstraState H W) (y : Fin W × Fin H) :
    (transposeState st).pred y = (st.pred (y.2, y.1)).map (transposeCoord H W) := rfl

@[simp]
theorem transposeState_transposeState {H W : ℕ} (st : AnyDijkstraState H W) :
    transposeState (transposeState st) = st := by
  ext x
  · rfl
  · simp only [transposeState, Option.map_map]
    cases st.pred x <;> rfl
  · rfl

/-- Horizontal sweep implemented via transposition + vertical sweep + transpose back
(`paper.md:59, 76`). -/
noncomputable def horizontalSweepState {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (active : Fin H × Fin W → Bool) (st : AnyDijkstraState H W) :
    AnyDijkstraState H W :=
  transposeState
    (verticalSweepState (transposeWeight w) (fun y ↦ active (y.2, y.1)) (transposeState st))

theorem horizontalSweepState_eq_transpose {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (active : Fin H × Fin W → Bool) (st : AnyDijkstraState H W) :
    horizontalSweepState w active st =
      transposeState
        (verticalSweepState (transposeWeight w) (fun y ↦ active (y.2, y.1))
          (transposeState st)) := by rfl

/-- Full `(BED, PRED, UPD)` state after `m` half-steps (`0` = init, `1` = `1v`, `2` = `1h`,
`3` = `2v`, ...). At half-step `2` (`1h`), the source `s` remains active alongside `1v`-updated
nodes since `BED[s] = 0` was initialized before `1v`; from half-step `3` onward, only `st.upd`
is active (`paper.md:49-60`). -/
noncomputable def anyDijkstraHalfStepState {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) : ℕ → AnyDijkstraState H W
  | 0 => initState s
  | 1 => verticalSweepState w (initState s).upd (initState s)
  | 2 =>
    let st₁ := anyDijkstraHalfStepState w s 1
    horizontalSweepState w (fun x ↦ st₁.upd x || decide (x = s)) st₁
  | m + 3 =>
    let st := anyDijkstraHalfStepState w s (m + 2)
    if Even (m + 2) then verticalSweepState w st.upd st
    else horizontalSweepState w st.upd st

theorem anyDijkstraHalfStepState_zero {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) :
    anyDijkstraHalfStepState w s 0 = initState s := by rfl

theorem anyDijkstraHalfStepState_one {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) :
    anyDijkstraHalfStepState w s 1 = verticalSweepState w (initState s).upd (initState s) := by rfl

theorem anyDijkstraHalfStepState_two {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) :
    anyDijkstraHalfStepState w s 2 =
      horizontalSweepState w
        (fun x ↦ (anyDijkstraHalfStepState w s 1).upd x || decide (x = s))
        (anyDijkstraHalfStepState w s 1) := by rfl

theorem anyDijkstraHalfStepState_add_three {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) (m : ℕ) :
    anyDijkstraHalfStepState w s (m + 3) =
      if Even (m + 2) then
        verticalSweepState w (anyDijkstraHalfStepState w s (m + 2)).upd
          (anyDijkstraHalfStepState w s (m + 2))
      else
        horizontalSweepState w (anyDijkstraHalfStepState w s (m + 2)).upd
          (anyDijkstraHalfStepState w s (m + 2)) := by rfl

/-- Full `(BED, PRED, UPD)` state after `K` complete vertical-then-horizontal iterations. -/
noncomputable def anyDijkstraState {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) (K : ℕ) : AnyDijkstraState H W :=
  anyDijkstraHalfStepState w s (2 * K)

theorem anyDijkstraState_eq_halfStepState {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) (K : ℕ) :
    anyDijkstraState w s K = anyDijkstraHalfStepState w s (2 * K) := by rfl

/-! ### 4. Algebraic characterization of `verticalSweepCol`, locality, and `UPD` equivalence -/

private theorem foldl_relaxColFrom_bed_eq {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (j : Fin W) :
    ∀ (l : List (Fin H)) (st : AnyDijkstraState H W) (x : Fin H × Fin W),
      (l.foldl (fun acc i ↦ relaxColFrom w acc (i, j)) st).bed x =
        if x.2 = j then
          l.foldl (fun acc i ↦ min acc (st.bed (i, j) + (colDist w j i x.1 : WithTop ℝ)))
            (st.bed x)
        else st.bed x := by
  intro l
  induction l with
  | nil =>
    intro st x
    simp
  | cons i₀ rest ih =>
    intro st x
    simp only [List.foldl_cons]
    rw [ih (relaxColFrom w st (i₀, j)) x]
    by_cases hcol : x.2 = j
    · simp only [hcol, ↓reduceIte]
      have hfold_comm : ∀ (rs : List (Fin H)) (a : WithTop ℝ),
          rs.foldl (fun acc i ↦
            min acc ((relaxColFrom w st (i₀, j)).bed (i, j) + (colDist w j i x.1 : WithTop ℝ)))
            (min a (st.bed (i₀, j) + (colDist w j i₀ x.1 : WithTop ℝ))) =
          rs.foldl (fun acc i ↦
            min acc (st.bed (i, j) + (colDist w j i x.1 : WithTop ℝ)))
            (min a (st.bed (i₀, j) + (colDist w j i₀ x.1 : WithTop ℝ))) := by
        intro rs
        induction rs with
        | nil => intro _; rfl
        | cons i₁ tl ihtl =>
          intro a
          simp only [List.foldl_cons]
          have hstep :
              min (min a (st.bed (i₀, j) + (colDist w j i₀ x.1 : WithTop ℝ)))
                ((relaxColFrom w st (i₀, j)).bed (i₁, j) + (colDist w j i₁ x.1 : WithTop ℝ)) =
              min (min a (st.bed (i₀, j) + (colDist w j i₀ x.1 : WithTop ℝ)))
                (st.bed (i₁, j) + (colDist w j i₁ x.1 : WithTop ℝ)) := by
            simp only [relaxColFrom, ↓reduceIte]
            rw [min_add]
            have htri : st.bed (i₀, j) + (colDist w j i₀ x.1 : WithTop ℝ) ≤
                st.bed (i₀, j) + (colDist w j i₀ i₁ : WithTop ℝ) +
                  (colDist w j i₁ x.1 : WithTop ℝ) := by
              rw [add_assoc, ← WithTop.coe_add]
              exact add_le_add le_rfl
                (WithTop.coe_le_coe.mpr (colDist_triangle hw j i₀ i₁ x.1))
            refine le_antisymm ?_ ?_
            · refine le_min (min_le_left _ _) ?_
              exact (min_le_right _ _).trans (min_le_left _ _)
            · refine le_min (min_le_left _ _) ?_
              refine le_min (min_le_right _ _) ?_
              exact ((min_le_left _ _).trans (min_le_right _ _)).trans htri
          have hmin_eq :
              min (min a (st.bed (i₀, j) + (colDist w j i₀ x.1 : WithTop ℝ)))
                (st.bed (i₁, j) + (colDist w j i₁ x.1 : WithTop ℝ)) =
              min (min a (st.bed (i₁, j) + (colDist w j i₁ x.1 : WithTop ℝ)))
                (st.bed (i₀, j) + (colDist w j i₀ x.1 : WithTop ℝ)) := by
            ac_rfl
          rw [hstep, hmin_eq]
          exact ihtl (min a (st.bed (i₁, j) + (colDist w j i₁ x.1 : WithTop ℝ)))
      have h0 : (relaxColFrom w st (i₀, j)).bed x =
          min (st.bed x) (st.bed (i₀, j) + (colDist w j i₀ x.1 : WithTop ℝ)) := by
        simp [relaxColFrom, hcol]
      rw [h0]
      exact hfold_comm rest (st.bed x)
    · simp only [hcol, ↓reduceIte]
      exact relaxColFrom_bed_eq_of_col_ne w st (i₀, j) x hcol

private theorem foldl_relaxColFrom_upd_iff {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (j : Fin W) :
    ∀ (l : List (Fin H)) (st : AnyDijkstraState H W) (x : Fin H × Fin W),
      (l.foldl (fun acc i ↦ relaxColFrom w acc (i, j)) st).upd x = true ↔
        st.upd x = true ∨
          (l.foldl (fun acc i ↦ relaxColFrom w acc (i, j)) st).bed x < st.bed x := by
  intro l
  induction l with
  | nil =>
    intro st x
    simp
  | cons i₀ rest ih =>
    intro st x
    simp only [List.foldl_cons]
    rw [ih (relaxColFrom w st (i₀, j)) x]
    have hle1 : (relaxColFrom w st (i₀, j)).bed x ≤ st.bed x :=
      relaxColFrom_bed_le w st (i₀, j) x
    have hle2 :
        (rest.foldl (fun acc i ↦ relaxColFrom w acc (i, j))
          (relaxColFrom w st (i₀, j))).bed x ≤ (relaxColFrom w st (i₀, j)).bed x := by
      clear ih
      induction rest generalizing st with
      | nil => exact le_rfl
      | cons i₁ tl ihtl =>
        simp only [List.foldl_cons]
        have hstep : (relaxColFrom w (relaxColFrom w st (i₀, j)) (i₁, j)).bed x ≤
            (relaxColFrom w st (i₀, j)).bed x := relaxColFrom_bed_le w _ _ x
        have hgen : ∀ (rs : List (Fin H)) (s : AnyDijkstraState H W),
            (rs.foldl (fun acc i ↦ relaxColFrom w acc (i, j)) s).bed x ≤ s.bed x := by
          intro rs
          induction rs with
          | nil => intro _; exact le_rfl
          | cons r rs' ihrs =>
            intro s
            exact (ihrs _).trans (relaxColFrom_bed_le w s (r, j) x)
        exact (hgen tl _).trans hstep
    have hupd0 : (relaxColFrom w st (i₀, j)).upd x = true ↔
        st.upd x = true ∨ (relaxColFrom w st (i₀, j)).bed x < st.bed x := by
      unfold relaxColFrom
      dsimp only
      by_cases hcond : x.2 = j ∧ st.bed (i₀, j) + (colDist w j i₀ x.1 : WithTop ℝ) < st.bed x
      · simp [hcond, min_eq_right hcond.2.le]
      · simp only [hcond, ↓reduceIte, iff_self_or]
        intro hlt
        by_cases hc : x.2 = j
        · simp only [hc, ↓reduceIte, inf_lt_left] at hlt
          exact absurd ⟨hc, not_le.mp hlt⟩ hcond
        · simp [hc] at hlt
    rw [hupd0]
    constructor
    · rintro ((hu | h1) | h2)
      · exact Or.inl hu
      · exact Or.inr (lt_of_le_of_lt hle2 h1)
      · exact Or.inr (lt_of_lt_of_le h2 hle1)
    · rintro (hu | hlt)
      · exact Or.inl (Or.inl hu)
      · by_cases h1 : (relaxColFrom w st (i₀, j)).bed x < st.bed x
        · exact Or.inl (Or.inr h1)
        · have heq : (relaxColFrom w st (i₀, j)).bed x = st.bed x :=
            le_antisymm hle1 (not_lt.mp h1)
          rw [← heq] at hlt
          exact Or.inr hlt

private theorem foldl_min_le_init {α : Type*} (l : List α) (f : α → WithTop ℝ)
    (a : WithTop ℝ) :
    l.foldl (fun acc y ↦ min acc (f y)) a ≤ a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact (ih _).trans (min_le_left _ _)

private theorem le_foldl_min_iff {α : Type*} (l : List α) (f : α → WithTop ℝ)
    (a c : WithTop ℝ) :
    c ≤ l.foldl (fun acc y ↦ min acc (f y)) a ↔ c ≤ a ∧ ∀ y ∈ l, c ≤ f y := by
  induction l generalizing a with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, ih, le_min_iff, List.mem_cons, forall_eq_or_imp]
    tauto

private theorem verticalSweepCol_other_col {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (active : Fin H × Fin W → Bool) (j : Fin W) (st : AnyDijkstraState H W)
    (x : Fin H × Fin W) (h : x.2 ≠ j) :
    (verticalSweepCol w active j st).bed x = st.bed x ∧
    (verticalSweepCol w active j st).pred x = st.pred x ∧
    (verticalSweepCol w active j st).upd x = st.upd x := by
  unfold verticalSweepCol
  generalize ((List.finRange H).filter fun i ↦ active (i, j)) = l
  induction l generalizing st with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons i₀ rest ih =>
    simp only [List.foldl_cons]
    have h1 : (relaxColFrom w st (i₀, j)).bed x = st.bed x := by simp [relaxColFrom, h]
    have h2 : (relaxColFrom w st (i₀, j)).pred x = st.pred x := by simp [relaxColFrom, h]
    have h3 : (relaxColFrom w st (i₀, j)).upd x = st.upd x := by simp [relaxColFrom, h]
    obtain ⟨hb, hp, hu⟩ := ih (relaxColFrom w st (i₀, j))
    exact ⟨hb.trans h1, hp.trans h2, hu.trans h3⟩

/-- Exact characterization of `verticalSweepState`: its `bed` entry at `x = (i, j)` is the
minimum of `st.bed x` and all `st.bed (i', j) + colDist w j i' i` with `active (i', j) = true`,
and `upd x = true` iff `bed x` strictly decreased. -/
theorem verticalSweepState_bed_and_upd {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w)
    (active : Fin H × Fin W → Bool) (st : AnyDijkstraState H W) (x : Fin H × Fin W) :
    ((∀ c : WithTop ℝ, c ≤ (verticalSweepState w active st).bed x ↔
        c ≤ st.bed x ∧
        ∀ i' : Fin H, active (i', x.2) = true →
          c ≤ st.bed (i', x.2) + (colDist w x.2 i' x.1 : WithTop ℝ)) ∧
      (verticalSweepState w active st).upd x =
        decide ((verticalSweepState w active st).bed x < st.bed x)) := by
  have hgen : ∀ (cols : List (Fin W)) (hnd : cols.Nodup) (s0 : AnyDijkstraState H W),
      (∀ c : WithTop ℝ,
        c ≤ (cols.foldl (fun acc j ↦ verticalSweepCol w active j acc) s0).bed x ↔
          c ≤ s0.bed x ∧
          (x.2 ∈ cols → ∀ i' : Fin H, active (i', x.2) = true →
            c ≤ s0.bed (i', x.2) + (colDist w x.2 i' x.1 : WithTop ℝ))) ∧
      ((cols.foldl (fun acc j ↦ verticalSweepCol w active j acc) s0).upd x = true ↔
        s0.upd x = true ∨
          (cols.foldl (fun acc j ↦ verticalSweepCol w active j acc) s0).bed x < s0.bed x) := by
    intro cols
    induction cols with
    | nil =>
      intro _ s0
      simp
    | cons j₀ rest ih =>
      intro hnd s0
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      by_cases hj : x.2 = j₀
      · have hnotmem : x.2 ∉ rest := hj ▸ hnd.1
        have hrest_eq : ∀ (rs : List (Fin W)), x.2 ∉ rs → ∀ (s : AnyDijkstraState H W),
            (rs.foldl (fun acc j ↦ verticalSweepCol w active j acc) s).bed x = s.bed x ∧
            (rs.foldl (fun acc j ↦ verticalSweepCol w active j acc) s).upd x = s.upd x := by
          intro rs
          induction rs with
          | nil => intro _ _; exact ⟨rfl, rfl⟩
          | cons j₁ tl ihtl =>
            intro hnm s
            simp only [List.mem_cons, not_or] at hnm
            simp only [List.foldl_cons]
            obtain ⟨hb1, -, hu1⟩ := verticalSweepCol_other_col w active j₁ s x hnm.1
            obtain ⟨hb2, hu2⟩ := ihtl hnm.2 (verticalSweepCol w active j₁ s)
            exact ⟨hb2.trans hb1, hu2.trans hu1⟩
        obtain ⟨hbed_r, hupd_r⟩ := hrest_eq rest hnotmem (verticalSweepCol w active j₀ s0)
        rw [hbed_r, hupd_r]
        constructor
        · intro c
          unfold verticalSweepCol
          rw [foldl_relaxColFrom_bed_eq hw j₀]
          simp only [hj, ↓reduceIte, le_foldl_min_iff, List.mem_cons, true_or, true_implies,
            List.mem_filter, List.mem_finRange, true_and]
        · unfold verticalSweepCol
          exact foldl_relaxColFrom_upd_iff w j₀ _ s0 x
      · obtain ⟨hb0, -, hu0⟩ := verticalSweepCol_other_col w active j₀ s0 x hj
        obtain ⟨ihb, ihu⟩ := ih hnd.2 (verticalSweepCol w active j₀ s0)
        constructor
        · intro c
          rw [ihb c, hb0]
          have hcol_unchanged : ∀ i' : Fin H,
              (verticalSweepCol w active j₀ s0).bed (i', x.2) = s0.bed (i', x.2) := fun i' ↦
            (verticalSweepCol_other_col w active j₀ s0 (i', x.2) hj).1
          simp only [hcol_unchanged, List.mem_cons, hj, false_or]
        · rw [ihu, hb0, hu0]
  obtain ⟨hb, hu⟩ := hgen (List.finRange W) (List.nodup_finRange W) { st with upd := fun _ ↦ false }
  refine ⟨?_, ?_⟩
  · intro c
    simpa [verticalSweepState, List.mem_finRange] using hb c
  · apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    simpa [verticalSweepState] using hu

/-- Column-wise locality of the algorithmic vertical sweep (`paper.md:33, 76-77`):
`verticalSweepState` on column `j` produces the exact same `bed` and `upd` entries whenever two
states agree on column `j` and the edge weights agree on column `j`. -/
theorem verticalSweepState_col_locality {H W : ℕ} {w₁ w₂ : Sym2 (Fin H × Fin W) → ℝ}
    (hw₁ : IsNonnegWeight (latticeGraph H W) w₁)
    (hw₂ : IsNonnegWeight (latticeGraph H W) w₂)
    {act₁ act₂ : Fin H × Fin W → Bool} {st₁ st₂ : AnyDijkstraState H W} (j : Fin W)
    (hbed : ∀ i : Fin H, st₁.bed (i, j) = st₂.bed (i, j))
    (hact : ∀ i : Fin H, act₁ (i, j) = act₂ (i, j))
    (hw : ∀ i₁ i₂ : Fin H, colDist w₁ j i₁ i₂ = colDist w₂ j i₁ i₂) (i : Fin H) :
    (verticalSweepState w₁ act₁ st₁).bed (i, j) =
      (verticalSweepState w₂ act₂ st₂).bed (i, j) ∧
    (verticalSweepState w₁ act₁ st₁).upd (i, j) =
      (verticalSweepState w₂ act₂ st₂).upd (i, j) := by
  obtain ⟨hb1, hu1⟩ := verticalSweepState_bed_and_upd hw₁ act₁ st₁ (i, j)
  obtain ⟨hb2, hu2⟩ := verticalSweepState_bed_and_upd hw₂ act₂ st₂ (i, j)
  have hbeq : (verticalSweepState w₁ act₁ st₁).bed (i, j) =
      (verticalSweepState w₂ act₂ st₂).bed (i, j) := by
    refine le_antisymm ?_ ?_
    · rw [hb2]
      refine ⟨(hb1 _).mp le_rfl |>.1.trans_eq (hbed i), fun i' hi' ↦ ?_⟩
      rw [← hbed i', ← hw i' i]
      exact (hb1 _).mp le_rfl |>.2 i' (by rw [hact i']; exact hi')
    · rw [hb1]
      refine ⟨(hb2 _).mp le_rfl |>.1.trans_eq (hbed i).symm, fun i' hi' ↦ ?_⟩
      rw [hbed i', hw i' i]
      exact (hb2 _).mp le_rfl |>.2 i' (by rw [← hact i']; exact hi')
  refine ⟨hbeq, ?_⟩
  rw [hu1, hu2, hbeq, hbed i]

/-- If every inactive node `u` already satisfies `st.bed x ≤ st.bed u + colDist u x`, then the
`active`-pruned `verticalSweepState` computes the exact full `verticalRelax`. -/
theorem verticalSweepState_bed_eq_verticalRelax {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w)
    {active : Fin H × Fin W → Bool} {st : AnyDijkstraState H W}
    (hskip : ∀ x : Fin H × Fin W, ∀ i' : Fin H, active (i', x.2) = false →
      st.bed x ≤ st.bed (i', x.2) + (colDist w x.2 i' x.1 : WithTop ℝ)) :
    (verticalSweepState w active st).bed = verticalRelax w st.bed := by
  ext x
  obtain ⟨hb, -⟩ := verticalSweepState_bed_and_upd hw active st x
  refine le_antisymm ?_ ?_
  · rw [le_verticalRelax_iff]
    intro i'
    cases hact : active (i', x.2) with
    | true => exact (hb _).mp le_rfl |>.2 i' hact
    | false => exact ((hb _).mp le_rfl |>.1).trans (hskip x i' hact)
  · rw [hb]
    exact ⟨verticalRelax_le w st.bed x, fun i' _ ↦ verticalRelax_le_add w st.bed i' x⟩

/-- Horizontal counterpart of `verticalSweepState_bed_eq_verticalRelax` via transposition. -/
theorem horizontalSweepState_bed_eq_horizontalRelax {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w)
    {active : Fin H × Fin W → Bool} {st : AnyDijkstraState H W}
    (hskip : ∀ x : Fin H × Fin W, ∀ j' : Fin W, active (x.1, j') = false →
      st.bed x ≤ st.bed (x.1, j') + (rowDist w x.1 j' x.2 : WithTop ℝ)) :
    (horizontalSweepState w active st).bed = horizontalRelax w st.bed := by
  ext x
  rw [horizontalRelax_eq_transpose_verticalRelax]
  unfold horizontalSweepState transposeState
  dsimp only
  have h := verticalSweepState_bed_eq_verticalRelax (isNonnegWeight_transpose hw)
    (active := fun y ↦ active (y.2, y.1)) (st := transposeState st) (by
      intro y j' hj'
      have hs := hskip (y.2, y.1) j' hj'
      simpa [transposeState, rowDist_eq_colDist_transpose] using hs)
  exact congrFun h (x.2, x.1)

/-- Horizontal counterpart of `upd` tracking. -/
theorem horizontalSweepState_upd_eq {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w)
    (active : Fin H × Fin W → Bool) (st : AnyDijkstraState H W) (x : Fin H × Fin W) :
    (horizontalSweepState w active st).upd x =
      decide ((horizontalSweepState w active st).bed x < st.bed x) := by
  unfold horizontalSweepState transposeState
  dsimp only
  exact (verticalSweepState_bed_and_upd (isNonnegWeight_transpose hw)
    (fun y ↦ active (y.2, y.1)) (transposeState st) (x.2, x.1)).2

/-- **Exact `UPD`-pruning equivalence (half-steps)** (`paper.md:50-60`): at every half-step `m`,
the explicit transposing `(BED, PRED, UPD)` state machine produces the exact same `BED` matrix
as `anyDijkstraHalfStep`, and `UPD` marks precisely the strictly improved vertices. -/
theorem anyDijkstraHalfStepState_bed_and_upd {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (s : Fin H × Fin W) :
    ∀ m : ℕ,
      (anyDijkstraHalfStepState w s m).bed = anyDijkstraHalfStep w s m ∧
      (∀ k : ℕ, m = k + 1 →
        ∀ x : Fin H × Fin W,
          (anyDijkstraHalfStepState w s m).upd x =
            decide (anyDijkstraHalfStep w s m x < anyDijkstraHalfStep w s k x)) := by
  intro m
  induction m with
  | zero =>
    exact ⟨rfl, fun _ h _ ↦ absurd h (Nat.succ_ne_zero _).symm⟩
  | succ m ih =>
    rcases m with _ | _ | m
    · -- m = 0 (step 1: 1v)
      have hbed : (anyDijkstraHalfStepState w s 1).bed = anyDijkstraHalfStep w s 1 := by
        rw [anyDijkstraHalfStep_succ_even w s Even.zero, anyDijkstraHalfStep_zero]
        exact verticalSweepState_bed_eq_verticalRelax hw (by
          intro x i' hact
          have hne : (i', x.2) ≠ s := by simpa [initState] using hact
          simp [initState, initDist, hne])
      refine ⟨hbed, fun k hk x ↦ ?_⟩
      cases hk
      have hu := (verticalSweepState_bed_and_upd hw (initState s).upd (initState s) x).2
      change (anyDijkstraHalfStepState w s 1).upd x =
        decide ((anyDijkstraHalfStepState w s 1).bed x < (initState s).bed x) at hu
      rw [hbed] at hu
      exact hu
    · -- m = 1 (step 2: 1h)
      obtain ⟨hbed1, hupd1⟩ := ih
      have hodd1 : ¬ Even 1 := by decide
      have hbed2 : (anyDijkstraHalfStepState w s 2).bed = anyDijkstraHalfStep w s 2 := by
        rw [anyDijkstraHalfStep_succ_odd w s hodd1]
        have hstep : (anyDijkstraHalfStepState w s 2).bed =
            horizontalRelax w (anyDijkstraHalfStepState w s 1).bed := by
          apply horizontalSweepState_bed_eq_horizontalRelax hw
          intro x j' hact
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hact
          have hnotlt : ¬ anyDijkstraHalfStep w s 1 (x.1, j') < initDist s (x.1, j') := by
            have hu := hupd1 0 rfl (x.1, j')
            rw [hact.1] at hu
            simpa [anyDijkstraHalfStep_zero] using hu.symm
          have hge := not_lt.mp hnotlt
          have htop : (anyDijkstraHalfStepState w s 1).bed (x.1, j') = ⊤ := by
            rw [hbed1]
            exact top_unique ((initDist_of_ne hact.2).symm.le.trans hge)
          simp [htop]
        rw [hstep, hbed1]
      refine ⟨hbed2, fun k hk x ↦ ?_⟩
      cases hk
      have hu := horizontalSweepState_upd_eq hw
        (fun y ↦ (anyDijkstraHalfStepState w s 1).upd y || decide (y = s))
        (anyDijkstraHalfStepState w s 1) x
      change (anyDijkstraHalfStepState w s 2).upd x =
        decide ((anyDijkstraHalfStepState w s 2).bed x < (anyDijkstraHalfStepState w s 1).bed x)
        at hu
      rw [hbed1, hbed2] at hu
      exact hu
    · -- m + 2 → m + 3
      obtain ⟨hbed_prev, hupd_prev⟩ := ih
      by_cases hev : Even (m + 2)
      · -- Vertical sweep after a horizontal sweep (m + 2 is even ≥ 2, so m + 1 is odd ≥ 1)
        have hprev_odd : ¬ Even (m + 1) := by
          rw [Nat.not_even_iff_odd]
          obtain ⟨r, hr⟩ := hev
          exact ⟨r - 1, by omega⟩
        have hprev2_even : Even m := by
          obtain ⟨r, hr⟩ := hev
          exact ⟨r - 1, by omega⟩
        have hbed_next :
            (anyDijkstraHalfStepState w s (m + 3)).bed = anyDijkstraHalfStep w s (m + 3) := by
          rw [anyDijkstraHalfStep_succ_even w s hev]
          have hdef : anyDijkstraHalfStepState w s (m + 3) =
              verticalSweepState w (anyDijkstraHalfStepState w s (m + 2)).upd
                (anyDijkstraHalfStepState w s (m + 2)) := by
            simp [anyDijkstraHalfStepState, hev]
          rw [hdef]
          have heq := verticalSweepState_bed_eq_verticalRelax hw
            (active := (anyDijkstraHalfStepState w s (m + 2)).upd)
            (st := anyDijkstraHalfStepState w s (m + 2)) (by
              intro x i' hact
              have hnotlt : ¬ anyDijkstraHalfStep w s (m + 2) (i', x.2) <
                  anyDijkstraHalfStep w s (m + 1) (i', x.2) := by
                have hu := hupd_prev (m + 1) rfl (i', x.2)
                rw [hact] at hu
                simpa using hu.symm
              have heq_u : anyDijkstraHalfStep w s (m + 2) (i', x.2) =
                  anyDijkstraHalfStep w s (m + 1) (i', x.2) :=
                le_antisymm (anyDijkstraHalfStep_succ_le w s (m + 1) (i', x.2)) (not_lt.mp hnotlt)
              rw [hbed_prev, heq_u]
              have hclosed : anyDijkstraHalfStep w s (m + 1) x ≤
                  anyDijkstraHalfStep w s (m + 1) (i', x.2) +
                    (colDist w x.2 i' x.1 : WithTop ℝ) := by
                have h1 : anyDijkstraHalfStep w s (m + 1) =
                    verticalRelax w (anyDijkstraHalfStep w s m) :=
                  anyDijkstraHalfStep_succ_even w s hprev2_even
                have hid := congrFun
                  (verticalRelax_idempotent hw (anyDijkstraHalfStep w s m)) x
                rw [h1, ← hid]
                exact verticalRelax_le_add w _ i' x
              exact (anyDijkstraHalfStep_succ_le w s (m + 1) x).trans hclosed)
          rw [heq, hbed_prev]
        refine ⟨hbed_next, fun k hk x ↦ ?_⟩
        cases hk
        have hdef : anyDijkstraHalfStepState w s (m + 3) =
            verticalSweepState w (anyDijkstraHalfStepState w s (m + 2)).upd
              (anyDijkstraHalfStepState w s (m + 2)) := by
          simp [anyDijkstraHalfStepState, hev]
        have hu := (verticalSweepState_bed_and_upd hw
          (anyDijkstraHalfStepState w s (m + 2)).upd
          (anyDijkstraHalfStepState w s (m + 2)) x).2
        rw [← hdef, hbed_next, hbed_prev] at hu
        exact hu
      · -- Horizontal sweep after a vertical sweep (m + 2 is odd ≥ 3, so m + 1 is even ≥ 2)
        have hprev2_odd : ¬ Even m := by
          intro hm
          exact hev (by obtain ⟨r, hr⟩ := hm; exact ⟨r + 1, by omega⟩)
        have hbed_next :
            (anyDijkstraHalfStepState w s (m + 3)).bed = anyDijkstraHalfStep w s (m + 3) := by
          rw [anyDijkstraHalfStep_succ_odd w s hev]
          have hdef : anyDijkstraHalfStepState w s (m + 3) =
              horizontalSweepState w (anyDijkstraHalfStepState w s (m + 2)).upd
                (anyDijkstraHalfStepState w s (m + 2)) := by
            simp [anyDijkstraHalfStepState, hev]
          rw [hdef]
          have heq := horizontalSweepState_bed_eq_horizontalRelax hw
            (active := (anyDijkstraHalfStepState w s (m + 2)).upd)
            (st := anyDijkstraHalfStepState w s (m + 2)) (by
              intro x j' hact
              have hnotlt : ¬ anyDijkstraHalfStep w s (m + 2) (x.1, j') <
                  anyDijkstraHalfStep w s (m + 1) (x.1, j') := by
                have hu := hupd_prev (m + 1) rfl (x.1, j')
                rw [hact] at hu
                simpa using hu.symm
              have heq_u : anyDijkstraHalfStep w s (m + 2) (x.1, j') =
                  anyDijkstraHalfStep w s (m + 1) (x.1, j') :=
                le_antisymm (anyDijkstraHalfStep_succ_le w s (m + 1) (x.1, j')) (not_lt.mp hnotlt)
              rw [hbed_prev, heq_u]
              have hclosed : anyDijkstraHalfStep w s (m + 1) x ≤
                  anyDijkstraHalfStep w s (m + 1) (x.1, j') +
                    (rowDist w x.1 j' x.2 : WithTop ℝ) := by
                have h1 : anyDijkstraHalfStep w s (m + 1) =
                    horizontalRelax w (anyDijkstraHalfStep w s m) :=
                  anyDijkstraHalfStep_succ_odd w s hprev2_odd
                have hid := congrFun
                  (horizontalRelax_idempotent hw (anyDijkstraHalfStep w s m)) x
                rw [h1, ← hid]
                exact horizontalRelax_le_add w _ j' x
              exact (anyDijkstraHalfStep_succ_le w s (m + 1) x).trans hclosed)
          rw [heq, hbed_prev]
        refine ⟨hbed_next, fun k hk x ↦ ?_⟩
        cases hk
        have hdef : anyDijkstraHalfStepState w s (m + 3) =
            horizontalSweepState w (anyDijkstraHalfStepState w s (m + 2)).upd
              (anyDijkstraHalfStepState w s (m + 2)) := by
          simp [anyDijkstraHalfStepState, hev]
        have hu := horizontalSweepState_upd_eq hw
          (anyDijkstraHalfStepState w s (m + 2)).upd
          (anyDijkstraHalfStepState w s (m + 2)) x
        rw [← hdef, hbed_next, hbed_prev] at hu
        exact hu

/-- **Exact `UPD`-pruning equivalence (half-steps)**: after `m` directional sweeps, the
transposing `(BED, PRED, UPD)` state machine has `bed = anyDijkstraHalfStep w s m`. -/
theorem anyDijkstraHalfStepState_bed_eq {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (s : Fin H × Fin W) (m : ℕ) :
    (anyDijkstraHalfStepState w s m).bed = anyDijkstraHalfStep w s m :=
  (anyDijkstraHalfStepState_bed_and_upd hw s m).1

/-- **Exact `UPD`-pruning equivalence (full iterations)**: after `K` full iterations, the
transposing `(BED, PRED, UPD)` state machine has `bed = anyDijkstraDist w s K`. -/
theorem anyDijkstraState_bed_eq {H W : ℕ} {w : Sym2 (Fin H × Fin W) → ℝ}
    (hw : IsNonnegWeight (latticeGraph H W) w) (s : Fin H × Fin W) (K : ℕ) :
    (anyDijkstraState w s K).bed = anyDijkstraDist w s K := by
  rw [anyDijkstraState, anyDijkstraDist_eq_halfStep_two_mul]
  exact anyDijkstraHalfStepState_bed_eq hw s (2 * K)

/-! ### 5. Computational complexity operation count (`paper.md:62, 128`) -/

/-- Exact number of candidate path-cost evaluations performed in one vertical sweep:
for each column `j`, each active node `u ∈ U_j` evaluates `c[x]` for all `H` nodes `x`
in column `j` (`paper.md:51-58, 62`). -/
@[expose] def verticalSweepWork {H W : ℕ} (active : Fin H × Fin W → Bool) : ℕ :=
  ∑ j : Fin W, (Finset.univ.filter fun i : Fin H ↦ active (i, j)).card * H

/-- Exact number of candidate path-cost evaluations performed in one horizontal sweep. -/
@[expose] def horizontalSweepWork {H W : ℕ} (active : Fin H × Fin W → Bool) : ℕ :=
  ∑ i : Fin H, (Finset.univ.filter fun j : Fin W ↦ active (i, j)).card * W

/-- Exact cumulative candidate evaluations performed by `k` half-steps of AnyDijkstra. -/
noncomputable def anyDijkstraHalfStepWork {H W : ℕ} (w : Sym2 (Fin H × Fin W) → ℝ)
    (s : Fin H × Fin W) : ℕ → ℕ
  | 0 => 0
  | 1 => verticalSweepWork (initState s).upd
  | 2 =>
    anyDijkstraHalfStepWork w s 1 +
      horizontalSweepWork (fun x ↦ (anyDijkstraHalfStepState w s 1).upd x || decide (x = s))
  | m + 3 =>
    let st := anyDijkstraHalfStepState w s (m + 2)
    anyDijkstraHalfStepWork w s (m + 2) +
      if Even (m + 2) then verticalSweepWork st.upd else horizontalSweepWork st.upd

theorem verticalSweepWork_le {H W : ℕ} (active : Fin H × Fin W → Bool) :
    verticalSweepWork active ≤ W * H ^ 2 := by
  unfold verticalSweepWork
  calc
    ∑ j : Fin W, (Finset.univ.filter fun i : Fin H ↦ active (i, j)).card * H
      ≤ ∑ _j : Fin W, H * H := by
        apply Finset.sum_le_sum
        intro j _
        exact Nat.mul_le_mul_right H
          ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin H))
    _ = W * H ^ 2 := by simp [sq]

theorem horizontalSweepWork_le {H W : ℕ} (active : Fin H × Fin W → Bool) :
    horizontalSweepWork active ≤ H * W ^ 2 := by
  unfold horizontalSweepWork
  calc
    ∑ i : Fin H, (Finset.univ.filter fun j : Fin W ↦ active (i, j)).card * W
      ≤ ∑ _i : Fin H, W * W := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.mul_le_mul_right W
          ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin W))
    _ = H * W ^ 2 := by simp [sq]

/-- **Computational complexity bound** (`paper.md:62, 128`): on a square `N × N` lattice
with `n = N²` nodes, `k` half-steps perform at most `k * N³ = k * n * N` (`O(k · n · √n)`)
candidate path-cost evaluations (and `K` full iterations perform at most `2 * K * N³`). -/
theorem anyDijkstra_square_work_bound {N : ℕ} (w : Sym2 (Fin N × Fin N) → ℝ)
    (s : Fin N × Fin N) (k : ℕ) :
    anyDijkstraHalfStepWork w s k ≤ k * (N * N) * N := by
  induction k with
  | zero => simp [anyDijkstraHalfStepWork]
  | succ k ih =>
    rcases k with _ | _ | k
    · have h := verticalSweepWork_le (initState s).upd
      simp only [anyDijkstraHalfStepWork]
      calc
        verticalSweepWork (initState s).upd ≤ N * N ^ 2 := h
        _ = 1 * (N * N) * N := by ring
    · have h := horizontalSweepWork_le
        (fun x ↦ (anyDijkstraHalfStepState w s 1).upd x || decide (x = s))
      simp only [anyDijkstraHalfStepWork] at ih ⊢
      calc
        verticalSweepWork (initState s).upd +
            horizontalSweepWork
              (fun x ↦ (anyDijkstraHalfStepState w s 1).upd x || decide (x = s))
          ≤ 1 * (N * N) * N + N * N ^ 2 := Nat.add_le_add ih h
        _ = 2 * (N * N) * N := by ring
    · simp only [anyDijkstraHalfStepWork]
      have hstep :
          (if Even (k + 2) then
            verticalSweepWork (anyDijkstraHalfStepState w s (k + 2)).upd
          else
            horizontalSweepWork (anyDijkstraHalfStepState w s (k + 2)).upd) ≤ N * N ^ 2 := by
        split_ifs
        · exact verticalSweepWork_le _
        · exact horizontalSweepWork_le _
      calc
        anyDijkstraHalfStepWork w s (k + 2) +
            (if Even (k + 2) then
              verticalSweepWork (anyDijkstraHalfStepState w s (k + 2)).upd
            else
              horizontalSweepWork (anyDijkstraHalfStepState w s (k + 2)).upd)
          ≤ (k + 2) * (N * N) * N + N * N ^ 2 := Nat.add_le_add ih hstep
        _ = (k + 2 + 1) * (N * N) * N := by ring

end Papers.arxiv_2210_15421
