module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Lacmou Zeutouo, Vianney Kengne
   Tchendji, Jean Frederic Myoupo, "Four-splitting based coarse-grained multicomputer parallel
   algorithm for the optimal binary search tree problem", arXiv:2207.06083,
   https://arxiv.org/abs/2207.06083, DOI: https://doi.org/10.1080/17445760.2022.2102168.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06083.Algorithm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity analysis of Algorithm 3 (communication rounds, cost model, and positive regimes)

Formalizes the positive complexity results of Section 4.4 (Theorem 4.1, `main.tex:420–451`) in
Zeutouo, Kengne Tchendji, and Myoupo (`arXiv:2207.06083`), together with the exact Knuth
comparison-count model used in `Refutation.lean` to disprove Theorem 4.1's worst-case
`O(n² / √p)` execution-time claim:

1. **Communication rounds (`O(k √p)` — proved)**: both the exact subblock communication-round
   count `commRoundsExact p k` and the paper's formula `E` (`commRoundsPaperFormula p k`,
   `main.tex:446`) satisfy `≤ 24 k √p` for all `p ≥ 1, k ≥ 1`, with exact relation
   `commRoundsExact p k = commRoundsPaperFormula p k + 1` (accounting for the level-`k`
   transition diagonal).
2. **Exact Knuth comparison-count model & tight `2 n²` upper bound**: formalizes `knuthCellWork`,
   `blockKnuthWork`, `subblockKnuthWork`, `procWorkOnDiag`, `diagParallelWork`, and
   `parallelKnuthTime`, proving `parallelKnuthTime ≤ 2 n²` via
   `Cslib.Algorithms.Lean.OptimalBST.sum_knuth_window_le`.
3. **Positive companion theorems (paper series `D` and bounded-window / uniform instances)**:
   proves the paper's algebraic series `D` (`main.tex:436–439`) satisfies `D ≤ 6 n² / √p`
   uniformly in `k`, and proves that whenever every cell has Knuth window bounded by `W`
   (including the uniform strictly positive distribution `uniformP n, uniformQ n`, where `W = 2`),
   Algorithm 3 runs in `≤ 18 W (n + 1)² / √p` parallel Knuth comparisons under `4 ≤ p`, `1 ≤ k`,
   and `2^k f(p) ≤ n + 1`.

## Main definitions

* `Papers.«arxiv-2207.06083».commRoundsExact`, `Papers.«arxiv-2207.06083».commRoundsPaperFormula`:
  exact and paper-formula communication round counts.
* `Papers.«arxiv-2207.06083».knuthCellWork`, `Papers.«arxiv-2207.06083».blockKnuthWork`,
  `Papers.«arxiv-2207.06083».diagParallelWork`, `Papers.«arxiv-2207.06083».parallelKnuthTime`:
  exact Knuth comparison cost of Algorithm 3.
* `Papers.«arxiv-2207.06083».paperSeriesD`: the algebraic sum `D` from `main.tex:436–439`.
* `Papers.«arxiv-2207.06083».uniformP`, `Papers.«arxiv-2207.06083».uniformQ`: strictly positive
  uniform OBST probability distribution attaining `W = 2`.

## Main results

* `Papers.«arxiv-2207.06083».commRoundsExact_eq_paperFormula_add_one`,
  `Papers.«arxiv-2207.06083».commRoundsExact_le`,
  `Papers.«arxiv-2207.06083».commRoundsPaperFormula_le`: `O(k √p)` communication rounds.
* `Papers.«arxiv-2207.06083».parallelKnuthTime_le_two_mul_sq`: tight `2 n²` upper bound.
* `Papers.«arxiv-2207.06083».paperSeriesD_le`,
  `Papers.«arxiv-2207.06083».parallelKnuthTime_of_bounded_window`,
  `Papers.«arxiv-2207.06083».parallelKnuthTime_uniform_le`: positive companions under the
  paper's block-area series and uniform/bounded-window OBST instances.
-/

public section

namespace Papers.arxiv_2207_06083

open Finset
open Cslib.Algorithms.Lean.OptimalBST

/-! ### Communication rounds (`O(k √p)`, Theorem 4.1 communication bound) -/

/-- Number of subblock communication steps on diagonal `d` (`main.tex:428–431`):
`3` on the first diagonal (`d = 0`), `4` on all other level `< k` diagonals, and `1` on
level-`k` diagonals (or when `k = 0`). -/
def diagSubblockSteps (p k d : ℕ) : ℕ :=
  if k = 0 then 1
  else if d = 0 then 3
  else if d < fParam p / 2 + (k - 1) * ((fParam p + 1) / 2 + 1) then 4
  else 1

/-- Exact total number of subblock communication rounds across all `totalDiagonals p k`
diagonals. -/
def commRoundsExact (p k : ℕ) : ℕ :=
  ∑ d ∈ range (totalDiagonals p k), diagSubblockSteps p k d

/-- Closed-form expression `E` printed on `main.tex:446` for the communication rounds. -/
def commRoundsPaperFormula (p k : ℕ) : ℕ :=
  3 + 4 * (fParam p / 2 - 1) + 4 * (k - 1) * ((fParam p + 1) / 2 + 1) +
    fParam p + fParam p % 2

/-- For `p ≥ 1` and `k ≥ 1`, `commRoundsExact p k = commRoundsPaperFormula p k + 1` (the extra
`1` arises from the transition diagonal at level `k`, where level `k` has `S + β + 1` diagonals
rather than `S + β`). -/
theorem commRoundsExact_eq_paperFormula_add_one {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) :
    commRoundsExact p k = commRoundsPaperFormula p k + 1 := by
  have hS : 2 ≤ fParam p := two_le_fParam hp
  have hk0 : k ≠ 0 := by omega
  set m := fParam p / 2
  set h := (fParam p + 1) / 2
  set A := m + (k - 1) * (h + 1)
  have hm1 : 1 ≤ m := by omega
  have hA1 : 1 ≤ A := by omega
  have h2h : 2 * h = fParam p + fParam p % 2 := by omega
  have htot : totalDiagonals p k = A + (fParam p + fParam p % 2 + 1) := by
    rw [totalDiagonals_eq_split hp hk, h2h]
  unfold commRoundsExact commRoundsPaperFormula
  rw [htot, sum_range_add]
  have hhead : ∑ d ∈ range A, diagSubblockSteps p k d = 3 + 4 * (A - 1) := by
    have hAeq : A = 1 + (A - 1) := by omega
    conv_lhs => rw [hAeq, sum_range_add]
    have h0 : ∑ d ∈ range 1, diagSubblockSteps p k d = 3 := by
      simp [diagSubblockSteps, hk0]
    have hrest : ∑ x ∈ range (A - 1), diagSubblockSteps p k (1 + x) = 4 * (A - 1) := by
      calc ∑ x ∈ range (A - 1), diagSubblockSteps p k (1 + x)
          = ∑ _x ∈ range (A - 1), 4 := by
            refine sum_congr rfl fun x hx ↦ ?_
            rw [mem_range] at hx
            have hlt : 1 + x < fParam p / 2 + (k - 1) * ((fParam p + 1) / 2 + 1) := by
              change 1 + x < A; omega
            simp [diagSubblockSteps, hk0, hlt]
        _ = 4 * (A - 1) := by simp [mul_comm]
    rw [h0, hrest]
  have htail : ∑ x ∈ range (fParam p + fParam p % 2 + 1), diagSubblockSteps p k (A + x) =
      fParam p + fParam p % 2 + 1 := by
    calc ∑ x ∈ range (fParam p + fParam p % 2 + 1), diagSubblockSteps p k (A + x)
        = ∑ _x ∈ range (fParam p + fParam p % 2 + 1), 1 := by
          refine sum_congr rfl fun x _ ↦ ?_
          have hne : A + x ≠ 0 := by omega
          have hge : ¬ (A + x < fParam p / 2 + (k - 1) * ((fParam p + 1) / 2 + 1)) := by
            change ¬ (A + x < A); omega
          simp only [diagSubblockSteps, hk0, hne, hge, ↓reduceIte]
      _ = fParam p + fParam p % 2 + 1 := by simp
  rw [hhead, htail]
  have hmulA : 4 * (A - 1) = 4 * (fParam p / 2 - 1) + 4 * (k - 1) * ((fParam p + 1) / 2 + 1) := by
    have hAsub : A - 1 = (fParam p / 2 - 1) + (k - 1) * ((fParam p + 1) / 2 + 1) := by
      change A - 1 = (m - 1) + (k - 1) * (h + 1); omega
    rw [hAsub]; ring
  rw [hmulA]
  omega

/-- Upper bound `totalDiagonals p k ≤ 6 k √p` for all `p ≥ 1, k ≥ 1`. -/
theorem totalDiagonals_le {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) :
    (totalDiagonals p k : ℝ) ≤ 6 * (k : ℝ) * Real.sqrt (p : ℝ) := by
  have hle_R : (totalDiagonals p k : ℝ) ≤ 2 * (k : ℝ) * (fParam p : ℝ) := by
    exact_mod_cast totalDiagonals_le_two_mul hp hk
  have hf := fParam_le_three_sqrt hp
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/-- **Theorem 4.1 (communication rounds, exact count, `main.tex:421, 443–449`)**:
Algorithm 3 executes at most `24 k √p` subblock communication rounds (`O(k √p)`). -/
theorem commRoundsExact_le {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) :
    (commRoundsExact p k : ℝ) ≤ 24 * (k : ℝ) * Real.sqrt (p : ℝ) := by
  have hstep : ∀ d, diagSubblockSteps p k d ≤ 4 := fun d ↦ by
    unfold diagSubblockSteps; split_ifs <;> omega
  have hnat : commRoundsExact p k ≤ 4 * totalDiagonals p k := by
    unfold commRoundsExact
    calc ∑ d ∈ range (totalDiagonals p k), diagSubblockSteps p k d
        ≤ ∑ _d ∈ range (totalDiagonals p k), 4 := sum_le_sum fun d _ ↦ hstep d
      _ = 4 * totalDiagonals p k := by simp [mul_comm]
  have hR : (commRoundsExact p k : ℝ) ≤ 4 * (totalDiagonals p k : ℝ) := by exact_mod_cast hnat
  linarith [totalDiagonals_le hp hk]

/-- **Theorem 4.1 (communication rounds, paper formula `E`, `main.tex:446–447`)**:
`E(p, k) ≤ 24 k √p` for all `p ≥ 1, k ≥ 1`. -/
theorem commRoundsPaperFormula_le {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) :
    (commRoundsPaperFormula p k : ℝ) ≤ 24 * (k : ℝ) * Real.sqrt (p : ℝ) := by
  have hle : commRoundsPaperFormula p k ≤ commRoundsExact p k := by
    rw [commRoundsExact_eq_paperFormula_add_one hp hk]; omega
  have hR : (commRoundsPaperFormula p k : ℝ) ≤ (commRoundsExact p k : ℝ) := by exact_mod_cast hle
  exact hR.trans (commRoundsExact_le hp hk)

/-! ### Exact Knuth comparison-count model for Algorithm 3 -/

section CostModel

variable {β : Type*} [AddCommMonoid β] [LinearOrder β]

/-- Exact number of candidate roots scanned by Knuth's window for cell `(i, j)` (`main.tex:191`):
`Cut[i + 1, j] - Cut[i, j - 1] + 1` when `i + 1 < j`, `1` when `j = i + 1`, and `0` for `j ≤ i`. -/
def knuthCellWork (w : ℕ → ℕ → β) (i j : ℕ) : ℕ :=
  if i + 1 < j then optRoot w (i + 1) j - optRoot w i (j - 1) + 1
  else if i < j then 1
  else 0

theorem knuthCellWork_of_succ_lt (w : ℕ → ℕ → β) {i j : ℕ} (h : i + 1 < j) :
    knuthCellWork w i j = optRoot w (i + 1) j - optRoot w i (j - 1) + 1 := by
  unfold knuthCellWork
  simp [h]

/-- Total Knuth comparison work performed inside a rectangular slice `[r0, r1) × [c0, c1)`. -/
def rectKnuthWork (w : ℕ → ℕ → β) (r0 r1 c0 c1 : ℕ) : ℕ :=
  ∑ i ∈ Ico r0 r1, ∑ j ∈ Ico c0 c1, if i < j then knuthCellWork w i j else 0

/-- Total Knuth comparison work performed by the single processor evaluating block `b`. -/
def blockKnuthWork (w : ℕ → ℕ → β) (n p : ℕ) (b : PartBlock) : ℕ :=
  rectKnuthWork w (b.rowStart n p) (b.rowEnd n p) (b.colStart n p) (b.colEnd n p)

/-- Knuth comparison work of a single subblock `s ∈ {LL, LU, RL, RU}` of block `b`. -/
def subblockKnuthWork (w : ℕ → ℕ → β) (n p : ℕ) (b : PartBlock) (s : SubblockKind) : ℕ :=
  let r0 := b.rowStart n p
  let r1 := b.rowEnd n p
  let c0 := b.colStart n p
  let c1 := b.colEnd n p
  let rMid := gridPt n p (b.level + 1) (2 * b.row + 1)
  let cMid := gridPt n p (b.level + 1) (2 * b.col + 1)
  match s with
  | .LL => rectKnuthWork w rMid r1 c0 cMid
  | .LU => rectKnuthWork w r0 rMid c0 cMid
  | .RL => rectKnuthWork w rMid r1 cMid c1
  | .RU => rectKnuthWork w r0 rMid cMid c1

/-- A single row's Knuth work inside block `b` lower-bounds `blockKnuthWork w n p b`. -/
theorem sum_row_le_blockKnuthWork (w : ℕ → ℕ → β) (n p i : ℕ) {b : PartBlock}
    (hi : i ∈ Ico (b.rowStart n p) (b.rowEnd n p)) :
    (∑ j ∈ Ico (b.colStart n p) (b.colEnd n p), if i < j then knuthCellWork w i j else 0) ≤
      blockKnuthWork w n p b := by
  unfold blockKnuthWork rectKnuthWork
  exact single_le_sum (f := fun r ↦ ∑ j ∈ Ico (b.colStart n p) (b.colEnd n p),
    if r < j then knuthCellWork w r j else 0) (fun _ _ ↦ Nat.zero_le _) hi

/-- A block's Knuth comparison work is the exact sum of its four subblocks' work. -/
theorem blockKnuthWork_eq_sum_subblocks (w : ℕ → ℕ → β) (n p : ℕ) (b : PartBlock) :
    blockKnuthWork w n p b =
      subblockKnuthWork w n p b .LL + subblockKnuthWork w n p b .LU +
      subblockKnuthWork w n p b .RL + subblockKnuthWork w n p b .RU := by
  have hr0 := b.rowStart_le_mid n p
  have hr1 := b.mid_le_rowEnd n p
  have hc0 := b.colStart_le_mid n p
  have hc1 := b.mid_le_colEnd n p
  unfold blockKnuthWork subblockKnuthWork rectKnuthWork
  dsimp only
  rw [← sum_Ico_consecutive _ hr0 hr1]
  have hcol : ∀ a b', ∑ i ∈ Ico a b', ∑ j ∈ Ico (b.colStart n p) (b.colEnd n p),
      (if i < j then knuthCellWork w i j else 0) =
      (∑ i ∈ Ico a b', ∑ j ∈ Ico (b.colStart n p) (gridPt n p (b.level + 1) (2 * b.col + 1)),
        if i < j then knuthCellWork w i j else 0) +
      (∑ i ∈ Ico a b', ∑ j ∈ Ico (gridPt n p (b.level + 1) (2 * b.col + 1)) (b.colEnd n p),
        if i < j then knuthCellWork w i j else 0) := fun a b' ↦ by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ (sum_Ico_consecutive _ hc0 hc1).symm
  rw [hcol, hcol]
  omega

/-- Starting global index in `allBlocks p k` for diagonal `d`. -/
def diagBlockOffset (p k d : ℕ) : ℕ :=
  ((List.range d).map fun d' ↦ (blocksOnDiag p k d').length).sum

/-- Total Knuth comparison work assigned to processor `q` on diagonal `d` under the snake-like
cyclic mapping (`main.tex:345`). -/
def procWorkOnDiag (w : ℕ → ℕ → β) (n p k : ℕ) (hp : 0 < p) (d : ℕ) (q : Fin p) : ℕ :=
  (((blocksOnDiag p k d).zipIdx (diagBlockOffset p k d)).filter
    fun x ↦ blockProcessor p hp x.2 = q).foldl
    (fun acc x ↦ acc + blockKnuthWork w n p x.1) 0

/-- Parallel computation time of diagonal round `d`: the maximum local Knuth work among all `p`
processors on diagonal `d`. -/
def diagParallelWork (w : ℕ → ℕ → β) (n p k : ℕ) (hp : 0 < p) (d : ℕ) : ℕ :=
  Finset.univ.sup (procWorkOnDiag w n p k hp d)

/-- Total parallel Knuth execution time of Algorithm 3 summed across all sequential diagonal
rounds `d = 0, …, totalDiagonals p k - 1`. -/
def parallelKnuthTime (w : ℕ → ℕ → β) (n p k : ℕ) (hp : 0 < p) : ℕ :=
  ∑ d ∈ range (totalDiagonals p k), diagParallelWork w n p k hp d

/-- Pointwise diagonal lower bounds sum to a lower bound on `parallelKnuthTime`. -/
theorem sum_le_parallelKnuthTime (w : ℕ → ℕ → β) (n p k : ℕ) (hp : 0 < p) (f : ℕ → ℕ)
    (hf : ∀ d ∈ range (totalDiagonals p k), f d ≤ diagParallelWork w n p k hp d) :
    ∑ d ∈ range (totalDiagonals p k), f d ≤ parallelKnuthTime w n p k hp :=
  sum_le_sum hf

private theorem foldl_add_eq_sum {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ), l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum
  | [], init => by simp
  | x :: l, init => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, foldl_add_eq_sum f l]
    omega

private theorem le_sum_map_of_mem {α : Type*} (f : α → ℕ) :
    ∀ {l : List α} {x : α}, x ∈ l → f x ≤ (l.map f).sum
  | [], _, hx => nomatch hx
  | y :: l, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hm
    · simp
    · exact (le_sum_map_of_mem f hm).trans (by simp)

private theorem sum_map_filter_le {α : Type*} (f : α → ℕ) (P : α → Bool) :
    ∀ (l : List α), ((l.filter P).map f).sum ≤ (l.map f).sum
  | [] => by simp
  | x :: l => by
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs
    · simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add_left (sum_map_filter_le f P l) _
    · exact (sum_map_filter_le f P l).trans (Nat.le_add_left _ _)

private theorem sum_range_eq_list_sum (f : ℕ → ℕ) :
    ∀ m, ∑ d ∈ range m, f d = ((List.range m).map f).sum
  | 0 => by simp
  | m + 1 => by
    rw [sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, sum_range_eq_list_sum f m]

private theorem mem_zipIdx_of_mem {α : Type*} :
    ∀ (l : List α) (off : ℕ) {x : α}, x ∈ l → ∃ idx, (x, idx) ∈ l.zipIdx off
  | [], _, _, hx => nomatch hx
  | y :: l, off, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hm
    · exact ⟨off, List.mem_cons_self ..⟩
    · obtain ⟨idx, hidx⟩ := mem_zipIdx_of_mem l (off + 1) hm
      exact ⟨idx, List.mem_cons_of_mem _ hidx⟩

private theorem map_fst_zipIdx {α : Type*} :
    ∀ (l : List α) (off : ℕ), (l.zipIdx off).map Prod.fst = l
  | [], _ => rfl
  | _ :: l, off => by simp [List.zipIdx_cons, map_fst_zipIdx l (off + 1)]

/-- Any single block `b` on diagonal `d` lower-bounds the parallel work of diagonal `d`. -/
theorem blockKnuthWork_le_diagParallelWork (w : ℕ → ℕ → β) (n p k : ℕ) (hp : 0 < p) (d : ℕ)
    {b : PartBlock} (hb : b ∈ blocksOnDiag p k d) :
    blockKnuthWork w n p b ≤ diagParallelWork w n p k hp d := by
  obtain ⟨idx, hmem⟩ := mem_zipIdx_of_mem (blocksOnDiag p k d) (diagBlockOffset p k d) hb
  let q : Fin p := blockProcessor p hp idx
  have hfilt : (b, idx) ∈ ((blocksOnDiag p k d).zipIdx (diagBlockOffset p k d)).filter
      (fun x ↦ blockProcessor p hp x.2 = q) := by
    rw [List.mem_filter]
    exact ⟨hmem, decide_eq_true rfl⟩
  calc blockKnuthWork w n p b
      ≤ ((((blocksOnDiag p k d).zipIdx (diagBlockOffset p k d)).filter
          fun x ↦ blockProcessor p hp x.2 = q).map (fun x ↦ blockKnuthWork w n p x.1)).sum :=
        le_sum_map_of_mem (fun x ↦ blockKnuthWork w n p x.1) hfilt
    _ = procWorkOnDiag w n p k hp d q := by
        unfold procWorkOnDiag
        rw [foldl_add_eq_sum, zero_add]
    _ ≤ diagParallelWork w n p k hp d :=
        Finset.le_sup (f := procWorkOnDiag w n p k hp d) (Finset.mem_univ q)

/-- The parallel work of diagonal `d` is at most the sum of block works on diagonal `d`. -/
theorem diagParallelWork_le_sum (w : ℕ → ℕ → β) (n p k : ℕ) (hp : 0 < p) (d : ℕ) :
    diagParallelWork w n p k hp d ≤
      ((blocksOnDiag p k d).map (blockKnuthWork w n p)).sum := by
  refine Finset.sup_le fun q _ ↦ ?_
  unfold procWorkOnDiag
  rw [foldl_add_eq_sum, zero_add]
  have h1 := sum_map_filter_le (fun x : PartBlock × ℕ ↦ blockKnuthWork w n p x.1)
    (fun x ↦ decide (blockProcessor p hp x.2 = q))
    ((blocksOnDiag p k d).zipIdx (diagBlockOffset p k d))
  have hmap : (((blocksOnDiag p k d).zipIdx (diagBlockOffset p k d)).map
      (fun x ↦ blockKnuthWork w n p x.1)) =
      (blocksOnDiag p k d).map (blockKnuthWork w n p) := by
    rw [show (fun x : PartBlock × ℕ ↦ blockKnuthWork w n p x.1) =
        blockKnuthWork w n p ∘ Prod.fst from rfl, ← List.map_map, map_fst_zipIdx]
  rwa [hmap] at h1

private theorem filter_zipIdx_mod_length_le_one {α : Type*} (p : ℕ) (q : Fin p) :
    ∀ (l : List α) (off : ℕ), l.length ≤ p →
      ((l.zipIdx off).filter fun x ↦ decide (x.2 % p = q.1)).length ≤ 1 := by
  intro l off hlen
  have hnodup : ∀ x ∈ (l.zipIdx off).filter (fun x ↦ decide (x.2 % p = q.1)),
      ∀ y ∈ (l.zipIdx off).filter (fun x ↦ decide (x.2 % p = q.1)), x.2 = y.2 := by
    intro x hx y hy
    rw [List.mem_filter, decide_eq_true_eq] at hx hy
    have hx_b := List.mem_zipIdx hx.1
    have hy_b := List.mem_zipIdx hy.1
    have hq1 := Nat.div_add_mod x.2 p
    have hq2 := Nat.div_add_mod y.2 p
    have hlt1 : x.2 < off + p := by omega
    have hlt2 : y.2 < off + p := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiv_lt : x.2 / p < y.2 / p := by
        by_contra hge
        have : y.2 / p ≤ x.2 / p := by omega
        have := Nat.mul_le_mul_left p this
        omega
      have : x.2 / p + 1 ≤ y.2 / p := hdiv_lt
      have := Nat.mul_le_mul_left p this
      nlinarith
    · have hdiv_lt : y.2 / p < x.2 / p := by
        by_contra hge
        have : x.2 / p ≤ y.2 / p := by omega
        have := Nat.mul_le_mul_left p this
        omega
      have : y.2 / p + 1 ≤ x.2 / p := hdiv_lt
      have := Nat.mul_le_mul_left p this
      nlinarith
  have hnd_idx : ((l.zipIdx off).map Prod.snd).Nodup := by
    have : (l.zipIdx off).map Prod.snd = List.range' off l.length := by
      induction l generalizing off with
      | nil => rfl
      | cons _ tl ih => simp [List.zipIdx_cons, List.range'_succ]
    rw [this]
    exact List.nodup_range'
  have hnd_filt : (((l.zipIdx off).filter fun x ↦ decide (x.2 % p = q.1)).map Prod.snd).Nodup :=
    hnd_idx.sublist ((List.filter_sublist).map Prod.snd)
  set F := (l.zipIdx off).filter fun x ↦ decide (x.2 % p = q.1)
  cases hF : F with
  | nil => simp
  | cons a tl =>
    cases htl : tl with
    | nil => simp
    | cons b rest =>
      rw [hF, htl] at hnd_filt
      have hab : a.2 = b.2 :=
        hnodup a (by rw [hF]; exact List.mem_cons_self ..)
          b (by rw [hF, htl]; exact List.mem_cons_of_mem a (List.mem_cons_self ..))
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, hab, true_or, not_true_eq_false,
        false_and] at hnd_filt

/-- For `p ≥ 4`, every processor owns at most one block on diagonal `d`, so if every block on
diagonal `d` has Knuth work at most `M`, then `diagParallelWork ≤ M`. -/
theorem diagParallelWork_le_of_forall_le (w : ℕ → ℕ → β) (n p k : ℕ) (hp : 4 ≤ p) (d M : ℕ)
    (hM : ∀ b ∈ blocksOnDiag p k d, blockKnuthWork w n p b ≤ M) :
    diagParallelWork w n p k (by omega) d ≤ M := by
  refine Finset.sup_le fun q _ ↦ ?_
  unfold procWorkOnDiag
  rw [foldl_add_eq_sum, zero_add]
  have hlen : ((blocksOnDiag p k d).zipIdx (diagBlockOffset p k d) |>.filter
      fun x ↦ decide (blockProcessor p (by omega) x.2 = q)).length ≤ 1 := by
    have hfeq : (fun x : PartBlock × ℕ ↦ decide (blockProcessor p (by omega) x.2 = q)) =
        (fun x ↦ decide (x.2 % p = q.1)) := by
      funext x; simp [Fin.ext_iff]
    rw [hfeq]
    exact filter_zipIdx_mod_length_le_one p q _ _ (blocksOnDiag_length_le_p hp)
  set F := ((blocksOnDiag p k d).zipIdx (diagBlockOffset p k d)).filter
    fun x ↦ decide (blockProcessor p (by omega) x.2 = q)
  cases hF : F with
  | nil => simp
  | cons a tl =>
    have hFlen : (a :: tl).length ≤ 1 := hF ▸ hlen
    have htl : tl = [] :=
      List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hFlen; omega)
    subst htl
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have ha : a ∈ (blocksOnDiag p k d).zipIdx (diagBlockOffset p k d) :=
      (List.mem_filter.1 (hF ▸ List.mem_cons_self ..)).1
    have hba : a.1 ∈ blocksOnDiag p k d := by
      have : a.1 ∈ ((blocksOnDiag p k d).zipIdx (diagBlockOffset p k d)).map Prod.fst :=
        List.mem_map_of_mem ha
      rwa [map_fst_zipIdx] at this
    exact hM a.1 hba

/-! ### Tight `2 n²` worst-case upper bound -/

private def cellInBlock (n p : ℕ) (b : PartBlock) (i j : ℕ) : Bool :=
  decide (b.rowStart n p ≤ i ∧ i < b.rowEnd n p ∧ b.colStart n p ≤ j ∧ j < b.colEnd n p)

private theorem cellInBlock_eq_true_iff (n p : ℕ) (b : PartBlock) (i j : ℕ) :
    cellInBlock n p b i j = true ↔ b.ContainsCell n p i j := by
  unfold cellInBlock
  rw [decide_eq_true_eq, PartBlock.containsCell_iff]

private theorem sum_blockKnuthWork_le_total (w : ℕ → ℕ → β) (n : ℕ) {p k : ℕ} (hp : 1 ≤ p) :
    ∀ (L : List PartBlock), L.Nodup → (∀ b ∈ L, b.IsValid p k) →
      (L.map (blockKnuthWork w n p)).sum ≤
        ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
          if (L.any fun b ↦ cellInBlock n p b i j) && decide (i < j) then
            knuthCellWork w i j else 0
  | [], _, _ => by simp
  | b :: L, hnd, hval => by
    rw [List.nodup_cons] at hnd
    have hb := hval b (List.mem_cons_self ..)
    have ih := sum_blockKnuthWork_le_total w n hp L hnd.2
      (fun b' hb' ↦ hval b' (List.mem_cons_of_mem b hb'))
    have hbrep : blockKnuthWork w n p b =
        ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
          if cellInBlock n p b i j && decide (i < j) then knuthCellWork w i j else 0 := by
      unfold blockKnuthWork rectKnuthWork
      have hr : b.rowEnd n p ≤ n + 1 := b.rowEnd_le_top n p
      have hc : b.colEnd n p ≤ n + 1 := b.colEnd_le_top n p
      have hfilt_r : (range (n + 1)).filter (· ∈ Ico (b.rowStart n p) (b.rowEnd n p)) =
          Ico (b.rowStart n p) (b.rowEnd n p) := by
        ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
      have hfilt_c : (range (n + 1)).filter (· ∈ Ico (b.colStart n p) (b.colEnd n p)) =
          Ico (b.colStart n p) (b.colEnd n p) := by
        ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [← hfilt_r, sum_filter]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hri : i ∈ Ico (b.rowStart n p) (b.rowEnd n p)
      · simp only [hri, ↓reduceIte]
        rw [← hfilt_c, sum_filter]
        refine sum_congr rfl fun j _ ↦ ?_
        simp only [mem_Ico] at hri
        by_cases hcj : j ∈ Ico (b.colStart n p) (b.colEnd n p)
        · simp only [hcj, ↓reduceIte]
          rw [mem_Ico] at hcj
          have hcb : cellInBlock n p b i j = true :=
            (cellInBlock_eq_true_iff n p b i j).2
              (PartBlock.containsCell_iff.2 ⟨hri.1, hri.2, hcj.1, hcj.2⟩)
          by_cases hij : i < j <;> simp [hcb, hij]
        · simp only [hcj, ↓reduceIte]
          have hcb : cellInBlock n p b i j = false := by
            cases h : cellInBlock n p b i j
            · rfl
            · have hcc := PartBlock.containsCell_iff.1 ((cellInBlock_eq_true_iff n p b i j).1 h)
              exact absurd (mem_Ico.2 ⟨hcc.2.2.1, hcc.2.2.2⟩) hcj
          simp [hcb]
      · simp only [hri, ↓reduceIte]
        symm
        refine sum_eq_zero fun j _ ↦ ?_
        have hcb : cellInBlock n p b i j = false := by
          cases h : cellInBlock n p b i j
          · rfl
          · have hcc := PartBlock.containsCell_iff.1 ((cellInBlock_eq_true_iff n p b i j).1 h)
            exact absurd (mem_Ico.2 ⟨hcc.1, hcc.2.1⟩) hri
        simp [hcb]
    simp only [List.map_cons, List.sum_cons]
    calc blockKnuthWork w n p b + (L.map (blockKnuthWork w n p)).sum
        ≤ (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
            if cellInBlock n p b i j && decide (i < j) then knuthCellWork w i j else 0) +
          (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
            if (L.any fun b' ↦ cellInBlock n p b' i j) && decide (i < j) then
              knuthCellWork w i j else 0) := by
          rw [hbrep]; exact Nat.add_le_add_left ih _
      _ = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
            ((if cellInBlock n p b i j && decide (i < j) then knuthCellWork w i j else 0) +
             (if (L.any fun b' ↦ cellInBlock n p b' i j) && decide (i < j) then
                knuthCellWork w i j else 0)) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun i _ ↦ (sum_add_distrib).symm
      _ ≤ ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
            if ((b :: L).any fun b' ↦ cellInBlock n p b' i j) && decide (i < j) then
              knuthCellWork w i j else 0 := by
          refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ ?_
          rw [mem_range] at hi hj
          simp only [List.any_cons]
          rcases Bool.eq_false_or_eq_true (cellInBlock n p b i j) with hcb | hcb
          · by_cases hij : i < j
            · have hany : (L.any fun b' ↦ cellInBlock n p b' i j) = false := by
                cases hL : L.any (fun b' ↦ cellInBlock n p b' i j)
                · rfl
                · obtain ⟨b', hb'L, hb'c⟩ := List.any_eq_true.1 hL
                  have hcc1 := (cellInBlock_eq_true_iff n p b i j).1 hcb
                  have hcc2 := (cellInBlock_eq_true_iff n p b' i j).1 hb'c
                  have heq : b = b' :=
                    (existsUnique_block_of_cell n hp hij.le (by omega)).unique
                      ⟨hb, hcc1⟩ ⟨hval b' (List.mem_cons_of_mem b hb'L), hcc2⟩
                  exact absurd (heq ▸ hb'L) hnd.1
              simp [hcb, hij, hany]
            · simp [hcb, hij]
          · simp [hcb]

/-- **Tight `2 n²` worst-case upper bound**: for any interval weight `w` satisfying the quadrangle
inequality and interval monotonicity, Algorithm 3 performs at most `2 n²` total parallel Knuth
comparisons. -/
theorem parallelKnuthTime_le_two_mul_sq [IsOrderedCancelAddMonoid β] {w : ℕ → ℕ → β}
    (hqi : QuadrangleIneq w) (hmono : MonotoneOnIntervals w) (n : ℕ) {p k : ℕ} (hp : 0 < p) :
    parallelKnuthTime w n p k hp ≤ 2 * n ^ 2 := by
  have h1 : parallelKnuthTime w n p k hp ≤ ((allBlocks p k).map (blockKnuthWork w n p)).sum := by
    unfold parallelKnuthTime
    rw [sum_map_allBlocks, ← sum_range_eq_list_sum]
    refine sum_le_sum fun d _ ↦ diagParallelWork_le_sum w n p k hp d
  have hval : ∀ b ∈ allBlocks p k, b.IsValid p k :=
    fun b hb ↦ (mem_allBlocks_iff hp b).1 hb
  have h2 := sum_blockKnuthWork_le_total w n hp (allBlocks p k) (allBlocks_nodup hp) hval
  have h3 : (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
      if ((allBlocks p k).any fun b ↦ cellInBlock n p b i j) && decide (i < j) then
        knuthCellWork w i j else 0) ≤
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), if i < j then knuthCellWork w i j else 0 := by
    refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
    by_cases hij : i < j <;> simp [hij]
    split_ifs <;> omega
  have h4 : (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
      if i < j then knuthCellWork w i j else 0) =
      ∑ d ∈ range n, ∑ i ∈ range (n + 1 - (d + 1)), knuthCellWork w i (i + (d + 1)) := by
    have hinner : ∀ i ∈ range (n + 1),
        (∑ j ∈ range (n + 1), if i < j then knuthCellWork w i j else 0) =
        ∑ d ∈ range (n - i), knuthCellWork w i (i + (d + 1)) := fun i hi ↦ by
      rw [mem_range] at hi
      have hsplit : n + 1 = (i + 1) + (n - i) := by omega
      rw [hsplit, sum_range_add]
      have hlo : ∑ j ∈ range (i + 1), (if i < j then knuthCellWork w i j else 0) = 0 :=
        sum_eq_zero fun j hj ↦ by rw [mem_range] at hj; exact ite_eq_right (by omega)
      rw [hlo, zero_add]
      refine sum_congr rfl fun d _ ↦ ?_
      have heq : i + 1 + d = i + (d + 1) := by omega
      simp [heq]
    rw [sum_congr rfl hinner]
    have hswap : ∀ m : ℕ, (∑ i ∈ range (m + 1), ∑ d ∈ range (m - i),
        knuthCellWork w i (i + (d + 1))) =
        ∑ d ∈ range m, ∑ i ∈ range (m + 1 - (d + 1)), knuthCellWork w i (i + (d + 1)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, Nat.sub_self, range_zero, sum_empty, add_zero]
        have hstep : ∀ i ∈ range (m + 1),
            ∑ d ∈ range (m + 1 - i), knuthCellWork w i (i + (d + 1)) =
            (∑ d ∈ range (m - i), knuthCellWork w i (i + (d + 1))) +
              knuthCellWork w i (m + 1) := fun i hi ↦ by
          rw [mem_range] at hi
          have hsub : m + 1 - i = (m - i) + 1 := by omega
          rw [hsub, sum_range_succ]
          congr 1
          have : i + (m - i + 1) = m + 1 := by omega
          rw [this]
        rw [sum_congr rfl hstep, sum_add_distrib, ih]
        conv_rhs => rw [sum_range_succ]
        have hlast : ∑ i ∈ range (m + 1 + 1 - (m + 1)),
            knuthCellWork w i (i + (m + 1)) = knuthCellWork w 0 (m + 1) := by
          have : m + 1 + 1 - (m + 1) = 1 := by omega
          rw [this, sum_range_one, zero_add]
        rw [hlast]
        have hrhs : ∀ d ∈ range m,
            ∑ i ∈ range (m + 1 + 1 - (d + 1)), knuthCellWork w i (i + (d + 1)) =
            (∑ i ∈ range (m + 1 - (d + 1)), knuthCellWork w i (i + (d + 1))) +
              knuthCellWork w (m - d) (m + 1) := fun d hd ↦ by
          rw [mem_range] at hd
          have hsub : m + 1 + 1 - (d + 1) = (m + 1 - (d + 1)) + 1 := by omega
          rw [hsub, sum_range_succ]
          congr 1
          have h1' : m + 1 - (d + 1) = m - d := by omega
          have h2' : m - d + (d + 1) = m + 1 := by omega
          rw [h1', h2']
        rw [sum_congr rfl hrhs, sum_add_distrib]
        have hrev : (∑ d ∈ range m, knuthCellWork w (m - d) (m + 1)) +
            knuthCellWork w 0 (m + 1) =
            ∑ i ∈ range (m + 1), knuthCellWork w i (m + 1) := by
          conv_rhs => rw [sum_range_succ']
          have hbij : ∑ d ∈ range m, knuthCellWork w (m - d) (m + 1) =
              ∑ i ∈ range m, knuthCellWork w (i + 1) (m + 1) := by
            refine sum_nbij (fun d ↦ m - 1 - d) ?_ ?_ ?_ ?_
            · intro d hd; rw [mem_range] at hd ⊢; omega
            · intro a ha b hb hab; rw [mem_coe, mem_range] at ha hb; dsimp only at hab; omega
            · intro i hi; rw [mem_coe, mem_range] at hi
              exact ⟨m - 1 - i, by rw [mem_coe, mem_range]; omega, by dsimp only; omega⟩
            · intro d hd; rw [mem_range] at hd
              have : m - d = m - 1 - d + 1 := by omega
              rw [this]
          rw [hbij]
        omega
    exact hswap n
  have h5 : (∑ d ∈ range n, ∑ i ∈ range (n + 1 - (d + 1)),
      knuthCellWork w i (i + (d + 1))) ≤ 2 * n ^ 2 := by
    let Topt : Table β := fun a b ↦ ⟨optCost w a b, optRoot w a b⟩
    have hdiag : ∀ d ∈ range n,
        ∑ i ∈ range (n + 1 - (d + 1)), knuthCellWork w i (i + (d + 1)) ≤ 2 * n := fun d _ ↦ by
      have hT : Agrees w n d Topt := fun _ _ _ _ ↦ rfl
      have htel := sum_knuth_window_le hqi hmono hT
      have hEq : ∀ i ∈ range (n + 1 - (d + 1)),
          knuthCellWork w i (i + (d + 1)) =
            (Window.knuth : Window β).hi Topt i (i + (d + 1)) -
              (Window.knuth : Window β).lo Topt i (i + (d + 1)) + 1 := fun i _ ↦ by
        unfold knuthCellWork
        simp only [Window.knuth, Topt]
        split_ifs <;> omega
      rw [sum_congr rfl hEq]
      exact htel
    calc ∑ d ∈ range n, ∑ i ∈ range (n + 1 - (d + 1)), knuthCellWork w i (i + (d + 1))
        ≤ ∑ _d ∈ range n, 2 * n := sum_le_sum hdiag
      _ = 2 * n ^ 2 := by simp [sq]; ring
  omega

end CostModel

/-! ### Positive companions: paper's algebraic series `D` and uniform/bounded-window bound -/

/-- Literal algebraic series `D` from the proof of Theorem 4.1 (`main.tex:436–439`). -/
noncomputable def paperSeriesD (n p k : ℕ) : ℝ :=
  let S := fParam p
  let β := S % 2
  (3 : ℝ) * ((n : ℝ) ^ 2 / (4 * (p : ℝ))) +
  4 * ((S / 2 - 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2 / (4 * (p : ℝ))) +
  (∑ l ∈ Ico 1 k, 4 * (((S + 1) / 2 + 1 : ℕ) : ℝ) *
    ((n : ℝ) ^ 2 / ((4 : ℝ) ^ (l + 1) * (p : ℝ)))) +
  (((S + 1) / 2 + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2 / ((4 : ℝ) ^ k * (p : ℝ))) +
  ((S + β : ℕ) : ℝ) * ((n : ℝ) ^ 2 / ((4 : ℝ) ^ k * (p : ℝ)))

private theorem geom_four_sum_le : ∀ m : ℕ, ∑ l ∈ range m, ((1 : ℝ) / 4) ^ l ≤ 4 / 3
  | 0 => by simp; norm_num
  | m + 1 => by
    have ih := geom_four_sum_le m
    have hstep : ∑ l ∈ range (m + 1), ((1 : ℝ) / 4) ^ l =
        1 + (1 / 4 : ℝ) * ∑ l ∈ range m, ((1 : ℝ) / 4) ^ l := by
      rw [sum_range_succ', pow_zero, mul_sum, add_comm]
      congr 1
      refine sum_congr rfl fun l _ ↦ ?_
      rw [pow_succ']
    rw [hstep]
    linarith

private theorem sum_inv_four_pow_Ico_le (k : ℕ) :
    ∑ l ∈ Ico 1 k, (1 : ℝ) / (4 : ℝ) ^ (l + 1) ≤ 1 / 12 := by
  by_cases hk : k ≤ 1
  · have hemp : Ico 1 k = ∅ := Ico_eq_empty (by omega)
    rw [hemp, sum_empty]
    norm_num
  · have hshift : ∑ l ∈ Ico 1 k, (1 : ℝ) / (4 : ℝ) ^ (l + 1) =
        (1 / 16 : ℝ) * ∑ j ∈ range (k - 1), ((1 : ℝ) / 4) ^ j := by
      rw [mul_sum]
      refine sum_nbij (fun l ↦ l - 1) ?_ ?_ ?_ ?_
      · intro l hl; rw [mem_Ico] at hl; rw [mem_range]; omega
      · intro a ha b hb hab; rw [mem_coe, mem_Ico] at ha hb; dsimp only at hab; omega
      · intro j hj; rw [mem_coe, mem_range] at hj
        exact ⟨j + 1, by rw [mem_coe, mem_Ico]; omega, by dsimp only; omega⟩
      · intro l hl
        rw [mem_Ico] at hl
        have hl1 : l + 1 = (l - 1) + 2 := by omega
        rw [hl1, pow_add, one_div_pow]
        norm_num
    rw [hshift]
    linarith [geom_four_sum_le (k - 1)]

/-- **Positive companion 1 (`main.tex:436–440`)**: the paper's algebraic series `D(n, p, k)`
satisfies `D(n, p, k) ≤ 6 n² / √p` for all `n`, `p ≥ 1`, `k ≥ 1`, with constant `6` independent
of `k`. -/
theorem paperSeriesD_le {n p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) :
    paperSeriesD n p k ≤ 6 * (n : ℝ) ^ 2 / Real.sqrt (p : ℝ) := by
  have hS : 2 ≤ fParam p := two_le_fParam hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 hp_pos
  have hnsq_nn : (0 : ℝ) ≤ (n : ℝ) ^ 2 / (p : ℝ) := by positivity
  have hS_le : (fParam p : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := fParam_le_three_sqrt hp
  have h4k_ge : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
    calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
      _ ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hterm1 : (3 : ℝ) * ((n : ℝ) ^ 2 / (4 * (p : ℝ))) +
      4 * ((fParam p / 2 - 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2 / (4 * (p : ℝ))) ≤
      (fParam p : ℝ) / 2 * ((n : ℝ) ^ 2 / (p : ℝ)) := by
    have hcoeff : (3 : ℝ) / 4 + ((fParam p / 2 - 1 : ℕ) : ℝ) ≤ (fParam p : ℝ) / 2 := by
      have : 2 * (fParam p / 2 - 1) + 2 ≤ fParam p := by omega
      have hR : (2 : ℝ) * ((fParam p / 2 - 1 : ℕ) : ℝ) + 2 ≤ (fParam p : ℝ) := by
        exact_mod_cast this
      linarith
    have hrew : (3 : ℝ) * ((n : ℝ) ^ 2 / (4 * (p : ℝ))) +
        4 * ((fParam p / 2 - 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2 / (4 * (p : ℝ))) =
        ((3 : ℝ) / 4 + ((fParam p / 2 - 1 : ℕ) : ℝ)) * ((n : ℝ) ^ 2 / (p : ℝ)) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hcoeff hnsq_nn
  have hterm2 : (∑ l ∈ Ico 1 k, 4 * (((fParam p + 1) / 2 + 1 : ℕ) : ℝ) *
      ((n : ℝ) ^ 2 / ((4 : ℝ) ^ (l + 1) * (p : ℝ)))) ≤
      (fParam p : ℝ) / 3 * ((n : ℝ) ^ 2 / (p : ℝ)) := by
    have hfac : (∑ l ∈ Ico 1 k, 4 * (((fParam p + 1) / 2 + 1 : ℕ) : ℝ) *
        ((n : ℝ) ^ 2 / ((4 : ℝ) ^ (l + 1) * (p : ℝ)))) =
        (4 * (((fParam p + 1) / 2 + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2 / (p : ℝ))) *
          ∑ l ∈ Ico 1 k, (1 : ℝ) / (4 : ℝ) ^ (l + 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun l _ ↦ by ring
    rw [hfac]
    have hsum := sum_inv_four_pow_Ico_le k
    have hc : (((fParam p + 1) / 2 + 1 : ℕ) : ℝ) ≤ (fParam p : ℝ) := by
      have : (fParam p + 1) / 2 + 1 ≤ fParam p := by omega
      exact_mod_cast this
    have hnn : 0 ≤ 4 * (((fParam p + 1) / 2 + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2 / (p : ℝ)) := by
      positivity
    calc (4 * (((fParam p + 1) / 2 + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2 / (p : ℝ))) *
            ∑ l ∈ Ico 1 k, (1 : ℝ) / (4 : ℝ) ^ (l + 1)
        ≤ (4 * (((fParam p + 1) / 2 + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2 / (p : ℝ))) * (1 / 12) :=
          mul_le_mul_of_nonneg_left hsum hnn
      _ = (((fParam p + 1) / 2 + 1 : ℕ) : ℝ) / 3 * ((n : ℝ) ^ 2 / (p : ℝ)) := by ring
      _ ≤ (fParam p : ℝ) / 3 * ((n : ℝ) ^ 2 / (p : ℝ)) := by nlinarith
  have hterm3 : (((fParam p + 1) / 2 + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2 / ((4 : ℝ) ^ k * (p : ℝ))) +
      ((fParam p + fParam p % 2 : ℕ) : ℝ) * ((n : ℝ) ^ 2 / ((4 : ℝ) ^ k * (p : ℝ))) ≤
      (fParam p : ℝ) * ((n : ℝ) ^ 2 / (p : ℝ)) := by
    have hcoeff : (((fParam p + 1) / 2 + 1 : ℕ) : ℝ) + ((fParam p + fParam p % 2 : ℕ) : ℝ) ≤
        4 * (fParam p : ℝ) := by
      have : (fParam p + 1) / 2 + 1 + (fParam p + fParam p % 2) ≤ 4 * fParam p := by omega
      exact_mod_cast this
    have hdiv : (n : ℝ) ^ 2 / ((4 : ℝ) ^ k * (p : ℝ)) ≤ (n : ℝ) ^ 2 / (4 * (p : ℝ)) := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      nlinarith
    have hnn_c : 0 ≤ (((fParam p + 1) / 2 + 1 : ℕ) : ℝ) +
        ((fParam p + fParam p % 2 : ℕ) : ℝ) := by positivity
    calc (((fParam p + 1) / 2 + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2 / ((4 : ℝ) ^ k * (p : ℝ))) +
          ((fParam p + fParam p % 2 : ℕ) : ℝ) * ((n : ℝ) ^ 2 / ((4 : ℝ) ^ k * (p : ℝ)))
        = ((((fParam p + 1) / 2 + 1 : ℕ) : ℝ) + ((fParam p + fParam p % 2 : ℕ) : ℝ)) *
            ((n : ℝ) ^ 2 / ((4 : ℝ) ^ k * (p : ℝ))) := by ring
      _ ≤ ((((fParam p + 1) / 2 + 1 : ℕ) : ℝ) + ((fParam p + fParam p % 2 : ℕ) : ℝ)) *
            ((n : ℝ) ^ 2 / (4 * (p : ℝ))) := mul_le_mul_of_nonneg_left hdiv hnn_c
      _ ≤ (4 * (fParam p : ℝ)) * ((n : ℝ) ^ 2 / (4 * (p : ℝ))) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (fParam p : ℝ) * ((n : ℝ) ^ 2 / (p : ℝ)) := by ring
  have hsum_all : paperSeriesD n p k ≤ 2 * (fParam p : ℝ) * ((n : ℝ) ^ 2 / (p : ℝ)) := by
    unfold paperSeriesD
    dsimp only
    have hnn_f : (0 : ℝ) ≤ (fParam p : ℝ) * ((n : ℝ) ^ 2 / (p : ℝ)) := by positivity
    linarith
  have hsqrt_div : Real.sqrt (p : ℝ) * ((n : ℝ) ^ 2 / (p : ℝ)) =
      (n : ℝ) ^ 2 / Real.sqrt (p : ℝ) := by
    have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
    field_simp
    nlinarith
  calc paperSeriesD n p k
      ≤ 2 * (fParam p : ℝ) * ((n : ℝ) ^ 2 / (p : ℝ)) := hsum_all
    _ ≤ 2 * (3 * Real.sqrt (p : ℝ)) * ((n : ℝ) ^ 2 / (p : ℝ)) := by nlinarith
    _ = 6 * (Real.sqrt (p : ℝ) * ((n : ℝ) ^ 2 / (p : ℝ))) := by ring
    _ = 6 * (n : ℝ) ^ 2 / Real.sqrt (p : ℝ) := by rw [hsqrt_div]; ring

private theorem blockKnuthWork_le_of_window_bound {β : Type*} [AddCommMonoid β] [LinearOrder β]
    {w : ℕ → ℕ → β} {n p W : ℕ} (hp : 1 ≤ p)
    (hW : ∀ i j, i < j → j ≤ n → knuthCellWork w i j ≤ W) (b : PartBlock) :
    blockKnuthWork w n p b ≤ W * (thetaLevel n p b.level) ^ 2 := by
  unfold blockKnuthWork rectKnuthWork
  have hrow := b.rowEnd_sub_rowStart_le (n := n) hp
  have hcol := b.colEnd_sub_colStart_le (n := n) hp
  have hce := b.colEnd_le_top n p
  calc ∑ i ∈ Ico (b.rowStart n p) (b.rowEnd n p),
        ∑ j ∈ Ico (b.colStart n p) (b.colEnd n p), (if i < j then knuthCellWork w i j else 0)
      ≤ ∑ _i ∈ Ico (b.rowStart n p) (b.rowEnd n p),
          ∑ _j ∈ Ico (b.colStart n p) (b.colEnd n p), W := by
        refine sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦ ?_
        rw [mem_Ico] at hj
        split_ifs with h
        · exact hW i j h (by omega)
        · exact Nat.zero_le W
    _ = (b.rowEnd n p - b.rowStart n p) * ((b.colEnd n p - b.colStart n p) * W) := by simp
    _ ≤ thetaLevel n p b.level * (thetaLevel n p b.level * W) :=
        Nat.mul_le_mul hrow (Nat.mul_le_mul_right W hcol)
    _ = W * (thetaLevel n p b.level) ^ 2 := by ring

/-- **Positive companion 2 (bounded Knuth window ⇒ `O(n² / √p)`)**: if every cell `(i, j)`
(`i < j ≤ n`) has Knuth window length at most `W`, `4 ≤ p`, `1 ≤ k`, and the coarse-grained
granularity bound `2^k f(p) ≤ n + 1` holds, then Algorithm 3 runs in
`≤ 18 W (n + 1)² / √p` parallel Knuth comparisons. -/
theorem parallelKnuthTime_of_bounded_window {β : Type*} [AddCommMonoid β] [LinearOrder β]
    {w : ℕ → ℕ → β} {n p k W : ℕ} (hp : 4 ≤ p) (hk : 1 ≤ k)
    (hgran : 2 ^ k * fParam p ≤ n + 1)
    (hW : ∀ i j, i < j → j ≤ n → knuthCellWork w i j ≤ W) :
    (parallelKnuthTime w n p k (by omega) : ℝ) ≤
      18 * (W : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 / Real.sqrt (p : ℝ) := by
  have hp1 : 1 ≤ p := by omega
  have hS : 2 ≤ fParam p := two_le_fParam hp1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 hp_pos
  let diagLev : ℕ → ℕ := fun d ↦
    if d < fParam p / 2 then 0
    else min k ((d - fParam p / 2) / ((fParam p + 1) / 2 + 1) + 1)
  have hdiag_nat : ∀ d < totalDiagonals p k,
      diagParallelWork w n p k (by omega) d ≤ W * (thetaLevel n p (diagLev d)) ^ 2 := by
    intro d _
    refine diagParallelWork_le_of_forall_le w n p k hp d _ fun b hb ↦ ?_
    have hbl : b.level = diagLev d := level_eq_of_mem_blocksOnDiag hk hb
    rw [← hbl]
    exact blockKnuthWork_le_of_window_bound hp1 hW b
  have htheta_sq : ∀ l ≤ k,
      ((thetaLevel n p l : ℕ) : ℝ) ^ 2 ≤
        2 * ((n + 1 : ℕ) : ℝ) ^ 2 / ((4 : ℝ) ^ l * (p : ℝ)) := by
    intro l hlk
    have hgran_l : 2 ^ l * fParam p ≤ n + 1 :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hlk)).trans hgran
    have hth := thetaLevel_le_real n hp1 l hgran_l
    have hf_ge : 2 * (p : ℝ) ≤ (fParam p : ℝ) ^ 2 := by
      have := sqrt_two_mul_le_fParam p
      have hsq : Real.sqrt (2 * (p : ℝ)) ^ 2 = 2 * (p : ℝ) := Real.sq_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg (2 * (p : ℝ))]
    have hth_nn : (0 : ℝ) ≤ (thetaLevel n p l : ℝ) := Nat.cast_nonneg _
    have hsq1 : (thetaLevel n p l : ℝ) ^ 2 ≤
        (2 * ((n + 1 : ℕ) : ℝ) / ((2 ^ l * fParam p : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hth_nn hth 2
    have hden_eq : ((2 ^ l * fParam p : ℕ) : ℝ) ^ 2 = (4 : ℝ) ^ l * (fParam p : ℝ) ^ 2 := by
      push_cast
      rw [mul_pow, ← pow_mul, mul_comm l 2, pow_mul]
      norm_num
    calc (thetaLevel n p l : ℝ) ^ 2
        ≤ (2 * ((n + 1 : ℕ) : ℝ) / ((2 ^ l * fParam p : ℕ) : ℝ)) ^ 2 := hsq1
      _ = 4 * ((n + 1 : ℕ) : ℝ) ^ 2 / ((4 : ℝ) ^ l * (fParam p : ℝ) ^ 2) := by
          rw [div_pow, mul_pow, hden_eq]; norm_num
      _ ≤ 4 * ((n + 1 : ℕ) : ℝ) ^ 2 / ((4 : ℝ) ^ l * (2 * (p : ℝ))) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hf_ge (by positivity)
      _ = 2 * ((n + 1 : ℕ) : ℝ) ^ 2 / ((4 : ℝ) ^ l * (p : ℝ)) := by ring
  have hdiag_R : ∀ d < totalDiagonals p k,
      (diagParallelWork w n p k (by omega) d : ℝ) ≤
        2 * (W : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 / ((4 : ℝ) ^ (diagLev d) * (p : ℝ)) := by
    intro d hd
    have h1 : (diagParallelWork w n p k (by omega) d : ℝ) ≤
        (W : ℝ) * (thetaLevel n p (diagLev d) : ℝ) ^ 2 := by
      exact_mod_cast hdiag_nat d hd
    have hlk : diagLev d ≤ k := by
      dsimp only [diagLev]; split_ifs
      · exact Nat.zero_le k
      · exact Nat.min_le_left _ _
    have h2 := htheta_sq (diagLev d) hlk
    calc (diagParallelWork w n p k (by omega) d : ℝ)
        ≤ (W : ℝ) * (thetaLevel n p (diagLev d) : ℝ) ^ 2 := h1
      _ ≤ (W : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) ^ 2 / ((4 : ℝ) ^ (diagLev d) * (p : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg W)
      _ = 2 * (W : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 / ((4 : ℝ) ^ (diagLev d) * (p : ℝ)) := by ring
  set m := fParam p / 2
  set h := (fParam p + 1) / 2
  set A := m + (k - 1) * (h + 1)
  have htot : totalDiagonals p k = A + (2 * h + 1) := totalDiagonals_eq_split hp1 hk
  have hinv_sum : ∑ d ∈ range (totalDiagonals p k), (1 : ℝ) / (4 : ℝ) ^ (diagLev d) ≤
      3 * (fParam p : ℝ) := by
    rw [htot, sum_range_add]
    have hA_sum : ∑ d ∈ range A, (1 : ℝ) / (4 : ℝ) ^ (diagLev d) ≤ 2 * (fParam p : ℝ) := by
      rw [show A = m + (k - 1) * (h + 1) from rfl, sum_range_add]
      have hm_sum : ∑ d ∈ range m, (1 : ℝ) / (4 : ℝ) ^ (diagLev d) = (m : ℝ) := by
        calc ∑ d ∈ range m, (1 : ℝ) / (4 : ℝ) ^ (diagLev d)
            = ∑ _d ∈ range m, (1 : ℝ) := by
              refine sum_congr rfl fun d hd ↦ ?_
              rw [mem_range] at hd
              simp [diagLev, hd, m]
          _ = (m : ℝ) := by simp
      have hmid_sum : ∑ x ∈ range ((k - 1) * (h + 1)),
          (1 : ℝ) / (4 : ℝ) ^ (diagLev (m + x)) ≤ (fParam p : ℝ) := by
        have hblock : ∀ r : ℕ, r ≤ k - 1 →
            ∑ x ∈ range (r * (h + 1)), (1 : ℝ) / (4 : ℝ) ^ (diagLev (m + x)) =
              ((h + 1 : ℕ) : ℝ) * ∑ j ∈ range r, (1 : ℝ) / (4 : ℝ) ^ (j + 1) := by
          intro r hr
          induction r with
          | zero => simp
          | succ r ih =>
            conv_lhs => rw [Nat.succ_mul, sum_range_add]
            rw [ih (Nat.le_of_succ_le hr)]
            conv_rhs => rw [sum_range_succ, mul_add]
            congr 1
            calc ∑ y ∈ range (h + 1), (1 : ℝ) / (4 : ℝ) ^ (diagLev (m + (r * (h + 1) + y)))
                = ∑ _y ∈ range (h + 1), (1 : ℝ) / (4 : ℝ) ^ (r + 1) := by
                  refine sum_congr rfl fun y hy ↦ ?_
                  rw [mem_range] at hy
                  have hge : ¬ (m + (r * (h + 1) + y) < m) := by omega
                  have hsub : m + (r * (h + 1) + y) - m = (h + 1) * r + y := by
                    rw [Nat.add_sub_cancel_left, mul_comm]
                  have hdiv : (m + (r * (h + 1) + y) - m) / (h + 1) = r := by
                    rw [hsub, Nat.mul_add_div (Nat.succ_pos h), Nat.div_eq_of_lt hy, add_zero]
                  have hmin : min k (r + 1) = r + 1 := min_eq_right (by omega)
                  simp only [diagLev, hge, ↓reduceIte, hdiv, hmin, m, h]
              _ = ((h + 1 : ℕ) : ℝ) * ((1 : ℝ) / (4 : ℝ) ^ (r + 1)) := by simp
        rw [hblock (k - 1) le_rfl]
        have hgeom : ∑ j ∈ range (k - 1), (1 : ℝ) / (4 : ℝ) ^ (j + 1) ≤ 1 / 3 := by
          have heq : ∑ j ∈ range (k - 1), (1 : ℝ) / (4 : ℝ) ^ (j + 1) =
              (1 / 4 : ℝ) * ∑ j ∈ range (k - 1), ((1 : ℝ) / 4) ^ j := by
            rw [mul_sum]
            refine sum_congr rfl fun j _ ↦ by rw [pow_succ', one_div_pow]; ring
          rw [heq]
          linarith [geom_four_sum_le (k - 1)]
        have hc : ((h + 1 : ℕ) : ℝ) ≤ (fParam p : ℝ) := by
          have : h + 1 ≤ fParam p := by omega
          exact_mod_cast this
        nlinarith [Nat.cast_nonneg (α := ℝ) (h + 1)]
      have hm_le : (m : ℝ) ≤ (fParam p : ℝ) := by exact_mod_cast (show m ≤ fParam p by omega)
      linarith
    have htail_sum : ∑ x ∈ range (2 * h + 1), (1 : ℝ) / (4 : ℝ) ^ (diagLev (A + x)) ≤
        (fParam p : ℝ) := by
      have hterm : ∀ x ∈ range (2 * h + 1), (1 : ℝ) / (4 : ℝ) ^ (diagLev (A + x)) ≤ 1 / 4 := by
        intro x _
        have hge : ¬ (A + x < m) := by omega
        have hsub : A + x - m = (h + 1) * (k - 1) + x := by
          dsimp only [A]; rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm]
        have hdiv : k - 1 ≤ (A + x - m) / (h + 1) := by
          rw [hsub, Nat.mul_add_div (Nat.succ_pos h)]; exact Nat.le_add_right _ _
        have hmin : diagLev (A + x) = k := by
          dsimp only [diagLev]
          change (if A + x < m then 0 else min k ((A + x - m) / (h + 1) + 1)) = k
          rw [ite_eq_right hge]
          exact min_eq_left (by omega)
        rw [hmin]
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
          _ ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      calc ∑ x ∈ range (2 * h + 1), (1 : ℝ) / (4 : ℝ) ^ (diagLev (A + x))
          ≤ ∑ _x ∈ range (2 * h + 1), (1 / 4 : ℝ) := sum_le_sum hterm
        _ = ((2 * h + 1 : ℕ) : ℝ) / 4 := by simp [div_eq_mul_inv]
        _ ≤ (fParam p : ℝ) := by
            have : 2 * h + 1 ≤ 4 * fParam p := by omega
            have hR : ((2 * h + 1 : ℕ) : ℝ) ≤ 4 * (fParam p : ℝ) := by exact_mod_cast this
            linarith
    linarith
  have hsqrt_div : Real.sqrt (p : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2 / (p : ℝ)) =
      ((n + 1 : ℕ) : ℝ) ^ 2 / Real.sqrt (p : ℝ) := by
    have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
    field_simp
    nlinarith
  calc (parallelKnuthTime w n p k (by omega) : ℝ)
      = ∑ d ∈ range (totalDiagonals p k), (diagParallelWork w n p k (by omega) d : ℝ) := by
        unfold parallelKnuthTime; push_cast; rfl
    _ ≤ ∑ d ∈ range (totalDiagonals p k),
          2 * (W : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 / ((4 : ℝ) ^ (diagLev d) * (p : ℝ)) :=
        sum_le_sum fun d hd ↦ hdiag_R d (mem_range.1 hd)
    _ = (2 * (W : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2 / (p : ℝ))) *
          ∑ d ∈ range (totalDiagonals p k), (1 : ℝ) / (4 : ℝ) ^ (diagLev d) := by
        rw [mul_sum]
        refine sum_congr rfl fun d _ ↦ by ring
    _ ≤ (2 * (W : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2 / (p : ℝ))) * (3 * (fParam p : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv_sum (by positivity)
    _ ≤ (2 * (W : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2 / (p : ℝ))) * (9 * Real.sqrt (p : ℝ)) := by
        have hf := fParam_le_three_sqrt hp1
        have hnn : 0 ≤ 2 * (W : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2 / (p : ℝ)) := by positivity
        nlinarith
    _ = 18 * (W : ℝ) * (Real.sqrt (p : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2 / (p : ℝ))) := by ring
    _ = 18 * (W : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 / Real.sqrt (p : ℝ) := by rw [hsqrt_div]; ring

/-! ### Uniform strictly positive OBST witness (`W = 2`) -/

/-- Uniform strictly positive access probabilities `p_k = 1 / (2n + 1)` (`1 ≤ k ≤ n`). -/
noncomputable def uniformP (n k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k ≤ n then 1 / ((2 * n + 1 : ℕ) : ℝ) else 0

/-- Uniform strictly positive failure probabilities `q_g = 1 / (2n + 1)` (`0 ≤ g ≤ n`). -/
noncomputable def uniformQ (n g : ℕ) : ℝ :=
  if g ≤ n then 1 / ((2 * n + 1 : ℕ) : ℝ) else 0

theorem uniformP_nonneg (n k : ℕ) : 0 ≤ uniformP n k := by
  unfold uniformP; split_ifs <;> positivity

theorem uniformQ_nonneg (n g : ℕ) : 0 ≤ uniformQ n g := by
  unfold uniformQ; split_ifs <;> positivity

/-- `(uniformP n, uniformQ n)` is a strictly positive OBST probability distribution for all `n`. -/
theorem uniform_isStrictOBSTProbDist (n : ℕ) :
    IsStrictOBSTProbDist n (uniformP n) (uniformQ n) := by
  have hden : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  rw [isStrictOBSTProbDist_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rcases mem_Icc.1 hi with ⟨h1, h2⟩
    simp only [uniformP, h1, h2, and_self, ↓reduceIte]
    positivity
  · intro i hi
    rcases mem_Icc.1 hi with ⟨_, h2⟩
    simp only [uniformQ, h2, ↓reduceIte]
    positivity
  · have hp : ∑ i ∈ Icc 1 n, uniformP n i = (n : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by
      calc ∑ i ∈ Icc 1 n, uniformP n i
          = ∑ _i ∈ Icc 1 n, (1 / ((2 * n + 1 : ℕ) : ℝ)) :=
            sum_congr rfl fun i hi ↦ by rcases mem_Icc.1 hi with ⟨h1, h2⟩; simp [uniformP, h1, h2]
        _ = ((Icc 1 n).card : ℝ) * (1 / ((2 * n + 1 : ℕ) : ℝ)) := by simp
        _ = (n : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by simp [div_eq_mul_inv]
    have hq : ∑ i ∈ Icc 0 n, uniformQ n i = ((n + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by
      calc ∑ i ∈ Icc 0 n, uniformQ n i
          = ∑ _i ∈ Icc 0 n, (1 / ((2 * n + 1 : ℕ) : ℝ)) :=
            sum_congr rfl fun i hi ↦ by rcases mem_Icc.1 hi with ⟨_, h2⟩; simp [uniformQ, h2]
        _ = ((Icc 0 n).card : ℝ) * (1 / ((2 * n + 1 : ℕ) : ℝ)) := by simp
        _ = ((n + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by simp [div_eq_mul_inv]
    rw [hp, hq, ← add_div]
    have hnum : (n : ℝ) + ((n + 1 : ℕ) : ℝ) = ((2 * n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hnum, div_self hden.ne']

private theorem optCost_shift_eq {w : ℕ → ℕ → ℝ} {n : ℕ}
    (hshift : ∀ a b, a < b → b ≤ n → w a b = w 0 (b - a)) :
    ∀ d a b, b ≤ n → b - a = d → optCost w a b = optCost w 0 (b - a) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b hbn hd
    rcases le_or_gt b a with hba | hab
    · rw [optCost_of_le w hba, show b - a = 0 by omega, optCost_of_le w le_rfl]
    · rw [optCost_eq w hab, optCost_eq w (show 0 < b - a by omega), hshift a b hab hbn]
      congr 1
      apply le_antisymm
      · refine le_inf' _ _ fun r hr ↦ ?_
        rw [mem_Ioc] at hr
        have hmem : a + r ∈ Ioc a b := mem_Ioc.2 ⟨by omega, by omega⟩
        have hle := inf'_le (splitCost w a b) hmem
        unfold splitCost at hle ⊢
        have h1 := ih (r - 1) (by omega) a (a + r - 1) (by omega) (by omega)
        have h2 := ih (b - (a + r)) (by omega) (a + r) b hbn rfl
        have h3 := ih (b - a - r) (by omega) r (b - a) (by omega) rfl
        rw [h1, h2, show a + r - 1 - a = r - 1 by omega,
          show b - (a + r) = b - a - r by omega] at hle
        rw [h3]
        exact hle
      · refine le_inf' _ _ fun k hk ↦ ?_
        rw [mem_Ioc] at hk
        have hmem : k - a ∈ Ioc 0 (b - a) := mem_Ioc.2 ⟨by omega, by omega⟩
        have hle := inf'_le (splitCost w 0 (b - a)) hmem
        unfold splitCost at hle ⊢
        have h1 := ih (k - 1 - a) (by omega) a (k - 1) (by omega) rfl
        have h2 := ih (b - k) (by omega) k b hbn rfl
        have h3 := ih (b - a - (k - a)) (by omega) (k - a) (b - a) (by omega) rfl
        rw [h1, h2, show k - 1 - a = k - a - 1 by omega,
          show b - k = b - a - (k - a) by omega]
        rw [h3] at hle
        exact hle

private theorem optRoot_shift_eq {w : ℕ → ℕ → ℝ} {n : ℕ}
    (hshift : ∀ a b, a < b → b ≤ n → w a b = w 0 (b - a)) {i j : ℕ}
    (hij : i < j) (hjn : j ≤ n) :
    optRoot w i j = i + optRoot w 0 (j - i) := by
  have hsc : ∀ r ∈ Ioc 0 (j - i),
      splitCost w i j (i + r) = splitCost w 0 (j - i) r := fun r hr ↦ by
    rw [mem_Ioc] at hr
    unfold splitCost
    rw [optCost_shift_eq hshift (r - 1) i (i + r - 1) (by omega) (by omega),
      optCost_shift_eq hshift (j - (i + r)) (i + r) j hjn rfl,
      optCost_shift_eq hshift (j - i - r) r (j - i) (by omega) rfl,
      show i + r - 1 - i = r - 1 by omega, show j - (i + r) = j - i - r by omega]
  have hopt0 := optRoot_spec w (show 0 < j - i by omega)
  have hopt1 := optRoot_spec w hij
  apply le_antisymm
  · have hmem' : optRoot w i j - i ∈ Ioc 0 (j - i) := by
      have hm := mem_Ioc.1 hopt1.1; exact mem_Ioc.2 ⟨by omega, by omega⟩
    have hmin' : ∀ r ∈ Ioc 0 (j - i),
        splitCost w 0 (j - i) (optRoot w i j - i) ≤ splitCost w 0 (j - i) r := fun r hr ↦ by
      have hm := mem_Ioc.1 hopt1.1
      rw [← hsc (optRoot w i j - i) hmem', Nat.add_sub_cancel' hm.1.le, ← hsc r hr]
      exact hopt1.2 (i + r) (mem_Ioc.2 ⟨by rw [mem_Ioc] at hr; omega, by rw [mem_Ioc] at hr; omega⟩)
    have hle := le_optRoot w hmem' hmin'
    omega
  · have hmem' : i + optRoot w 0 (j - i) ∈ Ioc i j := by
      have hm := mem_Ioc.1 hopt0.1; exact mem_Ioc.2 ⟨by omega, by omega⟩
    have hmin' : ∀ k ∈ Ioc i j,
        splitCost w i j (i + optRoot w 0 (j - i)) ≤ splitCost w i j k := fun k hk ↦ by
      have hkm := mem_Ioc.1 hk
      have hsub : k - i ∈ Ioc 0 (j - i) := mem_Ioc.2 ⟨by omega, by omega⟩
      rw [hsc _ hopt0.1, show k = i + (k - i) by omega, hsc _ hsub]
      exact hopt0.2 (k - i) hsub
    exact le_optRoot w hmem' hmin'

/-- For the uniform strictly positive distribution `(uniformP n, uniformQ n)`, every cell `(i, j)`
(`i < j ≤ n`) has Knuth window length at most `2`. -/
theorem knuthCellWork_uniform_le_two (n : ℕ) {i j : ℕ} (hij : i < j) (hjn : j ≤ n) :
    knuthCellWork (obstWeight (uniformP n) (uniformQ n)) i j ≤ 2 := by
  have hshift : ∀ a b, a < b → b ≤ n →
      obstWeight (uniformP n) (uniformQ n) a b =
        obstWeight (uniformP n) (uniformQ n) 0 (b - a) := fun a b hab hbn ↦ by
    rw [obstWeight_eq_sum, obstWeight_eq_sum]
    have hp1 : ∑ k ∈ Ioc a b, uniformP n k = ((b - a : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by
      calc ∑ k ∈ Ioc a b, uniformP n k
          = ∑ _k ∈ Ioc a b, (1 / ((2 * n + 1 : ℕ) : ℝ)) :=
            sum_congr rfl fun k hk ↦ by
              rw [mem_Ioc] at hk; simp [uniformP, show 1 ≤ k by omega, show k ≤ n by omega]
        _ = ((b - a : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by simp [div_eq_mul_inv]
    have hp2 : ∑ k ∈ Ioc 0 (b - a), uniformP n k = ((b - a : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by
      calc ∑ k ∈ Ioc 0 (b - a), uniformP n k
          = ∑ _k ∈ Ioc 0 (b - a), (1 / ((2 * n + 1 : ℕ) : ℝ)) :=
            sum_congr rfl fun k hk ↦ by
              rw [mem_Ioc] at hk; simp [uniformP, show 1 ≤ k by omega, show k ≤ n by omega]
        _ = ((b - a : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by simp [div_eq_mul_inv]
    have hq1 : ∑ g ∈ Icc a b, uniformQ n g = ((b + 1 - a : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by
      calc ∑ g ∈ Icc a b, uniformQ n g
          = ∑ _g ∈ Icc a b, (1 / ((2 * n + 1 : ℕ) : ℝ)) :=
            sum_congr rfl fun g hg ↦ by rw [mem_Icc] at hg; simp [uniformQ, show g ≤ n by omega]
        _ = ((b + 1 - a : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by simp [div_eq_mul_inv]
    have hq2 : ∑ g ∈ Icc 0 (b - a), uniformQ n g =
        ((b + 1 - a : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by
      calc ∑ g ∈ Icc 0 (b - a), uniformQ n g
          = ∑ _g ∈ Icc 0 (b - a), (1 / ((2 * n + 1 : ℕ) : ℝ)) :=
            sum_congr rfl fun g hg ↦ by rw [mem_Icc] at hg; simp [uniformQ, show g ≤ n by omega]
        _ = ((b - a + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by simp [div_eq_mul_inv]
        _ = ((b + 1 - a : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by
            congr 1; exact_mod_cast (show b - a + 1 = b + 1 - a by omega)
    rw [hp1, hp2, hq1, hq2]
  unfold knuthCellWork
  split_ifs with hlt
  · rw [optRoot_shift_eq hshift (show i + 1 < j by omega) hjn,
      optRoot_shift_eq hshift (show i < j - 1 by omega) (by omega),
      show j - (i + 1) = j - 1 - i by omega]
    omega
  · omega

/-- **Positive companion 3 (uniform OBST instances run in `O(n² / √p)`)**: on the strictly
positive uniform probability distribution `(uniformP n, uniformQ n)` with `4 ≤ p`, `1 ≤ k`, and
`2^k f(p) ≤ n + 1`, Algorithm 3 runs in at most `36 (n + 1)² / √p` parallel Knuth comparisons. -/
theorem parallelKnuthTime_uniform_le {n p k : ℕ} (hp : 4 ≤ p) (hk : 1 ≤ k)
    (hgran : 2 ^ k * fParam p ≤ n + 1) :
    (parallelKnuthTime (obstWeight (uniformP n) (uniformQ n)) n p k (by omega) : ℝ) ≤
      36 * ((n + 1 : ℕ) : ℝ) ^ 2 / Real.sqrt (p : ℝ) := by
  have h := parallelKnuthTime_of_bounded_window (w := obstWeight (uniformP n) (uniformQ n))
    (W := 2) hp hk hgran fun i j hij hjn ↦ knuthCellWork_uniform_le_two n hij hjn
  linarith

end Papers.arxiv_2207_06083
