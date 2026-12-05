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

public import Papers.arxiv_2207_06083.GridParams
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Irregular partitioning, four-splitting geometry, and snake-like mapping

Formalizes Sections 4.1–4.3 of Zeutouo, Kengne Tchendji, and Myoupo (`arXiv:2207.06083`),
building on the sizing parameters and nested dyadic grid of `GridParams.lean`:

* Irregular `k`-fragmented block partition `PartBlock` covering the upper-triangular
  shortest-path matrix `{(i, j) : 0 ≤ i ≤ j ≤ n}` into pairwise disjoint blocks arranged along
  `f(p) + k (⌈f(p)/2⌉ + 1)` diagonals (`main.tex:267–304`).
* Exact verification of Remark 1 (`main.tex:295–304`) and all four Figure 5 scenarios
  (`main.tex:292`: `(15, 21)`, `(24, 57)`, `(19, 36)`, `(28, 72)` blocks and subblocks).
* Four-splitting of each block into `(LL, LU, RL, RU)` subblocks (`main.tex:361–370`),
  dependency acyclicity across diagonals and subblocks (`main.tex:306–342`), and row-0
  uniqueness on each diagonal.
* Cyclic snake-like processor mapping (`main.tex:343–354`) with load imbalance `≤ 1` block
  between any two processors and at most one block per processor per diagonal for `p ≥ 4`.

## Main definitions

* `Papers.«arxiv-2207.06083».PartBlock`, `Papers.«arxiv-2207.06083».PartBlock.IsValid`,
  `Papers.«arxiv-2207.06083».PartBlock.diag`, `Papers.«arxiv-2207.06083».totalDiagonals`:
  blocks of the `k`-fragmented irregular partition and their diagonal numbering.
* `Papers.«arxiv-2207.06083».SubblockKind`: the four subblocks `LL`, `LU`, `RL`, `RU`.
* `Papers.«arxiv-2207.06083».ownerBlock`: the unique block containing cell `(i, j)`.
* `Papers.«arxiv-2207.06083».blocksOnDiag`, `Papers.«arxiv-2207.06083».allBlocks`,
  `Papers.«arxiv-2207.06083».blockProcessor`: diagonal-ordered block enumeration and cyclic
  processor assignment.

## Main results

* `Papers.«arxiv-2207.06083».figure5_counts`: exact verification of all four Figure 5 block and
  subblock counts (`main.tex:292`).
* `Papers.«arxiv-2207.06083».existsUnique_block_of_cell`: exact disjoint partition of all
  upper-triangular cells `0 ≤ i ≤ j ≤ n`.
* `Papers.«arxiv-2207.06083».ownerBlock_diag_le_of_subinterval`: strict diagonal monotonicity
  for all inter-block dependencies (`main.tex:341`).
* `Papers.«arxiv-2207.06083».row_zero_block_unique_on_diag`: at most one block per diagonal
  contains cells from row `0`.
* `Papers.«arxiv-2207.06083».processor_load_diff_le_one`: snake-like mapping assigns every pair
  of processors block counts differing by at most `1` (`main.tex:353`).
-/

public section

namespace Papers.arxiv_2207_06083

/-! ### Irregular `k`-fragmented block partition (`main.tex:267–304`) -/

/-- A block in the `k`-fragmented irregular partition, identified by its fragmentation level `l`
and its level-`l` grid coordinates `(row, col)`. -/
@[ext]
structure PartBlock where
  /-- Fragmentation level `l` (`0 ≤ l ≤ k`). -/
  level : ℕ
  /-- Grid row index at level `level`. -/
  row : ℕ
  /-- Grid column index at level `level`. -/
  col : ℕ
  deriving DecidableEq

/-- Left column offset (in level-`l` grid units) of the fragmented upper-right triangle at level
`l ≥ 1`, namely `2^l · S - 2 ⌈S / 2⌉` (and `0` at level `0`). -/
def colOffset (S l : ℕ) : ℕ :=
  if l = 0 then 0 else 2 ^ l * S - 2 * ((S + 1) / 2)

theorem colOffset_le (S l : ℕ) (hS : 1 ≤ S) (hl : 1 ≤ l) :
    2 * ((S + 1) / 2) ≤ 2 ^ l * S := by
  have h2l : 2 ≤ 2 ^ l := by
    have : 2 ^ 1 ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) hl
    simpa using this
  have h1 : 2 * ((S + 1) / 2) ≤ S + 1 := by omega
  nlinarith

theorem colOffset_pos (S l : ℕ) (hl : l ≠ 0) :
    colOffset S l = 2 ^ l * S - 2 * ((S + 1) / 2) := by
  unfold colOffset
  exact ite_eq_right hl

/-- Total number of diagonals in the `k`-fragmented irregular partition:
`f(p) + k · (⌈f(p)/2⌉ + 1)` (`main.tex:357, 409`). -/
def totalDiagonals (p k : ℕ) : ℕ :=
  fParam p + k * ((fParam p + 1) / 2 + 1)

/-- Remark 1 item 4 (`main.tex:301`): each fragmentation increases the number of diagonals by
`⌈f(p)/2⌉ + 1`. -/
theorem totalDiagonals_succ (p k : ℕ) :
    totalDiagonals p (k + 1) = totalDiagonals p k + ((fParam p + 1) / 2 + 1) := by
  unfold totalDiagonals
  ring

/-- Splitting `totalDiagonals p k` into the `level < k` prefix and the `2 ⌈f(p)/2⌉ + 1` level-`k`
diagonals (for `1 ≤ p, 1 ≤ k`). -/
theorem totalDiagonals_eq_split {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) :
    totalDiagonals p k =
      (fParam p / 2 + (k - 1) * ((fParam p + 1) / 2 + 1)) +
        (2 * ((fParam p + 1) / 2) + 1) := by
  have hS : 2 ≤ fParam p := two_le_fParam hp
  have hmh : fParam p / 2 + (fParam p + 1) / 2 = fParam p := by omega
  have hmul : (k - 1) * ((fParam p + 1) / 2 + 1) + ((fParam p + 1) / 2 + 1) =
      k * ((fParam p + 1) / 2 + 1) := by
    calc (k - 1) * ((fParam p + 1) / 2 + 1) + ((fParam p + 1) / 2 + 1)
        = ((k - 1) + 1) * ((fParam p + 1) / 2 + 1) := by ring
      _ = k * ((fParam p + 1) / 2 + 1) := by rw [Nat.sub_add_cancel hk]
  unfold totalDiagonals
  linarith

/-- Linear upper bound `totalDiagonals p k ≤ 2 k f(p)` for `1 ≤ p, 1 ≤ k`. -/
theorem totalDiagonals_le_two_mul {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) :
    totalDiagonals p k ≤ 2 * k * fParam p := by
  have hS : 2 ≤ fParam p := two_le_fParam hp
  unfold totalDiagonals
  have h1 : (fParam p + 1) / 2 + 1 ≤ fParam p := by omega
  have h2 : k * ((fParam p + 1) / 2 + 1) ≤ k * fParam p := Nat.mul_le_mul_left k h1
  have h3 : fParam p ≤ k * fParam p := Nat.le_mul_of_pos_left _ hk
  linarith

/-- Validity predicate for a block `b` in the `k`-fragmented irregular partition on `p`
processors. -/
def PartBlock.IsValid (p k : ℕ) (b : PartBlock) : Prop :=
  if k = 0 then
    b.level = 0 ∧ b.row ≤ b.col ∧ b.col < fParam p
  else if b.level = 0 then
    b.row ≤ b.col ∧ b.col < fParam p ∧ b.col < b.row + fParam p / 2
  else
    b.level ≤ k ∧ b.row < 2 * ((fParam p + 1) / 2) ∧
      colOffset (fParam p) b.level ≤ b.col ∧ b.col < 2 ^ b.level * fParam p ∧
      b.row / 2 ≤ (b.col - colOffset (fParam p) b.level) / 2 ∧
      (b.level < k → b.col - colOffset (fParam p) b.level < b.row + (fParam p + 1) / 2)

/-- `0`-indexed diagonal number of a block (`0 ≤ diag < totalDiagonals p k`). -/
def PartBlock.diag (p k : ℕ) (b : PartBlock) : ℕ :=
  if k = 0 ∨ b.level = 0 then b.col - b.row
  else fParam p / 2 + (b.level - 1) * ((fParam p + 1) / 2 + 1) +
    (b.col - colOffset (fParam p) b.level + 1 - b.row)

/-- Number of subblocks obtained when four-splitting a block `b` (`main.tex:271, 298`):
`1` at level `k` (not split), `3` on the first diagonal (`level = 0`, `row = col`) when `k ≥ 1`,
and `4` for all other level `< k` blocks. -/
def PartBlock.subblockCount (k : ℕ) (b : PartBlock) : ℕ :=
  if b.level = k then 1
  else if b.level = 0 ∧ b.row = b.col then 3
  else 4

theorem PartBlock.isValid_k_zero {p : ℕ} {b : PartBlock} :
    b.IsValid p 0 ↔ b.level = 0 ∧ b.row ≤ b.col ∧ b.col < fParam p := by
  simp [PartBlock.IsValid]

theorem PartBlock.isValid_level_zero {p k : ℕ} (hk : k ≠ 0) {b : PartBlock}
    (hl : b.level = 0) :
    b.IsValid p k ↔ b.row ≤ b.col ∧ b.col < fParam p ∧ b.col < b.row + fParam p / 2 := by
  simp [PartBlock.IsValid, hk, hl]

theorem PartBlock.isValid_level_pos {p k : ℕ} (hk : k ≠ 0) {b : PartBlock}
    (hl : b.level ≠ 0) :
    b.IsValid p k ↔
      b.level ≤ k ∧ b.row < 2 * ((fParam p + 1) / 2) ∧
        colOffset (fParam p) b.level ≤ b.col ∧ b.col < 2 ^ b.level * fParam p ∧
        b.row / 2 ≤ (b.col - colOffset (fParam p) b.level) / 2 ∧
        (b.level < k → b.col - colOffset (fParam p) b.level < b.row + (fParam p + 1) / 2) := by
  simp [PartBlock.IsValid, hk, hl]

theorem PartBlock.level_le_k {p k : ℕ} {b : PartBlock} (hb : b.IsValid p k) : b.level ≤ k := by
  by_cases hk : k = 0
  · subst hk; exact ((PartBlock.isValid_k_zero.1 hb).1).le
  · by_cases hl : b.level = 0
    · omega
    · exact ((PartBlock.isValid_level_pos hk hl).1 hb).1

theorem PartBlock.diag_of_level_zero {p k : ℕ} {b : PartBlock} (h : k = 0 ∨ b.level = 0) :
    b.diag p k = b.col - b.row := by
  simp [PartBlock.diag, h]

theorem PartBlock.diag_of_level_pos {p k : ℕ} (hk : k ≠ 0) {b : PartBlock} (hl : b.level ≠ 0) :
    b.diag p k = fParam p / 2 + (b.level - 1) * ((fParam p + 1) / 2 + 1) +
      (b.col - colOffset (fParam p) b.level + 1 - b.row) := by
  simp [PartBlock.diag, hk, hl]

private theorem pred_mul_add_self {a c : ℕ} (ha : 1 ≤ a) : (a - 1) * c + c = a * c := by
  calc (a - 1) * c + c = ((a - 1) + 1) * c := by ring
    _ = a * c := by rw [Nat.sub_add_cancel ha]

theorem PartBlock.diag_lt_totalDiagonals {p k : ℕ} (hp : 1 ≤ p) {b : PartBlock}
    (hb : b.IsValid p k) : b.diag p k < totalDiagonals p k := by
  have hS : 2 ≤ fParam p := two_le_fParam hp
  unfold totalDiagonals
  by_cases hk : k = 0
  · subst hk
    rw [PartBlock.diag_of_level_zero (Or.inl rfl)]
    have h := PartBlock.isValid_k_zero.1 hb
    omega
  · by_cases hl : b.level = 0
    · rw [PartBlock.diag_of_level_zero (Or.inr hl)]
      have h := (PartBlock.isValid_level_zero hk hl).1 hb
      have hnonneg : 0 ≤ k * ((fParam p + 1) / 2 + 1) := Nat.zero_le _
      omega
    · rw [PartBlock.diag_of_level_pos hk hl]
      obtain ⟨hlk, hrow, hoff, hcol, hdiv, htail⟩ := (PartBlock.isValid_level_pos hk hl).1 hb
      have hcol_le := colOffset_le (fParam p) b.level (by omega) (Nat.pos_of_ne_zero hl)
      have hco := colOffset_pos (fParam p) b.level hl
      have hcm : b.col - colOffset (fParam p) b.level < 2 * ((fParam p + 1) / 2) := by omega
      have hmh : fParam p / 2 + (fParam p + 1) / 2 = fParam p := by omega
      have h1 := pred_mul_add_self (c := (fParam p + 1) / 2 + 1) (Nat.pos_of_ne_zero hk)
      rcases hlk.eq_or_lt with hlk_eq | hlk_lt
      · rw [hlk_eq] at hcm ⊢
        have hstep : b.col - colOffset (fParam p) k + 1 - b.row ≤ 2 * ((fParam p + 1) / 2) := by
          omega
        linarith
      · have hlt := htail hlk_lt
        have hle : b.level - 1 + 1 ≤ k - 1 := by omega
        have hmul : (b.level - 1 + 1) * ((fParam p + 1) / 2 + 1) ≤
            (k - 1) * ((fParam p + 1) / 2 + 1) := Nat.mul_le_mul_right _ hle
        have hexp : (b.level - 1 + 1) * ((fParam p + 1) / 2 + 1) =
            (b.level - 1) * ((fParam p + 1) / 2 + 1) + ((fParam p + 1) / 2 + 1) := by ring
        have hstep : b.col - colOffset (fParam p) b.level + 1 - b.row ≤ (fParam p + 1) / 2 := by
          omega
        linarith

theorem PartBlock.diag_lt_of_level_lt {p k : ℕ} {b₁ b₂ : PartBlock}
    (hv₁ : b₁.IsValid p k) (hv₂ : b₂.IsValid p k) (hlt : b₁.level < b₂.level) :
    b₁.diag p k < b₂.diag p k := by
  have hk : k ≠ 0 := by
    intro hk0
    have := PartBlock.level_le_k (hk0 ▸ hv₂)
    omega
  have hb2_ne : b₂.level ≠ 0 := by omega
  have h2le : b₂.level ≤ k := PartBlock.level_le_k hv₂
  rw [PartBlock.diag_of_level_pos hk hb2_ne]
  by_cases hb1_0 : b₁.level = 0
  · rw [PartBlock.diag_of_level_zero (Or.inr hb1_0)]
    have h1 := (PartBlock.isValid_level_zero hk hb1_0).1 hv₁
    omega
  · rw [PartBlock.diag_of_level_pos hk hb1_0]
    have h1 := (PartBlock.isValid_level_pos hk hb1_0).1 hv₁
    have hkeep := h1.2.2.2.2.2 (lt_of_lt_of_le hlt h2le)
    have hle : b₁.level - 1 + 1 ≤ b₂.level - 1 := by omega
    have hmul : (b₁.level - 1 + 1) * ((fParam p + 1) / 2 + 1) ≤
        (b₂.level - 1) * ((fParam p + 1) / 2 + 1) := Nat.mul_le_mul_right _ hle
    have hexp : (b₁.level - 1 + 1) * ((fParam p + 1) / 2 + 1) =
        (b₁.level - 1) * ((fParam p + 1) / 2 + 1) + ((fParam p + 1) / 2 + 1) := by ring
    have hstep : b₁.col - colOffset (fParam p) b₁.level + 1 - b₁.row ≤ (fParam p + 1) / 2 := by
      omega
    linarith

/-- Matrix row interval start of block `b`. -/
def PartBlock.rowStart (n p : ℕ) (b : PartBlock) : ℕ :=
  gridPt n p b.level b.row

/-- Matrix row interval end (exclusive) of block `b`. -/
def PartBlock.rowEnd (n p : ℕ) (b : PartBlock) : ℕ :=
  gridPt n p b.level (b.row + 1)

/-- Matrix column interval start of block `b`. -/
def PartBlock.colStart (n p : ℕ) (b : PartBlock) : ℕ :=
  gridPt n p b.level b.col

/-- Matrix column interval end (exclusive) of block `b`. -/
def PartBlock.colEnd (n p : ℕ) (b : PartBlock) : ℕ :=
  gridPt n p b.level (b.col + 1)

/-- Membership of matrix cell `(i, j)` in block `b`. -/
def PartBlock.ContainsCell (n p : ℕ) (b : PartBlock) (i j : ℕ) : Prop :=
  b.rowStart n p ≤ i ∧ i < b.rowEnd n p ∧ b.colStart n p ≤ j ∧ j < b.colEnd n p

/-- Characterization of cell membership in a block. -/
theorem PartBlock.containsCell_iff {n p : ℕ} {b : PartBlock} {i j : ℕ} :
    b.ContainsCell n p i j ↔
      b.rowStart n p ≤ i ∧ i < b.rowEnd n p ∧ b.colStart n p ≤ j ∧ j < b.colEnd n p :=
  Iff.rfl

theorem PartBlock.rowStart_le_mid (n p : ℕ) (b : PartBlock) :
    b.rowStart n p ≤ gridPt n p (b.level + 1) (2 * b.row + 1) := by
  unfold PartBlock.rowStart
  rw [← gridPt_succ_two_mul]
  exact gridPt_mono n p (b.level + 1) (Nat.le_succ _)

theorem PartBlock.mid_le_rowEnd (n p : ℕ) (b : PartBlock) :
    gridPt n p (b.level + 1) (2 * b.row + 1) ≤ b.rowEnd n p := by
  unfold PartBlock.rowEnd
  rw [← gridPt_succ_two_mul n p b.level (b.row + 1)]
  exact gridPt_mono n p (b.level + 1) (show 2 * b.row + 1 ≤ 2 * (b.row + 1) by omega)

theorem PartBlock.colStart_le_mid (n p : ℕ) (b : PartBlock) :
    b.colStart n p ≤ gridPt n p (b.level + 1) (2 * b.col + 1) := by
  unfold PartBlock.colStart
  rw [← gridPt_succ_two_mul]
  exact gridPt_mono n p (b.level + 1) (Nat.le_succ _)

theorem PartBlock.mid_le_colEnd (n p : ℕ) (b : PartBlock) :
    gridPt n p (b.level + 1) (2 * b.col + 1) ≤ b.colEnd n p := by
  unfold PartBlock.colEnd
  rw [← gridPt_succ_two_mul n p b.level (b.col + 1)]
  exact gridPt_mono n p (b.level + 1) (show 2 * b.col + 1 ≤ 2 * (b.col + 1) by omega)

theorem PartBlock.rowEnd_le_top (n p : ℕ) (b : PartBlock) : b.rowEnd n p ≤ n + 1 :=
  gridPt_le_top n p b.level (b.row + 1)

theorem PartBlock.colEnd_le_top (n p : ℕ) (b : PartBlock) : b.colEnd n p ≤ n + 1 :=
  gridPt_le_top n p b.level (b.col + 1)

theorem PartBlock.rowEnd_sub_rowStart_le {n p : ℕ} (hp : 1 ≤ p) (b : PartBlock) :
    b.rowEnd n p - b.rowStart n p ≤ thetaLevel n p b.level :=
  gridPt_step_le n hp b.level b.row

theorem PartBlock.colEnd_sub_colStart_le {n p : ℕ} (hp : 1 ≤ p) (b : PartBlock) :
    b.colEnd n p - b.colStart n p ≤ thetaLevel n p b.level :=
  gridPt_step_le n hp b.level b.col

theorem PartBlock.colEnd_eq_top_of_containsCell_n {n p i : ℕ} {b : PartBlock}
    (hc : b.ContainsCell n p i n) : b.colEnd n p = n + 1 := by
  have h1 := hc.2.2.2
  have h2 := b.colEnd_le_top n p
  omega

theorem PartBlock.colEnd_sub_colStart_eq_of_dvd {n p i j : ℕ} (hp : 1 ≤ p) {b : PartBlock}
    (hc : b.ContainsCell n p i j) (hjn : j ≤ n) (hdvd : 2 ^ b.level * fParam p ∣ n + 1) :
    b.colEnd n p - b.colStart n p = thetaLevel n p b.level := by
  have h1 := gridIndex_spec n hp b.level hjn
  have h2 := gridIndex_unique n p b.level j b.col hc.2.2.1 hc.2.2.2 h1.2.1 h1.2.2
  have hcol_le : b.col + 1 ≤ 2 ^ b.level * fParam p := by omega
  have hcs : b.colStart n p = b.col * thetaLevel n p b.level :=
    gridPt_eq_mul_of_dvd n hp b.level hdvd b.col (by omega)
  have hce : b.colEnd n p = (b.col + 1) * thetaLevel n p b.level :=
    gridPt_eq_mul_of_dvd n hp b.level hdvd (b.col + 1) hcol_le
  rw [hce, hcs]
  ring_nf
  omega

/-- Block extremities `LUE, RUE, LLE, RLE` of Section 4.2 (`main.tex:324–327`). -/
def PartBlock.extremities (n p : ℕ) (b : PartBlock) :
    (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  ((b.rowStart n p, b.colStart n p),
   (b.rowStart n p, b.colEnd n p - 1),
   (b.rowEnd n p - 1, b.colStart n p),
   (b.rowEnd n p - 1, b.colEnd n p - 1))

/-- The four subblocks of a block under the four-splitting technique (`main.tex:361`):
leftmost lower (`LL`), leftmost upper (`LU`), rightmost lower (`RL`), rightmost upper (`RU`). -/
inductive SubblockKind : Type where
  /-- Leftmost lower subblock `LL` (evaluated first, Step 1). -/
  | LL : SubblockKind
  /-- Leftmost upper subblock `LU` (evaluated second, Step 2). -/
  | LU : SubblockKind
  /-- Rightmost lower subblock `RL` (evaluated third, Step 3). -/
  | RL : SubblockKind
  /-- Rightmost upper subblock `RU` (evaluated fourth, Step 4). -/
  | RU : SubblockKind
  deriving DecidableEq

/-- Execution step index of each subblock in Algorithm 3 (`0: LL`, `1: LU`, `2: RL`, `3: RU`). -/
def SubblockKind.stepOrder : SubblockKind → ℕ
  | .LL => 0
  | .LU => 1
  | .RL => 2
  | .RU => 3

/-- Membership of cell `(i, j)` in subblock `s` of block `b` under four-splitting
(`main.tex:269–271, 361–370`). -/
def PartBlock.SubblockContains (n p : ℕ) (b : PartBlock) (s : SubblockKind) (i j : ℕ) : Prop :=
  let rMid := gridPt n p (b.level + 1) (2 * b.row + 1)
  let cMid := gridPt n p (b.level + 1) (2 * b.col + 1)
  match s with
  | .LL => rMid ≤ i ∧ i < b.rowEnd n p ∧ b.colStart n p ≤ j ∧ j < cMid
  | .LU => b.rowStart n p ≤ i ∧ i < rMid ∧ b.colStart n p ≤ j ∧ j < cMid
  | .RL => rMid ≤ i ∧ i < b.rowEnd n p ∧ cMid ≤ j ∧ j < b.colEnd n p
  | .RU => b.rowStart n p ≤ i ∧ i < rMid ∧ cMid ≤ j ∧ j < b.colEnd n p

/-- **Remark 1 item 1 (`main.tex:298`)**: for a block on the first diagonal (`row = col`), the
`LL` subblock contains no upper-triangular cell (`i ≤ j`), so the block splits into three
subblocks (`LU`, `RL`, `RU`). -/
theorem first_diag_LL_empty (n p : ℕ) {b : PartBlock} (hdiag : b.row = b.col)
    {i j : ℕ} (hij : i ≤ j) : ¬ b.SubblockContains n p .LL i j := by
  intro h
  simp only [PartBlock.SubblockContains, hdiag] at h
  omega

/-- Every cell `(i, j)` in a block `b` belongs to a unique subblock `s ∈ {LL, LU, RL, RU}`. -/
theorem existsUnique_subblock_of_cell (n p : ℕ) (b : PartBlock) {i j : ℕ}
    (h : b.ContainsCell n p i j) :
    ∃! s : SubblockKind, b.SubblockContains n p s i j := by
  obtain ⟨hr0, hr1, hc0, hc1⟩ := h
  by_cases hri : i < gridPt n p (b.level + 1) (2 * b.row + 1)
  · by_cases hcj : j < gridPt n p (b.level + 1) (2 * b.col + 1)
    · refine ⟨.LU, ⟨hr0, hri, hc0, hcj⟩, fun s hs ↦ ?_⟩
      cases s <;> simp only [PartBlock.SubblockContains] at hs <;> first | rfl | omega
    · refine ⟨.RU, ⟨hr0, hri, by omega, hc1⟩, fun s hs ↦ ?_⟩
      cases s <;> simp only [PartBlock.SubblockContains] at hs <;> first | rfl | omega
  · by_cases hcj : j < gridPt n p (b.level + 1) (2 * b.col + 1)
    · refine ⟨.LL, ⟨by omega, hr1, hc0, hcj⟩, fun s hs ↦ ?_⟩
      cases s <;> simp only [PartBlock.SubblockContains] at hs <;> first | rfl | omega
    · refine ⟨.RL, ⟨by omega, hr1, by omega, hc1⟩, fun s hs ↦ ?_⟩
      cases s <;> simp only [PartBlock.SubblockContains] at hs <;> first | rfl | omega

/-- **Intra-block subblock dependency order (`main.tex:363–370`)**: if `(i', j')` is a dependency
of `(i, j)` (`i ≤ i' ≤ j' ≤ j`) inside the same block `b`, then the subblock of `(i', j')` is
evaluated no later than the subblock of `(i, j)` under `LL → LU → RL → RU`. -/
theorem subblock_stepOrder_le_of_subinterval (n p : ℕ) (b : PartBlock)
    {s₁ s₂ : SubblockKind} {i i' j' j : ℕ}
    (h1 : b.SubblockContains n p s₁ i' j') (h2 : b.SubblockContains n p s₂ i j)
    (hii' : i ≤ i') (hj'j : j' ≤ j) : s₁.stepOrder ≤ s₂.stepOrder := by
  have hrle : b.rowStart n p ≤ gridPt n p (b.level + 1) (2 * b.row + 1) := by
    unfold PartBlock.rowStart
    rw [← gridPt_succ_two_mul]
    exact gridPt_mono n p (b.level + 1) (Nat.le_succ _)
  have hcle : b.colStart n p ≤ gridPt n p (b.level + 1) (2 * b.col + 1) := by
    unfold PartBlock.colStart
    rw [← gridPt_succ_two_mul]
    exact gridPt_mono n p (b.level + 1) (Nat.le_succ _)
  cases s₁ <;> cases s₂ <;>
    simp only [PartBlock.SubblockContains, SubblockKind.stepOrder] at h1 h2 ⊢ <;> omega

/-! ### Exact cell-to-block assignment and dependency acyclicity -/

private def ownerBlockAux (n p i j : ℕ) : ℕ → PartBlock
  | 0 => ⟨0, gridIndex n p 0 i, gridIndex n p 0 j⟩
  | l + 1 =>
    let S := fParam p
    let m := S / 2
    let h := (S + 1) / 2
    let prev := ownerBlockAux n p i j l
    if prev.level < l then prev
    else if l = 0 then
      if prev.col < prev.row + m then prev
      else ⟨1, gridIndex n p 1 i, gridIndex n p 1 j⟩
    else
      if prev.col - colOffset S l < prev.row + h then prev
      else ⟨l + 1, gridIndex n p (l + 1) i, gridIndex n p (l + 1) j⟩

/-- The unique block in the `k`-fragmented irregular partition containing upper-triangular cell
`(i, j)` (`0 ≤ i ≤ j ≤ n`). -/
def ownerBlock (n p k i j : ℕ) : PartBlock :=
  ownerBlockAux n p i j k

private theorem ownerBlockAux_spec (n : ℕ) {p : ℕ} (hp : 1 ≤ p)
    {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    ∀ l, (ownerBlockAux n p i j l).IsValid p l ∧
      (ownerBlockAux n p i j l).ContainsCell n p i j ∧
      (ownerBlockAux n p i j l).row = gridIndex n p (ownerBlockAux n p i j l).level i ∧
      (ownerBlockAux n p i j l).col = gridIndex n p (ownerBlockAux n p i j l).level j := by
  have hS : 2 ≤ fParam p := two_le_fParam hp
  intro l
  induction l with
  | zero =>
    have hi := gridIndex_spec n hp 0 (hij.trans hjn)
    have hj := gridIndex_spec n hp 0 hjn
    have hle := gridIndex_mono n hp 0 hij hjn
    simp only [pow_zero, one_mul] at hi hj
    refine ⟨PartBlock.isValid_k_zero.2 ⟨rfl, hle, hj.1⟩,
      ⟨hi.2.1, hi.2.2, hj.2.1, hj.2.2⟩, rfl, rfl⟩
  | succ l ih =>
    obtain ⟨hv_prev, hc_prev, hr_prev, hcol_prev⟩ := ih
    have hprev_le : (ownerBlockAux n p i j l).level ≤ l := PartBlock.level_le_k hv_prev
    simp only [ownerBlockAux]
    by_cases hlt : (ownerBlockAux n p i j l).level < l
    · simp only [hlt, ↓reduceIte]
      refine ⟨?_, hc_prev, hr_prev, hcol_prev⟩
      have hl0 : l ≠ 0 := by omega
      by_cases hpl0 : (ownerBlockAux n p i j l).level = 0
      · rw [PartBlock.isValid_level_zero (Nat.succ_ne_zero l) hpl0]
        exact (PartBlock.isValid_level_zero hl0 hpl0).1 hv_prev
      · rw [PartBlock.isValid_level_pos (Nat.succ_ne_zero l) hpl0]
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := (PartBlock.isValid_level_pos hl0 hpl0).1 hv_prev
        exact ⟨by omega, a2, a3, a4, a5, fun _ ↦ a6 hlt⟩
    · have hpeq : (ownerBlockAux n p i j l).level = l := by omega
      simp only [hlt, ↓reduceIte]
      by_cases hl0 : l = 0
      · subst hl0
        simp only [↓reduceIte]
        by_cases hkeep :
            (ownerBlockAux n p i j 0).col < (ownerBlockAux n p i j 0).row + fParam p / 2
        · simp only [hkeep, ↓reduceIte]
          refine ⟨?_, hc_prev, hr_prev, hcol_prev⟩
          rw [PartBlock.isValid_level_zero (Nat.succ_ne_zero 0) hpeq]
          have h0 := PartBlock.isValid_k_zero.1 hv_prev
          exact ⟨h0.2.1, h0.2.2, hkeep⟩
        · simp only [hkeep, ↓reduceIte]
          have hi1 := gridIndex_spec n hp 1 (hij.trans hjn)
          have hj1 := gridIndex_spec n hp 1 hjn
          have hidiv : gridIndex n p 1 i / 2 = (ownerBlockAux n p i j 0).row := by
            rw [hr_prev, hpeq]; exact gridIndex_succ_div_two n hp 0 (hij.trans hjn)
          have hjdiv : gridIndex n p 1 j / 2 = (ownerBlockAux n p i j 0).col := by
            rw [hcol_prev, hpeq]; exact gridIndex_succ_div_two n hp 0 hjn
          have h0 := PartBlock.isValid_k_zero.1 hv_prev
          have hmh : fParam p / 2 + (fParam p + 1) / 2 = fParam p := by omega
          have hoff : colOffset (fParam p) 1 = 2 * (fParam p / 2) := by
            rw [colOffset_pos _ _ (by omega), pow_one]; omega
          refine ⟨?_, ⟨hi1.2.1, hi1.2.2, hj1.2.1, hj1.2.2⟩, trivial, trivial⟩
          rw [PartBlock.isValid_level_pos (Nat.succ_ne_zero 0) one_ne_zero]
          dsimp only
          have hrow_lt : gridIndex n p 1 i < 2 * ((fParam p + 1) / 2) := by omega
          have hcol_ge : colOffset (fParam p) 1 ≤ gridIndex n p 1 j := by rw [hoff]; omega
          have hdiv_le : gridIndex n p 1 i / 2 ≤
              (gridIndex n p 1 j - colOffset (fParam p) 1) / 2 := by rw [hoff]; omega
          exact ⟨le_rfl, hrow_lt, hcol_ge, hj1.1, hdiv_le, fun h ↦ absurd h (lt_irrefl _)⟩
      · simp only [hl0, ↓reduceIte]
        by_cases hkeep :
            (ownerBlockAux n p i j l).col - colOffset (fParam p) l <
              (ownerBlockAux n p i j l).row + (fParam p + 1) / 2
        · simp only [hkeep, ↓reduceIte]
          refine ⟨?_, hc_prev, hr_prev, hcol_prev⟩
          have hpne : (ownerBlockAux n p i j l).level ≠ 0 := by omega
          rw [PartBlock.isValid_level_pos (Nat.succ_ne_zero l) hpne]
          obtain ⟨a1, a2, a3, a4, a5, _⟩ := (PartBlock.isValid_level_pos hl0 hpne).1 hv_prev
          exact ⟨by omega, a2, a3, a4, a5, fun _ ↦ by rwa [hpeq]⟩
        · simp only [hkeep, ↓reduceIte]
          have hi1 := gridIndex_spec n hp (l + 1) (hij.trans hjn)
          have hj1 := gridIndex_spec n hp (l + 1) hjn
          have hidiv : gridIndex n p (l + 1) i / 2 = (ownerBlockAux n p i j l).row := by
            rw [hr_prev, hpeq]; exact gridIndex_succ_div_two n hp l (hij.trans hjn)
          have hjdiv : gridIndex n p (l + 1) j / 2 = (ownerBlockAux n p i j l).col := by
            rw [hcol_prev, hpeq]; exact gridIndex_succ_div_two n hp l hjn
          have hpne : (ownerBlockAux n p i j l).level ≠ 0 := by omega
          obtain ⟨_, hrow, hoff_p, hcol_p, _, _⟩ := (PartBlock.isValid_level_pos hl0 hpne).1 hv_prev
          rw [hpeq] at hoff_p hcol_p
          have hco_p := colOffset_pos (fParam p) l hl0
          have hco_s := colOffset_pos (fParam p) (l + 1) (Nat.succ_ne_zero l)
          have hpow : 2 ^ (l + 1) * fParam p = 2 * (2 ^ l * fParam p) := by ring
          have hcl_p := colOffset_le (fParam p) l (by omega) (Nat.pos_of_ne_zero hl0)
          have hco_rel : colOffset (fParam p) (l + 1) =
              2 * (colOffset (fParam p) l + (fParam p + 1) / 2) := by omega
          refine ⟨?_, ⟨hi1.2.1, hi1.2.2, hj1.2.1, hj1.2.2⟩, trivial, trivial⟩
          rw [PartBlock.isValid_level_pos (Nat.succ_ne_zero l) (Nat.succ_ne_zero l)]
          dsimp only
          have hrow_lt : gridIndex n p (l + 1) i < 2 * ((fParam p + 1) / 2) := by omega
          have hcol_ge : colOffset (fParam p) (l + 1) ≤ gridIndex n p (l + 1) j := by
            rw [hco_rel]; omega
          have hdiv_le : gridIndex n p (l + 1) i / 2 ≤
              (gridIndex n p (l + 1) j - colOffset (fParam p) (l + 1)) / 2 := by
            rw [hco_rel]; omega
          exact ⟨le_rfl, hrow_lt, hcol_ge, hj1.1, hdiv_le, fun h ↦ absurd h (lt_irrefl _)⟩

private theorem upper_triangle_of_level_lt (n : ℕ) {p k : ℕ} (hp : 1 ≤ p)
    {b : PartBlock} (hvb : b.IsValid p k) {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n)
    (hbr : b.row = gridIndex n p b.level i) (hbc : b.col = gridIndex n p b.level j) :
    ∀ d l, l + d + 1 = b.level →
      gridIndex n p l i < (fParam p + 1) / 2 ∧
        2 ^ l * fParam p - (fParam p + 1) / 2 ≤ gridIndex n p l j ∧
        gridIndex n p l i + (2 ^ l * fParam p - (fParam p + 1) / 2) ≤ gridIndex n p l j := by
  have hS : 2 ≤ fParam p := two_le_fParam hp
  intro d
  induction d with
  | zero =>
    intro l hd
    have hbl : b.level = l + 1 := by omega
    have hbne : b.level ≠ 0 := by omega
    have hk : k ≠ 0 := by
      intro hk0; have := PartBlock.level_le_k (hk0 ▸ hvb); omega
    obtain ⟨_, hbrow, hboff, _, hbdiv, _⟩ := (PartBlock.isValid_level_pos hk hbne).1 hvb
    have hri : gridIndex n p l i = b.row / 2 := by
      rw [hbr, hbl, gridIndex_succ_div_two n hp l (hij.trans hjn)]
    have hcj : gridIndex n p l j = b.col / 2 := by
      rw [hbc, hbl, gridIndex_succ_div_two n hp l hjn]
    have hco := colOffset_pos (fParam p) (l + 1) (Nat.succ_ne_zero l)
    rw [hbl, hco] at hboff hbdiv
    have hpow : 2 ^ (l + 1) * fParam p = 2 * (2 ^ l * fParam p) := by ring
    have hle2 := colOffset_le (fParam p) (l + 1) (by omega) (Nat.succ_pos l)
    omega
  | succ d ih =>
    intro l hd
    have hih := ih (l + 1) (by omega)
    have hri : gridIndex n p l i = gridIndex n p (l + 1) i / 2 :=
      (gridIndex_succ_div_two n hp l (hij.trans hjn)).symm
    have hcj : gridIndex n p l j = gridIndex n p (l + 1) j / 2 :=
      (gridIndex_succ_div_two n hp l hjn).symm
    have hpow : 2 ^ (l + 1) * fParam p = 2 * (2 ^ l * fParam p) := by ring
    have hle_l : (fParam p + 1) / 2 ≤ 2 ^ l * fParam p := by
      have h1 : (fParam p + 1) / 2 ≤ fParam p := by omega
      have h2 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
      nlinarith
    omega

private theorem not_level_lt_of_dom (n : ℕ) {p k : ℕ} (hp : 1 ≤ p)
    {a b : PartBlock} (hva : a.IsValid p k) (hvb : b.IsValid p k)
    {i i' j' j : ℕ} (hii' : i ≤ i') (hi'j' : i' ≤ j') (hj'j : j' ≤ j) (hjn : j ≤ n)
    (har : a.row = gridIndex n p a.level i) (hac : a.col = gridIndex n p a.level j)
    (hbr : b.row = gridIndex n p b.level i') (hbc : b.col = gridIndex n p b.level j')
    (hlt : a.level < b.level) : False := by
  have hS : 2 ≤ fParam p := two_le_fParam hp
  have hk : k ≠ 0 := by
    intro hk0; have := PartBlock.level_le_k (hk0 ▸ hvb); omega
  have ht := upper_triangle_of_level_lt n hp hvb hi'j' (hj'j.trans hjn) hbr hbc
    (b.level - a.level - 1) a.level (by omega)
  have hi_le : a.row ≤ gridIndex n p a.level i' := by
    rw [har]; exact gridIndex_mono n hp a.level hii' (hi'j'.trans (hj'j.trans hjn))
  have hj_le : gridIndex n p a.level j' ≤ a.col := by
    rw [hac]; exact gridIndex_mono n hp a.level hj'j hjn
  by_cases ha0 : a.level = 0
  · have h0 := (PartBlock.isValid_level_zero hk ha0).1 hva
    rw [ha0, pow_zero, one_mul] at ht
    rw [ha0] at hi_le hj_le
    have hmh : fParam p / 2 + (fParam p + 1) / 2 = fParam p := by omega
    omega
  · have ha := (PartBlock.isValid_level_pos hk ha0).1 hva
    have hkeep := ha.2.2.2.2.2 (lt_of_lt_of_le hlt (PartBlock.level_le_k hvb))
    have hco := colOffset_pos (fParam p) a.level ha0
    have hle_a := colOffset_le (fParam p) a.level (by omega) (Nat.pos_of_ne_zero ha0)
    have h2h : 2 * ((fParam p + 1) / 2) = (fParam p + 1) / 2 + (fParam p + 1) / 2 := by ring
    have hoff_le : colOffset (fParam p) a.level ≤ a.col := ha.2.2.1
    rw [hco] at hkeep hoff_le
    omega

private theorem valid_block_eq_of_containsCell (n : ℕ) {p k : ℕ} (hp : 1 ≤ p)
    {b₁ b₂ : PartBlock} (hv₁ : b₁.IsValid p k) (hv₂ : b₂.IsValid p k)
    {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n)
    (hc₁ : b₁.ContainsCell n p i j) (hc₂ : b₂.ContainsCell n p i j) : b₁ = b₂ := by
  have hidx : ∀ (b : PartBlock), b.ContainsCell n p i j →
      b.row = gridIndex n p b.level i ∧ b.col = gridIndex n p b.level j := fun b hc ↦ by
    have hi := gridIndex_spec n hp b.level (hij.trans hjn)
    have hj := gridIndex_spec n hp b.level hjn
    exact ⟨gridIndex_unique n p b.level i b.row hc.1 hc.2.1 hi.2.1 hi.2.2,
      gridIndex_unique n p b.level j b.col hc.2.2.1 hc.2.2.2 hj.2.1 hj.2.2⟩
  have h1 := hidx b₁ hc₁
  have h2 := hidx b₂ hc₂
  have hlev_eq : b₁.level = b₂.level := by
    rcases lt_trichotomy b₁.level b₂.level with hlt | heq | hgt
    · exact False.elim (not_level_lt_of_dom n hp hv₁ hv₂ le_rfl hij le_rfl hjn
        h1.1 h1.2 h2.1 h2.2 hlt)
    · exact heq
    · exact False.elim (not_level_lt_of_dom n hp hv₂ hv₁ le_rfl hij le_rfl hjn
        h2.1 h2.2 h1.1 h1.2 hgt)
  ext
  · exact hlev_eq
  · rw [h1.1, h2.1, hlev_eq]
  · rw [h1.2, h2.2, hlev_eq]

/-- **Exact disjoint partition theorem**: for all `n`, `p ≥ 1`, and `k`, every upper-triangular
cell `(i, j)` (`0 ≤ i ≤ j ≤ n`) belongs to a unique valid block of the `k`-fragmented irregular
partition, namely `ownerBlock n p k i j`. -/
theorem existsUnique_block_of_cell (n : ℕ) {p k : ℕ} (hp : 1 ≤ p)
    {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    ∃! b : PartBlock, b.IsValid p k ∧ b.ContainsCell n p i j := by
  have hspec := ownerBlockAux_spec n hp hij hjn k
  refine ⟨ownerBlock n p k i j, ⟨hspec.1, hspec.2.1⟩, fun b ⟨hbv, hbc⟩ ↦ ?_⟩
  exact valid_block_eq_of_containsCell n hp hbv hspec.1 hij hjn hbc hspec.2.1

theorem ownerBlock_isValid (n : ℕ) {p k : ℕ} (hp : 1 ≤ p)
    {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) : (ownerBlock n p k i j).IsValid p k :=
  (ownerBlockAux_spec n hp hij hjn k).1

theorem ownerBlock_containsCell (n : ℕ) {p k : ℕ} (hp : 1 ≤ p)
    {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) : (ownerBlock n p k i j).ContainsCell n p i j :=
  (ownerBlockAux_spec n hp hij hjn k).2.1

theorem ownerBlock_eq_of_containsCell (n : ℕ) {p k : ℕ} (hp : 1 ≤ p)
    {b : PartBlock} (hb : b.IsValid p k) {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n)
    (hc : b.ContainsCell n p i j) : ownerBlock n p k i j = b :=
  ((existsUnique_block_of_cell n hp hij hjn).unique
    ⟨ownerBlock_isValid n hp hij hjn, ownerBlock_containsCell n hp hij hjn⟩ ⟨hb, hc⟩)

/-- **Dependency acyclicity (`main.tex:341`)**: if `(i', j')` is a subinterval of `(i, j)`
(`0 ≤ i ≤ i' ≤ j' ≤ j ≤ n`), then the block owning `(i', j')` lies on a diagonal no later than
the block owning `(i, j)`, and strictly earlier whenever the two blocks differ. -/
theorem ownerBlock_diag_le_of_subinterval (n : ℕ) {p k : ℕ} (hp : 1 ≤ p)
    {i i' j' j : ℕ} (hii' : i ≤ i') (hi'j' : i' ≤ j') (hj'j : j' ≤ j) (hjn : j ≤ n) :
    (ownerBlock n p k i' j').diag p k ≤ (ownerBlock n p k i j).diag p k ∧
      (ownerBlock n p k i' j' ≠ ownerBlock n p k i j →
        (ownerBlock n p k i' j').diag p k < (ownerBlock n p k i j).diag p k) := by
  have hs1 := ownerBlockAux_spec n hp hi'j' (hj'j.trans hjn) k
  have hs2 := ownerBlockAux_spec n hp (hii'.trans (hi'j'.trans hj'j)) hjn k
  have hv1 : (ownerBlock n p k i' j').IsValid p k := hs1.1
  have hv2 : (ownerBlock n p k i j).IsValid p k := hs2.1
  have hr1 : (ownerBlock n p k i' j').row = gridIndex n p (ownerBlock n p k i' j').level i' :=
    hs1.2.2.1
  have hc1 : (ownerBlock n p k i' j').col = gridIndex n p (ownerBlock n p k i' j').level j' :=
    hs1.2.2.2
  have hr2 : (ownerBlock n p k i j).row = gridIndex n p (ownerBlock n p k i j).level i :=
    hs2.2.2.1
  have hc2 : (ownerBlock n p k i j).col = gridIndex n p (ownerBlock n p k i j).level j :=
    hs2.2.2.2
  generalize ownerBlock n p k i' j' = b₁ at hv1 hr1 hc1 ⊢
  generalize ownerBlock n p k i j = b₂ at hv2 hr2 hc2 ⊢
  have hlev_le : b₁.level ≤ b₂.level := by
    by_contra hgt
    push Not at hgt
    exact not_level_lt_of_dom n hp hv2 hv1 hii' hi'j' hj'j hjn hr2 hc2 hr1 hc1 hgt
  rcases hlev_le.eq_or_lt with hlev_eq | hlev_lt
  · have hrow_le : b₂.row ≤ b₁.row := by
      rw [hr2, hr1, hlev_eq]
      exact gridIndex_mono n hp b₂.level hii' (hi'j'.trans (hj'j.trans hjn))
    have hcol_le : b₁.col ≤ b₂.col := by
      rw [hc1, hc2, hlev_eq]
      exact gridIndex_mono n hp b₂.level hj'j hjn
    by_cases hcond : k = 0 ∨ b₂.level = 0
    · have hcond1 : k = 0 ∨ b₁.level = 0 := hlev_eq ▸ hcond
      rw [PartBlock.diag_of_level_zero hcond1, PartBlock.diag_of_level_zero hcond]
      have hrc1 : b₁.row ≤ b₁.col := by
        by_cases hk0 : k = 0
        · exact (PartBlock.isValid_k_zero.1 (hk0 ▸ hv1)).2.1
        · exact ((PartBlock.isValid_level_zero hk0 (hcond1.resolve_left hk0)).1 hv1).1
      have hrc2 : b₂.row ≤ b₂.col := by
        by_cases hk0 : k = 0
        · exact (PartBlock.isValid_k_zero.1 (hk0 ▸ hv2)).2.1
        · exact ((PartBlock.isValid_level_zero hk0 (hcond.resolve_left hk0)).1 hv2).1
      refine ⟨by omega, fun hne ↦ ?_⟩
      have hstrict : b₂.row < b₁.row ∨ b₁.col < b₂.col := by
        by_contra h; push Not at h; apply hne; ext <;> omega
      omega
    · have hk0 : k ≠ 0 := fun h ↦ hcond (Or.inl h)
      have hl2 : b₂.level ≠ 0 := fun h ↦ hcond (Or.inr h)
      have hl1 : b₁.level ≠ 0 := hlev_eq ▸ hl2
      rw [PartBlock.diag_of_level_pos hk0 hl1, PartBlock.diag_of_level_pos hk0 hl2, hlev_eq]
      have h1 := (PartBlock.isValid_level_pos hk0 hl1).1 hv1
      have h2 := (PartBlock.isValid_level_pos hk0 hl2).1 hv2
      rw [hlev_eq] at h1
      have hsub1 : b₁.row ≤ b₁.col - colOffset (fParam p) b₂.level + 1 := by omega
      have hsub2 : b₂.row ≤ b₂.col - colOffset (fParam p) b₂.level + 1 := by omega
      refine ⟨by omega, fun hne ↦ ?_⟩
      have hstrict : b₂.row < b₁.row ∨ b₁.col < b₂.col := by
        by_contra h; push Not at h; apply hne; ext <;> omega
      omega
  · have hstrict := PartBlock.diag_lt_of_level_lt hv1 hv2 hlev_lt
    exact ⟨hstrict.le, fun _ ↦ hstrict⟩

/-- **Row-0 uniqueness per diagonal**: at most one valid block on any diagonal `d` contains a
cell from row `0`. -/
theorem row_zero_block_unique_on_diag (n : ℕ) {p k : ℕ} (hp : 1 ≤ p)
    {b₁ b₂ : PartBlock} (hv₁ : b₁.IsValid p k) (hv₂ : b₂.IsValid p k)
    (hdiag : b₁.diag p k = b₂.diag p k)
    {j₁ j₂ : ℕ} (hc₁ : b₁.ContainsCell n p 0 j₁) (hc₂ : b₂.ContainsCell n p 0 j₂) :
    b₁ = b₂ := by
  have hr1 : b₁.row = 0 := by
    by_contra hne
    have := one_le_gridPt_of_pos n hp b₁.level (Nat.pos_of_ne_zero hne)
    exact absurd hc₁.1 (by unfold PartBlock.rowStart; omega)
  have hr2 : b₂.row = 0 := by
    by_contra hne
    have := one_le_gridPt_of_pos n hp b₂.level (Nat.pos_of_ne_zero hne)
    exact absurd hc₂.1 (by unfold PartBlock.rowStart; omega)
  have hlev_eq : b₁.level = b₂.level := by
    rcases lt_trichotomy b₁.level b₂.level with hlt | heq | hgt
    · exact absurd hdiag (PartBlock.diag_lt_of_level_lt hv₁ hv₂ hlt).ne
    · exact heq
    · exact absurd hdiag.symm (PartBlock.diag_lt_of_level_lt hv₂ hv₁ hgt).ne
  ext
  · exact hlev_eq
  · rw [hr1, hr2]
  · by_cases hcond : k = 0 ∨ b₂.level = 0
    · have hcond1 : k = 0 ∨ b₁.level = 0 := hlev_eq ▸ hcond
      rw [PartBlock.diag_of_level_zero hcond1, PartBlock.diag_of_level_zero hcond,
        hr1, hr2] at hdiag
      omega
    · have hk0 : k ≠ 0 := fun h ↦ hcond (Or.inl h)
      have hl2 : b₂.level ≠ 0 := fun h ↦ hcond (Or.inr h)
      have hl1 : b₁.level ≠ 0 := hlev_eq ▸ hl2
      rw [PartBlock.diag_of_level_pos hk0 hl1, PartBlock.diag_of_level_pos hk0 hl2,
        hlev_eq, hr1, hr2] at hdiag
      have h1 := (PartBlock.isValid_level_pos hk0 hl1).1 hv₁
      have h2 := (PartBlock.isValid_level_pos hk0 hl2).1 hv₂
      rw [hlev_eq] at h1
      omega

/-! ### Diagonal-ordered block enumeration, Figure 5 verification & snake-like mapping -/

/-- Valid blocks on a given diagonal `d` (`0 ≤ d < totalDiagonals p k`), ordered from upper-left
to lower-right (increasing `row`, `main.tex:345`). -/
def blocksOnDiag (p k d : ℕ) : List PartBlock :=
  let S := fParam p
  let m := S / 2
  let h := (S + 1) / 2
  if k = 0 then
    if d < S then (List.range (S - d)).map fun r ↦ ⟨0, r, r + d⟩ else []
  else if d < m then
    (List.range (S - d)).map fun r ↦ ⟨0, r, r + d⟩
  else
    let rem := d - m
    let l := min k (rem / (h + 1) + 1)
    let t := d - m - (l - 1) * (h + 1)
    let off := colOffset S l
    ((List.range (2 * h)).filter fun r ↦
      r ≤ t + (2 * h - 1) ∧ t + r ≥ 1 ∧
      t + r - 1 < 2 * h ∧ r / 2 ≤ (t + r - 1) / 2).map fun r ↦
      ⟨l, r, off + (t + r - 1)⟩

/-- All blocks of the `k`-fragmented irregular partition, concatenated in diagonal order
`d = 0, 1, …, totalDiagonals p k - 1` (`main.tex:345`). -/
def allBlocks (p k : ℕ) : List PartBlock :=
  (List.range (totalDiagonals p k)).flatMap (blocksOnDiag p k)

/-- Total number of blocks in the `k`-fragmented irregular partition. -/
def totalBlocks (p k : ℕ) : ℕ :=
  (allBlocks p k).length

/-- Total number of subblocks in the four-splitting partition. -/
def totalSubblocks (p k : ℕ) : ℕ :=
  ((allBlocks p k).map (PartBlock.subblockCount k)).sum

/-- Exact values of `f(p) = ⌈√(2p)⌉` for the Figure 5 processor counts `p ∈ {3, 4, 5, 6, 7, 8}`. -/
theorem fParam_figure5_values :
    fParam 3 = 3 ∧ fParam 4 = 3 ∧ fParam 5 = 4 ∧
      fParam 6 = 4 ∧ fParam 7 = 4 ∧ fParam 8 = 4 :=
  ⟨fParam_eq_of_bounds (by omega) (by omega) (by omega),
   fParam_eq_of_bounds (by omega) (by omega) (by omega),
   fParam_eq_of_bounds (by omega) (by omega) (by omega),
   fParam_eq_of_bounds (by omega) (by omega) (by omega),
   fParam_eq_of_bounds (by omega) (by omega) (by omega),
   fParam_eq_of_bounds (by omega) (by omega) (by omega)⟩

/-- **Verification of Figure 5 (`main.tex:292`) and Remark 1 item 5 (`main.tex:302`)**:
* For `p ∈ {3, 4}` (`f(p) = 3`): `(15, 21)` blocks/subblocks when `k = 1`, `(24, 57)` when `k = 2`,
  with `3` blocks on diagonal 1 and `4` blocks on diagonal 3 (`d = 2`).
* For `p ∈ {5, 6, 7, 8}` (`f(p) = 4`): `(19, 36)` blocks/subblocks when `k = 1`, `(28, 72)` when
  `k = 2`. -/
theorem figure5_counts :
    (totalBlocks 3 1 = 15 ∧ totalSubblocks 3 1 = 21 ∧ totalDiagonals 3 1 = 6 ∧
      (blocksOnDiag 3 1 0).length = 3 ∧ (blocksOnDiag 3 1 2).length = 4) ∧
    (totalBlocks 4 1 = 15 ∧ totalSubblocks 4 1 = 21 ∧
      totalBlocks 3 2 = 24 ∧ totalSubblocks 3 2 = 57 ∧ totalDiagonals 3 2 = 9) ∧
    (totalBlocks 5 1 = 19 ∧ totalSubblocks 5 1 = 36 ∧ totalDiagonals 5 1 = 7) ∧
    (totalBlocks 6 1 = 19 ∧ totalSubblocks 6 1 = 36 ∧
      totalBlocks 5 2 = 28 ∧ totalSubblocks 5 2 = 72 ∧ totalDiagonals 5 2 = 10) := by
  obtain ⟨hf3, hf4, hf5, hf6, -, -⟩ := fParam_figure5_values
  have hflat : ∀ p k, allBlocks p k =
      (List.range (totalDiagonals p k)).flatMap (fun d ↦ blocksOnDiag p k d) := fun _ _ ↦ rfl
  unfold totalBlocks totalSubblocks PartBlock.subblockCount
  simp only [hflat]
  unfold totalDiagonals
  have hbod : ∀ p k d, blocksOnDiag p k d =
      (let S := fParam p
       let m := S / 2
       let h := (S + 1) / 2
       if k = 0 then
         if d < S then (List.range (S - d)).map fun r ↦ ⟨0, r, r + d⟩ else []
       else if d < m then
         (List.range (S - d)).map fun r ↦ ⟨0, r, r + d⟩
       else
         let rem := d - m
         let l := min k (rem / (h + 1) + 1)
         let t := d - m - (l - 1) * (h + 1)
         let off := colOffset S l
         ((List.range (2 * h)).filter fun r ↦
           r ≤ t + (2 * h - 1) ∧ t + r ≥ 1 ∧
           t + r - 1 < 2 * h ∧ r / 2 ≤ (t + r - 1) / 2).map fun r ↦
           ⟨l, r, off + (t + r - 1)⟩) := fun _ _ _ ↦ rfl
  simp only [hbod, colOffset, hf3, hf4, hf5, hf6]
  decide

/-- Membership characterization for `blocksOnDiag p k d`. -/
theorem mem_blocksOnDiag_iff {p k d : ℕ} (hp : 1 ≤ p) (hd : d < totalDiagonals p k)
    (b : PartBlock) :
    b ∈ blocksOnDiag p k d ↔ b.IsValid p k ∧ b.diag p k = d := by
  have hS : 2 ≤ fParam p := two_le_fParam hp
  unfold totalDiagonals at hd
  unfold blocksOnDiag
  dsimp only
  by_cases hk : k = 0
  · subst hk
    simp only [zero_mul, add_zero] at hd
    simp only [↓reduceIte, hd, List.mem_map, List.mem_range, PartBlock.isValid_k_zero,
      PartBlock.diag_of_level_zero (Or.inl rfl)]
    constructor
    · rintro ⟨r, hr, rfl⟩; dsimp only; exact ⟨⟨rfl, by omega, by omega⟩, by omega⟩
    · rintro ⟨⟨hl, hrc, hcs⟩, hcd⟩
      refine ⟨b.row, by omega, ?_⟩; ext <;> simp <;> omega
  · simp only [hk, ↓reduceIte]
    by_cases hdm : d < fParam p / 2
    · simp only [hdm, ↓reduceIte, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨(PartBlock.isValid_level_zero hk rfl).2 (by dsimp only; omega),
          by rw [PartBlock.diag_of_level_zero (Or.inr rfl)]; dsimp only; omega⟩
      · rintro ⟨hv, hdg⟩
        by_cases hl0 : b.level = 0
        · rw [PartBlock.isValid_level_zero hk hl0] at hv
          rw [PartBlock.diag_of_level_zero (Or.inr hl0)] at hdg
          refine ⟨b.row, by omega, ?_⟩; ext <;> simp <;> omega
        · rw [PartBlock.diag_of_level_pos hk hl0] at hdg; omega
    · simp only [hdm, ↓reduceIte, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      set h := (fParam p + 1) / 2 with hh_def
      have hmh : fParam p / 2 + h = fParam p := by omega
      set l := min k ((d - fParam p / 2) / (h + 1) + 1) with hl_def
      set t := d - fParam p / 2 - (l - 1) * (h + 1) with ht_def
      have hl_pos : 1 ≤ l := le_min (Nat.pos_of_ne_zero hk) (Nat.succ_pos _)
      have hl_ne : l ≠ 0 := by omega
      have hl_le : l ≤ k := Nat.min_le_left _ _
      have hco : 2 * h ≤ 2 ^ l * fParam p := by
        rw [hh_def]; exact colOffset_le (fParam p) l (by omega) hl_pos
      have hco_eq : colOffset (fParam p) l = 2 ^ l * fParam p - 2 * h := by
        rw [hh_def]; exact colOffset_pos (fParam p) l hl_ne
      have ht_bound : (l < k → t ≤ h) ∧ t ≤ 2 * h ∧
          d = fParam p / 2 + (l - 1) * (h + 1) + t := by
        have hdiv : (h + 1) * ((d - fParam p / 2) / (h + 1)) +
            (d - fParam p / 2) % (h + 1) = d - fParam p / 2 :=
          Nat.div_add_mod (d - fParam p / 2) (h + 1)
        have hmod : (d - fParam p / 2) % (h + 1) < h + 1 :=
          Nat.mod_lt (d - fParam p / 2) (Nat.succ_pos h)
        by_cases hmin : (d - fParam p / 2) / (h + 1) + 1 ≤ k
        · have hl_val : l = (d - fParam p / 2) / (h + 1) + 1 := min_eq_right hmin
          have hsub : l - 1 = (d - fParam p / 2) / (h + 1) := by omega
          have hprod : (l - 1) * (h + 1) = (h + 1) * ((d - fParam p / 2) / (h + 1)) := by
            rw [hsub, mul_comm]
          have hle_rem : (l - 1) * (h + 1) ≤ d - fParam p / 2 := by rw [hprod]; omega
          have ht_eq : t = (d - fParam p / 2) % (h + 1) := by
            rw [ht_def]; omega
          refine ⟨fun _ ↦ by omega, by omega, by omega⟩
        · have hl_val : l = k := min_eq_left (by omega)
          have hsub : (k - 1) * (h + 1) ≤ d - fParam p / 2 := by
            have hk_le : k - 1 ≤ (d - fParam p / 2) / (h + 1) := by omega
            have hmul : (h + 1) * (k - 1) ≤ (h + 1) * ((d - fParam p / 2) / (h + 1)) :=
              Nat.mul_le_mul_left (h + 1) hk_le
            rw [mul_comm (h + 1) (k - 1)] at hmul
            omega
          have h1 := pred_mul_add_self (c := h + 1) (Nat.pos_of_ne_zero hk)
          have hle_rem : (l - 1) * (h + 1) ≤ d - fParam p / 2 := by rwa [hl_val]
          have ht_le : t ≤ 2 * h := by
            rw [ht_def, hl_val]
            have : fParam p / 2 + (k - 1) * (h + 1) + 2 * h + 1 = fParam p + k * (h + 1) := by
              linarith
            omega
          refine ⟨fun hlt ↦ absurd hl_val hlt.ne, ht_le, by omega⟩
      constructor
      · rintro ⟨r, ⟨hr, _, htr1, htr2, hdiv2⟩, rfl⟩
        have hcsub : colOffset (fParam p) l + (t + r - 1) - colOffset (fParam p) l = t + r - 1 :=
          Nat.add_sub_cancel_left _ _
        rw [PartBlock.isValid_level_pos hk hl_ne, PartBlock.diag_of_level_pos hk hl_ne]
        dsimp only
        refine ⟨⟨hl_le, by rwa [← hh_def], Nat.le_add_right _ _, by omega, by rwa [hcsub],
          fun hlt ↦ ?_⟩, ?_⟩
        · rw [hcsub, ← hh_def]; have := ht_bound.1 hlt; omega
        · rw [hcsub, ← hh_def]; omega
      · rintro ⟨hv, hdg⟩
        by_cases hb0 : b.level = 0
        · rw [PartBlock.isValid_level_zero hk hb0] at hv
          rw [PartBlock.diag_of_level_zero (Or.inr hb0)] at hdg
          omega
        · obtain ⟨hblk, hbrow, hboff, hbcol, hbdiv, hbtail⟩ :=
            (PartBlock.isValid_level_pos hk hb0).1 hv
          rw [PartBlock.diag_of_level_pos hk hb0] at hdg
          rw [← hh_def] at hbrow hbtail hdg
          have hblev_eq : b.level = l := by
            have hrem : d - fParam p / 2 =
                (h + 1) * (b.level - 1) + (b.col - colOffset (fParam p) b.level + 1 - b.row) := by
              rw [mul_comm (h + 1) (b.level - 1)]; omega
            by_cases hbltk : b.level < k
            · have hlt := hbtail hbltk
              have hq : (d - fParam p / 2) / (h + 1) = b.level - 1 := by
                rw [hrem, Nat.mul_add_div (Nat.succ_pos h),
                  Nat.div_eq_of_lt (by omega), add_zero]
              rw [hl_def, hq]; omega
            · have hbeq : b.level = k := by omega
              have hq : k - 1 ≤ (d - fParam p / 2) / (h + 1) := by
                rw [hrem, hbeq, Nat.mul_add_div (Nat.succ_pos h)]
                exact Nat.le_add_right _ _
              rw [hl_def]; omega
          have hteq : t = b.col - colOffset (fParam p) b.level + 1 - b.row := by
            have hd1 := ht_bound.2.2
            rw [← hblev_eq] at hd1
            omega
          have hbc_co : 2 * h ≤ 2 ^ b.level * fParam p := by
            rw [hh_def]; exact colOffset_le (fParam p) b.level (by omega) (Nat.pos_of_ne_zero hb0)
          have hbc_eq : colOffset (fParam p) b.level = 2 ^ b.level * fParam p - 2 * h := by
            rw [hh_def]; exact colOffset_pos (fParam p) b.level hb0
          have hsub_eq : t + b.row - 1 = b.col - colOffset (fParam p) b.level := by omega
          refine ⟨b.row, ⟨hbrow, by omega, by omega, by omega, by rwa [hsub_eq]⟩, ?_⟩
          ext
          · exact hblev_eq.symm
          · rfl
          · dsimp only; rw [← hblev_eq, hsub_eq]; omega

/-- **Remark 1 item 5 (`main.tex:302`)**: whenever `f(p)` is odd (`1 ≤ p`, `1 ≤ k`), the
diagonal immediately following the transition diagonal of level `1` (diagonal `⌊f(p)/2⌋ + 1`)
has `f(p) + 1` blocks — one more than the `f(p)` blocks of the first diagonal. -/
theorem odd_fParam_peak_diagonal_count {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k)
    (hodd : fParam p % 2 = 1) :
    (blocksOnDiag p k 0).length = fParam p ∧
      (blocksOnDiag p k (fParam p / 2 + 1)).length = fParam p + 1 := by
  have hS : 2 ≤ fParam p := two_le_fParam hp
  have hm_pos : 0 < fParam p / 2 := by omega
  have h2h : 2 * ((fParam p + 1) / 2) = fParam p + 1 := by omega
  have hk0 : k ≠ 0 := by omega
  constructor
  · unfold blocksOnDiag
    dsimp only
    simp only [hk0, ↓reduceIte, hm_pos, List.length_map, List.length_range, Nat.sub_zero]
  · unfold blocksOnDiag
    dsimp only
    have hge : ¬ (fParam p / 2 + 1 < fParam p / 2) := by omega
    simp only [hk0, ↓reduceIte, hge, List.length_map]
    have hdiv1 : (fParam p / 2 + 1 - fParam p / 2) / ((fParam p + 1) / 2 + 1) = 0 :=
      Nat.div_eq_of_lt (by omega)
    have hl1 : min k ((fParam p / 2 + 1 - fParam p / 2) / ((fParam p + 1) / 2 + 1) + 1) = 1 := by
      rw [hdiv1]; omega
    simp only [hl1, Nat.sub_self, zero_mul, Nat.sub_zero]
    have ht1 : fParam p / 2 + 1 - fParam p / 2 = 1 := by omega
    rw [ht1]
    have hfilt : ((List.range (2 * ((fParam p + 1) / 2))).filter fun r ↦
        decide (r ≤ 1 + (2 * ((fParam p + 1) / 2) - 1) ∧ 1 + r ≥ 1 ∧
          1 + r - 1 < 2 * ((fParam p + 1) / 2) ∧ r / 2 ≤ (1 + r - 1) / 2)) =
        List.range (2 * ((fParam p + 1) / 2)) := by
      rw [List.filter_eq_self]
      intro r hr
      rw [List.mem_range] at hr
      simp only [decide_eq_true_eq]
      omega
    rw [hfilt, List.length_range, h2h]

/-- Every diagonal contains at most `f(p) + (f(p) % 2)` blocks. -/
theorem blocksOnDiag_length_le {p k d : ℕ} (hp : 1 ≤ p) :
    (blocksOnDiag p k d).length ≤ fParam p + fParam p % 2 := by
  have hS : 2 ≤ fParam p := two_le_fParam hp
  unfold blocksOnDiag
  dsimp only
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte]
    split_ifs
    · simp only [List.length_map, List.length_range]; omega
    · simp
  · simp only [hk, ↓reduceIte]
    by_cases hdm : d < fParam p / 2
    · simp only [hdm, ↓reduceIte, List.length_map, List.length_range]; omega
    · simp only [hdm, ↓reduceIte, List.length_map]
      exact (List.length_filter_le _ _).trans (by rw [List.length_range]; omega)

/-- For all `p ≥ 4`, every diagonal has at most `p` blocks, so no processor receives more than one
block on the same diagonal under cyclic assignment. -/
theorem blocksOnDiag_length_le_p {p k d : ℕ} (hp : 4 ≤ p) :
    (blocksOnDiag p k d).length ≤ p := by
  refine (blocksOnDiag_length_le (by omega)).trans ?_
  have hlt : (fParam p - 1) ^ 2 < 2 * p := fParam_pred_sq_lt (by omega)
  have hS : 2 ≤ fParam p := two_le_fParam (by omega)
  obtain ⟨-, hf4, hf5, -, -, -⟩ := fParam_figure5_values
  by_cases hp4 : p = 4
  · subst hp4; rw [hf4]
  by_cases hp5 : p = 5
  · subst hp5; rw [hf5]; omega
  have hp6 : 6 ≤ p := by omega
  by_contra hgt
  push Not at hgt
  have h1 : p ≤ fParam p := by omega
  have h2 : (p - 1) ^ 2 ≤ (fParam p - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h3 : (p - 1) ^ 2 < 2 * p := lt_of_le_of_lt h2 hlt
  have h4 : 2 * p ≤ (p - 1) ^ 2 := by
    have hp1 : 1 ≤ p := by omega
    zify [hp1] at hp6 ⊢
    nlinarith
  omega

/-- Cyclic snake-like processor assignment (`main.tex:345–354`): block at position `idx` in
diagonal order `allBlocks p k` is assigned to processor `idx % p`. -/
def blockProcessor (p : ℕ) (hp : 0 < p) (idx : ℕ) : Fin p :=
  ⟨idx % p, Nat.mod_lt idx hp⟩

@[simp]
theorem blockProcessor_val (p : ℕ) (hp : 0 < p) (idx : ℕ) :
    (blockProcessor p hp idx).val = idx % p := by
  unfold blockProcessor
  rfl

/-- Every diagonal block list `blocksOnDiag p k d` is duplicate-free. -/
theorem blocksOnDiag_nodup (p k d : ℕ) : (blocksOnDiag p k d).Nodup := by
  unfold blocksOnDiag
  dsimp only
  split_ifs
  · exact List.nodup_range.map fun a b h ↦ by injection h
  · exact List.nodup_nil
  · exact List.nodup_range.map fun a b h ↦ by injection h
  · exact (List.nodup_range.filter _).map fun a b h ↦ by injection h

/-- Every block on diagonal `d` (when `k ≥ 1`) shares the same fragmentation level determined by
`d`. -/
theorem level_eq_of_mem_blocksOnDiag {p k d : ℕ} (hk : 1 ≤ k) {b : PartBlock}
    (hb : b ∈ blocksOnDiag p k d) :
    b.level = if d < fParam p / 2 then 0
      else min k ((d - fParam p / 2) / ((fParam p + 1) / 2 + 1) + 1) := by
  unfold blocksOnDiag at hb
  dsimp only at hb
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ↓reduceIte] at hb
  split_ifs at hb ⊢
  · rw [List.mem_map] at hb; obtain ⟨_, _, rfl⟩ := hb; rfl
  · rw [List.mem_map] at hb; obtain ⟨_, _, rfl⟩ := hb; rfl

/-- The diagonal-ordered global block list `allBlocks p k` is duplicate-free. -/
theorem allBlocks_nodup {p k : ℕ} (hp : 1 ≤ p) : (allBlocks p k).Nodup := by
  unfold allBlocks
  rw [List.nodup_flatMap]
  refine ⟨fun d _ ↦ blocksOnDiag_nodup p k d, ?_⟩
  exact List.nodup_range.pairwise_of_forall_ne fun d₁ hd₁ d₂ hd₂ hne b hb₁ hb₂ ↦ by
    rw [List.mem_range] at hd₁ hd₂
    have h1 := (mem_blocksOnDiag_iff hp hd₁ b).1 hb₁
    have h2 := (mem_blocksOnDiag_iff hp hd₂ b).1 hb₂
    exact hne (h1.2.symm.trans h2.2)

/-- Membership in `allBlocks p k` is equivalent to `PartBlock.IsValid p k`. -/
theorem mem_allBlocks_iff {p k : ℕ} (hp : 1 ≤ p) (b : PartBlock) :
    b ∈ allBlocks p k ↔ b.IsValid p k := by
  unfold allBlocks
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨d, hd, hbd⟩
    rw [List.mem_range] at hd
    exact ((mem_blocksOnDiag_iff hp hd b).1 hbd).1
  · intro hv
    exact ⟨b.diag p k, List.mem_range.2 (PartBlock.diag_lt_totalDiagonals hp hv),
      (mem_blocksOnDiag_iff hp (PartBlock.diag_lt_totalDiagonals hp hv) b).2 ⟨hv, rfl⟩⟩

private theorem list_sum_flatMap {α : Type*} (g : α → List ℕ) :
    ∀ l : List α, (l.flatMap g).sum = (l.map fun a ↦ (g a).sum).sum
  | [] => rfl
  | x :: l => by simp [List.flatMap_cons, List.sum_append, list_sum_flatMap g l]

/-- Summing a nonnegative function over `allBlocks p k` splits by diagonal. -/
theorem sum_map_allBlocks (p k : ℕ) (f : PartBlock → ℕ) :
    ((allBlocks p k).map f).sum =
      ((List.range (totalDiagonals p k)).map fun d ↦ ((blocksOnDiag p k d).map f).sum).sum := by
  unfold allBlocks
  rw [List.map_flatMap, list_sum_flatMap]

/-- Number of blocks assigned to processor `q` under cyclic snake-like mapping. -/
def processorBlockCount (p k : ℕ) (hp : 0 < p) (q : Fin p) : ℕ :=
  ((List.range (totalBlocks p k)).filter fun idx ↦ blockProcessor p hp idx = q).length

private theorem count_mod_eq (p : ℕ) (hp : 0 < p) (q : Fin p) :
    ∀ N, ((List.range N).filter fun idx ↦ decide (idx % p = q.1)).length =
      N / p + if q.1 < N % p then 1 else 0
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, count_mod_eq p hp q N]
    simp only [List.filter_cons, List.filter_nil]
    have hmod_lt : N % p < p := Nat.mod_lt N hp
    have hq_lt : q.1 < p := q.2
    have hN := Nat.div_add_mod N p
    by_cases hlast : N % p + 1 = p
    · have hmul : N + 1 = p * (N / p + 1) := by linarith
      have hdiv : (N + 1) / p = N / p + 1 := by
        rw [hmul, Nat.mul_div_cancel_left _ hp]
      have hmod0 : (N + 1) % p = 0 := by
        rw [hmul, Nat.mul_mod_right]
      rw [hdiv, hmod0]
      by_cases hqeq : N % p = q.1
      · simp only [hqeq, decide_true, ↓reduceIte, List.length_singleton, Nat.not_lt_zero,
          lt_irrefl, add_zero]
      · have hqlt : q.1 < N % p := by omega
        simp only [hqeq, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil,
          hqlt, Nat.not_lt_zero, add_zero]
    · have hlt_p : N % p + 1 < p := by omega
      have hmul : N + 1 = p * (N / p) + (N % p + 1) := by linarith
      have hdiv : (N + 1) / p = N / p := by
        rw [hmul, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt_p, add_zero]
      have hmod1 : (N + 1) % p = N % p + 1 := by
        rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_p]
      rw [hdiv, hmod1]
      by_cases hqeq : N % p = q.1
      · simp only [hqeq, decide_true, ↓reduceIte, List.length_singleton, lt_irrefl,
          Nat.lt_succ_self, add_zero]
      · simp only [hqeq, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero]
        by_cases hqlt : q.1 < N % p
        · have hqlt' : q.1 < N % p + 1 := by omega
          simp only [hqlt, hqlt', ↓reduceIte]
        · have hqlt' : ¬ (q.1 < N % p + 1) := by omega
          simp only [hqlt, hqlt', ↓reduceIte]

/-- **Load balancing of snake-like mapping (`main.tex:353`)**: any two processors receive block
counts differing by at most `1` (every processor gets either `⌊N / p⌋` or `⌈N / p⌉` blocks). -/
theorem processor_load_diff_le_one (p k : ℕ) (hp : 0 < p) (q₁ q₂ : Fin p) :
    processorBlockCount p k hp q₁ ≤ processorBlockCount p k hp q₂ + 1 := by
  have heq : ∀ q : Fin p,
      processorBlockCount p k hp q =
        totalBlocks p k / p + if q.1 < totalBlocks p k % p then 1 else 0 := fun q ↦ by
    unfold processorBlockCount
    have hfilt : (fun idx ↦ decide (blockProcessor p hp idx = q)) =
        (fun idx ↦ decide (idx % p = q.1)) := by
      funext idx
      simp [blockProcessor, Fin.ext_iff]
    rw [hfilt]
    exact count_mod_eq p hp q (totalBlocks p k)
  rw [heq q₁, heq q₂]
  split_ifs <;> omega

/-- Verification of the Section 4.3 example (`main.tex:353`): on `p = 6` processors with `k = 1`,
processor `P₀` receives `4` blocks while `P₁, …, P₅` each receive `3` blocks. -/
theorem section43_six_processor_example :
    processorBlockCount 6 1 (by omega) ⟨0, by omega⟩ = 4 ∧
      ∀ q : Fin 6, q.1 ≠ 0 → processorBlockCount 6 1 (by omega) q = 3 := by
  have htb : totalBlocks 6 1 = 19 := figure5_counts.2.2.2.1
  simp only [processorBlockCount, htb, blockProcessor]
  decide

end Papers.arxiv_2207_06083
