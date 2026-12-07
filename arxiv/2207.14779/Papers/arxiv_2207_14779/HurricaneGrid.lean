module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margarita P. Castro, Merve Bodur, Yongjia
   Song, "Markov Chain-based Policies for Multi-stage Stochastic Integer Linear Programming with
   an Application to Disaster Relief Logistics", arXiv:2207.14779 (v2),
   https://arxiv.org/abs/2207.14779. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2207_14779.MarkovAggregation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hurricane Grid Geometry, Markov Dynamics, Demand, and Modalities (`Appendix B`)

This module formalizes the spatial grid, Markov chain dynamics, Euclidean shelter demand
generation, initial capacity formula, and contingency modality structure of the Hurricane
Disaster Relief (HDR) case study in Appendix B.1–B.4, Figure 4, and Section 4.1–4.2 of Castro,
Bodur, and Song (`arXiv:2207.14779v2`) under standard Lean axioms:

1. **Grid geometry and reachable cone** (`HurricaneCell`, `IsSeaCell`, `IsLandCell`, `cellBox`,
   `hurricaneCellCenter`, `hurricaneCellCenter_mem_cellBox`, `IsHurricaneReachableFrom`,
   `figure4_cone_stages`): rectangular sea ($100 \times 20$) and land ($100 \times 50$) cells in
   `EuclideanSpace ℝ (Fin 2)` together with the horizontal reachability cone.
2. **Intensity and movement Markov chains** (`printedHurricaneIntensityMatrix`,
   `printedHurricaneIntensityMatrix_notMem_rowStochastic`, `hurricaneIntensityMatrix`,
   `hurricaneIntensityMatrix_mem_rowStochastic`, `hurricaneXMoveMatrix`,
   `hurricaneXMoveMatrix_mem_rowStochastic`, `hurricaneXMoveMatrix_appendix_example`,
   `HurricanePhase`, `hurricaneTransitionMatrix`, `hurricaneMarkovTree`,
   `hurricaneMarkovTree_y_eq_stage`, `hurricaneMarkovTree_pmAgg_one_iff`): verification of the
   row-sum discrepancy in the printed intensity matrix, the repaired tridiagonal Pacheco–Batta
   chain, border-respecting normalized horizontal movement, the $3$-attribute Markov scenario
   tree, deterministic upward $y$-progression to landfall, and the `PM` parent-intensity
   characterization.
3. **Euclidean shelter demand generation** (`hurricaneShelterDemand`,
   `hurricaneShelterDemand_nonneg`, `hurricaneShelterDemand_le_dMax`,
   `hurricaneShelterDemand_eq_zero_of_le_dist`,
   `hurricaneShelterDemand_eq_zero_of_intensity_zero`,
   `hurricaneShelterDemand_eq_dMax_of_same_pos_max_intensity`).
4. **Initial capacity and contingency modalities** (`initialCellCapacity`, `CellLocationOption`,
   `ModalityTier`, `ContingencyModality`, `card_contingencyModality_four`,
   `modalityCapIncrement`, `modalityCapIncrement_appendix_example`).

## Main declarations

* `Papers.arxiv_2207_14779.cellBox`, `Papers.arxiv_2207_14779.hurricaneCellCenter`,
  `Papers.arxiv_2207_14779.IsHurricaneReachableFrom`: planar cell boxes, centers, and
  horizontal reachability cone.
* `Papers.arxiv_2207_14779.printedHurricaneIntensityMatrix`,
  `Papers.arxiv_2207_14779.hurricaneIntensityMatrix`,
  `Papers.arxiv_2207_14779.hurricaneXMoveMatrix`,
  `Papers.arxiv_2207_14779.hurricaneTransitionMatrix`,
  `Papers.arxiv_2207_14779.hurricaneMarkovTree`: intensity, horizontal movement, and combined
  $3$-attribute Markov chain scenario tree.
* `Papers.arxiv_2207_14779.hurricaneMarkovTree_pmAgg_one_iff`: equivalence of `PM` ($\bar{s}=1$)
  groups on `hurricaneMarkovTree` via current $(x, y, i)$ state and parent intensity $m^i(a(n))$.
* `Papers.arxiv_2207_14779.hurricaneShelterDemand`,
  `Papers.arxiv_2207_14779.CellLocationOption`, `Papers.arxiv_2207_14779.ModalityTier`,
  `Papers.arxiv_2207_14779.ContingencyModality`,
  `Papers.arxiv_2207_14779.modalityCapIncrement`: shelter demand and $16$-option contingency
  modality increments.

## Source correspondence

* `\label{app:hdr}`, `\label{fig:hurricane_grid}` (`sec-appendix.tex`, Appendix B.1–B.4 of
  `arXiv:2207.14779v2`).
* `\label{sec:application}` (`sec-application.tex`, Sections 4.1–4.2 of `arXiv:2207.14779v2`).

## Formalization Notes

* In Appendix B.2 (`sec-appendix.tex` lines 92–100, `arXiv:2207.14779v2`), the displayed $6\times
  6$ hurricane intensity transition matrix $P$ prints $P_{1,4} = 0.6$ and $P_{4,1} = 1$, giving
  row sums $1.6$ and $2.0$ (`printedHurricaneIntensityMatrix_row_one_sum`,
  `printedHurricaneIntensityMatrix_row_four_sum`,
  `printedHurricaneIntensityMatrix_notMem_rowStochastic`). Setting those two extraneous
  non-adjacent entries to $0$ restores the row-stochastic tridiagonal Pacheco–Batta intensity
  matrix (`hurricaneIntensityMatrix_mem_rowStochastic`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2207_14779

/-! ### 1. Grid Geometry and Reachable Cone (`Appendix B.1` and `Figure 4`) -/

/-- Discrete cell index `(x, y)` on a `width × height` hurricane grid. -/
abbrev HurricaneCell (width height : ℕ) : Type := Fin width × Fin height

/-- Predicate indicating that cell `c` lies strictly below the top row and therefore represents a
sea cell of width `100` and vertical height `20`. -/
def IsSeaCell {width : ℕ} (height : ℕ) (c : Fin width × Fin height) : Prop :=
  c.2.val + 1 < height

/-- Definitional characterization of `IsSeaCell`. -/
theorem isSeaCell_def {width : ℕ} (height : ℕ) (c : Fin width × Fin height) :
    IsSeaCell height c ↔ c.2.val + 1 < height := Iff.rfl

/-- Simp characterization of `IsSeaCell`. -/
@[simp]
theorem isSeaCell_iff {width : ℕ} (height : ℕ) (c : Fin width × Fin height) :
    IsSeaCell height c ↔ c.2.val + 1 < height := Iff.rfl

/-- Predicate indicating that cell `c` lies on the top row `y = height - 1` and therefore
represents a land cell of width `100` and vertical height `50`. -/
def IsLandCell {width : ℕ} (height : ℕ) (c : Fin width × Fin height) : Prop :=
  c.2.val + 1 = height

/-- Definitional characterization of `IsLandCell`. -/
theorem isLandCell_def {width : ℕ} (height : ℕ) (c : Fin width × Fin height) :
    IsLandCell height c ↔ c.2.val + 1 = height := Iff.rfl

/-- Simp characterization of `IsLandCell`. -/
@[simp]
theorem isLandCell_iff {width : ℕ} (height : ℕ) (c : Fin width × Fin height) :
    IsLandCell height c ↔ c.2.val + 1 = height := Iff.rfl

/-- Every cell on a `width × height` grid is either a sea cell or a top-row land cell. -/
theorem isSeaCell_or_isLandCell {width : ℕ} (height : ℕ) (c : Fin width × Fin height) :
    IsSeaCell height c ∨ IsLandCell height c := by
  have hy := c.2.isLt
  simp only [isSeaCell_iff, isLandCell_iff]
  omega

/-- Closed planar rectangle in `EuclideanSpace ℝ (Fin 2)` occupied by grid cell `c`: horizontal
span `[100 * x, 100 * (x + 1)]` and vertical span `[20 * y, 20 * y + h]`, where `h = 50` on the
top land row `y + 1 = height` and `h = 20` on all sea rows. -/
def cellBox {width : ℕ} (height : ℕ) (c : Fin width × Fin height) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (100 * (c.1.val : ℝ)) (100 * ((c.1.val : ℝ) + 1)) ∧
    p 1 ∈ Set.Icc (20 * (c.2.val : ℝ))
      (20 * (c.2.val : ℝ) + if c.2.val + 1 = height then 50 else 20)}

/-- Definitional unfolding of `cellBox`. -/
theorem cellBox_def {width : ℕ} (height : ℕ) (c : Fin width × Fin height) :
    cellBox height c =
      {p | p 0 ∈ Set.Icc (100 * (c.1.val : ℝ)) (100 * ((c.1.val : ℝ) + 1)) ∧
        p 1 ∈ Set.Icc (20 * (c.2.val : ℝ))
          (20 * (c.2.val : ℝ) + if c.2.val + 1 = height then 50 else 20)} := rfl

/-- Membership characterization for `cellBox`. -/
@[simp]
theorem mem_cellBox_iff {width : ℕ} (height : ℕ) (c : Fin width × Fin height)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ cellBox height c ↔
      p 0 ∈ Set.Icc (100 * (c.1.val : ℝ)) (100 * ((c.1.val : ℝ) + 1)) ∧
        p 1 ∈ Set.Icc (20 * (c.2.val : ℝ))
          (20 * (c.2.val : ℝ) + if c.2.val + 1 = height then 50 else 20) := Iff.rfl

/-- Planar Euclidean coordinates of the center of grid cell `c`: horizontal midpoint
`100 * x + 50` and vertical midpoint `20 * y + 25` on the land row or `20 * y + 10` on a sea
row. -/
def hurricaneCellCenter {width : ℕ} (height : ℕ) (c : Fin width × Fin height) :
    EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![100 * (c.1.val : ℝ) + 50,
      20 * (c.2.val : ℝ) + if c.2.val + 1 = height then 25 else 10]

/-- Definitional unfolding of `hurricaneCellCenter`. -/
theorem hurricaneCellCenter_def {width : ℕ} (height : ℕ) (c : Fin width × Fin height) :
    hurricaneCellCenter height c =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        ![100 * (c.1.val : ℝ) + 50,
          20 * (c.2.val : ℝ) + if c.2.val + 1 = height then 25 else 10] := rfl

/-- Horizontal coordinate of `hurricaneCellCenter`. -/
@[simp]
theorem hurricaneCellCenter_zero {width : ℕ} (height : ℕ) (c : Fin width × Fin height) :
    hurricaneCellCenter height c 0 = 100 * (c.1.val : ℝ) + 50 := rfl

/-- Vertical coordinate of `hurricaneCellCenter`. -/
@[simp]
theorem hurricaneCellCenter_one {width : ℕ} (height : ℕ) (c : Fin width × Fin height) :
    hurricaneCellCenter height c 1 =
      20 * (c.2.val : ℝ) + if c.2.val + 1 = height then 25 else 10 := rfl

/-- The center `hurricaneCellCenter height c` of every sea or land cell lies inside
`cellBox height c`. -/
theorem hurricaneCellCenter_mem_cellBox {width : ℕ} (height : ℕ) (c : Fin width × Fin height) :
    hurricaneCellCenter height c ∈ cellBox height c := by
  rw [mem_cellBox_iff, hurricaneCellCenter_zero, hurricaneCellCenter_one]
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  split_ifs <;> constructor <;> linarith

/-- Reachability cone predicate characterizing horizontal grid coordinates `x` attainable after
`t` upward periods of at-most-unit horizontal displacement starting from `x₀`. -/
def IsHurricaneReachableFrom (x₀ x t : ℕ) : Prop :=
  x + t ≥ x₀ ∧ x ≤ x₀ + t

/-- Decidability of `IsHurricaneReachableFrom`. -/
instance instDecidableIsHurricaneReachableFrom (x₀ x t : ℕ) :
    Decidable (IsHurricaneReachableFrom x₀ x t) :=
  inferInstanceAs (Decidable (x + t ≥ x₀ ∧ x ≤ x₀ + t))

/-- Definitional unfolding of `IsHurricaneReachableFrom`. -/
theorem isHurricaneReachableFrom_def (x₀ x t : ℕ) :
    IsHurricaneReachableFrom x₀ x t ↔ x + t ≥ x₀ ∧ x ≤ x₀ + t := Iff.rfl

/-- Simp characterization of `IsHurricaneReachableFrom`. -/
@[simp]
theorem isHurricaneReachableFrom_iff (x₀ x t : ℕ) :
    IsHurricaneReachableFrom x₀ x t ↔ x₀ ≤ x + t ∧ x ≤ x₀ + t := Iff.rfl

/-- `IsHurricaneReachableFrom x₀ x t` is equivalent to bounding the integer horizontal distance
`|x - x₀|` by `t`. -/
theorem isHurricaneReachableFrom_iff_natAbs (x₀ x t : ℕ) :
    IsHurricaneReachableFrom x₀ x t ↔ Int.natAbs ((x : ℤ) - (x₀ : ℤ)) ≤ t := by
  rw [isHurricaneReachableFrom_iff]
  omega

/-- On any grid of width `width`, `x'` lies in the `(t + 1)`-step reachability cone from `x₀` if
and only if `x'` is reachable in one border-respecting step (left, stay, or right) from some cell
`x : Fin width` in the `t`-step cone. -/
theorem isHurricaneReachableFrom_fin_succ_iff {width : ℕ} (x₀ x' : Fin width) (t : ℕ) :
    IsHurricaneReachableFrom x₀.val x'.val (t + 1) ↔
      ∃ x : Fin width, IsHurricaneReachableFrom x₀.val x.val t ∧
        (x'.val + 1 = x.val ∨ x' = x ∨ x.val + 1 = x'.val) := by
  constructor
  · rintro ⟨hlo, hhi⟩
    by_cases hxlt : x'.val < x₀.val
    · refine ⟨⟨x'.val + 1, by have := x₀.isLt; omega⟩, ?_, Or.inl rfl⟩
      simp only [isHurricaneReachableFrom_iff]; omega
    · by_cases hxle : x'.val ≤ x₀.val + t
      · exact ⟨x', ⟨by omega, hxle⟩, Or.inr (Or.inl rfl)⟩
      · refine ⟨⟨x₀.val + t, by have := x'.isLt; omega⟩, ?_, Or.inr (Or.inr (by dsimp; omega))⟩
        simp only [isHurricaneReachableFrom_iff]; omega
  · rintro ⟨x, ⟨hlo, hhi⟩, hstep⟩
    rcases hstep with hL | rfl | hR <;> (simp only [isHurricaneReachableFrom_iff]; omega)

/-- Stage-by-stage verification of the reachable cone starting at `(5, 0)` across rows
`y = 0, 1, 2, 3` on the `7 × 4` coordinate grid `{0, ..., 6} × {0, ..., 3}`, reaching landfall
cells `{2, 3, 4, 5, 6}` at `y = 3`. -/
theorem figure4_cone_stages :
    Finset.univ.filter (fun x : Fin 7 ↦ IsHurricaneReachableFrom 5 x.val 0) = {5} ∧
      Finset.univ.filter (fun x : Fin 7 ↦ IsHurricaneReachableFrom 5 x.val 1) = {4, 5, 6} ∧
      Finset.univ.filter (fun x : Fin 7 ↦ IsHurricaneReachableFrom 5 x.val 2) = {3, 4, 5, 6} ∧
      Finset.univ.filter (fun x : Fin 7 ↦ IsHurricaneReachableFrom 5 x.val 3) =
        {2, 3, 4, 5, 6} := by
  decide

/-! ### 2. Intensity and Movement Markov Chains (`Appendix B.2` and `Section 4.2`) -/

/-- Exact $6 \times 6$ hurricane intensity matrix as printed in the source appendix, retaining
the two extraneous non-adjacent entries at `(1, 4)` (`0.6`) and `(4, 1)` (`1`). -/
noncomputable def printedHurricaneIntensityMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 0 => 11 / 100 | 1, 1 => 83 / 100 | 1, 2 => 6 / 100 | 1, 4 => 6 / 10
    | 2, 1 => 15 / 100 | 2, 2 => 6 / 10   | 2, 3 => 25 / 100
    | 3, 2 => 4 / 100  | 3, 3 => 68 / 100 | 3, 4 => 28 / 100
    | 4, 1 => 1        | 4, 3 => 18 / 100 | 4, 4 => 79 / 100 | 4, 5 => 3 / 100
    | 5, 4 => 1 / 2    | 5, 5 => 1 / 2
    | _, _ => 0

/-- Definitional entry formula for `printedHurricaneIntensityMatrix`. -/
theorem printedHurricaneIntensityMatrix_def (i j : Fin 6) :
    printedHurricaneIntensityMatrix i j =
      match i.val, j.val with
      | 0, 0 => 1
      | 1, 0 => 11 / 100 | 1, 1 => 83 / 100 | 1, 2 => 6 / 100 | 1, 4 => 6 / 10
      | 2, 1 => 15 / 100 | 2, 2 => 6 / 10   | 2, 3 => 25 / 100
      | 3, 2 => 4 / 100  | 3, 3 => 68 / 100 | 3, 4 => 28 / 100
      | 4, 1 => 1        | 4, 3 => 18 / 100 | 4, 4 => 79 / 100 | 4, 5 => 3 / 100
      | 5, 4 => 1 / 2    | 5, 5 => 1 / 2
      | _, _ => 0 := rfl

/-- Row `1` of `printedHurricaneIntensityMatrix` sums to `8 / 5` (`1.6`) rather than `1`. -/
theorem printedHurricaneIntensityMatrix_row_one_sum :
    ∑ j : Fin 6, printedHurricaneIntensityMatrix 1 j = 8 / 5 := by
  simp only [Fin.sum_univ_six, printedHurricaneIntensityMatrix_def]
  norm_num

/-- Row `4` of `printedHurricaneIntensityMatrix` sums to `2` rather than `1`. -/
theorem printedHurricaneIntensityMatrix_row_four_sum :
    ∑ j : Fin 6, printedHurricaneIntensityMatrix 4 j = 2 := by
  simp only [Fin.sum_univ_six, printedHurricaneIntensityMatrix_def]
  norm_num

/-- Because rows `1` and `4` do not sum to `1`, `printedHurricaneIntensityMatrix` is not a
row-stochastic transition matrix. -/
theorem printedHurricaneIntensityMatrix_notMem_rowStochastic :
    printedHurricaneIntensityMatrix ∉ Matrix.rowStochastic ℝ (Fin 6) := by
  intro h
  have hrow := Matrix.sum_row_of_mem_rowStochastic h 1
  rw [printedHurricaneIntensityMatrix_row_one_sum] at hrow
  norm_num at hrow

/-- Repaired $6 \times 6$ Pacheco–Batta hurricane intensity transition matrix over levels
`{0, 1, 2, 3, 4, 5}`, obtained by replacing the two extraneous non-adjacent entries `(1, 4)` and
`(4, 1)` by `0`. -/
noncomputable def hurricaneIntensityMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 0 => 11 / 100 | 1, 1 => 83 / 100 | 1, 2 => 6 / 100
    | 2, 1 => 15 / 100 | 2, 2 => 6 / 10   | 2, 3 => 25 / 100
    | 3, 2 => 4 / 100  | 3, 3 => 68 / 100 | 3, 4 => 28 / 100
    | 4, 3 => 18 / 100 | 4, 4 => 79 / 100 | 4, 5 => 3 / 100
    | 5, 4 => 1 / 2    | 5, 5 => 1 / 2
    | _, _ => 0

/-- Definitional entry formula for `hurricaneIntensityMatrix`. -/
theorem hurricaneIntensityMatrix_def (i j : Fin 6) :
    hurricaneIntensityMatrix i j =
      match i.val, j.val with
      | 0, 0 => 1
      | 1, 0 => 11 / 100 | 1, 1 => 83 / 100 | 1, 2 => 6 / 100
      | 2, 1 => 15 / 100 | 2, 2 => 6 / 10   | 2, 3 => 25 / 100
      | 3, 2 => 4 / 100  | 3, 3 => 68 / 100 | 3, 4 => 28 / 100
      | 4, 3 => 18 / 100 | 4, 4 => 79 / 100 | 4, 5 => 3 / 100
      | 5, 4 => 1 / 2    | 5, 5 => 1 / 2
      | _, _ => 0 := rfl

/-- `hurricaneIntensityMatrix` agrees with `printedHurricaneIntensityMatrix` at every entry
except `(1, 4)` and `(4, 1)`, where `hurricaneIntensityMatrix` is `0`. -/
theorem hurricaneIntensityMatrix_eq_printed_off_typos (i j : Fin 6)
    (h14 : (i, j) ≠ (1, 4)) (h41 : (i, j) ≠ (4, 1)) :
    hurricaneIntensityMatrix i j = printedHurricaneIntensityMatrix i j := by
  fin_cases i <;> fin_cases j <;>
    simp_all [hurricaneIntensityMatrix_def, printedHurricaneIntensityMatrix_def]

/-- The repaired Pacheco–Batta hurricane intensity matrix is row-stochastic. -/
theorem hurricaneIntensityMatrix_mem_rowStochastic :
    hurricaneIntensityMatrix ∈ Matrix.rowStochastic ℝ (Fin 6) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [hurricaneIntensityMatrix_def]
  · fin_cases i <;> simp only [Fin.sum_univ_six, hurricaneIntensityMatrix_def] <;> norm_num

/-- Dissipation state `0` is absorbing under `hurricaneIntensityMatrix`. -/
theorem hurricaneIntensityMatrix_absorbing_zero (j : Fin 6) :
    hurricaneIntensityMatrix 0 j = if j = 0 then 1 else 0 := by
  fin_cases j <;> simp [hurricaneIntensityMatrix_def]

/-- `hurricaneIntensityMatrix` is tridiagonal: every nonzero transition changes the intensity
level by at most `1`. -/
theorem hurricaneIntensityMatrix_tridiagonal (i j : Fin 6)
    (h : hurricaneIntensityMatrix i j ≠ 0) :
    (i.val : ℤ) - (j.val : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by
  fin_cases i <;> fin_cases j <;>
    simp_all [hurricaneIntensityMatrix_def]

/-- Unnormalized horizontal movement weight from column `x` to column `x'` on a grid of width
`width`: `wLeft x` for stepping left (`x' + 1 = x`), `wStay x` for remaining at `x`, `wRight x`
for stepping right (`x + 1 = x'`), and `0` otherwise (assigning zero weight to out-of-bounds
border transitions). -/
def hurricaneXWeight (width : ℕ) (wLeft wStay wRight : Fin width → ℝ)
    (x x' : Fin width) : ℝ :=
  if x'.val + 1 = x.val then wLeft x
  else if x' = x then wStay x
  else if x.val + 1 = x'.val then wRight x
  else 0

/-- Definitional unfolding of `hurricaneXWeight`. -/
theorem hurricaneXWeight_def (width : ℕ) (wLeft wStay wRight : Fin width → ℝ)
    (x x' : Fin width) :
    hurricaneXWeight width wLeft wStay wRight x x' =
      if x'.val + 1 = x.val then wLeft x
      else if x' = x then wStay x
      else if x.val + 1 = x'.val then wRight x
      else 0 := rfl

/-- Total unnormalized horizontal movement weight out of column `x`. -/
def hurricaneXRowSum (width : ℕ) (wLeft wStay wRight : Fin width → ℝ) (x : Fin width) : ℝ :=
  ∑ x' : Fin width, hurricaneXWeight width wLeft wStay wRight x x'

/-- Definitional unfolding of `hurricaneXRowSum`. -/
theorem hurricaneXRowSum_def (width : ℕ) (wLeft wStay wRight : Fin width → ℝ)
    (x : Fin width) :
    hurricaneXRowSum width wLeft wStay wRight x =
      ∑ x' : Fin width, hurricaneXWeight width wLeft wStay wRight x x' := rfl

private lemma hurricaneXWeight_nonneg {width : ℕ} {wLeft wStay wRight : Fin width → ℝ}
    (hLeft : ∀ x, 0 ≤ wLeft x) (hStay : ∀ x, 0 ≤ wStay x) (hRight : ∀ x, 0 ≤ wRight x)
    (x x' : Fin width) :
    0 ≤ hurricaneXWeight width wLeft wStay wRight x x' := by
  rw [hurricaneXWeight_def]
  split_ifs
  · exact hLeft x
  · exact hStay x
  · exact hRight x
  · exact le_rfl

/-- Under nonnegative left/right weights and strictly positive stay weights, the normalizing row
sum `hurricaneXRowSum` is strictly positive at every column `x`. -/
theorem hurricaneXRowSum_pos {width : ℕ} {wLeft wStay wRight : Fin width → ℝ}
    (hLeft : ∀ x, 0 ≤ wLeft x) (hStay : ∀ x, 0 < wStay x) (hRight : ∀ x, 0 ≤ wRight x)
    (x : Fin width) :
    0 < hurricaneXRowSum width wLeft wStay wRight x := by
  have hle : hurricaneXWeight width wLeft wStay wRight x x ≤
      hurricaneXRowSum width wLeft wStay wRight x := by
    rw [hurricaneXRowSum_def]
    exact Finset.single_le_sum
      (fun x' _ ↦ hurricaneXWeight_nonneg hLeft (fun y ↦ (hStay y).le) hRight x x')
      (Finset.mem_univ x)
  have hdiag : hurricaneXWeight width wLeft wStay wRight x x = wStay x := by
    simp [hurricaneXWeight_def]
  linarith [hStay x]

/-- Normalized horizontal movement transition probability matrix on `Fin width`. -/
noncomputable def hurricaneXMoveMatrix (width : ℕ)
    (wLeft wStay wRight : Fin width → ℝ) : Matrix (Fin width) (Fin width) ℝ :=
  Matrix.of fun x x' ↦
    hurricaneXWeight width wLeft wStay wRight x x' /
      hurricaneXRowSum width wLeft wStay wRight x

/-- Definitional unfolding of `hurricaneXMoveMatrix`. -/
theorem hurricaneXMoveMatrix_def (width : ℕ) (wLeft wStay wRight : Fin width → ℝ) :
    hurricaneXMoveMatrix width wLeft wStay wRight =
      Matrix.of fun x x' ↦
        hurricaneXWeight width wLeft wStay wRight x x' /
          hurricaneXRowSum width wLeft wStay wRight x := rfl

/-- Entrywise evaluation of `hurricaneXMoveMatrix`. -/
@[simp]
theorem hurricaneXMoveMatrix_apply (width : ℕ) (wLeft wStay wRight : Fin width → ℝ)
    (x x' : Fin width) :
    hurricaneXMoveMatrix width wLeft wStay wRight x x' =
      hurricaneXWeight width wLeft wStay wRight x x' /
        hurricaneXRowSum width wLeft wStay wRight x := rfl

/-- Whenever left and right weights are nonnegative and stay weights are strictly positive (in
particular for `wStay x ∈ [30, 40]` and `wLeft x, wRight x ∈ [20, 40]`),
`hurricaneXMoveMatrix` is row-stochastic. -/
theorem hurricaneXMoveMatrix_mem_rowStochastic (width : ℕ)
    (wLeft wStay wRight : Fin width → ℝ)
    (hLeft : ∀ x, 0 ≤ wLeft x) (hStay : ∀ x, 0 < wStay x) (hRight : ∀ x, 0 ≤ wRight x) :
    hurricaneXMoveMatrix width wLeft wStay wRight ∈ Matrix.rowStochastic ℝ (Fin width) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun x x' ↦ ?_, fun x ↦ ?_⟩
  · rw [hurricaneXMoveMatrix_apply]
    exact div_nonneg
      (hurricaneXWeight_nonneg hLeft (fun y ↦ (hStay y).le) hRight x x')
      (hurricaneXRowSum_pos hLeft hStay hRight x).le
  · simp only [hurricaneXMoveMatrix_apply, ← Finset.sum_div, ← hurricaneXRowSum_def]
    exact div_self (hurricaneXRowSum_pos hLeft hStay hRight x).ne'

/-- Specialization of `hurricaneXMoveMatrix_mem_rowStochastic` to the uniform instance-generation
weight intervals `wLeft x, wRight x ∈ [20, 40]` and `wStay x ∈ [30, 40]`. -/
theorem hurricaneXMoveMatrix_mem_rowStochastic_of_mem_Icc (width : ℕ)
    (wLeft wStay wRight : Fin width → ℝ)
    (hLeft : ∀ x, wLeft x ∈ Set.Icc (20 : ℝ) 40)
    (hStay : ∀ x, wStay x ∈ Set.Icc (30 : ℝ) 40)
    (hRight : ∀ x, wRight x ∈ Set.Icc (20 : ℝ) 40) :
    hurricaneXMoveMatrix width wLeft wStay wRight ∈ Matrix.rowStochastic ℝ (Fin width) :=
  hurricaneXMoveMatrix_mem_rowStochastic width wLeft wStay wRight
    (fun x ↦ by linarith [(hLeft x).1])
    (fun x ↦ by linarith [(hStay x).1])
    (fun x ↦ by linarith [(hRight x).1])

/-- Verification of the numerical horizontal-transition example on a width-`4` grid: from column
`1` with movement weights `25` (left to `0`), `36` (stay at `1`), and `22` (right to `2`), the
normalized transition probability to column `0` equals `25 / 83`. -/
theorem hurricaneXMoveMatrix_appendix_example (wLeft wStay wRight : Fin 4 → ℝ)
    (hL : wLeft ⟨1, by decide⟩ = 25) (hS : wStay ⟨1, by decide⟩ = 36)
    (hR : wRight ⟨1, by decide⟩ = 22) :
    hurricaneXMoveMatrix 4 wLeft wStay wRight ⟨1, by decide⟩ ⟨0, by decide⟩ = 25 / 83 := by
  have hL' : wLeft 1 = 25 := hL
  have hS' : wStay 1 = 36 := hS
  have hR' : wRight 1 = 22 := hR
  rw [hurricaneXMoveMatrix_apply, hurricaneXRowSum_def, Fin.sum_univ_four]
  simp only [hurricaneXWeight_def]
  norm_num [hL', hS', hR']

/-- Combined $3$-attribute Markov state `(x, y, intensity)` of a hurricane on a `width × height`
grid with intensity level in `Fin 6`. -/
abbrev HurricanePhase (width height : ℕ) : Type := Fin width × Fin height × Fin 6

/-- Embedding of a discrete hurricane phase `(x, y, i)` into `ℝ³` (`Fin 3 → ℝ`) as
`(m^x, m^y, m^i)`. -/
def hurricaneEmbed {width height : ℕ} (p : HurricanePhase width height) : Fin 3 → ℝ :=
  ![(p.1.val : ℝ), (p.2.1.val : ℝ), (p.2.2.val : ℝ)]

/-- Definitional unfolding of `hurricaneEmbed`. -/
theorem hurricaneEmbed_def {width height : ℕ} (p : HurricanePhase width height) :
    hurricaneEmbed p = ![(p.1.val : ℝ), (p.2.1.val : ℝ), (p.2.2.val : ℝ)] := rfl

/-- Coordinate `0` (`m^x`) of `hurricaneEmbed`. -/
@[simp]
theorem hurricaneEmbed_zero {width height : ℕ} (p : HurricanePhase width height) :
    hurricaneEmbed p 0 = (p.1.val : ℝ) := rfl

/-- Coordinate `1` (`m^y`) of `hurricaneEmbed`. -/
@[simp]
theorem hurricaneEmbed_one {width height : ℕ} (p : HurricanePhase width height) :
    hurricaneEmbed p 1 = (p.2.1.val : ℝ) := rfl

/-- Coordinate `2` (`m^i`) of `hurricaneEmbed`. -/
@[simp]
theorem hurricaneEmbed_two {width height : ℕ} (p : HurricanePhase width height) :
    hurricaneEmbed p 2 = (p.2.2.val : ℝ) := rfl

/-- `hurricaneEmbed` is injective on `HurricanePhase width height`. -/
theorem hurricaneEmbed_injective {width height : ℕ} :
    Function.Injective (@hurricaneEmbed width height) := by
  intro p q h
  have h0 : (p.1.val : ℝ) = (q.1.val : ℝ) := congrFun h 0
  have h1 : (p.2.1.val : ℝ) = (q.2.1.val : ℝ) := congrFun h 1
  have h2 : (p.2.2.val : ℝ) = (q.2.2.val : ℝ) := congrFun h 2
  exact Prod.ext (Fin.ext (Nat.cast_injective h0))
    (Prod.ext (Fin.ext (Nat.cast_injective h1)) (Fin.ext (Nat.cast_injective h2)))

/-- Deterministic upward vertical step advancing `y` to `min (y + 1) (height - 1)`. -/
def nextY {height : ℕ} (y : Fin height) : Fin height :=
  ⟨min (y.val + 1) (height - 1), by have := y.isLt; omega⟩

/-- Underlying natural-number value of `nextY y`. -/
@[simp]
theorem nextY_val {height : ℕ} (y : Fin height) :
    (nextY y).val = min (y.val + 1) (height - 1) := rfl

/-- Below the top row (`y + 1 < height`), `nextY y` increments `y` by exactly `1`. -/
theorem nextY_val_of_lt {height : ℕ} {y : Fin height} (h : y.val + 1 < height) :
    (nextY y).val = y.val + 1 := by
  rw [nextY_val]
  omega

/-- Combined transition probability matrix of the $3$-attribute hurricane Markov chain with
independent horizontal transition matrix `Px`, deterministic upward `nextY` vertical step, and
Pacheco–Batta intensity transition matrix `hurricaneIntensityMatrix`. -/
noncomputable def hurricaneTransitionMatrix {width : ℕ} (height : ℕ)
    (Px : Matrix (Fin width) (Fin width) ℝ) :
    Matrix (HurricanePhase width height) (HurricanePhase width height) ℝ :=
  Matrix.of fun p p' ↦
    Px p.1 p'.1 * (if p'.2.1 = nextY p.2.1 then 1 else 0) *
      hurricaneIntensityMatrix p.2.2 p'.2.2

/-- Definitional unfolding of `hurricaneTransitionMatrix`. -/
theorem hurricaneTransitionMatrix_def {width : ℕ} (height : ℕ)
    (Px : Matrix (Fin width) (Fin width) ℝ) :
    hurricaneTransitionMatrix height Px =
      Matrix.of fun p p' ↦
        Px p.1 p'.1 * (if p'.2.1 = nextY p.2.1 then 1 else 0) *
          hurricaneIntensityMatrix p.2.2 p'.2.2 := rfl

/-- Entrywise evaluation of `hurricaneTransitionMatrix`. -/
@[simp]
theorem hurricaneTransitionMatrix_apply {width : ℕ} (height : ℕ)
    (Px : Matrix (Fin width) (Fin width) ℝ) (p p' : HurricanePhase width height) :
    hurricaneTransitionMatrix height Px p p' =
      Px p.1 p'.1 * (if p'.2.1 = nextY p.2.1 then 1 else 0) *
        hurricaneIntensityMatrix p.2.2 p'.2.2 := rfl

/-- Whenever the horizontal movement matrix `Px` is row-stochastic, the combined $3$-attribute
hurricane transition matrix `hurricaneTransitionMatrix height Px` is row-stochastic. -/
theorem hurricaneTransitionMatrix_mem_rowStochastic {width : ℕ} (height : ℕ)
    (Px : Matrix (Fin width) (Fin width) ℝ)
    (hPx : Px ∈ Matrix.rowStochastic ℝ (Fin width)) :
    hurricaneTransitionMatrix height Px ∈
      Matrix.rowStochastic ℝ (HurricanePhase width height) := by
  have hInt := hurricaneIntensityMatrix_mem_rowStochastic
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun p p' ↦ ?_, fun p ↦ ?_⟩
  · rw [hurricaneTransitionMatrix_apply]
    refine mul_nonneg (mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hPx) ?_)
      (Matrix.nonneg_of_mem_rowStochastic hInt)
    split_ifs <;> norm_num
  · simp only [hurricaneTransitionMatrix_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x' : Fin width,
        ∑ yz : Fin height × Fin 6,
          Px p.1 x' * (if yz.1 = nextY p.2.1 then 1 else 0) *
            hurricaneIntensityMatrix p.2.2 yz.2 = Px p.1 x' := fun x' ↦ by
      rw [Fintype.sum_prod_type]
      have hrowInt : ∀ y' : Fin height,
          ∑ i' : Fin 6, Px p.1 x' * (if y' = nextY p.2.1 then 1 else 0) *
            hurricaneIntensityMatrix p.2.2 i' =
          Px p.1 x' * (if y' = nextY p.2.1 then 1 else 0) := fun y' ↦ by
        rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic hInt, mul_one]
      simp only [hrowInt, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        mul_one]
    simp only [hinner]
    exact Matrix.sum_row_of_mem_rowStochastic hPx p.1

/-- Node type of positive-probability trajectories for the `height`-stage hurricane Markov chain
originating at `(x₀, 0, i₀)`. -/
abbrev HurricaneNode {width : ℕ} (height : ℕ) (hHeight : 0 < height)
    (Px : Matrix (Fin width) (Fin width) ℝ) (x₀ : Fin width) (i₀ : Fin 6) : Type :=
  TrajNode height (x₀, ⟨0, hHeight⟩, i₀) (fun _ ↦ hurricaneTransitionMatrix height Px)

/-- Current `(x, y, intensity)` phase of a trajectory node `n` in `HurricaneNode`. -/
def hurricaneCurPhase {width : ℕ} {height : ℕ} {hHeight : 0 < height}
    {Px : Matrix (Fin width) (Fin width) ℝ} {x₀ : Fin width} {i₀ : Fin 6}
    (n : HurricaneNode height hHeight Px x₀ i₀) : HurricanePhase width height :=
  n.1.2 ⟨n.1.1.val, Nat.lt_succ_self _⟩

/-- Definitional unfolding of `hurricaneCurPhase`. -/
theorem hurricaneCurPhase_def {width : ℕ} {height : ℕ} {hHeight : 0 < height}
    {Px : Matrix (Fin width) (Fin width) ℝ} {x₀ : Fin width} {i₀ : Fin 6}
    (n : HurricaneNode height hHeight Px x₀ i₀) :
    hurricaneCurPhase n = n.1.2 ⟨n.1.1.val, Nat.lt_succ_self _⟩ := rfl

/-- Canonical `height`-stage `MarkovScenarioTree` ($s = 3$) for the hurricane evolution starting
from `(x₀, 0, i₀)` at the bottom sea row `y = 0` and advancing for `height` stages to landfall
at `y = height - 1`. -/
noncomputable def hurricaneMarkovTree {width : ℕ} (height : ℕ) (hHeight : 0 < height)
    (Px : Matrix (Fin width) (Fin width) ℝ)
    (hPx : Px ∈ Matrix.rowStochastic ℝ (Fin width)) (x₀ : Fin width) (i₀ : Fin 6) :
    MarkovScenarioTree (HurricaneNode height hHeight Px x₀ i₀) 3 :=
  MarkovScenarioTree.ofRowStochastic height hHeight (x₀, ⟨0, hHeight⟩, i₀)
    hurricaneEmbed hurricaneEmbed_injective (fun _ ↦ hurricaneTransitionMatrix height Px)
    (fun _ _ ↦ hurricaneTransitionMatrix_mem_rowStochastic height Px hPx)

/-- Planning horizon of `hurricaneMarkovTree`. -/
@[simp]
theorem hurricaneMarkovTree_horizon {width : ℕ} (height : ℕ) (hHeight : 0 < height)
    (Px : Matrix (Fin width) (Fin width) ℝ)
    (hPx : Px ∈ Matrix.rowStochastic ℝ (Fin width)) (x₀ : Fin width) (i₀ : Fin 6) :
    (hurricaneMarkovTree height hHeight Px hPx x₀ i₀).tree.horizon = height :=
  MarkovScenarioTree.ofRowStochastic_horizon _ _ _ _ _ _ _

/-- Zero-based stage index of a trajectory node `n` in `hurricaneMarkovTree`. -/
@[simp]
theorem hurricaneMarkovTree_stage_val {width : ℕ} (height : ℕ) (hHeight : 0 < height)
    (Px : Matrix (Fin width) (Fin width) ℝ)
    (hPx : Px ∈ Matrix.rowStochastic ℝ (Fin width)) (x₀ : Fin width) (i₀ : Fin 6)
    (n : HurricaneNode height hHeight Px x₀ i₀) :
    ((hurricaneMarkovTree height hHeight Px hPx x₀ i₀).tree.stage n).val = n.1.1.val :=
  MarkovScenarioTree.ofRowStochastic_stage_val _ _ _ _ _ _ _ n

/-- MC state vector of node `n` in `hurricaneMarkovTree` equals `hurricaneEmbed` applied to
`hurricaneCurPhase n`. -/
@[simp]
theorem hurricaneMarkovTree_mcState {width : ℕ} (height : ℕ) (hHeight : 0 < height)
    (Px : Matrix (Fin width) (Fin width) ℝ)
    (hPx : Px ∈ Matrix.rowStochastic ℝ (Fin width)) (x₀ : Fin width) (i₀ : Fin 6)
    (n : HurricaneNode height hHeight Px x₀ i₀) :
    (hurricaneMarkovTree height hHeight Px hPx x₀ i₀).mcState n =
      hurricaneEmbed (hurricaneCurPhase n) :=
  MarkovScenarioTree.ofRowStochastic_mcState _ _ _ _ _ _ _ n

private lemma hurricaneNode_traj_y_eq {width : ℕ} {height : ℕ} {hHeight : 0 < height}
    {Px : Matrix (Fin width) (Fin width) ℝ} {x₀ : Fin width} {i₀ : Fin 6}
    (n : HurricaneNode height hHeight Px x₀ i₀) :
    ∀ k (hk : k ≤ n.1.1.val), (n.1.2 ⟨k, Nat.lt_succ_of_le hk⟩).2.1.val = k := by
  obtain ⟨h0, hstep⟩ := (isAdmissibleTraj_def _ _ _ _).mp (mem_admissibleTrajFinset.mp n.2)
  intro k
  induction k with
  | zero =>
    intro _
    exact congrArg (fun p : HurricanePhase width height ↦ p.2.1.val) h0
  | succ k ih =>
    intro hk
    have hk_lt : k < n.1.1.val := hk
    have hpos := hstep ⟨k, hk_lt⟩
    rw [hurricaneTransitionMatrix_apply] at hpos
    have hy : (n.1.2 ⟨k + 1, Nat.succ_lt_succ hk_lt⟩).2.1 =
        nextY (n.1.2 ⟨k, Nat.lt_succ_of_lt hk_lt⟩).2.1 := by
      by_contra hne
      simp [hne] at hpos
    have hprev := ih (Nat.le_of_succ_le hk)
    have hlt_height : k + 1 < height := Nat.lt_of_le_of_lt hk n.1.1.isLt
    calc (n.1.2 ⟨k + 1, Nat.lt_succ_of_le hk⟩).2.1.val
        = (nextY (n.1.2 ⟨k, Nat.lt_succ_of_lt hk_lt⟩).2.1).val := congrArg Fin.val hy
      _ = k + 1 := by rw [nextY_val, hprev]; omega

/-- At every node `n` of `hurricaneMarkovTree`, the hurricane's vertical grid coordinate `m^y(n)`
equals its zero-based stage index `(tree.stage n).val`, and at the terminal stage
`stage = height - 1` the hurricane lies on the top land row (`IsLandCell`). -/
theorem hurricaneMarkovTree_y_eq_stage {width : ℕ} (height : ℕ) (hHeight : 0 < height)
    (Px : Matrix (Fin width) (Fin width) ℝ)
    (hPx : Px ∈ Matrix.rowStochastic ℝ (Fin width)) (x₀ : Fin width) (i₀ : Fin 6)
    (n : HurricaneNode height hHeight Px x₀ i₀) :
    (hurricaneCurPhase n).2.1.val =
      ((hurricaneMarkovTree height hHeight Px hPx x₀ i₀).tree.stage n).val ∧
    (hurricaneMarkovTree height hHeight Px hPx x₀ i₀).mcState n 1 =
      (((hurricaneMarkovTree height hHeight Px hPx x₀ i₀).tree.stage n).val : ℝ) ∧
    (((hurricaneMarkovTree height hHeight Px hPx x₀ i₀).tree.stage n).val + 1 = height →
      IsLandCell height ((hurricaneCurPhase n).1, (hurricaneCurPhase n).2.1)) := by
  have hy : (hurricaneCurPhase n).2.1.val = n.1.1.val :=
    hurricaneNode_traj_y_eq n n.1.1.val le_rfl
  rw [hurricaneMarkovTree_stage_val, hurricaneMarkovTree_mcState, hurricaneEmbed_one]
  exact ⟨hy, congrArg Nat.cast hy, fun hterm ↦ by simp [IsLandCell, hy, hterm]⟩

/-- Under `hurricaneXMoveMatrix`, every node `n` in `hurricaneMarkovTree` has horizontal
coordinate `(hurricaneCurPhase n).1` inside the `IsHurricaneReachableFrom` cone starting from
`x₀` at stage `(tree.stage n).val`. -/
theorem hurricaneMarkovTree_x_reachable {width : ℕ} (height : ℕ) (hHeight : 0 < height)
    (wLeft wStay wRight : Fin width → ℝ)
    (hLeft : ∀ x, 0 ≤ wLeft x) (hStay : ∀ x, 0 < wStay x) (hRight : ∀ x, 0 ≤ wRight x)
    (x₀ : Fin width) (i₀ : Fin 6)
    (n : HurricaneNode height hHeight (hurricaneXMoveMatrix width wLeft wStay wRight) x₀ i₀) :
    IsHurricaneReachableFrom x₀.val (hurricaneCurPhase n).1.val
      ((hurricaneMarkovTree height hHeight (hurricaneXMoveMatrix width wLeft wStay wRight)
        (hurricaneXMoveMatrix_mem_rowStochastic width wLeft wStay wRight hLeft hStay hRight)
        x₀ i₀).tree.stage n).val := by
  obtain ⟨h0, hstep⟩ := (isAdmissibleTraj_def _ _ _ _).mp (mem_admissibleTrajFinset.mp n.2)
  rw [hurricaneMarkovTree_stage_val]
  suffices ∀ k (hk : k ≤ n.1.1.val),
      IsHurricaneReachableFrom x₀.val (n.1.2 ⟨k, Nat.lt_succ_of_le hk⟩).1.val k from
    this n.1.1.val le_rfl
  intro k
  induction k with
  | zero =>
    intro hk
    have hfin : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (n.1.1.val + 1)) = ⟨0, Nat.succ_pos _⟩ := rfl
    have hx0 : (n.1.2 ⟨0, Nat.succ_pos _⟩).1 = x₀ :=
      congrArg (fun p : HurricanePhase width height ↦ p.1) h0
    rw [hfin, hx0]
    simp
  | succ k ih =>
    intro hk
    have hpos := hstep ⟨k, hk⟩
    rw [hurricaneTransitionMatrix_apply] at hpos
    have hw_ne : hurricaneXWeight width wLeft wStay wRight
        (n.1.2 ⟨k, Nat.lt_succ_of_lt hk⟩).1 (n.1.2 ⟨k + 1, Nat.succ_lt_succ hk⟩).1 ≠ 0 := by
      intro hzero
      simp [hurricaneXMoveMatrix_apply, hzero] at hpos
    rw [isHurricaneReachableFrom_fin_succ_iff]
    refine ⟨(n.1.2 ⟨k, Nat.lt_succ_of_lt hk⟩).1, ih (Nat.le_of_succ_le hk), ?_⟩
    rw [hurricaneXWeight_def] at hw_ne
    by_cases h1 : (n.1.2 ⟨k + 1, Nat.succ_lt_succ hk⟩).1.val + 1 =
        (n.1.2 ⟨k, Nat.lt_succ_of_lt hk⟩).1.val
    · exact Or.inl h1
    · by_cases h2 : (n.1.2 ⟨k + 1, Nat.succ_lt_succ hk⟩).1 =
          (n.1.2 ⟨k, Nat.lt_succ_of_lt hk⟩).1
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : (n.1.2 ⟨k, Nat.lt_succ_of_lt hk⟩).1.val + 1 =
            (n.1.2 ⟨k + 1, Nat.succ_lt_succ hk⟩).1.val
        · exact Or.inr (Or.inr h3)
        · simp [h1, h2, h3] at hw_ne

/-- On `hurricaneMarkovTree` ($s = 3$), the Partial Markovian policy `pmAgg 1` ($\bar{s} = 1$,
retaining only the last attribute $m^i$ of the parent MC state) assigns two nodes `n₁, n₂` to the
same aggregated variable group if and only if they have the same current `(x, y, intensity)`
phase and their parent nodes have the exact same hurricane intensity `m^i(a(n₁)) = m^i(a(n₂))`
(regardless of parent `(x, y)` coordinates). -/
theorem hurricaneMarkovTree_pmAgg_one_iff {width : ℕ} (height : ℕ) (hHeight : 0 < height)
    (Px : Matrix (Fin width) (Fin width) ℝ)
    (hPx : Px ∈ Matrix.rowStochastic ℝ (Fin width)) (x₀ : Fin width) (i₀ : Fin 6)
    (n₁ n₂ : HurricaneNode height hHeight Px x₀ i₀) :
    let M := hurricaneMarkovTree height hHeight Px hPx x₀ i₀
    (M.pmAgg 1 (by decide)).phi n₁ = (M.pmAgg 1 (by decide)).phi n₂ ↔
      hurricaneCurPhase n₁ = hurricaneCurPhase n₂ ∧
        (hurricaneCurPhase (M.tree.parent n₁)).2.2 =
          (hurricaneCurPhase (M.tree.parent n₂)).2.2 := by
  intro M
  have hlast_iff : ∀ p₁ p₂ : HurricanePhase width height,
      lastAttrs 1 (by decide) (hurricaneEmbed p₁) =
        lastAttrs 1 (by decide) (hurricaneEmbed p₂) ↔ p₁.2.2 = p₂.2.2 := fun p₁ p₂ ↦ by
    constructor
    · intro h
      have h0 := congrFun h ⟨0, by decide⟩
      simp only [lastAttrs_apply, show (3 - 1 + 0 : ℕ) = 2 by rfl] at h0
      exact Fin.ext (Nat.cast_injective h0)
    · intro h
      ext idx
      have hidx : idx = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp idx.isLt)
      subst hidx
      simp only [lastAttrs_apply, show (3 - 1 + 0 : ℕ) = 2 by rfl]
      exact congrArg (fun k : Fin 6 ↦ (k.val : ℝ)) h
  constructor
  · intro hphi
    have hst : M.tree.stage n₁ = M.tree.stage n₂ := (StageAggregation.phi_eq_iff.mp hphi).1
    obtain ⟨hmc, hpar⟩ := (M.pmAgg_phi_eq_iff (by decide) rfl hst.symm).mp hphi
    simp only [M, hurricaneMarkovTree_mcState] at hmc hpar
    exact ⟨hurricaneEmbed_injective hmc, (hlast_iff _ _).mp hpar⟩
  · rintro ⟨hcur, hpar⟩
    have hy₁ := (hurricaneMarkovTree_y_eq_stage height hHeight Px hPx x₀ i₀ n₁).1
    have hy₂ := (hurricaneMarkovTree_y_eq_stage height hHeight Px hPx x₀ i₀ n₂).1
    have hst : M.tree.stage n₁ = M.tree.stage n₂ :=
      Fin.ext (hy₁.symm.trans ((congrArg (fun p ↦ p.2.1.val) hcur).trans hy₂))
    refine (M.pmAgg_phi_eq_iff (by decide) rfl hst.symm).mpr ?_
    simp only [M, hurricaneMarkovTree_mcState]
    exact ⟨congrArg hurricaneEmbed hcur, (hlast_iff _ _).mpr hpar⟩

/-- Contrast with `hurricaneMarkovTree_pmAgg_one_iff`: Double Markovian (`mmAgg`) identifies two
nodes `n₁, n₂` of `hurricaneMarkovTree` if and only if both their current `(x, y, intensity)`
phases and their full parent `(x, y, intensity)` phases (including parent location) coincide. -/
theorem hurricaneMarkovTree_mmAgg_iff {width : ℕ} (height : ℕ) (hHeight : 0 < height)
    (Px : Matrix (Fin width) (Fin width) ℝ)
    (hPx : Px ∈ Matrix.rowStochastic ℝ (Fin width)) (x₀ : Fin width) (i₀ : Fin 6)
    (n₁ n₂ : HurricaneNode height hHeight Px x₀ i₀) :
    let M := hurricaneMarkovTree height hHeight Px hPx x₀ i₀
    M.mmAgg.phi n₁ = M.mmAgg.phi n₂ ↔
      hurricaneCurPhase n₁ = hurricaneCurPhase n₂ ∧
        hurricaneCurPhase (M.tree.parent n₁) = hurricaneCurPhase (M.tree.parent n₂) := by
  intro M
  constructor
  · intro hphi
    have hst : M.tree.stage n₁ = M.tree.stage n₂ := (StageAggregation.phi_eq_iff.mp hphi).1
    obtain ⟨hmc, hpar⟩ := (M.mmAgg_phi_eq_iff rfl hst.symm).mp hphi
    simp only [M, hurricaneMarkovTree_mcState] at hmc hpar
    exact ⟨hurricaneEmbed_injective hmc, hurricaneEmbed_injective hpar⟩
  · rintro ⟨hcur, hpar⟩
    have hy₁ := (hurricaneMarkovTree_y_eq_stage height hHeight Px hPx x₀ i₀ n₁).1
    have hy₂ := (hurricaneMarkovTree_y_eq_stage height hHeight Px hPx x₀ i₀ n₂).1
    have hst : M.tree.stage n₁ = M.tree.stage n₂ :=
      Fin.ext (hy₁.symm.trans ((congrArg (fun p ↦ p.2.1.val) hcur).trans hy₂))
    refine (M.mmAgg_phi_eq_iff rfl hst.symm).mpr ?_
    simp only [M, hurricaneMarkovTree_mcState]
    exact ⟨congrArg hurricaneEmbed hcur, congrArg hurricaneEmbed hpar⟩

/-! ### 3. Euclidean Shelter Demand Generation (`Appendix B.3`) -/

/-- Shelter demand $d_{j,m}$ generated at shelter position `sPos` by a hurricane at position
`hPos` with intensity `intensity : Fin 6`, radius of influence `δMax`, and maximum shelter demand
`dMax`: piecewise linear in Euclidean distance `dist hPos sPos` within `δMax` and quadratic in
`intensity / 5`. -/
noncomputable def hurricaneShelterDemand (δMax dMax : ℝ)
    (hPos sPos : EuclideanSpace ℝ (Fin 2)) (intensity : Fin 6) : ℝ :=
  if dist hPos sPos < δMax then
    dMax * (1 - dist hPos sPos / δMax) * ((intensity.val : ℝ) / 5) ^ 2
  else 0

/-- Definitional unfolding of `hurricaneShelterDemand`. -/
theorem hurricaneShelterDemand_def (δMax dMax : ℝ)
    (hPos sPos : EuclideanSpace ℝ (Fin 2)) (intensity : Fin 6) :
    hurricaneShelterDemand δMax dMax hPos sPos intensity =
      if dist hPos sPos < δMax then
        dMax * (1 - dist hPos sPos / δMax) * ((intensity.val : ℝ) / 5) ^ 2
      else 0 := rfl

/-- Formula for `hurricaneShelterDemand` inside the radius of influence `dist hPos sPos < δMax`.
-/
theorem hurricaneShelterDemand_of_lt {δMax dMax : ℝ}
    {hPos sPos : EuclideanSpace ℝ (Fin 2)} {intensity : Fin 6}
    (h : dist hPos sPos < δMax) :
    hurricaneShelterDemand δMax dMax hPos sPos intensity =
      dMax * (1 - dist hPos sPos / δMax) * ((intensity.val : ℝ) / 5) ^ 2 := by
  simp [hurricaneShelterDemand_def, h]

/-- Shelters at Euclidean distance at least `δMax` from the hurricane have zero demand. -/
theorem hurricaneShelterDemand_eq_zero_of_le_dist {δMax dMax : ℝ}
    {hPos sPos : EuclideanSpace ℝ (Fin 2)} {intensity : Fin 6}
    (h : δMax ≤ dist hPos sPos) :
    hurricaneShelterDemand δMax dMax hPos sPos intensity = 0 := by
  rw [hurricaneShelterDemand_def, ite_eq_right_iff]
  intro hlt
  linarith

/-- Shelter demand vanishes whenever the hurricane intensity is at dissipation level `0`. -/
@[simp]
theorem hurricaneShelterDemand_eq_zero_of_intensity_zero (δMax dMax : ℝ)
    (hPos sPos : EuclideanSpace ℝ (Fin 2)) :
    hurricaneShelterDemand δMax dMax hPos sPos 0 = 0 := by
  simp [hurricaneShelterDemand_def]

/-- For positive radius `0 < δMax` and nonnegative `dMax`, `hurricaneShelterDemand` is
nonnegative. -/
theorem hurricaneShelterDemand_nonneg {δMax dMax : ℝ} (hδ : 0 < δMax) (hd : 0 ≤ dMax)
    (hPos sPos : EuclideanSpace ℝ (Fin 2)) (intensity : Fin 6) :
    0 ≤ hurricaneShelterDemand δMax dMax hPos sPos intensity := by
  rw [hurricaneShelterDemand_def]
  split_ifs with hlt
  · have hdiv : dist hPos sPos / δMax < 1 := (div_lt_one hδ).mpr hlt
    exact mul_nonneg (mul_nonneg hd (by linarith)) (sq_nonneg _)
  · exact le_rfl

/-- For positive radius `0 < δMax` and nonnegative `dMax`, `hurricaneShelterDemand` never exceeds
`dMax`. -/
theorem hurricaneShelterDemand_le_dMax {δMax dMax : ℝ} (hδ : 0 < δMax) (hd : 0 ≤ dMax)
    (hPos sPos : EuclideanSpace ℝ (Fin 2)) (intensity : Fin 6) :
    hurricaneShelterDemand δMax dMax hPos sPos intensity ≤ dMax := by
  rw [hurricaneShelterDemand_def]
  split_ifs with hlt
  · have hdiv_nonneg : 0 ≤ dist hPos sPos / δMax := div_nonneg dist_nonneg hδ.le
    have hdiv_lt : dist hPos sPos / δMax < 1 := (div_lt_one hδ).mpr hlt
    have hint_le : (intensity.val : ℝ) ≤ 5 := by
      exact_mod_cast Nat.le_of_lt_succ intensity.isLt
    have hint_nonneg : 0 ≤ (intensity.val : ℝ) / 5 := by positivity
    have hint_div : (intensity.val : ℝ) / 5 ≤ 1 := by linarith
    have hsq_le : ((intensity.val : ℝ) / 5) ^ 2 ≤ 1 := by
      nlinarith
    have hfac_le : (1 - dist hPos sPos / δMax) * ((intensity.val : ℝ) / 5) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg ((intensity.val : ℝ) / 5)]
    nlinarith
  · exact hd

/-- Maximum shelter demand `dMax` is attained when the hurricane lies directly over the shelter
(`hPos = pos`, `sPos = pos`) at maximum intensity level `5`. -/
theorem hurricaneShelterDemand_eq_dMax_of_same_pos_max_intensity {δMax : ℝ} (hδ : 0 < δMax)
    (dMax : ℝ) (pos : EuclideanSpace ℝ (Fin 2)) :
    hurricaneShelterDemand δMax dMax pos pos ⟨5, by decide⟩ = dMax := by
  rw [hurricaneShelterDemand_def]
  simp only [dist_self, hδ, ↓reduceIte, zero_div, sub_zero]
  ring

/-- `hurricaneShelterDemand` is additive in the shelter maximum-demand parameter `dMax`. -/
theorem hurricaneShelterDemand_add_dMax (δMax d₁ d₂ : ℝ)
    (hPos sPos : EuclideanSpace ℝ (Fin 2)) (intensity : Fin 6) :
    hurricaneShelterDemand δMax (d₁ + d₂) hPos sPos intensity =
      hurricaneShelterDemand δMax d₁ hPos sPos intensity +
        hurricaneShelterDemand δMax d₂ hPos sPos intensity := by
  rw [hurricaneShelterDemand_def, hurricaneShelterDemand_def, hurricaneShelterDemand_def]
  split_ifs <;> ring

/-! ### 4. Initial Capacity and 16 Contingency Modality Options (`Appendix B.4`) -/

/-- Total initial DC capacity $C^{\mathrm{ini}} = d^{\max} \cdot p$ in a land cell with maximum
demand `dMax` and initial capacity percentage `p`. -/
def initialCellCapacity (dMax p : ℝ) : ℝ := dMax * p

/-- Definitional unfolding of `initialCellCapacity`. -/
theorem initialCellCapacity_def : initialCellCapacity = fun dMax p ↦ dMax * p := rfl

/-- Evaluation of `initialCellCapacity`. -/
@[simp]
theorem initialCellCapacity_apply (dMax p : ℝ) : initialCellCapacity dMax p = dMax * p := rfl

/-- Location scope of a contingency modality across `width` land cells: either an adjacent pair
`{c, c + 1}` or all land cells simultaneously. -/
inductive CellLocationOption (width : ℕ) : Type
  | /-- Modality increasing DC capacity in adjacent land cells `c` and `c + 1`. -/
    adjacent (c : Fin (width - 1))
  | /-- Modality increasing DC capacity across all land cells. -/
    allCells
  deriving DecidableEq

/-- Canonical equivalence between `CellLocationOption width` and `Fin (width - 1) ⊕ Unit`. -/
def cellLocationOptionEquivSum (width : ℕ) :
    CellLocationOption width ≃ Fin (width - 1) ⊕ Unit where
  toFun
    | .adjacent c => .inl c
    | .allCells => .inr ()
  invFun
    | .inl c => .adjacent c
    | .inr () => .allCells
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with c | ⟨⟩ <;> rfl

/-- Finite enumeration of `CellLocationOption width` via `cellLocationOptionEquivSum`. -/
instance instFintypeCellLocationOption (width : ℕ) : Fintype (CellLocationOption width) :=
  Fintype.ofEquiv (Fin (width - 1) ⊕ Unit) (cellLocationOptionEquivSum width).symm

/-- For every grid of width `width ≥ 1`, there are exactly `width` location-based modality
options: `width - 1` adjacent cell pairs together with `allCells`. -/
theorem card_cellLocationOption {width : ℕ} (h : 1 ≤ width) :
    Fintype.card (CellLocationOption width) = width := by
  rw [Fintype.card_congr (cellLocationOptionEquivSum width), Fintype.card_sum,
    Fintype.card_fin, Fintype.card_unique]
  omega

/-- Boolean test indicating whether location option `opt` affects DCs located in land `cell`. -/
def CellLocationOption.affectsCell {width : ℕ}
    (opt : CellLocationOption width) (cell : Fin width) : Bool :=
  match opt with
  | .adjacent c => decide (cell.val = c.val ∨ cell.val = c.val + 1)
  | .allCells => true

/-- Simp evaluation of `CellLocationOption.affectsCell` for an adjacent-pair option. -/
@[simp]
theorem CellLocationOption.affectsCell_adjacent {width : ℕ} (c : Fin (width - 1))
    (cell : Fin width) :
    (CellLocationOption.adjacent c).affectsCell cell =
      decide (cell.val = c.val ∨ cell.val = c.val + 1) := rfl

/-- Simp evaluation of `CellLocationOption.affectsCell` for `allCells`. -/
@[simp]
theorem CellLocationOption.affectsCell_allCells {width : ℕ} (cell : Fin width) :
    (CellLocationOption.allCells : CellLocationOption width).affectsCell cell = true := rfl

/-- An adjacent location option `adjacent c` affects exactly the two land cells `c` and `c + 1`.
-/
theorem CellLocationOption.filter_affectsCell_adjacent {width : ℕ} (c : Fin (width - 1)) :
    Finset.univ.filter
      (fun cell : Fin width ↦ (CellLocationOption.adjacent c).affectsCell cell = true) =
      {⟨c.val, by have := c.isLt; omega⟩, ⟨c.val + 1, by have := c.isLt; omega⟩} := by
  ext cell
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, affectsCell_adjacent,
    decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]

/-- Contingency modality tier determining the four percentage capacity-expansion levels. -/
inductive ModalityTier : Type
  | /-- Tier with `10%, 20%, 30%, 40%` capacity-increment levels. -/
    type1
  | /-- Tier with `15%, 30%, 45%, 60%` capacity-increment levels. -/
    type2
  deriving DecidableEq

/-- Finite enumeration of `ModalityTier`. -/
instance instFintypeModalityTier : Fintype ModalityTier where
  elems := {.type1, .type2}
  complete x := by cases x <;> simp

/-- Fractional capacity-increment rate associated with `tier : ModalityTier` and increment level
`k : Fin 4` (`10%, 20%, 30%, 40%` for `type1` and `15%, 30%, 45%, 60%` for `type2`). -/
noncomputable def ModalityTier.rate (tier : ModalityTier) (k : Fin 4) : ℝ :=
  match tier, k.val with
  | .type1, 0 => 10 / 100
  | .type1, 1 => 20 / 100
  | .type1, 2 => 30 / 100
  | .type1, _ => 40 / 100
  | .type2, 0 => 15 / 100
  | .type2, 1 => 30 / 100
  | .type2, 2 => 45 / 100
  | .type2, _ => 60 / 100

/-- Definitional unfolding of `ModalityTier.rate`. -/
theorem ModalityTier.rate_def (tier : ModalityTier) (k : Fin 4) :
    tier.rate k =
      match tier, k.val with
      | .type1, 0 => 10 / 100
      | .type1, 1 => 20 / 100
      | .type1, 2 => 30 / 100
      | .type1, _ => 40 / 100
      | .type2, 0 => 15 / 100
      | .type2, 1 => 30 / 100
      | .type2, 2 => 45 / 100
      | .type2, _ => 60 / 100 := rfl

/-- Closed-form arithmetic progression for `ModalityTier.type1.rate`. -/
theorem ModalityTier.rate_type1_eq (k : Fin 4) :
    ModalityTier.type1.rate k = ((k.val + 1 : ℕ) : ℝ) * (10 / 100) := by
  fin_cases k <;> norm_num [ModalityTier.rate_def]

/-- Closed-form arithmetic progression for `ModalityTier.type2.rate`. -/
theorem ModalityTier.rate_type2_eq (k : Fin 4) :
    ModalityTier.type2.rate k = ((k.val + 1 : ℕ) : ℝ) * (15 / 100) := by
  fin_cases k <;> norm_num [ModalityTier.rate_def]

/-- Every modality tier rate is strictly positive. -/
theorem ModalityTier.rate_pos (tier : ModalityTier) (k : Fin 4) : 0 < tier.rate k := by
  cases tier <;> fin_cases k <;> norm_num [ModalityTier.rate_def]

/-- Contingency modality option combining a land-cell location scope in
`CellLocationOption width` with one of the `4` percentage increment levels. -/
abbrev ContingencyModality (width : ℕ) : Type := CellLocationOption width × Fin 4

/-- On any grid of width `width ≥ 1`, there are `4 * width` contingency modality options. -/
theorem card_contingencyModality {width : ℕ} (h : 1 ≤ width) :
    Fintype.card (ContingencyModality width) = 4 * width := by
  rw [Fintype.card_prod, card_cellLocationOption h, Fintype.card_fin, mul_comm]

/-- On a width-`4` grid (such as the $4 \times 5$ instance grid), there are exactly `16`
contingency modality options (`4` location scopes $\times$ `4` percentage increments). -/
theorem card_contingencyModality_four : Fintype.card (ContingencyModality 4) = 16 :=
  card_contingencyModality (by decide)

/-- Canonical equivalence indexing the `4 * width` contingency modalities by `Fin (4 * width)`
when `1 ≤ width`. -/
noncomputable def contingencyModalityEquivFin {width : ℕ} (h : 1 ≤ width) :
    ContingencyModality width ≃ Fin (4 * width) :=
  Fintype.equivOfCardEq (by rw [card_contingencyModality h, Fintype.card_fin])

/-- Per-stage capacity increment matrix $K_{j\ell}$ across DCs `j : Fin nJ` (located in land
cells `dcCell j` with initial capacities `initCap j`) and contingency modalities
`ℓ : ContingencyModality width`. -/
noncomputable def modalityCapIncrement {width nJ : ℕ} (tier : ModalityTier)
    (dcCell : Fin nJ → Fin width) (initCap : Fin nJ → ℝ) :
    Matrix (Fin nJ) (ContingencyModality width) ℝ :=
  Matrix.of fun j ℓ ↦
    if ℓ.1.affectsCell (dcCell j) then initCap j * tier.rate ℓ.2 else 0

/-- Definitional unfolding of `modalityCapIncrement`. -/
theorem modalityCapIncrement_def {width nJ : ℕ} (tier : ModalityTier)
    (dcCell : Fin nJ → Fin width) (initCap : Fin nJ → ℝ) :
    modalityCapIncrement tier dcCell initCap =
      Matrix.of fun j ℓ ↦
        if ℓ.1.affectsCell (dcCell j) then initCap j * tier.rate ℓ.2 else 0 := rfl

/-- Entrywise evaluation of `modalityCapIncrement`. -/
@[simp]
theorem modalityCapIncrement_apply {width nJ : ℕ} (tier : ModalityTier)
    (dcCell : Fin nJ → Fin width) (initCap : Fin nJ → ℝ)
    (j : Fin nJ) (ℓ : ContingencyModality width) :
    modalityCapIncrement tier dcCell initCap j ℓ =
      if ℓ.1.affectsCell (dcCell j) then initCap j * tier.rate ℓ.2 else 0 := rfl

/-- Under nonnegative initial DC capacities, every modality capacity increment $K_{j\ell}$ is
nonnegative. -/
theorem modalityCapIncrement_nonneg {width nJ : ℕ} (tier : ModalityTier)
    (dcCell : Fin nJ → Fin width) {initCap : Fin nJ → ℝ} (hCap : ∀ j, 0 ≤ initCap j)
    (j : Fin nJ) (ℓ : ContingencyModality width) :
    0 ≤ modalityCapIncrement tier dcCell initCap j ℓ := by
  rw [modalityCapIncrement_apply]
  split_ifs
  · exact mul_nonneg (hCap j) (tier.rate_pos ℓ.2).le
  · exact le_rfl

/-- Verification of the numerical contingency-modality example on a width-`4` grid under
`ModalityTier.type1` and active modality `(adjacent ⟨2, _⟩, ⟨1, _⟩)` (affecting cells `2` and `3`
by `20%`): a DC in cell `0` receives capacity increment `0`, while a DC in cell `2` with initial
capacity `100` receives capacity increment `20`. -/
theorem modalityCapIncrement_appendix_example {nJ : ℕ}
    (dcCell : Fin nJ → Fin 4) (initCap : Fin nJ → ℝ) (j₀ j₂ : Fin nJ)
    (hj₀ : dcCell j₀ = ⟨0, by decide⟩) (hj₂ : dcCell j₂ = ⟨2, by decide⟩)
    (hCap₂ : initCap j₂ = 100) :
    modalityCapIncrement .type1 dcCell initCap j₀
        (.adjacent ⟨2, by decide⟩, ⟨1, by decide⟩) = 0 ∧
      modalityCapIncrement .type1 dcCell initCap j₂
        (.adjacent ⟨2, by decide⟩, ⟨1, by decide⟩) = 20 := by
  simp only [modalityCapIncrement_apply, hj₀, hj₂, hCap₂, CellLocationOption.affectsCell_adjacent,
    ModalityTier.rate_def]
  constructor <;> norm_num

end Papers.arxiv_2207_14779
