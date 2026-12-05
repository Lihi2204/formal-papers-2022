module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gypsy Akhyar, Yifan Guo, Lihexuan Yuan,
   "From boxes to polynomials: a story of generalisation", arXiv:2203.00223,
   https://arxiv.org/abs/2203.00223. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.HookContent
public import TauCeti.Combinatorics.Young.HookLength.BetaNumbers
public import TauCeti.Combinatorics.Young.OfRowLens

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integer Hook-Content Identity and Boundary-Path Proof (Sections 0–1)

This module formalizes Sections 0 and 1 of Akhyar, Guo, and Yuan (*From Boxes to Polynomials: A
story of generalisation*, `arXiv:2203.00223`):

1. **Box diagrams, content, and hook length (`Section 0`)**: 0-indexed `YoungDiagram` models of the
   diagrams $\lambda = (6, 6, 3, 2, 1)$ and $\lambda = (5, 4, 4, 3, 2)$, together with
   shift-invariance between
   1-indexed and 0-indexed content.
2. **Boundary-path step decomposition (`Section 1`)**: the row-to-row step count
   `rowSteps μ i j = μ.rowLen i - μ.rowLen j + (j - i)` and the
   boundary-path hook complement `hookComplement μ n c = c + n - μ.colLen c`. For every row `i <
   n` with `μ.colLen 0 ≤ n`, both
   `{μ.hookLength (i, c)} ⊔ {rowSteps μ i j}` and
   `{n + c - i} ⊔ {j - i}` partition `Finset.Icc 1 (μ.betaNumber n i)`, yielding the row-by-row
   factorial property and an arbitrary commutative-monoid product identity used directly in
   Section 2.
3. **Integer version (, eqs. (A), (B), (C))**: cross-multiplied natural-number
   and integer forms and the field quotient identity
   $\prod_{b \in \mu} \frac{n + c(b)}{h(b)} =
   \prod_{0 \le i < j < n} \frac{\mu_i - \mu_j + j - i}{j - i}$, together with full evaluation on
   $\lambda = (5, 4, 4, 3, 2)$ and $n = 5$.

## Source correspondence

Source file: `AkhyarGuoYuan.tex` (`arXiv:2203.00223`):
- Section 0 (`Introduction`, L125–276): `lambda66321`, `lambda66321_witness`, `lambda54432`,
  `lambda54432_witness`, `cellContent_succ_succ`, `int_add_cellContent_eq`.
- Section 1:
  `rowSteps`, `rowSteps_eq_betaNumber_sub`, `hookComplement`,
  `hookLength_add_hookComplement_eq_betaNumber`, `hookLength_image_union_rowSteps_image_eq_Icc`,
  `shiftedContent_image_union_rowDiff_image_eq_Icc`, `prod_hookLength_row_mul_prod_rowSteps`,
  `prod_shiftedContent_row_mul_prod_rowDiff`, `row_hookLength_mul_rowSteps_eq_factorial`,
  `row_shiftedContent_mul_rowDiff_eq_factorial`, `integerVersion_cross_mul`,
  `integerVersion_cross_mul_int`, `integerVersion`, `integerVersion_fiveFourFourThreeTwo_witness`.
-/

public section

namespace Papers.arxiv_2203_00223

open Finset Nat

/-! ### Section 0: Young Diagrams, Content, and Hook Length Examples -/

/-- The Young diagram $\lambda = (6, 6, 3, 2, 1)$ from Figure  in
0-indexed coordinates. -/
def lambda66321 : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![6, 6, 3, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))

/-- Row length formula for `lambda66321`. -/
theorem rowLen_lambda66321 (k : Fin 5) : lambda66321.rowLen k = ![6, 6, 3, 2, 1] k :=
  YoungDiagram.rowLen_ofRowLensFin ![6, 6, 3, 2, 1] _ k

/-- Witness for Figure : the 1-indexed box `(2, 4)` (0-indexed `(1, 3)`)
lies in `lambda66321`, which has `5` rows, first row length `6`, and `18` boxes. -/
theorem lambda66321_witness :
    (1, 3) ∈ lambda66321 ∧
      lambda66321.colLen 0 = 5 ∧
      lambda66321.rowLen 0 = 6 ∧
      lambda66321.card = 18 := by
  have hrow1 : lambda66321.rowLen 1 = 6 := rowLen_lambda66321 1
  have hrow4 : lambda66321.rowLen 4 = 1 := rowLen_lambda66321 4
  have hrow0 : lambda66321.rowLen 0 = 6 := rowLen_lambda66321 0
  have hmem : (1, 3) ∈ lambda66321 := by
    rw [YoungDiagram.mem_iff_lt_rowLen, hrow1]
    decide
  have hcol0 : lambda66321.colLen 0 = 5 := by
    have hle : lambda66321.colLen 0 ≤ 5 :=
      YoungDiagram.colLen_zero_ofRowLensFin_le ![6, 6, 3, 2, 1] _
    have h4 : (4, 0) ∈ lambda66321 := by
      rw [YoungDiagram.mem_iff_lt_rowLen, hrow4]
      decide
    have hlt := YoungDiagram.mem_iff_lt_colLen.mp h4
    omega
  have hcard : lambda66321.card = 18 := by
    change (YoungDiagram.ofRowLensFin ![6, 6, 3, 2, 1] _).card = 18
    rw [YoungDiagram.card_ofRowLensFin]
    decide
  exact ⟨hmem, hcol0, hrow0, hcard⟩

/-- The Young diagram $\lambda = (5, 4, 4, 3, 2)$ used in Figures –
 and – in 0-indexed
coordinates. -/
def lambda54432 : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![5, 4, 4, 3, 2] (Fin.antitone_iff_succ_le.mpr (by decide))

/-- Row length formula for `lambda54432`. -/
theorem rowLen_lambda54432 (k : Fin 5) : lambda54432.rowLen k = ![5, 4, 4, 3, 2] k :=
  YoungDiagram.rowLen_ofRowLensFin ![5, 4, 4, 3, 2] _ k

private theorem rowLen_lambda54432_ge {i : ℕ} (hi : 5 ≤ i) : lambda54432.rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le ![5, 4, 4, 3, 2] _ hi

/-- Witness for Figures  and  on `lambda54432`:
1-indexed `(5, 2)` (0-indexed `(4, 1)`) has content `-3`, 1-indexed `(2, 3)` (0-indexed `(1, 2)`)
has `armLength = 1`, `legLength = 2`, `hookLength = 4`, `colLen 0 = 5`, and `card = 18`. -/
theorem lambda54432_witness :
    (4, 1) ∈ lambda54432 ∧
      YoungDiagram.cellContent (4, 1) = -3 ∧
      (1, 2) ∈ lambda54432 ∧
      lambda54432.armLength (1, 2) = 1 ∧
      lambda54432.legLength (1, 2) = 2 ∧
      lambda54432.hookLength (1, 2) = 4 ∧
      lambda54432.colLen 0 = 5 ∧
      lambda54432.card = 18 := by
  have hrow1 : lambda54432.rowLen 1 = 4 := rowLen_lambda54432 1
  have hrow4 : lambda54432.rowLen 4 = 2 := rowLen_lambda54432 4
  have hmem41 : (4, 1) ∈ lambda54432 := by
    rw [YoungDiagram.mem_iff_lt_rowLen, hrow4]
    decide
  have hcont41 : YoungDiagram.cellContent (4, 1) = -3 := by
    rw [YoungDiagram.cellContent_mk]
    norm_num
  have hmem12 : (1, 2) ∈ lambda54432 := by
    rw [YoungDiagram.mem_iff_lt_rowLen, hrow1]
    decide
  have hcol2 : lambda54432.colLen 2 = 4 := by
    have hrow3 : lambda54432.rowLen 3 = 3 := rowLen_lambda54432 3
    have hlt3 : 3 < lambda54432.colLen 2 := by
      rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, hrow3]
      decide
    have hnot4 : ¬ 4 < lambda54432.colLen 2 := by
      rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, hrow4]
      decide
    omega
  have harm : lambda54432.armLength (1, 2) = 1 := by
    rw [YoungDiagram.armLength_def]
    dsimp only
    rw [hrow1]
  have hleg : lambda54432.legLength (1, 2) = 2 := by
    rw [YoungDiagram.legLength_def]
    dsimp only
    rw [hcol2]
  have hhook : lambda54432.hookLength (1, 2) = 4 := by
    rw [YoungDiagram.hookLength_def, harm, hleg]
  have hcol0 : lambda54432.colLen 0 = 5 := by
    have hle : lambda54432.colLen 0 ≤ 5 :=
      YoungDiagram.colLen_zero_ofRowLensFin_le ![5, 4, 4, 3, 2] _
    have h40 : 4 < lambda54432.colLen 0 := by
      rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, hrow4]
      decide
    omega
  have hcard : lambda54432.card = 18 := by
    change (YoungDiagram.ofRowLensFin ![5, 4, 4, 3, 2] _).card = 18
    rw [YoungDiagram.card_ofRowLensFin]
    decide
  exact ⟨hmem41, hcont41, hmem12, harm, hleg, hhook, hcol0, hcard⟩

/-- Content is shift-invariant between 0-indexed coordinates `(i, j)` and 1-indexed paper
coordinates `(i + 1, j + 1)`. -/
theorem cellContent_succ_succ (i j : ℕ) :
    YoungDiagram.cellContent (i + 1, j + 1) = YoungDiagram.cellContent (i, j) := by
  simp only [YoungDiagram.cellContent_mk, Nat.cast_add, Nat.cast_one]
  ring

/-- For any cell `b ∈ μ` and `μ.colLen 0 ≤ n`, the integer `(n : ℤ) + cellContent b` is positive
and equals the natural number `n + b.2 - b.1`. -/
theorem int_add_cellContent_eq {μ : YoungDiagram} {n : ℕ} (hμ : μ.colLen 0 ≤ n)
    {b : ℕ × ℕ} (hb : b ∈ μ) :
    (n : ℤ) + YoungDiagram.cellContent b = ((n + b.2 - b.1 : ℕ) : ℤ) ∧ 0 < n + b.2 - b.1 := by
  have hb1 : b.1 < n := (YoungDiagram.lt_colLen_zero_of_mem hb).trans_le hμ
  rw [YoungDiagram.cellContent_def, Nat.cast_sub (by omega : b.1 ≤ n + b.2), Nat.cast_add]
  exact ⟨by ring, by omega⟩

/-! ### Section 1: Boundary-Path Steps, Disjoint Partitions, and Integer Version -/

/-- The boundary-path step count from the right end of row `i` to the right end of row `j` in `μ`:
`μ.rowLen i - μ.rowLen j + (j - i)` (for `i ≤ j`). -/
def rowSteps (μ : YoungDiagram) (i j : ℕ) : ℕ :=
  μ.rowLen i - μ.rowLen j + (j - i)

/-- Definitional formula for `rowSteps`. -/
theorem rowSteps_def (μ : YoungDiagram) (i j : ℕ) :
    rowSteps μ i j = μ.rowLen i - μ.rowLen j + (j - i) := by
  rfl

/-- For `i < j < n`, `rowSteps μ i j` equals the beta-number difference
`μ.betaNumber n i - μ.betaNumber n j`. -/
theorem rowSteps_eq_betaNumber_sub {μ : YoungDiagram} {n i j : ℕ} (hij : i < j) (hjn : j < n) :
    rowSteps μ i j = μ.betaNumber n i - μ.betaNumber n j := by
  have hanti : μ.rowLen j ≤ μ.rowLen i := μ.rowLen_anti i j hij.le
  simp only [rowSteps_def, YoungDiagram.betaNumber_def]
  omega

/-- For `i < j`, `rowSteps μ i j` is strictly positive. -/
theorem rowSteps_pos {μ : YoungDiagram} {i j : ℕ} (hij : i < j) : 0 < rowSteps μ i j := by
  rw [rowSteps_def]
  omega

/-- Witness for Figure : traveling along the boundary of `lambda54432` from
row `1` (1-indexed `2`) to row `4` (1-indexed `5`) takes `5` steps. -/
theorem rowSteps_lambda54432_witness : rowSteps lambda54432 1 4 = 5 := by
  have hrow1 : lambda54432.rowLen 1 = 4 := rowLen_lambda54432 1
  have hrow4 : lambda54432.rowLen 4 = 2 := rowLen_lambda54432 4
  rw [rowSteps_def, hrow1, hrow4]

/-- The boundary-path complement of the hook length of cell `(i, c)` inside the walk of length
`μ.betaNumber n i`: the column-bottom to row-`n` walk length `c + n - μ.colLen c`. -/
def hookComplement (μ : YoungDiagram) (n c : ℕ) : ℕ :=
  c + n - μ.colLen c

/-- Definitional formula for `hookComplement`. -/
theorem hookComplement_def (μ : YoungDiagram) (n c : ℕ) :
    hookComplement μ n c = c + n - μ.colLen c := by
  rfl

/-- For any cell `(i, c) ∈ μ` with `μ.colLen 0 ≤ n`, the hook length `μ.hookLength (i, c)` and
its boundary complement `hookComplement μ n c` sum to `μ.betaNumber n i`. -/
theorem hookLength_add_hookComplement_eq_betaNumber {μ : YoungDiagram} {n i c : ℕ}
    (hμ : μ.colLen 0 ≤ n) (hc : c < μ.rowLen i) :
    μ.hookLength (i, c) + hookComplement μ n c = μ.betaNumber n i := by
  have hcol : μ.colLen c ≤ n := (μ.colLen_anti 0 c (Nat.zero_le c)).trans hμ
  rw [hookComplement_def, YoungDiagram.hookLength_add_eq_betaNumber hcol hc]

/-- Witness for Figure : on `lambda54432`, box `(0, 1)` (1-indexed `(1, 2)`)
has boundary walk length `hookLength (0, 1) = 8`. -/
theorem hookLength_boundary_lambda54432_witness : lambda54432.hookLength (0, 1) = 8 := by
  have hrow0 : lambda54432.rowLen 0 = 5 := rowLen_lambda54432 0
  have hcol1 : lambda54432.colLen 1 = 5 := by
    have hrow4 : lambda54432.rowLen 4 = 2 := rowLen_lambda54432 4
    have hle : lambda54432.colLen 1 ≤ 5 :=
      (lambda54432.colLen_anti 0 1 (Nat.zero_le 1)).trans
        (YoungDiagram.colLen_zero_ofRowLensFin_le ![5, 4, 4, 3, 2] _)
    have hlt4 : 4 < lambda54432.colLen 1 := by
      rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, hrow4]
      decide
    omega
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
  dsimp only
  rw [hrow0, hcol1]

/-- The hook lengths along row `i` are injective in the column index `c < μ.rowLen i`. -/
theorem injOn_hookLength_row (μ : YoungDiagram) (i : ℕ) :
    Set.InjOn (fun c ↦ μ.hookLength (i, c)) (Finset.range (μ.rowLen i)) := by
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd hab
      (μ.hookLength_lt_hookLength_of_col_lt (YoungDiagram.mem_iff_lt_rowLen.mpr hb) hlt).ne'
  · rfl
  · exact absurd hab
      (μ.hookLength_lt_hookLength_of_col_lt (YoungDiagram.mem_iff_lt_rowLen.mpr ha) hgt).ne

/-- For fixed `i < n`, `rowSteps μ i` is injective on `Finset.Ico (i + 1) n`. -/
theorem injOn_rowSteps (μ : YoungDiagram) (n i : ℕ) :
    Set.InjOn (fun j ↦ rowSteps μ i j) (Finset.Ico (i + 1) n) := by
  intro j₁ hj₁ j₂ hj₂ hEq
  simp only [Finset.coe_Ico, Set.mem_Ico] at hj₁ hj₂
  dsimp only at hEq
  rw [rowSteps_eq_betaNumber_sub (by omega) hj₁.2,
    rowSteps_eq_betaNumber_sub (by omega) hj₂.2] at hEq
  have hj1_lt : μ.betaNumber n j₁ < μ.betaNumber n i := μ.betaNumber_lt_betaNumber (by omega) hj₁.2
  have hj2_lt : μ.betaNumber n j₂ < μ.betaNumber n i := μ.betaNumber_lt_betaNumber (by omega) hj₂.2
  have hβ : μ.betaNumber n j₁ = μ.betaNumber n j₂ := by omega
  exact μ.injOn_betaNumber n (Set.mem_Iio.mpr hj₁.2) (Set.mem_Iio.mpr hj₂.2) hβ

/-- For fixed `i < n`, the row hook lengths `{μ.hookLength (i, c)}` and the row-to-row step
counts `{rowSteps μ i j}` ($i < j < n$) are disjoint. -/
theorem disjoint_hookLength_image_rowSteps_image {μ : YoungDiagram} {n i : ℕ} :
    Disjoint ((Finset.range (μ.rowLen i)).image fun c ↦ μ.hookLength (i, c))
      ((Finset.Ico (i + 1) n).image fun j ↦ rowSteps μ i j) := by
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hm₁
  obtain ⟨j, hj, hmj⟩ := Finset.mem_image.mp hm₂
  rw [Finset.mem_range] at hc
  obtain ⟨hij, _⟩ := Finset.mem_Ico.mp hj
  have hcol : i < μ.colLen c := YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr hc)
  have hanti : μ.rowLen j ≤ μ.rowLen i := μ.rowLen_anti i j (by omega)
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    rowSteps_def] at hmj
  dsimp only at hmj
  by_cases hjc : (j, c) ∈ μ
  · have h1 : j < μ.colLen c := YoungDiagram.mem_iff_lt_colLen.mp hjc
    have h2 : c < μ.rowLen j := YoungDiagram.mem_iff_lt_rowLen.mp hjc
    omega
  · have h1 : μ.colLen c ≤ j := Nat.not_lt.mp fun h ↦ hjc (YoungDiagram.mem_iff_lt_colLen.mpr h)
    have h2 : μ.rowLen j ≤ c := Nat.not_lt.mp fun h ↦ hjc (YoungDiagram.mem_iff_lt_rowLen.mpr h)
    omega

/-- **Combined boundary-path partition (Figure )**: for any `μ : YoungDiagram`
with `μ.colLen 0 ≤ n` and any row `i`, the hook lengths of row `i` together with the step
counts `rowSteps μ i j` ($i < j < n$) partition `{1, ..., μ.betaNumber n i}`. -/
theorem hookLength_image_union_rowSteps_image_eq_Icc {μ : YoungDiagram} {n i : ℕ}
    (hμ : μ.colLen 0 ≤ n) :
    ((Finset.range (μ.rowLen i)).image fun c ↦ μ.hookLength (i, c)) ∪
        ((Finset.Ico (i + 1) n).image fun j ↦ rowSteps μ i j) =
      Finset.Icc 1 (μ.betaNumber n i) := by
  have hpart := YoungDiagram.image_betaNumber_sub_hookLength_union_image_betaNumber hμ (i := i)
  ext m
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico, Finset.mem_Icc]
  constructor
  · rintro (⟨c, hc, rfl⟩ | ⟨j, ⟨hij, hjn⟩, rfl⟩)
    · have hcol : μ.colLen c ≤ n := (μ.colLen_anti 0 c (Nat.zero_le c)).trans hμ
      have hsum := YoungDiagram.hookLength_add_eq_betaNumber hcol hc
      exact ⟨μ.hookLength_pos (i, c), by omega⟩
    · rw [rowSteps_eq_betaNumber_sub hij hjn]
      have hj_lt := μ.betaNumber_lt_betaNumber hij hjn
      omega
  · intro hm
    set L := μ.betaNumber n i
    have hL : L - m ∈ Finset.range L := Finset.mem_range.mpr (by omega)
    rw [← hpart] at hL
    rcases Finset.mem_union.mp hL with hL₁ | hL₂
    · left
      obtain ⟨c, hc, hcm⟩ := Finset.mem_image.mp hL₁
      rw [Finset.mem_range] at hc
      have hcol : μ.colLen c ≤ n := (μ.colLen_anti 0 c (Nat.zero_le c)).trans hμ
      have hle := YoungDiagram.hookLength_le_betaNumber hcol hc
      refine ⟨c, hc, ?_⟩
      change L - μ.hookLength (i, c) = L - m at hcm
      omega
    · right
      obtain ⟨j, hj, hjm⟩ := Finset.mem_image.mp hL₂
      obtain ⟨hij, hjn⟩ := Finset.mem_Ico.mp hj
      refine ⟨j, ⟨hij, hjn⟩, ?_⟩
      rw [rowSteps_eq_betaNumber_sub hij hjn]
      have hj_lt := μ.betaNumber_lt_betaNumber hij hjn
      change μ.betaNumber n j = L - m at hjm
      omega

/-- For fixed `i < n`, `c ↦ n + c - i` is injective on `Finset.range (μ.rowLen i)`. -/
theorem injOn_shiftedContent_row (μ : YoungDiagram) {n i : ℕ} (hi : i < n) :
    Set.InjOn (fun c ↦ n + c - i) (Finset.range (μ.rowLen i)) := by
  intro a _ b _ hab
  dsimp only at hab
  omega

/-- For fixed `i < n`, `j ↦ j - i` is injective on `Finset.Ico (i + 1) n`. -/
theorem injOn_rowDiff (n i : ℕ) :
    Set.InjOn (fun j ↦ j - i) (Finset.Ico (i + 1) n) := by
  intro j₁ hj₁ j₂ hj₂ hab
  simp only [Finset.coe_Ico, Set.mem_Ico] at hj₁ hj₂
  dsimp only at hab
  omega

/-- For fixed `i < n`, the shifted contents `{n + c - i | c < μ.rowLen i}` and the row index
differences `{j - i | i < j < n}` are disjoint. -/
theorem disjoint_shiftedContent_image_rowDiff_image (μ : YoungDiagram) {n i : ℕ} :
    Disjoint ((Finset.range (μ.rowLen i)).image fun c ↦ n + c - i)
      ((Finset.Ico (i + 1) n).image fun j ↦ j - i) := by
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hm₁
  obtain ⟨j, hj, hjm⟩ := Finset.mem_image.mp hm₂
  obtain ⟨hij, hjn⟩ := Finset.mem_Ico.mp hj
  omega

/-- **Shifted-content and index-difference partition**: for any row `i < n`,
`{n + c - i | c < μ.rowLen i} ⊔ {j - i | i < j < n} = Finset.Icc 1 (μ.betaNumber n i)`. -/
theorem shiftedContent_image_union_rowDiff_image_eq_Icc (μ : YoungDiagram) {n i : ℕ} (hi : i < n) :
    ((Finset.range (μ.rowLen i)).image fun c ↦ n + c - i) ∪
        ((Finset.Ico (i + 1) n).image fun j ↦ j - i) =
      Finset.Icc 1 (μ.betaNumber n i) := by
  ext m
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico, Finset.mem_Icc,
    YoungDiagram.betaNumber_def]
  constructor
  · rintro (⟨c, hc, rfl⟩ | ⟨j, ⟨hij, hjn⟩, rfl⟩) <;> omega
  · intro hm
    rcases Nat.lt_or_ge m (n - i) with hlt | hge
    · right
      exact ⟨i + m, ⟨by omega, by omega⟩, by omega⟩
    · left
      exact ⟨m - (n - i), by omega, by omega⟩

private theorem prod_Icc_one_id (k : ℕ) : ∏ m ∈ Finset.Icc 1 k, m = k ! := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), ih, Nat.factorial_succ, mul_comm]

/-- General commutative-monoid product identity along row `i` for hook lengths and row steps. -/
theorem prod_hookLength_row_mul_prod_rowSteps {M : Type*} [CommMonoid M] {μ : YoungDiagram}
    {n i : ℕ} (hμ : μ.colLen 0 ≤ n) (f : ℕ → M) :
    (∏ c ∈ Finset.range (μ.rowLen i), f (μ.hookLength (i, c))) *
        (∏ j ∈ Finset.Ico (i + 1) n, f (rowSteps μ i j)) =
      ∏ k ∈ Finset.Icc 1 (μ.betaNumber n i), f k := by
  rw [← Finset.prod_image (injOn_hookLength_row μ i),
    ← Finset.prod_image (injOn_rowSteps μ n i),
    ← Finset.prod_union disjoint_hookLength_image_rowSteps_image,
    hookLength_image_union_rowSteps_image_eq_Icc hμ]

/-- General commutative-monoid product identity along row `i` for shifted contents and index
differences. -/
theorem prod_shiftedContent_row_mul_prod_rowDiff {M : Type*} [CommMonoid M] (μ : YoungDiagram)
    {n i : ℕ} (hi : i < n) (f : ℕ → M) :
    (∏ c ∈ Finset.range (μ.rowLen i), f (n + c - i)) *
        (∏ j ∈ Finset.Ico (i + 1) n, f (j - i)) =
      ∏ k ∈ Finset.Icc 1 (μ.betaNumber n i), f k := by
  rw [← Finset.prod_image (injOn_shiftedContent_row μ hi),
    ← Finset.prod_image (injOn_rowDiff n i),
    ← Finset.prod_union (disjoint_shiftedContent_image_rowDiff_image μ),
    shiftedContent_image_union_rowDiff_image_eq_Icc μ hi]

/-- Row-wise factorial property (eq. ): in row `i`, the hook
lengths times the row steps multiply to `(μ.betaNumber n i)!`. -/
theorem row_hookLength_mul_rowSteps_eq_factorial {μ : YoungDiagram} {n i : ℕ}
    (hμ : μ.colLen 0 ≤ n) :
    (∏ c ∈ Finset.range (μ.rowLen i), μ.hookLength (i, c)) *
        (∏ j ∈ Finset.Ico (i + 1) n, rowSteps μ i j) =
      (μ.betaNumber n i)! := by
  simpa [prod_Icc_one_id] using prod_hookLength_row_mul_prod_rowSteps hμ (i := i) (id : ℕ → ℕ)

/-- Row-wise factorial property (eq. ): in row `i < n`, the shifted
contents times the index differences `j - i` multiply to `(μ.betaNumber n i)!`. -/
theorem row_shiftedContent_mul_rowDiff_eq_factorial (μ : YoungDiagram) {n i : ℕ} (hi : i < n) :
    (∏ c ∈ Finset.range (μ.rowLen i), (n + c - i)) *
        (∏ j ∈ Finset.Ico (i + 1) n, (j - i)) =
      (μ.betaNumber n i)! := by
  simpa [prod_Icc_one_id] using prod_shiftedContent_row_mul_prod_rowDiff μ hi (id : ℕ → ℕ)

/-- **Theorem (Integer version, cross-multiplied `ℕ` form)** (, eq. (C)):
for any `μ : YoungDiagram` with `μ.colLen 0 ≤ n`,
`∏ b ∈ μ.cells, (n + b.2 - b.1) * ∏_{i < j < n} (j - i) =
 ∏ b ∈ μ.cells, μ.hookLength b * ∏_{i < j < n} (μ.rowLen i - μ.rowLen j + (j - i))`. -/
theorem integerVersion_cross_mul {μ : YoungDiagram} {n : ℕ} (hμ : μ.colLen 0 ≤ n) :
    (∏ b ∈ μ.cells, (n + b.2 - b.1)) *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, (j - i)) =
      (∏ b ∈ μ.cells, μ.hookLength b) *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
          (μ.rowLen i - μ.rowLen j + (j - i))) := by
  rw [YoungDiagram.prod_cells_eq_prod_range μ hμ (fun b ↦ n + b.2 - b.1),
    YoungDiagram.prod_cells_eq_prod_range μ hμ μ.hookLength,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi' : i < n := Finset.mem_range.mp hi
  rw [row_shiftedContent_mul_rowDiff_eq_factorial μ hi',
    ← row_hookLength_mul_rowSteps_eq_factorial hμ]
  rfl

/-- **Theorem (Integer version, cross-multiplied `ℤ` content form)**:
casts `integerVersion_cross_mul` to `ℤ` using `YoungDiagram.cellContent b` explicitly. -/
theorem integerVersion_cross_mul_int {μ : YoungDiagram} {n : ℕ} (hμ : μ.colLen 0 ≤ n) :
    (∏ b ∈ μ.cells, ((n : ℤ) + YoungDiagram.cellContent b)) *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, ((j : ℤ) - i)) =
      (∏ b ∈ μ.cells, (μ.hookLength b : ℤ)) *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
          ((μ.rowLen i : ℤ) - μ.rowLen j + j - i)) := by
  have hcast := congrArg (Nat.cast : ℕ → ℤ) (integerVersion_cross_mul hμ)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod, Nat.cast_prod, Nat.cast_prod]
    at hcast
  have hL1 : ∏ b ∈ μ.cells, ((n + b.2 - b.1 : ℕ) : ℤ) =
      ∏ b ∈ μ.cells, ((n : ℤ) + YoungDiagram.cellContent b) :=
    Finset.prod_congr rfl fun b hb ↦
      (int_add_cellContent_eq hμ ((YoungDiagram.mem_cells _).mp hb)).1.symm
  have hL2 : ∏ i ∈ Finset.range n, ((∏ j ∈ Finset.Ico (i + 1) n, (j - i) : ℕ) : ℤ) =
      ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, ((j : ℤ) - i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    exact Nat.cast_sub (by have := Finset.mem_Ico.mp hj; omega)
  have hR2 : ∏ i ∈ Finset.range n,
        ((∏ j ∈ Finset.Ico (i + 1) n, (μ.rowLen i - μ.rowLen j + (j - i)) : ℕ) : ℤ) =
      ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        ((μ.rowLen i : ℤ) - μ.rowLen j + j - i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    obtain ⟨hij, _⟩ := Finset.mem_Ico.mp hj
    have hanti : μ.rowLen j ≤ μ.rowLen i := μ.rowLen_anti i j (by omega)
    rw [Nat.cast_add, Nat.cast_sub hanti, Nat.cast_sub (by omega : i ≤ j)]
    ring
  rw [hL1, hL2, hR2] at hcast
  exact hcast

/-- **Theorem (Integer version)** (, eq. (A)): over any characteristic-zero field
`K`, for every Young diagram `μ` and row bound `n ≥ μ.colLen 0`,
$\prod_{b \in \mu} \frac{n + c(b)}{h_\mu(b)} =
\prod_{0 \le i < j < n} \frac{\mu_i - \mu_j + j - i}{j - i}$. -/
theorem integerVersion {K : Type*} [Field K] [CharZero K] {μ : YoungDiagram} {n : ℕ}
    (hμ : μ.colLen 0 ≤ n) :
    ∏ b ∈ μ.cells, (((n : K) + YoungDiagram.cellContent b) / (μ.hookLength b : K)) =
      ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        (((μ.rowLen i : K) - μ.rowLen j + j - i) / ((j : K) - i)) := by
  have hhook_ne : (∏ b ∈ μ.cells, (μ.hookLength b : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ ↦ Nat.cast_ne_zero.mpr (μ.hookLength_pos b).ne'
  have hdiff_ne : (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, ((j : K) - i)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    obtain ⟨hij, _⟩ := Finset.mem_Ico.mp hj
    rw [sub_ne_zero]
    exact_mod_cast (by omega : j ≠ i)
  have hcast := congrArg (Int.cast : ℤ → K) (integerVersion_cross_mul_int hμ)
  push_cast at hcast
  rw [Finset.prod_div_distrib]
  have hRprod : ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        (((μ.rowLen i : K) - μ.rowLen j + j - i) / ((j : K) - i)) =
      (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
          ((μ.rowLen i : K) - μ.rowLen j + j - i)) /
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n, ((j : K) - i)) := by
    simp only [Finset.prod_div_distrib]
  rw [hRprod, div_eq_div_iff hhook_ne hdiff_ne]
  linear_combination hcast

/-- Concrete verification of Equations  (B) and  (C) on
$\lambda = (5, 4, 4, 3, 2)$ and $n = 5$: the `5` row products equal `[9!, 7!, 6!, 4!, 2!]`, and
both sides of the integer version evaluate over `ℚ` to `175`. -/
theorem integerVersion_fiveFourFourThreeTwo_witness :
    (∀ i : Fin 5,
      (∏ c ∈ Finset.range (lambda54432.rowLen i), lambda54432.hookLength (i, c)) *
          (∏ j ∈ Finset.Ico ((i : ℕ) + 1) 5, rowSteps lambda54432 i j) =
        (![9, 7, 6, 4, 2] i)!) ∧
      ∏ b ∈ lambda54432.cells,
        (((5 : ℚ) + YoungDiagram.cellContent b) / (lambda54432.hookLength b : ℚ)) = 175 ∧
      ∏ i ∈ Finset.range 5, ∏ j ∈ Finset.Ico (i + 1) 5,
        (((lambda54432.rowLen i : ℚ) - lambda54432.rowLen j + j - i) / ((j : ℚ) - i)) = 175 := by
  have hcol0 : lambda54432.colLen 0 ≤ 5 := lambda54432_witness.2.2.2.2.2.2.1.le
  have hbeta : ∀ i : Fin 5, lambda54432.betaNumber 5 i = ![9, 7, 6, 4, 2] i := by
    intro i
    rw [YoungDiagram.betaNumber_def, rowLen_lambda54432 i]
    fin_cases i <;> decide
  have hrows : ∀ i : Fin 5,
      (∏ c ∈ Finset.range (lambda54432.rowLen i), lambda54432.hookLength (i, c)) *
          (∏ j ∈ Finset.Ico ((i : ℕ) + 1) 5, rowSteps lambda54432 i j) =
        (![9, 7, 6, 4, 2] i)! := by
    intro i
    rw [row_hookLength_mul_rowSteps_eq_factorial hcol0, hbeta i]
  have hrhs : ∏ i ∈ Finset.range 5, ∏ j ∈ Finset.Ico (i + 1) 5,
      (((lambda54432.rowLen i : ℚ) - lambda54432.rowLen j + j - i) / ((j : ℚ) - i)) = 175 := by
    rw [← Fin.prod_univ_eq_prod_range _ 5, Fin.prod_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd]
    norm_num [Finset.prod_Ico_succ_top,
      show lambda54432.rowLen 0 = 5 from rowLen_lambda54432 0,
      show lambda54432.rowLen 1 = 4 from rowLen_lambda54432 1,
      show lambda54432.rowLen 2 = 4 from rowLen_lambda54432 2,
      show lambda54432.rowLen 3 = 3 from rowLen_lambda54432 3,
      show lambda54432.rowLen 4 = 2 from rowLen_lambda54432 4]
  exact ⟨hrows, (integerVersion hcol0).trans hrhs, hrhs⟩

end Papers.arxiv_2203_00223
