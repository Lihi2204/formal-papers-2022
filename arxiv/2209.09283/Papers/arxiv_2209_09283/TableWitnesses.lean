module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malik Amir, Yang-Hui He, Kyu-Hwan Lee,
   Thomas Oliver, Eldar Sultanow, "Machine Learning Class Numbers of Real Quadratic Fields",
   arXiv:2209.09283v1 (v1), https://arxiv.org/abs/2209.09283, DOI:
   https://doi.org/10.1142/S2810939223500016. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09283.TableWitnesses3

/-!
# Concrete class-number, ramification, and Dedekind zeta witnesses

This module certifies all concrete real quadratic field witnesses needed for Section 2.2
(`d = 2, 7, 14, 229`), Section 3.1 (`\label{tab:g123}`, `h_d ∈ {1, 2, 3}`), Section 3.2
(`\eqref{anrangerefined}`, `d = 73` at `n = 6`), and Section 3.4 (`\label{tab:collision}`) of
*Machine learning class numbers of real quadratic fields* (`arXiv:2209.09283v1`), under standard
Lean axioms. Class-number-`3` witnesses and `d = 229` are re-exported via `TableWitnesses3`.

## Main declarations

* `Papers.«arxiv-2209.09283».table1H1Entries`, `Papers.«arxiv-2209.09283».table1_h1_witnesses`:
  all eighteen `h_d = 1` entries (with `d = 2` at `(0, 0, 2)` and `d = 19` at `(2, 2, 0)`).
* `Papers.«arxiv-2209.09283».table1H2Entries`, `Papers.«arxiv-2209.09283».table1_h2_witnesses`,
  `Papers.«arxiv-2209.09283».table1_h2_cell_110`:
  all twenty-seven `h_d = 2` entries together with `d = 110` at `(0, 1, 0)`.
* `Papers.«arxiv-2209.09283».ramifiedPrimes_quadField_7`,
  `Papers.«arxiv-2209.09283».ncard_ramifiedPrimes_quadField_7`,
  `Papers.«arxiv-2209.09283».zetaCoeffQuad_14_7`,
  `Papers.«arxiv-2209.09283».zetaCoeffQuad_73_6`,
  `Papers.«arxiv-2209.09283».zetaCoeffQuad_73_6_gt_cardFactors_add_one`:
  Section 2.2 and Section 3.2 witnesses.
* `Papers.«arxiv-2209.09283».table3Entries`, `Papers.«arxiv-2209.09283».table3_witnesses`:
  all seven sample matrix rows `(d, h_d, (a_1, a_2, a_3, a_4, a_5, a_7))`.

## Source correspondence

* `MLCN.tex` (`arXiv:2209.09283v1`), Section 2.2 (lines 308, 323,
  334, 355), Section 3.1 (`\label{tab:g123}`, lines 439–450), Section 3.2
  (`\eqref{anrangerefined}`, line 483), and Section 3.4 (`\label{tab:collision}`, lines 587–603).

## Formalization notes

* In `\label{tab:g123}` (`MLCN.tex` lines 441, 444, `arXiv:2209.09283v1`), the `h_d = 1` cell
  `(0, 0, 2)` lists `19` (`(a_3, a_5, a_7) = (2, 2, 0)`), whereas the smallest `h_d = 1` radicand
  realizing `(0, 0, 2)` is `d = 2`; and the `h_d = 2` cell `(0, 1, 0)` lists minimal-discriminant
  `185` (`D = 185`), whereas `d = 110` (`D = 440`) is smaller by radicand
  (`README.md#formalization-notes`).
-/

public section

open NumberField

namespace Papers.arxiv_2209_09283

private abbrev Table1CellProp (d h : ℕ) (v : ℤ × ℤ × ℤ) : Prop :=
  Squarefree (d : ℤ) ∧ classNumberQuad d = h ∧
    (zetaCoeffQuad d 3, zetaCoeffQuad d 5, zetaCoeffQuad d 7) = v

private abbrev QuadWitProp (d h : ℕ) : Prop := Squarefree (d : ℤ) ∧ classNumberQuad d = h

/-! ### Class-number-1 witnesses (`h_d = 1`) -/
private lemma cell_17 : Table1CellProp 17 1 (0, 0, 0) := table1Cell_of_check 17 [17] 1 (0, 0,
    0) ⟨4, [(1, [(2, 2)]), (3, [(2, 1)])], [[⟨1, 3, -2⟩, ⟨-2, 1, 2⟩, ⟨2, 3, -1⟩, ⟨-1, 3, 2⟩,
    ⟨2, 1, -2⟩, ⟨-2, 3, 1⟩]]⟩ (by decide)
/-- `17` is square-free in `ℤ`. -/
theorem squarefree_17 : Squarefree (17 : ℤ) := cell_17.1
/-- The real quadratic field `ℚ(√17)` has class number `1`. -/
theorem classNumberQuad_17 : classNumberQuad 17 = 1 := cell_17.2.1
private lemma cell_77 : Table1CellProp 77 1 (0, 0, 1) := table1Cell_of_check 77 [7, 11] 1 (0,
    0, 1) ⟨8, [(1, [(19, 1)]), (3, [(17, 1)]), (5, [(13, 1)]), (7, [(7, 1)])], [[⟨1, 7, -7⟩,
    ⟨-7, 7, 1⟩], [⟨-1, 7, 7⟩, ⟨7, 7, -1⟩]]⟩ (by decide)
/-- `77` is square-free in `ℤ`. -/
theorem squarefree_77 : Squarefree (77 : ℤ) := cell_77.1
/-- The real quadratic field `ℚ(√77)` has class number `1`. -/
theorem classNumberQuad_77 : classNumberQuad 77 = 1 := cell_77.2.1
private lemma cell_2 : Table1CellProp 2 1 (0, 0, 2) := table1Cell_of_check 2 [2] 1 (0, 0, 2)
    ⟨2, [(2, [])], [[⟨1, 2, -1⟩, ⟨-1, 2, 1⟩]]⟩ (by decide)
/-- `2` is square-free in `ℤ`. -/
theorem squarefree_2 : Squarefree (2 : ℤ) := cell_2.1
/-- The real quadratic field `ℚ(√2)` has class number `1`. -/
theorem classNumberQuad_2 : classNumberQuad 2 = 1 := cell_2.2.1
private lemma cell_5 : Table1CellProp 5 1 (0, 1, 0) := table1Cell_of_check 5 [5] 1 (0, 1, 0)
    ⟨2, [(1, [])], [[⟨1, 1, -1⟩, ⟨-1, 1, 1⟩]]⟩ (by decide)
/-- `5` is square-free in `ℤ`. -/
theorem squarefree_5 : Squarefree (5 : ℤ) := cell_5.1
/-- The real quadratic field `ℚ(√5)` has class number `1`. -/
theorem classNumberQuad_5 : classNumberQuad 5 = 1 := cell_5.2.1
private lemma cell_41 : Table1CellProp 41 1 (0, 2, 0) := table1Cell_of_check 41 [41] 1 (0, 2,
    0) ⟨6, [(1, [(2, 1), (5, 1)]), (3, [(2, 3)]), (5, [(2, 2)])], [[⟨1, 5, -4⟩, ⟨-4, 3, 2⟩,
    ⟨2, 5, -2⟩, ⟨-2, 3, 4⟩, ⟨4, 5, -1⟩, ⟨-1, 5, 4⟩, ⟨4, 3, -2⟩, ⟨-2, 5, 2⟩, ⟨2, 3, -4⟩, ⟨-4,
    5, 1⟩]]⟩ (by decide)
/-- `41` is square-free in `ℤ`. -/
theorem squarefree_41 : Squarefree (41 : ℤ) := cell_41.1
/-- The real quadratic field `ℚ(√41)` has class number `1`. -/
theorem classNumberQuad_41 : classNumberQuad 41 = 1 := cell_41.2.1
private lemma cell_14 : Table1CellProp 14 1 (0, 2, 1) := table1Cell_of_check 14 [2, 7] 1 (0,
    2, 1) ⟨7, [(2, [(13, 1)]), (4, [(2, 1), (5, 1)]), (6, [(5, 1)])], [[⟨1, 6, -5⟩, ⟨-5, 4,
    2⟩, ⟨2, 4, -5⟩, ⟨-5, 6, 1⟩], [⟨-2, 4, 5⟩, ⟨5, 6, -1⟩, ⟨-1, 6, 5⟩, ⟨5, 4, -2⟩]]⟩ (by
    decide)
/-- `14` is square-free in `ℤ`. -/
theorem squarefree_14 : Squarefree (14 : ℤ) := cell_14.1
/-- The real quadratic field `ℚ(√14)` has class number `1`. -/
theorem classNumberQuad_14 : classNumberQuad 14 = 1 := cell_14.2.1
private lemma cell_11 : Table1CellProp 11 1 (0, 2, 2) := table1Cell_of_check 11 [11] 1 (0, 2,
    2) ⟨6, [(2, [(2, 1), (5, 1)]), (4, [(7, 1)]), (6, [(2, 1)])], [[⟨1, 6, -2⟩, ⟨-2, 6, 1⟩],
    [⟨-1, 6, 2⟩, ⟨2, 6, -1⟩]]⟩ (by decide)
/-- `11` is square-free in `ℤ`. -/
theorem squarefree_11 : Squarefree (11 : ℤ) := cell_11.1
/-- The real quadratic field `ℚ(√11)` has class number `1`. -/
theorem classNumberQuad_11 : classNumberQuad 11 = 1 := cell_11.2.1
private lemma cell_3 : Table1CellProp 3 1 (1, 0, 0) := table1Cell_of_check 3 [3] 1 (1, 0, 0)
    ⟨3, [(2, [(2, 1)])], [[⟨1, 2, -2⟩, ⟨-2, 2, 1⟩], [⟨-1, 2, 2⟩, ⟨2, 2, -1⟩]]⟩ (by decide)
/-- `3` is square-free in `ℤ`. -/
theorem squarefree_3 : Squarefree (3 : ℤ) := cell_3.1
/-- The real quadratic field `ℚ(√3)` has class number `1`. -/
theorem classNumberQuad_3 : classNumberQuad 3 = 1 := cell_3.2.1
private lemma cell_57 : Table1CellProp 57 1 (1, 0, 2) := table1Cell_of_check 57 [3, 19] 1 (1,
    0, 2) ⟨7, [(1, [(2, 1), (7, 1)]), (3, [(2, 2), (3, 1)]), (5, [(2, 3)]), (7, [(2, 1)])],
    [[⟨1, 7, -2⟩, ⟨-2, 5, 4⟩, ⟨4, 3, -3⟩, ⟨-3, 3, 4⟩, ⟨4, 5, -2⟩, ⟨-2, 7, 1⟩], [⟨-4, 3, 3⟩,
    ⟨3, 3, -4⟩, ⟨-4, 5, 2⟩, ⟨2, 7, -1⟩, ⟨-1, 7, 2⟩, ⟨2, 5, -4⟩]]⟩ (by decide)
/-- `57` is square-free in `ℤ`. -/
theorem squarefree_57 : Squarefree (57 : ℤ) := cell_57.1
/-- The real quadratic field `ℚ(√57)` has class number `1`. -/
theorem classNumberQuad_57 : classNumberQuad 57 = 1 := cell_57.2.1
private lemma cell_6 : Table1CellProp 6 1 (1, 2, 0) := table1Cell_of_check 6 [2, 3] 1 (1, 2,
    0) ⟨4, [(2, [(5, 1)]), (4, [(2, 1)])], [[⟨1, 4, -2⟩, ⟨-2, 4, 1⟩], [⟨-1, 4, 2⟩, ⟨2, 4,
    -1⟩]]⟩ (by decide)
/-- `6` is square-free in `ℤ`. -/
theorem squarefree_6 : Squarefree (6 : ℤ) := cell_6.1
/-- The real quadratic field `ℚ(√6)` has class number `1`. -/
theorem classNumberQuad_6 : classNumberQuad 6 = 1 := cell_6.2.1
private lemma cell_21 : Table1CellProp 21 1 (1, 2, 1) := table1Cell_of_check 21 [3, 7] 1 (1,
    2, 1) ⟨4, [(1, [(5, 1)]), (3, [(3, 1)])], [[⟨1, 3, -3⟩, ⟨-3, 3, 1⟩], [⟨-1, 3, 3⟩, ⟨3, 3,
    -1⟩]]⟩ (by decide)
/-- `21` is square-free in `ℤ`. -/
theorem squarefree_21 : Squarefree (21 : ℤ) := cell_21.1
/-- The real quadratic field `ℚ(√21)` has class number `1`. -/
theorem classNumberQuad_21 : classNumberQuad 21 = 1 := cell_21.2.1
private lemma cell_141 : Table1CellProp 141 1 (1, 2, 2) := table1Cell_of_check 141 [3, 47] 1
    (1, 2, 2) ⟨11, [(1, [(5, 1), (7, 1)]), (3, [(3, 1), (11, 1)]), (5, [(29, 1)]), (7, [(23,
    1)]), (9, [(3, 1), (5, 1)]), (11, [(5, 1)])], [[⟨1, 11, -5⟩, ⟨-5, 9, 3⟩, ⟨3, 9, -5⟩, ⟨-5,
    11, 1⟩], [⟨-3, 9, 5⟩, ⟨5, 11, -1⟩, ⟨-1, 11, 5⟩, ⟨5, 9, -3⟩]]⟩ (by decide)
/-- `141` is square-free in `ℤ`. -/
theorem squarefree_141 : Squarefree (141 : ℤ) := cell_141.1
/-- The real quadratic field `ℚ(√141)` has class number `1`. -/
theorem classNumberQuad_141 : classNumberQuad 141 = 1 := cell_141.2.1
private lemma cell_13 : Table1CellProp 13 1 (2, 0, 0) := table1Cell_of_check 13 [13] 1 (2, 0,
    0) ⟨3, [(1, [(3, 1)]), (3, [])], [[⟨1, 3, -1⟩, ⟨-1, 3, 1⟩]]⟩ (by decide)
/-- `13` is square-free in `ℤ`. -/
theorem squarefree_13 : Squarefree (13 : ℤ) := cell_13.1
/-- The real quadratic field `ℚ(√13)` has class number `1`. -/
theorem classNumberQuad_13 : classNumberQuad 13 = 1 := cell_13.2.1
private lemma cell_7 : Table1CellProp 7 1 (2, 0, 1) := table1Cell_of_check 7 [7] 1 (2, 0, 1)
    ⟨5, [(2, [(2, 1), (3, 1)]), (4, [(3, 1)])], [[⟨1, 4, -3⟩, ⟨-3, 2, 2⟩, ⟨2, 2, -3⟩, ⟨-3, 4,
    1⟩], [⟨-2, 2, 3⟩, ⟨3, 4, -1⟩, ⟨-1, 4, 3⟩, ⟨3, 2, -2⟩]]⟩ (by decide)
/-- `7` is square-free in `ℤ`. -/
theorem squarefree_7 : Squarefree (7 : ℤ) := cell_7.1
/-- The real quadratic field `ℚ(√7)` has class number `1`. -/
theorem classNumberQuad_7 : classNumberQuad 7 = 1 := cell_7.2.1
private lemma cell_22 : Table1CellProp 22 1 (2, 0, 2) := table1Cell_of_check 22 [2, 11] 1 (2,
    0, 2) ⟨9, [(2, [(3, 1), (7, 1)]), (4, [(2, 1), (3, 2)]), (6, [(13, 1)]), (8, [(2, 1), (3,
    1)])], [[⟨1, 8, -6⟩, ⟨-6, 4, 3⟩, ⟨3, 8, -2⟩, ⟨-2, 8, 3⟩, ⟨3, 4, -6⟩, ⟨-6, 8, 1⟩], [⟨-3, 4,
    6⟩, ⟨6, 8, -1⟩, ⟨-1, 8, 6⟩, ⟨6, 4, -3⟩, ⟨-3, 8, 2⟩, ⟨2, 8, -3⟩]]⟩ (by decide)
/-- `22` is square-free in `ℤ`. -/
theorem squarefree_22 : Squarefree (22 : ℤ) := cell_22.1
/-- The real quadratic field `ℚ(√22)` has class number `1`. -/
theorem classNumberQuad_22 : classNumberQuad 22 = 1 := cell_22.2.1
private lemma cell_19 : Table1CellProp 19 1 (2, 2, 0) := table1Cell_of_check 19 [19] 1 (2, 2,
    0) ⟨8, [(2, [(2, 1), (3, 2)]), (4, [(3, 1), (5, 1)]), (6, [(2, 1), (5, 1)]), (8, [(3,
    1)])], [[⟨1, 8, -3⟩, ⟨-3, 4, 5⟩, ⟨5, 6, -2⟩, ⟨-2, 6, 5⟩, ⟨5, 4, -3⟩, ⟨-3, 8, 1⟩], [⟨-5, 4,
    3⟩, ⟨3, 8, -1⟩, ⟨-1, 8, 3⟩, ⟨3, 4, -5⟩, ⟨-5, 6, 2⟩, ⟨2, 6, -5⟩]]⟩ (by decide)
/-- `19` is square-free in `ℤ`. -/
theorem squarefree_19 : Squarefree (19 : ℤ) := cell_19.1
/-- The real quadratic field `ℚ(√19)` has class number `1`. -/
theorem classNumberQuad_19 : classNumberQuad 19 = 1 := cell_19.2.1
private lemma cell_301 : Table1CellProp 301 1 (2, 2, 1) := table1Cell_of_check 301 [7, 43] 1
    (2, 2, 1) ⟨17, [(1, [(3, 1), (5, 2)]), (3, [(73, 1)]), (5, [(3, 1), (23, 1)]), (7, [(3,
    2), (7, 1)]), (9, [(5, 1), (11, 1)]), (11, [(3, 2), (5, 1)]), (13, [(3, 1), (11, 1)]),
    (15, [(19, 1)]), (17, [(3, 1)])], [[⟨1, 17, -3⟩, ⟨-3, 13, 11⟩, ⟨11, 9, -5⟩, ⟨-5, 11, 9⟩,
    ⟨9, 7, -7⟩, ⟨-7, 7, 9⟩, ⟨9, 11, -5⟩, ⟨-5, 9, 11⟩, ⟨11, 13, -3⟩, ⟨-3, 17, 1⟩], [⟨-11, 9,
    5⟩, ⟨5, 11, -9⟩, ⟨-9, 7, 7⟩, ⟨7, 7, -9⟩, ⟨-9, 11, 5⟩, ⟨5, 9, -11⟩, ⟨-11, 13, 3⟩, ⟨3, 17,
    -1⟩, ⟨-1, 17, 3⟩, ⟨3, 13, -11⟩]]⟩ (by decide)
/-- `301` is square-free in `ℤ`. -/
theorem squarefree_301 : Squarefree (301 : ℤ) := cell_301.1
/-- The real quadratic field `ℚ(√301)` has class number `1`. -/
theorem classNumberQuad_301 : classNumberQuad 301 = 1 := cell_301.2.1
private lemma cell_46 : Table1CellProp 46 1 (2, 2, 2) := table1Cell_of_check 46 [2, 23] 1 (2,
    2, 2) ⟨13, [(2, [(3, 2), (5, 1)]), (4, [(2, 1), (3, 1), (7, 1)]), (6, [(37, 1)]), (8, [(2,
    1), (3, 1), (5, 1)]), (10, [(3, 1), (7, 1)]), (12, [(2, 1), (5, 1)])], [[⟨1, 12, -10⟩,
    ⟨-10, 8, 3⟩, ⟨3, 10, -7⟩, ⟨-7, 4, 6⟩, ⟨6, 8, -5⟩, ⟨-5, 12, 2⟩, ⟨2, 12, -5⟩, ⟨-5, 8, 6⟩,
    ⟨6, 4, -7⟩, ⟨-7, 10, 3⟩, ⟨3, 8, -10⟩, ⟨-10, 12, 1⟩], [⟨-6, 4, 7⟩, ⟨7, 10, -3⟩, ⟨-3, 8,
    10⟩, ⟨10, 12, -1⟩, ⟨-1, 12, 10⟩, ⟨10, 8, -3⟩, ⟨-3, 10, 7⟩, ⟨7, 4, -6⟩, ⟨-6, 8, 5⟩, ⟨5, 12,
    -2⟩, ⟨-2, 12, 5⟩, ⟨5, 8, -6⟩]]⟩ (by decide)
/-- `46` is square-free in `ℤ`. -/
theorem squarefree_46 : Squarefree (46 : ℤ) := cell_46.1
/-- The real quadratic field `ℚ(√46)` has class number `1`. -/
theorem classNumberQuad_46 : classNumberQuad 46 = 1 := cell_46.2.1

/-- The eighteen `(d, (a_3, a_5, a_7))` witnesses for `h_d = 1` (with `d = 2` at `(0, 0, 2)` and
`d = 19` at `(2, 2, 0)`). -/
def table1H1Entries : List (ℕ × ℤ × ℤ × ℤ) :=
  [(17, (0, 0, 0)), (77, (0, 0, 1)), (2, (0, 0, 2)), (5, (0, 1, 0)), (41, (0, 2, 0)),
   (14, (0, 2, 1)), (11, (0, 2, 2)), (3, (1, 0, 0)), (57, (1, 0, 2)), (6, (1, 2, 0)),
   (21, (1, 2, 1)), (141, (1, 2, 2)), (13, (2, 0, 0)), (7, (2, 0, 1)), (22, (2, 0, 2)),
   (19, (2, 2, 0)), (301, (2, 2, 1)), (46, (2, 2, 2))]

/-- Unfolding equation for `table1H1Entries`. -/
theorem table1H1Entries_def :
    table1H1Entries =
      [(17, (0, 0, 0)), (77, (0, 0, 1)), (2, (0, 0, 2)), (5, (0, 1, 0)), (41, (0, 2, 0)),
       (14, (0, 2, 1)), (11, (0, 2, 2)), (3, (1, 0, 0)), (57, (1, 0, 2)), (6, (1, 2, 0)),
       (21, (1, 2, 1)), (141, (1, 2, 2)), (13, (2, 0, 0)), (7, (2, 0, 1)), (22, (2, 0, 2)),
       (19, (2, 2, 0)), (301, (2, 2, 1)), (46, (2, 2, 2))] := by rfl

/-- Bundled verification of all eighteen `h_d = 1` entries in `table1H1Entries`. -/
theorem table1_h1_witnesses :
    ∀ e ∈ table1H1Entries,
      Squarefree (e.1 : ℤ) ∧ classNumberQuad e.1 = 1 ∧
        (zetaCoeffQuad e.1 3, zetaCoeffQuad e.1 5, zetaCoeffQuad e.1 7) = e.2 := by
  rintro e he
  simp only [table1H1Entries_def, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cell_17, cell_77, cell_2, cell_5, cell_41, cell_14, cell_11, cell_3, cell_57,
    cell_6, cell_21, cell_141, cell_13, cell_7, cell_22, cell_19, cell_301, cell_46]

/-! ### Class-number-2 witnesses (`h_d = 2`) -/
private lemma cell_122 : Table1CellProp 122 2 (0, 0, 0) := table1Cell_of_check 122 [2, 61] 2
    (0, 0, 0) ⟨22, [(2, [(11, 2)]), (4, [(2, 1), (59, 1)]), (6, [(113, 1)]), (8, [(2, 1), (53,
    1)]), (10, [(97, 1)]), (12, [(2, 1), (43, 1)]), (14, [(73, 1)]), (16, [(2, 1), (29, 1)]),
    (18, [(41, 1)]), (20, [(2, 1), (11, 1)]), (22, [])], [[⟨1, 22, -1⟩, ⟨-1, 22, 1⟩], [⟨-11,
    2, 11⟩, ⟨11, 20, -2⟩, ⟨-2, 20, 11⟩, ⟨11, 2, -11⟩, ⟨-11, 20, 2⟩, ⟨2, 20, -11⟩]]⟩ (by
    decide)
/-- `122` is square-free in `ℤ`. -/
theorem squarefree_122 : Squarefree (122 : ℤ) := cell_122.1
/-- The real quadratic field `ℚ(√122)` has class number `2`. -/
theorem classNumberQuad_122 : classNumberQuad 122 = 2 := cell_122.2.1
private lemma cell_182 : Table1CellProp 182 2 (0, 0, 1) := table1Cell_of_check 182 [2, 7, 13]
    2 (0, 0, 1) ⟨26, [(2, [(181, 1)]), (4, [(2, 1), (89, 1)]), (6, [(173, 1)]), (8, [(2, 1),
    (83, 1)]), (10, [(157, 1)]), (12, [(2, 1), (73, 1)]), (14, [(7, 1), (19, 1)]), (16, [(2,
    1), (59, 1)]), (18, [(101, 1)]), (20, [(2, 1), (41, 1)]), (22, [(61, 1)]), (24, [(2, 1),
    (19, 1)]), (26, [(13, 1)])], [[⟨1, 26, -13⟩, ⟨-13, 26, 1⟩], [⟨-19, 14, 7⟩, ⟨7, 14, -19⟩,
    ⟨-19, 24, 2⟩, ⟨2, 24, -19⟩], [⟨-7, 14, 19⟩, ⟨19, 24, -2⟩, ⟨-2, 24, 19⟩, ⟨19, 14, -7⟩],
    [⟨-1, 26, 13⟩, ⟨13, 26, -1⟩]]⟩ (by decide)
/-- `182` is square-free in `ℤ`. -/
theorem squarefree_182 : Squarefree (182 : ℤ) := cell_182.1
/-- The real quadratic field `ℚ(√182)` has class number `2`. -/
theorem classNumberQuad_182 : classNumberQuad 182 = 2 := cell_182.2.1
private lemma cell_218 : Table1CellProp 218 2 (0, 0, 2) := table1Cell_of_check 218 [2, 109] 2
    (0, 0, 2) ⟨29, [(2, [(7, 1), (31, 1)]), (4, [(2, 1), (107, 1)]), (6, [(11, 1), (19, 1)]),
    (8, [(2, 1), (101, 1)]), (10, [(193, 1)]), (12, [(2, 1), (7, 1), (13, 1)]), (14, [(13,
    2)]), (16, [(2, 1), (7, 1), (11, 1)]), (18, [(137, 1)]), (20, [(2, 1), (59, 1)]), (22,
    [(97, 1)]), (24, [(2, 1), (37, 1)]), (26, [(7, 2)]), (28, [(2, 1), (11, 1)])], [[⟨1, 28,
    -22⟩, ⟨-22, 16, 7⟩, ⟨7, 26, -7⟩, ⟨-7, 16, 22⟩, ⟨22, 28, -1⟩, ⟨-1, 28, 22⟩, ⟨22, 16, -7⟩,
    ⟨-7, 26, 7⟩, ⟨7, 16, -22⟩, ⟨-22, 28, 1⟩], [⟨-14, 12, 13⟩, ⟨13, 14, -13⟩, ⟨-13, 12, 14⟩,
    ⟨14, 16, -11⟩, ⟨-11, 28, 2⟩, ⟨2, 28, -11⟩, ⟨-11, 16, 14⟩, ⟨14, 12, -13⟩, ⟨-13, 14, 13⟩,
    ⟨13, 12, -14⟩, ⟨-14, 16, 11⟩, ⟨11, 28, -2⟩, ⟨-2, 28, 11⟩, ⟨11, 16, -14⟩]]⟩ (by decide)
/-- `218` is square-free in `ℤ`. -/
theorem squarefree_218 : Squarefree (218 : ℤ) := cell_218.1
/-- The real quadratic field `ℚ(√218)` has class number `2`. -/
theorem classNumberQuad_218 : classNumberQuad 218 = 2 := cell_218.2.1
private lemma cell_185 : Table1CellProp 185 2 (0, 1, 0) := table1Cell_of_check 185 [5, 37] 2
    (0, 1, 0) ⟨13, [(1, [(2, 1), (23, 1)]), (3, [(2, 2), (11, 1)]), (5, [(2, 3), (5, 1)]), (7,
    [(2, 1), (17, 1)]), (9, [(2, 1), (13, 1)]), (11, [(2, 4)]), (13, [(2, 2)])], [[⟨1, 13,
    -4⟩, ⟨-4, 11, 4⟩, ⟨4, 13, -1⟩, ⟨-1, 13, 4⟩, ⟨4, 11, -4⟩, ⟨-4, 13, 1⟩], [⟨-8, 5, 5⟩, ⟨5, 5,
    -8⟩, ⟨-8, 11, 2⟩, ⟨2, 13, -2⟩, ⟨-2, 11, 8⟩, ⟨8, 5, -5⟩, ⟨-5, 5, 8⟩, ⟨8, 11, -2⟩, ⟨-2, 13,
    2⟩, ⟨2, 11, -8⟩]]⟩ (by decide)
/-- `185` is square-free in `ℤ`. -/
theorem squarefree_185 : Squarefree (185 : ℤ) := cell_185.1
/-- The real quadratic field `ℚ(√185)` has class number `2`. -/
theorem classNumberQuad_185 : classNumberQuad 185 = 2 := cell_185.2.1
private lemma cell_35 : Table1CellProp 35 2 (0, 1, 1) := table1Cell_of_check 35 [5, 7] 2 (0,
    1, 1) ⟨11, [(2, [(2, 1), (17, 1)]), (4, [(31, 1)]), (6, [(2, 1), (13, 1)]), (8, [(19,
    1)]), (10, [(2, 1), (5, 1)])], [[⟨1, 10, -10⟩, ⟨-10, 10, 1⟩], [⟨-5, 10, 2⟩, ⟨2, 10, -5⟩],
    [⟨-2, 10, 5⟩, ⟨5, 10, -2⟩], [⟨-1, 10, 10⟩, ⟨10, 10, -1⟩]]⟩ (by decide)
/-- `35` is square-free in `ℤ`. -/
theorem squarefree_35 : Squarefree (35 : ℤ) := cell_35.1
/-- The real quadratic field `ℚ(√35)` has class number `2`. -/
theorem classNumberQuad_35 : classNumberQuad 35 = 2 := cell_35.2.1
private lemma cell_65 : Table1CellProp 65 2 (0, 1, 2) := table1Cell_of_check 65 [5, 13] 2 (0,
    1, 2) ⟨8, [(1, [(2, 4)]), (3, [(2, 1), (7, 1)]), (5, [(2, 1), (5, 1)]), (7, [(2, 2)])],
    [[⟨1, 7, -4⟩, ⟨-4, 1, 4⟩, ⟨4, 7, -1⟩, ⟨-1, 7, 4⟩, ⟨4, 1, -4⟩, ⟨-4, 7, 1⟩], [⟨-5, 5, 2⟩,
    ⟨2, 7, -2⟩, ⟨-2, 5, 5⟩, ⟨5, 5, -2⟩, ⟨-2, 7, 2⟩, ⟨2, 5, -5⟩]]⟩ (by decide)
/-- `65` is square-free in `ℤ`. -/
theorem squarefree_65 : Squarefree (65 : ℤ) := cell_65.1
/-- The real quadratic field `ℚ(√65)` has class number `2`. -/
theorem classNumberQuad_65 : classNumberQuad 65 = 2 := cell_65.2.1
private lemma cell_26 : Table1CellProp 26 2 (0, 2, 0) := table1Cell_of_check 26 [2, 13] 2 (0,
    2, 0) ⟨10, [(2, [(5, 2)]), (4, [(2, 1), (11, 1)]), (6, [(17, 1)]), (8, [(2, 1), (5, 1)]),
    (10, [])], [[⟨1, 10, -1⟩, ⟨-1, 10, 1⟩], [⟨-5, 2, 5⟩, ⟨5, 8, -2⟩, ⟨-2, 8, 5⟩, ⟨5, 2, -5⟩,
    ⟨-5, 8, 2⟩, ⟨2, 8, -5⟩]]⟩ (by decide)
/-- `26` is square-free in `ℤ`. -/
theorem squarefree_26 : Squarefree (26 : ℤ) := cell_26.1
/-- The real quadratic field `ℚ(√26)` has class number `2`. -/
theorem classNumberQuad_26 : classNumberQuad 26 = 2 := cell_26.2.1
private lemma cell_119 : Table1CellProp 119 2 (0, 2, 1) := table1Cell_of_check 119 [7, 17] 2
    (0, 2, 1) ⟨21, [(2, [(2, 1), (59, 1)]), (4, [(5, 1), (23, 1)]), (6, [(2, 1), (5, 1), (11,
    1)]), (8, [(103, 1)]), (10, [(2, 1), (47, 1)]), (12, [(83, 1)]), (14, [(2, 1), (5, 1), (7,
    1)]), (16, [(5, 1), (11, 1)]), (18, [(2, 1), (19, 1)]), (20, [(19, 1)])], [[⟨1, 20, -19⟩,
    ⟨-19, 18, 2⟩, ⟨2, 18, -19⟩, ⟨-19, 20, 1⟩], [⟨-14, 14, 5⟩, ⟨5, 16, -11⟩, ⟨-11, 6, 10⟩, ⟨10,
    14, -7⟩, ⟨-7, 14, 10⟩, ⟨10, 6, -11⟩, ⟨-11, 16, 5⟩, ⟨5, 14, -14⟩], [⟨-10, 6, 11⟩, ⟨11, 16,
    -5⟩, ⟨-5, 14, 14⟩, ⟨14, 14, -5⟩, ⟨-5, 16, 11⟩, ⟨11, 6, -10⟩, ⟨-10, 14, 7⟩, ⟨7, 14, -10⟩],
    [⟨-2, 18, 19⟩, ⟨19, 20, -1⟩, ⟨-1, 20, 19⟩, ⟨19, 18, -2⟩]]⟩ (by decide)
/-- `119` is square-free in `ℤ`. -/
theorem squarefree_119 : Squarefree (119 : ℤ) := cell_119.1
/-- The real quadratic field `ℚ(√119)` has class number `2`. -/
theorem classNumberQuad_119 : classNumberQuad 119 = 2 := cell_119.2.1
private lemma cell_74 : Table1CellProp 74 2 (0, 2, 2) := table1Cell_of_check 74 [2, 37] 2 (0,
    2, 2) ⟨17, [(2, [(73, 1)]), (4, [(2, 1), (5, 1), (7, 1)]), (6, [(5, 1), (13, 1)]), (8,
    [(2, 1), (29, 1)]), (10, [(7, 2)]), (12, [(2, 1), (19, 1)]), (14, [(5, 2)]), (16, [(2, 1),
    (5, 1)])], [[⟨1, 16, -10⟩, ⟨-10, 4, 7⟩, ⟨7, 10, -7⟩, ⟨-7, 4, 10⟩, ⟨10, 16, -1⟩, ⟨-1, 16,
    10⟩, ⟨10, 4, -7⟩, ⟨-7, 10, 7⟩, ⟨7, 4, -10⟩, ⟨-10, 16, 1⟩], [⟨-5, 14, 5⟩, ⟨5, 16, -2⟩, ⟨-2,
    16, 5⟩, ⟨5, 14, -5⟩, ⟨-5, 16, 2⟩, ⟨2, 16, -5⟩]]⟩ (by decide)
/-- `74` is square-free in `ℤ`. -/
theorem squarefree_74 : Squarefree (74 : ℤ) := cell_74.1
/-- The real quadratic field `ℚ(√74)` has class number `2`. -/
theorem classNumberQuad_74 : classNumberQuad 74 = 2 := cell_74.2.1
private lemma cell_87 : Table1CellProp 87 2 (1, 0, 0) := table1Cell_of_check 87 [3, 29] 2 (1,
    0, 0) ⟨18, [(2, [(2, 1), (43, 1)]), (4, [(83, 1)]), (6, [(2, 1), (3, 1), (13, 1)]), (8,
    [(71, 1)]), (10, [(2, 1), (31, 1)]), (12, [(3, 1), (17, 1)]), (14, [(2, 1), (19, 1)]),
    (16, [(23, 1)]), (18, [(2, 1), (3, 1)])], [[⟨1, 18, -6⟩, ⟨-6, 18, 1⟩], [⟨-3, 18, 2⟩, ⟨2,
    18, -3⟩], [⟨-2, 18, 3⟩, ⟨3, 18, -2⟩], [⟨-1, 18, 6⟩, ⟨6, 18, -1⟩]]⟩ (by decide)
/-- `87` is square-free in `ℤ`. -/
theorem squarefree_87 : Squarefree (87 : ℤ) := cell_87.1
/-- The real quadratic field `ℚ(√87)` has class number `2`. -/
theorem classNumberQuad_87 : classNumberQuad 87 = 2 := cell_87.2.1
private lemma cell_42 : Table1CellProp 42 2 (1, 0, 1) := table1Cell_of_check 42 [2, 3, 7] 2
    (1, 0, 1) ⟨12, [(2, [(41, 1)]), (4, [(2, 1), (19, 1)]), (6, [(3, 1), (11, 1)]), (8, [(2,
    1), (13, 1)]), (10, [(17, 1)]), (12, [(2, 1), (3, 1)])], [[⟨1, 12, -6⟩, ⟨-6, 12, 1⟩],
    [⟨-3, 12, 2⟩, ⟨2, 12, -3⟩], [⟨-2, 12, 3⟩, ⟨3, 12, -2⟩], [⟨-1, 12, 6⟩, ⟨6, 12, -1⟩]]⟩ (by
    decide)
/-- `42` is square-free in `ℤ`. -/
theorem squarefree_42 : Squarefree (42 : ℤ) := cell_42.1
/-- The real quadratic field `ℚ(√42)` has class number `2`. -/
theorem classNumberQuad_42 : classNumberQuad 42 = 2 := cell_42.2.1
private lemma cell_78 : Table1CellProp 78 2 (1, 0, 2) := table1Cell_of_check 78 [2, 3, 13] 2
    (1, 0, 2) ⟨17, [(2, [(7, 1), (11, 1)]), (4, [(2, 1), (37, 1)]), (6, [(3, 1), (23, 1)]),
    (8, [(2, 1), (31, 1)]), (10, [(53, 1)]), (12, [(2, 1), (3, 1), (7, 1)]), (14, [(29, 1)]),
    (16, [(2, 1), (7, 1)])], [[⟨1, 16, -14⟩, ⟨-14, 12, 3⟩, ⟨3, 12, -14⟩, ⟨-14, 16, 1⟩], [⟨-7,
    12, 6⟩, ⟨6, 12, -7⟩, ⟨-7, 16, 2⟩, ⟨2, 16, -7⟩], [⟨-6, 12, 7⟩, ⟨7, 16, -2⟩, ⟨-2, 16, 7⟩,
    ⟨7, 12, -6⟩], [⟨-3, 12, 14⟩, ⟨14, 16, -1⟩, ⟨-1, 16, 14⟩, ⟨14, 12, -3⟩]]⟩ (by decide)
/-- `78` is square-free in `ℤ`. -/
theorem squarefree_78 : Squarefree (78 : ℤ) := cell_78.1
/-- The real quadratic field `ℚ(√78)` has class number `2`. -/
theorem classNumberQuad_78 : classNumberQuad 78 = 2 := cell_78.2.1
private lemma cell_285 : Table1CellProp 285 2 (1, 1, 0) := table1Cell_of_check 285 [3, 5, 19]
    2 (1, 1, 0) ⟨16, [(1, [(71, 1)]), (3, [(3, 1), (23, 1)]), (5, [(5, 1), (13, 1)]), (7,
    [(59, 1)]), (9, [(3, 1), (17, 1)]), (11, [(41, 1)]), (13, [(29, 1)]), (15, [(3, 1), (5,
    1)])], [[⟨1, 15, -15⟩, ⟨-15, 15, 1⟩], [⟨-5, 15, 3⟩, ⟨3, 15, -5⟩], [⟨-3, 15, 5⟩, ⟨5, 15,
    -3⟩], [⟨-1, 15, 15⟩, ⟨15, 15, -1⟩]]⟩ (by decide)
/-- `285` is square-free in `ℤ`. -/
theorem squarefree_285 : Squarefree (285 : ℤ) := cell_285.1
/-- The real quadratic field `ℚ(√285)` has class number `2`. -/
theorem classNumberQuad_285 : classNumberQuad 285 = 2 := cell_285.2.1
private lemma cell_105 : Table1CellProp 105 2 (1, 1, 1) := table1Cell_of_check 105 [3, 5, 7] 2
    (1, 1, 1) ⟨10, [(1, [(2, 1), (13, 1)]), (3, [(2, 3), (3, 1)]), (5, [(2, 2), (5, 1)]), (7,
    [(2, 1), (7, 1)]), (9, [(2, 1), (3, 1)])], [[⟨1, 9, -6⟩, ⟨-6, 3, 4⟩, ⟨4, 5, -5⟩, ⟨-5, 5,
    4⟩, ⟨4, 3, -6⟩, ⟨-6, 9, 1⟩], [⟨-7, 7, 2⟩, ⟨2, 9, -3⟩, ⟨-3, 9, 2⟩, ⟨2, 7, -7⟩], [⟨-4, 3,
    6⟩, ⟨6, 9, -1⟩, ⟨-1, 9, 6⟩, ⟨6, 3, -4⟩, ⟨-4, 5, 5⟩, ⟨5, 5, -4⟩], [⟨-2, 7, 7⟩, ⟨7, 7, -2⟩,
    ⟨-2, 9, 3⟩, ⟨3, 9, -2⟩]]⟩ (by decide)
/-- `105` is square-free in `ℤ`. -/
theorem squarefree_105 : Squarefree (105 : ℤ) := cell_105.1
/-- The real quadratic field `ℚ(√105)` has class number `2`. -/
theorem classNumberQuad_105 : classNumberQuad 105 = 2 := cell_105.2.1
private lemma cell_15 : Table1CellProp 15 2 (1, 1, 2) := table1Cell_of_check 15 [3, 5] 2 (1,
    1, 2) ⟨7, [(2, [(2, 1), (7, 1)]), (4, [(11, 1)]), (6, [(2, 1), (3, 1)])], [[⟨1, 6, -6⟩,
    ⟨-6, 6, 1⟩], [⟨-3, 6, 2⟩, ⟨2, 6, -3⟩], [⟨-2, 6, 3⟩, ⟨3, 6, -2⟩], [⟨-1, 6, 6⟩, ⟨6, 6,
    -1⟩]]⟩ (by decide)
/-- `15` is square-free in `ℤ`. -/
theorem squarefree_15 : Squarefree (15 : ℤ) := cell_15.1
/-- The real quadratic field `ℚ(√15)` has class number `2`. -/
theorem classNumberQuad_15 : classNumberQuad 15 = 2 := cell_15.2.1
private lemma cell_66 : Table1CellProp 66 2 (1, 2, 0) := table1Cell_of_check 66 [2, 3, 11] 2
    (1, 2, 0) ⟨16, [(2, [(5, 1), (13, 1)]), (4, [(2, 1), (31, 1)]), (6, [(3, 1), (19, 1)]),
    (8, [(2, 1), (5, 2)]), (10, [(41, 1)]), (12, [(2, 1), (3, 1), (5, 1)]), (14, [(17, 1)]),
    (16, [(2, 1)])], [[⟨1, 16, -2⟩, ⟨-2, 16, 1⟩], [⟨-10, 8, 5⟩, ⟨5, 12, -6⟩, ⟨-6, 12, 5⟩, ⟨5,
    8, -10⟩, ⟨-10, 12, 3⟩, ⟨3, 12, -10⟩], [⟨-5, 8, 10⟩, ⟨10, 12, -3⟩, ⟨-3, 12, 10⟩, ⟨10, 8,
    -5⟩, ⟨-5, 12, 6⟩, ⟨6, 12, -5⟩], [⟨-1, 16, 2⟩, ⟨2, 16, -1⟩]]⟩ (by decide)
/-- `66` is square-free in `ℤ`. -/
theorem squarefree_66 : Squarefree (66 : ℤ) := cell_66.1
/-- The real quadratic field `ℚ(√66)` has class number `2`. -/
theorem classNumberQuad_66 : classNumberQuad 66 = 2 := cell_66.2.1
private lemma cell_609 : Table1CellProp 609 2 (1, 2, 1) := table1Cell_of_check 609 [3, 7, 29]
    2 (1, 2, 1) ⟨24, [(1, [(2, 3), (19, 1)]), (3, [(2, 1), (3, 1), (5, 2)]), (5, [(2, 1), (73,
    1)]), (7, [(2, 2), (5, 1), (7, 1)]), (9, [(2, 2), (3, 1), (11, 1)]), (11, [(2, 1), (61,
    1)]), (13, [(2, 1), (5, 1), (11, 1)]), (15, [(2, 5), (3, 1)]), (17, [(2, 4), (5, 1)]),
    (19, [(2, 1), (31, 1)]), (21, [(2, 1), (3, 1), (7, 1)]), (23, [(2, 2), (5, 1)])], [[⟨1,
    23, -20⟩, ⟨-20, 17, 4⟩, ⟨4, 23, -5⟩, ⟨-5, 17, 16⟩, ⟨16, 15, -6⟩, ⟨-6, 21, 7⟩, ⟨7, 21, -6⟩,
    ⟨-6, 15, 16⟩, ⟨16, 17, -5⟩, ⟨-5, 23, 4⟩, ⟨4, 17, -20⟩, ⟨-20, 23, 1⟩], [⟨-21, 21, 2⟩, ⟨2,
    23, -10⟩, ⟨-10, 17, 8⟩, ⟨8, 15, -12⟩, ⟨-12, 9, 11⟩, ⟨11, 13, -10⟩, ⟨-10, 7, 14⟩, ⟨14, 21,
    -3⟩, ⟨-3, 21, 14⟩, ⟨14, 7, -10⟩, ⟨-10, 13, 11⟩, ⟨11, 9, -12⟩, ⟨-12, 15, 8⟩, ⟨8, 17, -10⟩,
    ⟨-10, 23, 2⟩, ⟨2, 21, -21⟩], [⟨-16, 15, 6⟩, ⟨6, 21, -7⟩, ⟨-7, 21, 6⟩, ⟨6, 15, -16⟩, ⟨-16,
    17, 5⟩, ⟨5, 23, -4⟩, ⟨-4, 17, 20⟩, ⟨20, 23, -1⟩, ⟨-1, 23, 20⟩, ⟨20, 17, -4⟩, ⟨-4, 23, 5⟩,
    ⟨5, 17, -16⟩], [⟨-14, 7, 10⟩, ⟨10, 13, -11⟩, ⟨-11, 9, 12⟩, ⟨12, 15, -8⟩, ⟨-8, 17, 10⟩,
    ⟨10, 23, -2⟩, ⟨-2, 21, 21⟩, ⟨21, 21, -2⟩, ⟨-2, 23, 10⟩, ⟨10, 17, -8⟩, ⟨-8, 15, 12⟩, ⟨12,
    9, -11⟩, ⟨-11, 13, 10⟩, ⟨10, 7, -14⟩, ⟨-14, 21, 3⟩, ⟨3, 21, -14⟩]]⟩ (by decide)
/-- `609` is square-free in `ℤ`. -/
theorem squarefree_609 : Squarefree (609 : ℤ) := cell_609.1
/-- The real quadratic field `ℚ(√609)` has class number `2`. -/
theorem classNumberQuad_609 : classNumberQuad 609 = 2 := cell_609.2.1
private lemma cell_39 : Table1CellProp 39 2 (1, 2, 2) := table1Cell_of_check 39 [3, 13] 2 (1,
    2, 2) ⟨12, [(2, [(2, 1), (19, 1)]), (4, [(5, 1), (7, 1)]), (6, [(2, 1), (3, 1), (5, 1)]),
    (8, [(23, 1)]), (10, [(2, 1), (7, 1)]), (12, [(3, 1)])], [[⟨1, 12, -3⟩, ⟨-3, 12, 1⟩],
    [⟨-7, 4, 5⟩, ⟨5, 6, -6⟩, ⟨-6, 6, 5⟩, ⟨5, 4, -7⟩, ⟨-7, 10, 2⟩, ⟨2, 10, -7⟩], [⟨-5, 4, 7⟩,
    ⟨7, 10, -2⟩, ⟨-2, 10, 7⟩, ⟨7, 4, -5⟩, ⟨-5, 6, 6⟩, ⟨6, 6, -5⟩], [⟨-1, 12, 3⟩, ⟨3, 12,
    -1⟩]]⟩ (by decide)
/-- `39` is square-free in `ℤ`. -/
theorem squarefree_39 : Squarefree (39 : ℤ) := cell_39.1
/-- The real quadratic field `ℚ(√39)` has class number `2`. -/
theorem classNumberQuad_39 : classNumberQuad 39 = 2 := cell_39.2.1
private lemma cell_178 : Table1CellProp 178 2 (2, 0, 0) := table1Cell_of_check 178 [2, 89] 2
    (2, 0, 0) ⟨26, [(2, [(3, 1), (59, 1)]), (4, [(2, 1), (3, 1), (29, 1)]), (6, [(13, 2)]),
    (8, [(2, 1), (3, 4)]), (10, [(3, 2), (17, 1)]), (12, [(2, 1), (71, 1)]), (14, [(3, 1),
    (43, 1)]), (16, [(2, 1), (3, 1), (19, 1)]), (18, [(97, 1)]), (20, [(2, 1), (3, 1), (13,
    1)]), (22, [(3, 1), (19, 1)]), (24, [(2, 1), (17, 1)]), (26, [(3, 2)])], [[⟨1, 26, -9⟩,
    ⟨-9, 10, 17⟩, ⟨17, 24, -2⟩, ⟨-2, 24, 17⟩, ⟨17, 10, -9⟩, ⟨-9, 26, 1⟩], [⟨-19, 16, 6⟩, ⟨6,
    20, -13⟩, ⟨-13, 6, 13⟩, ⟨13, 20, -6⟩, ⟨-6, 16, 19⟩, ⟨19, 22, -3⟩, ⟨-3, 26, 3⟩, ⟨3, 22,
    -19⟩], [⟨-19, 22, 3⟩, ⟨3, 26, -3⟩, ⟨-3, 22, 19⟩, ⟨19, 16, -6⟩, ⟨-6, 20, 13⟩, ⟨13, 6, -13⟩,
    ⟨-13, 20, 6⟩, ⟨6, 16, -19⟩], [⟨-17, 10, 9⟩, ⟨9, 26, -1⟩, ⟨-1, 26, 9⟩, ⟨9, 10, -17⟩, ⟨-17,
    24, 2⟩, ⟨2, 24, -17⟩]]⟩ (by decide)
/-- `178` is square-free in `ℤ`. -/
theorem squarefree_178 : Squarefree (178 : ℤ) := cell_178.1
/-- The real quadratic field `ℚ(√178)` has class number `2`. -/
theorem classNumberQuad_178 : classNumberQuad 178 = 2 := cell_178.2.1
private lemma cell_238 : Table1CellProp 238 2 (2, 0, 1) := table1Cell_of_check 238 [2, 7, 17]
    2 (2, 0, 1) ⟨30, [(2, [(3, 1), (79, 1)]), (4, [(2, 1), (3, 2), (13, 1)]), (6, [(229, 1)]),
    (8, [(2, 1), (3, 1), (37, 1)]), (10, [(3, 1), (71, 1)]), (12, [(2, 1), (101, 1)]), (14,
    [(3, 3), (7, 1)]), (16, [(2, 1), (3, 1), (29, 1)]), (18, [(157, 1)]), (20, [(2, 1), (3,
    1), (23, 1)]), (22, [(3, 2), (13, 1)]), (24, [(2, 1), (47, 1)]), (26, [(3, 1), (23, 1)]),
    (28, [(2, 1), (3, 1), (7, 1)]), (30, [(13, 1)])], [[⟨1, 30, -13⟩, ⟨-13, 22, 9⟩, ⟨9, 14,
    -21⟩, ⟨-21, 28, 2⟩, ⟨2, 28, -21⟩, ⟨-21, 14, 9⟩, ⟨9, 22, -13⟩, ⟨-13, 30, 1⟩], [⟨-23, 20,
    6⟩, ⟨6, 28, -7⟩, ⟨-7, 28, 6⟩, ⟨6, 20, -23⟩, ⟨-23, 26, 3⟩, ⟨3, 28, -14⟩, ⟨-14, 28, 3⟩, ⟨3,
    26, -23⟩], [⟨-9, 14, 21⟩, ⟨21, 28, -2⟩, ⟨-2, 28, 21⟩, ⟨21, 14, -9⟩, ⟨-9, 22, 13⟩, ⟨13, 30,
    -1⟩, ⟨-1, 30, 13⟩, ⟨13, 22, -9⟩], [⟨-6, 20, 23⟩, ⟨23, 26, -3⟩, ⟨-3, 28, 14⟩, ⟨14, 28, -3⟩,
    ⟨-3, 26, 23⟩, ⟨23, 20, -6⟩, ⟨-6, 28, 7⟩, ⟨7, 28, -6⟩]]⟩ (by decide)
/-- `238` is square-free in `ℤ`. -/
theorem squarefree_238 : Squarefree (238 : ℤ) := cell_238.1
/-- The real quadratic field `ℚ(√238)` has class number `2`. -/
theorem classNumberQuad_238 : classNumberQuad 238 = 2 := cell_238.2.1
private lemma cell_58 : Table1CellProp 58 2 (2, 0, 2) := table1Cell_of_check 58 [2, 29] 2 (2,
    0, 2) ⟨15, [(2, [(3, 1), (19, 1)]), (4, [(2, 1), (3, 3)]), (6, [(7, 2)]), (8, [(2, 1), (3,
    1), (7, 1)]), (10, [(3, 1), (11, 1)]), (12, [(2, 1), (11, 1)]), (14, [(3, 2)])], [[⟨1, 14,
    -9⟩, ⟨-9, 4, 6⟩, ⟨6, 8, -7⟩, ⟨-7, 6, 7⟩, ⟨7, 8, -6⟩, ⟨-6, 4, 9⟩, ⟨9, 14, -1⟩, ⟨-1, 14, 9⟩,
    ⟨9, 4, -6⟩, ⟨-6, 8, 7⟩, ⟨7, 6, -7⟩, ⟨-7, 8, 6⟩, ⟨6, 4, -9⟩, ⟨-9, 14, 1⟩], [⟨-11, 10, 3⟩,
    ⟨3, 14, -3⟩, ⟨-3, 10, 11⟩, ⟨11, 12, -2⟩, ⟨-2, 12, 11⟩, ⟨11, 10, -3⟩, ⟨-3, 14, 3⟩, ⟨3, 10,
    -11⟩, ⟨-11, 12, 2⟩, ⟨2, 12, -11⟩]]⟩ (by decide)
/-- `58` is square-free in `ℤ`. -/
theorem squarefree_58 : Squarefree (58 : ℤ) := cell_58.1
/-- The real quadratic field `ℚ(√58)` has class number `2`. -/
theorem classNumberQuad_58 : classNumberQuad 58 = 2 := cell_58.2.1
private lemma cell_10 : Table1CellProp 10 2 (2, 1, 0) := table1Cell_of_check 10 [2, 5] 2 (2,
    1, 0) ⟨6, [(2, [(3, 2)]), (4, [(2, 1), (3, 1)]), (6, [])], [[⟨1, 6, -1⟩, ⟨-1, 6, 1⟩],
    [⟨-3, 2, 3⟩, ⟨3, 4, -2⟩, ⟨-2, 4, 3⟩, ⟨3, 2, -3⟩, ⟨-3, 4, 2⟩, ⟨2, 4, -3⟩]]⟩ (by decide)
/-- `10` is square-free in `ℤ`. -/
theorem squarefree_10 : Squarefree (10 : ℤ) := cell_10.1
/-- The real quadratic field `ℚ(√10)` has class number `2`. -/
theorem classNumberQuad_10 : classNumberQuad 10 = 2 := cell_10.2.1
private lemma cell_70 : Table1CellProp 70 2 (2, 1, 1) := table1Cell_of_check 70 [2, 5, 7] 2
    (2, 1, 1) ⟨16, [(2, [(3, 1), (23, 1)]), (4, [(2, 1), (3, 1), (11, 1)]), (6, [(61, 1)]),
    (8, [(2, 1), (3, 3)]), (10, [(3, 2), (5, 1)]), (12, [(2, 1), (17, 1)]), (14, [(3, 1), (7,
    1)]), (16, [(2, 1), (3, 1)])], [[⟨1, 16, -6⟩, ⟨-6, 8, 9⟩, ⟨9, 10, -5⟩, ⟨-5, 10, 9⟩, ⟨9, 8,
    -6⟩, ⟨-6, 16, 1⟩], [⟨-9, 8, 6⟩, ⟨6, 16, -1⟩, ⟨-1, 16, 6⟩, ⟨6, 8, -9⟩, ⟨-9, 10, 5⟩, ⟨5, 10,
    -9⟩], [⟨-7, 14, 3⟩, ⟨3, 16, -2⟩, ⟨-2, 16, 3⟩, ⟨3, 14, -7⟩], [⟨-3, 14, 7⟩, ⟨7, 14, -3⟩,
    ⟨-3, 16, 2⟩, ⟨2, 16, -3⟩]]⟩ (by decide)
/-- `70` is square-free in `ℤ`. -/
theorem squarefree_70 : Squarefree (70 : ℤ) := cell_70.1
/-- The real quadratic field `ℚ(√70)` has class number `2`. -/
theorem classNumberQuad_70 : classNumberQuad 70 = 2 := cell_70.2.1
private lemma cell_85 : Table1CellProp 85 2 (2, 1, 2) := table1Cell_of_check 85 [5, 17] 2 (2,
    1, 2) ⟨9, [(1, [(3, 1), (7, 1)]), (3, [(19, 1)]), (5, [(3, 1), (5, 1)]), (7, [(3, 2)]),
    (9, [])], [[⟨1, 9, -1⟩, ⟨-1, 9, 1⟩], [⟨-5, 5, 3⟩, ⟨3, 7, -3⟩, ⟨-3, 5, 5⟩, ⟨5, 5, -3⟩, ⟨-3,
    7, 3⟩, ⟨3, 5, -5⟩]]⟩ (by decide)
/-- `85` is square-free in `ℤ`. -/
theorem squarefree_85 : Squarefree (85 : ℤ) := cell_85.1
/-- The real quadratic field `ℚ(√85)` has class number `2`. -/
theorem classNumberQuad_85 : classNumberQuad 85 = 2 := cell_85.2.1
private lemma cell_34 : Table1CellProp 34 2 (2, 2, 0) := table1Cell_of_check 34 [2, 17] 2 (2,
    2, 0) ⟨11, [(2, [(3, 1), (11, 1)]), (4, [(2, 1), (3, 1), (5, 1)]), (6, [(5, 2)]), (8, [(2,
    1), (3, 2)]), (10, [(3, 2)])], [[⟨1, 10, -9⟩, ⟨-9, 8, 2⟩, ⟨2, 8, -9⟩, ⟨-9, 10, 1⟩], [⟨-6,
    4, 5⟩, ⟨5, 6, -5⟩, ⟨-5, 4, 6⟩, ⟨6, 8, -3⟩, ⟨-3, 10, 3⟩, ⟨3, 8, -6⟩], [⟨-6, 8, 3⟩, ⟨3, 10,
    -3⟩, ⟨-3, 8, 6⟩, ⟨6, 4, -5⟩, ⟨-5, 6, 5⟩, ⟨5, 4, -6⟩], [⟨-2, 8, 9⟩, ⟨9, 10, -1⟩, ⟨-1, 10,
    9⟩, ⟨9, 8, -2⟩]]⟩ (by decide)
/-- `34` is square-free in `ℤ`. -/
theorem squarefree_34 : Squarefree (34 : ℤ) := cell_34.1
/-- The real quadratic field `ℚ(√34)` has class number `2`. -/
theorem classNumberQuad_34 : classNumberQuad 34 = 2 := cell_34.2.1
private lemma cell_91 : Table1CellProp 91 2 (2, 2, 1) := table1Cell_of_check 91 [7, 13] 2 (2,
    2, 1) ⟨19, [(2, [(2, 1), (3, 2), (5, 1)]), (4, [(3, 1), (29, 1)]), (6, [(2, 1), (41, 1)]),
    (8, [(3, 1), (5, 2)]), (10, [(2, 1), (3, 1), (11, 1)]), (12, [(5, 1), (11, 1)]), (14, [(2,
    1), (3, 1), (7, 1)]), (16, [(3, 3)]), (18, [(2, 1), (5, 1)])], [[⟨1, 18, -10⟩, ⟨-10, 2,
    9⟩, ⟨9, 16, -3⟩, ⟨-3, 14, 14⟩, ⟨14, 14, -3⟩, ⟨-3, 16, 9⟩, ⟨9, 2, -10⟩, ⟨-10, 18, 1⟩],
    [⟨-14, 14, 3⟩, ⟨3, 16, -9⟩, ⟨-9, 2, 10⟩, ⟨10, 18, -1⟩, ⟨-1, 18, 10⟩, ⟨10, 2, -9⟩, ⟨-9, 16,
    3⟩, ⟨3, 14, -14⟩], [⟨-11, 10, 6⟩, ⟨6, 14, -7⟩, ⟨-7, 14, 6⟩, ⟨6, 10, -11⟩, ⟨-11, 12, 5⟩,
    ⟨5, 18, -2⟩, ⟨-2, 18, 5⟩, ⟨5, 12, -11⟩], [⟨-6, 10, 11⟩, ⟨11, 12, -5⟩, ⟨-5, 18, 2⟩, ⟨2, 18,
    -5⟩, ⟨-5, 12, 11⟩, ⟨11, 10, -6⟩, ⟨-6, 14, 7⟩, ⟨7, 14, -6⟩]]⟩ (by decide)
/-- `91` is square-free in `ℤ`. -/
theorem squarefree_91 : Squarefree (91 : ℤ) := cell_91.1
/-- The real quadratic field `ℚ(√91)` has class number `2`. -/
theorem classNumberQuad_91 : classNumberQuad 91 = 2 := cell_91.2.1
private lemma cell_106 : Table1CellProp 106 2 (2, 2, 2) := table1Cell_of_check 106 [2, 53] 2
    (2, 2, 2) ⟨20, [(2, [(3, 1), (5, 1), (7, 1)]), (4, [(2, 1), (3, 1), (17, 1)]), (6, [(97,
    1)]), (8, [(2, 1), (3, 2), (5, 1)]), (10, [(3, 4)]), (12, [(2, 1), (5, 1), (7, 1)]), (14,
    [(3, 1), (19, 1)]), (16, [(2, 1), (3, 1), (7, 1)]), (18, [(5, 2)]), (20, [(2, 1), (3,
    1)])], [[⟨1, 20, -6⟩, ⟨-6, 16, 7⟩, ⟨7, 12, -10⟩, ⟨-10, 8, 9⟩, ⟨9, 10, -9⟩, ⟨-9, 8, 10⟩,
    ⟨10, 12, -7⟩, ⟨-7, 16, 6⟩, ⟨6, 20, -1⟩, ⟨-1, 20, 6⟩, ⟨6, 16, -7⟩, ⟨-7, 12, 10⟩, ⟨10, 8,
    -9⟩, ⟨-9, 10, 9⟩, ⟨9, 8, -10⟩, ⟨-10, 12, 7⟩, ⟨7, 16, -6⟩, ⟨-6, 20, 1⟩], [⟨-14, 12, 5⟩, ⟨5,
    18, -5⟩, ⟨-5, 12, 14⟩, ⟨14, 16, -3⟩, ⟨-3, 20, 2⟩, ⟨2, 20, -3⟩, ⟨-3, 16, 14⟩, ⟨14, 12, -5⟩,
    ⟨-5, 18, 5⟩, ⟨5, 12, -14⟩, ⟨-14, 16, 3⟩, ⟨3, 20, -2⟩, ⟨-2, 20, 3⟩, ⟨3, 16, -14⟩]]⟩ (by
    decide)
/-- `106` is square-free in `ℤ`. -/
theorem squarefree_106 : Squarefree (106 : ℤ) := cell_106.1
/-- The real quadratic field `ℚ(√106)` has class number `2`. -/
theorem classNumberQuad_106 : classNumberQuad 106 = 2 := cell_106.2.1
private lemma cell_110 : Table1CellProp 110 2 (0, 1, 0) := table1Cell_of_check 110 [2, 5, 11]
    2 (0, 1, 0) ⟨20, [(2, [(109, 1)]), (4, [(2, 1), (53, 1)]), (6, [(101, 1)]), (8, [(2, 1),
    (47, 1)]), (10, [(5, 1), (17, 1)]), (12, [(2, 1), (37, 1)]), (14, [(61, 1)]), (16, [(2,
    1), (23, 1)]), (18, [(29, 1)]), (20, [(2, 1), (5, 1)])], [[⟨1, 20, -10⟩, ⟨-10, 20, 1⟩],
    [⟨-5, 20, 2⟩, ⟨2, 20, -5⟩], [⟨-2, 20, 5⟩, ⟨5, 20, -2⟩], [⟨-1, 20, 10⟩, ⟨10, 20, -1⟩]]⟩ (by
    decide)
/-- `110` is square-free in `ℤ`. -/
theorem squarefree_110 : Squarefree (110 : ℤ) := cell_110.1
/-- The real quadratic field `ℚ(√110)` has class number `2`. -/
theorem classNumberQuad_110 : classNumberQuad 110 = 2 := cell_110.2.1

/-- Square-freeness, `h_{110} = 2`, and `(a_3, a_5, a_7) = (0, 1, 0)` for `d = 110`. -/
theorem table1_h2_cell_110 : Squarefree (110 : ℤ) ∧ classNumberQuad 110 = 2 ∧
    (zetaCoeffQuad 110 3, zetaCoeffQuad 110 5, zetaCoeffQuad 110 7) = (0, 1, 0) := cell_110

/-- The twenty-seven `(d, (a_3, a_5, a_7))` witnesses for `h_d = 2`. -/
def table1H2Entries : List (ℕ × ℤ × ℤ × ℤ) :=
  [(122, (0, 0, 0)), (182, (0, 0, 1)), (218, (0, 0, 2)), (185, (0, 1, 0)), (35, (0, 1, 1)),
   (65, (0, 1, 2)), (26, (0, 2, 0)), (119, (0, 2, 1)), (74, (0, 2, 2)), (87, (1, 0, 0)),
   (42, (1, 0, 1)), (78, (1, 0, 2)), (285, (1, 1, 0)), (105, (1, 1, 1)), (15, (1, 1, 2)),
   (66, (1, 2, 0)), (609, (1, 2, 1)), (39, (1, 2, 2)), (178, (2, 0, 0)), (238, (2, 0, 1)),
   (58, (2, 0, 2)), (10, (2, 1, 0)), (70, (2, 1, 1)), (85, (2, 1, 2)), (34, (2, 2, 0)),
   (91, (2, 2, 1)), (106, (2, 2, 2))]

/-- Unfolding equation for `table1H2Entries`. -/
theorem table1H2Entries_def :
    table1H2Entries =
      [(122, (0, 0, 0)), (182, (0, 0, 1)), (218, (0, 0, 2)), (185, (0, 1, 0)), (35, (0, 1, 1)),
       (65, (0, 1, 2)), (26, (0, 2, 0)), (119, (0, 2, 1)), (74, (0, 2, 2)), (87, (1, 0, 0)),
       (42, (1, 0, 1)), (78, (1, 0, 2)), (285, (1, 1, 0)), (105, (1, 1, 1)), (15, (1, 1, 2)),
       (66, (1, 2, 0)), (609, (1, 2, 1)), (39, (1, 2, 2)), (178, (2, 0, 0)), (238, (2, 0, 1)),
       (58, (2, 0, 2)), (10, (2, 1, 0)), (70, (2, 1, 1)), (85, (2, 1, 2)), (34, (2, 2, 0)),
       (91, (2, 2, 1)), (106, (2, 2, 2))] := by rfl

/-- Bundled verification of all twenty-seven `h_d = 2` entries in `table1H2Entries`. -/
theorem table1_h2_witnesses :
    ∀ e ∈ table1H2Entries,
      Squarefree (e.1 : ℤ) ∧ classNumberQuad e.1 = 2 ∧
        (zetaCoeffQuad e.1 3, zetaCoeffQuad e.1 5, zetaCoeffQuad e.1 7) = e.2 := by
  rintro e he
  simp only [table1H2Entries_def, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cell_122, cell_182, cell_218, cell_185, cell_35, cell_65, cell_26, cell_119, cell_74,
    cell_87, cell_42, cell_78, cell_285, cell_105, cell_15, cell_66, cell_609, cell_39,
    cell_178, cell_238, cell_58, cell_10, cell_70, cell_85, cell_34, cell_91, cell_106]

/-! ### Prose witnesses (`d = 7, 14, 73`) and sample collision matrix rows -/
private lemma qwit_73 : QuadWitProp 73 1 := quadWitness_of_check 73 [73] 1 ⟨8, [(1, [(2, 1),
    (3, 2)]), (3, [(2, 4)]), (5, [(2, 2), (3, 1)]), (7, [(2, 1), (3, 1)])], [[⟨1, 7, -6⟩, ⟨-6,
    5, 2⟩, ⟨2, 7, -3⟩, ⟨-3, 5, 4⟩, ⟨4, 3, -4⟩, ⟨-4, 5, 3⟩, ⟨3, 7, -2⟩, ⟨-2, 5, 6⟩, ⟨6, 7, -1⟩,
    ⟨-1, 7, 6⟩, ⟨6, 5, -2⟩, ⟨-2, 7, 3⟩, ⟨3, 5, -4⟩, ⟨-4, 3, 4⟩, ⟨4, 5, -3⟩, ⟨-3, 7, 2⟩, ⟨2, 5,
    -6⟩, ⟨-6, 7, 1⟩]]⟩ (by decide)
/-- `73` is square-free in `ℤ`. -/
theorem squarefree_73 : Squarefree (73 : ℤ) := qwit_73.1
/-- The real quadratic field `ℚ(√73)` has class number `1`. -/
theorem classNumberQuad_73 : classNumberQuad 73 = 1 := qwit_73.2
private lemma qwit_33 : QuadWitProp 33 1 := quadWitness_of_check 33 [3, 11] 1 ⟨5, [(1, [(2,
    3)]), (3, [(2, 1), (3, 1)]), (5, [(2, 1)])], [[⟨1, 5, -2⟩, ⟨-2, 3, 3⟩, ⟨3, 3, -2⟩, ⟨-2, 5,
    1⟩], [⟨-3, 3, 2⟩, ⟨2, 5, -1⟩, ⟨-1, 5, 2⟩, ⟨2, 3, -3⟩]]⟩ (by decide)
/-- `33` is square-free in `ℤ`. -/
theorem squarefree_33 : Squarefree (33 : ℤ) := qwit_33.1
/-- The real quadratic field `ℚ(√33)` has class number `1`. -/
theorem classNumberQuad_33 : classNumberQuad 33 = 1 := qwit_33.2
private lemma qwit_61 : QuadWitProp 61 1 := quadWitness_of_check 61 [61] 1 ⟨7, [(1, [(3, 1),
    (5, 1)]), (3, [(13, 1)]), (5, [(3, 2)]), (7, [(3, 1)])], [[⟨1, 7, -3⟩, ⟨-3, 5, 3⟩, ⟨3, 7,
    -1⟩, ⟨-1, 7, 3⟩, ⟨3, 5, -3⟩, ⟨-3, 7, 1⟩]]⟩ (by decide)
/-- `61` is square-free in `ℤ`. -/
theorem squarefree_61 : Squarefree (61 : ℤ) := qwit_61.1
/-- The real quadratic field `ℚ(√61)` has class number `1`. -/
theorem classNumberQuad_61 : classNumberQuad 61 = 1 := qwit_61.2
private lemma qwit_1309 : QuadWitProp 1309 2 := quadWitness_of_check 1309 [7, 11, 17] 2 ⟨36,
    [(1, [(3, 1), (109, 1)]), (3, [(5, 2), (13, 1)]), (5, [(3, 1), (107, 1)]), (7, [(3, 2),
    (5, 1), (7, 1)]), (9, [(307, 1)]), (11, [(3, 3), (11, 1)]), (13, [(3, 1), (5, 1), (19,
    1)]), (15, [(271, 1)]), (17, [(3, 1), (5, 1), (17, 1)]), (19, [(3, 1), (79, 1)]), (21,
    [(7, 1), (31, 1)]), (23, [(3, 1), (5, 1), (13, 1)]), (25, [(3, 2), (19, 1)]), (27, [(5,
    1), (29, 1)]), (29, [(3, 2), (13, 1)]), (31, [(3, 1), (29, 1)]), (33, [(5, 1), (11, 1)]),
    (35, [(3, 1), (7, 1)])], [[⟨1, 35, -21⟩, ⟨-21, 7, 15⟩, ⟨15, 23, -13⟩, ⟨-13, 29, 9⟩, ⟨9,
    25, -19⟩, ⟨-19, 13, 15⟩, ⟨15, 17, -17⟩, ⟨-17, 17, 15⟩, ⟨15, 13, -19⟩, ⟨-19, 25, 9⟩, ⟨9,
    29, -13⟩, ⟨-13, 23, 15⟩, ⟨15, 7, -21⟩, ⟨-21, 35, 1⟩], [⟨-29, 27, 5⟩, ⟨5, 33, -11⟩, ⟨-11,
    33, 5⟩, ⟨5, 27, -29⟩, ⟨-29, 31, 3⟩, ⟨3, 35, -7⟩, ⟨-7, 35, 3⟩, ⟨3, 31, -29⟩], [⟨-15, 7,
    21⟩, ⟨21, 35, -1⟩, ⟨-1, 35, 21⟩, ⟨21, 7, -15⟩, ⟨-15, 23, 13⟩, ⟨13, 29, -9⟩, ⟨-9, 25, 19⟩,
    ⟨19, 13, -15⟩, ⟨-15, 17, 17⟩, ⟨17, 17, -15⟩, ⟨-15, 13, 19⟩, ⟨19, 25, -9⟩, ⟨-9, 29, 13⟩,
    ⟨13, 23, -15⟩], [⟨-5, 27, 29⟩, ⟨29, 31, -3⟩, ⟨-3, 35, 7⟩, ⟨7, 35, -3⟩, ⟨-3, 31, 29⟩, ⟨29,
    27, -5⟩, ⟨-5, 33, 11⟩, ⟨11, 33, -5⟩]]⟩ (by decide)
/-- `1309` is square-free in `ℤ`. -/
theorem squarefree_1309 : Squarefree (1309 : ℤ) := qwit_1309.1
/-- The real quadratic field `ℚ(√1309)` has class number `2`. -/
theorem classNumberQuad_1309 : classNumberQuad 1309 = 2 := qwit_1309.2

/-- `7` is not a square in `ℤ`. -/
theorem not_isSquare_7 : ¬ IsSquare (7 : ℤ) :=
  not_isSquare_of_squarefree_gt_one squarefree_7 (by decide)

/-- Scoped `Fact (¬ IsSquare (7 : ℤ))` instance for `QuadField 7`. -/
scoped instance instFactNotIsSquare7 : Fact (¬ IsSquare (7 : ℤ)) := ⟨not_isSquare_7⟩

/-- The prime factorization of `|quadDisc 7| = 28` has prime factor set `{2, 7}`. -/
theorem primeFactors_quadDisc_7 : (quadDisc 7).natAbs.primeFactors = {2, 7} := by
  have hD : (quadDisc 7).natAbs = 2 ^ 2 * 7 := by rw [quadDisc_eq_explicit]; decide
  rw [hD, Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
    (isPrimeBool_eq_true (p := 7) (by decide)).primeFactors]
  rfl

/-- `ℚ(√7)` has `ω(D) = 2` prime factors dividing its discriminant. -/
theorem card_primeFactors_quadDisc_7 : (quadDisc 7).natAbs.primeFactors.card = 2 := by
  rw [primeFactors_quadDisc_7, Finset.card_pair (by decide)]

/-- `2` and `7` are the rational primes ramified in `ℚ(√7)`. -/
theorem ramifiedPrimes_quadField_7 : NumberField.ramifiedPrimes (QuadField 7) = {2, 7} := by
  rw [ramifiedPrimes_quadField_eq_primeFactors squarefree_7 (by decide), primeFactors_quadDisc_7,
    Finset.coe_insert, Finset.coe_singleton]

/-- The number `n_7` of rational primes ramified in `ℚ(√7)` equals `2`. -/
theorem ncard_ramifiedPrimes_quadField_7 :
    (NumberField.ramifiedPrimes (QuadField 7)).ncard = 2 := by
  rw [ramifiedPrimes_quadField_7, Set.ncard_pair (by decide)]

/-- In `ℚ(√14)`, `h_{14} = 1` and `a_7 = 1` (`7 ≡ 3 (mod 4)`). -/
theorem zetaCoeffQuad_14_7 : zetaCoeffQuad 14 7 = 1 :=
  congrArg (fun x ↦ x.2.2) cell_14.2.2

/-- In `ℚ(√73)`, `a_6 = 4` (`2` and `3` both split in `ℚ(√73)`). -/
theorem zetaCoeffQuad_73_6 : zetaCoeffQuad 73 6 = 4 := by
  rw [zetaCoeffQuad_eq_zetaCoeffQuadSmall 73 (by decide) (by decide)]; decide

/-- For `d = 73` and `n = 6`, `a_6 = 4 > 3 = Ω(6) + 1`, showing `a_n ≤ Ω(n) + 1` fails at
composite `n = 6`. -/
theorem zetaCoeffQuad_73_6_gt_cardFactors_add_one :
    (ArithmeticFunction.cardFactors 6 : ℤ) + 1 < zetaCoeffQuad 73 6 := by
  have hΩ : ArithmeticFunction.cardFactors 6 = 2 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_two,
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_three]
  rw [hΩ, zetaCoeffQuad_73_6]; decide

/-- Computable check for the six-column zeta feature row `(a_1, a_2, a_3, a_4, a_5, a_7)`. -/
@[expose] def checkZetaRow6 (d : ℕ) (r : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : Bool :=
  (zetaCoeffQuadSmall d 1 == r.1) && (zetaCoeffQuadSmall d 2 == r.2.1) &&
    (zetaCoeffQuadSmall d 3 == r.2.2.1) && (zetaCoeffQuadSmall d 4 == r.2.2.2.1) &&
    (zetaCoeffQuadSmall d 5 == r.2.2.2.2.1) && (zetaCoeffQuadSmall d 7 == r.2.2.2.2.2)

private lemma zetaRow6_of_check (d : ℕ) (r : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)
    (hc : checkZetaRow6 d r = true) :
    (zetaCoeffQuad d 1, zetaCoeffQuad d 2, zetaCoeffQuad d 3,
      zetaCoeffQuad d 4, zetaCoeffQuad d 5, zetaCoeffQuad d 7) = r := by
  rcases r with ⟨r1, r2, r3, r4, r5, r7⟩
  simp only [checkZetaRow6, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h7⟩ := hc
  rw [zetaCoeffQuad_eq_zetaCoeffQuadSmall d (by decide) (by decide), h1,
    zetaCoeffQuad_eq_zetaCoeffQuadSmall d (by decide) (by decide), h2,
    zetaCoeffQuad_eq_zetaCoeffQuadSmall d (by decide) (by decide), h3,
    zetaCoeffQuad_eq_zetaCoeffQuadSmall d (by decide) (by decide), h4,
    zetaCoeffQuad_eq_zetaCoeffQuadSmall d (by decide) (by decide), h5,
    zetaCoeffQuad_eq_zetaCoeffQuadSmall d (by decide) (by decide), h7]

/-- The seven sample collision rows `(d, h_d, (a_1, a_2, a_3, a_4, a_5, a_7))`. -/
def table3Entries : List (ℕ × ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(5, 1, (1, 0, 0, 1, 1, 0)), (33, 1, (1, 2, 1, 3, 0, 0)), (61, 1, (1, 0, 2, 1, 2, 0)),
   (10, 2, (1, 1, 2, 1, 1, 0)), (15, 2, (1, 1, 1, 1, 1, 2)), (65, 2, (1, 2, 0, 3, 1, 2)),
   (1309, 2, (1, 0, 2, 1, 2, 1))]

/-- Unfolding equation for `table3Entries`. -/
theorem table3Entries_def :
    table3Entries =
      [(5, 1, (1, 0, 0, 1, 1, 0)), (33, 1, (1, 2, 1, 3, 0, 0)), (61, 1, (1, 0, 2, 1, 2, 0)),
       (10, 2, (1, 1, 2, 1, 1, 0)), (15, 2, (1, 1, 1, 1, 1, 2)), (65, 2, (1, 2, 0, 3, 1, 2)),
       (1309, 2, (1, 0, 2, 1, 2, 1))] := by rfl

/-- Bundled verification of all seven sample matrix rows (`Squarefree`, `classNumberQuad`, and
`(a_1, a_2, a_3, a_4, a_5, a_7)`). -/
theorem table3_witnesses :
    ∀ row ∈ table3Entries,
      Squarefree (row.1 : ℤ) ∧ classNumberQuad row.1 = row.2.1 ∧
        (zetaCoeffQuad row.1 1, zetaCoeffQuad row.1 2, zetaCoeffQuad row.1 3,
          zetaCoeffQuad row.1 4, zetaCoeffQuad row.1 5, zetaCoeffQuad row.1 7) = row.2.2 := by
  rintro row hrow
  simp only [table3Entries_def, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨squarefree_5, classNumberQuad_5, zetaRow6_of_check 5 _ (by decide)⟩
  · exact ⟨squarefree_33, classNumberQuad_33, zetaRow6_of_check 33 _ (by decide)⟩
  · exact ⟨squarefree_61, classNumberQuad_61, zetaRow6_of_check 61 _ (by decide)⟩
  · exact ⟨squarefree_10, classNumberQuad_10, zetaRow6_of_check 10 _ (by decide)⟩
  · exact ⟨squarefree_15, classNumberQuad_15, zetaRow6_of_check 15 _ (by decide)⟩
  · exact ⟨squarefree_65, classNumberQuad_65, zetaRow6_of_check 65 _ (by decide)⟩
  · exact ⟨squarefree_1309, classNumberQuad_1309, zetaRow6_of_check 1309 _ (by decide)⟩

end Papers.arxiv_2209_09283
