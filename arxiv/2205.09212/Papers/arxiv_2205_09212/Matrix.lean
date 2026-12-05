module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Marrero and Eduardo J. Acuña T.,
   "Primal Conjecture in Matrix E_\phi^9", arXiv:2205.09212 (v1),
   https://arxiv.org/abs/2205.09212 (DOI: 10.5281/zenodo.6595095). Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09212.DigitalRoot

import Mathlib.Tactic

/-!
# Matrix $E_\phi^9$, Row Indices, Decompression, and Coordinate Bijections

This module formalizes the matrix $E_\phi^9$ of Paul Marrero and Eduardo J. Acuña T.,
*Primal Conjecture in Matrix $E_\phi^9$* (`main.tex`,
`arXiv:2205.09212v1`), including the positive and negative row-index functions $i_v$ and $i_{-v}$,
the unified row index, the positive and negative decompression equations, the matrix entry
function $E_\phi^9(i, j)$, the equivalence between the novem digital root / negative novem floor
formulas and their matrix forms, the canonical coordinate bijections for the positive and negative
sub-matrices $[V^+]$ and $[V^-]$, membership of matrix entries in primal classes, worked numerical
examples, and machine-checked notes on two source discrepancies.

## Main declarations

- `Papers.arxiv_2205_09212.posRow`, `Papers.arxiv_2205_09212.negRow`,
  `Papers.arxiv_2205_09212.matrixRow`: the positive, negative, and unified row indices for the
  matrix $E_\phi^9$, together with their integer-division and digital-root characterizations.
- `Papers.arxiv_2205_09212.decompressPos`, `Papers.arxiv_2205_09212.decompressNeg`: the
  positive and negative decompression formulas $j + 9(i - 1)$ and $j - 9(i - 1)$.
- `Papers.arxiv_2205_09212.matrixEntry`: the entry at 1-indexed row $i$ and column $j$ of the
  matrix $E_\phi^9$.
- `Papers.arxiv_2205_09212.novemDigitalRoot_eq_matrixForm`,
  `Papers.arxiv_2205_09212.negNovemFloor_eq_matrixForm`: equivalence between the novem digital
  root / negative novem floor formulas and their matrix forms.
- `Papers.arxiv_2205_09212.posMatrixEquiv`, `Papers.arxiv_2205_09212.negMatrixEquiv`:
  canonical coordinate bijections between positive (respectively negative) integers and pairs
  $(j, i)$ of columns and positive rows.
- `Papers.arxiv_2205_09212.matrixEntry_matrixRow_signedDigitalRoot`,
  `Papers.arxiv_2205_09212.matrixEntry_mem_primalClass`: reconstruction of every integer from
  its matrix coordinates and primal-class membership of every matrix entry.
- `Papers.arxiv_2205_09212.eq10_counterexample`,
  `Papers.arxiv_2205_09212.table3_row9_col2_eq_74`: machine-checked witnesses for the sign
  discrepancy in the alternate negative row formula and the typographical entry in Table 3.
- `Papers.arxiv_2205_09212.example_coord_178`, `example_coord_157`, `example_coord_293`,
  `example_coord_359`, `example_coord_999`: verified coordinate and decompression examples.

## Source correspondence

- Section 1.2, Eq. (2) (, lines 84–91): `novemDigitalRoot_eq_matrixForm`.
- Section 3, Tables 1–3 (lines 117–196): `matrixEntry`, `posMatrixEquiv`, `negMatrixEquiv`,
  `matrixEntry_matrixRow_signedDigitalRoot`, `matrixEntry_mem_primalClass`,
  `table3_row9_col2_eq_74`.
- Section 5, Eq. (6) (, lines 256–262): `negNovemFloor_eq_matrixForm`.
- Section 6, Eqs. (7)–(10) (, , , ,
  lines 265–307): `posRow`, `posRow_eq_ediv`, `posRow_pos`, `posRow_eq_sub_novemDigitalRoot_div`,
  `nine_dvd_sub_novemDigitalRoot`, `negRow`, `negRow_eq_posRow_neg`, `negRow_eq_ediv`,
  `negRow_pos`, `negRow_eq_sub_div_add_one`, `nine_dvd_negNovemFloor_sub`, `eq10_counterexample`,
  `eq10_counterexample_neg_one`, `eq10_pos_magnitude_rat_counterexample`, `matrixRow`.
- Section 7, Eqs. (11)–(12) (, , lines 309–327): `decompressPos`,
  `decompressNeg`, `decompressPos_novemDigitalRoot_posRow`, `novemDigitalRoot_decompressPos`,
  `posRow_decompressPos`, `decompressNeg_negNovemFloor_negRow`, `negNovemFloor_decompressNeg`,
  `negRow_decompressNeg`.
- Section 7.1, Examples 1–5 (lines 328–363): `example_coord_178`, `example_coord_157`,
  `example_coord_293`, `example_coord_359`, `example_coord_999`.

## Formalization notes

- In Section 6, Eq. (10) (, line 306 of `arXiv:2205.09212v1`), the alternate
  negative row formula is printed as $i_{-v} = (v - \phi_{-v}) / 9 - 1$. For negative integers
  (for instance $v = -10$ with $\phi_{-10} = -1$, or $v = -1$ with $\phi_{-1} = -1$), this
  evaluates to $-2$ (respectively $-1$) instead of the positive row index $2$ (respectively $1$),
  as witnessed by `eq10_counterexample` and `eq10_counterexample_neg_one`. The exact formula
  matching Eq. (8) is $i_{-v} = (\hat{\mho}_{-9}(v) - v) / 9 + 1$, proved unconditionally in
  `negRow_eq_sub_div_add_one`.
- In Section 3.2, Table 3 (line 187 of `arXiv:2205.09212v1`), the entry in row $i = 9$ and column
  $j = 2$ of the matrix $E_\phi^9$ is printed as $72$ instead of $2 + 9 \cdot (9 - 1) = 74$, as
  recorded in `table3_row9_col2_eq_74`.
-/

public section

namespace Papers.arxiv_2205_09212

/-! ### Row indices in Matrix $E_\phi^9$ -/

/-- The positive row index $i_v$ in the matrix $E_\phi^9$: $v / 9$ when $9 \mid v$, and
$\lfloor v / 9 + 1 \rfloor$ otherwise. -/
def posRow (v : ℤ) : ℤ :=
  if (9 : ℤ) ∣ v then v / 9 else ⌊(v : ℚ) / 9 + 1⌋

theorem posRow_def (v : ℤ) :
    posRow v = if (9 : ℤ) ∣ v then v / 9 else ⌊(v : ℚ) / 9 + 1⌋ := by rfl

private lemma floor_intCast_div_nine_add_one (a : ℤ) :
    ⌊(a : ℚ) / 9 + 1⌋ = a / 9 + 1 := by
  rw [Int.floor_eq_iff]
  have h1 : 9 * (a / 9) ≤ a := by omega
  have h2 : a < 9 * (a / 9) + 9 := by omega
  constructor
  · have hq : ((9 * (a / 9) : ℤ) : ℚ) ≤ (a : ℚ) := by exact_mod_cast h1
    push_cast at hq ⊢
    linarith
  · have hq : (a : ℚ) < ((9 * (a / 9) + 9 : ℤ) : ℚ) := by exact_mod_cast h2
    push_cast at hq ⊢
    linarith

/-- Integer-division form of the positive row index: $i_v = (v - 1) / 9 + 1$. -/
theorem posRow_eq_ediv (v : ℤ) : posRow v = (v - 1) / 9 + 1 := by
  rw [posRow_def]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    omega
  · rw [floor_intCast_div_nine_add_one]
    have hmod : v % 9 ≠ 0 := by
      intro hm
      exact h (Int.dvd_of_emod_eq_zero hm)
    omega

/-- The positive row index of any positive integer is strictly positive. -/
theorem posRow_pos {v : ℤ} (hv : 0 < v) : 0 < posRow v := by
  rw [posRow_eq_ediv]
  omega

/-- Every integer differs from its positive novem digital root by a multiple of $9$. -/
theorem nine_dvd_sub_novemDigitalRoot (v : ℤ) : (9 : ℤ) ∣ v - novemDigitalRoot v := by
  rw [novemDigitalRoot_eq_ediv]
  refine ⟨(v - 1) / 9, ?_⟩
  ring

/-- Digital-root form of the positive row index: $i_v = (v - \Phi_9(v)) / 9 + 1$. -/
theorem posRow_eq_sub_novemDigitalRoot_div (v : ℤ) :
    posRow v = (v - novemDigitalRoot v) / 9 + 1 := by
  rw [posRow_eq_ediv, novemDigitalRoot_eq_ediv]
  have h : v - (v - 9 * ((v - 1) / 9)) = 9 * ((v - 1) / 9) := by ring
  rw [h]
  omega

/-- The negative row index $i_{-v}$ in the matrix $E_\phi^9$, taking a negative integer $v$ to its
positive 1-indexed row: $-v / 9$ when $9 \mid v$, and $\lfloor -v / 9 + 1 \rfloor$ otherwise. -/
def negRow (v : ℤ) : ℤ :=
  if (9 : ℤ) ∣ v then -v / 9 else ⌊(-(v : ℚ)) / 9 + 1⌋

theorem negRow_def (v : ℤ) :
    negRow v = if (9 : ℤ) ∣ v then -v / 9 else ⌊(-(v : ℚ)) / 9 + 1⌋ := by rfl

/-- The negative row index of $v$ equals the positive row index of $-v$. -/
theorem negRow_eq_posRow_neg (v : ℤ) : negRow v = posRow (-v) := by
  rw [negRow_def, posRow_def]
  have hdvd : (9 : ℤ) ∣ v ↔ (9 : ℤ) ∣ -v := (dvd_neg (a := (9 : ℤ)) (b := v)).symm
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (hdvd.mp h1))
  · exact False.elim (h1 (hdvd.mpr h2))
  · push_cast
    rfl

/-- Integer-division form of the negative row index: $i_{-v} = (-v - 1) / 9 + 1$. -/
theorem negRow_eq_ediv (v : ℤ) : negRow v = (-v - 1) / 9 + 1 := by
  rw [negRow_eq_posRow_neg, posRow_eq_ediv]

/-- The negative row index of any negative integer is strictly positive. -/
theorem negRow_pos {v : ℤ} (hv : v < 0) : 0 < negRow v := by
  rw [negRow_eq_posRow_neg]
  exact posRow_pos (by omega)

/-- The difference between the negative novem floor value of $v$ and $v$ is divisible by $9$. -/
theorem nine_dvd_negNovemFloor_sub (v : ℤ) : (9 : ℤ) ∣ negNovemFloor v - v := by
  rw [negNovemFloor_eq_neg_novemDigitalRoot_neg]
  have h := nine_dvd_sub_novemDigitalRoot (-v)
  have heq : -novemDigitalRoot (-v) - v = (-v) - novemDigitalRoot (-v) := by ring
  rw [heq]
  exact h

/-- Corrected digital-root form of the negative row index:
$i_{-v} = (\hat{\mho}_{-9}(v) - v) / 9 + 1$. -/
theorem negRow_eq_sub_div_add_one (v : ℤ) :
    negRow v = (negNovemFloor v - v) / 9 + 1 := by
  rw [negRow_eq_posRow_neg, posRow_eq_sub_novemDigitalRoot_div,
    negNovemFloor_eq_neg_novemDigitalRoot_neg]
  have heq : -novemDigitalRoot (-v) - v = (-v) - novemDigitalRoot (-v) := by ring
  rw [heq]

/-- Counterexample showing that the literal sign-inverted formula $(v - \hat{\mho}_{-9}(v)) / 9 - 1$
does not agree with the negative row index $i_{-v}$ at $v = -10$: the former yields $-2$ whereas
`negRow (-10) = 2`. -/
theorem eq10_counterexample :
    ((-10 : ℤ) - negNovemFloor (-10)) / 9 - 1 ≠ negRow (-10) := by
  rw [negNovemFloor_eq_neg_novemDigitalRoot_neg, novemDigitalRoot_eq_ediv, negRow_eq_ediv]
  omega

/-- Counterexample at $v = -1$: the literal formula $(v - \hat{\mho}_{-9}(v)) / 9 - 1$ yields $-1$
whereas `negRow (-1) = 1`. -/
theorem eq10_counterexample_neg_one :
    ((-1 : ℤ) - negNovemFloor (-1)) / 9 - 1 ≠ negRow (-1) := by
  rw [negNovemFloor_eq_neg_novemDigitalRoot_neg, novemDigitalRoot_eq_ediv, negRow_eq_ediv]
  omega

/-- Rational counterexample when a positive magnitude $v = 10$ (representing $-v = -10$) is
substituted into $(v - \hat{\mho}_{-9}(-v)) / 9 - 1$: the expression evaluates to $2 / 9$ rather
than `negRow (-10) = 2`. -/
theorem eq10_pos_magnitude_rat_counterexample :
    ((10 : ℚ) - (negNovemFloor (-10) : ℚ)) / 9 - 1 ≠ (negRow (-10) : ℚ) := by
  have h1 : negNovemFloor (-10) = -1 := by
    rw [negNovemFloor_eq_neg_novemDigitalRoot_neg, novemDigitalRoot_eq_ediv]
    omega
  have h2 : negRow (-10) = 2 := by
    rw [negRow_eq_ediv]
    omega
  rw [h1, h2]
  norm_num

/-- Unified row index in the matrix $E_\phi^9$: `posRow v` for $v > 0$, `negRow v` for $v < 0$,
and $0$ for $v = 0$. -/
def matrixRow (v : ℤ) : ℤ :=
  if 0 < v then posRow v else if v < 0 then negRow v else 0

theorem matrixRow_def (v : ℤ) :
    matrixRow v = if 0 < v then posRow v else if v < 0 then negRow v else 0 := by rfl

theorem matrixRow_of_pos {v : ℤ} (hv : 0 < v) : matrixRow v = posRow v := by
  rw [matrixRow_def, ite_eq_left hv]

theorem matrixRow_of_neg {v : ℤ} (hv : v < 0) : matrixRow v = negRow v := by
  rw [matrixRow_def, ite_eq_right (by omega), ite_eq_left hv]

@[simp]
theorem matrixRow_zero : matrixRow 0 = 0 := by
  rw [matrixRow_def]
  simp

@[simp]
theorem matrixRow_neg (v : ℤ) : matrixRow (-v) = matrixRow v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [matrixRow_of_pos (by omega), matrixRow_of_neg hv, negRow_eq_posRow_neg]
  · simp
  · rw [matrixRow_of_neg (by omega), matrixRow_of_pos hv, negRow_eq_posRow_neg, neg_neg]

/-- Every nonzero integer has a strictly positive unified row index. -/
theorem matrixRow_pos_of_ne_zero {v : ℤ} (hv : v ≠ 0) : 0 < matrixRow v := by
  rcases lt_trichotomy v 0 with hlt | heq | hgt
  · rw [matrixRow_of_neg hlt]
    exact negRow_pos hlt
  · exact False.elim (hv heq)
  · rw [matrixRow_of_pos hgt]
    exact posRow_pos hgt

/-! ### Decompression equations and Matrix $E_\phi^9$ entries -/

/-- The positive decompression formula $j + 9(i - 1)$ recovering an integer from its positive
column $j$ and 1-indexed row $i$. -/
def decompressPos (j i : ℤ) : ℤ :=
  j + 9 * (i - 1)

theorem decompressPos_def (j i : ℤ) : decompressPos j i = j + 9 * (i - 1) := by rfl

/-- The negative decompression formula $j - 9(i - 1)$ recovering a negative integer from its
negative column $j$ and 1-indexed row $i$. -/
def decompressNeg (j i : ℤ) : ℤ :=
  j - 9 * (i - 1)

theorem decompressNeg_def (j i : ℤ) : decompressNeg j i = j - 9 * (i - 1) := by rfl

/-- The entry of the matrix $E_\phi^9$ at 1-indexed row $i$ and column $j$: `decompressPos j i`
for $j > 0$, `decompressNeg j i` for $j < 0$, and $0$ in the null column $j = 0$. -/
def matrixEntry (i j : ℤ) : ℤ :=
  if 0 < j then decompressPos j i else if j < 0 then decompressNeg j i else 0

theorem matrixEntry_def (i j : ℤ) :
    matrixEntry i j =
      if 0 < j then decompressPos j i else if j < 0 then decompressNeg j i else 0 := by rfl

theorem matrixEntry_of_pos (i : ℤ) {j : ℤ} (hj : 0 < j) :
    matrixEntry i j = decompressPos j i := by
  rw [matrixEntry_def, ite_eq_left hj]

theorem matrixEntry_of_neg (i : ℤ) {j : ℤ} (hj : j < 0) :
    matrixEntry i j = decompressNeg j i := by
  rw [matrixEntry_def, ite_eq_right (by omega), ite_eq_left hj]

@[simp]
theorem matrixEntry_zero (i : ℤ) : matrixEntry i 0 = 0 := by
  rw [matrixEntry_def]
  simp

@[simp]
theorem matrixEntry_neg_col (i j : ℤ) : matrixEntry i (-j) = -matrixEntry i j := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · rw [matrixEntry_of_pos i (by omega), matrixEntry_of_neg i hj,
      decompressPos_def, decompressNeg_def]
    ring
  · simp
  · rw [matrixEntry_of_neg i (by omega), matrixEntry_of_pos i hj,
      decompressPos_def, decompressNeg_def]
    ring

/-! ### Equivalence of novem digital roots and matrix forms -/

/-- Matrix form of the positive novem digital root: $\Phi_9(v) = v - 9(i_v - 1)$. -/
theorem novemDigitalRoot_eq_matrixForm (v : ℤ) :
    novemDigitalRoot v = v - 9 * (posRow v - 1) := by
  rw [novemDigitalRoot_eq_ediv, posRow_eq_ediv]
  ring

/-- Positive decompression is a left inverse to `(novemDigitalRoot, posRow)`. -/
theorem decompressPos_novemDigitalRoot_posRow (v : ℤ) :
    decompressPos (novemDigitalRoot v) (posRow v) = v := by
  rw [decompressPos_def, novemDigitalRoot_eq_matrixForm]
  ring

/-- The positive novem digital root recovers the column $j \in \{1, \dots, 9\}$ of a positively
decompressed entry. -/
theorem novemDigitalRoot_decompressPos {j i : ℤ} (hj1 : 1 ≤ j) (hj9 : j ≤ 9) :
    novemDigitalRoot (decompressPos j i) = j := by
  rw [decompressPos_def, novemDigitalRoot_add_nine_mul, novemDigitalRoot_eq_self hj1 hj9]

/-- The positive row index recovers the row $i$ of a positively decompressed entry with column
$j \in \{1, \dots, 9\}$. -/
theorem posRow_decompressPos {j i : ℤ} (hj1 : 1 ≤ j) (hj9 : j ≤ 9) :
    posRow (decompressPos j i) = i := by
  rw [posRow_eq_ediv, decompressPos_def]
  omega

/-- Matrix form of the negative novem floor function: $\hat{\mho}_{-9}(v) = v + 9(i_{-v} - 1)$. -/
theorem negNovemFloor_eq_matrixForm (v : ℤ) :
    negNovemFloor v = v + 9 * (negRow v - 1) := by
  rw [negNovemFloor_eq_neg_novemDigitalRoot_neg, novemDigitalRoot_eq_matrixForm,
    negRow_eq_posRow_neg]
  ring

/-- Negative decompression is a left inverse to `(negNovemFloor, negRow)`. -/
theorem decompressNeg_negNovemFloor_negRow (v : ℤ) :
    decompressNeg (negNovemFloor v) (negRow v) = v := by
  rw [decompressNeg_def, negNovemFloor_eq_matrixForm]
  ring

/-- The negative novem floor function recovers the column $j \in \{-9, \dots, -1\}$ of a
negatively decompressed entry. -/
theorem negNovemFloor_decompressNeg {j i : ℤ} (hj1 : -9 ≤ j) (hj9 : j ≤ -1) :
    negNovemFloor (decompressNeg j i) = j := by
  rw [decompressNeg_def, negNovemFloor_sub_nine_mul, negNovemFloor_eq_self hj1 hj9]

/-- The negative row index recovers the row $i$ of a negatively decompressed entry with column
$j \in \{-9, \dots, -1\}$. -/
theorem negRow_decompressNeg {j i : ℤ} (hj1 : -9 ≤ j) (hj9 : j ≤ -1) :
    negRow (decompressNeg j i) = i := by
  rw [negRow_eq_ediv, decompressNeg_def]
  omega

/-! ### Coordinate bijections and primal-class membership -/

/-- Canonical coordinate equivalence for the positive sub-matrix $[V^+]$ of $E_\phi^9$, identifying
positive integers with pairs of columns $j \in \{1, \dots, 9\}$ and positive rows $i > 0$. -/
def posMatrixEquiv :
    {v : ℤ // 0 < v} ≃ {j : ℤ // 1 ≤ j ∧ j ≤ 9} × {i : ℤ // 0 < i} where
  toFun v := (⟨novemDigitalRoot v.1, novemDigitalRoot_mem_Icc v.1⟩, ⟨posRow v.1, posRow_pos v.2⟩)
  invFun p := ⟨decompressPos p.1.1 p.2.1, by
    rw [decompressPos_def]
    have hj := p.1.2
    have hi := p.2.2
    omega⟩
  left_inv v := by
    ext
    exact decompressPos_novemDigitalRoot_posRow v.1
  right_inv p := by
    rcases p with ⟨⟨j, hj1, hj9⟩, ⟨i, hi⟩⟩
    ext
    · exact novemDigitalRoot_decompressPos hj1 hj9
    · exact posRow_decompressPos hj1 hj9

@[simp]
theorem posMatrixEquiv_apply (v : {v : ℤ // 0 < v}) :
    posMatrixEquiv v =
      (⟨novemDigitalRoot v.1, novemDigitalRoot_mem_Icc v.1⟩,
        ⟨posRow v.1, posRow_pos v.2⟩) := by
  rfl

@[simp]
theorem posMatrixEquiv_symm_apply
    (p : {j : ℤ // 1 ≤ j ∧ j ≤ 9} × {i : ℤ // 0 < i}) :
    (posMatrixEquiv.symm p : ℤ) = decompressPos p.1.1 p.2.1 := by rfl

/-- Canonical coordinate equivalence for the negative sub-matrix $[V^-]$ of $E_\phi^9$, identifying
negative integers with pairs of columns $j \in \{-9, \dots, -1\}$ and positive rows $i > 0$. -/
def negMatrixEquiv :
    {v : ℤ // v < 0} ≃ {j : ℤ // -9 ≤ j ∧ j ≤ -1} × {i : ℤ // 0 < i} where
  toFun v := (⟨negNovemFloor v.1, negNovemFloor_mem_Icc v.1⟩, ⟨negRow v.1, negRow_pos v.2⟩)
  invFun p := ⟨decompressNeg p.1.1 p.2.1, by
    rw [decompressNeg_def]
    have hj := p.1.2
    have hi := p.2.2
    omega⟩
  left_inv v := by
    ext
    exact decompressNeg_negNovemFloor_negRow v.1
  right_inv p := by
    rcases p with ⟨⟨j, hj1, hj9⟩, ⟨i, hi⟩⟩
    ext
    · exact negNovemFloor_decompressNeg hj1 hj9
    · exact negRow_decompressNeg hj1 hj9

@[simp]
theorem negMatrixEquiv_apply (v : {v : ℤ // v < 0}) :
    negMatrixEquiv v =
      (⟨negNovemFloor v.1, negNovemFloor_mem_Icc v.1⟩,
        ⟨negRow v.1, negRow_pos v.2⟩) := by
  rfl

@[simp]
theorem negMatrixEquiv_symm_apply
    (p : {j : ℤ // -9 ≤ j ∧ j ≤ -1} × {i : ℤ // 0 < i}) :
    (negMatrixEquiv.symm p : ℤ) = decompressNeg p.1.1 p.2.1 := by rfl

/-- Every integer is reconstructed from its unified row index and signed digital root via
`matrixEntry`. -/
theorem matrixEntry_matrixRow_signedDigitalRoot (v : ℤ) :
    matrixEntry (matrixRow v) (signedDigitalRoot v) = v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [matrixRow_of_neg hv, signedDigitalRoot_of_neg hv,
      matrixEntry_of_neg _ (negNovemFloor_neg v), decompressNeg_negNovemFloor_negRow]
  · simp
  · rw [matrixRow_of_pos hv, signedDigitalRoot_of_pos hv,
      matrixEntry_of_pos _ (novemDigitalRoot_pos v), decompressPos_novemDigitalRoot_posRow]

/-- Every entry in column $j$ of the matrix $E_\phi^9$ belongs to the primal class `primalClass j`.
-/
theorem matrixEntry_mem_primalClass (i j : ℤ) : matrixEntry i j ∈ primalClass j := by
  rw [mem_primalClass_iff, Int.modEq_iff_dvd]
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · rw [matrixEntry_of_neg i hj, decompressNeg_def]
    refine ⟨-(i - 1), ?_⟩
    ring
  · simp
  · rw [matrixEntry_of_pos i hj, decompressPos_def]
    refine ⟨i - 1, ?_⟩
    ring

/-! ### Table 3 note and worked coordinate examples -/

/-- At row $i = 9$ and column $j = 2$ of $E_\phi^9$, the matrix entry is
$2 + 9 \cdot (9 - 1) = 74 \neq 72$. -/
theorem table3_row9_col2_eq_74 : matrixEntry 9 2 = 74 ∧ matrixEntry 9 2 ≠ 72 := by
  rw [matrixEntry_of_pos 9 (by omega), decompressPos_def]
  omega

/-- Coordinate representation and decompression of $178$ as $7_{20}$. -/
theorem example_coord_178 :
    signedDigitalRoot 178 = 7 ∧ matrixRow 178 = 20 ∧ decompressPos 7 20 = 178 := by
  rw [signedDigitalRoot_of_pos (by omega), novemDigitalRoot_eq_ediv,
    matrixRow_of_pos (by omega), posRow_eq_ediv, decompressPos_def]
  omega

/-- Coordinate representation and decompression of $157$ as $4_{18}$. -/
theorem example_coord_157 :
    signedDigitalRoot 157 = 4 ∧ matrixRow 157 = 18 ∧ decompressPos 4 18 = 157 := by
  rw [signedDigitalRoot_of_pos (by omega), novemDigitalRoot_eq_ediv,
    matrixRow_of_pos (by omega), posRow_eq_ediv, decompressPos_def]
  omega

/-- Coordinate representation and decompression of $293$ as $5_{33}$. -/
theorem example_coord_293 :
    signedDigitalRoot 293 = 5 ∧ matrixRow 293 = 33 ∧ decompressPos 5 33 = 293 := by
  rw [signedDigitalRoot_of_pos (by omega), novemDigitalRoot_eq_ediv,
    matrixRow_of_pos (by omega), posRow_eq_ediv, decompressPos_def]
  omega

/-- Coordinate representation and decompression of $359$ as $8_{40}$. -/
theorem example_coord_359 :
    signedDigitalRoot 359 = 8 ∧ matrixRow 359 = 40 ∧ decompressPos 8 40 = 359 := by
  rw [signedDigitalRoot_of_pos (by omega), novemDigitalRoot_eq_ediv,
    matrixRow_of_pos (by omega), posRow_eq_ediv, decompressPos_def]
  omega

/-- Coordinate representation and decompression of $999$ as $9_{111}$. -/
theorem example_coord_999 :
    signedDigitalRoot 999 = 9 ∧ matrixRow 999 = 111 ∧ decompressPos 9 111 = 999 := by
  rw [signedDigitalRoot_of_pos (by omega), novemDigitalRoot_eq_ediv,
    matrixRow_of_pos (by omega), posRow_eq_ediv, decompressPos_def]
  omega

end Papers.arxiv_2205_09212
