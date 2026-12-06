module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gora Adj, Jesús-Javier Chi-Domínguez,
   Víctor Mateu, Francisco Rodríguez-Henríquez, "Faulty isogenies: a new kind of leakage",
   arXiv:2202.04896v1, https://arxiv.org/abs/2202.04896. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2202_04896.Montgomery3Isogeny
public import Papers.arxiv_2202_04896.ProjectiveInvariant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum

/-!
# Table 1 (`tb:instances`), Order-3 Basis Classification, and Fault-Oracle Equivalence

This module formalizes the complete $6$-row / $18$-case Table 1 (`tb:instances`) trit-recovery
analysis of Section 3.2 (`subsec:faulty3`) and Remark 2, and establishes the geometric bridge
connecting any order-$3$ torsion basis $(P_3, Q_3)$ of $E[3]$ on $E : y^2 = x^3 + 6x^2 + x$
(over $\mathbb{F}_{p^2}$ with $p \equiv 11 \pmod{12}$, including all SIDH primes
$p = 2^{e_2} 3^{e_3} - 1$) to its unique `Table1Row`, exact $3$-isogeny codomain base-field
membership (`xisog3Coeff`), and projective real-part zeroing preservation (`zeroImag`).

## Main declarations

* `Table1Row`: the $6$ possible $\mathbb{F}_p$-membership patterns for
  $(Q_3, P_3, P_3 + Q_3, P_3 - Q_3)$ on $E : y^2 = x^3 + 6x^2 + x$.
* `existsUnique_table1Row_of_two_in_base`: any Boolean quadruple with two `true` entries maps to a
  unique `Table1Row`.
* `recoverTrit`, `recoverTrit_correct`, `recoverTrit_eq_of_one_query`: exact Table 1
  trit-recovery rule and completeness across all $18$ cases.
* `table1_one_query_count`, `table1_two_query_count`, `table1_row_average_queries`,
  `table1_average_queries`: exact query counts ($6$ single-query cases, $12$ two-query cases,
  expected $\frac{5}{3}$ queries per trit, Remark 2).
* `existsUnique_table1Row_of_orderThreeBasis`, `existsUnique_table1Row_of_orderThreeBasis_zmod`:
  geometric classification proving that for any $E[3]$-basis $(P_3, Q_3)$ on
  $E : y^2 = x^3 + 6x^2 + x$, the points $Q_3, P_3, P_3 + Q_3, P_3 - Q_3$ determine a unique
  `Table1Row` whose boolean indicators govern both `isBaseField (xisog3Coeff ...)` for first and
  second queries and projective `zeroImag` fault preservation (`lemma:curve`).

## Source correspondence

* `analysis.tex` (`subsec:faulty3`, `tb:instances`, Remark 2): all declarations in this module.
-/

public section

namespace Papers.arxiv_2202_04896

open WeierstrassCurve TauCeti.Montgomery QuadraticAlgebra

/-! ### Complete Table 1 (`tb:instances`) Combinatorial Structure -/

section Table1Combinatorial

/-- The 6 possible `𝔽_p`-membership patterns for the four order-3 points
`(Q₃, P₃, P₃ + Q₃, P₃ - Q₃)` on `E : y² = x³ + 6x² + x` (Table 1 / `tb:instances`),
reflecting the fact that exactly two of the four order-3 cyclic subgroups of `E[3]` have
`x`-coordinates in `𝔽_p` and two do not. -/
inductive Table1Row : Type
  /-- Row 1: `Q₃ ∈ 𝔽_p`, `P₃ ∈ 𝔽_p`, `P₃ + Q₃ ∉ 𝔽_p`, `P₃ - Q₃ ∉ 𝔽_p`. -/
  | qIn_pIn
  /-- Row 2: `Q₃ ∈ 𝔽_p`, `P₃ ∉ 𝔽_p`, `P₃ + Q₃ ∈ 𝔽_p`, `P₃ - Q₃ ∉ 𝔽_p`. -/
  | qIn_pAddIn
  /-- Row 3: `Q₃ ∈ 𝔽_p`, `P₃ ∉ 𝔽_p`, `P₃ + Q₃ ∉ 𝔽_p`, `P₃ - Q₃ ∈ 𝔽_p`. -/
  | qIn_pSubIn
  /-- Row 4: `Q₃ ∉ 𝔽_p`, `P₃ ∉ 𝔽_p`, `P₃ + Q₃ ∈ 𝔽_p`, `P₃ - Q₃ ∈ 𝔽_p`. -/
  | qOut_pOut
  /-- Row 5: `Q₃ ∉ 𝔽_p`, `P₃ ∈ 𝔽_p`, `P₃ + Q₃ ∉ 𝔽_p`, `P₃ - Q₃ ∈ 𝔽_p`. -/
  | qOut_pAddOut
  /-- Row 6: `Q₃ ∉ 𝔽_p`, `P₃ ∈ 𝔽_p`, `P₃ + Q₃ ∈ 𝔽_p`, `P₃ - Q₃ ∉ 𝔽_p`. -/
  | qOut_pSubOut
  deriving DecidableEq

attribute [nolint defsWithUnderscore] instDecidableEqTable1Row

/-- Equivalence between `Table1Row` and `Fin 6`. -/
@[nolint defsWithUnderscore]
def table1RowEquivFin6 : Table1Row ≃ Fin 6 where
  toFun
    | .qIn_pIn => 0
    | .qIn_pAddIn => 1
    | .qIn_pSubIn => 2
    | .qOut_pOut => 3
    | .qOut_pAddOut => 4
    | .qOut_pSubOut => 5
  invFun
    | 0 => .qIn_pIn
    | 1 => .qIn_pAddIn
    | 2 => .qIn_pSubIn
    | 3 => .qOut_pOut
    | 4 => .qOut_pAddOut
    | 5 => .qOut_pSubOut
  left_inv r := by cases r <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `Table1Row`. -/
@[nolint defsWithUnderscore]
instance : Fintype Table1Row :=
  Fintype.ofEquiv (Fin 6) table1RowEquivFin6.symm

/-- Whether the point `Q₃` has `x`-coordinate in `𝔽_p` for a given row of Table 1. -/
@[nolint defsWithUnderscore]
def Table1Row.qInBase : Table1Row → Bool
  | .qIn_pIn | .qIn_pAddIn | .qIn_pSubIn => true
  | .qOut_pOut | .qOut_pAddOut | .qOut_pSubOut => false

/-- Whether the candidate kernel `P₃ + [s] Q₃` (`s ∈ Fin 3`) has `x`-coordinate in `𝔽_p`
for a given row of Table 1 (first query `(P₃, Q₃, P₃ - Q₃)`). -/
@[nolint defsWithUnderscore]
def Table1Row.firstQuery (row : Table1Row) (s : Fin 3) : Bool :=
  match row, s with
  | .qIn_pIn, 0 => true
  | .qIn_pIn, 1 => false
  | .qIn_pIn, 2 => false
  | .qIn_pAddIn, 0 => false
  | .qIn_pAddIn, 1 => true
  | .qIn_pAddIn, 2 => false
  | .qIn_pSubIn, 0 => false
  | .qIn_pSubIn, 1 => false
  | .qIn_pSubIn, 2 => true
  | .qOut_pOut, 0 => false
  | .qOut_pOut, 1 => true
  | .qOut_pOut, 2 => true
  | .qOut_pAddOut, 0 => true
  | .qOut_pAddOut, 1 => false
  | .qOut_pAddOut, 2 => true
  | .qOut_pSubOut, 0 => true
  | .qOut_pSubOut, 1 => true
  | .qOut_pSubOut, 2 => false

/-- In every row of Table 1, exactly two of the four order-3 subgroups
`{Q₃, P₃, P₃ + Q₃, P₃ - Q₃}` lie in `𝔽_p`. -/
theorem table1Row_two_in_base (row : Table1Row) :
    (if row.qInBase then 1 else 0) +
    (if row.firstQuery 0 then 1 else 0) +
    (if row.firstQuery 1 then 1 else 0) +
    (if row.firstQuery 2 then 1 else 0) = 2 := by
  cases row <;> decide

/-- **Exhaustiveness of Table 1 (`tb:instances`)**: any four Boolean `𝔽_p`-membership indicators
`(bQ, b0, b1, b2)` for `(Q₃, P₃, P₃ + Q₃, P₃ - Q₃)` having exactly two `true` entries
corresponds to a unique `row : Table1Row`. -/
theorem existsUnique_table1Row_of_two_in_base (bQ b0 b1 b2 : Bool)
    (htwo : (if bQ then 1 else 0) + (if b0 then 1 else 0) +
      (if b1 then 1 else 0) + (if b2 then 1 else 0) = 2) :
    ∃! row : Table1Row,
      row.qInBase = bQ ∧ row.firstQuery 0 = b0 ∧ row.firstQuery 1 = b1 ∧
      row.firstQuery 2 = b2 := by
  cases bQ <;> cases b0 <;> cases b1 <;> cases b2 <;> simp at htwo
  · refine ⟨.qOut_pOut, by decide, fun r hr ↦ by
      cases r <;> simp_all [Table1Row.qInBase, Table1Row.firstQuery]⟩
  · refine ⟨.qOut_pAddOut, by decide, fun r hr ↦ by
      cases r <;> simp_all [Table1Row.qInBase, Table1Row.firstQuery]⟩
  · refine ⟨.qOut_pSubOut, by decide, fun r hr ↦ by
      cases r <;> simp_all [Table1Row.qInBase, Table1Row.firstQuery]⟩
  · refine ⟨.qIn_pSubIn, by decide, fun r hr ↦ by
      cases r <;> simp_all [Table1Row.qInBase, Table1Row.firstQuery]⟩
  · refine ⟨.qIn_pAddIn, by decide, fun r hr ↦ by
      cases r <;> simp_all [Table1Row.qInBase, Table1Row.firstQuery]⟩
  · refine ⟨.qIn_pIn, by decide, fun r hr ↦ by
      cases r <;> simp_all [Table1Row.qInBase, Table1Row.firstQuery]⟩

/-- Second query `(P₃ + Q₃, Q₃, P₃)`: when Bob runs with `P₃' = P₃ + Q₃`, the kernel is
`P₃' + [s] Q₃ = P₃ + [s + 1 mod 3] Q₃`. -/
@[nolint defsWithUnderscore]
def Table1Row.secondQuery (row : Table1Row) (s : Fin 3) : Bool :=
  row.firstQuery (s + 1)

/-- The unique trit in `{0, 1, 2}` whose `𝔽_p`-membership value is distinct from the other two
in the given row of Table 1. -/
@[nolint defsWithUnderscore]
def Table1Row.uniqueTrit : Table1Row → Fin 3
  | .qIn_pIn | .qOut_pOut => 0
  | .qIn_pAddIn | .qOut_pAddOut => 1
  | .qIn_pSubIn | .qOut_pSubOut => 2

/-- The oracle answer (`Bool`) that uniquely identifies `row.uniqueTrit` on the first query
(corresponding to `c_b = 1` in Algorithm 2). -/
@[nolint defsWithUnderscore]
def Table1Row.uniqueBit (row : Table1Row) : Bool :=
  row.firstQuery row.uniqueTrit

/-- Count `c_b` of elements in `{P₃, P₃ + Q₃, P₃ - Q₃}` with `𝔽_p`-membership equal to `b`
(lines 6–7 of Algorithm 2). -/
@[nolint defsWithUnderscore]
def Table1Row.countBit (row : Table1Row) (b : Bool) : ℕ :=
  (if row.firstQuery 0 == b then 1 else 0) +
  (if row.firstQuery 1 == b then 1 else 0) +
  (if row.firstQuery 2 == b then 1 else 0)

/-- The unique bit `row.uniqueBit` is characterized by `countBit row b = 1`. -/
theorem table1Row_countBit_eq_one_iff (row : Table1Row) (b : Bool) :
    row.countBit b = 1 ↔ b = row.uniqueBit := by
  cases row <;> cases b <;> decide

/-- **Deterministic trit-recovery rule (Table 1 / Algorithm 2 lines 8–22)**:
given the row `row`, the first oracle answer `b = firstQuery row s`, and (if needed) the second
oracle answer `b' = secondQuery row s`:
* if `countBit row b = 1`, return `row.uniqueTrit` (1 query);
* else if `countBit row b' = 1`, return `row.uniqueTrit - 1` (2 queries, as `s + 1 = uniqueTrit`);
* else return `row.uniqueTrit + 1` (the remaining trit by elimination, 2 queries). -/
@[nolint defsWithUnderscore]
def recoverTrit (row : Table1Row) (b b' : Bool) : Fin 3 :=
  if row.countBit b = 1 then
    row.uniqueTrit
  else if row.countBit b' = 1 then
    row.uniqueTrit - 1
  else
    row.uniqueTrit + 1

/-- Unfolding lemma for `recoverTrit`. -/
theorem recoverTrit_def (row : Table1Row) (b b' : Bool) :
    recoverTrit row b b' =
      if row.countBit b = 1 then row.uniqueTrit
      else if row.countBit b' = 1 then row.uniqueTrit - 1
      else row.uniqueTrit + 1 := by
  rfl

/-- Number of oracle queries used by `recoverTrit` in Table 1 for row `row` and secret trit `s`:
`1` if `countBit row (row.firstQuery s) = 1`, and `2` otherwise. -/
@[nolint defsWithUnderscore]
def table1QueryCount (row : Table1Row) (s : Fin 3) : ℕ :=
  if row.countBit (row.firstQuery s) = 1 then 1 else 2

/-- Unfolding lemma for `table1QueryCount`. -/
theorem table1QueryCount_def (row : Table1Row) (s : Fin 3) :
    table1QueryCount row s = if row.countBit (row.firstQuery s) = 1 then 1 else 2 := by
  rfl

/-- Every entry of Table 1 uses either `1` or `2` oracle queries. -/
theorem table1QueryCount_bounds (row : Table1Row) (s : Fin 3) :
    1 ≤ table1QueryCount row s ∧ table1QueryCount row s ≤ 2 := by
  rw [table1QueryCount_def]
  split_ifs <;> omega

/-- **Correctness of Table 1 trit recovery**: for every one of the 6 rows of Table 1 and every
secret trit `s ∈ {0, 1, 2}`, `recoverTrit` outputs `s` exactly. -/
theorem recoverTrit_correct (row : Table1Row) (s : Fin 3) :
    recoverTrit row (row.firstQuery s) (row.secondQuery s) = s := by
  cases row <;> fin_cases s <;> decide

/-- When `table1QueryCount row s = 1`, `recoverTrit` does not depend on the second query `b'`. -/
theorem recoverTrit_eq_of_one_query {row : Table1Row} {s : Fin 3}
    (h1 : table1QueryCount row s = 1) (b' : Bool) :
    recoverTrit row (row.firstQuery s) b' = s := by
  cases row <;> fin_cases s <;> cases b' <;> simp_all [table1QueryCount, recoverTrit,
    Table1Row.countBit, Table1Row.firstQuery, Table1Row.uniqueTrit]

/-- **Table 1 exact query counts (Remark 2)**:
across all `6 × 3 = 18` combinations `(row, s)` in Table 1, exactly `6` cases require `1` query
and `12` cases require `2` queries. -/
theorem table1_one_query_count :
    (Finset.univ.filter fun p : Table1Row × Fin 3 ↦ table1QueryCount p.1 p.2 = 1).card = 6 := by
  decide

/-- Across all `18` combinations in Table 1, exactly `12` cases require `2` queries. -/
theorem table1_two_query_count :
    (Finset.univ.filter fun p : Table1Row × Fin 3 ↦ table1QueryCount p.1 p.2 = 2).card = 12 := by
  decide

/-- **Remark 2 (`analysis.tex`, lines 204–210)**:
for every row of Table 1, if the secret trit `s` is uniformly distributed over `{0, 1, 2}`,
the expected number of oracle queries to recover `s` is `(1 + 2 + 2) / 3 = 5 / 3`. -/
theorem table1_row_average_queries (row : Table1Row) :
    ((∑ s : Fin 3, table1QueryCount row s : ℕ) : ℚ) / 3 = 5 / 3 := by
  have hsum : (∑ s : Fin 3, table1QueryCount row s) = 5 := by
    cases row <;> decide
  rw [hsum]
  norm_num

/-- Across all `18` entries of Table 1, the average number of queries is `30 / 18 = 5 / 3`. -/
theorem table1_average_queries :
    ((∑ p : Table1Row × Fin 3, table1QueryCount p.1 p.2 : ℕ) : ℚ) / 18 = 5 / 3 := by
  have hsum : (∑ p : Table1Row × Fin 3, table1QueryCount p.1 p.2) = 30 := by
    decide
  rw [hsum]
  norm_num

end Table1Combinatorial

/-! ### Geometric Bridge: Order-3 Basis on `y² = x³ + 6x² + x` to `Table1Row` and Fault Oracle -/

section GeometricTable1Bridge

private lemma count_true_pair_ne {α : Type*}
    {x₁ x₂ x₃ x₄ r₁ r₂ r₃ r₄ : α} {P : α → Bool}
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx14 : x₁ ≠ x₄)
    (hx23 : x₂ ≠ x₃) (hx24 : x₂ ≠ x₄) (hx34 : x₃ ≠ x₄)
    (hx1 : x₁ = r₁ ∨ x₁ = r₂ ∨ x₁ = r₃ ∨ x₁ = r₄)
    (hx2 : x₂ = r₁ ∨ x₂ = r₂ ∨ x₂ = r₃ ∨ x₂ = r₄)
    (hx3 : x₃ = r₁ ∨ x₃ = r₂ ∨ x₃ = r₃ ∨ x₃ = r₄)
    (hx4 : x₄ = r₁ ∨ x₄ = r₂ ∨ x₄ = r₃ ∨ x₄ = r₄)
    (hPr1 : P r₁ = true) (hPr2 : P r₂ = true)
    (hPr3 : P r₃ = false) (hPr4 : P r₄ = false) :
    (if P x₁ then 1 else 0) + (if P x₂ then 1 else 0) +
      (if P x₃ then 1 else 0) + (if P x₄ then 1 else 0) = 2 := by
  rcases hx1 with h1 | h1 | h1 | h1 <;>
  rcases hx2 with h2 | h2 | h2 | h2 <;>
  rcases hx3 with h3 | h3 | h3 | h3 <;>
  rcases hx4 with h4 | h4 | h4 | h4 <;>
  simp_all

private lemma fin3_val_nsmul {G : Type*} [AddCommGroup G] {P : G} (hP3 : (3 : ℕ) • P = 0)
    (a b : Fin 3) :
    (a + b).val • P = a.val • P + b.val • P := by
  fin_cases a <;> fin_cases b
  · simp
  · simp
  · simp
  · simp
  · change (2 : ℕ) • P = (1 : ℕ) • P + (1 : ℕ) • P
    rw [← add_nsmul]
  · have hsum : (1 + 2 : ℕ) • P = 0 := hP3
    rw [add_nsmul] at hsum
    change (0 : ℕ) • P = (1 : ℕ) • P + (2 : ℕ) • P
    rw [zero_nsmul]
    exact hsum.symm
  · simp
  · have hsum : (2 + 1 : ℕ) • P = 0 := hP3
    rw [add_nsmul] at hsum
    change (0 : ℕ) • P = (2 : ℕ) • P + (1 : ℕ) • P
    rw [zero_nsmul]
    exact hsum.symm
  · have h4 : (2 + 2 : ℕ) • P = (1 : ℕ) • P := by
      calc (2 + 2 : ℕ) • P = (3 + 1 : ℕ) • P := by norm_num
        _ = 3 • P + 1 • P := add_nsmul P 3 1
        _ = 0 + 1 • P := by rw [hP3]
        _ = 1 • P := zero_add _
    change (1 : ℕ) • P = (2 : ℕ) • P + (2 : ℕ) • P
    rw [← add_nsmul]
    exact h4.symm

private lemma fin3_neg_val_nsmul {G : Type*} [AddCommGroup G] {P : G} (hP3 : (3 : ℕ) • P = 0)
    (a : Fin 3) :
    (-a).val • P = -(a.val • P) := by
  fin_cases a
  · simp
  · apply eq_neg_of_add_eq_zero_left
    change 2 • P + 1 • P = 0
    rw [← add_nsmul]
    exact hP3
  · apply eq_neg_of_add_eq_zero_left
    change 1 • P + 2 • P = 0
    rw [← add_nsmul]
    exact hP3

private lemma distinct_xCoord_of_orderThreeBasis {L : Type*} [Field L] [DecidableEq L]
    {A : L} {P Q : (model A 1).toAffine.Point}
    (hP3 : (3 : ℕ) • P = 0) (hQ3 : (3 : ℕ) • Q = 0)
    (hindep : ∀ a b : Fin 3, a.val • P + b.val • Q = 0 → a = 0 ∧ b = 0)
    {a₁ b₁ a₂ b₂ : Fin 3}
    (hnz1 : (a₁, b₁) ≠ (0, 0)) (hnz2 : (a₂, b₂) ≠ (0, 0))
    (hneq : (a₁, b₁) ≠ (a₂, b₂)) (hneg : (a₁, b₁) ≠ (-a₂, -b₂)) :
    Affine.Point.xCoord (a₁.val • P + b₁.val • Q) ≠
      Affine.Point.xCoord (a₂.val • P + b₂.val • Q) := by
  intro hx
  have hp1 : a₁.val • P + b₁.val • Q ≠ 0 := by
    intro h0
    obtain ⟨ha, hb⟩ := hindep a₁ b₁ h0
    exact hnz1 (Prod.ext ha hb)
  have hp2 : a₂.val • P + b₂.val • Q ≠ 0 := by
    intro h0
    obtain ⟨ha, hb⟩ := hindep a₂ b₂ h0
    exact hnz2 (Prod.ext ha hb)
  rcases Affine.Point.eq_or_eq_neg_of_xCoord_eq hp1 hp2 hx with heq | heq
  · have hsum : (a₁ + -a₂).val • P + (b₁ + -b₂).val • Q = 0 := by
      rw [fin3_val_nsmul hP3, fin3_val_nsmul hQ3, fin3_neg_val_nsmul hP3, fin3_neg_val_nsmul hQ3]
      calc (a₁.val • P + -(a₂.val • P)) + (b₁.val • Q + -(b₂.val • Q))
          = (a₁.val • P + b₁.val • Q) - (a₂.val • P + b₂.val • Q) := by abel
        _ = 0 := sub_eq_zero.mpr heq
    obtain ⟨ha, hb⟩ := hindep (a₁ + -a₂) (b₁ + -b₂) hsum
    have ha' : a₁ = a₂ := sub_eq_zero.mp (by simpa [sub_eq_add_neg] using ha)
    have hb' : b₁ = b₂ := sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hb)
    exact hneq (Prod.ext ha' hb')
  · have hsum : (a₁ + a₂).val • P + (b₁ + b₂).val • Q = 0 := by
      rw [fin3_val_nsmul hP3, fin3_val_nsmul hQ3]
      calc (a₁.val • P + a₂.val • P) + (b₁.val • Q + b₂.val • Q)
          = (a₁.val • P + b₁.val • Q) + (a₂.val • P + b₂.val • Q) := by abel
        _ = 0 := add_eq_zero_iff_eq_neg.mpr heq
    obtain ⟨ha, hb⟩ := hindep (a₁ + a₂) (b₁ + b₂) hsum
    have ha' : a₁ = -a₂ := add_eq_zero_iff_eq_neg.mp ha
    have hb' : b₁ = -b₂ := add_eq_zero_iff_eq_neg.mp hb
    exact hneg (Prod.ext ha' hb')

/-- **Geometric classification of an order-3 basis on `E : y² = x³ + 6x² + x`** (`subsec:faulty3`,
`tb:instances`): over any field `QuadExt K` satisfying the general prime-$11\pmod{12}$ axioms
(`-1` non-square, `2, 3, 7 ≠ 0`, `3` a square, every element `±` a square), any pair `(P₃, Q₃)`
generating `E[3]` determines a **unique** `row : Table1Row` such that:
1. `row.qInBase = true ↔ isBaseField (xCoord Q₃)`;
2. for every secret trit `s : Fin 3`, `row.firstQuery s = true` iff `xCoord (P₃ + [s] Q₃) ∈ K`,
   iff the 3-isogeny codomain `xisog3Coeff 6 (xCoord (P₃ + [s] Q₃)) ∈ K`, iff any projective
   representation `(a + ib : c + id)` (`a ≠ c`) of that codomain is invariant under imaginary-part
   zeroing (`zeroImag`);
3. and symmetrically `row.secondQuery s = true` governs `(P₃ + Q₃) + [s] Q₃ = P₃ + [s + 1] Q₃`. -/
theorem existsUnique_table1Row_of_orderThreeBasis {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h7 : (7 : K) ≠ 0)
    (h3sq : IsSquare (3 : K))
    (hor : ∀ a : K, IsSquare a ∨ IsSquare (-a))
    [Fact (¬ IsSquare (-1 : K))]
    {P₃ Q₃ : (model (algebraMap K (QuadExt K) 6) 1).toAffine.Point}
    (hP3 : (3 : ℕ) • P₃ = 0) (hQ3 : (3 : ℕ) • Q₃ = 0)
    (hindep : ∀ a b : Fin 3, a.val • P₃ + b.val • Q₃ = 0 → a = 0 ∧ b = 0) :
    let A6 : QuadExt K := algebraMap K (QuadExt K) 6
    ∃! row : Table1Row,
      (row.qInBase = true ↔ isBaseField (Affine.Point.xCoord Q₃)) ∧
      (∀ s : Fin 3,
        (row.firstQuery s = true ↔
          isBaseField (Affine.Point.xCoord (P₃ + s.val • Q₃))) ∧
        (row.firstQuery s = true ↔
          isBaseField (xisog3Coeff A6 (Affine.Point.xCoord (P₃ + s.val • Q₃)))) ∧
        (row.secondQuery s = true ↔
          isBaseField (Affine.Point.xCoord ((P₃ + Q₃) + s.val • Q₃))) ∧
        (row.secondQuery s = true ↔
          isBaseField (xisog3Coeff A6 (Affine.Point.xCoord ((P₃ + Q₃) + s.val • Q₃)))) ∧
        (∀ a b c d : K, a ≠ c →
          projCoeffToAffine (⟨a, b⟩ : QuadExt K) ⟨c, d⟩ =
            xisog3Coeff A6 (Affine.Point.xCoord (P₃ + s.val • Q₃)) →
          (row.firstQuery s = true ↔
            projCoeffToAffine (zeroImag (⟨a, b⟩ : QuadExt K)) (zeroImag ⟨c, d⟩) =
              projCoeffToAffine (⟨a, b⟩ : QuadExt K) ⟨c, d⟩))) := by
  classical
  have hnsq : ¬ IsSquare (-1 : K) := Fact.out
  have h2' : (2 : QuadExt K) ≠ 0 := by
    intro h
    exact h2 (by simpa using congr_arg QuadraticAlgebra.re h)
  let A6 : QuadExt K := algebraMap K (QuadExt K) 6
  let xQ : QuadExt K := Affine.Point.xCoord Q₃
  let x0 : QuadExt K := Affine.Point.xCoord (P₃ + (0 : Fin 3).val • Q₃)
  let x1 : QuadExt K := Affine.Point.xCoord (P₃ + (1 : Fin 3).val • Q₃)
  let x2 : QuadExt K := Affine.Point.xCoord (P₃ + (2 : Fin 3).val • Q₃)
  have hxQ_eq : xQ = Affine.Point.xCoord ((0 : Fin 3).val • P₃ + (1 : Fin 3).val • Q₃) := by
    simp [xQ]
  have hx0_eq : x0 = Affine.Point.xCoord ((1 : Fin 3).val • P₃ + (0 : Fin 3).val • Q₃) := by
    simp [x0]
  have hx1_eq : x1 = Affine.Point.xCoord ((1 : Fin 3).val • P₃ + (1 : Fin 3).val • Q₃) := by
    simp [x1]
  have hx2_eq : x2 = Affine.Point.xCoord ((1 : Fin 3).val • P₃ + (2 : Fin 3).val • Q₃) := by
    simp [x2]
  have hQ_ne : Q₃ ≠ 0 := by
    intro h0
    have := hindep 0 1 (by simpa using h0)
    exact absurd this.2 (by decide)
  have hpt_ne : ∀ s : Fin 3, P₃ + s.val • Q₃ ≠ 0 := by
    intro s hs
    have h0 := hindep 1 s (by rw [Fin.val_one, one_nsmul]; exact hs)
    exact absurd h0.1 (by decide)
  have hQ_root : threeTorsionEval A6 xQ = 0 :=
    (threeTorsionEval_eq_zero_of_three_nsmul_eq_zero h2' hQ_ne hQ3).1
  have hs_root : ∀ s : Fin 3, threeTorsionEval A6 (Affine.Point.xCoord (P₃ + s.val • Q₃)) = 0 := by
    intro s
    have h3s : (3 : ℕ) • (P₃ + s.val • Q₃) = 0 := by
      rw [nsmul_add, hP3, zero_add, ← mul_nsmul', mul_comm 3 s.val, mul_nsmul', hQ3, nsmul_zero]
    exact (threeTorsionEval_eq_zero_of_three_nsmul_eq_zero h2' (hpt_ne s) h3s).1
  have hxQ0 : xQ ≠ x0 := by
    rw [hxQ_eq, hx0_eq]
    exact distinct_xCoord_of_orderThreeBasis hP3 hQ3 hindep
      (by decide) (by decide) (by decide) (by decide)
  have hxQ1 : xQ ≠ x1 := by
    rw [hxQ_eq, hx1_eq]
    exact distinct_xCoord_of_orderThreeBasis hP3 hQ3 hindep
      (by decide) (by decide) (by decide) (by decide)
  have hxQ2 : xQ ≠ x2 := by
    rw [hxQ_eq, hx2_eq]
    exact distinct_xCoord_of_orderThreeBasis hP3 hQ3 hindep
      (by decide) (by decide) (by decide) (by decide)
  have hx01 : x0 ≠ x1 := by
    rw [hx0_eq, hx1_eq]
    exact distinct_xCoord_of_orderThreeBasis hP3 hQ3 hindep
      (by decide) (by decide) (by decide) (by decide)
  have hx02 : x0 ≠ x2 := by
    rw [hx0_eq, hx2_eq]
    exact distinct_xCoord_of_orderThreeBasis hP3 hQ3 hindep
      (by decide) (by decide) (by decide) (by decide)
  have hx12 : x1 ≠ x2 := by
    rw [hx1_eq, hx2_eq]
    exact distinct_xCoord_of_orderThreeBasis hP3 hQ3 hindep
      (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r₁, r₂, r₃, r₄, -, -, -, -, -, -, hb1, hb2, hb3, hb4, hroots⟩ :=
    threeTorsion_six_two_in_base_two_out hnsq h2 h3 h3sq hor
  let inBaseB : QuadExt K → Bool := fun x ↦ decide (isBaseField x)
  have htwo_prop : (if inBaseB xQ then 1 else 0) + (if inBaseB x0 then 1 else 0) +
      (if inBaseB x1 then 1 else 0) + (if inBaseB x2 then 1 else 0) = 2 := by
    refine count_true_pair_ne (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (r₄ := r₄)
      hxQ0 hxQ1 hxQ2 hx01 hx02 hx12 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact (hroots xQ).mp hQ_root
    · exact (hroots x0).mp (hs_root 0)
    · exact (hroots x1).mp (hs_root 1)
    · exact (hroots x2).mp (hs_root 2)
    · simp [inBaseB, hb1]
    · simp [inBaseB, hb2]
    · simp [inBaseB, hb3]
    · simp [inBaseB, hb4]
  obtain ⟨row, ⟨hq, h0, h1, h2_row⟩, huniq⟩ :=
    existsUnique_table1Row_of_two_in_base (inBaseB xQ) (inBaseB x0) (inBaseB x1) (inBaseB x2)
      htwo_prop
  have hsecond_pt : ∀ s : Fin 3, (P₃ + Q₃) + s.val • Q₃ = P₃ + (s + 1).val • Q₃ := by
    intro s
    have hs1 : (s + 1).val • Q₃ = s.val • Q₃ + (1 : Fin 3).val • Q₃ := fin3_val_nsmul hQ3 s 1
    rw [hs1, Fin.val_one, one_nsmul]
    abel
  refine ⟨row, ⟨?_, fun s ↦ ?_⟩, ?_⟩
  · simp [hq, inBaseB, xQ]
  · have hfirst_s : row.firstQuery s = inBaseB (Affine.Point.xCoord (P₃ + s.val • Q₃)) := by
      fin_cases s <;> simp [h0, h1, h2_row, x0, x1, x2]
    have hfirst_iff :
        row.firstQuery s = true ↔ isBaseField (Affine.Point.xCoord (P₃ + s.val • Q₃)) := by
      rw [hfirst_s]
      simp [inBaseB]
    have hcod_iff :
        row.firstQuery s = true ↔
          isBaseField (xisog3Coeff A6 (Affine.Point.xCoord (P₃ + s.val • Q₃))) := by
      rw [hfirst_iff, isBaseField_xisog3Coeff_iff_of_A_eq_six hnsq h2 h3 h7 (hs_root s)]
    have hsec_first :
        row.secondQuery s = true ↔ row.firstQuery (s + 1) = true := by
      rfl
    have hsec_x_iff :
        row.secondQuery s = true ↔
          isBaseField (Affine.Point.xCoord ((P₃ + Q₃) + s.val • Q₃)) := by
      rw [hsecond_pt s, hsec_first]
      have hfirst_succ :
          row.firstQuery (s + 1) = inBaseB (Affine.Point.xCoord (P₃ + (s + 1).val • Q₃)) := by
        fin_cases s <;> simp [h0, h1, h2_row, x0, x1, x2]
      rw [hfirst_succ]
      simp [inBaseB]
    have hsec_cod_iff :
        row.secondQuery s = true ↔
          isBaseField (xisog3Coeff A6 (Affine.Point.xCoord ((P₃ + Q₃) + s.val • Q₃))) := by
      rw [hsec_x_iff, hsecond_pt s,
        isBaseField_xisog3Coeff_iff_of_A_eq_six hnsq h2 h3 h7 (hs_root (s + 1))]
    refine ⟨hfirst_iff, hcod_iff, hsec_x_iff, hsec_cod_iff, ?_⟩
    intro a b c d hac hproj
    have hbase_eq :
        isBaseField (projCoeffToAffine (⟨a, b⟩ : QuadExt K) ⟨c, d⟩) ↔
          projCoeffToAffine (zeroImag (⟨a, b⟩ : QuadExt K)) (zeroImag ⟨c, d⟩) =
            projCoeffToAffine (⟨a, b⟩ : QuadExt K) ⟨c, d⟩ := by
      have hne : (⟨a, b⟩ : QuadExt K) ≠ ⟨c, d⟩ := by
        intro heq
        exact hac (congr_arg QuadraticAlgebra.re heq)
      rw [isBaseField_projCoeffToAffine_iff a b c d h2 hne,
        projCoeffToAffine_realPart_eq_iff a b c d h2 hac]
    rw [hcod_iff, ← hproj]
    exact hbase_eq
  · intro row' hrow'
    apply huniq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact hrow'.1
    · rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact (hrow'.2 0).1
    · rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact (hrow'.2 1).1
    · rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact (hrow'.2 2).1

/-- **Prime-field specialization of `existsUnique_table1Row_of_orderThreeBasis`**:
for any prime `p ≡ 11 (mod 12)` (e.g. every SIDH prime `p = 2^{e_2} 3^{e_3} - 1`), any
order-3 torsion basis `(P₃, Q₃)` of `E : y² = x³ + 6x² + x` over `QuadExt (ZMod p)` classifies
uniquely into one of the 6 rows of Table 1 (`tb:instances`). -/
theorem existsUnique_table1Row_of_orderThreeBasis_zmod {p : ℕ} [Fact p.Prime]
    (hp : p % 12 = 11)
    [Fact (¬ IsSquare (-1 : ZMod p))]
    {P₃ Q₃ : (model (algebraMap (ZMod p) (QuadExt (ZMod p)) 6) 1).toAffine.Point}
    (hP3 : (3 : ℕ) • P₃ = 0) (hQ3 : (3 : ℕ) • Q₃ = 0)
    (hindep : ∀ a b : Fin 3, a.val • P₃ + b.val • Q₃ = 0 → a = 0 ∧ b = 0) :
    let A6 : QuadExt (ZMod p) := algebraMap (ZMod p) (QuadExt (ZMod p)) 6
    ∃! row : Table1Row,
      (row.qInBase = true ↔ isBaseField (Affine.Point.xCoord Q₃)) ∧
      (∀ s : Fin 3,
        (row.firstQuery s = true ↔
          isBaseField (Affine.Point.xCoord (P₃ + s.val • Q₃))) ∧
        (row.firstQuery s = true ↔
          isBaseField (xisog3Coeff A6 (Affine.Point.xCoord (P₃ + s.val • Q₃)))) ∧
        (row.secondQuery s = true ↔
          isBaseField (Affine.Point.xCoord ((P₃ + Q₃) + s.val • Q₃))) ∧
        (row.secondQuery s = true ↔
          isBaseField (xisog3Coeff A6 (Affine.Point.xCoord ((P₃ + Q₃) + s.val • Q₃))))) := by
  have hnsq_neg1 : ¬ IsSquare (-1 : ZMod p) := Fact.out
  have hp_gt3 : 3 < p := by omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p), Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by decide) hd
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p), Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by decide) hd
    omega
  have h7 : (7 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p), Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd with h1 | h7'
    · have : 1 < p := (Fact.out : Nat.Prime p).one_lt; omega
    · omega
  have hp3 : p % 4 = 3 := by omega
  have hpne3 : p ≠ 3 := by omega
  have h3sq : IsSquare (3 : ZMod p) := by
    rw [← Nat.cast_ofNat (R := ZMod p),
      ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hp3 (by decide) hpne3]
    have hp_mod3 : (p : ZMod 3) = 2 := by
      have : p % 3 = 2 := by omega
      rw [← ZMod.natCast_mod p 3, this]
      rfl
    rw [hp_mod3]
    decide
  have hneg1_ne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hor : ∀ a : ZMod p, IsSquare a ∨ IsSquare (-a) := by
    intro a
    by_cases ha : a = 0
    · left; subst ha; exact ⟨0, by simp⟩
    · by_cases hsq : IsSquare a
      · exact Or.inl hsq
      · right
        have hq_a : quadraticChar (ZMod p) a = -1 := by
          rcases quadraticChar_dichotomy ha with h1 | hm1
          · exact absurd ((quadraticChar_one_iff_isSquare ha).mp h1) hsq
          · exact hm1
        have hq_neg1 : quadraticChar (ZMod p) (-1) = -1 := by
          rcases quadraticChar_dichotomy hneg1_ne with h1 | hm1
          · exact absurd ((quadraticChar_one_iff_isSquare hneg1_ne).mp h1) hnsq_neg1
          · exact hm1
        have hq_neg : quadraticChar (ZMod p) (-a) = 1 := by
          rw [neg_eq_neg_one_mul, map_mul, hq_neg1, hq_a]
          norm_num
        exact (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr ha)).mp hq_neg
  obtain ⟨row, hrow, huniq⟩ :=
    existsUnique_table1Row_of_orderThreeBasis h2 h3 h7 h3sq hor hP3 hQ3 hindep
  classical
  refine ⟨row, ⟨hrow.1, fun s ↦ ⟨(hrow.2 s).1, (hrow.2 s).2.1, (hrow.2 s).2.2.1,
    (hrow.2 s).2.2.2.1⟩⟩, ?_⟩
  intro row' hrow'
  apply huniq
  refine ⟨hrow'.1, fun s ↦ ⟨(hrow'.2 s).1, (hrow'.2 s).2.1, (hrow'.2 s).2.2.1,
    (hrow'.2 s).2.2.2, ?_⟩⟩
  intro a b c d hac hproj
  have hbase_eq :
      isBaseField (projCoeffToAffine (⟨a, b⟩ : QuadExt (ZMod p)) ⟨c, d⟩) ↔
        projCoeffToAffine (zeroImag (⟨a, b⟩ : QuadExt (ZMod p))) (zeroImag ⟨c, d⟩) =
          projCoeffToAffine (⟨a, b⟩ : QuadExt (ZMod p)) ⟨c, d⟩ := by
    have hne : (⟨a, b⟩ : QuadExt (ZMod p)) ≠ ⟨c, d⟩ := by
      intro heq
      exact hac (congr_arg QuadraticAlgebra.re heq)
    rw [isBaseField_projCoeffToAffine_iff a b c d h2 hne,
      projCoeffToAffine_realPart_eq_iff a b c d h2 hac]
  rw [(hrow'.2 s).2.1, ← hproj]
  exact hbase_eq

end GeometricTable1Bridge

end Papers.arxiv_2202_04896
