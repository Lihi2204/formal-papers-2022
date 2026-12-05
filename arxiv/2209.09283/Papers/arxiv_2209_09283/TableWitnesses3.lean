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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2209_09283.ClassNumberCert
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Tactic.IntervalCases

/-!
# Class-number-3 and small-index Dedekind zeta witnesses

This module provides explicit small-index Dedekind zeta coefficient evaluators (`a_1, …, a_7`) and
certifies all concrete real quadratic fields of class number `h_d = 3` needed for Section 2.2
(`d = 229`), Section 3.1 (`\label{tab:g123}`), and the smaller-radicand witnesses `d = 443` and
`d = 223` of *Machine learning class numbers of real quadratic fields* (`arXiv:2209.09283v1`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2209.09283».kroneckerSmallPrime`,
  `Papers.«arxiv-2209.09283».zetaCoeffQuadSmall`,
  `Papers.«arxiv-2209.09283».zetaCoeffQuad_eq_zetaCoeffQuadSmall`,
  `Papers.«arxiv-2209.09283».table1Cell_of_check`.
* `Papers.«arxiv-2209.09283».table1H3Entries`,
  `Papers.«arxiv-2209.09283».table1_h3_witnesses`,
  and individual `squarefree_<d>` / `classNumberQuad_<d>` theorems for all `h_d = 3` witnesses.
* `Papers.«arxiv-2209.09283».ramifiedPrimes_quadField_229`,
  `Papers.«arxiv-2209.09283».ncard_ramifiedPrimes_quadField_229`.

## Source correspondence

* `MLCN.tex` (`arXiv:2209.09283v1`), Section 2.2 (line 308) and
  Section 3.1 (`\label{tab:g123}`, lines 439–450).

## Formalization notes

* In `\label{tab:g123}` (`MLCN.tex` line 449, `arXiv:2209.09283v1`), the `h_d = 3` cell `(2, 2, 2)`
  prints the fundamental discriminant `316 = 4 · 79` in place of its square-free radicand `d = 79`,
  and cells `(0, 2, 0)` and `(2, 2, 0)` list minimal-discriminant representatives `473` and `733`
  whereas `d = 443` and `d = 223` are smaller by radicand (`README.md#formalization-notes`).
-/

public section

open NumberField TauCeti

namespace Papers.arxiv_2209_09283

/-! ### Explicit small-index Kronecker symbols and `zetaCoeffQuad` evaluation -/

/-- Explicit modular formula for `χ_D(p)` at `p ∈ {2, 3, 5, 7}`. -/
@[expose] def kroneckerSmallPrime (D : ℤ) : ℕ → ℤ
  | 2 => if D % 2 == 0 then 0 else if D % 8 == 1 || D % 8 == 7 then 1 else -1
  | 3 => if D % 3 == 0 then 0 else if D % 3 == 1 then 1 else -1
  | 5 => if D % 5 == 0 then 0 else if D % 5 == 1 || D % 5 == 4 then 1 else -1
  | 7 => if D % 7 == 0 then 0 else if D % 7 == 1 || D % 7 == 2 || D % 7 == 4 then 1 else -1
  | _ => 0

local instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma kroneckerSym_two_eq (D : ℤ) : kroneckerSym D (2 : ℕ) = kroneckerSmallPrime D 2 := by
  change kroneckerSym D 2 = kroneckerSmallPrime D 2
  rw [kroneckerSym_two_right, ZMod.χ₈_int_eq_if_mod_eight, kroneckerSmallPrime,
    (Int.emod_emod_of_dvd D (by norm_num : (2 : ℤ) ∣ 8)).symm]
  have := Int.emod_nonneg D (by norm_num : (8 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos D (by norm_num : (0 : ℤ) < 8)
  interval_cases (D % 8) <;> decide

private lemma kroneckerSym_odd_eq (D : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h : legendreSym p (D % p) = kroneckerSmallPrime D p) :
    kroneckerSym D (p : ℕ) = kroneckerSmallPrime D p := by
  rw [kroneckerSym_eq_legendreSym D p hp2, legendreSym.mod, h]

private lemma kroneckerSym_three_eq (D : ℤ) : kroneckerSym D (3 : ℕ) = kroneckerSmallPrime D 3 :=
  kroneckerSym_odd_eq D (by decide) (by
    have := Int.emod_nonneg D (by norm_num : (3 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos D (by norm_num : (0 : ℤ) < 3)
    rw [kroneckerSmallPrime]; interval_cases (D % 3) <;> decide)

private lemma kroneckerSym_five_eq (D : ℤ) : kroneckerSym D (5 : ℕ) = kroneckerSmallPrime D 5 :=
  kroneckerSym_odd_eq D (by decide) (by
    have := Int.emod_nonneg D (by norm_num : (5 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos D (by norm_num : (0 : ℤ) < 5)
    rw [kroneckerSmallPrime]; interval_cases (D % 5) <;> decide)

private lemma kroneckerSym_seven_eq (D : ℤ) : kroneckerSym D (7 : ℕ) = kroneckerSmallPrime D 7 :=
  kroneckerSym_odd_eq D (by decide) (by
    have := Int.emod_nonneg D (by norm_num : (7 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos D (by norm_num : (0 : ℤ) < 7)
    rw [kroneckerSmallPrime]; interval_cases (D % 7) <;> decide)

/-- Kernel-exposed evaluation of `zetaCoeffQuad d n` for `1 ≤ n ≤ 7`. -/
@[expose] def zetaCoeffQuadSmall (d : ℤ) : ℕ → ℤ
  | 1 => 1
  | 2 => 1 + kroneckerSmallPrime (quadDiscExplicit d) 2
  | 3 => 1 + kroneckerSmallPrime (quadDiscExplicit d) 3
  | 4 => 1 + kroneckerSmallPrime (quadDiscExplicit d) 2 +
      kroneckerSmallPrime (quadDiscExplicit d) 2 ^ 2
  | 5 => 1 + kroneckerSmallPrime (quadDiscExplicit d) 5
  | 6 => (1 + kroneckerSmallPrime (quadDiscExplicit d) 2) *
      (1 + kroneckerSmallPrime (quadDiscExplicit d) 3)
  | 7 => 1 + kroneckerSmallPrime (quadDiscExplicit d) 7
  | _ => 0

/-- Agreement between `zetaCoeffQuad d n` and `zetaCoeffQuadSmall d n` for `1 ≤ n ≤ 7`. -/
theorem zetaCoeffQuad_eq_zetaCoeffQuadSmall (d : ℤ) {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7) :
    zetaCoeffQuad d n = zetaCoeffQuadSmall d n := by
  have hD := quadDisc_eq_explicit d; interval_cases n
  · exact zetaCoeffQuad_one d
  · rw [zetaCoeffQuad_prime d Nat.prime_two, kroneckerSym_two_eq, zetaCoeffQuadSmall, hD]
  · rw [zetaCoeffQuad_prime d Nat.prime_three, kroneckerSym_three_eq, zetaCoeffQuadSmall, hD]
  · rw [show (4 : ℕ) = 2 ^ 2 from rfl, zetaCoeffQuad_prime_sq d Nat.prime_two,
      kroneckerSym_two_eq, hD]; rfl
  · rw [zetaCoeffQuad_prime d (by decide), kroneckerSym_five_eq, zetaCoeffQuadSmall, hD]
  · rw [show (6 : ℕ) = 2 * 3 from rfl, zetaCoeffQuad_mul_of_coprime d (by decide),
      zetaCoeffQuad_prime d Nat.prime_two, zetaCoeffQuad_prime d Nat.prime_three,
      kroneckerSym_two_eq, kroneckerSym_three_eq, hD]; rfl
  · rw [zetaCoeffQuad_prime d (by decide), kroneckerSym_seven_eq, zetaCoeffQuadSmall, hD]

/-- Combined computable certificate for `(d, h, (a_3, a_5, a_7))`. -/
@[expose] def checkTable1Cell (d : ℕ) (ps : List ℕ) (h : ℕ) (v : ℤ × ℤ × ℤ)
    (decomp : GaussCycleDecomposition) : Bool :=
  checkQuadWitness d ps h decomp && (zetaCoeffQuadSmall d 3 == v.1) &&
    (zetaCoeffQuadSmall d 5 == v.2.1) && (zetaCoeffQuadSmall d 7 == v.2.2)

/-- Extracts `Squarefree (d : ℤ) ∧ classNumberQuad d = h ∧ (a_3, a_5, a_7) = v` from
`checkTable1Cell`. -/
theorem table1Cell_of_check (d : ℕ) (ps : List ℕ) (h : ℕ) (v : ℤ × ℤ × ℤ)
    (decomp : GaussCycleDecomposition) (hc : checkTable1Cell d ps h v decomp = true) :
    Squarefree (d : ℤ) ∧ classNumberQuad d = h ∧
      (zetaCoeffQuad d 3, zetaCoeffQuad d 5, zetaCoeffQuad d 7) = v := by
  rcases v with ⟨v1, v2, v3⟩
  simp only [checkTable1Cell, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨hw, h3⟩, h5⟩, h7⟩ := hc
  obtain ⟨hsf, hcl⟩ := quadWitness_of_check d ps h decomp hw
  refine ⟨hsf, hcl, ?_⟩
  rw [zetaCoeffQuad_eq_zetaCoeffQuadSmall d (by decide) (by decide), h3,
    zetaCoeffQuad_eq_zetaCoeffQuadSmall d (by decide) (by decide), h5,
    zetaCoeffQuad_eq_zetaCoeffQuadSmall d (by decide) (by decide), h7]

/-! ### Concrete `h_d = 3` Gauss-cycle certificates -/

/-- Square-freeness, `h_{257} = 3`, and `(a_3, a_5, a_7) = (0, 0, 0)` for `d = 257`. -/
theorem table1_h3_cell_257 : Squarefree (257 : ℤ) ∧ classNumberQuad 257 = 3 ∧
    (zetaCoeffQuad 257 3, zetaCoeffQuad 257 5, zetaCoeffQuad 257 7) = (0, 0, 0) :=
  table1Cell_of_check 257 [257] 3 (0, 0, 0) ⟨16, [(1, [(2, 6)]), (3, [(2, 1), (31, 1)]), (5,
    [(2, 1), (29, 1)]), (7, [(2, 2), (13, 1)]), (9, [(2, 2), (11, 1)]), (11, [(2, 1), (17, 1)]),
    (13, [(2, 1), (11, 1)]), (15, [(2, 3)])], [[⟨1, 15, -8⟩, ⟨-8, 1, 8⟩, ⟨8, 15, -1⟩, ⟨-1, 15,
    8⟩, ⟨8, 1, -8⟩, ⟨-8, 15, 1⟩], [⟨-11, 9, 4⟩, ⟨4, 15, -2⟩, ⟨-2, 13, 11⟩, ⟨11, 9, -4⟩, ⟨-4, 15,
    2⟩, ⟨2, 13, -11⟩], [⟨-11, 13, 2⟩, ⟨2, 15, -4⟩, ⟨-4, 9, 11⟩, ⟨11, 13, -2⟩, ⟨-2, 15, 4⟩, ⟨4,
    9, -11⟩]]⟩ (by decide)
/-- `257` is square-free in `ℤ`. -/
theorem squarefree_257 : Squarefree (257 : ℤ) := table1_h3_cell_257.1
/-- The real quadratic field `ℚ(√257)` has class number `3`. -/
theorem classNumberQuad_257 : classNumberQuad 257 = 3 := table1_h3_cell_257.2.1

/-- Square-freeness, `h_{2177} = 3`, and `(a_3, a_5, a_7) = (0, 0, 1)` for `d = 2177`. -/
theorem table1_h3_cell_2177 : Squarefree (2177 : ℤ) ∧ classNumberQuad 2177 = 3 ∧
    (zetaCoeffQuad 2177 3, zetaCoeffQuad 2177 5, zetaCoeffQuad 2177 7) = (0, 0, 1) :=
  table1Cell_of_check 2177 [7, 311] 3 (0, 0, 1) ⟨46, [(1, [(2, 5), (17, 1)]), (3, [(2, 1), (271,
    1)]), (5, [(2, 1), (269, 1)]), (7, [(2, 2), (7, 1), (19, 1)]), (9, [(2, 2), (131, 1)]), (11,
    [(2, 1), (257, 1)]), (13, [(2, 1), (251, 1)]), (15, [(2, 3), (61, 1)]), (17, [(2, 3), (59,
    1)]), (19, [(2, 1), (227, 1)]), (21, [(2, 1), (7, 1), (31, 1)]), (23, [(2, 2), (103, 1)]),
    (25, [(2, 2), (97, 1)]), (27, [(2, 1), (181, 1)]), (29, [(2, 1), (167, 1)]), (31, [(2, 4),
    (19, 1)]), (33, [(2, 4), (17, 1)]), (35, [(2, 1), (7, 1), (17, 1)]), (37, [(2, 1), (101,
    1)]), (39, [(2, 2), (41, 1)]), (41, [(2, 2), (31, 1)]), (43, [(2, 1), (41, 1)]), (45, [(2,
    1), (19, 1)])], [[⟨1, 45, -38⟩, ⟨-38, 31, 8⟩, ⟨8, 33, -34⟩, ⟨-34, 35, 7⟩, ⟨7, 35, -34⟩,
    ⟨-34, 33, 8⟩, ⟨8, 31, -38⟩, ⟨-38, 45, 1⟩], [⟨-41, 39, 4⟩, ⟨4, 41, -31⟩, ⟨-31, 21, 14⟩, ⟨14,
    35, -17⟩, ⟨-17, 33, 16⟩, ⟨16, 31, -19⟩, ⟨-19, 45, 2⟩, ⟨2, 43, -41⟩], [⟨-41, 43, 2⟩, ⟨2, 45,
    -19⟩, ⟨-19, 31, 16⟩, ⟨16, 33, -17⟩, ⟨-17, 35, 14⟩, ⟨14, 21, -31⟩, ⟨-31, 41, 4⟩, ⟨4, 39,
    -41⟩], [⟨-16, 31, 19⟩, ⟨19, 45, -2⟩, ⟨-2, 43, 41⟩, ⟨41, 39, -4⟩, ⟨-4, 41, 31⟩, ⟨31, 21,
    -14⟩, ⟨-14, 35, 17⟩, ⟨17, 33, -16⟩], [⟨-16, 33, 17⟩, ⟨17, 35, -14⟩, ⟨-14, 21, 31⟩, ⟨31, 41,
    -4⟩, ⟨-4, 39, 41⟩, ⟨41, 43, -2⟩, ⟨-2, 45, 19⟩, ⟨19, 31, -16⟩], [⟨-8, 31, 38⟩, ⟨38, 45, -1⟩,
    ⟨-1, 45, 38⟩, ⟨38, 31, -8⟩, ⟨-8, 33, 34⟩, ⟨34, 35, -7⟩, ⟨-7, 35, 34⟩, ⟨34, 33, -8⟩]]⟩ (by
    decide)
/-- `2177` is square-free in `ℤ`. -/
theorem squarefree_2177 : Squarefree (2177 : ℤ) := table1_h3_cell_2177.1
/-- The real quadratic field `ℚ(√2177)` has class number `3`. -/
theorem classNumberQuad_2177 : classNumberQuad 2177 = 3 := table1_h3_cell_2177.2.1

/-- Square-freeness, `h_{473} = 3`, and `(a_3, a_5, a_7) = (0, 0, 2)` for `d = 473`. -/
theorem table1_h3_cell_473 : Squarefree (473 : ℤ) ∧ classNumberQuad 473 = 3 ∧
    (zetaCoeffQuad 473 3, zetaCoeffQuad 473 5, zetaCoeffQuad 473 7) = (0, 0, 2) :=
  table1Cell_of_check 473 [11, 43] 3 (0, 0, 2) ⟨21, [(1, [(2, 1), (59, 1)]), (3, [(2, 2), (29,
    1)]), (5, [(2, 4), (7, 1)]), (7, [(2, 1), (53, 1)]), (9, [(2, 1), (7, 2)]), (11, [(2, 3),
    (11, 1)]), (13, [(2, 2), (19, 1)]), (15, [(2, 1), (31, 1)]), (17, [(2, 1), (23, 1)]), (19,
    [(2, 2), (7, 1)]), (21, [(2, 3)])], [[⟨1, 21, -8⟩, ⟨-8, 11, 11⟩, ⟨11, 11, -8⟩, ⟨-8, 21, 1⟩],
    [⟨-14, 9, 7⟩, ⟨7, 19, -4⟩, ⟨-4, 21, 2⟩, ⟨2, 19, -14⟩], [⟨-14, 19, 2⟩, ⟨2, 21, -4⟩, ⟨-4, 19,
    7⟩, ⟨7, 9, -14⟩], [⟨-11, 11, 8⟩, ⟨8, 21, -1⟩, ⟨-1, 21, 8⟩, ⟨8, 11, -11⟩], [⟨-7, 9, 14⟩, ⟨14,
    19, -2⟩, ⟨-2, 21, 4⟩, ⟨4, 19, -7⟩], [⟨-7, 19, 4⟩, ⟨4, 21, -2⟩, ⟨-2, 19, 14⟩, ⟨14, 9, -7⟩]]⟩
    (by decide)
/-- `473` is square-free in `ℤ`. -/
theorem squarefree_473 : Squarefree (473 : ℤ) := table1_h3_cell_473.1
/-- The real quadratic field `ℚ(√473)` has class number `3`. -/
theorem classNumberQuad_473 : classNumberQuad 473 = 3 := table1_h3_cell_473.2.1

/-- Square-freeness, `h_{761} = 3`, and `(a_3, a_5, a_7) = (0, 2, 0)` for `d = 761`. -/
theorem table1_h3_cell_761 : Squarefree (761 : ℤ) ∧ classNumberQuad 761 = 3 ∧
    (zetaCoeffQuad 761 3, zetaCoeffQuad 761 5, zetaCoeffQuad 761 7) = (0, 2, 0) :=
  table1Cell_of_check 761 [761] 3 (0, 2, 0) ⟨27, [(1, [(2, 1), (5, 1), (19, 1)]), (3, [(2, 2),
    (47, 1)]), (5, [(2, 3), (23, 1)]), (7, [(2, 1), (89, 1)]), (9, [(2, 1), (5, 1), (17, 1)]),
    (11, [(2, 5), (5, 1)]), (13, [(2, 2), (37, 1)]), (15, [(2, 1), (67, 1)]), (17, [(2, 1), (59,
    1)]), (19, [(2, 2), (5, 2)]), (21, [(2, 4), (5, 1)]), (23, [(2, 1), (29, 1)]), (25, [(2, 1),
    (17, 1)]), (27, [(2, 3)])], [[⟨1, 27, -8⟩, ⟨-8, 21, 10⟩, ⟨10, 19, -10⟩, ⟨-10, 21, 8⟩, ⟨8,
    27, -1⟩, ⟨-1, 27, 8⟩, ⟨8, 21, -10⟩, ⟨-10, 19, 10⟩, ⟨10, 21, -8⟩, ⟨-8, 27, 1⟩], [⟨-20, 19,
    5⟩, ⟨5, 21, -16⟩, ⟨-16, 11, 10⟩, ⟨10, 9, -17⟩, ⟨-17, 25, 2⟩, ⟨2, 27, -4⟩, ⟨-4, 21, 20⟩, ⟨20,
    19, -5⟩, ⟨-5, 21, 16⟩, ⟨16, 11, -10⟩, ⟨-10, 9, 17⟩, ⟨17, 25, -2⟩, ⟨-2, 27, 4⟩, ⟨4, 21,
    -20⟩], [⟨-20, 21, 4⟩, ⟨4, 27, -2⟩, ⟨-2, 25, 17⟩, ⟨17, 9, -10⟩, ⟨-10, 11, 16⟩, ⟨16, 21, -5⟩,
    ⟨-5, 19, 20⟩, ⟨20, 21, -4⟩, ⟨-4, 27, 2⟩, ⟨2, 25, -17⟩, ⟨-17, 9, 10⟩, ⟨10, 11, -16⟩, ⟨-16,
    21, 5⟩, ⟨5, 19, -20⟩]]⟩ (by decide)
/-- `761` is square-free in `ℤ`. -/
theorem squarefree_761 : Squarefree (761 : ℤ) := table1_h3_cell_761.1
/-- The real quadratic field `ℚ(√761)` has class number `3`. -/
theorem classNumberQuad_761 : classNumberQuad 761 = 3 := table1_h3_cell_761.2.1

/-- Square-freeness, `h_{2429} = 3`, and `(a_3, a_5, a_7) = (0, 2, 1)` for `d = 2429`. -/
theorem table1_h3_cell_2429 : Squarefree (2429 : ℤ) ∧ classNumberQuad 2429 = 3 ∧
    (zetaCoeffQuad 2429 3, zetaCoeffQuad 2429 5, zetaCoeffQuad 2429 7) = (0, 2, 1) :=
  table1Cell_of_check 2429 [7, 347] 3 (0, 2, 1) ⟨49, [(1, [(607, 1)]), (3, [(5, 1), (11, 2)]),
    (5, [(601, 1)]), (7, [(5, 1), (7, 1), (17, 1)]), (9, [(587, 1)]), (11, [(577, 1)]), (13,
    [(5, 1), (113, 1)]), (15, [(19, 1), (29, 1)]), (17, [(5, 1), (107, 1)]), (19, [(11, 1), (47,
    1)]), (21, [(7, 1), (71, 1)]), (23, [(5, 2), (19, 1)]), (25, [(11, 1), (41, 1)]), (27, [(5,
    2), (17, 1)]), (29, [(397, 1)]), (31, [(367, 1)]), (33, [(5, 1), (67, 1)]), (35, [(7, 1),
    (43, 1)]), (37, [(5, 1), (53, 1)]), (39, [(227, 1)]), (41, [(11, 1), (17, 1)]), (43, [(5,
    1), (29, 1)]), (45, [(101, 1)]), (47, [(5, 1), (11, 1)]), (49, [(7, 1)])], [[⟨1, 49, -7⟩,
    ⟨-7, 49, 1⟩], [⟨-29, 15, 19⟩, ⟨19, 23, -25⟩, ⟨-25, 27, 17⟩, ⟨17, 41, -11⟩, ⟨-11, 47, 5⟩, ⟨5,
    43, -29⟩], [⟨-29, 43, 5⟩, ⟨5, 47, -11⟩, ⟨-11, 41, 17⟩, ⟨17, 27, -25⟩, ⟨-25, 23, 19⟩, ⟨19,
    15, -29⟩], [⟨-19, 15, 29⟩, ⟨29, 43, -5⟩, ⟨-5, 47, 11⟩, ⟨11, 41, -17⟩, ⟨-17, 27, 25⟩, ⟨25,
    23, -19⟩], [⟨-19, 23, 25⟩, ⟨25, 27, -17⟩, ⟨-17, 41, 11⟩, ⟨11, 47, -5⟩, ⟨-5, 43, 29⟩, ⟨29,
    15, -19⟩], [⟨-1, 49, 7⟩, ⟨7, 49, -1⟩]]⟩ (by decide)
/-- `2429` is square-free in `ℤ`. -/
theorem squarefree_2429 : Squarefree (2429 : ℤ) := table1_h3_cell_2429.1
/-- The real quadratic field `ℚ(√2429)` has class number `3`. -/
theorem classNumberQuad_2429 : classNumberQuad 2429 = 3 := table1_h3_cell_2429.2.1

/-- Square-freeness, `h_{254} = 3`, and `(a_3, a_5, a_7) = (0, 2, 2)` for `d = 254`. -/
theorem table1_h3_cell_254 : Squarefree (254 : ℤ) ∧ classNumberQuad 254 = 3 ∧
    (zetaCoeffQuad 254 3, zetaCoeffQuad 254 5, zetaCoeffQuad 254 7) = (0, 2, 2) :=
  table1Cell_of_check 254 [2, 127] 3 (0, 2, 2) ⟨31, [(2, [(11, 1), (23, 1)]), (4, [(2, 1), (5,
    3)]), (6, [(5, 1), (7, 2)]), (8, [(2, 1), (7, 1), (17, 1)]), (10, [(229, 1)]), (12, [(2, 1),
    (109, 1)]), (14, [(5, 1), (41, 1)]), (16, [(2, 1), (5, 1), (19, 1)]), (18, [(173, 1)]), (20,
    [(2, 1), (7, 1), (11, 1)]), (22, [(7, 1), (19, 1)]), (24, [(2, 1), (5, 1), (11, 1)]), (26,
    [(5, 1), (17, 1)]), (28, [(2, 1), (29, 1)]), (30, [(29, 1)])], [[⟨1, 30, -29⟩, ⟨-29, 28, 2⟩,
    ⟨2, 28, -29⟩, ⟨-29, 30, 1⟩], [⟨-22, 20, 7⟩, ⟨7, 22, -19⟩, ⟨-19, 16, 10⟩, ⟨10, 24, -11⟩,
    ⟨-11, 20, 14⟩, ⟨14, 8, -17⟩, ⟨-17, 26, 5⟩, ⟨5, 24, -22⟩], [⟨-22, 24, 5⟩, ⟨5, 26, -17⟩, ⟨-17,
    8, 14⟩, ⟨14, 20, -11⟩, ⟨-11, 24, 10⟩, ⟨10, 16, -19⟩, ⟨-19, 22, 7⟩, ⟨7, 20, -22⟩], [⟨-14, 8,
    17⟩, ⟨17, 26, -5⟩, ⟨-5, 24, 22⟩, ⟨22, 20, -7⟩, ⟨-7, 22, 19⟩, ⟨19, 16, -10⟩, ⟨-10, 24, 11⟩,
    ⟨11, 20, -14⟩], [⟨-14, 20, 11⟩, ⟨11, 24, -10⟩, ⟨-10, 16, 19⟩, ⟨19, 22, -7⟩, ⟨-7, 20, 22⟩,
    ⟨22, 24, -5⟩, ⟨-5, 26, 17⟩, ⟨17, 8, -14⟩], [⟨-2, 28, 29⟩, ⟨29, 30, -1⟩, ⟨-1, 30, 29⟩, ⟨29,
    28, -2⟩]]⟩ (by decide)
/-- `254` is square-free in `ℤ`. -/
theorem squarefree_254 : Squarefree (254 : ℤ) := table1_h3_cell_254.1
/-- The real quadratic field `ℚ(√254)` has class number `3`. -/
theorem classNumberQuad_254 : classNumberQuad 254 = 3 := table1_h3_cell_254.2.1

/-- Square-freeness, `h_{993} = 3`, and `(a_3, a_5, a_7) = (1, 0, 0)` for `d = 993`. -/
theorem table1_h3_cell_993 : Squarefree (993 : ℤ) ∧ classNumberQuad 993 = 3 ∧
    (zetaCoeffQuad 993 3, zetaCoeffQuad 993 5, zetaCoeffQuad 993 7) = (1, 0, 0) :=
  table1Cell_of_check 993 [3, 331] 3 (1, 0, 0) ⟨31, [(1, [(2, 3), (31, 1)]), (3, [(2, 1), (3,
    1), (41, 1)]), (5, [(2, 1), (11, 2)]), (7, [(2, 2), (59, 1)]), (9, [(2, 2), (3, 1), (19,
    1)]), (11, [(2, 1), (109, 1)]), (13, [(2, 1), (103, 1)]), (15, [(2, 6), (3, 1)]), (17, [(2,
    4), (11, 1)]), (19, [(2, 1), (79, 1)]), (21, [(2, 1), (3, 1), (23, 1)]), (23, [(2, 2), (29,
    1)]), (25, [(2, 2), (23, 1)]), (27, [(2, 1), (3, 1), (11, 1)]), (29, [(2, 1), (19, 1)]),
    (31, [(2, 3)])], [[⟨1, 31, -8⟩, ⟨-8, 17, 22⟩, ⟨22, 27, -3⟩, ⟨-3, 27, 22⟩, ⟨22, 17, -8⟩, ⟨-8,
    31, 1⟩], [⟨-23, 21, 6⟩, ⟨6, 27, -11⟩, ⟨-11, 17, 16⟩, ⟨16, 15, -12⟩, ⟨-12, 9, 19⟩, ⟨19, 29,
    -2⟩, ⟨-2, 31, 4⟩, ⟨4, 25, -23⟩], [⟨-23, 25, 4⟩, ⟨4, 31, -2⟩, ⟨-2, 29, 19⟩, ⟨19, 9, -12⟩,
    ⟨-12, 15, 16⟩, ⟨16, 17, -11⟩, ⟨-11, 27, 6⟩, ⟨6, 21, -23⟩], [⟨-22, 17, 8⟩, ⟨8, 31, -1⟩, ⟨-1,
    31, 8⟩, ⟨8, 17, -22⟩, ⟨-22, 27, 3⟩, ⟨3, 27, -22⟩], [⟨-19, 9, 12⟩, ⟨12, 15, -16⟩, ⟨-16, 17,
    11⟩, ⟨11, 27, -6⟩, ⟨-6, 21, 23⟩, ⟨23, 25, -4⟩, ⟨-4, 31, 2⟩, ⟨2, 29, -19⟩], [⟨-19, 29, 2⟩,
    ⟨2, 31, -4⟩, ⟨-4, 25, 23⟩, ⟨23, 21, -6⟩, ⟨-6, 27, 11⟩, ⟨11, 17, -16⟩, ⟨-16, 15, 12⟩, ⟨12, 9,
    -19⟩]]⟩ (by decide)
/-- `993` is square-free in `ℤ`. -/
theorem squarefree_993 : Squarefree (993 : ℤ) := table1_h3_cell_993.1
/-- The real quadratic field `ℚ(√993)` has class number `3`. -/
theorem classNumberQuad_993 : classNumberQuad 993 = 3 := table1_h3_cell_993.2.1

/-- Square-freeness, `h_{1257} = 3`, and `(a_3, a_5, a_7) = (1, 0, 2)` for `d = 1257`. -/
theorem table1_h3_cell_1257 : Squarefree (1257 : ℤ) ∧ classNumberQuad 1257 = 3 ∧
    (zetaCoeffQuad 1257 3, zetaCoeffQuad 1257 5, zetaCoeffQuad 1257 7) = (1, 0, 2) :=
  table1Cell_of_check 1257 [3, 419] 3 (1, 0, 2) ⟨35, [(1, [(2, 1), (157, 1)]), (3, [(2, 3), (3,
    1), (13, 1)]), (5, [(2, 2), (7, 1), (11, 1)]), (7, [(2, 1), (151, 1)]), (9, [(2, 1), (3, 1),
    (7, 2)]), (11, [(2, 2), (71, 1)]), (13, [(2, 4), (17, 1)]), (15, [(2, 1), (3, 1), (43, 1)]),
    (17, [(2, 1), (11, 2)]), (19, [(2, 5), (7, 1)]), (21, [(2, 2), (3, 1), (17, 1)]), (23, [(2,
    1), (7, 1), (13, 1)]), (25, [(2, 1), (79, 1)]), (27, [(2, 2), (3, 1), (11, 1)]), (29, [(2,
    3), (13, 1)]), (31, [(2, 1), (37, 1)]), (33, [(2, 1), (3, 1), (7, 1)]), (35, [(2, 3)])],
    [[⟨1, 35, -8⟩, ⟨-8, 29, 13⟩, ⟨13, 23, -14⟩, ⟨-14, 33, 3⟩, ⟨3, 33, -14⟩, ⟨-14, 23, 13⟩, ⟨13,
    29, -8⟩, ⟨-8, 35, 1⟩], [⟨-26, 23, 7⟩, ⟨7, 33, -6⟩, ⟨-6, 27, 22⟩, ⟨22, 17, -11⟩, ⟨-11, 27,
    12⟩, ⟨12, 21, -17⟩, ⟨-17, 13, 16⟩, ⟨16, 19, -14⟩, ⟨-14, 9, 21⟩, ⟨21, 33, -2⟩, ⟨-2, 35, 4⟩,
    ⟨4, 29, -26⟩], [⟨-26, 29, 4⟩, ⟨4, 35, -2⟩, ⟨-2, 33, 21⟩, ⟨21, 9, -14⟩, ⟨-14, 19, 16⟩, ⟨16,
    13, -17⟩, ⟨-17, 21, 12⟩, ⟨12, 27, -11⟩, ⟨-11, 17, 22⟩, ⟨22, 27, -6⟩, ⟨-6, 33, 7⟩, ⟨7, 23,
    -26⟩], [⟨-22, 17, 11⟩, ⟨11, 27, -12⟩, ⟨-12, 21, 17⟩, ⟨17, 13, -16⟩, ⟨-16, 19, 14⟩, ⟨14, 9,
    -21⟩, ⟨-21, 33, 2⟩, ⟨2, 35, -4⟩, ⟨-4, 29, 26⟩, ⟨26, 23, -7⟩, ⟨-7, 33, 6⟩, ⟨6, 27, -22⟩],
    [⟨-22, 27, 6⟩, ⟨6, 33, -7⟩, ⟨-7, 23, 26⟩, ⟨26, 29, -4⟩, ⟨-4, 35, 2⟩, ⟨2, 33, -21⟩, ⟨-21, 9,
    14⟩, ⟨14, 19, -16⟩, ⟨-16, 13, 17⟩, ⟨17, 21, -12⟩, ⟨-12, 27, 11⟩, ⟨11, 17, -22⟩], [⟨-13, 23,
    14⟩, ⟨14, 33, -3⟩, ⟨-3, 33, 14⟩, ⟨14, 23, -13⟩, ⟨-13, 29, 8⟩, ⟨8, 35, -1⟩, ⟨-1, 35, 8⟩, ⟨8,
    29, -13⟩]]⟩ (by decide)
/-- `1257` is square-free in `ℤ`. -/
theorem squarefree_1257 : Squarefree (1257 : ℤ) := table1_h3_cell_1257.1
/-- The real quadratic field `ℚ(√1257)` has class number `3`. -/
theorem classNumberQuad_1257 : classNumberQuad 1257 = 3 := table1_h3_cell_1257.2.1

/-- Square-freeness, `h_{321} = 3`, and `(a_3, a_5, a_7) = (1, 2, 0)` for `d = 321`. -/
theorem table1_h3_cell_321 : Squarefree (321 : ℤ) ∧ classNumberQuad 321 = 3 ∧
    (zetaCoeffQuad 321 3, zetaCoeffQuad 321 5, zetaCoeffQuad 321 7) = (1, 2, 0) :=
  table1Cell_of_check 321 [3, 107] 3 (1, 2, 0) ⟨17, [(1, [(2, 4), (5, 1)]), (3, [(2, 1), (3, 1),
    (13, 1)]), (5, [(2, 1), (37, 1)]), (7, [(2, 2), (17, 1)]), (9, [(2, 2), (3, 1), (5, 1)]),
    (11, [(2, 1), (5, 2)]), (13, [(2, 1), (19, 1)]), (15, [(2, 3), (3, 1)]), (17, [(2, 3)])],
    [[⟨1, 17, -8⟩, ⟨-8, 15, 3⟩, ⟨3, 15, -8⟩, ⟨-8, 17, 1⟩], [⟨-12, 9, 5⟩, ⟨5, 11, -10⟩, ⟨-10, 9,
    6⟩, ⟨6, 15, -4⟩, ⟨-4, 17, 2⟩, ⟨2, 15, -12⟩], [⟨-12, 15, 2⟩, ⟨2, 17, -4⟩, ⟨-4, 15, 6⟩, ⟨6, 9,
    -10⟩, ⟨-10, 11, 5⟩, ⟨5, 9, -12⟩], [⟨-6, 9, 10⟩, ⟨10, 11, -5⟩, ⟨-5, 9, 12⟩, ⟨12, 15, -2⟩,
    ⟨-2, 17, 4⟩, ⟨4, 15, -6⟩], [⟨-6, 15, 4⟩, ⟨4, 17, -2⟩, ⟨-2, 15, 12⟩, ⟨12, 9, -5⟩, ⟨-5, 11,
    10⟩, ⟨10, 9, -6⟩], [⟨-3, 15, 8⟩, ⟨8, 17, -1⟩, ⟨-1, 17, 8⟩, ⟨8, 15, -3⟩]]⟩ (by decide)
/-- `321` is square-free in `ℤ`. -/
theorem squarefree_321 : Squarefree (321 : ℤ) := table1_h3_cell_321.1
/-- The real quadratic field `ℚ(√321)` has class number `3`. -/
theorem classNumberQuad_321 : classNumberQuad 321 = 3 := table1_h3_cell_321.2.1

/-- Square-freeness, `h_{1101} = 3`, and `(a_3, a_5, a_7) = (1, 2, 2)` for `d = 1101`. -/
theorem table1_h3_cell_1101 : Squarefree (1101 : ℤ) ∧ classNumberQuad 1101 = 3 ∧
    (zetaCoeffQuad 1101 3, zetaCoeffQuad 1101 5, zetaCoeffQuad 1101 7) = (1, 2, 2) :=
  table1Cell_of_check 1101 [3, 367] 3 (1, 2, 2) ⟨33, [(1, [(5, 2), (11, 1)]), (3, [(3, 1), (7,
    1), (13, 1)]), (5, [(269, 1)]), (7, [(263, 1)]), (9, [(3, 1), (5, 1), (17, 1)]), (11, [(5,
    1), (7, 2)]), (13, [(233, 1)]), (15, [(3, 1), (73, 1)]), (17, [(7, 1), (29, 1)]), (19, [(5,
    1), (37, 1)]), (21, [(3, 1), (5, 1), (11, 1)]), (23, [(11, 1), (13, 1)]), (25, [(7, 1), (17,
    1)]), (27, [(3, 1), (31, 1)]), (29, [(5, 1), (13, 1)]), (31, [(5, 1), (7, 1)]), (33, [(3,
    1)])], [[⟨1, 33, -3⟩, ⟨-3, 33, 1⟩], [⟨-17, 9, 15⟩, ⟨15, 21, -11⟩, ⟨-11, 23, 13⟩, ⟨13, 29,
    -5⟩, ⟨-5, 31, 7⟩, ⟨7, 25, -17⟩], [⟨-17, 25, 7⟩, ⟨7, 31, -5⟩, ⟨-5, 29, 13⟩, ⟨13, 23, -11⟩,
    ⟨-11, 21, 15⟩, ⟨15, 9, -17⟩], [⟨-15, 9, 17⟩, ⟨17, 25, -7⟩, ⟨-7, 31, 5⟩, ⟨5, 29, -13⟩, ⟨-13,
    23, 11⟩, ⟨11, 21, -15⟩], [⟨-15, 21, 11⟩, ⟨11, 23, -13⟩, ⟨-13, 29, 5⟩, ⟨5, 31, -7⟩, ⟨-7, 25,
    17⟩, ⟨17, 9, -15⟩], [⟨-1, 33, 3⟩, ⟨3, 33, -1⟩]]⟩ (by decide)
/-- `1101` is square-free in `ℤ`. -/
theorem squarefree_1101 : Squarefree (1101 : ℤ) := table1_h3_cell_1101.1
/-- The real quadratic field `ℚ(√1101)` has class number `3`. -/
theorem classNumberQuad_1101 : classNumberQuad 1101 = 3 := table1_h3_cell_1101.2.1

/-- Square-freeness, `h_{733} = 3`, and `(a_3, a_5, a_7) = (2, 0, 0)` for `d = 733`. -/
theorem table1_h3_cell_733 : Squarefree (733 : ℤ) ∧ classNumberQuad 733 = 3 ∧
    (zetaCoeffQuad 733 3, zetaCoeffQuad 733 5, zetaCoeffQuad 733 7) = (2, 0, 0) :=
  table1Cell_of_check 733 [733] 3 (2, 0, 0) ⟨27, [(1, [(3, 1), (61, 1)]), (3, [(181, 1)]), (5,
    [(3, 1), (59, 1)]), (7, [(3, 2), (19, 1)]), (9, [(163, 1)]), (11, [(3, 2), (17, 1)]), (13,
    [(3, 1), (47, 1)]), (15, [(127, 1)]), (17, [(3, 1), (37, 1)]), (19, [(3, 1), (31, 1)]), (21,
    [(73, 1)]), (23, [(3, 1), (17, 1)]), (25, [(3, 3)]), (27, [])], [[⟨1, 27, -1⟩, ⟨-1, 27, 1⟩],
    [⟨-17, 11, 9⟩, ⟨9, 25, -3⟩, ⟨-3, 23, 17⟩, ⟨17, 11, -9⟩, ⟨-9, 25, 3⟩, ⟨3, 23, -17⟩], [⟨-17,
    23, 3⟩, ⟨3, 25, -9⟩, ⟨-9, 11, 17⟩, ⟨17, 23, -3⟩, ⟨-3, 25, 9⟩, ⟨9, 11, -17⟩]]⟩ (by decide)
/-- `733` is square-free in `ℤ`. -/
theorem squarefree_733 : Squarefree (733 : ℤ) := table1_h3_cell_733.1
/-- The real quadratic field `ℚ(√733)` has class number `3`. -/
theorem classNumberQuad_733 : classNumberQuad 733 = 3 := table1_h3_cell_733.2.1

/-- Square-freeness, `h_{7273} = 3`, and `(a_3, a_5, a_7) = (2, 0, 1)` for `d = 7273`. -/
theorem table1_h3_cell_7273 : Squarefree (7273 : ℤ) ∧ classNumberQuad 7273 = 3 ∧
    (zetaCoeffQuad 7273 3, zetaCoeffQuad 7273 5, zetaCoeffQuad 7273 7) = (2, 0, 1) :=
  table1Cell_of_check 7273 [7, 1039] 3 (2, 0, 1) ⟨85, [(1, [(2, 1), (3, 2), (101, 1)]), (3, [(2,
    3), (227, 1)]), (5, [(2, 2), (3, 1), (151, 1)]), (7, [(2, 1), (3, 1), (7, 1), (43, 1)]), (9,
    [(2, 1), (29, 1), (31, 1)]), (11, [(2, 2), (3, 1), (149, 1)]), (13, [(2, 4), (3, 1), (37,
    1)]), (15, [(2, 1), (881, 1)]), (17, [(2, 1), (3, 2), (97, 1)]), (19, [(2, 6), (3, 3)]),
    (21, [(2, 2), (7, 1), (61, 1)]), (23, [(2, 1), (3, 1), (281, 1)]), (25, [(2, 1), (3, 1),
    (277, 1)]), (27, [(2, 2), (409, 1)]), (29, [(2, 3), (3, 1), (67, 1)]), (31, [(2, 1), (3, 1),
    (263, 1)]), (33, [(2, 1), (773, 1)]), (35, [(2, 3), (3, 3), (7, 1)]), (37, [(2, 2), (3, 2),
    (41, 1)]), (39, [(2, 1), (719, 1)]), (41, [(2, 1), (3, 1), (233, 1)]), (43, [(2, 2), (3, 1),
    (113, 1)]), (45, [(2, 5), (41, 1)]), (47, [(2, 1), (3, 1), (211, 1)]), (49, [(2, 1), (3, 1),
    (7, 1), (29, 1)]), (51, [(2, 4), (73, 1)]), (53, [(2, 2), (3, 2), (31, 1)]), (55, [(2, 1),
    (3, 2), (59, 1)]), (57, [(2, 1), (503, 1)]), (59, [(2, 2), (3, 1), (79, 1)]), (61, [(2, 3),
    (3, 1), (37, 1)]), (63, [(2, 1), (7, 1), (59, 1)]), (65, [(2, 1), (3, 1), (127, 1)]), (67,
    [(2, 3), (3, 1), (29, 1)]), (69, [(2, 2), (157, 1)]), (71, [(2, 1), (3, 2), (31, 1)]), (73,
    [(2, 1), (3, 5)]), (75, [(2, 2), (103, 1)]), (77, [(2, 4), (3, 1), (7, 1)]), (79, [(2, 1),
    (3, 1), (43, 1)]), (81, [(2, 1), (89, 1)]), (83, [(2, 5), (3, 1)]), (85, [(2, 2), (3, 1)])],
    [[⟨1, 85, -12⟩, ⟨-12, 83, 8⟩, ⟨8, 77, -42⟩, ⟨-42, 7, 43⟩, ⟨43, 79, -6⟩, ⟨-6, 77, 56⟩, ⟨56,
    35, -27⟩, ⟨-27, 73, 18⟩, ⟨18, 71, -31⟩, ⟨-31, 53, 36⟩, ⟨36, 19, -48⟩, ⟨-48, 77, 7⟩, ⟨7, 77,
    -48⟩, ⟨-48, 19, 36⟩, ⟨36, 53, -31⟩, ⟨-31, 71, 18⟩, ⟨18, 73, -27⟩, ⟨-27, 35, 56⟩, ⟨56, 77,
    -6⟩, ⟨-6, 79, 43⟩, ⟨43, 7, -42⟩, ⟨-42, 77, 8⟩, ⟨8, 83, -12⟩, ⟨-12, 85, 1⟩], [⟨-62, 53, 18⟩,
    ⟨18, 55, -59⟩, ⟨-59, 63, 14⟩, ⟨14, 77, -24⟩, ⟨-24, 67, 29⟩, ⟨29, 49, -42⟩, ⟨-42, 35, 36⟩,
    ⟨36, 37, -41⟩, ⟨-41, 45, 32⟩, ⟨32, 83, -3⟩, ⟨-3, 85, 4⟩, ⟨4, 83, -24⟩, ⟨-24, 61, 37⟩, ⟨37,
    13, -48⟩, ⟨-48, 83, 2⟩, ⟨2, 85, -6⟩, ⟨-6, 83, 16⟩, ⟨16, 77, -21⟩, ⟨-21, 49, 58⟩, ⟨58, 67,
    -12⟩, ⟨-12, 77, 28⟩, ⟨28, 35, -54⟩, ⟨-54, 73, 9⟩, ⟨9, 71, -62⟩], [⟨-62, 71, 9⟩, ⟨9, 73,
    -54⟩, ⟨-54, 35, 28⟩, ⟨28, 77, -12⟩, ⟨-12, 67, 58⟩, ⟨58, 49, -21⟩, ⟨-21, 77, 16⟩, ⟨16, 83,
    -6⟩, ⟨-6, 85, 2⟩, ⟨2, 83, -48⟩, ⟨-48, 13, 37⟩, ⟨37, 61, -24⟩, ⟨-24, 83, 4⟩, ⟨4, 85, -3⟩,
    ⟨-3, 83, 32⟩, ⟨32, 45, -41⟩, ⟨-41, 37, 36⟩, ⟨36, 35, -42⟩, ⟨-42, 49, 29⟩, ⟨29, 67, -24⟩,
    ⟨-24, 77, 14⟩, ⟨14, 63, -59⟩, ⟨-59, 55, 18⟩, ⟨18, 53, -62⟩], [⟨-58, 49, 21⟩, ⟨21, 77, -16⟩,
    ⟨-16, 83, 6⟩, ⟨6, 85, -2⟩, ⟨-2, 83, 48⟩, ⟨48, 13, -37⟩, ⟨-37, 61, 24⟩, ⟨24, 83, -4⟩, ⟨-4,
    85, 3⟩, ⟨3, 83, -32⟩, ⟨-32, 45, 41⟩, ⟨41, 37, -36⟩, ⟨-36, 35, 42⟩, ⟨42, 49, -29⟩, ⟨-29, 67,
    24⟩, ⟨24, 77, -14⟩, ⟨-14, 63, 59⟩, ⟨59, 55, -18⟩, ⟨-18, 53, 62⟩, ⟨62, 71, -9⟩, ⟨-9, 73, 54⟩,
    ⟨54, 35, -28⟩, ⟨-28, 77, 12⟩, ⟨12, 67, -58⟩], [⟨-58, 67, 12⟩, ⟨12, 77, -28⟩, ⟨-28, 35, 54⟩,
    ⟨54, 73, -9⟩, ⟨-9, 71, 62⟩, ⟨62, 53, -18⟩, ⟨-18, 55, 59⟩, ⟨59, 63, -14⟩, ⟨-14, 77, 24⟩, ⟨24,
    67, -29⟩, ⟨-29, 49, 42⟩, ⟨42, 35, -36⟩, ⟨-36, 37, 41⟩, ⟨41, 45, -32⟩, ⟨-32, 83, 3⟩, ⟨3, 85,
    -4⟩, ⟨-4, 83, 24⟩, ⟨24, 61, -37⟩, ⟨-37, 13, 48⟩, ⟨48, 83, -2⟩, ⟨-2, 85, 6⟩, ⟨6, 83, -16⟩,
    ⟨-16, 77, 21⟩, ⟨21, 49, -58⟩], [⟨-56, 35, 27⟩, ⟨27, 73, -18⟩, ⟨-18, 71, 31⟩, ⟨31, 53, -36⟩,
    ⟨-36, 19, 48⟩, ⟨48, 77, -7⟩, ⟨-7, 77, 48⟩, ⟨48, 19, -36⟩, ⟨-36, 53, 31⟩, ⟨31, 71, -18⟩,
    ⟨-18, 73, 27⟩, ⟨27, 35, -56⟩, ⟨-56, 77, 6⟩, ⟨6, 79, -43⟩, ⟨-43, 7, 42⟩, ⟨42, 77, -8⟩, ⟨-8,
    83, 12⟩, ⟨12, 85, -1⟩, ⟨-1, 85, 12⟩, ⟨12, 83, -8⟩, ⟨-8, 77, 42⟩, ⟨42, 7, -43⟩, ⟨-43, 79, 6⟩,
    ⟨6, 77, -56⟩]]⟩ (by decide)
/-- `7273` is square-free in `ℤ`. -/
theorem squarefree_7273 : Squarefree (7273 : ℤ) := table1_h3_cell_7273.1
/-- The real quadratic field `ℚ(√7273)` has class number `3`. -/
theorem classNumberQuad_7273 : classNumberQuad 7273 = 3 := table1_h3_cell_7273.2.1

/-- Square-freeness, `h_{142} = 3`, and `(a_3, a_5, a_7) = (2, 0, 2)` for `d = 142`. -/
theorem table1_h3_cell_142 : Squarefree (142 : ℤ) ∧ classNumberQuad 142 = 3 ∧
    (zetaCoeffQuad 142 3, zetaCoeffQuad 142 5, zetaCoeffQuad 142 7) = (2, 0, 2) :=
  table1Cell_of_check 142 [2, 71] 3 (2, 0, 2) ⟨23, [(2, [(3, 1), (47, 1)]), (4, [(2, 1), (3, 1),
    (23, 1)]), (6, [(7, 1), (19, 1)]), (8, [(2, 1), (3, 2), (7, 1)]), (10, [(3, 2), (13, 1)]),
    (12, [(2, 1), (53, 1)]), (14, [(3, 1), (31, 1)]), (16, [(2, 1), (3, 1), (13, 1)]), (18,
    [(61, 1)]), (20, [(2, 1), (3, 1), (7, 1)]), (22, [(3, 1), (7, 1)])], [[⟨1, 22, -21⟩, ⟨-21,
    20, 2⟩, ⟨2, 20, -21⟩, ⟨-21, 22, 1⟩], [⟨-14, 8, 9⟩, ⟨9, 10, -13⟩, ⟨-13, 16, 6⟩, ⟨6, 20, -7⟩,
    ⟨-7, 22, 3⟩, ⟨3, 20, -14⟩], [⟨-14, 20, 3⟩, ⟨3, 22, -7⟩, ⟨-7, 20, 6⟩, ⟨6, 16, -13⟩, ⟨-13, 10,
    9⟩, ⟨9, 8, -14⟩], [⟨-9, 8, 14⟩, ⟨14, 20, -3⟩, ⟨-3, 22, 7⟩, ⟨7, 20, -6⟩, ⟨-6, 16, 13⟩, ⟨13,
    10, -9⟩], [⟨-9, 10, 13⟩, ⟨13, 16, -6⟩, ⟨-6, 20, 7⟩, ⟨7, 22, -3⟩, ⟨-3, 20, 14⟩, ⟨14, 8, -9⟩],
    [⟨-2, 20, 21⟩, ⟨21, 22, -1⟩, ⟨-1, 22, 21⟩, ⟨21, 20, -2⟩]]⟩ (by decide)
/-- `142` is square-free in `ℤ`. -/
theorem squarefree_142 : Squarefree (142 : ℤ) := table1_h3_cell_142.1
/-- The real quadratic field `ℚ(√142)` has class number `3`. -/
theorem classNumberQuad_142 : classNumberQuad 142 = 3 := table1_h3_cell_142.2.1

/-- Square-freeness, `h_{229} = 3`, and `(a_3, a_5, a_7) = (2, 2, 0)` for `d = 229`. -/
theorem table1_h3_cell_229 : Squarefree (229 : ℤ) ∧ classNumberQuad 229 = 3 ∧
    (zetaCoeffQuad 229 3, zetaCoeffQuad 229 5, zetaCoeffQuad 229 7) = (2, 2, 0) :=
  table1Cell_of_check 229 [229] 3 (2, 2, 0) ⟨15, [(1, [(3, 1), (19, 1)]), (3, [(5, 1), (11,
    1)]), (5, [(3, 1), (17, 1)]), (7, [(3, 2), (5, 1)]), (9, [(37, 1)]), (11, [(3, 3)]), (13,
    [(3, 1), (5, 1)]), (15, [])], [[⟨1, 15, -1⟩, ⟨-1, 15, 1⟩], [⟨-9, 7, 5⟩, ⟨5, 13, -3⟩, ⟨-3,
    11, 9⟩, ⟨9, 7, -5⟩, ⟨-5, 13, 3⟩, ⟨3, 11, -9⟩], [⟨-9, 11, 3⟩, ⟨3, 13, -5⟩, ⟨-5, 7, 9⟩, ⟨9,
    11, -3⟩, ⟨-3, 13, 5⟩, ⟨5, 7, -9⟩]]⟩ (by decide)
/-- `229` is square-free in `ℤ`. -/
theorem squarefree_229 : Squarefree (229 : ℤ) := table1_h3_cell_229.1
/-- The real quadratic field `ℚ(√229)` has class number `3`. -/
theorem classNumberQuad_229 : classNumberQuad 229 = 3 := table1_h3_cell_229.2.1

/-- Square-freeness, `h_{469} = 3`, and `(a_3, a_5, a_7) = (2, 2, 1)` for `d = 469`. -/
theorem table1_h3_cell_469 : Squarefree (469 : ℤ) ∧ classNumberQuad 469 = 3 ∧
    (zetaCoeffQuad 469 3, zetaCoeffQuad 469 5, zetaCoeffQuad 469 7) = (2, 2, 1) :=
  table1Cell_of_check 469 [7, 67] 3 (2, 2, 1) ⟨21, [(1, [(3, 2), (13, 1)]), (3, [(5, 1), (23,
    1)]), (5, [(3, 1), (37, 1)]), (7, [(3, 1), (5, 1), (7, 1)]), (9, [(97, 1)]), (11, [(3, 1),
    (29, 1)]), (13, [(3, 1), (5, 2)]), (15, [(61, 1)]), (17, [(3, 2), (5, 1)]), (19, [(3, 3)]),
    (21, [(7, 1)])], [[⟨1, 21, -7⟩, ⟨-7, 21, 1⟩], [⟨-15, 13, 5⟩, ⟨5, 17, -9⟩, ⟨-9, 19, 3⟩, ⟨3,
    17, -15⟩], [⟨-15, 17, 3⟩, ⟨3, 19, -9⟩, ⟨-9, 17, 5⟩, ⟨5, 13, -15⟩], [⟨-5, 13, 15⟩, ⟨15, 17,
    -3⟩, ⟨-3, 19, 9⟩, ⟨9, 17, -5⟩], [⟨-5, 17, 9⟩, ⟨9, 19, -3⟩, ⟨-3, 17, 15⟩, ⟨15, 13, -5⟩],
    [⟨-1, 21, 7⟩, ⟨7, 21, -1⟩]]⟩ (by decide)
/-- `469` is square-free in `ℤ`. -/
theorem squarefree_469 : Squarefree (469 : ℤ) := table1_h3_cell_469.1
/-- The real quadratic field `ℚ(√469)` has class number `3`. -/
theorem classNumberQuad_469 : classNumberQuad 469 = 3 := table1_h3_cell_469.2.1

/-- Square-freeness, `h_{79} = 3`, and `(a_3, a_5, a_7) = (2, 2, 2)` for `d = 79`. -/
theorem table1_h3_cell_79 : Squarefree (79 : ℤ) ∧ classNumberQuad 79 = 3 ∧
    (zetaCoeffQuad 79 3, zetaCoeffQuad 79 5, zetaCoeffQuad 79 7) = (2, 2, 2) :=
  table1Cell_of_check 79 [79] 3 (2, 2, 2) ⟨17, [(2, [(2, 1), (3, 1), (13, 1)]), (4, [(3, 1), (5,
    2)]), (6, [(2, 1), (5, 1), (7, 1)]), (8, [(3, 2), (7, 1)]), (10, [(2, 1), (3, 3)]), (12,
    [(43, 1)]), (14, [(2, 1), (3, 1), (5, 1)]), (16, [(3, 1), (5, 1)])], [[⟨1, 16, -15⟩, ⟨-15,
    14, 2⟩, ⟨2, 14, -15⟩, ⟨-15, 16, 1⟩], [⟨-10, 6, 7⟩, ⟨7, 8, -9⟩, ⟨-9, 10, 6⟩, ⟨6, 14, -5⟩,
    ⟨-5, 16, 3⟩, ⟨3, 14, -10⟩], [⟨-10, 14, 3⟩, ⟨3, 16, -5⟩, ⟨-5, 14, 6⟩, ⟨6, 10, -9⟩, ⟨-9, 8,
    7⟩, ⟨7, 6, -10⟩], [⟨-7, 6, 10⟩, ⟨10, 14, -3⟩, ⟨-3, 16, 5⟩, ⟨5, 14, -6⟩, ⟨-6, 10, 9⟩, ⟨9, 8,
    -7⟩], [⟨-7, 8, 9⟩, ⟨9, 10, -6⟩, ⟨-6, 14, 5⟩, ⟨5, 16, -3⟩, ⟨-3, 14, 10⟩, ⟨10, 6, -7⟩], [⟨-2,
    14, 15⟩, ⟨15, 16, -1⟩, ⟨-1, 16, 15⟩, ⟨15, 14, -2⟩]]⟩ (by decide)
/-- `79` is square-free in `ℤ`. -/
theorem squarefree_79 : Squarefree (79 : ℤ) := table1_h3_cell_79.1
/-- The real quadratic field `ℚ(√79)` has class number `3`. -/
theorem classNumberQuad_79 : classNumberQuad 79 = 3 := table1_h3_cell_79.2.1

/-- Square-freeness, `h_{443} = 3`, and `(a_3, a_5, a_7) = (0, 0, 2)` for `d = 443`. -/
theorem table1_h3_cell_443 : Squarefree (443 : ℤ) ∧ classNumberQuad 443 = 3 ∧
    (zetaCoeffQuad 443 3, zetaCoeffQuad 443 5, zetaCoeffQuad 443 7) = (0, 0, 2) :=
  table1Cell_of_check 443 [443] 3 (0, 0, 2) ⟨42, [(2, [(2, 1), (13, 1), (17, 1)]), (4, [(439,
    1)]), (6, [(2, 1), (7, 1), (31, 1)]), (8, [(7, 1), (61, 1)]), (10, [(2, 1), (11, 1), (19,
    1)]), (12, [(11, 1), (37, 1)]), (14, [(2, 1), (197, 1)]), (16, [(379, 1)]), (18, [(2, 1),
    (181, 1)]), (20, [(7, 3)]), (22, [(2, 1), (7, 1), (23, 1)]), (24, [(13, 1), (23, 1)]), (26,
    [(2, 1), (137, 1)]), (28, [(13, 1), (19, 1)]), (30, [(2, 1), (109, 1)]), (32, [(11, 1), (17,
    1)]), (34, [(2, 1), (7, 1), (11, 1)]), (36, [(7, 1), (17, 1)]), (38, [(2, 1), (41, 1)]),
    (40, [(43, 1)]), (42, [(2, 1)])], [[⟨1, 42, -2⟩, ⟨-2, 42, 1⟩], [⟨-23, 22, 14⟩, ⟨14, 34,
    -11⟩, ⟨-11, 32, 17⟩, ⟨17, 36, -7⟩, ⟨-7, 34, 22⟩, ⟨22, 10, -19⟩, ⟨-19, 28, 13⟩, ⟨13, 24,
    -23⟩], [⟨-23, 24, 13⟩, ⟨13, 28, -19⟩, ⟨-19, 10, 22⟩, ⟨22, 34, -7⟩, ⟨-7, 36, 17⟩, ⟨17, 32,
    -11⟩, ⟨-11, 34, 14⟩, ⟨14, 22, -23⟩], [⟨-22, 10, 19⟩, ⟨19, 28, -13⟩, ⟨-13, 24, 23⟩, ⟨23, 22,
    -14⟩, ⟨-14, 34, 11⟩, ⟨11, 32, -17⟩, ⟨-17, 36, 7⟩, ⟨7, 34, -22⟩], [⟨-22, 34, 7⟩, ⟨7, 36,
    -17⟩, ⟨-17, 32, 11⟩, ⟨11, 34, -14⟩, ⟨-14, 22, 23⟩, ⟨23, 24, -13⟩, ⟨-13, 28, 19⟩, ⟨19, 10,
    -22⟩], [⟨-1, 42, 2⟩, ⟨2, 42, -1⟩]]⟩ (by decide)
/-- `443` is square-free in `ℤ`. -/
theorem squarefree_443 : Squarefree (443 : ℤ) := table1_h3_cell_443.1
/-- The real quadratic field `ℚ(√443)` has class number `3`. -/
theorem classNumberQuad_443 : classNumberQuad 443 = 3 := table1_h3_cell_443.2.1

/-- Square-freeness, `h_{223} = 3`, and `(a_3, a_5, a_7) = (2, 0, 0)` for `d = 223`. -/
theorem table1_h3_cell_223 : Squarefree (223 : ℤ) ∧ classNumberQuad 223 = 3 ∧
    (zetaCoeffQuad 223 3, zetaCoeffQuad 223 5, zetaCoeffQuad 223 7) = (2, 0, 0) :=
  table1Cell_of_check 223 [223] 3 (2, 0, 0) ⟨29, [(2, [(2, 1), (3, 1), (37, 1)]), (4, [(3, 1),
    (73, 1)]), (6, [(2, 1), (107, 1)]), (8, [(3, 2), (23, 1)]), (10, [(2, 1), (3, 2), (11, 1)]),
    (12, [(11, 1), (17, 1)]), (14, [(2, 1), (3, 1), (29, 1)]), (16, [(3, 1), (53, 1)]), (18,
    [(2, 1), (71, 1)]), (20, [(3, 1), (41, 1)]), (22, [(2, 1), (3, 1), (17, 1)]), (24, [(79,
    1)]), (26, [(2, 1), (3, 3)]), (28, [(3, 3)])], [[⟨1, 28, -27⟩, ⟨-27, 26, 2⟩, ⟨2, 26, -27⟩,
    ⟨-27, 28, 1⟩], [⟨-18, 10, 11⟩, ⟨11, 12, -17⟩, ⟨-17, 22, 6⟩, ⟨6, 26, -9⟩, ⟨-9, 28, 3⟩, ⟨3,
    26, -18⟩], [⟨-18, 26, 3⟩, ⟨3, 28, -9⟩, ⟨-9, 26, 6⟩, ⟨6, 22, -17⟩, ⟨-17, 12, 11⟩, ⟨11, 10,
    -18⟩], [⟨-11, 10, 18⟩, ⟨18, 26, -3⟩, ⟨-3, 28, 9⟩, ⟨9, 26, -6⟩, ⟨-6, 22, 17⟩, ⟨17, 12, -11⟩],
    [⟨-11, 12, 17⟩, ⟨17, 22, -6⟩, ⟨-6, 26, 9⟩, ⟨9, 28, -3⟩, ⟨-3, 26, 18⟩, ⟨18, 10, -11⟩], [⟨-2,
    26, 27⟩, ⟨27, 28, -1⟩, ⟨-1, 28, 27⟩, ⟨27, 26, -2⟩]]⟩ (by decide)
/-- `223` is square-free in `ℤ`. -/
theorem squarefree_223 : Squarefree (223 : ℤ) := table1_h3_cell_223.1
/-- The real quadratic field `ℚ(√223)` has class number `3`. -/
theorem classNumberQuad_223 : classNumberQuad 223 = 3 := table1_h3_cell_223.2.1

/-- The sixteen `(d, (a_3, a_5, a_7))` witnesses for `h_d = 3` (with square-free `79` at
`(2, 2, 2)`). -/
def table1H3Entries : List (ℕ × ℤ × ℤ × ℤ) :=
  [(257, (0, 0, 0)), (2177, (0, 0, 1)), (473, (0, 0, 2)), (761, (0, 2, 0)),
   (2429, (0, 2, 1)), (254, (0, 2, 2)), (993, (1, 0, 0)), (1257, (1, 0, 2)),
   (321, (1, 2, 0)), (1101, (1, 2, 2)), (733, (2, 0, 0)), (7273, (2, 0, 1)),
   (142, (2, 0, 2)), (229, (2, 2, 0)), (469, (2, 2, 1)), (79, (2, 2, 2))]

/-- Unfolding equation for `table1H3Entries`. -/
theorem table1H3Entries_def :
    table1H3Entries =
      [(257, (0, 0, 0)), (2177, (0, 0, 1)), (473, (0, 0, 2)), (761, (0, 2, 0)),
       (2429, (0, 2, 1)), (254, (0, 2, 2)), (993, (1, 0, 0)), (1257, (1, 0, 2)),
       (321, (1, 2, 0)), (1101, (1, 2, 2)), (733, (2, 0, 0)), (7273, (2, 0, 1)),
       (142, (2, 0, 2)), (229, (2, 2, 0)), (469, (2, 2, 1)), (79, (2, 2, 2))] := by rfl

/-- Bundled verification of all sixteen `h_d = 3` entries in `table1H3Entries`. -/
theorem table1_h3_witnesses :
    ∀ e ∈ table1H3Entries,
      Squarefree (e.1 : ℤ) ∧ classNumberQuad e.1 = 3 ∧
        (zetaCoeffQuad e.1 3, zetaCoeffQuad e.1 5, zetaCoeffQuad e.1 7) = e.2 := by
  rintro e he
  simp only [table1H3Entries_def, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [table1_h3_cell_257, table1_h3_cell_2177, table1_h3_cell_473, table1_h3_cell_761,
    table1_h3_cell_2429, table1_h3_cell_254, table1_h3_cell_993, table1_h3_cell_1257,
    table1_h3_cell_321, table1_h3_cell_1101, table1_h3_cell_733, table1_h3_cell_7273,
    table1_h3_cell_142, table1_h3_cell_229, table1_h3_cell_469, table1_h3_cell_79]

/-! ### Ramification witness for `d = 229` (`n_{229} = 1`, `h_{229} = 3`) -/

/-- `229` is not a square in `ℤ`. -/
theorem not_isSquare_229 : ¬ IsSquare (229 : ℤ) :=
  not_isSquare_of_squarefree_gt_one squarefree_229 (by decide)

/-- The prime factorization of `|quadDisc 229|` has prime factor set `{229}`. -/
theorem primeFactors_quadDisc_229 : (quadDisc 229).natAbs.primeFactors = {229} := by
  have hD : (quadDisc 229).natAbs = 229 := by rw [quadDisc_eq_explicit]; decide
  rw [hD]
  exact (isPrimeBool_eq_true (p := 229) (by decide)).primeFactors

/-- `ℚ(√229)` has `ω(D) = 1` prime factor dividing its discriminant. -/
theorem card_primeFactors_quadDisc_229 : (quadDisc 229).natAbs.primeFactors.card = 1 := by
  rw [primeFactors_quadDisc_229]; rfl

/-- Scoped `Fact (¬ IsSquare (229 : ℤ))` instance for `QuadField 229`. -/
scoped instance instFactNotIsSquare229 : Fact (¬ IsSquare (229 : ℤ)) := ⟨not_isSquare_229⟩

/-- `229` is the unique rational prime ramified in `ℚ(√229)`. -/
theorem ramifiedPrimes_quadField_229 :
    NumberField.ramifiedPrimes (QuadField 229) = {229} := by
  rw [ramifiedPrimes_quadField_eq_primeFactors squarefree_229 (by decide),
    primeFactors_quadDisc_229, Finset.coe_singleton]

/-- The number `n_{229}` of rational primes ramified in `ℚ(√229)` equals `1`. -/
theorem ncard_ramifiedPrimes_quadField_229 :
    (NumberField.ramifiedPrimes (QuadField 229)).ncard = 1 := by
  rw [ramifiedPrimes_quadField_229, Set.ncard_singleton]

end Papers.arxiv_2209_09283
