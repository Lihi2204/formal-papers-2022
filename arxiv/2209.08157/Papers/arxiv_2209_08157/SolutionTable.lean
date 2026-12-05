module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seiji Tomita, Oliver Couto, "Furthur
   developements regarding Euler equation xyz(x+y+z)=a", arXiv:2209.08157 (v1),
   https://arxiv.org/abs/2209.08157v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08157.Defs
import Mathlib.Tactic.NormNum

/-!
# Small Positive Rational Solutions for `1 ≤ a < 100`

Verifies the 99 positive rational triples `(x, y, z)` solving `x * y * z * (x + y + z) = a` for
`a = 1, 2, ..., 99` tabulated in Section 4 of the source paper.

## Main declarations

- `smallPositiveSolutionList`: the explicit list of 99 rational triples `(x, y, z)` for
  `a = 1, ..., 99`.
- `smallPositiveSolution`: indexed lookup `Fin 99 → ℚ × ℚ × ℚ` into the solution table.
- `smallPositiveSolution_valid`: verification that every entry `i : Fin 99` satisfies
  `IsPositiveRatThreeSol (i.val + 1) ...`.
- `exists_positive_rat_threeSol_of_lt_hundred`: existence of a positive rational solution to
  `x * y * z * (x + y + z) = a` for every integer `1 ≤ a < 100`.

## Source correspondence

- `main.tex` (`arXiv:2209.08157v1`), Section 4 (`Solution table`,
  lines 207–322, `\label{longtablesample}` / `\label{longtable}`).

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2209_08157

/-- The 99 positive rational solution triples `(x, y, z)` for `a = 1, ..., 99` from Table 1. -/
def smallPositiveSolutionList : List (ℚ × ℚ × ℚ) := [
  ((3 / 2 : ℚ), (4 / 3 : ℚ), (1 / 6 : ℚ)), -- a = 1
  ((5 / 2 : ℚ), (5 / 6 : ℚ), (4 / 15 : ℚ)), -- a = 2
  ((1 : ℚ), (1 : ℚ), (1 : ℚ)), -- a = 3
  ((7 / 2 : ℚ), (36 / 35 : ℚ), (7 / 30 : ℚ)), -- a = 4
  ((4 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ)), -- a = 5
  ((2 : ℚ), (3 / 2 : ℚ), (1 / 2 : ℚ)), -- a = 6
  ((10 / 3 : ℚ), (21 / 20 : ℚ), (5 / 12 : ℚ)), -- a = 7
  ((2 : ℚ), (1 : ℚ), (1 : ℚ)), -- a = 8
  ((2 : ℚ), (2 : ℚ), (1 / 2 : ℚ)), -- a = 9
  ((5 / 2 : ℚ), (4 / 3 : ℚ), (2 / 3 : ℚ)), -- a = 10
  ((2 : ℚ), (11 / 6 : ℚ), (2 / 3 : ℚ)), -- a = 11
  ((5 / 3 : ℚ), (27 / 20 : ℚ), (5 / 4 : ℚ)), -- a = 12
  ((3 / 2 : ℚ), (3 / 2 : ℚ), (4 / 3 : ℚ)), -- a = 13
  ((2 : ℚ), (4 / 3 : ℚ), (7 / 6 : ℚ)), -- a = 14
  ((3 : ℚ), (1 : ℚ), (1 : ℚ)), -- a = 15
  ((3 : ℚ), (8 / 3 : ℚ), (1 / 3 : ℚ)), -- a = 16
  ((5 / 2 : ℚ), (10 / 7 : ℚ), (34 / 35 : ℚ)), -- a = 17
  ((4 : ℚ), (3 / 2 : ℚ), (1 / 2 : ℚ)), -- a = 18
  ((3 : ℚ), (3 : ℚ), (1 / 3 : ℚ)), -- a = 19
  ((2 : ℚ), (2 : ℚ), (1 : ℚ)), -- a = 20
  ((5 / 2 : ℚ), (5 / 2 : ℚ), (3 / 5 : ℚ)), -- a = 21
  ((9 / 2 : ℚ), (25 / 6 : ℚ), (2 / 15 : ℚ)), -- a = 22
  ((5 : ℚ), (9 / 10 : ℚ), (23 / 30 : ℚ)), -- a = 23
  ((4 : ℚ), (1 : ℚ), (1 : ℚ)), -- a = 24
  ((4 : ℚ), (9 / 4 : ℚ), (5 / 12 : ℚ)), -- a = 25
  ((4 : ℚ), (2 : ℚ), (1 / 2 : ℚ)), -- a = 26
  ((9 / 4 : ℚ), (25 / 12 : ℚ), (16 / 15 : ℚ)), -- a = 27
  ((3 : ℚ), (7 / 3 : ℚ), (2 / 3 : ℚ)), -- a = 28
  ((4 : ℚ), (29 / 20 : ℚ), (4 / 5 : ℚ)), -- a = 29
  ((4 : ℚ), (15 / 4 : ℚ), (1 / 4 : ℚ)), -- a = 30
  ((8 / 3 : ℚ), (31 / 12 : ℚ), (3 / 4 : ℚ)), -- a = 31
  ((5 : ℚ), (5 / 3 : ℚ), (8 / 15 : ℚ)), -- a = 32
  ((2 : ℚ), (2 : ℚ), (3 / 2 : ℚ)), -- a = 33
  ((7 / 2 : ℚ), (7 / 3 : ℚ), (9 / 14 : ℚ)), -- a = 34
  ((3 : ℚ), (3 / 2 : ℚ), (4 / 3 : ℚ)), -- a = 35
  ((3 : ℚ), (2 : ℚ), (1 : ℚ)), -- a = 36
  ((20 : ℚ), (37 / 15 : ℚ), (1 / 30 : ℚ)), -- a = 37
  ((6 : ℚ), (12 / 7 : ℚ), (19 / 42 : ℚ)), -- a = 38
  ((4 : ℚ), (3 / 2 : ℚ), (1 : ℚ)), -- a = 39
  ((3 : ℚ), (3 : ℚ), (2 / 3 : ℚ)), -- a = 40
  ((3 : ℚ), (25 / 12 : ℚ), (16 / 15 : ℚ)), -- a = 41
  ((15 / 4 : ℚ), (7 / 5 : ℚ), (5 / 4 : ℚ)), -- a = 42
  ((9 / 2 : ℚ), (2 : ℚ), (2 / 3 : ℚ)), -- a = 43
  ((7 : ℚ), (7 / 4 : ℚ), (11 / 28 : ℚ)), -- a = 44
  ((4 : ℚ), (3 : ℚ), (1 / 2 : ℚ)), -- a = 45
  ((8 : ℚ), (25 / 12 : ℚ), (4 / 15 : ℚ)), -- a = 46
  ((25 / 6 : ℚ), (32 / 15 : ℚ), (3 / 4 : ℚ)), -- a = 47
  ((2 : ℚ), (2 : ℚ), (2 : ℚ)), -- a = 48
  ((6 : ℚ), (3 / 2 : ℚ), (2 / 3 : ℚ)), -- a = 49
  ((5 : ℚ), (5 / 2 : ℚ), (1 / 2 : ℚ)), -- a = 50
  ((4 : ℚ), (17 / 12 : ℚ), (4 / 3 : ℚ)), -- a = 51
  ((6 : ℚ), (26 / 15 : ℚ), (3 / 5 : ℚ)), -- a = 52
  ((7 / 2 : ℚ), (7 / 2 : ℚ), (4 / 7 : ℚ)), -- a = 53
  ((5 : ℚ), (8 / 5 : ℚ), (9 / 10 : ℚ)), -- a = 54
  ((5 : ℚ), (11 / 3 : ℚ), (1 / 3 : ℚ)), -- a = 55
  ((4 : ℚ), (2 : ℚ), (1 : ℚ)), -- a = 56
  ((16 / 5 : ℚ), (25 / 8 : ℚ), (4 / 5 : ℚ)), -- a = 57
  ((20 / 3 : ℚ), (6 / 5 : ℚ), (5 / 6 : ℚ)), -- a = 58
  ((5 : ℚ), (49 / 30 : ℚ), (20 / 21 : ℚ)), -- a = 59
  ((8 : ℚ), (3 / 2 : ℚ), (1 / 2 : ℚ)), -- a = 60
  ((32 / 3 : ℚ), (9 / 2 : ℚ), (1 / 12 : ℚ)), -- a = 61
  ((9 / 4 : ℚ), (25 / 12 : ℚ), (31 / 15 : ℚ)), -- a = 62
  ((3 : ℚ), (3 : ℚ), (1 : ℚ)), -- a = 63
  ((9 : ℚ), (1 : ℚ), (2 / 3 : ℚ)), -- a = 64
  ((3 : ℚ), (13 / 6 : ℚ), (3 / 2 : ℚ)), -- a = 65
  ((5 / 2 : ℚ), (5 / 2 : ℚ), (8 / 5 : ℚ)), -- a = 66
  ((15 / 2 : ℚ), (32 / 15 : ℚ), (5 / 12 : ℚ)), -- a = 67
  ((4 : ℚ), (4 : ℚ), (1 / 2 : ℚ)), -- a = 68
  ((13 / 4 : ℚ), (13 / 4 : ℚ), (23 / 26 : ℚ)), -- a = 69
  ((6 : ℚ), (35 / 6 : ℚ), (1 / 6 : ℚ)), -- a = 70
  ((10 : ℚ), (49 / 20 : ℚ), (8 / 35 : ℚ)), -- a = 71
  ((16 : ℚ), (25 / 8 : ℚ), (3 / 40 : ℚ)), -- a = 72
  ((6 : ℚ), (6 : ℚ), (1 / 6 : ℚ)), -- a = 73
  ((15 / 2 : ℚ), (10 / 3 : ℚ), (4 / 15 : ℚ)), -- a = 74
  ((4 : ℚ), (5 / 2 : ℚ), (1 : ℚ)), -- a = 75
  ((7 / 2 : ℚ), (18 / 7 : ℚ), (7 / 6 : ℚ)), -- a = 76
  ((5 : ℚ), (16 / 5 : ℚ), (11 / 20 : ℚ)), -- a = 77
  ((4 : ℚ), (13 / 4 : ℚ), (3 / 4 : ℚ)), -- a = 78
  ((8 : ℚ), (25 / 12 : ℚ), (9 / 20 : ℚ)), -- a = 79
  ((5 : ℚ), (2 : ℚ), (1 : ℚ)), -- a = 80
  ((9 / 2 : ℚ), (4 : ℚ), (1 / 2 : ℚ)), -- a = 81
  ((10 / 3 : ℚ), (5 / 2 : ℚ), (41 / 30 : ℚ)), -- a = 82
  ((5 : ℚ), (5 / 2 : ℚ), (4 / 5 : ℚ)), -- a = 83
  ((3 : ℚ), (2 : ℚ), (2 : ℚ)), -- a = 84
  ((9 : ℚ), (16 / 9 : ℚ), (17 / 36 : ℚ)), -- a = 85
  ((3 : ℚ), (8 / 3 : ℚ), (3 / 2 : ℚ)), -- a = 86
  ((9 : ℚ), (25 / 3 : ℚ), (1 / 15 : ℚ)), -- a = 87
  ((3 : ℚ), (3 : ℚ), (4 / 3 : ℚ)), -- a = 88
  ((27 / 2 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ)), -- a = 89
  ((4 : ℚ), (2 : ℚ), (3 / 2 : ℚ)), -- a = 90
  ((4 : ℚ), (9 / 4 : ℚ), (4 / 3 : ℚ)), -- a = 91
  ((5 : ℚ), (23 / 5 : ℚ), (2 / 5 : ℚ)), -- a = 92
  ((11 / 2 : ℚ), (11 / 2 : ℚ), (3 / 11 : ℚ)), -- a = 93
  ((9 / 2 : ℚ), (2 : ℚ), (4 / 3 : ℚ)), -- a = 94
  ((5 : ℚ), (4 : ℚ), (1 / 2 : ℚ)), -- a = 95
  ((4 : ℚ), (3 : ℚ), (1 : ℚ)), -- a = 96
  ((10 / 3 : ℚ), (49 / 20 : ℚ), (45 / 28 : ℚ)), -- a = 97
  ((7 / 2 : ℚ), (7 / 2 : ℚ), (1 : ℚ)), -- a = 98
  ((5 / 2 : ℚ), (5 / 2 : ℚ), (11 / 5 : ℚ)) -- a = 99
]

/-- Lookup of the `i`-th entry (`0 ≤ i < 99`, corresponding to `a = i + 1`) in
`smallPositiveSolutionList`. -/
@[expose] def smallPositiveSolution (i : Fin 99) : ℚ × ℚ × ℚ :=
  smallPositiveSolutionList.getD i.val (1, 1, 1)

theorem smallPositiveSolution_def (i : Fin 99) :
    smallPositiveSolution i = smallPositiveSolutionList.getD i.val (1, 1, 1) :=
  rfl

/-- Every entry `i : Fin 99` of `smallPositiveSolution` gives strictly positive rational numbers
`(x, y, z)` satisfying `x * y * z * (x + y + z) = i.val + 1`. -/
theorem smallPositiveSolution_valid (i : Fin 99) :
    IsPositiveRatThreeSol (i.val + 1)
      (smallPositiveSolution i).1 (smallPositiveSolution i).2.1 (smallPositiveSolution i).2.2 := by
  fin_cases i <;>
    simp [smallPositiveSolution, smallPositiveSolutionList] <;>
    norm_num

/-- Every integer `a` with `1 ≤ a < 100` admits a strictly positive rational solution `(x, y, z)`
to `x * y * z * (x + y + z) = a`. -/
theorem exists_positive_rat_threeSol_of_lt_hundred {a : ℕ} (ha₁ : 1 ≤ a) (ha₂ : a < 100) :
    ∃ x y z : ℚ, IsPositiveRatThreeSol a x y z := by
  let i : Fin 99 := ⟨a - 1, by omega⟩
  have hi : i.val + 1 = a := by simp [i]; omega
  refine ⟨(smallPositiveSolution i).1, (smallPositiveSolution i).2.1,
    (smallPositiveSolution i).2.2, ?_⟩
  rw [← hi]
  exact smallPositiveSolution_valid i

end Papers.arxiv_2209_08157
