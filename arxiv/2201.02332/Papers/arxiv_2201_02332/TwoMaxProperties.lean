module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Plantholt, Hamidreza Habibi,
   Benjamin Mussell, "On f-Derangements and Decomposing Bipartite Graphs into Paths",
   arXiv:2201.02332v1, https://arxiv.org/abs/2201.02332. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02332.TwoMax

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 (Continued): Tables 1–3, Worked Examples, and Properties 1–3

This module completes the formalization of Section 2 (`main.tex:66-163`) of Plantholt, Habibi, and
Mussell, *On f-Derangements and Decomposing Bipartite Graphs into Paths* (`arXiv:2201.02332v1`)
under standard Lean axioms:

1. **Tables 1, 2, and 3 and worked examples** (`main.tex:66-120, 130, 142, 157`):
   all 9 entries for `n = 4`, all 12 entries for `n = 5`, all 16 entries for `n = 6`, the
   illustrative `n = 4` and `n = 6` functions, both worked `D[2, 3, 1] = 298` recursion
   calculations, and `D[6, 0, 0] / 6! = 1 / 3`.
2. **Property 1** (`main.tex:147-148`):
   evenness of `numPartialFDerangements f` when `A > 0` via the collision-pair swap involution.
3. **Table monotonicity and Property 2 (boundary analysis and repair)** (`main.tex:150-154`):
   * Vertical and horizontal monotonicity (`D[A, B + 1, C] ≤ D[A, B, C + 1]` and
     `D[A + 2, B, C] ≤ D[A, B, C + 2]`).
   * Weak diagonal monotonicity `D[A + 2, B - 2, C] ≤ D[A, B, C]` for all even `A` and `B ≥ 2`.
   * Explicit counterexample to the literal strict inequality at `(A, B, C) = (2, 2, 0)` (`n = 4`),
     where `D[2, 2, 0] = D[4, 0, 0] = 8`.
   * Exact positivity characterization `0 < D[A, B, C] ↔ 3 ≤ A + B + C` (`Even A`, `0 < A`) and
     sharp repair `D[A + 2, B - 2, C] < D[A, B, C] ↔ 5 ≤ A + B + C`.
4. **Property 3** (`main.tex:159-162`):
   * Exact iterated Recursion Formula 2 identity and quantitative deficit bound
     `numDerangements (A + B) - D[A, B, 0] ≤ (A / 2) * (A + B - 2)!` (together with a concrete
     verification at `(A, B) = (2, 4)` correcting the proof's index typo `- D[A, B - 2, 0]`
     to `- D[A - 2, B, 0]`).
   * Convergence `fDerangementFraction (f n) → 1 / e` for any sequence of `2`-max functions
     directly from Section 2's Recursion Formula 2 bound.

## Main declarations

* `Papers.«arxiv-2201.02332».table1_n4`, `Papers.«arxiv-2201.02332».table2_n5`,
  `Papers.«arxiv-2201.02332».table3_n6`: exact verification of Tables 1, 2, and 3.
* `Papers.«arxiv-2201.02332».section2_example_n4_eq`,
  `Papers.«arxiv-2201.02332».section2_example_n6_partial`,
  `Papers.«arxiv-2201.02332».section2_rec1_example_2_3_1`,
  `Papers.«arxiv-2201.02332».section2_rec2_example_2_3_1`,
  `Papers.«arxiv-2201.02332».section2_extreme_n6_fraction`: Section 2 worked examples.
* `Papers.«arxiv-2201.02332».even_numPartialFDerangements_of_hasTwoMaxParams`,
  `Papers.«arxiv-2201.02332».even_twoMaxDerangements`: Property 1.
* `Papers.«arxiv-2201.02332».twoMaxDerangements_vertical_le`,
  `Papers.«arxiv-2201.02332».twoMaxDerangements_horizontal_le`,
  `Papers.«arxiv-2201.02332».twoMaxDerangements_rec2_le`,
  `Papers.«arxiv-2201.02332».not_property2_literal`,
  `Papers.«arxiv-2201.02332».twoMaxDerangements_pos_iff_of_pos`,
  `Papers.«arxiv-2201.02332».twoMaxDerangements_strict_lt_iff`: monotonicity, Property 2
  counterexample, and sharp repair.
* `Papers.«arxiv-2201.02332».twoMaxDerangements_iter_rec2`,
  `Papers.«arxiv-2201.02332».numDerangements_sub_twoMaxDerangements_le`,
  `Papers.«arxiv-2201.02332».property3_proof_step_counterexample`,
  `Papers.«arxiv-2201.02332».tendsto_fDerangementFraction_of_isKMax_two`: Property 3.

## Source correspondence

* `main.tex` (`arXiv:2201.02332v1`), Section 2 (`L66-163`).

## Formalization notes

* Property 2 (`main.tex:153-154`): strict inequality `D[A, B, C] > D[A + 2, B - 2, C]` fails at
  `(A, B, C) = (2, 2, 0)` where `D[2, 2, 0] = D[4, 0, 0] = 8` (`not_property2_literal`). The sharp
  characterization is `5 ≤ A + B + C` (`twoMaxDerangements_strict_lt_iff`).
* Proof of Property 3 (`main.tex:161`): the intermediate rewrite of Recursion Formula 2 writes
  `D[A, B, 0] = D[A - 2, B + 2, 0] - D[A, B - 2, 0]` instead of `- D[A - 2, B, 0]`, which fails
  at `(A, B) = (2, 4)` (`property3_proof_step_counterexample`); using `- D[A - 2, B, 0]` gives the
  stated `A / 2` terms bounded by `(n - 2)!` and proves Property 3 unmodified.
-/

public section

open Filter Topology
open scoped Nat

namespace Papers.arxiv_2201_02332

/-! ### 1. Tables 1, 2, and 3 and Section 2 Worked Examples (`main.tex:66-120, 130, 142, 157`) -/

section TablesAndExamples

/-- Specialization of Recursion Formula 1 at `A = 0, B = 1`: `D[0, 1, C] = C * C!`. -/
theorem twoMaxDerangements_zero_one (C : ℕ) :
    twoMaxDerangements 0 1 C = C * C.factorial := by
  have h := twoMaxDerangements_rec1_succ ⟨0, rfl⟩ 0 C
  simpa [twoMaxDerangements_zero_zero] using h

/-- Specialization of Recursion Formula 1 at `A = 0, B ≥ 2`:
`D[0, B + 2, C] = C * D[0, B + 1, C] + (B + 1) * D[0, B, C + 1]`. -/
theorem twoMaxDerangements_zero_add_two (B C : ℕ) :
    twoMaxDerangements 0 (B + 2) C =
      C * twoMaxDerangements 0 (B + 1) C + (B + 1) * twoMaxDerangements 0 B (C + 1) := by
  have h := twoMaxDerangements_rec1_succ ⟨0, rfl⟩ (B + 1) C
  simpa using h

private lemma rec2_step {A : ℕ} (hA : Even A) (B C : ℕ) :
    twoMaxDerangements (A + 2) B C + twoMaxDerangements A B C =
      twoMaxDerangements A (B + 2) C :=
  (twoMaxDerangements_rec2 hA B C).symm

/-- Small base value `D[2, 0, 0] = 0` (`n = 2`). -/
theorem twoMaxDerangements_2_0_0 : twoMaxDerangements 2 0 0 = 0 := by
  have h000 : twoMaxDerangements 0 0 0 = 1 := by rw [twoMaxDerangements_zero_zero]; decide
  have h010 : twoMaxDerangements 0 1 0 = 0 := by rw [twoMaxDerangements_zero_one]; decide
  have h001 : twoMaxDerangements 0 0 1 = 1 := by rw [twoMaxDerangements_zero_zero]; decide
  have h020 : twoMaxDerangements 0 2 0 = 1 := by
    rw [twoMaxDerangements_zero_add_two, h010, h001]
  have h : twoMaxDerangements 2 0 0 + twoMaxDerangements 0 0 0 = twoMaxDerangements 0 2 0 :=
    rec2_step ⟨0, rfl⟩ 0 0
  omega

/-- Small base value `D[2, 0, 1] = 2` (`n = 3`). -/
theorem twoMaxDerangements_2_0_1 : twoMaxDerangements 2 0 1 = 2 := by
  have h001 : twoMaxDerangements 0 0 1 = 1 := by rw [twoMaxDerangements_zero_zero]; decide
  have h011 : twoMaxDerangements 0 1 1 = 1 := by rw [twoMaxDerangements_zero_one]; decide
  have h002 : twoMaxDerangements 0 0 2 = 2 := by rw [twoMaxDerangements_zero_zero]; decide
  have h021 : twoMaxDerangements 0 2 1 = 3 := by
    rw [twoMaxDerangements_zero_add_two, h011, h002]
  have h : twoMaxDerangements 2 0 1 + twoMaxDerangements 0 0 1 = twoMaxDerangements 0 2 1 :=
    rec2_step ⟨0, rfl⟩ 0 1
  omega

/-- Small base value `D[2, 1, 0] = 2` (`n = 3`). -/
theorem twoMaxDerangements_2_1_0 : twoMaxDerangements 2 1 0 = 2 := by
  have h010 : twoMaxDerangements 0 1 0 = 0 := by rw [twoMaxDerangements_zero_one]; decide
  have h011 : twoMaxDerangements 0 1 1 = 1 := by rw [twoMaxDerangements_zero_one]; decide
  have h020 : twoMaxDerangements 0 2 0 = 1 := by
    rw [twoMaxDerangements_zero_add_two, h010, twoMaxDerangements_zero_zero]; decide
  have h030 : twoMaxDerangements 0 3 0 = 2 := by
    rw [twoMaxDerangements_zero_add_two, h020, h011]
  have h : twoMaxDerangements 2 1 0 + twoMaxDerangements 0 1 0 = twoMaxDerangements 0 3 0 :=
    rec2_step ⟨0, rfl⟩ 1 0
  omega

/-- **Table 1** (`main.tex:68-83`): all 9 values of `D[A, B, C]` for `n = A + B + C = 4`. -/
theorem table1_n4 :
    twoMaxDerangements 0 0 4 = 24 ∧
    twoMaxDerangements 0 1 3 = 18 ∧
    twoMaxDerangements 0 2 2 = 14 ∧
    twoMaxDerangements 0 3 1 = 11 ∧
    twoMaxDerangements 0 4 0 = 9 ∧
    twoMaxDerangements 2 0 2 = 12 ∧
    twoMaxDerangements 2 1 1 = 10 ∧
    twoMaxDerangements 2 2 0 = 8 ∧
    twoMaxDerangements 4 0 0 = 8 := by
  have h000 : twoMaxDerangements 0 0 0 = 1 := by rw [twoMaxDerangements_zero_zero]; decide
  have h001 : twoMaxDerangements 0 0 1 = 1 := by rw [twoMaxDerangements_zero_zero]; decide
  have h002 : twoMaxDerangements 0 0 2 = 2 := by rw [twoMaxDerangements_zero_zero]; decide
  have h003 : twoMaxDerangements 0 0 3 = 6 := by rw [twoMaxDerangements_zero_zero]; decide
  have h004 : twoMaxDerangements 0 0 4 = 24 := by rw [twoMaxDerangements_zero_zero]; decide
  have h010 : twoMaxDerangements 0 1 0 = 0 := by rw [twoMaxDerangements_zero_one]; decide
  have h011 : twoMaxDerangements 0 1 1 = 1 := by rw [twoMaxDerangements_zero_one]; decide
  have h012 : twoMaxDerangements 0 1 2 = 4 := by rw [twoMaxDerangements_zero_one]; decide
  have h013 : twoMaxDerangements 0 1 3 = 18 := by rw [twoMaxDerangements_zero_one]; decide
  have h020 : twoMaxDerangements 0 2 0 = 1 := by
    rw [twoMaxDerangements_zero_add_two, h010, h001]
  have h021 : twoMaxDerangements 0 2 1 = 3 := by
    rw [twoMaxDerangements_zero_add_two, h011, h002]
  have h022 : twoMaxDerangements 0 2 2 = 14 := by
    rw [twoMaxDerangements_zero_add_two, h012, h003]
  have h030 : twoMaxDerangements 0 3 0 = 2 := by
    rw [twoMaxDerangements_zero_add_two, h020, h011]
  have h031 : twoMaxDerangements 0 3 1 = 11 := by
    rw [twoMaxDerangements_zero_add_two, h021, h012]
  have h040 : twoMaxDerangements 0 4 0 = 9 := by
    rw [twoMaxDerangements_zero_add_two, h030, h021]
  have h202 : twoMaxDerangements 2 0 2 = 12 := by
    have : twoMaxDerangements 2 0 2 + twoMaxDerangements 0 0 2 = twoMaxDerangements 0 2 2 :=
      rec2_step ⟨0, rfl⟩ 0 2
    omega
  have h211 : twoMaxDerangements 2 1 1 = 10 := by
    have : twoMaxDerangements 2 1 1 + twoMaxDerangements 0 1 1 = twoMaxDerangements 0 3 1 :=
      rec2_step ⟨0, rfl⟩ 1 1
    omega
  have h220 : twoMaxDerangements 2 2 0 = 8 := by
    have : twoMaxDerangements 2 2 0 + twoMaxDerangements 0 2 0 = twoMaxDerangements 0 4 0 :=
      rec2_step ⟨0, rfl⟩ 2 0
    omega
  have h400 : twoMaxDerangements 4 0 0 = 8 := by
    have h200 := twoMaxDerangements_2_0_0
    have : twoMaxDerangements 4 0 0 + twoMaxDerangements 2 0 0 = twoMaxDerangements 2 2 0 :=
      rec2_step ⟨1, rfl⟩ 0 0
    omega
  exact ⟨h004, h013, h022, h031, h040, h202, h211, h220, h400⟩

/-- **Table 2** (`main.tex:85-101`): all 12 values of `D[A, B, C]` for `n = A + B + C = 5`. -/
theorem table2_n5 :
    twoMaxDerangements 0 0 5 = 120 ∧
    twoMaxDerangements 0 1 4 = 96 ∧
    twoMaxDerangements 0 2 3 = 78 ∧
    twoMaxDerangements 0 3 2 = 64 ∧
    twoMaxDerangements 0 4 1 = 53 ∧
    twoMaxDerangements 0 5 0 = 44 ∧
    twoMaxDerangements 2 0 3 = 72 ∧
    twoMaxDerangements 2 1 2 = 60 ∧
    twoMaxDerangements 2 2 1 = 50 ∧
    twoMaxDerangements 2 3 0 = 42 ∧
    twoMaxDerangements 4 0 1 = 48 ∧
    twoMaxDerangements 4 1 0 = 40 := by
  have ⟨h004, h013, h022, h031, h040, _, _, _, _⟩ := table1_n4
  have h003 : twoMaxDerangements 0 0 3 = 6 := by rw [twoMaxDerangements_zero_zero]; decide
  have h012 : twoMaxDerangements 0 1 2 = 4 := by rw [twoMaxDerangements_zero_one]; decide
  have h021 : twoMaxDerangements 0 2 1 = 3 := by
    rw [twoMaxDerangements_zero_add_two, twoMaxDerangements_zero_one,
      twoMaxDerangements_zero_zero]; decide
  have h030 : twoMaxDerangements 0 3 0 = 2 := by
    rw [twoMaxDerangements_zero_add_two, twoMaxDerangements_zero_one]
    have h020 : twoMaxDerangements 0 2 0 = 1 := by
      rw [twoMaxDerangements_zero_add_two, twoMaxDerangements_zero_one,
        twoMaxDerangements_zero_zero]; decide
    rw [h020]; decide
  have h005 : twoMaxDerangements 0 0 5 = 120 := by rw [twoMaxDerangements_zero_zero]; decide
  have h014 : twoMaxDerangements 0 1 4 = 96 := by rw [twoMaxDerangements_zero_one]; decide
  have h023 : twoMaxDerangements 0 2 3 = 78 := by
    rw [twoMaxDerangements_zero_add_two, h013, h004]
  have h032 : twoMaxDerangements 0 3 2 = 64 := by
    rw [twoMaxDerangements_zero_add_two, h022, h013]
  have h041 : twoMaxDerangements 0 4 1 = 53 := by
    rw [twoMaxDerangements_zero_add_two, h031, h022]
  have h050 : twoMaxDerangements 0 5 0 = 44 := by
    rw [twoMaxDerangements_zero_add_two, h040, h031]
  have h203 : twoMaxDerangements 2 0 3 = 72 := by
    have : twoMaxDerangements 2 0 3 + twoMaxDerangements 0 0 3 = twoMaxDerangements 0 2 3 :=
      rec2_step ⟨0, rfl⟩ 0 3
    omega
  have h212 : twoMaxDerangements 2 1 2 = 60 := by
    have : twoMaxDerangements 2 1 2 + twoMaxDerangements 0 1 2 = twoMaxDerangements 0 3 2 :=
      rec2_step ⟨0, rfl⟩ 1 2
    omega
  have h221 : twoMaxDerangements 2 2 1 = 50 := by
    have : twoMaxDerangements 2 2 1 + twoMaxDerangements 0 2 1 = twoMaxDerangements 0 4 1 :=
      rec2_step ⟨0, rfl⟩ 2 1
    omega
  have h230 : twoMaxDerangements 2 3 0 = 42 := by
    have : twoMaxDerangements 2 3 0 + twoMaxDerangements 0 3 0 = twoMaxDerangements 0 5 0 :=
      rec2_step ⟨0, rfl⟩ 3 0
    omega
  have h401 : twoMaxDerangements 4 0 1 = 48 := by
    have h201 := twoMaxDerangements_2_0_1
    have : twoMaxDerangements 4 0 1 + twoMaxDerangements 2 0 1 = twoMaxDerangements 2 2 1 :=
      rec2_step ⟨1, rfl⟩ 0 1
    omega
  have h410 : twoMaxDerangements 4 1 0 = 40 := by
    have h210 := twoMaxDerangements_2_1_0
    have : twoMaxDerangements 4 1 0 + twoMaxDerangements 2 1 0 = twoMaxDerangements 2 3 0 :=
      rec2_step ⟨1, rfl⟩ 1 0
    omega
  exact ⟨h005, h014, h023, h032, h041, h050, h203, h212, h221, h230, h401, h410⟩

/-- **Table 3** (`main.tex:103-120`): all 16 values of `D[A, B, C]` for `n = A + B + C = 6`. -/
theorem table3_n6 :
    twoMaxDerangements 0 0 6 = 720 ∧
    twoMaxDerangements 0 1 5 = 600 ∧
    twoMaxDerangements 0 2 4 = 504 ∧
    twoMaxDerangements 0 3 3 = 426 ∧
    twoMaxDerangements 0 4 2 = 362 ∧
    twoMaxDerangements 0 5 1 = 309 ∧
    twoMaxDerangements 0 6 0 = 265 ∧
    twoMaxDerangements 2 0 4 = 480 ∧
    twoMaxDerangements 2 1 3 = 408 ∧
    twoMaxDerangements 2 2 2 = 348 ∧
    twoMaxDerangements 2 3 1 = 298 ∧
    twoMaxDerangements 2 4 0 = 256 ∧
    twoMaxDerangements 4 0 2 = 336 ∧
    twoMaxDerangements 4 1 1 = 288 ∧
    twoMaxDerangements 4 2 0 = 248 ∧
    twoMaxDerangements 6 0 0 = 240 := by
  have ⟨h004, h013, h022, h031, h040, h202, h211, h220, _⟩ := table1_n4
  have ⟨h005, h014, h023, h032, h041, h050, _, _, _, _, _, _⟩ := table2_n5
  have h006 : twoMaxDerangements 0 0 6 = 720 := by rw [twoMaxDerangements_zero_zero]; decide
  have h015 : twoMaxDerangements 0 1 5 = 600 := by rw [twoMaxDerangements_zero_one]; decide
  have h024 : twoMaxDerangements 0 2 4 = 504 := by
    rw [twoMaxDerangements_zero_add_two, h014, h005]
  have h033 : twoMaxDerangements 0 3 3 = 426 := by
    rw [twoMaxDerangements_zero_add_two, h023, h014]
  have h042 : twoMaxDerangements 0 4 2 = 362 := by
    rw [twoMaxDerangements_zero_add_two, h032, h023]
  have h051 : twoMaxDerangements 0 5 1 = 309 := by
    rw [twoMaxDerangements_zero_add_two, h041, h032]
  have h060 : twoMaxDerangements 0 6 0 = 265 := by
    rw [twoMaxDerangements_zero_add_two, h050, h041]
  have h204 : twoMaxDerangements 2 0 4 = 480 := by
    have : twoMaxDerangements 2 0 4 + twoMaxDerangements 0 0 4 = twoMaxDerangements 0 2 4 :=
      rec2_step ⟨0, rfl⟩ 0 4
    omega
  have h213 : twoMaxDerangements 2 1 3 = 408 := by
    have : twoMaxDerangements 2 1 3 + twoMaxDerangements 0 1 3 = twoMaxDerangements 0 3 3 :=
      rec2_step ⟨0, rfl⟩ 1 3
    omega
  have h222 : twoMaxDerangements 2 2 2 = 348 := by
    have : twoMaxDerangements 2 2 2 + twoMaxDerangements 0 2 2 = twoMaxDerangements 0 4 2 :=
      rec2_step ⟨0, rfl⟩ 2 2
    omega
  have h231 : twoMaxDerangements 2 3 1 = 298 := by
    have : twoMaxDerangements 2 3 1 + twoMaxDerangements 0 3 1 = twoMaxDerangements 0 5 1 :=
      rec2_step ⟨0, rfl⟩ 3 1
    omega
  have h240 : twoMaxDerangements 2 4 0 = 256 := by
    have : twoMaxDerangements 2 4 0 + twoMaxDerangements 0 4 0 = twoMaxDerangements 0 6 0 :=
      rec2_step ⟨0, rfl⟩ 4 0
    omega
  have h402 : twoMaxDerangements 4 0 2 = 336 := by
    have : twoMaxDerangements 4 0 2 + twoMaxDerangements 2 0 2 = twoMaxDerangements 2 2 2 :=
      rec2_step ⟨1, rfl⟩ 0 2
    omega
  have h411 : twoMaxDerangements 4 1 1 = 288 := by
    have : twoMaxDerangements 4 1 1 + twoMaxDerangements 2 1 1 = twoMaxDerangements 2 3 1 :=
      rec2_step ⟨1, rfl⟩ 1 1
    omega
  have h420 : twoMaxDerangements 4 2 0 = 248 := by
    have : twoMaxDerangements 4 2 0 + twoMaxDerangements 2 2 0 = twoMaxDerangements 2 4 0 :=
      rec2_step ⟨1, rfl⟩ 2 0
    omega
  have h600 : twoMaxDerangements 6 0 0 = 240 := by
    have : twoMaxDerangements 6 0 0 + twoMaxDerangements 4 0 0 = twoMaxDerangements 4 2 0 :=
      rec2_step ⟨2, rfl⟩ 0 0
    have h400 : twoMaxDerangements 4 0 0 = 8 := table1_n4.2.2.2.2.2.2.2.2
    omega
  exact ⟨h006, h015, h024, h033, h042, h051, h060, h204, h213, h222, h231, h240,
    h402, h411, h420, h600⟩

/-- Section 2 worked example (`main.tex:66`): the two `n = 4` functions
`f₁ = (1 ↦ 1, 2 ↦ 2, 3 ↦ 3, 4 ↦ 3)` and `f₂ = (1 ↦ 1, 2 ↦ 2, 3 ↦ 2, 4 ↦ 4)` both have parameters
`(A, B, C) = (2, 2, 0)` and the same number `8` of `f`-derangements. -/
theorem section2_example_n4_eq :
    let f₁ : Fin 4 → Fin 4 := fun i ↦ match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2
    let f₂ : Fin 4 → Fin 4 := fun i ↦ match i with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 3
    HasTwoMaxParams 2 2 0 (fun i ↦ some (f₁ i)) ∧
      HasTwoMaxParams 2 2 0 (fun i ↦ some (f₂ i)) ∧
      numFDerangements f₁ = numFDerangements f₂ ∧
      numFDerangements f₁ = 8 := by
  intro f₁ f₂
  have hf₁ : HasTwoMaxParams 2 2 0 (fun i ↦ some (f₁ i)) := by
    rw [hasTwoMaxParams_iff, isTwoMaxPartial_iff, collisionItems_def, uniqueItems_def,
      unmappedItems_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y; rw [partialFiberFinset_def]; fin_cases y <;> decide
    · simp only [partialFiberFinset_def]; decide
    · simp only [partialFiberFinset_def]; decide
    · decide
  have hf₂ : HasTwoMaxParams 2 2 0 (fun i ↦ some (f₂ i)) := by
    rw [hasTwoMaxParams_iff, isTwoMaxPartial_iff, collisionItems_def, uniqueItems_def,
      unmappedItems_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y; rw [partialFiberFinset_def]; fin_cases y <;> decide
    · simp only [partialFiberFinset_def]; decide
    · simp only [partialFiberFinset_def]; decide
    · decide
  have h1 : numFDerangements f₁ = twoMaxDerangements 2 2 0 := by
    rw [← numPartialFDerangements_some]
    exact numPartialFDerangements_eq_twoMaxDerangements hf₁
  have h2 : numFDerangements f₂ = twoMaxDerangements 2 2 0 := by
    rw [← numPartialFDerangements_some]
    exact numPartialFDerangements_eq_twoMaxDerangements hf₂
  have h8 : twoMaxDerangements 2 2 0 = 8 := table1_n4.2.2.2.2.2.2.2.1
  exact ⟨hf₁, hf₂, h1.trans h2.symm, h1.trans h8⟩

/-- Section 2 worked partial-function example (`main.tex:66`): on `n = 6`, the partial function
`f(1)=1, f(2)=2, f(3)=2, f(4)=4, f(5)=5, f(6)` undefined has parameters `(A, B, C) = (2, 3, 1)`
and `298` `f`-derangements. -/
theorem section2_example_n6_partial :
    let f : Fin 6 → Option (Fin 6) :=
      fun i ↦ match i with
        | 0 => some 0 | 1 => some 1 | 2 => some 1 | 3 => some 3 | 4 => some 4 | 5 => none
    HasTwoMaxParams 2 3 1 f ∧ numPartialFDerangements f = 298 := by
  intro f
  have hf : HasTwoMaxParams 2 3 1 f := by
    rw [hasTwoMaxParams_iff, isTwoMaxPartial_iff, collisionItems_def, uniqueItems_def,
      unmappedItems_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y; rw [partialFiberFinset_def]; fin_cases y <;> decide
    · simp only [partialFiberFinset_def]; decide
    · simp only [partialFiberFinset_def]; decide
    · decide
  refine ⟨hf, ?_⟩
  rw [numPartialFDerangements_eq_twoMaxDerangements hf]
  exact table3_n6.2.2.2.2.2.2.2.2.2.2.1

/-- Section 2 worked Recursion Formula 1 computation (`main.tex:130`):
`D[2, 3, 1] = 2 * D[2, 2, 1] + 2 * D[2, 1, 2] + 1 * D[0, 2, 3] = 298`. -/
theorem section2_rec1_example_2_3_1 :
    twoMaxDerangements 2 3 1 =
      2 * twoMaxDerangements 2 2 1 + 2 * twoMaxDerangements 2 1 2 +
        1 * twoMaxDerangements 0 2 3 ∧
      twoMaxDerangements 2 3 1 = 298 := by
  have hrec := twoMaxDerangements_rec1 (show Even 2 by decide) (show 1 ≤ 3 by decide) 1
  exact ⟨by simpa using hrec, table3_n6.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Section 2 worked Recursion Formula 2 computation (`main.tex:142`):
`D[2, 3, 1] = D[4, 1, 1] + D[2, 1, 1] = 288 + 10 = 298`. -/
theorem section2_rec2_example_2_3_1 :
    twoMaxDerangements 2 3 1 = twoMaxDerangements 4 1 1 + twoMaxDerangements 2 1 1 ∧
      twoMaxDerangements 4 1 1 = 288 ∧
      twoMaxDerangements 2 1 1 = 10 ∧
      twoMaxDerangements 2 3 1 = 298 := by
  have hrec := twoMaxDerangements_rec2_sub (show Even 2 by decide) (show 2 ≤ 3 by decide) 1
  exact ⟨by simpa using hrec, table3_n6.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    table1_n4.2.2.2.2.2.2.1, table3_n6.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Section 2 extreme `n = 6` fraction (`main.tex:157`): `D[6, 0, 0] / 6! = 240 / 720 = 1 / 3`. -/
theorem section2_extreme_n6_fraction :
    (twoMaxDerangements 6 0 0 : ℝ) / ((6 : ℕ).factorial : ℝ) = 1 / 3 := by
  have h600 : twoMaxDerangements 6 0 0 = 240 := table3_n6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [h600]
  norm_num [Nat.factorial]

end TablesAndExamples

/-! ### 2. Property 1: Evenness When `A > 0` (`main.tex:147-148`) -/

section Property1

private lemma even_card_of_fixedPointFree_involutive {β : Type*} [Fintype β]
    (ι : β → β) (hinv : Function.Involutive ι) (hne : ∀ b : β, ι b ≠ b) :
    Even (Fintype.card β) := by
  classical
  let e : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  let S : Finset β := Finset.univ.filter (fun b ↦ e b < e (ι b))
  have hdisj : Disjoint S (S.image ι) := by
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    rcases Finset.mem_image.mp hb₂ with ⟨a, ha, rfl⟩
    have hlt₁ : e (ι a) < e (ι (ι a)) := (Finset.mem_filter.mp hb₁).2
    have hlt₂ : e a < e (ι a) := (Finset.mem_filter.mp ha).2
    rw [hinv a] at hlt₁
    exact lt_asymm hlt₁ hlt₂
  have hcover : S ∪ S.image ι = Finset.univ := by
    ext b
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true, S,
      Finset.mem_filter, true_and]
    rcases lt_trichotomy (e b) (e (ι b)) with hlt | heq | hgt
    · exact Or.inl hlt
    · exact absurd (e.injective heq).symm (hne b)
    · exact Or.inr ⟨ι b, by rwa [hinv b], hinv b⟩
  have hcard : Fintype.card β = S.card + S.card := by
    rw [← Finset.card_univ, ← hcover, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hinv.injective]
  exact ⟨S.card, hcard⟩

/-- **Property 1** (`main.tex:147-148`): if a partial function `f : α → Option α` maps two distinct
elements `x₁ ≠ x₂` to the same target value `some y`, then swapping the images of `x₁` and `x₂`
pairs all partial `f`-derangements, so `numPartialFDerangements f` is even. -/
theorem even_numPartialFDerangements_of_exists_collision {α : Type*} [Fintype α] [DecidableEq α]
    {f : α → Option α} {x₁ x₂ y : α} (hne : x₁ ≠ x₂) (h₁ : f x₁ = some y) (h₂ : f x₂ = some y) :
    Even (numPartialFDerangements f) := by
  rw [numPartialFDerangements_def]
  let sw : Equiv.Perm α := Equiv.swap x₁ x₂
  let ι : partialFDerangements f → partialFDerangements f := fun g ↦
    ⟨g.1 * sw, mem_partialFDerangements_iff.mpr fun x hx ↦ by
      by_cases hx₁ : x = x₁
      · subst hx₁
        have hg₂ := mem_partialFDerangements_iff.mp g.2 x₂
        simp only [sw, Equiv.Perm.mul_apply, Equiv.swap_apply_left] at hx
        exact hg₂ (h₂.trans (h₁.symm.trans hx))
      · by_cases hx₂ : x = x₂
        · subst hx₂
          have hg₁ := mem_partialFDerangements_iff.mp g.2 x₁
          simp only [sw, Equiv.Perm.mul_apply, Equiv.swap_apply_right] at hx
          exact hg₁ (h₁.trans (h₂.symm.trans hx))
        · have hgx := mem_partialFDerangements_iff.mp g.2 x
          simp only [sw, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx₁ hx₂] at hx
          exact hgx hx⟩
  refine even_card_of_fixedPointFree_involutive ι ?_ ?_
  · intro g
    apply Subtype.ext
    change g.1 * sw * sw = g.1
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  · intro g hEq
    have hval := congrArg (fun p : partialFDerangements f ↦ p.1 x₁) hEq
    simp only [ι, sw, Equiv.Perm.mul_apply, Equiv.swap_apply_left] at hval
    exact hne (g.1.injective hval).symm

/-- **Property 1** (`main.tex:147-148`): for any partial `2`-max function `f` with parameter
`A > 0`, the number of `f`-derangements is even. -/
theorem even_numPartialFDerangements_of_hasTwoMaxParams {α : Type*} [Fintype α] [DecidableEq α]
    {A B C : ℕ} {f : α → Option α} (hf : HasTwoMaxParams A B C f) (hA : 0 < A) :
    Even (numPartialFDerangements f) := by
  have hcardA : (collisionItems f).card = A := (hasTwoMaxParams_iff.mp hf).2.1
  have hne : (collisionItems f).Nonempty := Finset.card_pos.mp (hcardA.symm ▸ hA)
  rcases hne with ⟨x₁, hx₁⟩
  rcases mem_collisionItems_iff.mp hx₁ with ⟨y, hfx₁, hcard⟩
  have herase : 0 < ((partialFiberFinset f y).erase x₁).card := by
    rw [Finset.card_erase_of_mem (mem_partialFiberFinset_iff.mpr hfx₁), hcard]
    omega
  rcases Finset.card_pos.mp herase with ⟨x₂, hx₂⟩
  rcases Finset.mem_erase.mp hx₂ with ⟨hne₂₁, hmem₂⟩
  exact even_numPartialFDerangements_of_exists_collision hne₂₁.symm hfx₁
    (mem_partialFiberFinset_iff.mp hmem₂)

/-- **Property 1** (`main.tex:147-148`) for `D[A, B, C]`: whenever `A` is even and `A > 0`,
`twoMaxDerangements A B C` is even. -/
theorem even_twoMaxDerangements {A : ℕ} (hA : Even A) (hApos : 0 < A) (B C : ℕ) :
    Even (twoMaxDerangements A B C) := by
  rw [twoMaxDerangements_def]
  exact even_numPartialFDerangements_of_hasTwoMaxParams
    (hasTwoMaxParams_canonicalTwoMaxPartial hA) hApos

/-- Total-function form of **Property 1** (`main.tex:147-148`): any function `f : α → α` with two
distinct colliding elements has an even number of `f`-derangements. -/
theorem even_numFDerangements_of_exists_collision {α : Type*} [Fintype α] [DecidableEq α]
    {f : α → α} {x₁ x₂ : α} (hne : x₁ ≠ x₂) (hEq : f x₁ = f x₂) :
    Even (numFDerangements f) := by
  rw [← numPartialFDerangements_some]
  exact even_numPartialFDerangements_of_exists_collision hne rfl (congrArg some hEq.symm)

end Property1

/-! ### 3. Table Monotonicity and Property 2 with Erratum Repair (`main.tex:150-154`) -/

section Property2

/-- Adding forbidden values to a partial function cannot increase the number of `f`-derangements
(`main.tex:150`). -/
theorem numPartialFDerangements_le_of_restrict {α : Type*} [Fintype α] [DecidableEq α]
    {f g : α → Option α} (hsub : ∀ x y : α, f x = some y → g x = some y) :
    numPartialFDerangements g ≤ numPartialFDerangements f := by
  rw [numPartialFDerangements_def, numPartialFDerangements_def]
  refine Fintype.card_le_of_injective
    (fun p : partialFDerangements g ↦
      ⟨p.1, mem_partialFDerangements_iff.mpr fun x hx ↦
        mem_partialFDerangements_iff.mp p.2 x (hsub x (p.1 x) hx)⟩) ?_
  intro p q h
  exact Subtype.ext (congrArg (fun r : partialFDerangements f ↦ r.1) h)

/-- Vertical table monotonicity (`main.tex:150`): moving down one row for fixed `n = A + B + C + 1`
cannot increase `D[A, B, C]`, i.e., `D[A, B + 1, C] ≤ D[A, B, C + 1]`. -/
theorem twoMaxDerangements_vertical_le {A : ℕ} (hA : Even A) (B C : ℕ) :
    twoMaxDerangements A (B + 1) C ≤ twoMaxDerangements A B (C + 1) := by
  have h2A : 2 * (A / 2) = A := by rcases hA with ⟨k, rfl⟩; omega
  have hN : A + (B + 1) + C = A + B + (C + 1) := by omega
  let e : Fin (A + (B + 1) + C) ≃ Fin (A + B + (C + 1)) := finCongr hN
  let g : Fin (A + B + (C + 1)) → Option (Fin (A + B + (C + 1))) :=
    fun i ↦ (canonicalTwoMaxPartial A (B + 1) C (e.symm i)).map e
  have hcompat : ∀ x : Fin (A + (B + 1) + C),
      g (e x) = (canonicalTwoMaxPartial A (B + 1) C x).map e := by
    intro x; simp [g]
  rw [twoMaxDerangements_def, numPartialFDerangements_congr e e hcompat, twoMaxDerangements_def]
  refine numPartialFDerangements_le_of_restrict fun x y hx ↦ ?_
  rw [canonicalTwoMaxPartial_apply] at hx
  have hval : (e.symm x).1 = x.1 := rfl
  dsimp only [g]
  rw [canonicalTwoMaxPartial_apply]
  split_ifs at hx with hx₁ hx₂
  · have h1 : (e.symm x).1 < 2 * (A / 2) := hx₁
    simp only [h1, ↓reduceDIte, Option.map_some, Option.some.injEq]
    ext
    have hxy := congrArg Fin.val (Option.some.inj hx)
    simpa [e, hval] using hxy
  · have h1 : ¬ (e.symm x).1 < 2 * (A / 2) := hx₁
    have h2 : (e.symm x).1 < 2 * (A / 2) + (B + 1) := by omega
    simp only [h1, h2, ↓reduceDIte, Option.map_some, Option.some.injEq]
    ext
    have hxy := congrArg Fin.val (Option.some.inj hx)
    simpa [e, hval] using hxy

/-- Horizontal table monotonicity (`main.tex:150`): moving right one column for fixed
`n = A + B + C + 2` cannot increase `D[A, B, C]`, i.e., `D[A + 2, B, C] ≤ D[A, B, C + 2]`. -/
theorem twoMaxDerangements_horizontal_le {A : ℕ} (hA : Even A) (B C : ℕ) :
    twoMaxDerangements (A + 2) B C ≤ twoMaxDerangements A B (C + 2) := by
  have hA2 : Even (A + 2) := hA.add (by decide : Even 2)
  have h2A : 2 * (A / 2) = A := by rcases hA with ⟨k, rfl⟩; omega
  have h2A2 : 2 * ((A + 2) / 2) = A + 2 := by omega
  let f : Fin (A + 2 + B + C) → Option (Fin (A + 2 + B + C)) :=
    canonicalTwoMaxPartial (A + 2) B C
  let f' : Fin (A + 2 + B + C) → Option (Fin (A + 2 + B + C)) :=
    fun x ↦ if x.1 < 2 then none else f x
  have hf'_lt : ∀ {x : Fin (A + 2 + B + C)}, x.1 < 2 → f' x = none := fun hx ↦ by
    dsimp only [f']; split_ifs; rfl
  have hf'_ge : ∀ {x : Fin (A + 2 + B + C)}, ¬ x.1 < 2 → f' x = f x := fun hx ↦ by
    dsimp only [f']; split_ifs; rfl
  have hf_lt2 : ∀ {x : Fin (A + 2 + B + C)}, x.1 < 2 → f x = some ⟨0, by omega⟩ := fun {x} hx ↦ by
    dsimp only [f]; rw [canonicalTwoMaxPartial_apply]
    have hlt : x.1 < 2 * ((A + 2) / 2) := by omega
    simp only [hlt, ↓reduceDIte, Option.some.injEq, Fin.ext_iff]; omega
  have hf_ge2_ne0 : ∀ {x y : Fin (A + 2 + B + C)}, ¬ x.1 < 2 → f x = some y → y.1 ≠ 0 := by
    intro x y hx hfy
    dsimp only [f] at hfy; rw [canonicalTwoMaxPartial_apply] at hfy
    split_ifs at hfy with h1 h2
    · have := congrArg Fin.val (Option.some.inj hfy); dsimp at this; omega
    · have := congrArg Fin.val (Option.some.inj hfy); dsimp at this; omega
  have hfib0 : partialFiberFinset f ⟨0, by omega⟩ = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext z
    simp only [mem_partialFiberFinset_iff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    by_cases hz : z.1 < 2
    · rw [hf_lt2 hz]; simp only [true_iff]; omega
    · constructor
      · intro hfz; exact absurd rfl (hf_ge2_ne0 hz hfz)
      · intro h01; omega
  have h01ne : (⟨0, by omega⟩ : Fin (A + 2 + B + C)) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have hfib' : ∀ y : Fin (A + 2 + B + C),
      partialFiberFinset f' y = if y.1 = 0 then ∅ else partialFiberFinset f y := by
    intro y
    split_ifs with hy
    · ext x
      simp only [mem_partialFiberFinset_iff, Finset.notMem_empty, iff_false]
      by_cases hx : x.1 < 2
      · rw [hf'_lt hx]; simp
      · rw [hf'_ge hx]; intro hfx; exact hf_ge2_ne0 hx hfx hy
    · ext x
      simp only [mem_partialFiberFinset_iff]
      by_cases hx : x.1 < 2
      · rw [hf'_lt hx, hf_lt2 hx]
        simp only [reduceCtorEq, false_iff, Option.some.injEq]
        intro hEq; exact hy (congrArg Fin.val hEq.symm)
      · rw [hf'_ge hx]
  have hfFull : HasTwoMaxParams (A + 2) B C f := hasTwoMaxParams_canonicalTwoMaxPartial hA2
  have hfFull' := hasTwoMaxParams_iff.mp hfFull
  have hf' : HasTwoMaxParams A B (C + 2) f' := by
    rw [hasTwoMaxParams_iff, isTwoMaxPartial_iff]
    refine ⟨fun y ↦ ?_, ?_, ?_, ?_⟩
    · rw [hfib' y]; split_ifs
      · simp
      · exact isTwoMaxPartial_iff.mp hfFull'.1 y
    · have hEq : collisionItems f' =
          (collisionItems f) \ {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext x
        simp only [mem_collisionItems_iff, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        by_cases hx : x.1 < 2
        · constructor
          · rintro ⟨y, hfy, _⟩; rw [hf'_lt hx] at hfy; cases hfy
          · rintro ⟨_, hnot⟩; exfalso; exact hnot (by omega)
        · constructor
          · rintro ⟨y, hfy, hc⟩
            rw [hf'_ge hx] at hfy
            have hy0 : y.1 ≠ 0 := hf_ge2_ne0 hx hfy
            rw [hfib' y, ite_eq_right_iff.mpr (fun h ↦ absurd h hy0)] at hc
            exact ⟨⟨y, hfy, hc⟩, by omega⟩
          · rintro ⟨⟨y, hfy, hc⟩, _⟩
            have hy0 : y.1 ≠ 0 := hf_ge2_ne0 hx hfy
            exact ⟨y, by rw [hf'_ge hx]; exact hfy,
              by rw [hfib' y, ite_eq_right_iff.mpr (fun h ↦ absurd h hy0)]; exact hc⟩
      have hsub01 : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (A + 2 + B + C))) ⊆
          collisionItems f := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        have h01 : x.1 < 2 := by rcases hx with rfl | rfl <;> simp
        rw [mem_collisionItems_iff]
        exact ⟨⟨0, by omega⟩, hf_lt2 h01, by rw [hfib0, Finset.card_pair h01ne]⟩
      rw [hEq, Finset.card_sdiff_of_subset hsub01, hfFull'.2.1, Finset.card_pair h01ne]
      omega
    · have hEq : uniqueItems f' = uniqueItems f := by
        ext x
        simp only [mem_uniqueItems_iff]
        by_cases hx : x.1 < 2
        · constructor
          · rintro ⟨y, hfy, _⟩; rw [hf'_lt hx] at hfy; cases hfy
          · rintro ⟨y, hfy, hc⟩
            rw [hf_lt2 hx, Option.some.injEq] at hfy
            rw [← hfy, hfib0, Finset.card_pair h01ne] at hc
            omega
        · constructor
          · rintro ⟨y, hfy, hc⟩
            rw [hf'_ge hx] at hfy
            have hy0 : y.1 ≠ 0 := hf_ge2_ne0 hx hfy
            rw [hfib' y, ite_eq_right_iff.mpr (fun h ↦ absurd h hy0)] at hc
            exact ⟨y, hfy, hc⟩
          · rintro ⟨y, hfy, hc⟩
            have hy0 : y.1 ≠ 0 := hf_ge2_ne0 hx hfy
            exact ⟨y, by rw [hf'_ge hx]; exact hfy,
              by rw [hfib' y, ite_eq_right_iff.mpr (fun h ↦ absurd h hy0)]; exact hc⟩
      rw [hEq, hfFull'.2.2.1]
    · have hEq : unmappedItems f' =
          unmappedItems f ∪ {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext x
        simp only [mem_unmappedItems_iff, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        by_cases hx : x.1 < 2
        · rw [hf'_lt hx]; exact ⟨fun _ ↦ Or.inr (by omega), fun _ ↦ rfl⟩
        · rw [hf'_ge hx]
          exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id (fun h01 ↦ by omega)⟩
      have hdisj : Disjoint (unmappedItems f) {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [mem_unmappedItems_iff] at hx₁
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₂
        have h01 : x.1 < 2 := by rcases hx₂ with rfl | rfl <;> simp
        rw [hf_lt2 h01] at hx₁
        cases hx₁
      rw [hEq, Finset.card_union_of_disjoint hdisj, hfFull'.2.2.2, Finset.card_pair h01ne]
  rw [twoMaxDerangements_def, ← numPartialFDerangements_eq_twoMaxDerangements hf']
  refine numPartialFDerangements_le_of_restrict fun x y hx ↦ ?_
  by_cases hx2 : x.1 < 2
  · rw [hf'_lt hx2] at hx; cases hx
  · rwa [hf'_ge hx2] at hx

/-- Weak diagonal monotonicity (**Property 2**, non-strict form, `main.tex:153-154`): for every
even `A` and `B ≥ 2`, `D[A + 2, B - 2, C] ≤ D[A, B, C]`. -/
theorem twoMaxDerangements_rec2_le {A B : ℕ} (hA : Even A) (hB : 2 ≤ B) (C : ℕ) :
    twoMaxDerangements (A + 2) (B - 2) C ≤ twoMaxDerangements A B C := by
  have h := twoMaxDerangements_rec2_sub hA hB C
  omega

/-- Concrete counterexample to the literal strict inequality of **Property 2** (`main.tex:153-154`)
at `(A, B, C) = (2, 2, 0)` (`n = 4`, Table 1): `D[2, 2, 0] = 8 = D[4, 0, 0]`, witnessed by the
genuine `2`-max partial function `canonicalTwoMaxPartial 2 2 0`. -/
theorem property2_counterexample_2_2_0 :
    HasTwoMaxParams 2 2 0 (canonicalTwoMaxPartial 2 2 0) ∧
      twoMaxDerangements 2 2 0 = 8 ∧
      twoMaxDerangements 4 0 0 = 8 ∧
      twoMaxDerangements 2 2 0 = twoMaxDerangements 4 0 0 := by
  have h220 : twoMaxDerangements 2 2 0 = 8 := table1_n4.2.2.2.2.2.2.2.1
  have h400 : twoMaxDerangements 4 0 0 = 8 := table1_n4.2.2.2.2.2.2.2.2
  exact ⟨hasTwoMaxParams_canonicalTwoMaxPartial (by decide), h220, h400, h220.trans h400.symm⟩

/-- Disproof of the literal universal statement of **Property 2** (`main.tex:153-154`):
`D[A + 2, B - 2, C] < D[A, B, C]` does not hold for all even `A > 0` and `B ≥ 2` (it fails at
`(A, B, C) = (2, 2, 0)`). -/
theorem not_property2_literal :
    ¬ ∀ (A B C : ℕ), Even A → 0 < A → 2 ≤ B →
        twoMaxDerangements (A + 2) (B - 2) C < twoMaxDerangements A B C := by
  intro h
  have hlt : twoMaxDerangements 4 0 0 < twoMaxDerangements 2 2 0 :=
    h 2 2 0 (by decide) (by decide) (by decide)
  have ⟨_, h220, h400, _⟩ := property2_counterexample_2_2_0
  omega

/-- Exact positivity characterization of `D[A, B, C]` when `A` is even and `A > 0`:
`0 < D[A, B, C] ↔ 3 ≤ A + B + C`. -/
theorem twoMaxDerangements_pos_iff_of_pos {A : ℕ} (hA : Even A) (hApos : 0 < A) (B C : ℕ) :
    0 < twoMaxDerangements A B C ↔ 3 ≤ A + B + C := by
  have h2A : 2 * (A / 2) = A := by rcases hA with ⟨k, rfl⟩; omega
  constructor
  · intro hpos
    by_contra hlt
    have hA2 : A = 2 := by rcases hA with ⟨k, rfl⟩; omega
    have hB0 : B = 0 := by omega
    have hC0 : C = 0 := by omega
    subst hA2; subst hB0; subst hC0
    rw [twoMaxDerangements_2_0_0] at hpos
    exact lt_irrefl 0 hpos
  · intro hge
    rw [twoMaxDerangements_def, numPartialFDerangements_def, Fintype.card_pos_iff]
    let n : ℕ := A + B + C
    have hn : 3 ≤ n := hge
    have : NeZero n := ⟨by omega⟩
    let σ : Equiv.Perm (Fin n) := Equiv.addRight (1 : Fin n)
    refine ⟨⟨σ, mem_partialFDerangements_iff.mpr fun i hi ↦ ?_⟩⟩
    have hσval : (σ i).1 = (i.1 + 1) % n := by
      change (i + (1 : Fin n)).1 = (i.1 + 1) % n
      rw [Fin.val_add]
      have h1 : (1 : Fin n).1 = 1 := Fin.val_one' (n := n) ▸ Nat.mod_eq_of_lt (by omega)
      rw [h1]
    have hcases : (σ i).1 = i.1 + 1 ∨ (i.1 + 1 = n ∧ (σ i).1 = 0) := by
      rw [hσval]
      by_cases hlt : i.1 + 1 < n
      · exact Or.inl (Nat.mod_eq_of_lt hlt)
      · have heq : i.1 + 1 = n := by omega
        exact Or.inr ⟨heq, by rw [heq, Nat.mod_self]⟩
    rw [canonicalTwoMaxPartial_apply] at hi
    split_ifs at hi with hi₁ hi₂
    · have hval : i.1 / 2 = (σ i).1 := congrArg Fin.val (Option.some.inj hi)
      rcases hcases with h1 | ⟨h1, h2⟩ <;> omega
    · have hval : A / 2 + (i.1 - 2 * (A / 2)) = (σ i).1 := congrArg Fin.val (Option.some.inj hi)
      rcases hcases with h1 | ⟨h1, h2⟩ <;> omega

/-- Sharp characterization and repair of **Property 2** (`main.tex:153-154`): for even `A > 0`
and `B ≥ 2`, strict inequality `D[A + 2, B - 2, C] < D[A, B, C]` holds if and only if
`5 ≤ A + B + C` (equivalently, `(A, B, C) ≠ (2, 2, 0)`). -/
theorem twoMaxDerangements_strict_lt_iff {A B : ℕ} (hA : Even A) (hApos : 0 < A) (hB : 2 ≤ B)
    (C : ℕ) :
    twoMaxDerangements (A + 2) (B - 2) C < twoMaxDerangements A B C ↔ 5 ≤ A + B + C := by
  rw [twoMaxDerangements_rec2_sub hA hB C]
  have hiff :
      twoMaxDerangements (A + 2) (B - 2) C <
        twoMaxDerangements (A + 2) (B - 2) C + twoMaxDerangements A (B - 2) C ↔
      0 < twoMaxDerangements A (B - 2) C := by
    omega
  rw [hiff, twoMaxDerangements_pos_iff_of_pos hA hApos (B - 2) C]
  omega

/-- Repaired **Property 2** (`main.tex:153-154`): for every even `A > 0`, `B ≥ 2`, and
`A + B + C ≥ 5`, `D[A + 2, B - 2, C] < D[A, B, C]`. -/
theorem property2_repaired {A B : ℕ} (hA : Even A) (hApos : 0 < A) (hB : 2 ≤ B) {C : ℕ}
    (hn : 5 ≤ A + B + C) :
    twoMaxDerangements (A + 2) (B - 2) C < twoMaxDerangements A B C :=
  (twoMaxDerangements_strict_lt_iff hA hApos hB C).mpr hn

end Property2

/-! ### 4. Property 3: Iterated Recurrence Bound and `1 / e` Limit (`main.tex:159-162`) -/

section Property3

/-- Exact iteration of Recursion Formula 2 (`main.tex:161`): after `k` applications,
`D[2k, B, C] + ∑_{j=0}^{k-1} D[2j, B + 2(k - 1 - j), C] = D[0, 2k + B, C]`. -/
theorem twoMaxDerangements_iter_rec2 (k B C : ℕ) :
    twoMaxDerangements (2 * k) B C +
        ∑ j ∈ Finset.range k, twoMaxDerangements (2 * j) (B + 2 * (k - 1 - j)) C =
      twoMaxDerangements 0 (2 * k + B) C := by
  induction k generalizing B with
  | zero => simp
  | succ k ih =>
    have hrec : twoMaxDerangements (2 * k) (B + 2) C =
        twoMaxDerangements (2 * (k + 1)) B C + twoMaxDerangements (2 * k) B C := by
      simpa [mul_add] using twoMaxDerangements_rec2 ⟨k, by ring⟩ B C
    have hih := ih (B + 2)
    have hsum :
        ∑ j ∈ Finset.range (k + 1), twoMaxDerangements (2 * j) (B + 2 * (k + 1 - 1 - j)) C =
          (∑ j ∈ Finset.range k, twoMaxDerangements (2 * j) (B + 2 + 2 * (k - 1 - j)) C) +
            twoMaxDerangements (2 * k) B C := by
      rw [Finset.sum_range_succ]
      have hcongr :
          ∑ j ∈ Finset.range k, twoMaxDerangements (2 * j) (B + 2 * (k + 1 - 1 - j)) C =
            ∑ j ∈ Finset.range k, twoMaxDerangements (2 * j) (B + 2 + 2 * (k - 1 - j)) C := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        congr 1
        omega
      rw [hcongr]
      simp
    rw [hsum]
    have htarget : 2 * (k + 1) + B = 2 * k + (B + 2) := by omega
    rw [htarget, ← hih, hrec]
    ring

/-- Concrete verification of the index typo in the proof of **Property 3** (`main.tex:161`):
the displayed identity `D[A, B, 0] = D[A - 2, B + 2, 0] - D[A, B - 2, 0]` fails at
`(A, B) = (2, 4)` (`256 ≠ 265 - 8 = 257`), whereas the true identity from Recursion Formula 2 is
`D[A, B, 0] = D[A - 2, B + 2, 0] - D[A - 2, B, 0]` (`256 = 265 - 9`). -/
theorem property3_proof_step_counterexample :
    twoMaxDerangements 2 4 0 = 256 ∧
      twoMaxDerangements 0 6 0 - twoMaxDerangements 2 2 0 = 257 ∧
      twoMaxDerangements 2 4 0 ≠ twoMaxDerangements 0 6 0 - twoMaxDerangements 2 2 0 ∧
      twoMaxDerangements 2 4 0 = twoMaxDerangements 0 6 0 - twoMaxDerangements 0 4 0 := by
  have h240 : twoMaxDerangements 2 4 0 = 256 := table3_n6.2.2.2.2.2.2.2.2.2.2.2.1
  have h060 : twoMaxDerangements 0 6 0 = 265 := table3_n6.2.2.2.2.2.2.1
  have h220 : twoMaxDerangements 2 2 0 = 8 := table1_n4.2.2.2.2.2.2.2.1
  have h040 : twoMaxDerangements 0 4 0 = 9 := table1_n4.2.2.2.2.1
  omega

/-- For any even `A` and any `B`, `D[A, B, 0] ≤ numDerangements (A + B)` (`main.tex:161`). -/
theorem twoMaxDerangements_le_numDerangements {A : ℕ} (hA : Even A) (B : ℕ) :
    twoMaxDerangements A B 0 ≤ numDerangements (A + B) := by
  rcases hA with ⟨k, rfl⟩
  have hiter := twoMaxDerangements_iter_rec2 k B 0
  rw [twoMaxDerangements_zero_left_zero_right] at hiter
  have hk : k + k = 2 * k := by ring
  rw [hk]
  omega

/-- Quantitative deficit bound in the proof of **Property 3** (`main.tex:161`): for even `A` and
any `B`, `D(A + B) - D[A, B, 0] ≤ (A / 2) * (A + B - 2)!`. -/
theorem numDerangements_sub_twoMaxDerangements_le {A : ℕ} (hA : Even A) (B : ℕ) :
    numDerangements (A + B) - twoMaxDerangements A B 0 ≤ (A / 2) * (A + B - 2).factorial := by
  rcases hA with ⟨k, rfl⟩
  have hk : k + k = 2 * k := by ring
  rw [hk, show 2 * k / 2 = k by omega]
  have hiter := twoMaxDerangements_iter_rec2 k B 0
  rw [twoMaxDerangements_zero_left_zero_right] at hiter
  have hdiff :
      numDerangements (2 * k + B) - twoMaxDerangements (2 * k) B 0 =
        ∑ j ∈ Finset.range k, twoMaxDerangements (2 * j) (B + 2 * (k - 1 - j)) 0 := by
    omega
  rw [hdiff]
  calc ∑ j ∈ Finset.range k, twoMaxDerangements (2 * j) (B + 2 * (k - 1 - j)) 0
      ≤ ∑ _j ∈ Finset.range k, (2 * k + B - 2).factorial := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hsumEq : 2 * j + (B + 2 * (k - 1 - j)) + 0 = 2 * k + B - 2 := by omega
        simpa [hsumEq] using twoMaxDerangements_le_factorial (2 * j) (B + 2 * (k - 1 - j)) 0
    _ = k * (2 * k + B - 2).factorial := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **Property 3** (`main.tex:159-162`): for any sequence `f n : Fin n → Fin n` of `2`-max
functions, the fraction `fDerangementFraction (f n)` converges to `1 / e` as `n → ∞`, proved
directly via Section 2's iterated Recursion Formula 2 bound. -/
theorem tendsto_fDerangementFraction_of_isKMax_two
    (f : (n : ℕ) → Fin n → Fin n) (hf : ∀ n : ℕ, IsKMax 2 (f n)) :
    Tendsto (fun n : ℕ ↦ fDerangementFraction (f n)) atTop (𝓝 (1 / Real.exp 1)) := by
  let upper : ℕ → ℝ := fun n ↦ (numDerangements n : ℝ) / (n.factorial : ℝ)
  let err : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n - 1 : ℕ) : ℝ)
  let lower : ℕ → ℝ := fun n ↦ upper n - err n
  have hUpper : Tendsto upper atTop (𝓝 (1 / Real.exp 1)) := tendsto_derangement_fraction_inv_e
  have hErr : Tendsto err atTop (𝓝 0) := by
    have hNat : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
      tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b + 1, fun n hn ↦ by omega⟩
    exact (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hNat
  have hLower : Tendsto lower atTop (𝓝 (1 / Real.exp 1)) := by
    simpa only [sub_zero] using hUpper.sub hErr
  have hParams : ∀ n : ℕ, ∃ A B : ℕ,
      Even A ∧ A + B = n ∧ numFDerangements (f n) = twoMaxDerangements A B 0 := by
    intro n
    let g : Fin n → Option (Fin n) := fun i ↦ some (f n i)
    have hg2 : IsTwoMaxPartial g := (isTwoMaxPartial_some_iff (f n)).mpr (hf n)
    have hunmap : (unmappedItems g).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have h := mem_unmappedItems_iff.mp hx
      cases h
    have hP : HasTwoMaxParams (collisionItems g).card (uniqueItems g).card 0 g :=
      hasTwoMaxParams_iff.mpr ⟨hg2, rfl, rfl, hunmap⟩
    refine ⟨(collisionItems g).card, (uniqueItems g).card, hP.even_left, ?_, ?_⟩
    · have hsum := hP.sum_eq_card
      rw [Fintype.card_fin] at hsum
      omega
    · rw [← numPartialFDerangements_some]
      exact numPartialFDerangements_eq_twoMaxDerangements hP
  have hLeUpper : ∀ᶠ n in atTop, fDerangementFraction (f n) ≤ upper n := by
    refine Eventually.of_forall fun n ↦ ?_
    rcases hParams n with ⟨A, B, hA, hAB, hEq⟩
    rw [fDerangementFraction_def, Fintype.card_fin, hEq]
    have hLe : twoMaxDerangements A B 0 ≤ numDerangements n := by
      rw [← hAB]; exact twoMaxDerangements_le_numDerangements hA B
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hLe) (by positivity)
  have hLowerLe : ∀ᶠ n in atTop, lower n ≤ fDerangementFraction (f n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    rcases hParams n with ⟨A, B, hA, hAB, hEq⟩
    rw [fDerangementFraction_def, Fintype.card_fin, hEq]
    have hLe : twoMaxDerangements A B 0 ≤ numDerangements n := by
      rw [← hAB]; exact twoMaxDerangements_le_numDerangements hA B
    have hDiffNat : numDerangements n - twoMaxDerangements A B 0 ≤ n * (n - 2).factorial := by
      calc numDerangements n - twoMaxDerangements A B 0
          ≤ (A / 2) * (n - 2).factorial := by
            rw [← hAB]; exact numDerangements_sub_twoMaxDerangements_le hA B
        _ ≤ n * (n - 2).factorial :=
            Nat.mul_le_mul_right _ (by omega)
    have hDiffReal : (numDerangements n : ℝ) - (twoMaxDerangements A B 0 : ℝ) ≤
        (n : ℝ) * ((n - 2).factorial : ℝ) := by
      have hSub : ((numDerangements n - twoMaxDerangements A B 0 : ℕ) : ℝ) =
          (numDerangements n : ℝ) - (twoMaxDerangements A B 0 : ℝ) := Nat.cast_sub hLe
      rw [← hSub]
      exact_mod_cast hDiffNat
    have hFact : n.factorial = n * (n - 1) * (n - 2).factorial := by
      have h1 : n = (n - 1) + 1 := by omega
      have h2 : n - 1 = (n - 2) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
      conv_lhs => rw [h2, Nat.factorial_succ]
      rw [← h2, mul_assoc]
    have hFactR : (n.factorial : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
      exact_mod_cast hFact
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1Pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hFact2Pos : (0 : ℝ) < ((n - 2).factorial : ℝ) := by positivity
    have hFactPos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hDivBound :
        ((numDerangements n : ℝ) - (twoMaxDerangements A B 0 : ℝ)) / (n.factorial : ℝ) ≤ err n := by
      calc ((numDerangements n : ℝ) - (twoMaxDerangements A B 0 : ℝ)) / (n.factorial : ℝ)
          ≤ ((n : ℝ) * ((n - 2).factorial : ℝ)) / (n.factorial : ℝ) :=
            div_le_div_of_nonneg_right hDiffReal hFactPos.le
        _ = err n := by
            dsimp only [err]
            rw [hFactR]
            field_simp
    have hSubDiv : upper n - (twoMaxDerangements A B 0 : ℝ) / (n.factorial : ℝ) =
        ((numDerangements n : ℝ) - (twoMaxDerangements A B 0 : ℝ)) / (n.factorial : ℝ) := by
      dsimp only [upper]
      rw [sub_div]
    dsimp only [lower]
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper hLowerLe hLeUpper

end Property3

end Papers.arxiv_2201_02332
