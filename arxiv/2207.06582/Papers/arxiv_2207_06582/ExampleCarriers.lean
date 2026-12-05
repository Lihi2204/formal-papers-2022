module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Oyem, Temitope Gbolahan Jaiyeola,
   "Parastrophes and Cosets of Soft Quasigroups", arXiv:2207.06582,
   https://arxiv.org/abs/2207.06582. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06582.Defs

/-!
# Concrete Finite Quasigroup Carriers and Printed Cayley Tables

Concrete finite quasigroup carriers (`Q6` and `Q8`), parameter domain `Param6`, and raw printed
multiplication tables from Table 2.2 and Table 3.1 of Oyem and Jaiyéọlá (`arXiv:2207.06582`).

## Main declarations

- `Papers.arxiv_2207_06582.Q6`: 6-element quasigroup carrier of Example 2.1 and Example 3.3.
- `Papers.arxiv_2207_06582.rawTable2_2OpRdivMul`,
  `Papers.arxiv_2207_06582.rawTable2_2OpLdivMul`:
  raw printed 5th (`//`) and 6th (`\\`) tables of Table 2.2.
- `Papers.arxiv_2207_06582.rawTable3_1Mul`: raw printed multiplication table of Table 3.1.
- `Papers.arxiv_2207_06582.Q8`: repaired 8-element quasigroup carrier of Table 3.1.
- `Papers.arxiv_2207_06582.Param6`: 6-element parameter universe `Fin 6` for Examples 3.1–3.3.

## Source correspondence

`main.tex` (`arXiv:2207.06582`, submitted 2022-07-13):
- Section 2.1, Example `\label{Exam0}` & Table 2.2 (lines 202–283):
  `Q6`, `rawTable2_2OpRdivMul`, `rawTable2_2OpLdivMul`.
- Section 3.1, Table 3.1 & Examples `\label{Exam1}`, `\label{Exam2}` (lines 424–498):
  `rawTable3_1Mul`, `Q8`, `Param6`.
-/

@[expose] public section

namespace Papers.arxiv_2207_06582

/-! ### Example 2.1: 6-Element Quasigroup `Q6` and Raw Table 2.2 Subtables -/

section Example2_1

/-- Carrier of the 6-element quasigroup in Example 2.1 (elements `0..5` representing `1..6`). -/
@[ext] structure Q6 where
  /-- Zero-based index in `Fin 6` (`i` represents `i + 1`). -/
  val : Fin 6

instance Q6.instDecidableEq : DecidableEq Q6 :=
  fun a b ↦ decidable_of_iff (a.val = b.val) ⟨fun h ↦ Q6.ext h, fun h ↦ h ▸ rfl⟩

instance Q6.instFintype : Fintype Q6 :=
  Fintype.ofEquiv (Fin 6) ⟨Q6.mk, Q6.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance Q6.instNontrivial : Nontrivial Q6 :=
  ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

/-- Multiplication table of `Q6` from Table 2.2 (0-based indices for `1..6`). -/
def Q6.mulVal (a b : Fin 6) : Fin 6 :=
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 5 | 0, 5 => 4
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 2 | 1, 5 => 3
  | 2, 0 => 2 | 2, 1 => 4 | 2, 2 => 3 | 2, 3 => 0 | 2, 4 => 1 | 2, 5 => 5
  | 3, 0 => 3 | 3, 1 => 5 | 3, 2 => 0 | 3, 3 => 2 | 3, 4 => 4 | 3, 5 => 1
  | 4, 0 => 4 | 4, 1 => 3 | 4, 2 => 5 | 4, 3 => 1 | 4, 4 => 0 | 4, 5 => 2
  | 5, 0 => 5 | 5, 1 => 2 | 5, 2 => 1 | 5, 3 => 4 | 5, 4 => 3 | 5, 5 => 0

/-- Left division table of `Q6` (`a \ b = c ↔ a * c = b`). -/
def Q6.ldivVal (a b : Fin 6) : Fin 6 :=
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 5 | 0, 5 => 4
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 2 | 1, 5 => 3
  | 2, 0 => 3 | 2, 1 => 4 | 2, 2 => 0 | 2, 3 => 2 | 2, 4 => 1 | 2, 5 => 5
  | 3, 0 => 2 | 3, 1 => 5 | 3, 2 => 3 | 3, 3 => 0 | 3, 4 => 4 | 3, 5 => 1
  | 4, 0 => 4 | 4, 1 => 3 | 4, 2 => 5 | 4, 3 => 1 | 4, 4 => 0 | 4, 5 => 2
  | 5, 0 => 5 | 5, 1 => 2 | 5, 2 => 1 | 5, 3 => 4 | 5, 4 => 3 | 5, 5 => 0

/-- Right division table of `Q6` (`a / b = c ↔ c * b = a`). -/
def Q6.rdivVal (a b : Fin 6) : Fin 6 :=
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 3 | 0, 3 => 2 | 0, 4 => 4 | 0, 5 => 5
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 5 | 1, 3 => 4 | 1, 4 => 2 | 1, 5 => 3
  | 2, 0 => 2 | 2, 1 => 5 | 2, 2 => 0 | 2, 3 => 3 | 2, 4 => 1 | 2, 5 => 4
  | 3, 0 => 3 | 3, 1 => 4 | 3, 2 => 2 | 3, 3 => 0 | 3, 4 => 5 | 3, 5 => 1
  | 4, 0 => 4 | 4, 1 => 2 | 4, 2 => 1 | 4, 3 => 5 | 4, 4 => 3 | 4, 5 => 0
  | 5, 0 => 5 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 0 | 5, 5 => 2

/-- Quasigroup instance on `Q6`. -/
instance Q6.instQuasigroup : Quasigroup Q6 where
  mul x y := ⟨Q6.mulVal x.val y.val⟩
  ldiv x y := ⟨Q6.ldivVal x.val y.val⟩
  rdiv x y := ⟨Q6.rdivVal x.val y.val⟩
  mul_ldiv_cancel := by decide
  ldiv_mul_cancel := by decide
  rdiv_mul_cancel := by decide
  mul_rdiv_cancel := by decide

/-- Raw printed 5th multiplication table (`//`) of Table 2.2 (0-based indices for `1..6`). -/
def rawTable2_2OpRdivMul (a b : Fin 6) : Fin 6 :=
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 3 | 1, 5 => 2
  | 2, 0 => 2 | 2, 1 => 4 | 2, 2 => 0 | 2, 3 => 3 | 2, 4 => 5 | 2, 5 => 1
  | 3, 0 => 3 | 3, 1 => 5 | 3, 2 => 2 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 4
  | 4, 0 => 5 | 4, 1 => 2 | 4, 2 => 1 | 4, 3 => 4 | 4, 4 => 0 | 4, 5 => 3
  | 5, 0 => 4 | 5, 1 => 3 | 5, 2 => 5 | 5, 3 => 1 | 5, 4 => 2 | 5, 5 => 0

/-- Raw printed 6th multiplication table (`\\`) of Table 2.2 (0-based indices for `1..6`). -/
def rawTable2_2OpLdivMul (a b : Fin 6) : Fin 6 :=
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 5 | 1, 3 => 4 | 1, 4 => 2 | 1, 5 => 3
  | 2, 0 => 3 | 2, 1 => 5 | 2, 2 => 0 | 2, 3 => 2 | 2, 4 => 1 | 2, 5 => 4
  | 3, 0 => 2 | 3, 1 => 4 | 3, 2 => 3 | 3, 3 => 0 | 3, 4 => 5 | 3, 5 => 1
  | 4, 0 => 4 | 4, 1 => 2 | 4, 2 => 1 | 4, 3 => 5 | 4, 4 => 3 | 4, 5 => 0
  | 5, 0 => 5 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 0 | 5, 5 => 2

end Example2_1

/-! ### Table 3.1, Example 3.1, and Example 3.2: 8-Element Quasigroup `Q8` -/

section Examples3_1_and_3_2

/-- Raw printed multiplication table of Table 3.1 (with Row 6 printed as `5 6 7 8 4 2 3 1`,
0-based indices `0..7` representing `1..8`). -/
def rawTable3_1Mul (a b : Fin 8) : Fin 8 :=
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, 6 => 6 | 0, 7 => 7
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 4 | 1, 6 => 7 | 1, 7 => 6
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 6 | 2, 5 => 7 | 2, 6 => 5 | 2, 7 => 4
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 7 | 3, 5 => 6 | 3, 6 => 4 | 3, 7 => 5
  | 4, 0 => 5 | 4, 1 => 4 | 4, 2 => 7 | 4, 3 => 6 | 4, 4 => 1 | 4, 5 => 0 | 4, 6 => 3 | 4, 7 => 2
  | 5, 0 => 4 | 5, 1 => 5 | 5, 2 => 6 | 5, 3 => 7 | 5, 4 => 3 | 5, 5 => 1 | 5, 6 => 2 | 5, 7 => 0
  | 6, 0 => 7 | 6, 1 => 6 | 6, 2 => 4 | 6, 3 => 5 | 6, 4 => 2 | 6, 5 => 3 | 6, 6 => 0 | 6, 7 => 1
  | 7, 0 => 6 | 7, 1 => 7 | 7, 2 => 5 | 7, 3 => 4 | 7, 4 => 3 | 7, 5 => 2 | 7, 6 => 1 | 7, 7 => 0

/-- Carrier of the repaired 8-element quasigroup `Q8` of Table 3.1 (`0..7` representing `1..8`,
with Row 6 corrected to `5 6 7 8 1 2 3 4`). -/
@[ext] structure Q8 where
  /-- Zero-based index in `Fin 8` (`i` represents `i + 1`). -/
  val : Fin 8

instance Q8.instDecidableEq : DecidableEq Q8 :=
  fun a b ↦ decidable_of_iff (a.val = b.val) ⟨fun h ↦ Q8.ext h, fun h ↦ h ▸ rfl⟩

instance Q8.instFintype : Fintype Q8 :=
  Fintype.ofEquiv (Fin 8) ⟨Q8.mk, Q8.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance Q8.instNontrivial : Nontrivial Q8 :=
  ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

/-- Repaired multiplication table of `Q8`. -/
def Q8.mulVal (a b : Fin 8) : Fin 8 :=
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, 6 => 6 | 0, 7 => 7
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 4 | 1, 6 => 7 | 1, 7 => 6
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 6 | 2, 5 => 7 | 2, 6 => 5 | 2, 7 => 4
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 7 | 3, 5 => 6 | 3, 6 => 4 | 3, 7 => 5
  | 4, 0 => 5 | 4, 1 => 4 | 4, 2 => 7 | 4, 3 => 6 | 4, 4 => 1 | 4, 5 => 0 | 4, 6 => 3 | 4, 7 => 2
  | 5, 0 => 4 | 5, 1 => 5 | 5, 2 => 6 | 5, 3 => 7 | 5, 4 => 0 | 5, 5 => 1 | 5, 6 => 2 | 5, 7 => 3
  | 6, 0 => 7 | 6, 1 => 6 | 6, 2 => 4 | 6, 3 => 5 | 6, 4 => 2 | 6, 5 => 3 | 6, 6 => 0 | 6, 7 => 1
  | 7, 0 => 6 | 7, 1 => 7 | 7, 2 => 5 | 7, 3 => 4 | 7, 4 => 3 | 7, 5 => 2 | 7, 6 => 1 | 7, 7 => 0

/-- Left division table of `Q8` (`a \ b = c ↔ a * c = b`). -/
def Q8.ldivVal (a b : Fin 8) : Fin 8 :=
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5 | 0, 6 => 6 | 0, 7 => 7
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 4 | 1, 6 => 7 | 1, 7 => 6
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 7 | 2, 5 => 6 | 2, 6 => 4 | 2, 7 => 5
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 6 | 3, 5 => 7 | 3, 6 => 5 | 3, 7 => 4
  | 4, 0 => 5 | 4, 1 => 4 | 4, 2 => 7 | 4, 3 => 6 | 4, 4 => 1 | 4, 5 => 0 | 4, 6 => 3 | 4, 7 => 2
  | 5, 0 => 4 | 5, 1 => 5 | 5, 2 => 6 | 5, 3 => 7 | 5, 4 => 0 | 5, 5 => 1 | 5, 6 => 2 | 5, 7 => 3
  | 6, 0 => 6 | 6, 1 => 7 | 6, 2 => 4 | 6, 3 => 5 | 6, 4 => 2 | 6, 5 => 3 | 6, 6 => 1 | 6, 7 => 0
  | 7, 0 => 7 | 7, 1 => 6 | 7, 2 => 5 | 7, 3 => 4 | 7, 4 => 3 | 7, 5 => 2 | 7, 6 => 0 | 7, 7 => 1

/-- Right division table of `Q8` (`a / b = c ↔ c * b = a`). -/
def Q8.rdivVal (a b : Fin 8) : Fin 8 :=
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 5 | 0, 5 => 4 | 0, 6 => 6 | 0, 7 => 7
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 4 | 1, 5 => 5 | 1, 6 => 7 | 1, 7 => 6
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 6 | 2, 5 => 7 | 2, 6 => 5 | 2, 7 => 4
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 7 | 3, 5 => 6 | 3, 6 => 4 | 3, 7 => 5
  | 4, 0 => 5 | 4, 1 => 4 | 4, 2 => 6 | 4, 3 => 7 | 4, 4 => 0 | 4, 5 => 1 | 4, 6 => 3 | 4, 7 => 2
  | 5, 0 => 4 | 5, 1 => 5 | 5, 2 => 7 | 5, 3 => 6 | 5, 4 => 1 | 5, 5 => 0 | 5, 6 => 2 | 5, 7 => 3
  | 6, 0 => 7 | 6, 1 => 6 | 6, 2 => 5 | 6, 3 => 4 | 6, 4 => 2 | 6, 5 => 3 | 6, 6 => 0 | 6, 7 => 1
  | 7, 0 => 6 | 7, 1 => 7 | 7, 2 => 4 | 7, 3 => 5 | 7, 4 => 3 | 7, 5 => 2 | 7, 6 => 1 | 7, 7 => 0

/-- Quasigroup instance on `Q8`. -/
instance Q8.instQuasigroup : Quasigroup Q8 where
  mul x y := ⟨Q8.mulVal x.val y.val⟩
  ldiv x y := ⟨Q8.ldivVal x.val y.val⟩
  rdiv x y := ⟨Q8.rdivVal x.val y.val⟩
  mul_ldiv_cancel := by decide
  ldiv_mul_cancel := by decide
  rdiv_mul_cancel := by decide
  mul_rdiv_cancel := by decide

/-- Parameter set `E = {γ₁, γ₂, γ₃, γ₄, γ₅, γ₆}` (`Fin 6`) for Examples 3.1–3.3. -/
abbrev Param6 := Fin 6

end Examples3_1_and_3_2

end Papers.arxiv_2207_06582
