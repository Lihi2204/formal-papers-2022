module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manish K Gupta, "On Modular Gray Map", arXiv:2210.16165 (v1), https://arxiv.org/abs/2210.16165.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2210_16165.Weights

/-!
# Permuted Modular Gray Maps

This module formalizes the explicit permuted modular Gray maps
`ξ^s_g : ZMod (2 ^ s) → Fin 2 → ZMod (2 ^ (s - 1))` for `s = 2, 3, 4` from Manish K Gupta,
*On Modular Gray Map* (`arXiv:2210.16165v1`), under standard Lean axioms. It establishes their
injectivity and homogeneous/Lee weight preservation, proves full homogeneous and Lee distance
isometry for `s = 2` contrasted with explicit non-isometry witnesses for `s = 3` and `s = 4`,
and develops the coordinatewise word and row-wise matrix extensions for `s = 3`.

## Main declarations

* **Permuted modular Gray map (`s = 2`)**:
  `Papers.arxiv_2210_16165.permutedModularGrayTwo`,
  `Papers.arxiv_2210_16165.permutedModularGrayTwo_injective`,
  `Papers.arxiv_2210_16165.homogeneousWeight_permutedModularGrayTwo`,
  `Papers.arxiv_2210_16165.leeWeight_permutedModularGrayTwo`,
  `Papers.arxiv_2210_16165.homogeneousDist_permutedModularGrayTwo`,
  `Papers.arxiv_2210_16165.leeDist_permutedModularGrayTwo`.
* **Permuted modular Gray map (`s = 3`)**:
  `Papers.arxiv_2210_16165.permutedModularGrayThree`,
  `Papers.arxiv_2210_16165.permutedModularGrayThree_injective`,
  `Papers.arxiv_2210_16165.homogeneousWeight_permutedModularGrayThree`,
  `Papers.arxiv_2210_16165.leeWeight_permutedModularGrayThree`,
  `Papers.arxiv_2210_16165.permutedModularGrayThree_not_isometry`,
  `Papers.arxiv_2210_16165.not_isometry_permutedModularGrayThree`.
* **Permuted modular Gray map (`s = 4`)**:
  `Papers.arxiv_2210_16165.permutedModularGrayFour`,
  `Papers.arxiv_2210_16165.permutedModularGrayFour_injective`,
  `Papers.arxiv_2210_16165.homogeneousWeight_permutedModularGrayFour`,
  `Papers.arxiv_2210_16165.permutedModularGrayFour_not_isometry`,
  `Papers.arxiv_2210_16165.not_isometry_permutedModularGrayFour`.
* **Coordinatewise word and matrix extensions (`s = 3`)**:
  `Papers.arxiv_2210_16165.permutedModularGrayThreeWord`,
  `Papers.arxiv_2210_16165.permutedModularGrayThreeWord_injective`,
  `Papers.arxiv_2210_16165.homogeneousWeight_permutedModularGrayThreeWord`,
  `Papers.arxiv_2210_16165.leeWeight_permutedModularGrayThreeWord`,
  `Papers.arxiv_2210_16165.natCard_image_permutedModularGrayThreeWord`,
  `Papers.arxiv_2210_16165.permutedModularGrayThreeMatrix`,
  `Papers.arxiv_2210_16165.permutedModularGrayThreeMatrix_injective`,
  `Papers.arxiv_2210_16165.row_permutedModularGrayThreeMatrix`,
  `Papers.arxiv_2210_16165.homogeneousWeight_permutedModularGrayThreeMatrix_row`,
  `Papers.arxiv_2210_16165.leeWeight_permutedModularGrayThreeMatrix_row`.

## Source correspondence

All references are to `mgray.tex` (`arXiv:2210.16165v1`):
* Subsection 3.1 (lines 472–528): explicit permuted modular Gray map tables for `s = 2`
  (lines 482–490), `s = 3` (lines 493–505), and `s = 4` (lines 508–528), together with row-wise
  application on `[c₀ | c₁]` two-block generator matrices (lines 541–550).

## Formalization Notes

* In `mgray.tex` (`arXiv:2210.16165v1`, lines 474–477), the general formula for the permuted
  modular Gray map `ξ^s_g` is omitted (`....`), and only the explicit tables for `s = 2, 3, 4`
  (lines 482–528) are given; this module formalizes those three explicit tables directly without
  extrapolating an unstated general formula.
-/

public section

namespace Papers.arxiv_2210_16165

open Matrix

/-! ### Permuted modular Gray map for `s = 2` -/

section PermutedTwo

/-- The permuted modular Gray map from `ZMod (2 ^ 2)` to `Fin 2 → ZMod (2 ^ 1)` defined by the
table `0 ↦ ![0, 0]`, `1 ↦ ![1, 0]`, `2 ↦ ![1, 1]`, and `3 ↦ ![0, 1]`. -/
def permutedModularGrayTwo (u : ZMod (2 ^ 2)) : Fin 2 → ZMod (2 ^ 1) :=
  match u.val with
  | 0 => ![0, 0]
  | 1 => ![1, 0]
  | 2 => ![1, 1]
  | 3 => ![0, 1]
  | _ => 0

theorem permutedModularGrayTwo_def (u : ZMod (2 ^ 2)) :
    permutedModularGrayTwo u =
      match u.val with
      | 0 => ![0, 0]
      | 1 => ![1, 0]
      | 2 => ![1, 1]
      | 3 => ![0, 1]
      | _ => 0 := (rfl)

@[simp]
theorem permutedModularGrayTwo_zero : permutedModularGrayTwo 0 = 0 := by decide

/-- Evaluation of `permutedModularGrayTwo` at `0` in pair form `![0, 0]`. -/
theorem permutedModularGrayTwo_apply_zero : permutedModularGrayTwo 0 = ![0, 0] := by decide

@[simp]
theorem permutedModularGrayTwo_one : permutedModularGrayTwo 1 = ![1, 0] := by decide

@[simp]
theorem permutedModularGrayTwo_two : permutedModularGrayTwo 2 = ![1, 1] := by decide

@[simp]
theorem permutedModularGrayTwo_three : permutedModularGrayTwo 3 = ![0, 1] := by decide

/-- The permuted modular Gray map for `s = 2` is injective. -/
theorem permutedModularGrayTwo_injective : Function.Injective permutedModularGrayTwo := by
  decide

@[simp]
theorem permutedModularGrayTwo_eq_zero_iff {u : ZMod (2 ^ 2)} :
    permutedModularGrayTwo u = 0 ↔ u = 0 :=
  ⟨fun h ↦ permutedModularGrayTwo_injective (h.trans permutedModularGrayTwo_zero.symm),
    fun h ↦ by subst h; exact permutedModularGrayTwo_zero⟩

/-- The permuted modular Gray map for `s = 2` preserves homogeneous weight from `ZMod 4` to
`Fin 2 → ZMod 2`. -/
theorem homogeneousWeight_permutedModularGrayTwo (u : ZMod (2 ^ 2)) :
    homogeneousWeight 2 1 (permutedModularGrayTwo u) = homogeneousWeightCoord 2 2 u := by
  rw [homogeneousWeight_one_exp, homogeneousWeightCoord_two_pow (s := 2) (by omega)]
  fin_cases u <;> decide

/-- The permuted modular Gray map for `s = 2` preserves Lee weight from `ZMod 4` to
`Fin 2 → ZMod 2`. -/
theorem leeWeight_permutedModularGrayTwo (u : ZMod (2 ^ 2)) :
    leeWeight (permutedModularGrayTwo u) = leeWeightCoord u := by
  rw [leeWeight_def]
  simp only [leeWeightCoord_def]
  fin_cases u <;> decide

/-- For `s = 2`, the permuted modular Gray map is a distance isometry with respect to the
homogeneous metric. -/
theorem homogeneousDist_permutedModularGrayTwo (u v : ZMod (2 ^ 2)) :
    homogeneousDist 2 1 (permutedModularGrayTwo u) (permutedModularGrayTwo v) =
      homogeneousWeightCoord 2 2 (u - v) := by
  rw [homogeneousDist_def, homogeneousWeight_one_exp,
    homogeneousWeightCoord_two_pow (s := 2) (by omega)]
  fin_cases u <;> fin_cases v <;> decide

/-- For `s = 2`, the permuted modular Gray map is a distance isometry with respect to the Lee
metric. -/
theorem leeDist_permutedModularGrayTwo (u v : ZMod (2 ^ 2)) :
    leeDist (permutedModularGrayTwo u) (permutedModularGrayTwo v) = leeWeightCoord (u - v) := by
  rw [leeDist_def, leeWeight_def]
  simp only [leeWeightCoord_def]
  fin_cases u <;> fin_cases v <;> decide

end PermutedTwo

/-! ### Permuted modular Gray map for `s = 3` -/

section PermutedThree

/-- The permuted modular Gray map from `ZMod (2 ^ 3)` to `Fin 2 → ZMod (2 ^ 2)` defined by the
table `0 ↦ ![0, 0]`, `1 ↦ ![1, 1]`, `2 ↦ ![2, 0]`, `3 ↦ ![1, 3]`, `4 ↦ ![2, 2]`, `5 ↦ ![3, 1]`,
`6 ↦ ![0, 2]`, and `7 ↦ ![3, 3]`. -/
def permutedModularGrayThree (u : ZMod (2 ^ 3)) : Fin 2 → ZMod (2 ^ 2) :=
  match u.val with
  | 0 => ![0, 0]
  | 1 => ![1, 1]
  | 2 => ![2, 0]
  | 3 => ![1, 3]
  | 4 => ![2, 2]
  | 5 => ![3, 1]
  | 6 => ![0, 2]
  | 7 => ![3, 3]
  | _ => 0

theorem permutedModularGrayThree_def (u : ZMod (2 ^ 3)) :
    permutedModularGrayThree u =
      match u.val with
      | 0 => ![0, 0]
      | 1 => ![1, 1]
      | 2 => ![2, 0]
      | 3 => ![1, 3]
      | 4 => ![2, 2]
      | 5 => ![3, 1]
      | 6 => ![0, 2]
      | 7 => ![3, 3]
      | _ => 0 := (rfl)

@[simp]
theorem permutedModularGrayThree_zero : permutedModularGrayThree 0 = 0 := by decide

/-- Evaluation of `permutedModularGrayThree` at `0` in pair form `![0, 0]`. -/
theorem permutedModularGrayThree_apply_zero : permutedModularGrayThree 0 = ![0, 0] := by decide

@[simp]
theorem permutedModularGrayThree_one : permutedModularGrayThree 1 = ![1, 1] := by decide

@[simp]
theorem permutedModularGrayThree_two : permutedModularGrayThree 2 = ![2, 0] := by decide

@[simp]
theorem permutedModularGrayThree_three : permutedModularGrayThree 3 = ![1, 3] := by decide

@[simp]
theorem permutedModularGrayThree_four : permutedModularGrayThree 4 = ![2, 2] := by decide

@[simp]
theorem permutedModularGrayThree_five : permutedModularGrayThree 5 = ![3, 1] := by decide

@[simp]
theorem permutedModularGrayThree_six : permutedModularGrayThree 6 = ![0, 2] := by decide

@[simp]
theorem permutedModularGrayThree_seven : permutedModularGrayThree 7 = ![3, 3] := by decide

/-- The permuted modular Gray map for `s = 3` is injective. -/
theorem permutedModularGrayThree_injective : Function.Injective permutedModularGrayThree := by
  decide

@[simp]
theorem permutedModularGrayThree_eq_zero_iff {u : ZMod (2 ^ 3)} :
    permutedModularGrayThree u = 0 ↔ u = 0 :=
  ⟨fun h ↦ permutedModularGrayThree_injective (h.trans permutedModularGrayThree_zero.symm),
    fun h ↦ by subst h; exact permutedModularGrayThree_zero⟩

/-- The permuted modular Gray map for `s = 3` preserves homogeneous weight from `ZMod 8` to
`Fin 2 → ZMod 4`. -/
theorem homogeneousWeight_permutedModularGrayThree (u : ZMod (2 ^ 3)) :
    homogeneousWeight 2 2 (permutedModularGrayThree u) = homogeneousWeightCoord 2 3 u := by
  rw [homogeneousWeight_def]
  simp only [homogeneousWeightCoord_two_pow (s := 2) (by omega),
    homogeneousWeightCoord_two_pow (s := 3) (by omega)]
  fin_cases u <;> decide

/-- The Lee weight on `Fin 2 → ZMod 4` of `permutedModularGrayThree u` equals the homogeneous
weight of `u` on `ZMod 8`. -/
theorem leeWeight_permutedModularGrayThree (u : ZMod (2 ^ 3)) :
    leeWeight (permutedModularGrayThree u) = homogeneousWeightCoord 2 3 u := by
  rw [← homogeneousWeight_two_two, homogeneousWeight_permutedModularGrayThree]

/-- Explicit non-isometry witness for `permutedModularGrayThree` at `(1, 5)`: the homogeneous
distance of their images in `Fin 2 → ZMod 4` is `2`, whereas `homogeneousWeightCoord 2 3 (1 - 5)`
is `4`. -/
theorem permutedModularGrayThree_not_isometry :
    homogeneousDist 2 2 (permutedModularGrayThree 1) (permutedModularGrayThree 5) ≠
      homogeneousWeightCoord 2 3 (1 - 5) := by
  rw [homogeneousDist_def, homogeneousWeight_def]
  simp only [homogeneousWeightCoord_two_pow (s := 2) (by omega),
    homogeneousWeightCoord_two_pow (s := 3) (by omega)]
  decide

/-- The permuted modular Gray map for `s = 3` is not a homogeneous-distance isometry. -/
theorem not_isometry_permutedModularGrayThree :
    ¬ ∀ u v : ZMod (2 ^ 3),
      homogeneousDist 2 2 (permutedModularGrayThree u) (permutedModularGrayThree v) =
        homogeneousWeightCoord 2 3 (u - v) :=
  fun h ↦ permutedModularGrayThree_not_isometry (h 1 5)

end PermutedThree

/-! ### Permuted modular Gray map for `s = 4` -/

section PermutedFour

/-- The permuted modular Gray map from `ZMod (2 ^ 4)` to `Fin 2 → ZMod (2 ^ 3)` defined by the
explicit 16-entry table sending `ZMod 16` into `Fin 2 → ZMod 8`. -/
def permutedModularGrayFour (u : ZMod (2 ^ 4)) : Fin 2 → ZMod (2 ^ 3) :=
  match u.val with
  | 0 => ![0, 0]
  | 1 => ![1, 1]
  | 2 => ![2, 2]
  | 3 => ![1, 3]
  | 4 => ![4, 0]
  | 5 => ![1, 5]
  | 6 => ![2, 6]
  | 7 => ![1, 7]
  | 8 => ![4, 4]
  | 9 => ![7, 1]
  | 10 => ![6, 2]
  | 11 => ![7, 3]
  | 12 => ![0, 4]
  | 13 => ![7, 5]
  | 14 => ![6, 6]
  | 15 => ![7, 7]
  | _ => 0

theorem permutedModularGrayFour_def (u : ZMod (2 ^ 4)) :
    permutedModularGrayFour u =
      match u.val with
      | 0 => ![0, 0]
      | 1 => ![1, 1]
      | 2 => ![2, 2]
      | 3 => ![1, 3]
      | 4 => ![4, 0]
      | 5 => ![1, 5]
      | 6 => ![2, 6]
      | 7 => ![1, 7]
      | 8 => ![4, 4]
      | 9 => ![7, 1]
      | 10 => ![6, 2]
      | 11 => ![7, 3]
      | 12 => ![0, 4]
      | 13 => ![7, 5]
      | 14 => ![6, 6]
      | 15 => ![7, 7]
      | _ => 0 := (rfl)

@[simp]
theorem permutedModularGrayFour_zero : permutedModularGrayFour 0 = 0 := by decide

/-- Evaluation of `permutedModularGrayFour` at `0` in pair form `![0, 0]`. -/
theorem permutedModularGrayFour_apply_zero : permutedModularGrayFour 0 = ![0, 0] := by decide

@[simp]
theorem permutedModularGrayFour_one : permutedModularGrayFour 1 = ![1, 1] := by decide

@[simp]
theorem permutedModularGrayFour_two : permutedModularGrayFour 2 = ![2, 2] := by decide

@[simp]
theorem permutedModularGrayFour_three : permutedModularGrayFour 3 = ![1, 3] := by decide

@[simp]
theorem permutedModularGrayFour_four : permutedModularGrayFour 4 = ![4, 0] := by decide

@[simp]
theorem permutedModularGrayFour_five : permutedModularGrayFour 5 = ![1, 5] := by decide

@[simp]
theorem permutedModularGrayFour_six : permutedModularGrayFour 6 = ![2, 6] := by decide

@[simp]
theorem permutedModularGrayFour_seven : permutedModularGrayFour 7 = ![1, 7] := by decide

@[simp]
theorem permutedModularGrayFour_eight : permutedModularGrayFour 8 = ![4, 4] := by decide

@[simp]
theorem permutedModularGrayFour_nine : permutedModularGrayFour 9 = ![7, 1] := by decide

@[simp]
theorem permutedModularGrayFour_ten : permutedModularGrayFour 10 = ![6, 2] := by decide

@[simp]
theorem permutedModularGrayFour_eleven : permutedModularGrayFour 11 = ![7, 3] := by decide

@[simp]
theorem permutedModularGrayFour_twelve : permutedModularGrayFour 12 = ![0, 4] := by decide

@[simp]
theorem permutedModularGrayFour_thirteen : permutedModularGrayFour 13 = ![7, 5] := by decide

@[simp]
theorem permutedModularGrayFour_fourteen : permutedModularGrayFour 14 = ![6, 6] := by decide

@[simp]
theorem permutedModularGrayFour_fifteen : permutedModularGrayFour 15 = ![7, 7] := by decide

/-- The permuted modular Gray map for `s = 4` is injective. -/
theorem permutedModularGrayFour_injective : Function.Injective permutedModularGrayFour := by
  let inv (y : Fin 2 → ZMod (2 ^ 3)) : ZMod (2 ^ 4) :=
    match (y 1).val with
    | 0 => if y 0 = 0 then 0 else 4
    | 1 => if y 0 = 1 then 1 else 9
    | 2 => if y 0 = 2 then 2 else 10
    | 3 => if y 0 = 1 then 3 else 11
    | 4 => if y 0 = 4 then 8 else 12
    | 5 => if y 0 = 1 then 5 else 13
    | 6 => if y 0 = 2 then 6 else 14
    | _ => if y 0 = 1 then 7 else 15
  have hinv : Function.LeftInverse inv permutedModularGrayFour := by decide
  exact hinv.injective

@[simp]
theorem permutedModularGrayFour_eq_zero_iff {u : ZMod (2 ^ 4)} :
    permutedModularGrayFour u = 0 ↔ u = 0 :=
  ⟨fun h ↦ permutedModularGrayFour_injective (h.trans permutedModularGrayFour_zero.symm),
    fun h ↦ by subst h; exact permutedModularGrayFour_zero⟩

/-- The permuted modular Gray map for `s = 4` preserves homogeneous weight from `ZMod 16` to
`Fin 2 → ZMod 8`. -/
theorem homogeneousWeight_permutedModularGrayFour (u : ZMod (2 ^ 4)) :
    homogeneousWeight 2 3 (permutedModularGrayFour u) = homogeneousWeightCoord 2 4 u := by
  rw [homogeneousWeight_def]
  simp only [homogeneousWeightCoord_two_pow (s := 3) (by omega),
    homogeneousWeightCoord_two_pow (s := 4) (by omega)]
  fin_cases u <;> decide

/-- Explicit non-isometry witness for `permutedModularGrayFour` at `(1, 3)`: the homogeneous
distance of their images in `Fin 2 → ZMod 8` is `2`, whereas `homogeneousWeightCoord 2 4 (1 - 3)`
is `4`. -/
theorem permutedModularGrayFour_not_isometry :
    homogeneousDist 2 3 (permutedModularGrayFour 1) (permutedModularGrayFour 3) ≠
      homogeneousWeightCoord 2 4 (1 - 3) := by
  rw [homogeneousDist_def, homogeneousWeight_def]
  simp only [homogeneousWeightCoord_two_pow (s := 3) (by omega),
    homogeneousWeightCoord_two_pow (s := 4) (by omega)]
  decide

/-- The permuted modular Gray map for `s = 4` is not a homogeneous-distance isometry. -/
theorem not_isometry_permutedModularGrayFour :
    ¬ ∀ u v : ZMod (2 ^ 4),
      homogeneousDist 2 3 (permutedModularGrayFour u) (permutedModularGrayFour v) =
        homogeneousWeightCoord 2 4 (u - v) :=
  fun h ↦ permutedModularGrayFour_not_isometry (h 1 3)

end PermutedFour

/-! ### Coordinatewise word and matrix extensions for `s = 3` -/

section WordAndMatrix

/-- Coordinatewise extension of `permutedModularGrayThree` to words `ι → ZMod 8`. -/
def permutedModularGrayThreeWord {ι : Type*} (x : ι → ZMod 8) : ι × Fin 2 → ZMod 4 :=
  fun ⟨i, k⟩ ↦ permutedModularGrayThree (x i) k

theorem permutedModularGrayThreeWord_def {ι : Type*} (x : ι → ZMod 8) (q : ι × Fin 2) :
    permutedModularGrayThreeWord x q = permutedModularGrayThree (x q.1) q.2 := (rfl)

@[simp]
theorem permutedModularGrayThreeWord_apply {ι : Type*} (x : ι → ZMod 8) (i : ι) (k : Fin 2) :
    permutedModularGrayThreeWord x (i, k) = permutedModularGrayThree (x i) k := (rfl)

@[simp]
theorem permutedModularGrayThreeWord_zero {ι : Type*} :
    permutedModularGrayThreeWord (0 : ι → ZMod 8) = 0 := by
  ext ⟨i, k⟩
  simp

/-- The coordinatewise permuted modular Gray map for `s = 3` is injective. -/
theorem permutedModularGrayThreeWord_injective {ι : Type*} :
    Function.Injective (permutedModularGrayThreeWord (ι := ι)) := by
  intro x y hxy
  ext i
  exact permutedModularGrayThree_injective (funext fun k ↦ congrFun hxy (i, k))

@[simp]
theorem permutedModularGrayThreeWord_eq_zero_iff {ι : Type*} {x : ι → ZMod 8} :
    permutedModularGrayThreeWord x = 0 ↔ x = 0 :=
  ⟨fun h ↦
    permutedModularGrayThreeWord_injective (h.trans permutedModularGrayThreeWord_zero.symm),
    fun h ↦ by subst h; exact permutedModularGrayThreeWord_zero⟩

/-- The coordinatewise map `permutedModularGrayThreeWord` preserves homogeneous weight from
`ι → ZMod 8` to `ι × Fin 2 → ZMod 4`. -/
theorem homogeneousWeight_permutedModularGrayThreeWord {ι : Type*} [Fintype ι]
    (x : ι → ZMod 8) :
    homogeneousWeight 2 2 (permutedModularGrayThreeWord x) = homogeneousWeight 2 3 x := by
  rw [homogeneousWeight_def, homogeneousWeight_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [permutedModularGrayThreeWord_apply, homogeneousWeight_def] using
    homogeneousWeight_permutedModularGrayThree (x i)

/-- The Lee weight on `ι × Fin 2 → ZMod 4` of `permutedModularGrayThreeWord x` equals the
homogeneous weight of `x` on `ι → ZMod 8`. -/
theorem leeWeight_permutedModularGrayThreeWord {ι : Type*} [Fintype ι] (x : ι → ZMod 8) :
    leeWeight (permutedModularGrayThreeWord x) = homogeneousWeight 2 3 x := by
  rw [← homogeneousWeight_two_two, homogeneousWeight_permutedModularGrayThreeWord]

/-- The image of a code `C` under `permutedModularGrayThreeWord` has the same cardinality as
`C`. -/
theorem natCard_image_permutedModularGrayThreeWord {ι : Type*} (C : Set (ι → ZMod 8)) :
    Nat.card (permutedModularGrayThreeWord '' C) = Nat.card C :=
  Nat.card_image_of_injective permutedModularGrayThreeWord_injective C

/-- Row-wise application of `permutedModularGrayThree` to a matrix `G` over `ZMod 8`, placing
coordinate `0` images in columns `0, ..., n - 1` and coordinate `1` images in columns
`n, ..., 2 * n - 1`. -/
def permutedModularGrayThreeMatrix {ρ : Type*} {n : ℕ} (G : Matrix ρ (Fin n) (ZMod 8)) :
    Matrix ρ (Fin (2 * n)) (ZMod 4) :=
  Matrix.of fun r k ↦
    if hk : k.val < n then permutedModularGrayThree (G r ⟨k.val, hk⟩) 0
    else permutedModularGrayThree (G r ⟨k.val - n, by omega⟩) 1

theorem permutedModularGrayThreeMatrix_def {ρ : Type*} {n : ℕ}
    (G : Matrix ρ (Fin n) (ZMod 8)) (r : ρ) (k : Fin (2 * n)) :
    permutedModularGrayThreeMatrix G r k =
      if hk : k.val < n then permutedModularGrayThree (G r ⟨k.val, hk⟩) 0
      else permutedModularGrayThree (G r ⟨k.val - n, by omega⟩) 1 := (rfl)

/-- Left-block entry formula (`k.val < n`) for `permutedModularGrayThreeMatrix`. -/
theorem permutedModularGrayThreeMatrix_apply_of_lt {ρ : Type*} {n : ℕ}
    (G : Matrix ρ (Fin n) (ZMod 8)) (r : ρ) {k : Fin (2 * n)} (hk : k.val < n) :
    permutedModularGrayThreeMatrix G r k = permutedModularGrayThree (G r ⟨k.val, hk⟩) 0 := by
  simp [permutedModularGrayThreeMatrix_def, hk]

/-- Right-block entry formula (`n ≤ k.val`) for `permutedModularGrayThreeMatrix`. -/
theorem permutedModularGrayThreeMatrix_apply_of_le {ρ : Type*} {n : ℕ}
    (G : Matrix ρ (Fin n) (ZMod 8)) (r : ρ) {k : Fin (2 * n)} (hk : n ≤ k.val) :
    permutedModularGrayThreeMatrix G r k =
      permutedModularGrayThree (G r ⟨k.val - n, by omega⟩) 1 := by
  have hnot : ¬ k.val < n := Nat.not_lt.mpr hk
  simp [permutedModularGrayThreeMatrix_def, hnot]

@[simp]
theorem permutedModularGrayThreeMatrix_apply_left {ρ : Type*} {n : ℕ}
    (G : Matrix ρ (Fin n) (ZMod 8)) (r : ρ) (j : Fin n) :
    permutedModularGrayThreeMatrix G r ⟨j.val, by omega⟩ =
      permutedModularGrayThree (G r j) 0 := by
  simp [permutedModularGrayThreeMatrix_apply_of_lt, j.isLt]

@[simp]
theorem permutedModularGrayThreeMatrix_apply_right {ρ : Type*} {n : ℕ}
    (G : Matrix ρ (Fin n) (ZMod 8)) (r : ρ) (j : Fin n) :
    permutedModularGrayThreeMatrix G r ⟨n + j.val, by omega⟩ =
      permutedModularGrayThree (G r j) 1 := by
  rw [permutedModularGrayThreeMatrix_apply_of_le _ _ (by dsimp; omega)]
  congr 2
  ext
  simp

@[simp]
theorem permutedModularGrayThreeMatrix_zero {ρ : Type*} {n : ℕ} :
    permutedModularGrayThreeMatrix (0 : Matrix ρ (Fin n) (ZMod 8)) = 0 := by
  ext r k
  by_cases hk : k.val < n <;> simp [permutedModularGrayThreeMatrix_def, hk]

/-- The matrix row-map `permutedModularGrayThreeMatrix` is injective. -/
theorem permutedModularGrayThreeMatrix_injective {ρ : Type*} {n : ℕ} :
    Function.Injective (permutedModularGrayThreeMatrix (ρ := ρ) (n := n)) := by
  intro G H hGH
  ext r j
  have h0 := congrFun (congrFun hGH r) ⟨j.val, by omega⟩
  have h1 := congrFun (congrFun hGH r) ⟨n + j.val, by omega⟩
  simp only [permutedModularGrayThreeMatrix_apply_left,
    permutedModularGrayThreeMatrix_apply_right] at h0 h1
  have hpair : permutedModularGrayThree (G r j) = permutedModularGrayThree (H r j) := by
    ext c
    fin_cases c
    · exact h0
    · exact h1
  exact permutedModularGrayThree_injective hpair

/-- Each row of `permutedModularGrayThreeMatrix G` agrees with `permutedModularGrayThreeWord`
evaluated on the corresponding row of `G`, reindexed along `splitDoubleFinEquiv`. -/
theorem row_permutedModularGrayThreeMatrix {ρ : Type*} {n : ℕ}
    (G : Matrix ρ (Fin n) (ZMod 8)) (r : ρ) :
    (permutedModularGrayThreeMatrix G).row r =
      permutedModularGrayThreeWord (G.row r) ∘ splitDoubleFinEquiv n := by
  ext k
  by_cases hk : k.val < n
  · simp [permutedModularGrayThreeMatrix_apply_of_lt, hk]
  · have hle : n ≤ k.val := Nat.le_of_not_lt hk
    simp [permutedModularGrayThreeMatrix_apply_of_le, hle]

/-- Each row of `permutedModularGrayThreeMatrix G` has homogeneous weight equal to the
homogeneous weight of the corresponding row of `G`. -/
theorem homogeneousWeight_permutedModularGrayThreeMatrix_row {ρ : Type*} {n : ℕ}
    (G : Matrix ρ (Fin n) (ZMod 8)) (r : ρ) :
    homogeneousWeight 2 2 ((permutedModularGrayThreeMatrix G).row r) =
      homogeneousWeight 2 3 (G.row r) := by
  rw [row_permutedModularGrayThreeMatrix, homogeneousWeight_def,
    ← homogeneousWeight_permutedModularGrayThreeWord (G.row r), homogeneousWeight_def]
  exact Fintype.sum_equiv (splitDoubleFinEquiv n) _ _ fun _ ↦ rfl

/-- Each row of `permutedModularGrayThreeMatrix G` has Lee weight over `ZMod 4` equal to the
homogeneous weight of the corresponding row of `G` over `ZMod 8`. -/
theorem leeWeight_permutedModularGrayThreeMatrix_row {ρ : Type*} {n : ℕ}
    (G : Matrix ρ (Fin n) (ZMod 8)) (r : ρ) :
    leeWeight ((permutedModularGrayThreeMatrix G).row r) = homogeneousWeight 2 3 (G.row r) := by
  rw [← homogeneousWeight_two_two, homogeneousWeight_permutedModularGrayThreeMatrix_row]

end WordAndMatrix

end Papers.arxiv_2210_16165
