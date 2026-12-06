module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wael Baalbaki, Thomas Garrity, "Generating
   New Partition Identities via a Generalized Continued Fraction Algorithm", arXiv:2212.02369,
   https://arxiv.org/abs/2212.02369, DOI: https://doi.org/10.37236/12178. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Function

import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Slow Triangle Map

Formalization under standard Lean axioms of the slow triangle map $T$ on the $m$-dimensional
ordered positive cone $\triangle \subset \mathbb{R}^m$ ($m \ge 2$), its subcone partition
$\triangle = \triangle_0 \sqcup \triangle_1 \sqcup \triangle_D$, the branch bijections
$T_0 : \triangle_0 \xrightarrow{\sim} \triangle$ and
$T_1 : \triangle_1 \xrightarrow{\sim} \triangle$, boundary degeneracy on the diagonal
$\triangle_D$, the two-dimensional Farey specialization, and universal/concrete non-vacuity
witnesses.

## Main declarations

- **Ambient cone and subcone trichotomy**: `Papers.arxiv_2212_02369.SlowTriangle.cone`,
  `cone0`, `cone1`, `coneD`, `disjoint_cone0_cone1`, `disjoint_cone0_coneD`,
  `disjoint_cone1_coneD`, `cone0_union_cone1_union_coneD`, `cone0_union_cone1_eq_diff_coneD`.
- **Branches, slow triangle map, and inverses**: `map0`, `map1`, `slowTriangleMap`,
  `slowTriangleSubtypeMap`, `inv0`, `inv1`, `map0_mem_cone`, `map1_mem_cone`,
  `slowTriangleMap_mem_cone`, `bijOn_map0`, `bijOn_map1`, `cone0EquivCone`, `cone1EquivCone`,
  `slowTriangleSubtypeMap_surjective`, `not_injective_slowTriangleSubtypeMap`.
- **Diagonal boundary degeneracy**: `map0_notMem_cone_of_mem_coneD`,
  `map1_notMem_cone_of_mem_coneD`, `slowTriangleMap_notMem_cone_of_mem_coneD`.
- **Two-dimensional Farey specialization & non-vacuity witnesses**: `map0_two`, `map1_two`,
  `farey_ratio_cone0`, `farey_ratio_cone1`, `cone0_nonempty`, `cone1_nonempty`, `coneD_nonempty`,
  `vec_five_four_two_mem_cone0`, `vec_seven_four_two_mem_cone1`, `vec_six_four_two_mem_coneD`.

## Source correspondence

Corresponds to Section 2.1 (`\subsection{The slow triangle map}`, lines
142–177) of Wael Baalbaki and Thomas Garrity, *Generating New Partition Identities via a
Generalized Continued Fraction Algorithm*, `arXiv:2212.02369v1`
(`main.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_02369.SlowTriangle

/-! ### Ambient Cone and Subcones -/

/-- The open positive decreasing cone of vectors in `ℝ^m` with strictly decreasing positive
coordinates. -/
@[expose] def cone (m : ℕ) : Set (Fin m → ℝ) :=
  {x | StrictAnti x ∧ ∀ i, 0 < x i}

/-- Defining set expression for `SlowTriangle.cone`. -/
theorem cone_def (m : ℕ) : cone m = {x | StrictAnti x ∧ ∀ i, 0 < x i} := rfl

/-- Membership characterization for `SlowTriangle.cone`. -/
@[simp, grind =]
theorem mem_cone {m : ℕ} {x : Fin m → ℝ} :
    x ∈ cone m ↔ StrictAnti x ∧ ∀ i, 0 < x i :=
  Iff.rfl

/-- The first subcone, where the first coordinate is strictly less than the sum of the second
and last coordinates. -/
@[expose] def cone0 {m : ℕ} (hm : 2 ≤ m) : Set (Fin m → ℝ) :=
  {x ∈ cone m | x ⟨0, by omega⟩ - x ⟨1, by omega⟩ < x ⟨m - 1, by omega⟩}

/-- Defining set expression for `SlowTriangle.cone0`. -/
theorem cone0_def {m : ℕ} (hm : 2 ≤ m) :
    cone0 hm = {x ∈ cone m | x ⟨0, by omega⟩ - x ⟨1, by omega⟩ < x ⟨m - 1, by omega⟩} :=
  rfl

/-- Membership characterization for `SlowTriangle.cone0`. -/
@[simp, grind =]
theorem mem_cone0 {m : ℕ} {hm : 2 ≤ m} {x : Fin m → ℝ} :
    x ∈ cone0 hm ↔
      x ∈ cone m ∧ x ⟨0, by omega⟩ - x ⟨1, by omega⟩ < x ⟨m - 1, by omega⟩ :=
  Iff.rfl

/-- Additive membership characterization for `SlowTriangle.cone0`. -/
theorem mem_cone0_iff_lt_add {m : ℕ} {hm : 2 ≤ m} {x : Fin m → ℝ} :
    x ∈ cone0 hm ↔
      x ∈ cone m ∧ x ⟨0, by omega⟩ < x ⟨1, by omega⟩ + x ⟨m - 1, by omega⟩ := by
  simp [sub_lt_iff_lt_add']

/-- Inclusion of `SlowTriangle.cone0` into `SlowTriangle.cone`. -/
theorem cone0_subset_cone {m : ℕ} (hm : 2 ≤ m) : cone0 hm ⊆ cone m :=
  fun _ hx ↦ hx.1

/-- The second subcone, where the first coordinate is strictly greater than the sum of the second
and last coordinates. -/
@[expose] def cone1 {m : ℕ} (hm : 2 ≤ m) : Set (Fin m → ℝ) :=
  {x ∈ cone m | x ⟨m - 1, by omega⟩ < x ⟨0, by omega⟩ - x ⟨1, by omega⟩}

/-- Defining set expression for `SlowTriangle.cone1`. -/
theorem cone1_def {m : ℕ} (hm : 2 ≤ m) :
    cone1 hm = {x ∈ cone m | x ⟨m - 1, by omega⟩ < x ⟨0, by omega⟩ - x ⟨1, by omega⟩} :=
  rfl

/-- Membership characterization for `SlowTriangle.cone1`. -/
@[simp, grind =]
theorem mem_cone1 {m : ℕ} {hm : 2 ≤ m} {x : Fin m → ℝ} :
    x ∈ cone1 hm ↔
      x ∈ cone m ∧ x ⟨m - 1, by omega⟩ < x ⟨0, by omega⟩ - x ⟨1, by omega⟩ :=
  Iff.rfl

/-- Additive membership characterization for `SlowTriangle.cone1`. -/
theorem mem_cone1_iff_add_lt {m : ℕ} {hm : 2 ≤ m} {x : Fin m → ℝ} :
    x ∈ cone1 hm ↔
      x ∈ cone m ∧ x ⟨1, by omega⟩ + x ⟨m - 1, by omega⟩ < x ⟨0, by omega⟩ := by
  simp [lt_sub_iff_add_lt']

/-- Inclusion of `SlowTriangle.cone1` into `SlowTriangle.cone`. -/
theorem cone1_subset_cone {m : ℕ} (hm : 2 ≤ m) : cone1 hm ⊆ cone m :=
  fun _ hx ↦ hx.1

/-- The lower-dimensional diagonal boundary cone, where the first coordinate equals the sum of
the second and last coordinates. -/
@[expose] def coneD {m : ℕ} (hm : 2 ≤ m) : Set (Fin m → ℝ) :=
  {x ∈ cone m | x ⟨0, by omega⟩ - x ⟨1, by omega⟩ = x ⟨m - 1, by omega⟩}

/-- Defining set expression for `SlowTriangle.coneD`. -/
theorem coneD_def {m : ℕ} (hm : 2 ≤ m) :
    coneD hm = {x ∈ cone m | x ⟨0, by omega⟩ - x ⟨1, by omega⟩ = x ⟨m - 1, by omega⟩} :=
  rfl

/-- Membership characterization for `SlowTriangle.coneD`. -/
@[simp, grind =]
theorem mem_coneD {m : ℕ} {hm : 2 ≤ m} {x : Fin m → ℝ} :
    x ∈ coneD hm ↔
      x ∈ cone m ∧ x ⟨0, by omega⟩ - x ⟨1, by omega⟩ = x ⟨m - 1, by omega⟩ :=
  Iff.rfl

/-- Additive membership characterization for `SlowTriangle.coneD`. -/
theorem mem_coneD_iff_eq_add {m : ℕ} {hm : 2 ≤ m} {x : Fin m → ℝ} :
    x ∈ coneD hm ↔
      x ∈ cone m ∧ x ⟨0, by omega⟩ = x ⟨1, by omega⟩ + x ⟨m - 1, by omega⟩ := by
  simp [sub_eq_iff_eq_add']

/-- Inclusion of `SlowTriangle.coneD` into `SlowTriangle.cone`. -/
theorem coneD_subset_cone {m : ℕ} (hm : 2 ≤ m) : coneD hm ⊆ cone m :=
  fun _ hx ↦ hx.1

/-- The two active subcones `cone0` and `cone1` are disjoint. -/
theorem disjoint_cone0_cone1 {m : ℕ} (hm : 2 ≤ m) : Disjoint (cone0 hm) (cone1 hm) := by
  rw [Set.disjoint_left]
  intro x hx0 hx1
  exact lt_asymm hx0.2 hx1.2

/-- The first subcone `cone0` and the diagonal `coneD` are disjoint. -/
theorem disjoint_cone0_coneD {m : ℕ} (hm : 2 ≤ m) : Disjoint (cone0 hm) (coneD hm) := by
  rw [Set.disjoint_left]
  intro x hx0 hxD
  exact hx0.2.ne hxD.2

/-- The second subcone `cone1` and the diagonal `coneD` are disjoint. -/
theorem disjoint_cone1_coneD {m : ℕ} (hm : 2 ≤ m) : Disjoint (cone1 hm) (coneD hm) := by
  rw [Set.disjoint_left]
  intro x hx1 hxD
  exact hx1.2.ne' hxD.2

/-- The three subcones `cone0`, `cone1`, and `coneD` partition `cone`. -/
theorem cone0_union_cone1_union_coneD {m : ℕ} (hm : 2 ≤ m) :
    cone0 hm ∪ cone1 hm ∪ coneD hm = cone m := by
  ext x
  simp only [Set.mem_union, mem_cone0, mem_cone1, mem_coneD]
  constructor
  · rintro ((hx | hx) | hx) <;> exact hx.1
  · intro hx
    rcases lt_trichotomy (x ⟨0, by omega⟩ - x ⟨1, by omega⟩) (x ⟨m - 1, by omega⟩) with
      hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨hx, hlt⟩)
    · exact Or.inr ⟨hx, heq⟩
    · exact Or.inl (Or.inr ⟨hx, hgt⟩)

/-- The union of the two active subcones equals the complement of the diagonal in `cone`. -/
theorem cone0_union_cone1_eq_diff_coneD {m : ℕ} (hm : 2 ≤ m) :
    cone0 hm ∪ cone1 hm = cone m \ coneD hm := by
  ext x
  simp only [Set.mem_union, Set.mem_sdiff, mem_cone0, mem_cone1, mem_coneD]
  constructor
  · rintro (hx | hx)
    · exact ⟨hx.1, fun hD ↦ hx.2.ne hD.2⟩
    · exact ⟨hx.1, fun hD ↦ hx.2.ne' hD.2⟩
  · rintro ⟨hx, hnotD⟩
    rcases lt_trichotomy (x ⟨0, by omega⟩ - x ⟨1, by omega⟩) (x ⟨m - 1, by omega⟩) with
      hlt | heq | hgt
    · exact Or.inl ⟨hx, hlt⟩
    · exact False.elim (hnotD ⟨hx, heq⟩)
    · exact Or.inr ⟨hx, hgt⟩

/-! ### Branches, Slow Triangle Map, and Inverses -/

/-- The first branch `T_0` of the slow triangle map:
`(x_1, ..., x_m) ↦ (x_2, ..., x_m, x_1 - x_2)`. -/
@[expose] def map0 {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ if h : i.1 + 1 < m then x ⟨i.1 + 1, h⟩ else x ⟨0, by omega⟩ - x ⟨1, by omega⟩

/-- Defining formula for `SlowTriangle.map0`. -/
theorem map0_def {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) :
    map0 hm x = fun i ↦
      if h : i.1 + 1 < m then x ⟨i.1 + 1, h⟩ else x ⟨0, by omega⟩ - x ⟨1, by omega⟩ :=
  rfl

/-- Coordinatewise formula for `SlowTriangle.map0`. -/
theorem map0_apply {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) (i : Fin m) :
    map0 hm x i =
      if h : i.1 + 1 < m then x ⟨i.1 + 1, h⟩ else x ⟨0, by omega⟩ - x ⟨1, by omega⟩ :=
  rfl

/-- Evaluation of `SlowTriangle.map0` at non-final indices. -/
@[simp, grind =]
theorem map0_apply_of_lt {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) {i : Fin m}
    (hi : i.1 + 1 < m) : map0 hm x i = x ⟨i.1 + 1, hi⟩ := by
  simp [map0, hi]

/-- Evaluation of `SlowTriangle.map0` at the final index. -/
@[simp, grind =]
theorem map0_apply_of_not_lt {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) {i : Fin m}
    (hi : ¬ i.1 + 1 < m) : map0 hm x i = x ⟨0, by omega⟩ - x ⟨1, by omega⟩ := by
  simp [map0, hi]

/-- Zeroth coordinate of `SlowTriangle.map0`. -/
theorem map0_zero {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) :
    map0 hm x ⟨0, by omega⟩ = x ⟨1, by omega⟩ :=
  map0_apply_of_lt hm x (by dsimp; omega)

/-- Final coordinate of `SlowTriangle.map0`. -/
theorem map0_last {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) :
    map0 hm x ⟨m - 1, by omega⟩ = x ⟨0, by omega⟩ - x ⟨1, by omega⟩ :=
  map0_apply_of_not_lt hm x (by dsimp; omega)

/-- The second branch `T_1` of the slow triangle map:
`(x_1, ..., x_m) ↦ (x_1 - x_m, x_2, ..., x_m)`. -/
@[expose] def map1 {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ if i.1 = 0 then x ⟨0, by omega⟩ - x ⟨m - 1, by omega⟩ else x i

/-- Defining formula for `SlowTriangle.map1`. -/
theorem map1_def {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) :
    map1 hm x = fun i ↦ if i.1 = 0 then x ⟨0, by omega⟩ - x ⟨m - 1, by omega⟩ else x i :=
  rfl

/-- Coordinatewise formula for `SlowTriangle.map1`. -/
theorem map1_apply {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) (i : Fin m) :
    map1 hm x i = if i.1 = 0 then x ⟨0, by omega⟩ - x ⟨m - 1, by omega⟩ else x i :=
  rfl

/-- Zeroth coordinate of `SlowTriangle.map1`. -/
@[simp, grind =]
theorem map1_zero {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) :
    map1 hm x ⟨0, by omega⟩ = x ⟨0, by omega⟩ - x ⟨m - 1, by omega⟩ := by
  simp [map1]

/-- Nonzero coordinates of `SlowTriangle.map1` agree with the input vector. -/
@[simp, grind =]
theorem map1_of_ne_zero {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) {i : Fin m}
    (hi : i.1 ≠ 0) : map1 hm x i = x i := by
  simp [map1, hi]

/-- First coordinate (`index 1`) of `SlowTriangle.map1`. -/
theorem map1_one {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) :
    map1 hm x ⟨1, by omega⟩ = x ⟨1, by omega⟩ :=
  map1_of_ne_zero hm x (by dsimp; omega)

/-- Final coordinate of `SlowTriangle.map1`. -/
theorem map1_last {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) :
    map1 hm x ⟨m - 1, by omega⟩ = x ⟨m - 1, by omega⟩ :=
  map1_of_ne_zero hm x (by dsimp; omega)

/-- The slow triangle map `T` on `ℝ^m`, branching on `x_1 - x_2 < x_m`. -/
@[expose] noncomputable def slowTriangleMap {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) : Fin m → ℝ :=
  if x ⟨0, by omega⟩ - x ⟨1, by omega⟩ < x ⟨m - 1, by omega⟩ then map0 hm x else map1 hm x

/-- Defining formula for `SlowTriangle.slowTriangleMap`. -/
theorem slowTriangleMap_def {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) :
    slowTriangleMap hm x =
      if x ⟨0, by omega⟩ - x ⟨1, by omega⟩ < x ⟨m - 1, by omega⟩ then map0 hm x else map1 hm x :=
  rfl

/-- Agreement of `SlowTriangle.slowTriangleMap` with `map0` under the strict inequality
`x_1 - x_2 < x_m`. -/
theorem slowTriangleMap_eq_map0_of_lt {m : ℕ} (hm : 2 ≤ m) {x : Fin m → ℝ}
    (h : x ⟨0, by omega⟩ - x ⟨1, by omega⟩ < x ⟨m - 1, by omega⟩) :
    slowTriangleMap hm x = map0 hm x := by
  simp [slowTriangleMap, h]

/-- Agreement of `SlowTriangle.slowTriangleMap` with `map1` under `x_m ≤ x_1 - x_2`. -/
theorem slowTriangleMap_eq_map1_of_le {m : ℕ} (hm : 2 ≤ m) {x : Fin m → ℝ}
    (h : x ⟨m - 1, by omega⟩ ≤ x ⟨0, by omega⟩ - x ⟨1, by omega⟩) :
    slowTriangleMap hm x = map1 hm x := by
  simp [slowTriangleMap, not_lt.mpr h]

/-- On `cone0`, `SlowTriangle.slowTriangleMap` equals `map0`. -/
@[simp, grind =]
theorem slowTriangleMap_eq_map0_of_mem_cone0 {m : ℕ} {hm : 2 ≤ m} {x : Fin m → ℝ}
    (hx : x ∈ cone0 hm) : slowTriangleMap hm x = map0 hm x :=
  slowTriangleMap_eq_map0_of_lt hm hx.2

/-- On `cone1`, `SlowTriangle.slowTriangleMap` equals `map1`. -/
@[simp, grind =]
theorem slowTriangleMap_eq_map1_of_mem_cone1 {m : ℕ} {hm : 2 ≤ m} {x : Fin m → ℝ}
    (hx : x ∈ cone1 hm) : slowTriangleMap hm x = map1 hm x :=
  slowTriangleMap_eq_map1_of_le hm hx.2.le

/-- On `coneD`, `SlowTriangle.slowTriangleMap` takes the `map1` branch. -/
theorem slowTriangleMap_eq_map1_of_mem_coneD {m : ℕ} {hm : 2 ≤ m} {x : Fin m → ℝ}
    (hx : x ∈ coneD hm) : slowTriangleMap hm x = map1 hm x :=
  slowTriangleMap_eq_map1_of_le hm hx.2.ge

/-- The branch `map0` sends every point of `cone0` into `cone`. -/
theorem map0_mem_cone {m : ℕ} {hm : 2 ≤ m} {x : Fin m → ℝ} (hx : x ∈ cone0 hm) :
    map0 hm x ∈ cone m := by
  rcases hx with ⟨⟨hanti, hpos⟩, hlt⟩
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · by_cases hj : j.1 + 1 < m
    · have hi : i.1 + 1 < m := by omega
      rw [map0_apply_of_lt hm x hi, map0_apply_of_lt hm x hj]
      exact hanti (show (⟨i.1 + 1, hi⟩ : Fin m) < ⟨j.1 + 1, hj⟩ from Nat.succ_lt_succ hij)
    · have hi : i.1 + 1 < m := by omega
      rw [map0_apply_of_lt hm x hi, map0_apply_of_not_lt hm x hj]
      have hle : x ⟨m - 1, by omega⟩ ≤ x ⟨i.1 + 1, hi⟩ :=
        hanti.antitone (show (⟨i.1 + 1, hi⟩ : Fin m) ≤ ⟨m - 1, by omega⟩ by
          change i.1 + 1 ≤ m - 1; omega)
      exact lt_of_lt_of_le hlt hle
  · by_cases hi : i.1 + 1 < m
    · rw [map0_apply_of_lt hm x hi]
      exact hpos _
    · rw [map0_apply_of_not_lt hm x hi]
      exact sub_pos.mpr (hanti (show (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩ by
        change 0 < 1; omega))

/-- The branch `map1` sends every point of `cone1` into `cone`. -/
theorem map1_mem_cone {m : ℕ} {hm : 2 ≤ m} {x : Fin m → ℝ} (hx : x ∈ cone1 hm) :
    map1 hm x ∈ cone m := by
  rcases hx with ⟨⟨hanti, hpos⟩, hgt⟩
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hj0 : j.1 ≠ 0 := by omega
    rw [map1_of_ne_zero hm x hj0]
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, map1_zero]
      have hle : x j ≤ x ⟨1, by omega⟩ :=
        hanti.antitone (show (⟨1, by omega⟩ : Fin m) ≤ j by change 1 ≤ j.1; omega)
      have h1lt : x ⟨1, by omega⟩ < x ⟨0, by omega⟩ - x ⟨m - 1, by omega⟩ := by linarith
      exact lt_of_le_of_lt hle h1lt
    · rw [map1_of_ne_zero hm x hi0]
      exact hanti hij
  · by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, map1_zero]
      have h1pos : 0 < x ⟨1, by omega⟩ := hpos _
      linarith
    · rw [map1_of_ne_zero hm x hi0]
      exact hpos i

/-- The slow triangle map sends every point of `cone0 ∪ cone1` into `cone`. -/
theorem slowTriangleMap_mem_cone {m : ℕ} {hm : 2 ≤ m} {x : Fin m → ℝ}
    (hx : x ∈ cone0 hm ∪ cone1 hm) : slowTriangleMap hm x ∈ cone m := by
  rcases hx with hx0 | hx1
  · rw [slowTriangleMap_eq_map0_of_mem_cone0 hx0]
    exact map0_mem_cone hx0
  · rw [slowTriangleMap_eq_map1_of_mem_cone1 hx1]
    exact map1_mem_cone hx1

/-- The bundled subtype map `↑(cone0 hm ∪ cone1 hm) → ↑(cone m)` induced by
`SlowTriangle.slowTriangleMap`. -/
@[expose] noncomputable def slowTriangleSubtypeMap {m : ℕ} (hm : 2 ≤ m) :
    ↑(cone0 hm ∪ cone1 hm) → ↑(cone m) :=
  fun x ↦ ⟨slowTriangleMap hm x.1, slowTriangleMap_mem_cone x.2⟩

/-- Defining formula for `SlowTriangle.slowTriangleSubtypeMap`. -/
theorem slowTriangleSubtypeMap_def {m : ℕ} (hm : 2 ≤ m) (x : ↑(cone0 hm ∪ cone1 hm)) :
    slowTriangleSubtypeMap hm x = ⟨slowTriangleMap hm x.1, slowTriangleMap_mem_cone x.2⟩ :=
  rfl

/-- Coercion of `SlowTriangle.slowTriangleSubtypeMap` to the ambient vector space `Fin m → ℝ`. -/
@[simp, grind =]
theorem coe_slowTriangleSubtypeMap {m : ℕ} (hm : 2 ≤ m) (x : ↑(cone0 hm ∪ cone1 hm)) :
    (slowTriangleSubtypeMap hm x : Fin m → ℝ) = slowTriangleMap hm x.1 :=
  rfl

/-- The explicit inverse `T_0⁻¹` of `map0`: `(y_1, ..., y_m) ↦ (y_1 + y_m, y_1, ..., y_{m-1})`. -/
@[expose] def inv0 {m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ if i.1 = 0 then y ⟨0, by omega⟩ + y ⟨m - 1, by omega⟩ else y ⟨i.1 - 1, by omega⟩

/-- Defining formula for `SlowTriangle.inv0`. -/
theorem inv0_def {m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) :
    inv0 hm y = fun i ↦
      if i.1 = 0 then y ⟨0, by omega⟩ + y ⟨m - 1, by omega⟩ else y ⟨i.1 - 1, by omega⟩ :=
  rfl

/-- Coordinatewise formula for `SlowTriangle.inv0`. -/
theorem inv0_apply {m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) (i : Fin m) :
    inv0 hm y i =
      if i.1 = 0 then y ⟨0, by omega⟩ + y ⟨m - 1, by omega⟩ else y ⟨i.1 - 1, by omega⟩ :=
  rfl

/-- Zeroth coordinate of `SlowTriangle.inv0`. -/
@[simp, grind =]
theorem inv0_zero {m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) :
    inv0 hm y ⟨0, by omega⟩ = y ⟨0, by omega⟩ + y ⟨m - 1, by omega⟩ := by
  simp [inv0]

/-- Evaluation of `SlowTriangle.inv0` at nonzero indices. -/
@[simp, grind =]
theorem inv0_of_ne_zero {m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) {i : Fin m}
    (hi : i.1 ≠ 0) : inv0 hm y i = y ⟨i.1 - 1, by omega⟩ := by
  simp [inv0, hi]

/-- The explicit inverse `T_1⁻¹` of `map1`: `(y_1, ..., y_m) ↦ (y_1 + y_m, y_2, ..., y_m)`. -/
@[expose] def inv1 {m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ if i.1 = 0 then y ⟨0, by omega⟩ + y ⟨m - 1, by omega⟩ else y i

/-- Defining formula for `SlowTriangle.inv1`. -/
theorem inv1_def {m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) :
    inv1 hm y = fun i ↦ if i.1 = 0 then y ⟨0, by omega⟩ + y ⟨m - 1, by omega⟩ else y i :=
  rfl

/-- Coordinatewise formula for `SlowTriangle.inv1`. -/
theorem inv1_apply {m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) (i : Fin m) :
    inv1 hm y i = if i.1 = 0 then y ⟨0, by omega⟩ + y ⟨m - 1, by omega⟩ else y i :=
  rfl

/-- Zeroth coordinate of `SlowTriangle.inv1`. -/
@[simp, grind =]
theorem inv1_zero {m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) :
    inv1 hm y ⟨0, by omega⟩ = y ⟨0, by omega⟩ + y ⟨m - 1, by omega⟩ := by
  simp [inv1]

/-- Evaluation of `SlowTriangle.inv1` at nonzero indices. -/
@[simp, grind =]
theorem inv1_of_ne_zero {m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) {i : Fin m}
    (hi : i.1 ≠ 0) : inv1 hm y i = y i := by
  simp [inv1, hi]

/-- Left inverse identity `inv0 (map0 x) = x` on `ℝ^m`. -/
theorem inv0_map0 {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) : inv0 hm (map0 hm x) = x := by
  ext i
  by_cases hi : i.1 = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hi_eq, inv0_zero, map0_zero, map0_last]
    ring
  · rw [inv0_of_ne_zero hm (map0 hm x) hi, map0_apply_of_lt hm x (by dsimp; omega)]
    congr 1
    ext
    dsimp
    omega

/-- Right inverse identity `map0 (inv0 y) = y` on `ℝ^m`. -/
theorem map0_inv0 {m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) : map0 hm (inv0 hm y) = y := by
  ext i
  by_cases hi : i.1 + 1 < m
  · rw [map0_apply_of_lt hm (inv0 hm y) hi, inv0_of_ne_zero hm y (by dsimp; omega)]
    congr 1
  · have hilast : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hilast, map0_last, inv0_zero, inv0_of_ne_zero hm y (by dsimp; omega)]
    have h1 : (⟨1 - 1, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext rfl
    rw [h1]
    ring

/-- Left inverse identity `inv1 (map1 x) = x` on `ℝ^m`. -/
theorem inv1_map1 {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) : inv1 hm (map1 hm x) = x := by
  ext i
  by_cases hi : i.1 = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hi_eq, inv1_zero, map1_zero, map1_last]
    ring
  · rw [inv1_of_ne_zero hm (map1 hm x) hi, map1_of_ne_zero hm x hi]

/-- Right inverse identity `map1 (inv1 y) = y` on `ℝ^m`. -/
theorem map1_inv1 {m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℝ) : map1 hm (inv1 hm y) = y := by
  ext i
  by_cases hi : i.1 = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hi_eq, map1_zero, inv1_zero, inv1_of_ne_zero hm y (by dsimp; omega)]
    ring
  · rw [map1_of_ne_zero hm (inv1 hm y) hi, inv1_of_ne_zero hm y hi]

/-- The inverse `inv0` sends every point of `cone` into `cone0`. -/
theorem inv0_mem_cone0 {m : ℕ} {hm : 2 ≤ m} {y : Fin m → ℝ} (hy : y ∈ cone m) :
    inv0 hm y ∈ cone0 hm := by
  rcases hy with ⟨hanti, hpos⟩
  refine ⟨⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · by_cases hi : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi
      have hj0 : j.1 ≠ 0 := by omega
      rw [hi_eq, inv0_zero, inv0_of_ne_zero hm y hj0]
      have hle : y ⟨j.1 - 1, by omega⟩ ≤ y ⟨0, by omega⟩ :=
        hanti.antitone (show (⟨0, by omega⟩ : Fin m) ≤ ⟨j.1 - 1, by omega⟩ by
          change 0 ≤ j.1 - 1; omega)
      have hlast : 0 < y ⟨m - 1, by omega⟩ := hpos _
      linarith
    · have hj0 : j.1 ≠ 0 := by omega
      rw [inv0_of_ne_zero hm y hi, inv0_of_ne_zero hm y hj0]
      exact hanti (show (⟨i.1 - 1, by omega⟩ : Fin m) < ⟨j.1 - 1, by omega⟩ by
        change i.1 - 1 < j.1 - 1; omega)
  · by_cases hi : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi_eq, inv0_zero]
      exact add_pos (hpos _) (hpos _)
    · rw [inv0_of_ne_zero hm y hi]
      exact hpos _
  · rw [inv0_zero, inv0_of_ne_zero hm y (by dsimp; omega),
      inv0_of_ne_zero hm y (by dsimp; omega)]
    have h1 : (⟨1 - 1, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext rfl
    rw [h1]
    have hlt : y ⟨m - 1, by omega⟩ < y ⟨m - 1 - 1, by omega⟩ :=
      hanti (show (⟨m - 1 - 1, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩ by
        change m - 1 - 1 < m - 1; omega)
    linarith

/-- The inverse `inv1` sends every point of `cone` into `cone1`. -/
theorem inv1_mem_cone1 {m : ℕ} {hm : 2 ≤ m} {y : Fin m → ℝ} (hy : y ∈ cone m) :
    inv1 hm y ∈ cone1 hm := by
  rcases hy with ⟨hanti, hpos⟩
  refine ⟨⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · have hj0 : j.1 ≠ 0 := by omega
    rw [inv1_of_ne_zero hm y hj0]
    by_cases hi : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi_eq, inv1_zero]
      have hlt : y j < y ⟨0, by omega⟩ :=
        hanti (show (⟨0, by omega⟩ : Fin m) < j by change 0 < j.1; omega)
      have hlast : 0 < y ⟨m - 1, by omega⟩ := hpos _
      linarith
    · rw [inv1_of_ne_zero hm y hi]
      exact hanti hij
  · by_cases hi : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi_eq, inv1_zero]
      exact add_pos (hpos _) (hpos _)
    · rw [inv1_of_ne_zero hm y hi]
      exact hpos _
  · rw [inv1_zero, inv1_of_ne_zero hm y (by dsimp; omega),
      inv1_of_ne_zero hm y (by dsimp; omega)]
    have hlt : y ⟨1, by omega⟩ < y ⟨0, by omega⟩ :=
      hanti (show (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩ by change 0 < 1; omega)
    linarith

/-- The branch `map0` restricts to a bijection from `cone0` onto `cone`. -/
theorem bijOn_map0 {m : ℕ} (hm : 2 ≤ m) : Set.BijOn (map0 hm) (cone0 hm) (cone m) :=
  ⟨fun _ hx ↦ map0_mem_cone hx,
    fun x₁ _ x₂ _ h ↦ by rw [← inv0_map0 hm x₁, ← inv0_map0 hm x₂, h],
    fun y hy ↦ ⟨inv0 hm y, inv0_mem_cone0 hy, map0_inv0 hm y⟩⟩

/-- The branch `map1` restricts to a bijection from `cone1` onto `cone`. -/
theorem bijOn_map1 {m : ℕ} (hm : 2 ≤ m) : Set.BijOn (map1 hm) (cone1 hm) (cone m) :=
  ⟨fun _ hx ↦ map1_mem_cone hx,
    fun x₁ _ x₂ _ h ↦ by rw [← inv1_map1 hm x₁, ← inv1_map1 hm x₂, h],
    fun y hy ↦ ⟨inv1 hm y, inv1_mem_cone1 hy, map1_inv1 hm y⟩⟩

/-- The inverse branch `inv0` restricts to a bijection from `cone` onto `cone0`. -/
theorem bijOn_inv0 {m : ℕ} (hm : 2 ≤ m) : Set.BijOn (inv0 hm) (cone m) (cone0 hm) :=
  ⟨fun _ hy ↦ inv0_mem_cone0 hy,
    fun y₁ _ y₂ _ h ↦ by rw [← map0_inv0 hm y₁, ← map0_inv0 hm y₂, h],
    fun x hx ↦ ⟨map0 hm x, map0_mem_cone hx, inv0_map0 hm x⟩⟩

/-- The inverse branch `inv1` restricts to a bijection from `cone` onto `cone1`. -/
theorem bijOn_inv1 {m : ℕ} (hm : 2 ≤ m) : Set.BijOn (inv1 hm) (cone m) (cone1 hm) :=
  ⟨fun _ hy ↦ inv1_mem_cone1 hy,
    fun y₁ _ y₂ _ h ↦ by rw [← map1_inv1 hm y₁, ← map1_inv1 hm y₂, h],
    fun x hx ↦ ⟨map1 hm x, map1_mem_cone hx, inv1_map1 hm x⟩⟩

/-- Bundled equivalence between `↑(cone0 hm)` and `↑(cone m)` realized by `map0` and `inv0`. -/
@[expose] def cone0EquivCone {m : ℕ} (hm : 2 ≤ m) : ↑(cone0 hm) ≃ ↑(cone m) where
  toFun x := ⟨map0 hm x.1, map0_mem_cone x.2⟩
  invFun y := ⟨inv0 hm y.1, inv0_mem_cone0 y.2⟩
  left_inv x := Subtype.ext (inv0_map0 hm x.1)
  right_inv y := Subtype.ext (map0_inv0 hm y.1)

/-- Application formula for `SlowTriangle.cone0EquivCone`. -/
@[simp, grind =]
theorem cone0EquivCone_apply {m : ℕ} (hm : 2 ≤ m) (x : ↑(cone0 hm)) :
    cone0EquivCone hm x = ⟨map0 hm x.1, map0_mem_cone x.2⟩ :=
  rfl

/-- Inverse application formula for `SlowTriangle.cone0EquivCone`. -/
@[simp, grind =]
theorem cone0EquivCone_symm_apply {m : ℕ} (hm : 2 ≤ m) (y : ↑(cone m)) :
    (cone0EquivCone hm).symm y = ⟨inv0 hm y.1, inv0_mem_cone0 y.2⟩ :=
  rfl

/-- Ambient vector value of `SlowTriangle.cone0EquivCone`. -/
theorem coe_cone0EquivCone {m : ℕ} (hm : 2 ≤ m) (x : ↑(cone0 hm)) :
    (cone0EquivCone hm x : Fin m → ℝ) = map0 hm x.1 :=
  rfl

/-- Ambient vector value of `(SlowTriangle.cone0EquivCone hm).symm`. -/
theorem coe_cone0EquivCone_symm {m : ℕ} (hm : 2 ≤ m) (y : ↑(cone m)) :
    ((cone0EquivCone hm).symm y : Fin m → ℝ) = inv0 hm y.1 :=
  rfl

/-- Bundled equivalence between `↑(cone1 hm)` and `↑(cone m)` realized by `map1` and `inv1`. -/
@[expose] def cone1EquivCone {m : ℕ} (hm : 2 ≤ m) : ↑(cone1 hm) ≃ ↑(cone m) where
  toFun x := ⟨map1 hm x.1, map1_mem_cone x.2⟩
  invFun y := ⟨inv1 hm y.1, inv1_mem_cone1 y.2⟩
  left_inv x := Subtype.ext (inv1_map1 hm x.1)
  right_inv y := Subtype.ext (map1_inv1 hm y.1)

/-- Application formula for `SlowTriangle.cone1EquivCone`. -/
@[simp, grind =]
theorem cone1EquivCone_apply {m : ℕ} (hm : 2 ≤ m) (x : ↑(cone1 hm)) :
    cone1EquivCone hm x = ⟨map1 hm x.1, map1_mem_cone x.2⟩ :=
  rfl

/-- Inverse application formula for `SlowTriangle.cone1EquivCone`. -/
@[simp, grind =]
theorem cone1EquivCone_symm_apply {m : ℕ} (hm : 2 ≤ m) (y : ↑(cone m)) :
    (cone1EquivCone hm).symm y = ⟨inv1 hm y.1, inv1_mem_cone1 y.2⟩ :=
  rfl

/-- Ambient vector value of `SlowTriangle.cone1EquivCone`. -/
theorem coe_cone1EquivCone {m : ℕ} (hm : 2 ≤ m) (x : ↑(cone1 hm)) :
    (cone1EquivCone hm x : Fin m → ℝ) = map1 hm x.1 :=
  rfl

/-- Ambient vector value of `(SlowTriangle.cone1EquivCone hm).symm`. -/
theorem coe_cone1EquivCone_symm {m : ℕ} (hm : 2 ≤ m) (y : ↑(cone m)) :
    ((cone1EquivCone hm).symm y : Fin m → ℝ) = inv1 hm y.1 :=
  rfl

/-- The bundled slow triangle map on `cone0 ∪ cone1` is surjective onto `cone`. -/
theorem slowTriangleSubtypeMap_surjective {m : ℕ} (hm : 2 ≤ m) :
    Function.Surjective (slowTriangleSubtypeMap hm) := by
  intro y
  refine ⟨⟨inv0 hm y.1, Or.inl (inv0_mem_cone0 y.2)⟩, Subtype.ext ?_⟩
  rw [coe_slowTriangleSubtypeMap, slowTriangleMap_eq_map0_of_mem_cone0 (inv0_mem_cone0 y.2),
    map0_inv0]

/-- Agreement of `SlowTriangle.slowTriangleSubtypeMap` on `cone0` with `cone0EquivCone`. -/
theorem slowTriangleSubtypeMap_inl {m : ℕ} (hm : 2 ≤ m) (x : ↑(cone0 hm)) :
    slowTriangleSubtypeMap hm ⟨x.1, Or.inl x.2⟩ = cone0EquivCone hm x :=
  Subtype.ext (slowTriangleMap_eq_map0_of_mem_cone0 x.2)

/-- Agreement of `SlowTriangle.slowTriangleSubtypeMap` on `cone1` with `cone1EquivCone`. -/
theorem slowTriangleSubtypeMap_inr {m : ℕ} (hm : 2 ≤ m) (x : ↑(cone1 hm)) :
    slowTriangleSubtypeMap hm ⟨x.1, Or.inr x.2⟩ = cone1EquivCone hm x :=
  Subtype.ext (slowTriangleMap_eq_map1_of_mem_cone1 x.2)

/-! ### Diagonal Boundary Degeneracy -/

/-- On the diagonal `coneD`, applying `map0` repeats the final coordinate in the last two
entries. -/
theorem map0_penultimate_eq_last_of_mem_coneD {m : ℕ} {hm : 2 ≤ m} {x : Fin m → ℝ}
    (hx : x ∈ coneD hm) : map0 hm x ⟨m - 2, by omega⟩ = map0 hm x ⟨m - 1, by omega⟩ := by
  rw [map0_apply_of_lt hm x (by dsimp; omega), map0_last]
  have hidx : (⟨(⟨m - 2, by omega⟩ : Fin m).1 + 1, by dsimp; omega⟩ : Fin m) =
      ⟨m - 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx, hx.2]

/-- No point of `coneD` maps into `cone` under `map0`, because its last two entries coincide. -/
theorem map0_notMem_cone_of_mem_coneD {m : ℕ} {hm : 2 ≤ m} {x : Fin m → ℝ}
    (hx : x ∈ coneD hm) : map0 hm x ∉ cone m := by
  intro hmem
  have hlt : map0 hm x ⟨m - 1, by omega⟩ < map0 hm x ⟨m - 2, by omega⟩ :=
    hmem.1 (show (⟨m - 2, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩ by change m - 2 < m - 1; omega)
  exact hlt.ne' (map0_penultimate_eq_last_of_mem_coneD hx)

/-- On the diagonal `coneD`, applying `map1` repeats the second coordinate in the first two
entries. -/
theorem map1_zero_eq_one_of_mem_coneD {m : ℕ} {hm : 2 ≤ m} {x : Fin m → ℝ}
    (hx : x ∈ coneD hm) : map1 hm x ⟨0, by omega⟩ = map1 hm x ⟨1, by omega⟩ := by
  rw [map1_zero, map1_one]
  linarith [hx.2]

/-- No point of `coneD` maps into `cone` under `map1`, because its first two entries coincide. -/
theorem map1_notMem_cone_of_mem_coneD {m : ℕ} {hm : 2 ≤ m} {x : Fin m → ℝ}
    (hx : x ∈ coneD hm) : map1 hm x ∉ cone m := by
  intro hmem
  have hlt : map1 hm x ⟨1, by omega⟩ < map1 hm x ⟨0, by omega⟩ :=
    hmem.1 (show (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩ by change 0 < 1; omega)
  exact hlt.ne' (map1_zero_eq_one_of_mem_coneD hx)

/-- No point of `coneD` maps into `cone` under `SlowTriangle.slowTriangleMap`. -/
theorem slowTriangleMap_notMem_cone_of_mem_coneD {m : ℕ} {hm : 2 ≤ m} {x : Fin m → ℝ}
    (hx : x ∈ coneD hm) : slowTriangleMap hm x ∉ cone m := by
  rw [slowTriangleMap_eq_map1_of_mem_coneD hx]
  exact map1_notMem_cone_of_mem_coneD hx

/-! ### Dimension-Two Specialization and Farey Ratios -/

/-- Explicit membership criterion for `SlowTriangle.cone` in dimension `2`. -/
theorem mem_cone_two_iff (x : Fin 2 → ℝ) : x ∈ cone 2 ↔ x 1 < x 0 ∧ 0 < x 1 := by
  constructor
  · intro hx
    exact ⟨hx.1 (by decide), hx.2 1⟩
  · rintro ⟨h10, h1pos⟩
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hij
      exact h10
    · fin_cases i
      · exact h1pos.trans h10
      · exact h1pos

/-- Explicit membership criterion for `SlowTriangle.cone0` in dimension `2`. -/
theorem mem_cone0_two_iff (x : Fin 2 → ℝ) :
    x ∈ cone0 (le_rfl : 2 ≤ 2) ↔ x 1 < x 0 ∧ 0 < x 1 ∧ x 0 < 2 * x 1 := by
  rw [mem_cone0, mem_cone_two_iff]
  change (x 1 < x 0 ∧ 0 < x 1) ∧ x 0 - x 1 < x 1 ↔ x 1 < x 0 ∧ 0 < x 1 ∧ x 0 < 2 * x 1
  constructor
  · rintro ⟨⟨h10, h1pos⟩, hlt⟩
    exact ⟨h10, h1pos, by linarith⟩
  · rintro ⟨h10, h1pos, hlt⟩
    exact ⟨⟨h10, h1pos⟩, by linarith⟩

/-- Explicit membership criterion for `SlowTriangle.cone1` in dimension `2`. -/
theorem mem_cone1_two_iff (x : Fin 2 → ℝ) :
    x ∈ cone1 (le_rfl : 2 ≤ 2) ↔ x 1 < x 0 ∧ 0 < x 1 ∧ 2 * x 1 < x 0 := by
  rw [mem_cone1, mem_cone_two_iff]
  change (x 1 < x 0 ∧ 0 < x 1) ∧ x 1 < x 0 - x 1 ↔ x 1 < x 0 ∧ 0 < x 1 ∧ 2 * x 1 < x 0
  constructor
  · rintro ⟨⟨h10, h1pos⟩, hgt⟩
    exact ⟨h10, h1pos, by linarith⟩
  · rintro ⟨h10, h1pos, hgt⟩
    exact ⟨⟨h10, h1pos⟩, by linarith⟩

/-- Explicit membership criterion for `SlowTriangle.coneD` in dimension `2`. -/
theorem mem_coneD_two_iff (x : Fin 2 → ℝ) :
    x ∈ coneD (le_rfl : 2 ≤ 2) ↔ 0 < x 1 ∧ x 0 = 2 * x 1 := by
  rw [mem_coneD, mem_cone_two_iff]
  change (x 1 < x 0 ∧ 0 < x 1) ∧ x 0 - x 1 = x 1 ↔ 0 < x 1 ∧ x 0 = 2 * x 1
  constructor
  · rintro ⟨⟨_, h1pos⟩, heq⟩
    exact ⟨h1pos, by linarith⟩
  · rintro ⟨h1pos, heq⟩
    exact ⟨⟨by linarith, h1pos⟩, by linarith⟩

/-- Explicit formula for `SlowTriangle.map0` in dimension `2`. -/
theorem map0_two (x : Fin 2 → ℝ) : map0 (le_rfl : 2 ≤ 2) x = ![x 1, x 0 - x 1] := by
  ext i
  fin_cases i
  · change map0 (le_rfl : 2 ≤ 2) x ⟨0, by omega⟩ = x 1
    rw [map0_zero]; rfl
  · change map0 (le_rfl : 2 ≤ 2) x ⟨1, by omega⟩ = x 0 - x 1
    rw [map0_last]; rfl

/-- Explicit formula for `SlowTriangle.map1` in dimension `2`. -/
theorem map1_two (x : Fin 2 → ℝ) : map1 (le_rfl : 2 ≤ 2) x = ![x 0 - x 1, x 1] := by
  ext i
  fin_cases i
  · change map1 (le_rfl : 2 ≤ 2) x ⟨0, by omega⟩ = x 0 - x 1
    rw [map1_zero]; rfl
  · change map1 (le_rfl : 2 ≤ 2) x ⟨1, by omega⟩ = x 1
    rw [map1_one]; rfl

/-- Explicit formula for `SlowTriangle.slowTriangleMap` on `cone0` in dimension `2`. -/
theorem slowTriangleMap_two_of_mem_cone0 {x : Fin 2 → ℝ} (hx : x ∈ cone0 (le_rfl : 2 ≤ 2)) :
    slowTriangleMap (le_rfl : 2 ≤ 2) x = ![x 1, x 0 - x 1] := by
  rw [slowTriangleMap_eq_map0_of_mem_cone0 hx, map0_two]

/-- Explicit formula for `SlowTriangle.slowTriangleMap` on `cone1` in dimension `2`. -/
theorem slowTriangleMap_two_of_mem_cone1 {x : Fin 2 → ℝ} (hx : x ∈ cone1 (le_rfl : 2 ≤ 2)) :
    slowTriangleMap (le_rfl : 2 ≤ 2) x = ![x 0 - x 1, x 1] := by
  rw [slowTriangleMap_eq_map1_of_mem_cone1 hx, map1_two]

/-- Explicit formula for `SlowTriangle.inv0` in dimension `2`. -/
theorem inv0_two (y : Fin 2 → ℝ) : inv0 (le_rfl : 2 ≤ 2) y = ![y 0 + y 1, y 0] := by
  ext i
  fin_cases i
  · change inv0 (le_rfl : 2 ≤ 2) y ⟨0, by omega⟩ = y 0 + y 1
    rw [inv0_zero]; rfl
  · change inv0 (le_rfl : 2 ≤ 2) y ⟨1, by omega⟩ = y 0
    rw [inv0_of_ne_zero _ _ (by dsimp; omega)]; rfl

/-- Explicit formula for `SlowTriangle.inv1` in dimension `2`. -/
theorem inv1_two (y : Fin 2 → ℝ) : inv1 (le_rfl : 2 ≤ 2) y = ![y 0 + y 1, y 1] := by
  ext i
  fin_cases i
  · change inv1 (le_rfl : 2 ≤ 2) y ⟨0, by omega⟩ = y 0 + y 1
    rw [inv1_zero]; rfl
  · change inv1 (le_rfl : 2 ≤ 2) y ⟨1, by omega⟩ = y 1
    rw [inv1_of_ne_zero _ _ (by dsimp; omega)]; rfl

/-- In dimension `2`, the coordinate ratio `x 1 / x 0` transforms on `cone0` by the upper
Farey branch `r ↦ (1 - r) / r`. -/
theorem farey_ratio_cone0 {x : Fin 2 → ℝ} (hx : x ∈ cone0 (le_rfl : 2 ≤ 2)) :
    let y := slowTriangleMap (le_rfl : 2 ≤ 2) x
    y 1 / y 0 = (1 - x 1 / x 0) / (x 1 / x 0) := by
  dsimp
  rw [slowTriangleMap_two_of_mem_cone0 hx]
  have hx0 : x 0 ≠ 0 := ((mem_cone.mp hx.1).2 0).ne'
  have hx1 : x 1 ≠ 0 := ((mem_cone.mp hx.1).2 1).ne'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp

/-- In dimension `2`, the coordinate ratio `x 1 / x 0` transforms on `cone1` by the lower
Farey branch `r ↦ r / (1 - r)`. -/
theorem farey_ratio_cone1 {x : Fin 2 → ℝ} (hx : x ∈ cone1 (le_rfl : 2 ≤ 2)) :
    let y := slowTriangleMap (le_rfl : 2 ≤ 2) x
    y 1 / y 0 = (x 1 / x 0) / (1 - x 1 / x 0) := by
  dsimp
  rw [slowTriangleMap_two_of_mem_cone1 hx]
  have hx0 : x 0 ≠ 0 := ((mem_cone.mp hx.1).2 0).ne'
  have hdiff : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr ((mem_cone_two_iff x).mp hx.1).1.ne'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp

/-! ### Nonemptiness and Dimension-Three Non-Vacuity Witnesses -/

/-- Canonical diagonal witness `(m, m - 1, ..., 1)` in `SlowTriangle.coneD`. -/
private theorem canonicalDiag_mem_coneD {m : ℕ} (hm : 2 ≤ m) :
    (fun i : Fin m ↦ (m : ℝ) - (i.1 : ℝ)) ∈ coneD hm := by
  refine ⟨⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · have hlt : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
    linarith
  · have hle : (i.1 : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt i.2
    linarith
  · have hlast : ((⟨m - 1, by omega⟩ : Fin m).1 : ℝ) = (m : ℝ) - 1 := by
      dsimp
      rw [Nat.cast_sub (by omega)]
      simp
    dsimp
    rw [hlast]
    simp

/-- For every `m ≥ 2`, the diagonal subcone `coneD` is nonempty. -/
theorem coneD_nonempty {m : ℕ} (hm : 2 ≤ m) : (coneD hm).Nonempty :=
  ⟨_, canonicalDiag_mem_coneD hm⟩

/-- For every `m ≥ 2`, the ambient cone `cone` is nonempty. -/
theorem cone_nonempty {m : ℕ} (hm : 2 ≤ m) : (cone m).Nonempty :=
  let ⟨x, hx⟩ := coneD_nonempty hm
  ⟨x, hx.1⟩

/-- For every `m ≥ 2`, the first subcone `cone0` is nonempty. -/
theorem cone0_nonempty {m : ℕ} (hm : 2 ≤ m) : (cone0 hm).Nonempty :=
  let ⟨y, hy⟩ := cone_nonempty hm
  ⟨inv0 hm y, inv0_mem_cone0 hy⟩

/-- For every `m ≥ 2`, the second subcone `cone1` is nonempty. -/
theorem cone1_nonempty {m : ℕ} (hm : 2 ≤ m) : (cone1 hm).Nonempty :=
  let ⟨y, hy⟩ := cone_nonempty hm
  ⟨inv1 hm y, inv1_mem_cone1 hy⟩

/-- The bundled slow triangle map on `cone0 ∪ cone1` is not injective, as every point of `cone`
admits distinct preimages in `cone0` and `cone1`. -/
theorem not_injective_slowTriangleSubtypeMap {m : ℕ} (hm : 2 ≤ m) :
    ¬ Function.Injective (slowTriangleSubtypeMap hm) := by
  intro hinj
  obtain ⟨y, hy⟩ := cone_nonempty hm
  let x0 : ↑(cone0 hm ∪ cone1 hm) := ⟨inv0 hm y, Or.inl (inv0_mem_cone0 hy)⟩
  let x1 : ↑(cone0 hm ∪ cone1 hm) := ⟨inv1 hm y, Or.inr (inv1_mem_cone1 hy)⟩
  have heq : slowTriangleSubtypeMap hm x0 = slowTriangleSubtypeMap hm x1 := by
    apply Subtype.ext
    change slowTriangleMap hm (inv0 hm y) = slowTriangleMap hm (inv1 hm y)
    rw [slowTriangleMap_eq_map0_of_mem_cone0 (inv0_mem_cone0 hy),
      slowTriangleMap_eq_map1_of_mem_cone1 (inv1_mem_cone1 hy), map0_inv0, map1_inv1]
  have hx : x0 = x1 := hinj heq
  have hval : inv0 hm y = inv1 hm y := congrArg Subtype.val hx
  exact (Set.disjoint_left.mp (disjoint_cone0_cone1 hm) (inv0_mem_cone0 hy))
    (hval ▸ inv1_mem_cone1 hy)

/-- Explicit membership criterion for `SlowTriangle.cone` in dimension `3`. -/
theorem mem_cone_three_iff (x : Fin 3 → ℝ) :
    x ∈ cone 3 ↔ x 1 < x 0 ∧ x 2 < x 1 ∧ 0 < x 2 := by
  constructor
  · intro hx
    exact ⟨hx.1 (by decide), hx.1 (by decide), hx.2 2⟩
  · rintro ⟨h10, h21, h2pos⟩
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hij
      · exact h10
      · exact h21.trans h10
      · exact h21
    · fin_cases i
      · exact h2pos.trans (h21.trans h10)
      · exact h2pos.trans h21
      · exact h2pos

/-- Non-vacuity witness in dimension `3`: `![5, 4, 2] ∈ cone0`. -/
theorem vec_five_four_two_mem_cone0 :
    (![(5 : ℝ), 4, 2] : Fin 3 → ℝ) ∈ cone0 (by decide : 2 ≤ 3) := by
  rw [mem_cone0, mem_cone_three_iff]
  change (4 < (5 : ℝ) ∧ 2 < (4 : ℝ) ∧ 0 < (2 : ℝ)) ∧ (5 : ℝ) - 4 < 2
  norm_num

/-- Non-vacuity witness in dimension `3`: `![7, 4, 2] ∈ cone1`. -/
theorem vec_seven_four_two_mem_cone1 :
    (![(7 : ℝ), 4, 2] : Fin 3 → ℝ) ∈ cone1 (by decide : 2 ≤ 3) := by
  rw [mem_cone1, mem_cone_three_iff]
  change (4 < (7 : ℝ) ∧ 2 < (4 : ℝ) ∧ 0 < (2 : ℝ)) ∧ (2 : ℝ) < 7 - 4
  norm_num

/-- Non-vacuity witness in dimension `3`: `![6, 4, 2] ∈ coneD`. -/
theorem vec_six_four_two_mem_coneD :
    (![(6 : ℝ), 4, 2] : Fin 3 → ℝ) ∈ coneD (by decide : 2 ≤ 3) := by
  rw [mem_coneD, mem_cone_three_iff]
  change (4 < (6 : ℝ) ∧ 2 < (4 : ℝ) ∧ 0 < (2 : ℝ)) ∧ (6 : ℝ) - 4 = 2
  norm_num

/-- Explicit evaluation of `SlowTriangle.slowTriangleMap` on the `cone0` witness `![5, 4, 2]`. -/
theorem slowTriangleMap_five_four_two :
    slowTriangleMap (by decide : 2 ≤ 3) ![(5 : ℝ), 4, 2] = ![4, 2, 1] := by
  rw [slowTriangleMap_eq_map0_of_mem_cone0 vec_five_four_two_mem_cone0]
  ext i
  fin_cases i
  · change map0 (by decide : 2 ≤ 3) ![(5 : ℝ), 4, 2] ⟨0, by omega⟩ = 4
    rw [map0_zero]; norm_num
  · change map0 (by decide : 2 ≤ 3) ![(5 : ℝ), 4, 2] ⟨1, by omega⟩ = 2
    rw [map0_apply_of_lt _ _ (by dsimp; omega)]; norm_num
  · change map0 (by decide : 2 ≤ 3) ![(5 : ℝ), 4, 2] ⟨2, by omega⟩ = 1
    rw [map0_last]; norm_num

/-- Explicit evaluation of `SlowTriangle.slowTriangleMap` on the `cone1` witness `![7, 4, 2]`. -/
theorem slowTriangleMap_seven_four_two :
    slowTriangleMap (by decide : 2 ≤ 3) ![(7 : ℝ), 4, 2] = ![5, 4, 2] := by
  rw [slowTriangleMap_eq_map1_of_mem_cone1 vec_seven_four_two_mem_cone1]
  ext i
  fin_cases i
  · change map1 (by decide : 2 ≤ 3) ![(7 : ℝ), 4, 2] ⟨0, by omega⟩ = 5
    rw [map1_zero]; norm_num
  · change map1 (by decide : 2 ≤ 3) ![(7 : ℝ), 4, 2] ⟨1, by omega⟩ = 4
    rw [map1_one]; rfl
  · change map1 (by decide : 2 ≤ 3) ![(7 : ℝ), 4, 2] ⟨2, by omega⟩ = 2
    rw [map1_last]; rfl

/-- Explicit boundary-degeneracy witness: `map0` carries `![6, 4, 2] ∈ coneD` outside `cone 3`. -/
theorem map0_six_four_two_notMem_cone :
    map0 (by decide : 2 ≤ 3) ![(6 : ℝ), 4, 2] ∉ cone 3 :=
  map0_notMem_cone_of_mem_coneD vec_six_four_two_mem_coneD

/-- Explicit boundary-degeneracy witness: `map1` carries `![6, 4, 2] ∈ coneD` outside `cone 3`. -/
theorem map1_six_four_two_notMem_cone :
    map1 (by decide : 2 ≤ 3) ![(6 : ℝ), 4, 2] ∉ cone 3 :=
  map1_notMem_cone_of_mem_coneD vec_six_four_two_mem_coneD

end Papers.arxiv_2212_02369.SlowTriangle
