module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Ghodousian, Sara Zal, "Comparison of
   solutions resulted from direct problems formulated as FRE", arXiv:2207.12183,
   https://arxiv.org/abs/2207.12183. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12183.DirectProblem

/-!
# The Pea–Melon Applied Direct FRE Example

This module formalizes the pea–strawberry–banana–melon applied example from Sections 2 and 3 of
`arXiv:2207.12183` (`main.tex`), verifying:

1. The $3 \times 4$ fuzzy relational matrix `Papers.arxiv_2207_12183.peaMelonMatrix` (`Long`,
   `Heavy`, `Voluminous` against `Pea`, `Strawberry`, `Banana`, `Melon`) and the test object
   vectors `Papers.arxiv_2207_12183.xDot` and `Papers.arxiv_2207_12183.xDDot`.
2. Exact evaluations of `Papers.arxiv_2207_12183.freMaxSolve` for `xDot` and `xDDot` under the
   Gödel, product, Łukasiewicz, and drastic triangular norms, together with the general structural
   bound `b₁ ≤ b₄` (`Papers.arxiv_2207_12183.freMaxCol_pea_le_melon`,
   `Papers.arxiv_2207_12183.freCol_pea_le_melon`) for all input vectors and all triangular norms and
   conorms.
3. Exact evaluations of the similarity-difference direct problem
   `Papers.arxiv_2207_12183.diffMaxSolve` for `xDot` and `xDDot`, strict monotone ordering of their
   components (`Pea > Strawberry > Banana > Melon`), the two-nonzero-entry condition, and the
   strict inequality `freMaxCol TNorm.godel < diffMaxCol` across all four columns.

## Main declarations

- `Papers.arxiv_2207_12183.peaMelonMatrix`, `Papers.arxiv_2207_12183.peaMelonMatrix_pea_lt_melon`:
  the $3 \times 4$ fuzzy relation matrix and strict column domination `Pea < Melon`.
- `Papers.arxiv_2207_12183.xDot`, `Papers.arxiv_2207_12183.xDDot`: the two test object property
  vectors.
- `Papers.arxiv_2207_12183.freMaxSolve_godel_xDot`,
  `Papers.arxiv_2207_12183.freMaxSolve_product_xDot`,
  `Papers.arxiv_2207_12183.freMaxSolve_lukasiewicz_xDot`,
  `Papers.arxiv_2207_12183.freMaxSolve_drastic_xDot`: exact `max`-$T$ direct FRE solutions for
  `xDot`.
- `Papers.arxiv_2207_12183.freMaxSolve_godel_xDDot`,
  `Papers.arxiv_2207_12183.freMaxSolve_product_xDDot`,
  `Papers.arxiv_2207_12183.freMaxSolve_lukasiewicz_xDDot`,
  `Papers.arxiv_2207_12183.freMaxSolve_drastic_xDDot`: exact `max`-$T$ direct FRE solutions for
  `xDDot`.
- `Papers.arxiv_2207_12183.freMaxCol_pea_le_melon`, `Papers.arxiv_2207_12183.freCol_pea_le_melon`:
  universal `Pea ≤ Melon` ordering for every `x`, `T : TNorm`, and `S : SNorm`.
- `Papers.arxiv_2207_12183.diffMaxSolve_xDot`, `Papers.arxiv_2207_12183.diffMaxSolve_xDDot`,
  `Papers.arxiv_2207_12183.diffMaxCol_xDDot_banana_eq`,
  `Papers.arxiv_2207_12183.strictAnti_diffMaxCol_xDot`,
  `Papers.arxiv_2207_12183.strictAnti_diffMaxCol_xDDot`: similarity-difference evaluations and
  strict decreasing ordering.
- `Papers.arxiv_2207_12183.xDot_exists_two_nonzero_min`,
  `Papers.arxiv_2207_12183.xDDot_exists_two_nonzero_min`,
  `Papers.arxiv_2207_12183.xDot_cor1_cols`, `Papers.arxiv_2207_12183.not_xDot_cor1_banana`,
  `Papers.arxiv_2207_12183.xDot_max_lt_one_cols`,
  `Papers.arxiv_2207_12183.freMaxCol_godel_xDot_lt_diffMaxCol`: columnwise conditions for the
  comparison theorems.

## Source correspondence

All references refer to `main.tex` (`arXiv:2207.12183`):

- Section 2, Table 1 and $A$ (lines 85–108): `Papers.arxiv_2207_12183.peaMelonMatrix`,
  `Papers.arxiv_2207_12183.peaMelonMatrix_apply`.
- Section 2, $\dot{x}$ and Eqs. at lines 126–137: `Papers.arxiv_2207_12183.xDot`,
  `Papers.arxiv_2207_12183.freMaxSolve_godel_xDot`,
  `Papers.arxiv_2207_12183.freMaxSolve_product_xDot`,
  `Papers.arxiv_2207_12183.freMaxSolve_lukasiewicz_xDot`,
  `Papers.arxiv_2207_12183.freMaxSolve_drastic_xDot`.
- Section 2, $\ddot{x}$ and Eqs. at lines 138–143: `Papers.arxiv_2207_12183.xDDot`,
  `Papers.arxiv_2207_12183.freMaxSolve_godel_xDDot`,
  `Papers.arxiv_2207_12183.freMaxSolve_product_xDDot`,
  `Papers.arxiv_2207_12183.freMaxSolve_lukasiewicz_xDDot`,
  `Papers.arxiv_2207_12183.freMaxSolve_drastic_xDDot`.
- Section 2, general $b_1 \le b_4$ property (line 148):
  `Papers.arxiv_2207_12183.peaMelonMatrix_pea_lt_melon`,
  `Papers.arxiv_2207_12183.freMaxCol_pea_le_melon`,
  `Papers.arxiv_2207_12183.freCol_pea_le_melon`.
- Section 3, $\dot{b}$ and $\ddot{b}$ (lines 168–170): `Papers.arxiv_2207_12183.diffMaxSolve_xDot`,
  `Papers.arxiv_2207_12183.diffMaxSolve_xDDot`,
  `Papers.arxiv_2207_12183.diffMaxCol_xDDot_banana_eq`,
  `Papers.arxiv_2207_12183.strictAnti_diffMaxCol_xDot`,
  `Papers.arxiv_2207_12183.strictAnti_diffMaxCol_xDDot`,
  `Papers.arxiv_2207_12183.xDot_exists_two_nonzero_min`,
  `Papers.arxiv_2207_12183.xDDot_exists_two_nonzero_min`,
  `Papers.arxiv_2207_12183.xDot_cor1_cols`, `Papers.arxiv_2207_12183.xDot_max_lt_one_cols`.
-/

@[expose] public section

namespace Papers.arxiv_2207_12183

open unitInterval

section PeaMelonData

/-- The $3 \times 4$ fuzzy relational matrix $A$ relating properties (`Long`, `Heavy`,
`Voluminous`) to basket contents (`Pea`, `Strawberry`, `Banana`, `Melon`). -/
noncomputable def peaMelonMatrix : Matrix (Fin 3) (Fin 4) unitInterval :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => ⟨3 / 10, by norm_num, by norm_num⟩
    | 0, 2 => ⟨98 / 100, by norm_num, by norm_num⟩
    | 0, 3 => ⟨7 / 10, by norm_num, by norm_num⟩
    | 1, 0 => ⟨1 / 1000, by norm_num, by norm_num⟩
    | 1, 1 => ⟨1 / 100, by norm_num, by norm_num⟩
    | 1, 2 => ⟨1 / 10, by norm_num, by norm_num⟩
    | 1, 3 => ⟨99 / 100, by norm_num, by norm_num⟩
    | 2, 0 => ⟨4 / 1000, by norm_num, by norm_num⟩
    | 2, 1 => ⟨42 / 1000, by norm_num, by norm_num⟩
    | 2, 2 => ⟨3 / 10, by norm_num, by norm_num⟩
    | 2, 3 => 1

/-- Definitional unfolding of `peaMelonMatrix`. -/
lemma peaMelonMatrix_def :
    peaMelonMatrix =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 0
        | 0, 1 => ⟨3 / 10, by norm_num, by norm_num⟩
        | 0, 2 => ⟨98 / 100, by norm_num, by norm_num⟩
        | 0, 3 => ⟨7 / 10, by norm_num, by norm_num⟩
        | 1, 0 => ⟨1 / 1000, by norm_num, by norm_num⟩
        | 1, 1 => ⟨1 / 100, by norm_num, by norm_num⟩
        | 1, 2 => ⟨1 / 10, by norm_num, by norm_num⟩
        | 1, 3 => ⟨99 / 100, by norm_num, by norm_num⟩
        | 2, 0 => ⟨4 / 1000, by norm_num, by norm_num⟩
        | 2, 1 => ⟨42 / 1000, by norm_num, by norm_num⟩
        | 2, 2 => ⟨3 / 10, by norm_num, by norm_num⟩
        | 2, 3 => 1 := rfl

/-- Entry evaluation of `peaMelonMatrix`. -/
lemma peaMelonMatrix_apply (i : Fin 3) (j : Fin 4) :
    peaMelonMatrix i j = match i, j with
      | 0, 0 => 0
      | 0, 1 => ⟨3 / 10, by norm_num, by norm_num⟩
      | 0, 2 => ⟨98 / 100, by norm_num, by norm_num⟩
      | 0, 3 => ⟨7 / 10, by norm_num, by norm_num⟩
      | 1, 0 => ⟨1 / 1000, by norm_num, by norm_num⟩
      | 1, 1 => ⟨1 / 100, by norm_num, by norm_num⟩
      | 1, 2 => ⟨1 / 10, by norm_num, by norm_num⟩
      | 1, 3 => ⟨99 / 100, by norm_num, by norm_num⟩
      | 2, 0 => ⟨4 / 1000, by norm_num, by norm_num⟩
      | 2, 1 => ⟨42 / 1000, by norm_num, by norm_num⟩
      | 2, 2 => ⟨3 / 10, by norm_num, by norm_num⟩
      | 2, 3 => 1 := rfl

/-- Entry `(0, 0)` (`Long`, `Pea`) of `peaMelonMatrix`, equal to `0`. -/
@[simp, grind =] lemma peaMelonMatrix_0_0 : peaMelonMatrix 0 0 = 0 := rfl
/-- Entry `(0, 1)` (`Long`, `Strawberry`) of `peaMelonMatrix`, equal to `0.3`. -/
@[simp, grind =] lemma peaMelonMatrix_0_1 :
    peaMelonMatrix 0 1 = ⟨3 / 10, by norm_num, by norm_num⟩ := rfl
/-- Entry `(0, 2)` (`Long`, `Banana`) of `peaMelonMatrix`, equal to `0.98`. -/
@[simp, grind =] lemma peaMelonMatrix_0_2 :
    peaMelonMatrix 0 2 = ⟨98 / 100, by norm_num, by norm_num⟩ := rfl
/-- Entry `(0, 3)` (`Long`, `Melon`) of `peaMelonMatrix`, equal to `0.7`. -/
@[simp, grind =] lemma peaMelonMatrix_0_3 :
    peaMelonMatrix 0 3 = ⟨7 / 10, by norm_num, by norm_num⟩ := rfl
/-- Entry `(1, 0)` (`Heavy`, `Pea`) of `peaMelonMatrix`, equal to `0.001`. -/
@[simp, grind =] lemma peaMelonMatrix_1_0 :
    peaMelonMatrix 1 0 = ⟨1 / 1000, by norm_num, by norm_num⟩ := rfl
/-- Entry `(1, 1)` (`Heavy`, `Strawberry`) of `peaMelonMatrix`, equal to `0.01`. -/
@[simp, grind =] lemma peaMelonMatrix_1_1 :
    peaMelonMatrix 1 1 = ⟨1 / 100, by norm_num, by norm_num⟩ := rfl
/-- Entry `(1, 2)` (`Heavy`, `Banana`) of `peaMelonMatrix`, equal to `0.1`. -/
@[simp, grind =] lemma peaMelonMatrix_1_2 :
    peaMelonMatrix 1 2 = ⟨1 / 10, by norm_num, by norm_num⟩ := rfl
/-- Entry `(1, 3)` (`Heavy`, `Melon`) of `peaMelonMatrix`, equal to `0.99`. -/
@[simp, grind =] lemma peaMelonMatrix_1_3 :
    peaMelonMatrix 1 3 = ⟨99 / 100, by norm_num, by norm_num⟩ := rfl
/-- Entry `(2, 0)` (`Voluminous`, `Pea`) of `peaMelonMatrix`, equal to `0.004`. -/
@[simp, grind =] lemma peaMelonMatrix_2_0 :
    peaMelonMatrix 2 0 = ⟨4 / 1000, by norm_num, by norm_num⟩ := rfl
/-- Entry `(2, 1)` (`Voluminous`, `Strawberry`) of `peaMelonMatrix`, equal to `0.042`. -/
@[simp, grind =] lemma peaMelonMatrix_2_1 :
    peaMelonMatrix 2 1 = ⟨42 / 1000, by norm_num, by norm_num⟩ := rfl
/-- Entry `(2, 2)` (`Voluminous`, `Banana`) of `peaMelonMatrix`, equal to `0.3`. -/
@[simp, grind =] lemma peaMelonMatrix_2_2 :
    peaMelonMatrix 2 2 = ⟨3 / 10, by norm_num, by norm_num⟩ := rfl
/-- Entry `(2, 3)` (`Voluminous`, `Melon`) of `peaMelonMatrix`, equal to `1`. -/
@[simp, grind =] lemma peaMelonMatrix_2_3 : peaMelonMatrix 2 3 = 1 := rfl

/-- In every row of `peaMelonMatrix`, the Pea entry (`j = 0`) is strictly smaller than the Melon
entry (`j = 3`). -/
theorem peaMelonMatrix_pea_lt_melon :
    ∀ i : Fin 3, peaMelonMatrix i 0 < peaMelonMatrix i 3 := by
  intro i
  fin_cases i <;> rw [← Subtype.coe_lt_coe] <;> norm_num

/-- First test object property vector $[0.004, 0.002, 0.003] \in [0, 1]^3$. -/
noncomputable def xDot : Fin 3 → unitInterval :=
  ![⟨4 / 1000, by norm_num, by norm_num⟩,
    ⟨2 / 1000, by norm_num, by norm_num⟩,
    ⟨3 / 1000, by norm_num, by norm_num⟩]

/-- Definitional unfolding of `xDot`. -/
lemma xDot_def :
    xDot = ![⟨4 / 1000, by norm_num, by norm_num⟩,
      ⟨2 / 1000, by norm_num, by norm_num⟩,
      ⟨3 / 1000, by norm_num, by norm_num⟩] := rfl

/-- Component `0` (`Long`) of `xDot`, equal to `0.004`. -/
@[simp, grind =] lemma xDot_zero : xDot 0 = ⟨4 / 1000, by norm_num, by norm_num⟩ := rfl
/-- Component `1` (`Heavy`) of `xDot`, equal to `0.002`. -/
@[simp, grind =] lemma xDot_one : xDot 1 = ⟨2 / 1000, by norm_num, by norm_num⟩ := rfl
/-- Component `2` (`Voluminous`) of `xDot`, equal to `0.003`. -/
@[simp, grind =] lemma xDot_two : xDot 2 = ⟨3 / 1000, by norm_num, by norm_num⟩ := rfl

/-- Second test object property vector $[0, 0.001, 0.004] \in [0, 1]^3$. -/
noncomputable def xDDot : Fin 3 → unitInterval :=
  ![0, ⟨1 / 1000, by norm_num, by norm_num⟩, ⟨4 / 1000, by norm_num, by norm_num⟩]

/-- Definitional unfolding of `xDDot`. -/
lemma xDDot_def :
    xDDot = ![0, ⟨1 / 1000, by norm_num, by norm_num⟩, ⟨4 / 1000, by norm_num, by norm_num⟩] :=
  rfl

/-- Component `0` (`Long`) of `xDDot`, equal to `0`. -/
@[simp, grind =] lemma xDDot_zero : xDDot 0 = 0 := rfl
/-- Component `1` (`Heavy`) of `xDDot`, equal to `0.001`. -/
@[simp, grind =] lemma xDDot_one : xDDot 1 = ⟨1 / 1000, by norm_num, by norm_num⟩ := rfl
/-- Component `2` (`Voluminous`) of `xDDot`, equal to `0.004`. -/
@[simp, grind =] lemma xDDot_two : xDDot 2 = ⟨4 / 1000, by norm_num, by norm_num⟩ := rfl

end PeaMelonData

section PrivateHelpers

private lemma unitInterval_ne_one_of_coe_lt {x : unitInterval} (h : (x : ℝ) < 1) : x ≠ 1 :=
  fun h1 ↦ h.ne (congrArg Subtype.val h1)

private lemma min_ne_zero_of_coe_pos {u v : unitInterval}
    (hu : 0 < (u : ℝ)) (hv : 0 < (v : ℝ)) : min u v ≠ 0 :=
  mt unitInterval.min_eq_zero_iff.mp (not_or.mpr
    ⟨fun h ↦ hu.ne' (congrArg Subtype.val h), fun h ↦ hv.ne' (congrArg Subtype.val h)⟩)

private lemma coe_max_unitInterval (u v : unitInterval) :
    ((max u v : unitInterval) : ℝ) = max (u : ℝ) (v : ℝ) := by
  rcases le_total u v with huv | hvu
  · rw [max_eq_right huv, max_eq_right (Subtype.coe_le_coe.mpr huv)]
  · rw [max_eq_left hvu, max_eq_left (Subtype.coe_le_coe.mpr hvu)]

private lemma fin3_sup_eq (f : Fin 3 → unitInterval) :
    Finset.univ.sup f = max (f 0) (max (f 1) (f 2)) := by
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
  · fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact max_le (Finset.le_sup (Finset.mem_univ 0))
      (max_le (Finset.le_sup (Finset.mem_univ 1)) (Finset.le_sup (Finset.mem_univ 2)))

private lemma coe_fin3_sup (f : Fin 3 → unitInterval) :
    ((Finset.univ.sup f : unitInterval) : ℝ) = max (f 0 : ℝ) (max (f 1 : ℝ) (f 2 : ℝ)) := by
  rw [fin3_sup_eq, coe_max_unitInterval, coe_max_unitInterval]

private lemma coe_freMaxSolve_apply (T : TNorm) (x : Fin 3 → unitInterval)
    (A : Matrix (Fin 3) (Fin 4) unitInterval) (j : Fin 4) :
    (freMaxSolve T x A j : ℝ) =
      max (T (x 0) (A 0 j) : ℝ) (max (T (x 1) (A 1 j) : ℝ) (T (x 2) (A 2 j) : ℝ)) := by
  rw [freMaxSolve_apply, freMaxCol_apply, coe_fin3_sup]

private lemma coe_diffMaxSolve_apply (x : Fin 3 → unitInterval)
    (A : Matrix (Fin 3) (Fin 4) unitInterval) (j : Fin 4) :
    (diffMaxSolve x A j : ℝ) =
      max (lukasiewiczBiResid (x 0) (A 0 j) : ℝ)
        (max (lukasiewiczBiResid (x 1) (A 1 j) : ℝ) (lukasiewiczBiResid (x 2) (A 2 j) : ℝ)) := by
  rw [diffMaxSolve_apply, diffMaxCol_apply, coe_fin3_sup]

private lemma fin4_unitInterval_ext {b : Fin 4 → unitInterval} {r₀ r₁ r₂ r₃ : ℝ}
    (h₀ : 0 ≤ r₀) (h₀' : r₀ ≤ 1) (h₁ : 0 ≤ r₁) (h₁' : r₁ ≤ 1)
    (h₂ : 0 ≤ r₂) (h₂' : r₂ ≤ 1) (h₃ : 0 ≤ r₃) (h₃' : r₃ ≤ 1)
    (e₀ : (b 0 : ℝ) = r₀) (e₁ : (b 1 : ℝ) = r₁) (e₂ : (b 2 : ℝ) = r₂) (e₃ : (b 3 : ℝ) = r₃) :
    b = ![⟨r₀, h₀, h₀'⟩, ⟨r₁, h₁, h₁'⟩, ⟨r₂, h₂, h₂'⟩, ⟨r₃, h₃, h₃'⟩] := by
  ext j
  fin_cases j
  · exact e₀
  · exact e₁
  · exact e₂
  · exact e₃

private lemma coe_freMaxCol_drastic_eq_zero {x : Fin 3 → unitInterval}
    {j : Fin 4} (hx : ∀ i : Fin 3, x i ≠ 1) (hA : ∀ i : Fin 3, peaMelonMatrix i j ≠ 1) :
    (freMaxSolve TNorm.drastic x peaMelonMatrix j : ℝ) = 0 := by
  rw [coe_freMaxSolve_apply]
  have hz : ∀ i : Fin 3, (TNorm.drastic (x i) (peaMelonMatrix i j) : ℝ) = 0 := fun i ↦ by
    have hmax : max (x i) (peaMelonMatrix i j) ≠ 1 :=
      mt unitInterval.max_eq_one_iff.mp (not_or.mpr ⟨hx i, hA i⟩)
    rw [TNorm.drastic_eq_zero_of_max_ne_one hmax, Set.Icc.coe_zero]
  rw [hz 0, hz 1, hz 2]
  norm_num

private lemma xDot_ne_one (i : Fin 3) : xDot i ≠ 1 :=
  unitInterval_ne_one_of_coe_lt
    (by fin_cases i <;> (dsimp; norm_num [xDot_zero, xDot_one, xDot_two]))

private lemma xDDot_ne_one (i : Fin 3) : xDDot i ≠ 1 :=
  unitInterval_ne_one_of_coe_lt
    (by fin_cases i <;> (dsimp; norm_num [xDDot_zero, xDDot_one, xDDot_two]))

private lemma peaMelonMatrix_lt_one_of_col_lt_three {j : Fin 4} (hj : j ≠ 3) (i : Fin 3) :
    peaMelonMatrix i j ≠ 1 := by
  refine unitInterval_ne_one_of_coe_lt ?_
  fin_cases j
  · fin_cases i <;> (dsimp; norm_num [peaMelonMatrix_0_0, peaMelonMatrix_1_0, peaMelonMatrix_2_0])
  · fin_cases i <;> (dsimp; norm_num [peaMelonMatrix_0_1, peaMelonMatrix_1_1, peaMelonMatrix_2_1])
  · fin_cases i <;> (dsimp; norm_num [peaMelonMatrix_0_2, peaMelonMatrix_1_2, peaMelonMatrix_2_2])
  · exact absurd rfl hj

end PrivateHelpers

section SectionTwoEvaluations

/-- Direct `max`-`min` (Gödel) FRE solution for `xDot`: `[0.003, 0.004, 0.004, 0.004]`. -/
theorem freMaxSolve_godel_xDot :
    freMaxSolve TNorm.godel xDot peaMelonMatrix =
      ![⟨3 / 1000, by norm_num, by norm_num⟩, ⟨4 / 1000, by norm_num, by norm_num⟩,
        ⟨4 / 1000, by norm_num, by norm_num⟩, ⟨4 / 1000, by norm_num, by norm_num⟩] := by
  refine fin4_unitInterval_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ <;>
  · rw [coe_freMaxSolve_apply]; simp only [TNorm.coe_godel]; norm_num

/-- Direct `max`-product FRE solution for `xDot`: `[0.000012, 0.0012, 0.00392, 0.003]`. -/
theorem freMaxSolve_product_xDot :
    freMaxSolve TNorm.product xDot peaMelonMatrix =
      ![⟨12 / 1000000, by norm_num, by norm_num⟩, ⟨12 / 10000, by norm_num, by norm_num⟩,
        ⟨392 / 100000, by norm_num, by norm_num⟩, ⟨3 / 1000, by norm_num, by norm_num⟩] := by
  refine fin4_unitInterval_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ <;>
  · rw [coe_freMaxSolve_apply]; simp only [TNorm.coe_product]; norm_num

/-- Direct `max`-Łukasiewicz FRE solution for `xDot`: `[0, 0, 0, 0.003]`. -/
theorem freMaxSolve_lukasiewicz_xDot :
    freMaxSolve TNorm.lukasiewicz xDot peaMelonMatrix =
      ![0, 0, 0, ⟨3 / 1000, by norm_num, by norm_num⟩] := by
  refine fin4_unitInterval_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ <;>
  · rw [coe_freMaxSolve_apply]; simp only [TNorm.coe_lukasiewicz]; norm_num

/-- Direct `max`-drastic FRE solution for `xDot`: `[0, 0, 0, 0.003]`. -/
theorem freMaxSolve_drastic_xDot :
    freMaxSolve TNorm.drastic xDot peaMelonMatrix =
      ![0, 0, 0, ⟨3 / 1000, by norm_num, by norm_num⟩] := by
  refine fin4_unitInterval_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · exact coe_freMaxCol_drastic_eq_zero xDot_ne_one
      (peaMelonMatrix_lt_one_of_col_lt_three (by decide))
  · exact coe_freMaxCol_drastic_eq_zero xDot_ne_one
      (peaMelonMatrix_lt_one_of_col_lt_three (by decide))
  · exact coe_freMaxCol_drastic_eq_zero xDot_ne_one
      (peaMelonMatrix_lt_one_of_col_lt_three (by decide))
  · rw [coe_freMaxSolve_apply]
    have h0 : TNorm.drastic (xDot 0) (peaMelonMatrix 0 3) = 0 :=
      TNorm.drastic_eq_zero_of_max_ne_one (mt unitInterval.max_eq_one_iff.mp (not_or.mpr
        ⟨xDot_ne_one 0, unitInterval_ne_one_of_coe_lt (by simp; norm_num)⟩))
    have h1 : TNorm.drastic (xDot 1) (peaMelonMatrix 1 3) = 0 :=
      TNorm.drastic_eq_zero_of_max_ne_one (mt unitInterval.max_eq_one_iff.mp (not_or.mpr
        ⟨xDot_ne_one 1, unitInterval_ne_one_of_coe_lt (by simp; norm_num)⟩))
    rw [h0, h1, peaMelonMatrix_2_3, TNorm.one_right]
    simp; norm_num

/-- Direct `max`-`min` (Gödel) FRE solution for `xDDot`: `[0.004, 0.004, 0.004, 0.004]`. -/
theorem freMaxSolve_godel_xDDot :
    freMaxSolve TNorm.godel xDDot peaMelonMatrix =
      ![⟨4 / 1000, by norm_num, by norm_num⟩, ⟨4 / 1000, by norm_num, by norm_num⟩,
        ⟨4 / 1000, by norm_num, by norm_num⟩, ⟨4 / 1000, by norm_num, by norm_num⟩] := by
  refine fin4_unitInterval_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ <;>
  · rw [coe_freMaxSolve_apply]; simp only [TNorm.coe_godel]; norm_num

/-- Direct `max`-product FRE solution for `xDDot`: `[16e-6, 168e-6, 12e-4, 4e-3]`. -/
theorem freMaxSolve_product_xDDot :
    freMaxSolve TNorm.product xDDot peaMelonMatrix =
      ![⟨16 / 1000000, by norm_num, by norm_num⟩, ⟨168 / 1000000, by norm_num, by norm_num⟩,
        ⟨12 / 10000, by norm_num, by norm_num⟩, ⟨4 / 1000, by norm_num, by norm_num⟩] := by
  refine fin4_unitInterval_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ <;>
  · rw [coe_freMaxSolve_apply]; simp only [TNorm.coe_product]; norm_num

/-- Direct `max`-Łukasiewicz FRE solution for `xDDot`: `[0, 0, 0, 0.004]`. -/
theorem freMaxSolve_lukasiewicz_xDDot :
    freMaxSolve TNorm.lukasiewicz xDDot peaMelonMatrix =
      ![0, 0, 0, ⟨4 / 1000, by norm_num, by norm_num⟩] := by
  refine fin4_unitInterval_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ <;>
  · rw [coe_freMaxSolve_apply]; simp only [TNorm.coe_lukasiewicz]; norm_num

/-- Direct `max`-drastic FRE solution for `xDDot`: `[0, 0, 0, 0.004]`. -/
theorem freMaxSolve_drastic_xDDot :
    freMaxSolve TNorm.drastic xDDot peaMelonMatrix =
      ![0, 0, 0, ⟨4 / 1000, by norm_num, by norm_num⟩] := by
  refine fin4_unitInterval_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · exact coe_freMaxCol_drastic_eq_zero xDDot_ne_one
      (peaMelonMatrix_lt_one_of_col_lt_three (by decide))
  · exact coe_freMaxCol_drastic_eq_zero xDDot_ne_one
      (peaMelonMatrix_lt_one_of_col_lt_three (by decide))
  · exact coe_freMaxCol_drastic_eq_zero xDDot_ne_one
      (peaMelonMatrix_lt_one_of_col_lt_three (by decide))
  · rw [coe_freMaxSolve_apply]
    have h0 : TNorm.drastic (xDDot 0) (peaMelonMatrix 0 3) = 0 := by simp
    have h1 : TNorm.drastic (xDDot 1) (peaMelonMatrix 1 3) = 0 :=
      TNorm.drastic_eq_zero_of_max_ne_one (mt unitInterval.max_eq_one_iff.mp (not_or.mpr
        ⟨xDDot_ne_one 1, unitInterval_ne_one_of_coe_lt (by simp; norm_num)⟩))
    rw [h0, h1, peaMelonMatrix_2_3, TNorm.one_right]
    simp; norm_num

/-- For every t-norm `T` and every input vector `x : Fin 3 → unitInterval`, the `max`-`T` direct
problem on `peaMelonMatrix` assigns Pea (`j = 0`) a grade at most that of Melon (`j = 3`). -/
theorem freMaxCol_pea_le_melon (T : TNorm) (x : Fin 3 → unitInterval) :
    freMaxCol T x peaMelonMatrix 0 ≤ freMaxCol T x peaMelonMatrix 3 := by
  rw [freMaxCol_apply, freMaxCol_apply]
  exact Finset.sup_mono_fun fun i _ ↦ T.mono_right (x i) (peaMelonMatrix_pea_lt_melon i).le

/-- For every s-norm `S`, t-norm `T`, and input vector `x : Fin 3 → unitInterval`, the `(S, T)`
direct problem on `peaMelonMatrix` assigns Pea (`j = 0`) a grade at most that of Melon (`j = 3`). -/
theorem freCol_pea_le_melon (S : SNorm) (T : TNorm) (x : Fin 3 → unitInterval) :
    freCol S T x peaMelonMatrix 0 ≤ freCol S T x peaMelonMatrix 3 := by
  rw [freCol_apply, freCol_apply]
  exact snormFold_mono S Finset.univ fun i _ ↦
    T.mono_right (x i) (peaMelonMatrix_pea_lt_melon i).le

end SectionTwoEvaluations

section SectionThreeEvaluations

/-- Exact similarity-difference solution for `xDot`: `[0.999, 0.992, 0.902, 0.304]`. -/
theorem diffMaxSolve_xDot :
    diffMaxSolve xDot peaMelonMatrix =
      ![⟨999 / 1000, by norm_num, by norm_num⟩, ⟨992 / 1000, by norm_num, by norm_num⟩,
        ⟨902 / 1000, by norm_num, by norm_num⟩, ⟨304 / 1000, by norm_num, by norm_num⟩] := by
  refine fin4_unitInterval_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ <;>
  · rw [coe_diffMaxSolve_apply]; simp only [coe_lukasiewiczBiResid]; norm_num

/-- Componentwise decreasing chain for `diffMaxCol xDot peaMelonMatrix`: Melon ≤ Banana ≤
Strawberry ≤ Pea. -/
theorem diffMaxCol_xDot_chain :
    diffMaxCol xDot peaMelonMatrix 3 ≤ diffMaxCol xDot peaMelonMatrix 2 ∧
      diffMaxCol xDot peaMelonMatrix 2 ≤ diffMaxCol xDot peaMelonMatrix 1 ∧
      diffMaxCol xDot peaMelonMatrix 1 ≤ diffMaxCol xDot peaMelonMatrix 0 := by
  have h := diffMaxSolve_xDot
  refine ⟨?_, ?_, ?_⟩
  · rw [← diffMaxSolve_apply xDot peaMelonMatrix 3, ← diffMaxSolve_apply xDot peaMelonMatrix 2, h,
      ← Subtype.coe_le_coe]
    norm_num
  · rw [← diffMaxSolve_apply xDot peaMelonMatrix 2, ← diffMaxSolve_apply xDot peaMelonMatrix 1, h,
      ← Subtype.coe_le_coe]
    norm_num
  · rw [← diffMaxSolve_apply xDot peaMelonMatrix 1, ← diffMaxSolve_apply xDot peaMelonMatrix 0, h,
      ← Subtype.coe_le_coe]
    norm_num

/-- The similarity-difference output `diffMaxCol xDot peaMelonMatrix` is strictly antitone from
Pea (`0`) down to Melon (`3`). -/
theorem strictAnti_diffMaxCol_xDot : StrictAnti (diffMaxCol xDot peaMelonMatrix) := by
  intro i j hij
  rw [← diffMaxSolve_apply xDot peaMelonMatrix i, ← diffMaxSolve_apply xDot peaMelonMatrix j,
    diffMaxSolve_xDot]
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | (rw [← Subtype.coe_lt_coe]; dsimp; norm_num)

/-- Exact similarity-difference solution for `xDDot`: `[1, 0.991, 0.901, 0.3]`. -/
theorem diffMaxSolve_xDDot :
    diffMaxSolve xDDot peaMelonMatrix =
      ![1, ⟨991 / 1000, by norm_num, by norm_num⟩, ⟨901 / 1000, by norm_num, by norm_num⟩,
        ⟨3 / 10, by norm_num, by norm_num⟩] := by
  refine fin4_unitInterval_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ <;>
  · rw [coe_diffMaxSolve_apply]; simp only [coe_lukasiewiczBiResid]; norm_num

/-- Exact Banana (`j = 2`) entry of `diffMaxCol xDDot peaMelonMatrix`, equal to `901 / 1000`. -/
theorem diffMaxCol_xDDot_banana_eq :
    diffMaxCol xDDot peaMelonMatrix 2 = ⟨901 / 1000, by norm_num, by norm_num⟩ := by
  rw [← diffMaxSolve_apply, diffMaxSolve_xDDot]; rfl

/-- The true Banana (`j = 2`) entry `0.901` of `diffMaxCol xDDot peaMelonMatrix` differs from the
printed value `0.974`. -/
theorem diffMaxCol_xDDot_banana_ne_printed :
    (diffMaxCol xDDot peaMelonMatrix 2 : ℝ) ≠ 974 / 1000 := by
  rw [diffMaxCol_xDDot_banana_eq]; norm_num

/-- Componentwise decreasing chain for `diffMaxCol xDDot peaMelonMatrix`: Melon ≤ Banana ≤
Strawberry ≤ Pea. -/
theorem diffMaxCol_xDDot_chain :
    diffMaxCol xDDot peaMelonMatrix 3 ≤ diffMaxCol xDDot peaMelonMatrix 2 ∧
      diffMaxCol xDDot peaMelonMatrix 2 ≤ diffMaxCol xDDot peaMelonMatrix 1 ∧
      diffMaxCol xDDot peaMelonMatrix 1 ≤ diffMaxCol xDDot peaMelonMatrix 0 := by
  have h := diffMaxSolve_xDDot
  refine ⟨?_, ?_, ?_⟩
  · rw [← diffMaxSolve_apply xDDot peaMelonMatrix 3, ← diffMaxSolve_apply xDDot peaMelonMatrix 2, h,
      ← Subtype.coe_le_coe]
    norm_num
  · rw [← diffMaxSolve_apply xDDot peaMelonMatrix 2, ← diffMaxSolve_apply xDDot peaMelonMatrix 1, h,
      ← Subtype.coe_le_coe]
    norm_num
  · rw [← diffMaxSolve_apply xDDot peaMelonMatrix 1, ← diffMaxSolve_apply xDDot peaMelonMatrix 0, h,
      ← Subtype.coe_le_coe]
    norm_num

/-- The similarity-difference output `diffMaxCol xDDot peaMelonMatrix` is strictly antitone from
Pea (`0`) down to Melon (`3`). -/
theorem strictAnti_diffMaxCol_xDDot : StrictAnti (diffMaxCol xDDot peaMelonMatrix) := by
  intro i j hij
  rw [← diffMaxSolve_apply xDDot peaMelonMatrix i, ← diffMaxSolve_apply xDDot peaMelonMatrix j,
    diffMaxSolve_xDDot]
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | (rw [← Subtype.coe_lt_coe]; dsimp; norm_num)

/-- Every column of `peaMelonMatrix` has at least two distinct rows where `min (xDot i) (A i j)`
is nonzero. -/
theorem xDot_exists_two_nonzero_min :
    ∀ j : Fin 4, ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧
      min (xDot i₁) (peaMelonMatrix i₁ j) ≠ 0 ∧ min (xDot i₂) (peaMelonMatrix i₂ j) ≠ 0 := by
  intro j
  refine ⟨1, 2, by decide, ?_, ?_⟩ <;>
  · refine min_ne_zero_of_coe_pos (by simp) ?_
    fin_cases j <;> simp

/-- Every column of `peaMelonMatrix` has at least two distinct rows where `min (xDDot i) (A i j)`
is nonzero. -/
theorem xDDot_exists_two_nonzero_min :
    ∀ j : Fin 4, ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧
      min (xDDot i₁) (peaMelonMatrix i₁ j) ≠ 0 ∧ min (xDDot i₂) (peaMelonMatrix i₂ j) ≠ 0 := by
  intro j
  refine ⟨1, 2, by decide, ?_, ?_⟩ <;>
  · refine min_ne_zero_of_coe_pos (by simp) ?_
    fin_cases j <;> simp

/-- The strict separation condition $2 \max(\dot{x}_i, a_{ij}) - 1 < \min(\dot{x}_i, a_{ij})$
holds in every row for Pea (`j = 0`) and Strawberry (`j = 1`). -/
theorem xDot_cor1_cols :
    ∀ j : Fin 2, ∀ i : Fin 3,
      2 * (max (xDot i) (peaMelonMatrix i j.castSucc.castSucc) : ℝ) - 1 <
        (min (xDot i) (peaMelonMatrix i j.castSucc.castSucc) : ℝ) := by
  intro j i
  fin_cases j <;> fin_cases i <;> simp [min_def, max_def] <;> norm_num

/-- At row `0` (`Long`) and column `2` (`Banana`), $2 \max(\dot{x}_0, a_{0,2}) - 1 = 0.96 \ge
0.004 = \min(\dot{x}_0, a_{0,2})$, so the strict condition $2 \max - 1 < \min$ does not hold on
column `2`. -/
theorem not_xDot_cor1_banana :
    ¬ (2 * (max (xDot 0) (peaMelonMatrix 0 2) : ℝ) - 1 <
      (min (xDot 0) (peaMelonMatrix 0 2) : ℝ)) := by
  simp [min_def, max_def]; norm_num

/-- On the first three columns (`Pea`, `Strawberry`, `Banana`), every entry pair with `xDot` has
maximum strictly less than `1`. -/
theorem xDot_max_lt_one_cols :
    ∀ j : Fin 3, ∀ i : Fin 3, max (xDot i) (peaMelonMatrix i j.castSucc) < 1 := by
  intro j i
  rw [max_lt_iff]
  refine ⟨?_, ?_⟩
  · fin_cases i <;> (rw [← Subtype.coe_lt_coe]; dsimp; norm_num [xDot_zero, xDot_one, xDot_two])
  · exact unitInterval.lt_one_iff_ne_one.mpr
      (peaMelonMatrix_lt_one_of_col_lt_three (by fin_cases j <;> decide) i)

/-- Across all four columns, the `max`-`min` direct problem for `xDot` yields a strictly smaller
value than the similarity-difference direct problem. -/
theorem freMaxCol_godel_xDot_lt_diffMaxCol :
    ∀ j : Fin 4,
      freMaxCol TNorm.godel xDot peaMelonMatrix j < diffMaxCol xDot peaMelonMatrix j := by
  intro j
  have hg := freMaxSolve_godel_xDot
  have hd := diffMaxSolve_xDot
  fin_cases j <;>
    rw [← freMaxSolve_apply, hg, ← diffMaxSolve_apply, hd, ← Subtype.coe_lt_coe] <;> norm_num

/-- Across all four columns, the `max`-`min` direct problem for `xDDot` yields a strictly smaller
value than the similarity-difference direct problem. -/
theorem freMaxCol_godel_xDDot_lt_diffMaxCol :
    ∀ j : Fin 4,
      freMaxCol TNorm.godel xDDot peaMelonMatrix j < diffMaxCol xDDot peaMelonMatrix j := by
  intro j
  have hg := freMaxSolve_godel_xDDot
  have hd := diffMaxSolve_xDDot
  fin_cases j <;>
    rw [← freMaxSolve_apply, hg, ← diffMaxSolve_apply, hd, ← Subtype.coe_lt_coe] <;> norm_num

end SectionThreeEvaluations

end Papers.arxiv_2207_12183
