module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Omar, "Sets Avoiding Full-Rank
   Three-Point Patterns in $(\mathbb{F}_q^n)^k$ Are Exponentially Small", arXiv:2208.14266,
   https://arxiv.org/abs/2208.14266. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2208_14266.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pattern Indicator Diagonalization and Finite-Field Plane Geometry Reductions

This module proves the algebraic pattern-indicator diagonalization and finite-field plane geometry
reductions for Mohamed Omar, *Sets Avoiding Full-Rank Three-Point Patterns in $(\mathbb{F}_q^n)^k$
Are Exponentially Small* (`arXiv:2208.14266v1`), under standard Lean axioms:

1. **Full-Rank `(m + 1)`-Point Pattern Indicator Polynomial & Diagonalization**: linear elimination
   of the step vector `d` via `(M 0)⁻¹`, the multivariate indicator polynomial
   `patternIndicatorPoly` of total degree at most `k * n * (m - 1) * (q - 1)`, its evaluation to
   `1` or `0` on `(Fin n → F)^k`, and diagonalization on `A^(m + 1)` whenever `A` avoids a
   full-rank `(m + 1)`-point pattern (`2 ≤ m`).
2. **Right-Angled Isosceles Configuration**: generating matrices `rightIsoscelesM₁` and
   `rightIsoscelesM₂`, determinant and odd-characteristic full-rank properties, and exact
   equivalence between `AvoidsRightIsosceles` and `AvoidsThreePointPattern`.
3. **$45^\circ$ Isosceles Configuration, Spread, and $\mathbb{F}_7$ Denominator Discrepancy**:
   generating matrix `fortyFiveDegM₂`, full-rank and spread identities when `2 * c ^ 2 = 1`,
   specialization to `ZMod 7` at `c = 5`, and a finite-field counterexample showing that inserting
   square roots into the spread denominator alters the value on `ZMod 7`.
4. **Equilateral Triangle Configuration**: generating matrix `equilateralM₂`, concrete `ZMod 11`
   specialization, determinant identities `det = 1` when `a ^ 2 = 3` and `2 * b = 1`, equal
   pairwise squared lengths, and reduction from `AvoidsEquilateralTriangles` to
   `AvoidsThreePointPattern`.
5. **Intended-Domain Non-Vacuity Constructions**: the horizontal subspace `xAxisFinset n F` of
   cardinality `q ^ n` avoiding right-angled isosceles triples in all dimensions and avoiding
   equilateral triangles at `n = 1` whenever `(3 : F) ≠ 0` (including joint satisfiability over
   `ZMod 11`).

## Main declarations

* `Papers.arxiv_2208_14266.exists_step_iff_eq_mul_inv`
* `Papers.arxiv_2208_14266.patternLinearForm`
* `Papers.arxiv_2208_14266.patternIndicatorPoly`
* `Papers.arxiv_2208_14266.patternIndicatorPoly_totalDegree_le`
* `Papers.arxiv_2208_14266.eval_patternIndicatorPoly`
* `Papers.arxiv_2208_14266.eval_patternIndicatorPoly_diagonal`
* `Papers.arxiv_2208_14266.rightIsoscelesM₁`
* `Papers.arxiv_2208_14266.rightIsoscelesM₂`
* `Papers.arxiv_2208_14266.isFullRankThreePointPattern_rightIsosceles`
* `Papers.arxiv_2208_14266.avoidsRightIsosceles_iff_avoidsThreePointPattern`
* `Papers.arxiv_2208_14266.fortyFiveDegM₂`
* `Papers.arxiv_2208_14266.isFullRankThreePointPattern_fortyFiveDeg`
* `Papers.arxiv_2208_14266.planeSpread_fortyFiveDeg`
* `Papers.arxiv_2208_14266.spread_sqrt_denominator_discrepancy_f7`
* `Papers.arxiv_2208_14266.equilateralM₂`
* `Papers.arxiv_2208_14266.isFullRankThreePointPattern_equilateral`
* `Papers.arxiv_2208_14266.equilateral_pattern_planeDistSq`
* `Papers.arxiv_2208_14266.avoidsThreePointPattern_equilateral_of_avoidsEquilateral`
* `Papers.arxiv_2208_14266.xAxisFinset`
* `Papers.arxiv_2208_14266.avoidsRightIsosceles_xAxisFinset`
* `Papers.arxiv_2208_14266.avoidsEquilateralTriangles_xAxisFinset_one`

## Source correspondence

* `Three-Point_Patterns__arXiv_Aug_30_2022_.tex`, lines 149–156: `exists_step_iff_eq_mul_inv`,
  `patternLinearForm`, `patternIndicatorPoly`, `patternIndicatorPoly_totalDegree_le`,
  `eval_patternIndicatorPoly`, `eval_patternIndicatorPoly_diagonal`.
* `Three-Point_Patterns__arXiv_Aug_30_2022_.tex`, lines 170–179:
  `rightIsoscelesM₁`, `rightIsoscelesM₁_def`, `rightIsoscelesM₂`, `rightIsoscelesM₂_def`,
  `det_rightIsoscelesM₁`, `det_rightIsoscelesM₂`, `det_rightIsosceles_sub`,
  `isFullRankThreePointPattern_rightIsosceles`,
  `isFullRankThreePointPattern_rightIsosceles_of_odd_card`,
  `avoidsRightIsosceles_iff_avoidsThreePointPattern`.
* `Three-Point_Patterns__arXiv_Aug_30_2022_.tex`, lines 181–189: `fortyFiveDegM₂`,
  `fortyFiveDegM₂_def`, `det_fortyFiveDegM₂`, `det_one_sub_fortyFiveDegM₂`,
  `isFullRankThreePointPattern_fortyFiveDeg`,
  `planeSpread_fortyFiveDeg`, `planeSpread_fortyFiveDeg_f7`,
  `spread_sqrt_denominator_discrepancy_f7`.
* `Three-Point_Patterns__arXiv_Aug_30_2022_.tex`, lines 190–201:
  `equilateralM₂`, `equilateralM₂_def`, `equilateralM₂_f11`, `det_equilateralM₂`,
  `det_one_sub_equilateralM₂`, `isFullRankThreePointPattern_equilateral`,
  `equilateral_pattern_planeDistSq`, `avoidsThreePointPattern_equilateral_of_avoidsEquilateral`.

## Formalization Notes

See `README.md#formalization-notes` for the illustrative spread denominator note at lines
185–188 (`spread_sqrt_denominator_discrepancy_f7`).
-/

public section

namespace Papers.arxiv_2208_14266

/-! ### 1. Full-Rank `(m + 1)`-Point Pattern Indicator Polynomial & Diagonalization -/

section PatternIndicator

/-- When the first generating matrix `M ⟨0, hm⟩` is invertible, an `(m + 1)`-tuple `v` is of the
form `v i.succ - v 0 = matrixAction (M i) d` for some step `d` if and only if
`v i.succ - v 0 = matrixAction (M i * (M ⟨0, hm⟩)⁻¹) (v 1 - v 0)` for every `i` with `1 ≤ i`. -/
theorem exists_step_iff_eq_mul_inv {m k n : ℕ} (hm : 1 ≤ m) {R : Type*} [CommRing R]
    {M : Fin m → Matrix (Fin k) (Fin k) R} (hM0 : IsUnit (M ⟨0, hm⟩))
    (v : Fin (m + 1) → (Fin k → Fin n → R)) :
    (∃ d : Fin k → Fin n → R, ∀ i : Fin m, v i.succ - v 0 = matrixAction (M i) d) ↔
      ∀ i : Fin m, 1 ≤ (i : ℕ) →
        v i.succ - v 0 = matrixAction (M i * (M ⟨0, hm⟩)⁻¹) (v ⟨1, by omega⟩ - v 0) := by
  have hdet : IsUnit (M ⟨0, hm⟩).det := (Matrix.isUnit_iff_isUnit_det _).mp hM0
  have hsucc0 : (⟨0, hm⟩ : Fin m).succ = ⟨1, by omega⟩ := rfl
  constructor
  · rintro ⟨d, hd⟩ i _
    have h0 : v ⟨1, by omega⟩ - v 0 = matrixAction (M ⟨0, hm⟩) d := by
      simpa [hsucc0] using hd ⟨0, hm⟩
    rw [h0, ← matrixAction_mul, mul_assoc, Matrix.nonsing_inv_mul _ hdet, mul_one, hd i]
  · intro h
    refine ⟨matrixAction (M ⟨0, hm⟩)⁻¹ (v ⟨1, by omega⟩ - v 0), fun i ↦ ?_⟩
    rw [← matrixAction_mul]
    by_cases hi : (i : ℕ) = 0
    · have hi0 : i = ⟨0, hm⟩ := Fin.ext hi
      subst hi0
      rw [hsucc0, Matrix.mul_nonsing_inv _ hdet, matrixAction_one]
    · exact h i (Nat.one_le_iff_ne_zero.mpr hi)

/-- Coordinate linear form
`X (i.succ, j, ℓ) - X (0, j, ℓ) - ∑ s, C ((M i * (M 0)⁻¹) j s) * (X (1, s, ℓ) - X (0, s, ℓ))`
cutting out the `(j, ℓ)`-entry of the `(i + 1)`-st pattern relation. -/
noncomputable def patternLinearForm {m k n : ℕ} (hm : 1 ≤ m) {F : Type*} [Field F]
    (M : Fin m → Matrix (Fin k) (Fin k) F) (i : Fin m) (j : Fin k) (ℓ : Fin n) :
    MvPolynomial (Fin (m + 1) × Fin k × Fin n) F :=
  MvPolynomial.X (i.succ, j, ℓ) - MvPolynomial.X (0, j, ℓ) -
    ∑ s : Fin k, MvPolynomial.C ((M i * (M ⟨0, hm⟩)⁻¹) j s) *
      (MvPolynomial.X (⟨1, by omega⟩, s, ℓ) - MvPolynomial.X (0, s, ℓ))

theorem patternLinearForm_def {m k n : ℕ} (hm : 1 ≤ m) {F : Type*} [Field F]
    (M : Fin m → Matrix (Fin k) (Fin k) F) (i : Fin m) (j : Fin k) (ℓ : Fin n) :
    patternLinearForm (n := n) hm M i j ℓ =
      MvPolynomial.X (i.succ, j, ℓ) - MvPolynomial.X (0, j, ℓ) -
        ∑ s : Fin k, MvPolynomial.C ((M i * (M ⟨0, hm⟩)⁻¹) j s) *
          (MvPolynomial.X (⟨1, by omega⟩, s, ℓ) - MvPolynomial.X (0, s, ℓ)) := by
  rfl

/-- Multivariate polynomial indicator on `(Fin (m + 1) × Fin k × Fin n)` for the linear relations
`v i.succ - v 0 = matrixAction (M i * (M 0)⁻¹) (v 1 - v 0)` (`1 ≤ i`) over a finite field `F`,
given by `∏_{1 ≤ i < m} ∏_{j < k} ∏_{ℓ < n} (1 - patternLinearForm hm M i j ℓ ^ (|F| - 1))`. -/
noncomputable def patternIndicatorPoly {m k n : ℕ} (hm : 1 ≤ m)
    {F : Type*} [Field F] [Fintype F] (M : Fin m → Matrix (Fin k) (Fin k) F) :
    MvPolynomial (Fin (m + 1) × Fin k × Fin n) F :=
  ∏ i : {i : Fin m // 1 ≤ (i : ℕ)}, ∏ j : Fin k, ∏ ℓ : Fin n,
    (1 - patternLinearForm hm M i.1 j ℓ ^ (Fintype.card F - 1))

theorem patternIndicatorPoly_def {m k n : ℕ} (hm : 1 ≤ m)
    {F : Type*} [Field F] [Fintype F] (M : Fin m → Matrix (Fin k) (Fin k) F) :
    patternIndicatorPoly (n := n) hm M =
      ∏ i : {i : Fin m // 1 ≤ (i : ℕ)}, ∏ j : Fin k, ∏ ℓ : Fin n,
        (1 - patternLinearForm hm M i.1 j ℓ ^ (Fintype.card F - 1)) := by
  rfl

private theorem totalDegree_sub_le {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add p (-q)).trans (max_le_max le_rfl ?_)
  rw [← neg_one_smul R q]
  exact MvPolynomial.totalDegree_smul_le (-1 : R) q

/-- Each coordinate linear form `patternLinearForm hm M i j ℓ` has total degree at most `1`. -/
theorem patternLinearForm_totalDegree_le {m k n : ℕ} (hm : 1 ≤ m) {F : Type*} [Field F]
    (M : Fin m → Matrix (Fin k) (Fin k) F) (i : Fin m) (j : Fin k) (ℓ : Fin n) :
    (patternLinearForm (n := n) hm M i j ℓ).totalDegree ≤ 1 := by
  rw [patternLinearForm_def]
  refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_) <;> simp [MvPolynomial.totalDegree_X]
  · refine MvPolynomial.totalDegree_finsetSum_le fun s _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_) <;> simp [MvPolynomial.totalDegree_X]

private theorem card_subtype_fin_one_le {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card {i : Fin m // 1 ≤ (i : ℕ)} = m - 1 := by
  let e : {i : Fin m // 1 ≤ (i : ℕ)} ≃ Fin (m - 1) :=
    { toFun := fun i ↦ ⟨(i.1 : ℕ) - 1, by have := i.1.isLt; have := i.2; omega⟩
      invFun := fun a ↦ ⟨⟨(a : ℕ) + 1, by omega⟩, by simp⟩
      left_inv := fun ⟨⟨v, hv⟩, h1⟩ ↦ by dsimp at h1; ext; simp; omega
      right_inv := fun ⟨a, ha⟩ ↦ by ext; simp }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- The indicator polynomial `patternIndicatorPoly` has total degree at most
`k * n * (m - 1) * (Fintype.card F - 1)`. -/
theorem patternIndicatorPoly_totalDegree_le {m k n : ℕ} (hm : 1 ≤ m)
    {F : Type*} [Field F] [Fintype F] (M : Fin m → Matrix (Fin k) (Fin k) F) :
    (patternIndicatorPoly (n := n) hm M).totalDegree ≤
      k * n * (m - 1) * (Fintype.card F - 1) := by
  rw [patternIndicatorPoly_def]
  have hfactor : ∀ (i : {i : Fin m // 1 ≤ (i : ℕ)}) (j : Fin k) (ℓ : Fin n),
      (1 - patternLinearForm (n := n) hm M i.1 j ℓ ^ (Fintype.card F - 1)).totalDegree ≤
        Fintype.card F - 1 := by
    intro i j ℓ
    refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simp [MvPolynomial.totalDegree_one]
    · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      calc (Fintype.card F - 1) * (patternLinearForm (n := n) hm M i.1 j ℓ).totalDegree
          ≤ (Fintype.card F - 1) * 1 :=
            Nat.mul_le_mul_left _ (patternLinearForm_totalDegree_le hm M i.1 j ℓ)
        _ = Fintype.card F - 1 := Nat.mul_one _
  calc
    (∏ i : {i : Fin m // 1 ≤ (i : ℕ)}, ∏ j : Fin k, ∏ ℓ : Fin n,
        (1 - patternLinearForm (n := n) hm M i.1 j ℓ ^ (Fintype.card F - 1))).totalDegree
      ≤ ∑ i : {i : Fin m // 1 ≤ (i : ℕ)},
          (∏ j : Fin k, ∏ ℓ : Fin n,
            (1 - patternLinearForm (n := n) hm M i.1 j ℓ ^ (Fintype.card F - 1))).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ i : {i : Fin m // 1 ≤ (i : ℕ)}, ∑ j : Fin k,
          (∏ ℓ : Fin n,
            (1 - patternLinearForm (n := n) hm M i.1 j ℓ ^ (Fintype.card F - 1))).totalDegree :=
        Finset.sum_le_sum fun _ _ ↦ MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ i : {i : Fin m // 1 ≤ (i : ℕ)}, ∑ j : Fin k, ∑ ℓ : Fin n,
          (1 - patternLinearForm (n := n) hm M i.1 j ℓ ^ (Fintype.card F - 1)).totalDegree :=
        Finset.sum_le_sum fun _ _ ↦
          Finset.sum_le_sum fun _ _ ↦ MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _i : {i : Fin m // 1 ≤ (i : ℕ)}, ∑ _j : Fin k, ∑ _ℓ : Fin n,
          (Fintype.card F - 1) :=
        Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun ℓ _ ↦ hfactor i j ℓ
    _ = k * n * (m - 1) * (Fintype.card F - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          card_subtype_fin_one_le hm, smul_eq_mul]
        ring

/-- Evaluation of `patternLinearForm` at `(p ↦ v p.1 p.2.1 p.2.2)`. -/
theorem eval_patternLinearForm {m k n : ℕ} (hm : 1 ≤ m) {F : Type*} [Field F]
    (M : Fin m → Matrix (Fin k) (Fin k) F)
    (v : Fin (m + 1) → (Fin k → Fin n → F)) (i : Fin m) (j : Fin k) (ℓ : Fin n) :
    MvPolynomial.eval (fun p ↦ v p.1 p.2.1 p.2.2) (patternLinearForm hm M i j ℓ) =
      (v i.succ - v 0) j ℓ -
        matrixAction (M i * (M ⟨0, hm⟩)⁻¹) (v ⟨1, by omega⟩ - v 0) j ℓ := by
  simp [patternLinearForm_def]

/-- Evaluation of `patternIndicatorPoly` at `(p ↦ v p.1 p.2.1 p.2.2)` equals `1` if
`v i.succ - v 0 = matrixAction (M i * (M 0)⁻¹) (v 1 - v 0)` for all `1 ≤ i < m`, and `0`
otherwise. -/
theorem eval_patternIndicatorPoly {m k n : ℕ} (hm : 1 ≤ m)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (M : Fin m → Matrix (Fin k) (Fin k) F)
    (v : Fin (m + 1) → (Fin k → Fin n → F)) :
    MvPolynomial.eval (fun p ↦ v p.1 p.2.1 p.2.2) (patternIndicatorPoly hm M) =
      if ∀ i : Fin m, 1 ≤ (i : ℕ) →
          v i.succ - v 0 = matrixAction (M i * (M ⟨0, hm⟩)⁻¹) (v ⟨1, by omega⟩ - v 0)
      then (1 : F) else 0 := by
  have hcard : Fintype.card F - 1 ≠ 0 := by
    have hgt : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  rw [patternIndicatorPoly_def]
  simp only [map_prod, map_sub, map_one, map_pow, eval_patternLinearForm]
  split_ifs with hrel
  · refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦ Finset.prod_eq_one fun ℓ _ ↦ ?_
    have hij := congrFun (congrFun (hrel i.1 i.2) j) ℓ
    rw [sub_eq_zero.mpr hij, zero_pow hcard, sub_zero]
  · push Not at hrel
    rcases hrel with ⟨i, hi, hne⟩
    have hex : ∃ j ℓ, (v i.succ - v 0) j ℓ ≠
        matrixAction (M i * (M ⟨0, hm⟩)⁻¹) (v ⟨1, by omega⟩ - v 0) j ℓ := by
      by_contra hall
      push Not at hall
      exact hne (by ext j ℓ; exact hall j ℓ)
    rcases hex with ⟨j₀, ℓ₀, hjℓ⟩
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : {x : Fin m // 1 ≤ (x : ℕ)})) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ ℓ₀) ?_
    have hsub_ne : (v i.succ - v 0) j₀ ℓ₀ -
        matrixAction (M i * (M ⟨0, hm⟩)⁻¹) (v ⟨1, by omega⟩ - v 0) j₀ ℓ₀ ≠ 0 :=
      sub_ne_zero.mpr hjℓ
    rw [FiniteField.pow_card_sub_one_eq_one _ hsub_ne, sub_self]

/-- Characterization of when `patternIndicatorPoly` evaluates to `1`. -/
theorem eval_patternIndicatorPoly_eq_one_iff {m k n : ℕ} (hm : 1 ≤ m)
    {F : Type*} [Field F] [Fintype F] (M : Fin m → Matrix (Fin k) (Fin k) F)
    (v : Fin (m + 1) → (Fin k → Fin n → F)) :
    MvPolynomial.eval (fun p ↦ v p.1 p.2.1 p.2.2) (patternIndicatorPoly hm M) = 1 ↔
      ∀ i : Fin m, 1 ≤ (i : ℕ) →
        v i.succ - v 0 = matrixAction (M i * (M ⟨0, hm⟩)⁻¹) (v ⟨1, by omega⟩ - v 0) := by
  classical
  rw [eval_patternIndicatorPoly]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- Characterization of when `patternIndicatorPoly` evaluates to a nonzero scalar. -/
theorem eval_patternIndicatorPoly_ne_zero_iff {m k n : ℕ} (hm : 1 ≤ m)
    {F : Type*} [Field F] [Fintype F] (M : Fin m → Matrix (Fin k) (Fin k) F)
    (v : Fin (m + 1) → (Fin k → Fin n → F)) :
    MvPolynomial.eval (fun p ↦ v p.1 p.2.1 p.2.2) (patternIndicatorPoly hm M) ≠ 0 ↔
      ∀ i : Fin m, 1 ≤ (i : ℕ) →
        v i.succ - v 0 = matrixAction (M i * (M ⟨0, hm⟩)⁻¹) (v ⟨1, by omega⟩ - v 0) := by
  classical
  rw [eval_patternIndicatorPoly]
  split_ifs with h
  · exact iff_of_true one_ne_zero h
  · refine ⟨fun h0 ↦ absurd rfl h0, fun hp ↦ absurd hp h⟩

/-- On `A^(m + 1)` (`2 ≤ m`), if `M` is a full-rank pattern and `A` avoids the `(m + 1)`-point
pattern generated by `M`, then `patternIndicatorPoly` evaluates to `1` on the diagonal and `0` off
the diagonal; in particular its evaluation is nonzero if and only if all coordinates coincide. -/
theorem eval_patternIndicatorPoly_diagonal {m k n : ℕ} (hm : 2 ≤ m)
    {F : Type*} [Field F] [Fintype F] {M : Fin m → Matrix (Fin k) (Fin k) F}
    (hfr : IsFullRankPattern M) {A : Finset (Fin k → Fin n → F)} (hA : AvoidsRPointPattern M A)
    (v : Fin (m + 1) → {x : Fin k → Fin n → F // x ∈ A}) :
    MvPolynomial.eval (fun p ↦ (v p.1).1 p.2.1 p.2.2)
      (patternIndicatorPoly (by omega : 1 ≤ m) M) ≠ 0 ↔
      ∀ a b : Fin (m + 1), v a = v b := by
  let u : Fin (m + 1) → (Fin k → Fin n → F) := fun a ↦ (v a).1
  rw [eval_patternIndicatorPoly_ne_zero_iff (by omega : 1 ≤ m) M u]
  rcases (isFullRankPattern_iff M).mp hfr with ⟨hunit, hdiff⟩
  have hA' := (avoidsRPointPattern_iff M A).mp hA
  constructor
  · intro hrel
    have hM0 : IsUnit (M ⟨0, by omega⟩) := hunit ⟨0, by omega⟩
    rcases (exists_step_iff_eq_mul_inv (by omega : 1 ≤ m) hM0 u).mpr hrel with ⟨d, hd⟩
    have hsucc : ∀ i : Fin m, u i.succ = u 0 + matrixAction (M i) d := fun i ↦
      eq_add_of_sub_eq' (hd i)
    have hnot_pat : ¬ IsRPointPattern M u := hA' u (fun a ↦ (v a).2)
    have hnot_inj : ¬ Function.Injective u := fun hinj ↦
      hnot_pat ((isRPointPattern_iff M u).mpr ⟨hinj, u 0, d, rfl, hsucc⟩)
    have hex_lt : ∃ a b : Fin (m + 1), a < b ∧ u a = u b := by
      rw [Function.Injective] at hnot_inj
      push Not at hnot_inj
      rcases hnot_inj with ⟨a₁, a₂, heq, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨a₁, a₂, hlt, heq⟩
      · exact ⟨a₂, a₁, hgt, heq.symm⟩
    rcases hex_lt with ⟨a, b, hab, huab⟩
    have hd0 : d = 0 := by
      by_cases hb0 : b = 0
      · subst hb0
        exact absurd hab (Fin.not_lt_zero a)
      · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hb0
        by_cases ha0 : a = 0
        · subst ha0
          have hact0 : matrixAction (M j) d = 0 := by
            have := congrArg (fun y ↦ y - u 0) (huab.trans (hsucc j))
            simpa using this.symm
          exact (matrixAction_eq_zero_iff_of_isUnit (hunit j) d).mp hact0
        · obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero ha0
          have hij' : i < j := Fin.succ_lt_succ_iff.mp hab
          have hact_eq : matrixAction (M j) d = matrixAction (M i) d := by
            have h1 := (hsucc i).symm.trans (huab.trans (hsucc j))
            exact add_left_cancel h1.symm
          have hsub0 : matrixAction (M j - M i) d = 0 := by
            rw [matrixAction_sub_left, sub_eq_zero]
            exact hact_eq
          exact (matrixAction_eq_zero_iff_of_isUnit (hdiff j i hij') d).mp hsub0
    have hu_const : ∀ a : Fin (m + 1), u a = u 0 := by
      intro c
      refine Fin.cases rfl (fun i ↦ ?_) c
      rw [hsucc i, hd0, matrixAction_zero_right, add_zero]
    intro a₁ a₂
    exact Subtype.ext ((hu_const a₁).trans (hu_const a₂).symm)
  · intro hall i _
    have hi : u i.succ = u 0 := congrArg Subtype.val (hall i.succ 0)
    have h1 : u ⟨1, by omega⟩ = u 0 := congrArg Subtype.val (hall ⟨1, by omega⟩ 0)
    rw [hi, h1, sub_self, matrixAction_zero_right]

/-- Specialization of `eval_patternIndicatorPoly_diagonal` to three-point patterns (`m = 2`). -/
theorem eval_patternIndicatorPoly_pair_diagonal {k n : ℕ}
    {F : Type*} [Field F] [Fintype F] {M₁ M₂ : Matrix (Fin k) (Fin k) F}
    (hfr : IsFullRankThreePointPattern M₁ M₂) {A : Finset (Fin k → Fin n → F)}
    (hA : AvoidsThreePointPattern M₁ M₂ A)
    (v : Fin 3 → {x : Fin k → Fin n → F // x ∈ A}) :
    MvPolynomial.eval (fun p ↦ (v p.1).1 p.2.1 p.2.2)
      (patternIndicatorPoly (by decide : 1 ≤ 2) ![M₁, M₂]) ≠ 0 ↔
      ∀ a b : Fin 3, v a = v b :=
  eval_patternIndicatorPoly_diagonal (by decide : 2 ≤ 2)
    ((isFullRankPattern_pair_iff M₁ M₂).mpr hfr)
    ((avoidsRPointPattern_pair_iff M₁ M₂ A).mpr hA) v

end PatternIndicator

/-! ### 2. Right-Angled Isosceles Configuration -/

section RightIsosceles

/-- First generating matrix `![![1, 0], ![0, 1]]` for the right-angled isosceles pattern in
`(Fin n → R)^2`. -/
def rightIsoscelesM₁ {R : Type*} [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  ![![1, 0], ![0, 1]]

theorem rightIsoscelesM₁_def {R : Type*} [Ring R] :
    rightIsoscelesM₁ (R := R) = ![![1, 0], ![0, 1]] := by
  rfl

/-- `rightIsoscelesM₁` equals the `2 × 2` identity matrix. -/
theorem rightIsoscelesM₁_eq_one {R : Type*} [Ring R] :
    rightIsoscelesM₁ (R := R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Second generating matrix `![![0, -1], ![1, 0]]` (quarter-turn rotation) for the right-angled
isosceles pattern in `(Fin n → R)^2`. -/
def rightIsoscelesM₂ {R : Type*} [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  ![![0, -1], ![1, 0]]

theorem rightIsoscelesM₂_def {R : Type*} [Ring R] :
    rightIsoscelesM₂ (R := R) = ![![0, -1], ![1, 0]] := by
  rfl

/-- Determinant of `rightIsoscelesM₁` equals `1`. -/
@[simp]
theorem det_rightIsoscelesM₁ {R : Type*} [CommRing R] :
    (rightIsoscelesM₁ : Matrix (Fin 2) (Fin 2) R).det = 1 := by
  rw [Matrix.det_fin_two, rightIsoscelesM₁_def]; dsimp; ring

/-- Determinant of `rightIsoscelesM₂` equals `1`. -/
@[simp]
theorem det_rightIsoscelesM₂ {R : Type*} [CommRing R] :
    (rightIsoscelesM₂ : Matrix (Fin 2) (Fin 2) R).det = 1 := by
  rw [Matrix.det_fin_two, rightIsoscelesM₂_def]; dsimp; ring

/-- Determinant of `rightIsoscelesM₁ - rightIsoscelesM₂` equals `2`. -/
theorem det_rightIsosceles_sub {R : Type*} [CommRing R] :
    (rightIsoscelesM₁ - rightIsoscelesM₂ : Matrix (Fin 2) (Fin 2) R).det = 2 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply]
  rw [rightIsoscelesM₁_def, rightIsoscelesM₂_def]; dsimp; ring

/-- In any finite field of odd cardinality, `(2 : F) ≠ 0`. -/
theorem two_ne_zero_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : (2 : F) ≠ 0 := by
  intro h2
  have hchar : ringChar F = 2 := by
    have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa using h2)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · exact absurd h1 CharP.ringChar_ne_one
    · exact h2'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP F 2 := hchar ▸ ringChar.charP F
  rcases FiniteField.card F 2 with ⟨m, _, hm⟩
  have heven : Even (Fintype.card F) := by
    rw [hm]; exact Even.pow_of_ne_zero (by decide : Even 2) m.ne_zero
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- Over any field of characteristic not `2`, `(rightIsoscelesM₁, rightIsoscelesM₂)` is a
full-rank three-point pattern. -/
theorem isFullRankThreePointPattern_rightIsosceles {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    IsFullRankThreePointPattern (rightIsoscelesM₁ (R := F)) rightIsoscelesM₂ := by
  rw [isFullRankThreePointPattern_iff]
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (by simp),
    (Matrix.isUnit_iff_isUnit_det _).mpr (by simp),
    (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
  rw [det_rightIsosceles_sub]; exact h2.isUnit

/-- Over any finite field of odd cardinality, `(rightIsoscelesM₁, rightIsoscelesM₂)` is a
full-rank three-point pattern. -/
theorem isFullRankThreePointPattern_rightIsosceles_of_odd_card
    {F : Type*} [Field F] [Fintype F] (hodd : Odd (Fintype.card F)) :
    IsFullRankThreePointPattern (rightIsoscelesM₁ (R := F)) rightIsoscelesM₂ :=
  isFullRankThreePointPattern_rightIsosceles (two_ne_zero_of_odd_card hodd)

/-- Three vectors form a right-angled isosceles triple `![a, b], ![a + u, b + v], ![a - v, b + u]`
if and only if they form the three-point pattern generated by `rightIsoscelesM₁` and
`rightIsoscelesM₂`. -/
theorem isRightIsoscelesTriple_iff_isThreePointPattern {n : ℕ} {R : Type*} [Ring R]
    (p₁ p₂ p₃ : Fin 2 → Fin n → R) :
    IsRightIsoscelesTriple p₁ p₂ p₃ ↔
      IsThreePointPattern rightIsoscelesM₁ rightIsoscelesM₂ p₁ p₂ p₃ := by
  simp only [isRightIsoscelesTriple_iff, isThreePointPattern_iff, rightIsoscelesM₁_eq_one,
    matrixAction_one]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨a, b, u, v, rfl, rfl, rfl⟩
    refine ⟨![a, b], ![u, v], rfl, by ext i ℓ; fin_cases i <;> rfl, ?_⟩
    ext i ℓ
    fin_cases i
    · simp only [Pi.add_apply]; rw [matrixAction_apply, Fin.sum_univ_two, rightIsoscelesM₂_def]
      dsimp; simp [sub_eq_add_neg]
    · simp only [Pi.add_apply]; rw [matrixAction_apply, Fin.sum_univ_two, rightIsoscelesM₂_def]
      dsimp; simp
  · rintro ⟨x, d, rfl, rfl, rfl⟩
    refine ⟨p₁ 0, p₁ 1, d 0, d 1, by ext i ℓ; fin_cases i <;> rfl,
      by ext i ℓ; fin_cases i <;> rfl, ?_⟩
    ext i ℓ
    fin_cases i
    · simp only [Pi.add_apply]; rw [matrixAction_apply, Fin.sum_univ_two, rightIsoscelesM₂_def]
      dsimp; simp [sub_eq_add_neg]
    · simp only [Pi.add_apply]; rw [matrixAction_apply, Fin.sum_univ_two, rightIsoscelesM₂_def]
      dsimp; simp

/-- A finite subset `A ⊆ (Fin n → R)^2` avoids right-angled isosceles triples if and only if it
avoids the three-point pattern generated by `rightIsoscelesM₁` and `rightIsoscelesM₂`. -/
theorem avoidsRightIsosceles_iff_avoidsThreePointPattern {n : ℕ} {R : Type*} [Ring R]
    (A : Finset (Fin 2 → Fin n → R)) :
    AvoidsRightIsosceles A ↔ AvoidsThreePointPattern rightIsoscelesM₁ rightIsoscelesM₂ A := by
  simp only [avoidsRightIsosceles_iff, avoidsThreePointPattern_iff,
    isRightIsoscelesTriple_iff_isThreePointPattern]

end RightIsosceles

/-! ### 3. $45^\circ$ Isosceles Configuration, Spread, and $\mathbb{F}_7$ Denominator Note -/

section FortyFiveDeg

/-- Generating matrix `![![c, -c], ![c, c]]` mimicking a $45^\circ$ rotation when
`2 * c ^ 2 = 1`. -/
def fortyFiveDegM₂ {R : Type*} [Ring R] (c : R) : Matrix (Fin 2) (Fin 2) R :=
  ![![c, -c], ![c, c]]

theorem fortyFiveDegM₂_def {R : Type*} [Ring R] (c : R) :
    fortyFiveDegM₂ c = ![![c, -c], ![c, c]] := by
  rfl

private theorem matrixAction_fortyFiveDegM₂_zero {n : ℕ} {R : Type*} [Ring R] (c : R)
    (d : Fin 2 → Fin n → R) (ℓ : Fin n) :
    matrixAction (fortyFiveDegM₂ c) d 0 ℓ = c * d 0 ℓ - c * d 1 ℓ := by
  rw [matrixAction_apply, Fin.sum_univ_two, fortyFiveDegM₂_def]; dsimp; simp [sub_eq_add_neg]

private theorem matrixAction_fortyFiveDegM₂_one {n : ℕ} {R : Type*} [Ring R] (c : R)
    (d : Fin 2 → Fin n → R) (ℓ : Fin n) :
    matrixAction (fortyFiveDegM₂ c) d 1 ℓ = c * d 0 ℓ + c * d 1 ℓ := by
  rw [matrixAction_apply, Fin.sum_univ_two, fortyFiveDegM₂_def]; dsimp

/-- Determinant of `fortyFiveDegM₂ c` equals `2 * c ^ 2`. -/
theorem det_fortyFiveDegM₂ {R : Type*} [CommRing R] (c : R) :
    (fortyFiveDegM₂ c).det = 2 * c ^ 2 := by
  rw [Matrix.det_fin_two, fortyFiveDegM₂_def]; dsimp; ring

/-- Determinant of `1 - fortyFiveDegM₂ c` equals `1 - 2 * c + 2 * c ^ 2`. -/
theorem det_one_sub_fortyFiveDegM₂ {R : Type*} [CommRing R] (c : R) :
    (1 - fortyFiveDegM₂ c).det = 1 - 2 * c + 2 * c ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.one_apply_ne',
    ne_eq, zero_ne_one, not_false_eq_true]
  rw [fortyFiveDegM₂_def]; dsimp; ring

/-- Over any field `F`, if `2 * c ^ 2 = 1` then `(1, fortyFiveDegM₂ c)` is a full-rank three-point
pattern. -/
theorem isFullRankThreePointPattern_fortyFiveDeg {F : Type*} [Field F] {c : F}
    (hc : 2 * c ^ 2 = 1) :
    IsFullRankThreePointPattern (1 : Matrix (Fin 2) (Fin 2) F) (fortyFiveDegM₂ c) := by
  rw [isFullRankThreePointPattern_iff]
  refine ⟨isUnit_one, (Matrix.isUnit_iff_isUnit_det _).mpr ?_,
    (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
  · rw [det_fortyFiveDegM₂, hc]; exact isUnit_one
  · rw [det_one_sub_fortyFiveDegM₂]
    have hdet : 1 - 2 * c + 2 * c ^ 2 = 2 * (1 - c) := by linear_combination hc
    rw [hdet]
    have h2 : (2 : F) ≠ 0 := fun h0 ↦
      zero_ne_one (by linear_combination hc - c ^ 2 * h0)
    have hc1 : 1 - c ≠ 0 := by
      intro h0
      have hceq : c = 1 := (sub_eq_zero.mp h0).symm
      exact one_ne_zero (by rw [hceq] at hc; linear_combination hc)
    exact (mul_ne_zero h2 hc1).isUnit

/-- When `(2 : F) ≠ 0` and `s ^ 2 = 2`, `c = s / 2` satisfies `2 * c ^ 2 = 1` and yields a
full-rank $45^\circ$ pattern `(1, fortyFiveDegM₂ (s / 2))`. -/
theorem isFullRankThreePointPattern_fortyFiveDeg_of_sq_eq_two {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) {s : F} (hs : s ^ 2 = 2) :
    IsFullRankThreePointPattern (1 : Matrix (Fin 2) (Fin 2) F) (fortyFiveDegM₂ (s / 2)) := by
  refine isFullRankThreePointPattern_fortyFiveDeg ?_
  calc 2 * (s / 2) ^ 2 = s ^ 2 / 2 := by field_simp
    _ = 2 / 2 := by rw [hs]
    _ = 1 := div_self h2

/-- Quadratic norm identity `planeDot (fortyFiveDegM₂ c · d) (fortyFiveDegM₂ c · d) =
(2 * c ^ 2) * planeDot d d`. -/
theorem planeDot_fortyFiveDegM₂_self {n : ℕ} {R : Type*} [CommRing R] (c : R)
    (d : Fin 2 → Fin n → R) :
    planeDot (matrixAction (fortyFiveDegM₂ c) d) (matrixAction (fortyFiveDegM₂ c) d) =
      (2 * c ^ 2) * planeDot d d := by
  simp only [planeDot_apply, dotProduct, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [matrixAction_fortyFiveDegM₂_zero, matrixAction_fortyFiveDegM₂_one]
  ring

/-- Bilinear inner-product identity `planeDot d (fortyFiveDegM₂ c · d) = c * planeDot d d`. -/
theorem planeDot_fortyFiveDegM₂_right {n : ℕ} {R : Type*} [CommRing R] (c : R)
    (d : Fin 2 → Fin n → R) :
    planeDot d (matrixAction (fortyFiveDegM₂ c) d) = c * planeDot d d := by
  simp only [planeDot_apply, dotProduct, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [matrixAction_fortyFiveDegM₂_zero, matrixAction_fortyFiveDegM₂_one]
  ring

/-- When `2 * c ^ 2 = 1` and `d` is non-isotropic (`planeDot d d ≠ 0`), `fortyFiveDegM₂ c`
preserves `planeDot` and produces spread `1 - c ^ 2` with `d`. -/
theorem planeSpread_fortyFiveDeg {n : ℕ} {F : Type*} [Field F] {c : F}
    (hc : 2 * c ^ 2 = 1) {d : Fin 2 → Fin n → F} (hd : planeDot d d ≠ 0) :
    planeDot (matrixAction (fortyFiveDegM₂ c) d) (matrixAction (fortyFiveDegM₂ c) d) =
        planeDot d d ∧
      planeSpread d (matrixAction (fortyFiveDegM₂ c) d) = 1 - c ^ 2 := by
  have hnorm : planeDot (matrixAction (fortyFiveDegM₂ c) d)
      (matrixAction (fortyFiveDegM₂ c) d) = planeDot d d := by
    rw [planeDot_fortyFiveDegM₂_self, hc, one_mul]
  refine ⟨hnorm, ?_⟩
  rw [planeSpread_apply, hnorm, planeDot_fortyFiveDegM₂_right]
  have hdd : planeDot d d * planeDot d d ≠ 0 := mul_ne_zero hd hd
  calc 1 - (c * planeDot d d) ^ 2 / (planeDot d d * planeDot d d)
      = 1 - c ^ 2 * (planeDot d d * planeDot d d) / (planeDot d d * planeDot d d) := by ring
    _ = 1 - c ^ 2 := by rw [mul_div_cancel_right₀ (c ^ 2) hdd]

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem two_mul_five_sq_zmod7 : 2 * (5 : ZMod 7) ^ 2 = 1 := by decide

/-- Over `ZMod 7`, `(1, fortyFiveDegM₂ 5)` is a full-rank three-point pattern. -/
theorem isFullRankThreePointPattern_fortyFiveDeg_f7 :
    IsFullRankThreePointPattern (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) (fortyFiveDegM₂ 5) :=
  isFullRankThreePointPattern_fortyFiveDeg two_mul_five_sq_zmod7

/-- Over `ZMod 7`, for every non-isotropic `d : Fin 2 → Fin n → ZMod 7`, the spread between `d`
and `matrixAction (fortyFiveDegM₂ 5) d` equals `1 - 5 ^ 2`. -/
theorem planeSpread_fortyFiveDeg_f7 {n : ℕ} {d : Fin 2 → Fin n → ZMod 7}
    (hd : planeDot d d ≠ 0) :
    planeSpread d (matrixAction (fortyFiveDegM₂ (5 : ZMod 7)) d) = 1 - (5 : ZMod 7) ^ 2 :=
  (planeSpread_fortyFiveDeg two_mul_five_sq_zmod7 hd).2

/-- Over `ZMod 7` at `n = 1` and `d = ![![2], ![0]]`, both `planeDot d d` and `planeDot v v` equal
`4` (`= 2 ^ 2 ≠ 0`), yet for every pair of square roots `r₁, r₂` of `planeDot d d` and
`planeDot v v` in `ZMod 7`, the square-root-denominator expression
`1 - (planeDot d v) ^ 2 / (r₁ * r₂)` fails to equal `1 - 5 ^ 2`. -/
theorem spread_sqrt_denominator_discrepancy_f7 :
    let d : Fin 2 → Fin 1 → ZMod 7 := ![![2], ![0]]
    let v : Fin 2 → Fin 1 → ZMod 7 := matrixAction (fortyFiveDegM₂ (5 : ZMod 7)) d
    planeDot d d = 4 ∧ planeDot v v = 4 ∧ planeDot d d ≠ 0 ∧
      (∃ r : ZMod 7, r ^ 2 = planeDot d d) ∧
      ∀ r₁ r₂ : ZMod 7, r₁ ^ 2 = planeDot d d → r₂ ^ 2 = planeDot v v →
        1 - (planeDot d v) ^ 2 / (r₁ * r₂) ≠ 1 - (5 : ZMod 7) ^ 2 := by
  dsimp only
  have hd4 : planeDot (![![2], ![0]] : Fin 2 → Fin 1 → ZMod 7) ![![2], ![0]] = 4 := by
    simp only [planeDot_apply, dotProduct, Fin.sum_univ_one]
    decide
  rw [planeDot_fortyFiveDegM₂_self, planeDot_fortyFiveDegM₂_right, hd4,
    two_mul_five_sq_zmod7, one_mul]
  refine ⟨rfl, rfl, by decide, ⟨2, by decide⟩, fun r₁ r₂ hr₁ hr₂ heq ↦ ?_⟩
  have hprod_sq : (r₁ * r₂) ^ 2 = (2 : ZMod 7) := by
    calc (r₁ * r₂) ^ 2 = r₁ ^ 2 * r₂ ^ 2 := by ring
      _ = 4 * 4 := by rw [hr₁, hr₂]
      _ = 2 := by decide
  have hprod_ne : r₁ * r₂ ≠ 0 := by
    intro h0
    rw [h0] at hprod_sq
    exact absurd hprod_sq (by decide)
  have hdiv : ((5 : ZMod 7) * 4) ^ 2 / (r₁ * r₂) = (5 : ZMod 7) ^ 2 := by
    linear_combination -heq
  have hmul : ((5 : ZMod 7) * 4) ^ 2 = (5 : ZMod 7) ^ 2 * (r₁ * r₂) :=
    (div_eq_iff hprod_ne).mp hdiv
  have h4 : (((5 : ZMod 7) * 4) ^ 2) ^ 2 = (5 : ZMod 7) ^ 4 * (r₁ * r₂) ^ 2 := by
    calc (((5 : ZMod 7) * 4) ^ 2) ^ 2 = ((5 : ZMod 7) ^ 2 * (r₁ * r₂)) ^ 2 := by rw [hmul]
      _ = (5 : ZMod 7) ^ 4 * (r₁ * r₂) ^ 2 := by ring
  rw [hprod_sq] at h4
  exact absurd h4 (by decide)

end FortyFiveDeg

/-! ### 4. Equilateral Triangle Configuration -/

section Equilateral

/-- Generating matrix `![![b, -(a * b)], ![a * b, b]]` mimicking a $60^\circ$ rotation when
`a ^ 2 = 3` and `2 * b = 1`. -/
def equilateralM₂ {R : Type*} [Ring R] (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  ![![b, -(a * b)], ![a * b, b]]

theorem equilateralM₂_def {R : Type*} [Ring R] (a b : R) :
    equilateralM₂ a b = ![![b, -(a * b)], ![a * b, b]] := by
  rfl

private theorem matrixAction_equilateralM₂_zero {n : ℕ} {R : Type*} [Ring R] (a b : R)
    (d : Fin 2 → Fin n → R) (ℓ : Fin n) :
    matrixAction (equilateralM₂ a b) d 0 ℓ = b * d 0 ℓ - a * b * d 1 ℓ := by
  rw [matrixAction_apply, Fin.sum_univ_two, equilateralM₂_def]; dsimp; simp [sub_eq_add_neg]

private theorem matrixAction_equilateralM₂_one {n : ℕ} {R : Type*} [Ring R] (a b : R)
    (d : Fin 2 → Fin n → R) (ℓ : Fin n) :
    matrixAction (equilateralM₂ a b) d 1 ℓ = a * b * d 0 ℓ + b * d 1 ℓ := by
  rw [matrixAction_apply, Fin.sum_univ_two, equilateralM₂_def]; dsimp

/-- Concrete evaluation in `ZMod 11` with `a = 6` (`6 ^ 2 = 3`) and `b = 6` (`2 * 6 = 1`), giving
`![![6, 8], ![3, 6]]`. -/
theorem equilateralM₂_f11 :
    equilateralM₂ (6 : ZMod 11) (6 : ZMod 11) = ![![6, 8], ![3, 6]] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- When `a ^ 2 = 3` and `2 * b = 1`, `(equilateralM₂ a b).det = 1`. -/
theorem det_equilateralM₂ {F : Type*} [CommRing F] {a b : F}
    (ha : a ^ 2 = 3) (hb : 2 * b = 1) :
    (equilateralM₂ a b).det = 1 := by
  rw [Matrix.det_fin_two, equilateralM₂_def]; dsimp
  linear_combination b ^ 2 * ha + (2 * b + 1) * hb

/-- When `a ^ 2 = 3` and `2 * b = 1`, `(1 - equilateralM₂ a b).det = 1`. -/
theorem det_one_sub_equilateralM₂ {F : Type*} [CommRing F] {a b : F}
    (ha : a ^ 2 = 3) (hb : 2 * b = 1) :
    (1 - equilateralM₂ a b).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.one_apply_ne',
    ne_eq, zero_ne_one, not_false_eq_true]
  rw [equilateralM₂_def]; dsimp
  linear_combination b ^ 2 * ha + 2 * b * hb

/-- When `a ^ 2 = 3` and `2 * b = 1`, `(1, equilateralM₂ a b)` is a full-rank three-point
pattern. -/
theorem isFullRankThreePointPattern_equilateral {F : Type*} [CommRing F] {a b : F}
    (ha : a ^ 2 = 3) (hb : 2 * b = 1) :
    IsFullRankThreePointPattern (1 : Matrix (Fin 2) (Fin 2) F) (equilateralM₂ a b) := by
  rw [isFullRankThreePointPattern_iff]
  refine ⟨isUnit_one, (Matrix.isUnit_iff_isUnit_det _).mpr ?_,
    (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
  · rw [det_equilateralM₂ ha hb]; exact isUnit_one
  · rw [det_one_sub_equilateralM₂ ha hb]; exact isUnit_one

/-- When `a ^ 2 = 3` and `2 * b = 1`, all three pairwise squared distances among `x`,
`x + matrixAction 1 d`, and `x + matrixAction (equilateralM₂ a b) d` equal `planeDot d d`. -/
theorem equilateral_pattern_planeDistSq {n : ℕ} {F : Type*} [CommRing F] {a b : F}
    (ha : a ^ 2 = 3) (hb : 2 * b = 1) (x d : Fin 2 → Fin n → F) :
    let p₁ := x
    let p₂ := x + matrixAction 1 d
    let p₃ := x + matrixAction (equilateralM₂ a b) d
    planeDistSq p₁ p₂ = planeDot d d ∧
      planeDistSq p₁ p₃ = planeDot d d ∧
      planeDistSq p₂ p₃ = planeDot d d := by
  have hb1 : b ^ 2 * (a ^ 2 + 1) = 1 := by
    linear_combination b ^ 2 * ha + (2 * b + 1) * hb
  have hb2 : a ^ 2 * b ^ 2 + (b - 1) ^ 2 = 1 := by
    linear_combination b ^ 2 * ha + 2 * b * hb
  refine ⟨?_, ?_, ?_⟩
  · simp only [matrixAction_one, planeDistSq_apply, planeDot_apply, dotProduct, Pi.sub_apply,
      Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  · simp only [planeDistSq_apply, planeDot_apply, dotProduct, Pi.sub_apply, Pi.add_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [matrixAction_equilateralM₂_zero, matrixAction_equilateralM₂_one]
    linear_combination (d 0 ℓ ^ 2 + d 1 ℓ ^ 2) * hb1
  · simp only [matrixAction_one, planeDistSq_apply, planeDot_apply, dotProduct, Pi.sub_apply,
      Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [matrixAction_equilateralM₂_zero, matrixAction_equilateralM₂_one]
    linear_combination (d 0 ℓ ^ 2 + d 1 ℓ ^ 2) * hb2

/-- If `a ^ 2 = 3`, `2 * b = 1`, and `A ⊆ (Fin n → F)^2` contains no equilateral triangle, then `A`
avoids the three-point pattern generated by `1` and `equilateralM₂ a b`. -/
theorem avoidsThreePointPattern_equilateral_of_avoidsEquilateral {n : ℕ} {F : Type*} [CommRing F]
    {a b : F} (ha : a ^ 2 = 3) (hb : 2 * b = 1) {A : Finset (Fin 2 → Fin n → F)}
    (hA : AvoidsEquilateralTriangles A) :
    AvoidsThreePointPattern (1 : Matrix (Fin 2) (Fin 2) F) (equilateralM₂ a b) A := by
  rw [avoidsThreePointPattern_iff]
  rw [avoidsEquilateralTriangles_iff] at hA
  intro v₁ hv₁ v₂ hv₂ v₃ hv₃ hpat
  rcases (isThreePointPattern_iff _ _ _ _ _).mp hpat with ⟨hdist, x, d, rfl, rfl, rfl⟩
  rcases equilateral_pattern_planeDistSq ha hb v₁ d with ⟨hd12, hd13, hd23⟩
  exact hA v₁ hv₁ (v₁ + matrixAction 1 d) hv₂ (v₁ + matrixAction (equilateralM₂ a b) d) hv₃
    ((isEquilateralTriangle_iff _ _ _).mpr ⟨hdist, hd12.trans hd13.symm, hd13.trans hd23.symm⟩)

/-- Over any field of characteristic not `2` in which `3` is a square, every subset avoiding
equilateral triangles avoids a full-rank three-point pattern `(1, equilateralM₂ a 2⁻¹)`. -/
theorem exists_fullRank_avoidsThreePointPattern_of_avoidsEquilateral {n : ℕ} {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : IsSquare (3 : F)) {A : Finset (Fin 2 → Fin n → F)}
    (hA : AvoidsEquilateralTriangles A) :
    ∃ M₂ : Matrix (Fin 2) (Fin 2) F,
      IsFullRankThreePointPattern 1 M₂ ∧ AvoidsThreePointPattern 1 M₂ A := by
  rcases h3 with ⟨a, ha⟩
  have ha' : a ^ 2 = 3 := by rw [sq, ← ha]
  have hb' : 2 * (2 : F)⁻¹ = 1 := mul_inv_cancel₀ h2
  exact ⟨equilateralM₂ a 2⁻¹, isFullRankThreePointPattern_equilateral ha' hb',
    avoidsThreePointPattern_equilateral_of_avoidsEquilateral ha' hb' hA⟩

end Equilateral

/-! ### 5. Intended-Domain Non-Vacuity Constructions -/

section NonVacuity

/-- The horizontal `n`-dimensional subspace `{![x, 0] | x : Fin n → F}` inside `(Fin n → F)^2`, of
cardinality `|F| ^ n`. -/
def xAxisFinset (n : ℕ) (F : Type*) [Fintype F] [Zero F] : Finset (Fin 2 → Fin n → F) :=
  Finset.univ.map ⟨fun x : Fin n → F ↦ ![x, 0], fun _ _ h ↦ congrFun h 0⟩

theorem xAxisFinset_def (n : ℕ) (F : Type*) [Fintype F] [Zero F] :
    xAxisFinset n F =
      Finset.univ.map ⟨fun x : Fin n → F ↦ ![x, 0], fun _ _ h ↦ congrFun h 0⟩ := by
  rfl

/-- `xAxisFinset n F` has cardinality `(Fintype.card F) ^ n`. -/
@[simp]
theorem card_xAxisFinset (n : ℕ) (F : Type*) [Fintype F] [Zero F] :
    (xAxisFinset n F).card = (Fintype.card F) ^ n := by
  simp [xAxisFinset_def]

/-- A point `p : Fin 2 → Fin n → F` belongs to `xAxisFinset n F` iff its second block `p 1` is
zero. -/
@[simp]
theorem mem_xAxisFinset_iff {n : ℕ} {F : Type*} [Fintype F] [Zero F]
    {p : Fin 2 → Fin n → F} :
    p ∈ xAxisFinset n F ↔ p 1 = 0 := by
  rw [xAxisFinset_def, Finset.mem_map]
  constructor
  · rintro ⟨x, _, rfl⟩
    rfl
  · intro hp
    refine ⟨p 0, Finset.mem_univ _, ?_⟩
    change ![p 0, 0] = p
    ext i ℓ
    fin_cases i
    · rfl
    · simp [hp]

/-- For every `n : ℕ` and finite commutative ring `F`, `xAxisFinset n F` avoids right-angled
isosceles triples. -/
theorem avoidsRightIsosceles_xAxisFinset (n : ℕ) (F : Type*) [CommRing F] [Fintype F] :
    AvoidsRightIsosceles (xAxisFinset n F) := by
  rw [avoidsRightIsosceles_iff]
  intro p₁ hp₁ p₂ hp₂ p₃ hp₃ htrip
  rw [mem_xAxisFinset_iff] at hp₁ hp₂ hp₃
  rcases (isRightIsoscelesTriple_iff _ _ _).mp htrip with
    ⟨⟨hne12, _, _⟩, a, b, u, v, rfl, rfl, rfl⟩
  have hb : b = 0 := hp₁
  have hv : v = 0 := by simpa [hb] using hp₂
  have hu : u = 0 := by simpa [hb] using hp₃
  exact hne12 (by simp [hb, hu, hv])

/-- At `n = 1`, over any finite field `F` with `(3 : F) ≠ 0`, `xAxisFinset 1 F` (of size `|F|`)
contains no equilateral triangle. -/
theorem avoidsEquilateralTriangles_xAxisFinset_one (F : Type*) [Field F] [Fintype F]
    (h3 : (3 : F) ≠ 0) :
    AvoidsEquilateralTriangles (xAxisFinset 1 F) := by
  rw [avoidsEquilateralTriangles_iff]
  intro p₁ hp₁ p₂ hp₂ p₃ hp₃ htri
  rw [mem_xAxisFinset_iff] at hp₁ hp₂ hp₃
  rcases (isEquilateralTriangle_iff _ _ _).mp htri with ⟨⟨hne12, hne13, hne23⟩, hd12_13, hd13_23⟩
  let x₁ : F := p₁ 0 0
  let x₂ : F := p₂ 0 0
  let x₃ : F := p₃ 0 0
  have hx_ne : ∀ {q₁ q₂ : Fin 2 → Fin 1 → F}, q₁ 1 = 0 → q₂ 1 = 0 → q₁ ≠ q₂ →
      q₁ 0 0 ≠ q₂ 0 0 := by
    intro q₁ q₂ hq₁ hq₂ hne h00
    refine hne ?_
    ext i ℓ
    fin_cases ℓ
    fin_cases i
    · exact h00
    · simp [hq₁, hq₂]
  have hx12 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr (hx_ne hp₁ hp₂ hne12)
  have hx13 : x₁ - x₃ ≠ 0 := sub_ne_zero.mpr (hx_ne hp₁ hp₃ hne13)
  have hx23 : x₂ - x₃ ≠ 0 := sub_ne_zero.mpr (hx_ne hp₂ hp₃ hne23)
  have hdist : ∀ {q₁ q₂ : Fin 2 → Fin 1 → F}, q₁ 1 = 0 → q₂ 1 = 0 →
      planeDistSq q₁ q₂ = (q₁ 0 0 - q₂ 0 0) ^ 2 := by
    intro q₁ q₂ hq₁ hq₂
    simp [planeDistSq_apply, dotProduct, hq₁, hq₂, sq]
  have hsq1 : (x₁ - x₂) ^ 2 = (x₁ - x₃) ^ 2 := by
    have h := hd12_13
    rw [hdist hp₁ hp₂, hdist hp₁ hp₃] at h
    exact h
  have hsq2 : (x₁ - x₂) ^ 2 = (x₂ - x₃) ^ 2 := by
    have h := hd12_13.trans hd13_23
    rw [hdist hp₁ hp₂, hdist hp₂ hp₃] at h
    exact h
  have hlin1 : 2 * x₁ - x₂ - x₃ = 0 := by
    have hmul : (x₂ - x₃) * (2 * x₁ - x₂ - x₃) = 0 := by
      linear_combination -hsq1
    exact (mul_eq_zero.mp hmul).resolve_left hx23
  have hlin2 : 2 * x₂ - x₁ - x₃ = 0 := by
    have hmul : (x₁ - x₃) * (2 * x₂ - x₁ - x₃) = 0 := by
      linear_combination -hsq2
    exact (mul_eq_zero.mp hmul).resolve_left hx13
  have h3x : 3 * (x₁ - x₂) = 0 := by
    linear_combination hlin1 - hlin2
  exact mul_ne_zero h3 hx12 h3x

local instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Over `ZMod 11`, `xAxisFinset 1 (ZMod 11)` has size `11`, `ZMod 11` has odd cardinality,
`(3 : ZMod 11) ≠ 0` is a square (`6 ^ 2 = 3`), and `xAxisFinset 1 (ZMod 11)` avoids equilateral
triangles. -/
theorem joint_equilateral_nonvacuity_f11 :
    (xAxisFinset 1 (ZMod 11)).card = 11 ∧
      Odd (Fintype.card (ZMod 11)) ∧
      (3 : ZMod 11) ≠ 0 ∧
      IsSquare (3 : ZMod 11) ∧
      AvoidsEquilateralTriangles (xAxisFinset 1 (ZMod 11)) := by
  refine ⟨by simp, ⟨5, by simp⟩, by decide, ⟨6, by decide⟩,
    avoidsEquilateralTriangles_xAxisFinset_one (ZMod 11) (by decide)⟩

end NonVacuity

end Papers.arxiv_2208_14266
