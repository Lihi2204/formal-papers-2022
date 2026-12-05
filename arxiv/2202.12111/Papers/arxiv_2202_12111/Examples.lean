module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paskal Piperkov, Iliya Bouyukliev, Stefka
   Bouyuklieva, "An Algorithm for Computing the Covering Radius of a Linear Code Based on
   Vilenkin-Chrestenson Transform", arXiv:2202.12111 (v1), https://arxiv.org/abs/2202.12111.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Papers.arxiv_2202_12111.CompositeCovering
public import Papers.arxiv_2202_12111.Preliminaries
public import Papers.arxiv_2202_12111.PrimeCovering
public import Papers.arxiv_2202_12111.SimplexAndReduced
public import Papers.arxiv_2202_12111.VilenkinTransform

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Worked Examples and Composite-Field Non-Vacuity Checks

Formalizes the concrete worked examples and composite-field non-vacuity checks of Piperkov,
Bouyukliev, and Bouyuklieva (`arXiv:2202.12111v1`) under standard Lean axioms:

1. **Example 1 (Section 4.2, lines 467--526)**: the ternary nonzero-scalar-invariant function
   `example1Fun` on `Fin 2 → ZMod 3`, its 9-component Vilenkin-Chrestenson transform truth table
   for any primitive cube root of unity `ξ`, the columns of
   `simplexGenMatrix (zmodFinEquiv 3).symm 2`, the support-indicator Gram matrix `N(M_2)`, and the
   `5 × 5` reduced block matrix transformation.
2. **Example 2 and Table 1 (`PBB:example`, lines 528--565)**: the ternary `[6, 3]` linear code
   checked by `example2H`, its row independence, dimension, full length, all 14 rows and columns
   of Table 1 (`h_H`, `ĥ`, `ĥ^2`, `widehat{ĥ^2}`, `ĥ^3`, `widehat{ĥ^3}`) for any primitive cube
   root of unity `ξ`, its covering radius `ρ(C) = 3`, and its coset-leader weight distribution
   `(1, 6, 12, 8)`.
3. **Composite-field non-vacuity checks (Section 5)**: the `[3, 1]` parity-check code
   `compositeCheckCode F` of full length with `s = 2` and covering radius `2` whenever `2 < |F|`,
   specialized to `GaloisField 2 2` (characteristic `2`, `ζ = -1`) and `GaloisField 3 2`
   (characteristic `3`, `ζ = exp(2πi/3)`).

## Main declarations

* `Papers.arxiv_2202_12111.example1FunInt`, `Papers.arxiv_2202_12111.example1Fun`,
  `Papers.arxiv_2202_12111.example1FunInt_smul_invariant`,
  `Papers.arxiv_2202_12111.example1_truthTable_vilenkinTransform`,
  `Papers.arxiv_2202_12111.example1_simplexGenMatrix`,
  `Papers.arxiv_2202_12111.example1_supportIndicator_gram`,
  `Papers.arxiv_2202_12111.example1_reducedBlockMatrix`,
  `Papers.arxiv_2202_12111.example1_reducedBlockMatrix_mulVec`.
* `Papers.arxiv_2202_12111.example2H`, `Papers.arxiv_2202_12111.example2Code`,
  `Papers.arxiv_2202_12111.example2H_isParityCheckMatrix`,
  `Papers.arxiv_2202_12111.example2H_linearIndependent_row`,
  `Papers.arxiv_2202_12111.example2Code_finrank`,
  `Papers.arxiv_2202_12111.example2Code_isFullLength`,
  `Papers.arxiv_2202_12111.example2_table1_charFun`,
  `Papers.arxiv_2202_12111.example2_table1_hat`,
  `Papers.arxiv_2202_12111.example2_table1_hat_sq`,
  `Papers.arxiv_2202_12111.example2_table1_doubleHat_sq`,
  `Papers.arxiv_2202_12111.example2_table1_hat_cube`,
  `Papers.arxiv_2202_12111.example2_table1_doubleHat_cube`,
  `Papers.arxiv_2202_12111.example2Code_coveringRadius`,
  `Papers.arxiv_2202_12111.example2Code_cosetWeight_counts`.
* `Papers.arxiv_2202_12111.compositeCheckH`, `Papers.arxiv_2202_12111.compositeCheckCode`,
  `Papers.arxiv_2202_12111.compositeCheckH_linearIndependent_row`,
  `Papers.arxiv_2202_12111.compositeCheckCode_finrank`,
  `Papers.arxiv_2202_12111.compositeCheckCode_isFullLength`,
  `Papers.arxiv_2202_12111.compositeCheckCode_coveringRadius`,
  `Papers.arxiv_2202_12111.compositeCheckCode_coveringRadius_gf4`,
  `Papers.arxiv_2202_12111.compositeCheckCode_coveringRadius_gf9`.

## Source correspondence

* `main.tex`, Section 4.2:
  * Example 1 (lines 467--526): `example1FunInt`, `example1Fun`, `example1FunInt_smul_invariant`,
    `example1_truthTable_vilenkinTransform`, `example1_simplexGenMatrix`,
    `example1_supportIndicator_gram`, `example1_reducedBlockMatrix`,
    `example1_reducedBlockMatrix_mulVec`.
  * Example 2 and Table 1 (`PBB:example`, lines 528--565): `example2H`, `example2Code`,
    `example2H_isParityCheckMatrix`, `example2H_linearIndependent_row`, `example2Code_finrank`,
    `example2Code_isFullLength`, `example2_table1_charFun`, `example2_table1_hat`,
    `example2_table1_hat_sq`, `example2_table1_doubleHat_sq`, `example2_table1_hat_cube`,
    `example2_table1_doubleHat_cube`, `example2Code_coveringRadius`,
    `example2Code_cosetWeight_counts`.
* `main.tex`, Section 5 (lines 568--706): non-vacuity checks
  `compositeCheckH`, `compositeCheckCode`, `compositeCheckCode_coveringRadius`,
  `compositeCheckCode_coveringRadius_gf4`, `compositeCheckCode_coveringRadius_gf9`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_12111

open Finset Matrix TauCeti

/-! ### 1. Standard Field Enumeration on `ZMod 3` -/

section EnumThree

/-- The canonical enumeration `Fin 3 ≃ ZMod 3` sending `i ↦ (i : ZMod 3)`. -/
def enumThree : Fin 3 ≃ ZMod 3 :=
  (zmodFinEquiv 3).symm

/-- Definitional expansion of `enumThree`. -/
theorem enumThree_def : enumThree = (zmodFinEquiv 3).symm := by rfl

/-- `enumThree` maps `0` to `0`. -/
@[simp]
theorem enumThree_zero : enumThree 0 = 0 := by
  rw [enumThree_def, zmodFinEquiv_symm_apply]
  rfl

/-- `enumThree` maps `1` to `1`. -/
@[simp]
theorem enumThree_one : enumThree 1 = 1 := by
  rw [enumThree_def, zmodFinEquiv_symm_apply]
  rfl

/-- `enumThree` maps `2` to `2`. -/
@[simp]
theorem enumThree_two : enumThree 2 = 2 := by
  rw [enumThree_def, zmodFinEquiv_symm_apply]
  rfl

/-- `enumThree` agrees pointwise with `(ZMod.finEquiv 3).toEquiv`. -/
theorem enumThree_eq_zmod_finEquiv : enumThree = (ZMod.finEquiv 3).toEquiv := by
  refine Equiv.ext fun i ↦ ?_
  fin_cases i
  · exact enumThree_zero.trans (map_zero (ZMod.finEquiv 3)).symm
  · exact enumThree_one.trans (map_one (ZMod.finEquiv 3)).symm
  · exact enumThree_two.trans rfl

private lemma zmod3_ne :
    (1 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 ∧ (1 : ZMod 3) ≠ 2 ∧ (2 : ZMod 3) ≠ 1 := by
  decide

end EnumThree

/-! ### 2. Ternary Nonzero-Scalar-Invariant Function and Reduced Matrix -/

section ExampleOne

/-- Integer-valued ternary function on `Fin 2 → ZMod 3` mapping `00 ↦ a`, `01, 02 ↦ b`,
`10, 20 ↦ c`, `11, 22 ↦ d`, `12, 21 ↦ e`. -/
def example1FunInt (a b c d e : ℤ) (x : Fin 2 → ZMod 3) : ℤ :=
  if x 0 = 0 then
    if x 1 = 0 then a else b
  else if x 1 = 0 then c
  else if x 0 = x 1 then d
  else e

/-- Definitional expansion of `example1FunInt`. -/
theorem example1FunInt_def (a b c d e : ℤ) (x : Fin 2 → ZMod 3) :
    example1FunInt a b c d e x =
      if x 0 = 0 then
        if x 1 = 0 then a else b
      else if x 1 = 0 then c
      else if x 0 = x 1 then d
      else e := by rfl

/-- Complex-valued lift of `example1FunInt`. -/
def example1Fun (a b c d e : ℤ) (x : Fin 2 → ZMod 3) : ℂ :=
  (example1FunInt a b c d e x : ℂ)

/-- Definitional expansion of `example1Fun`. -/
theorem example1Fun_def (a b c d e : ℤ) (x : Fin 2 → ZMod 3) :
    example1Fun a b c d e x = (example1FunInt a b c d e x : ℂ) := by rfl

/-- Pointwise values of `example1FunInt` on all nine vectors of `Fin 2 → ZMod 3`. -/
@[simp]
theorem example1FunInt_values (a b c d e : ℤ) :
    example1FunInt a b c d e ![0, 0] = a ∧
      example1FunInt a b c d e ![0, 1] = b ∧
      example1FunInt a b c d e ![0, 2] = b ∧
      example1FunInt a b c d e ![1, 0] = c ∧
      example1FunInt a b c d e ![1, 1] = d ∧
      example1FunInt a b c d e ![1, 2] = e ∧
      example1FunInt a b c d e ![2, 0] = c ∧
      example1FunInt a b c d e ![2, 1] = e ∧
      example1FunInt a b c d e ![2, 2] = d := by
  simp [example1FunInt_def, zmod3_ne]

/-- `example1FunInt` is invariant under nonzero scalar multiplication in `ZMod 3`. -/
theorem example1FunInt_smul_invariant (a b c d e : ℤ)
    (u : ZMod 3) (x : Fin 2 → ZMod 3) (hu : u ≠ 0) :
    example1FunInt a b c d e (u • x) = example1FunInt a b c d e x := by
  have hz : ∀ t : ZMod 3, u * t = 0 ↔ t = 0 := fun t ↦ by simp [mul_eq_zero, hu]
  have heq : u * x 0 = u * x 1 ↔ x 0 = x 1 := mul_right_inj' hu
  simp [example1FunInt_def, hz, heq]

/-- `example1Fun` is invariant under nonzero scalar multiplication in `ZMod 3`. -/
theorem example1Fun_smul_invariant (a b c d e : ℤ)
    (u : ZMod 3) (x : Fin 2 → ZMod 3) (hu : u ≠ 0) :
    example1Fun a b c d e (u • x) = example1Fun a b c d e x := by
  rw [example1Fun_def, example1Fun_def, example1FunInt_smul_invariant a b c d e u x hu]

private lemma lexIndex_two_symm_eq (i : Fin 9) :
    (lexIndex (q := 3) 2).symm i =
      (![![0, 0], ![0, 1], ![0, 2], ![1, 0], ![1, 1],
        ![1, 2], ![2, 0], ![2, 1], ![2, 2]] : Fin 9 → Fin 2 → ZMod 3) i := by
  have h : ∀ u v : ZMod 3,
      lexIndex (q := 3) 2 ![u, v] =
        Fin.cast (by decide : 3 * 3 = 3 ^ 2)
          ⟨v.val + 3 * u.val, by
            have hv := ZMod.val_lt v
            have hu := ZMod.val_lt u
            change v.val + 3 * u.val < 9
            omega⟩ := by
    intro u v
    have hcons1 : ![v] = Fin.cons v Fin.elim0 := by
      ext k; fin_cases k; rfl
    have h1 : lexIndex (q := 3) 1 ![v] =
        ⟨v.val, by change v.val < 3; exact ZMod.val_lt v⟩ := by
      rw [hcons1, lexIndex_cons, lexIndex_zero]
      ext
      change (0 : ℕ) + 1 * (zmodFinEquiv 3 v).val = v.val
      simp [zmodFinEquiv_val]
    have hcons2 : ![u, v] = Fin.cons u ![v] := by
      ext k; fin_cases k <;> rfl
    rw [hcons2, lexIndex_cons, h1]
    ext
    change v.val + 3 * (zmodFinEquiv 3 u).val = v.val + 3 * u.val
    simp [zmodFinEquiv_val]
  have h' : ∀ (k : Fin 9) (u v : ZMod 3),
      (Fin.cast (by decide : 3 * 3 = 3 ^ 2) ⟨v.val + 3 * u.val, by
        have hv := ZMod.val_lt v
        have hu := ZMod.val_lt u
        change v.val + 3 * u.val < 9
        omega⟩ : Fin 9) = k →
      (lexIndex (q := 3) 2).symm k = ![u, v] := fun k u v hk ↦ by
    rw [← hk, ← h u v, Equiv.symm_apply_apply]
  fin_cases i <;> dsimp only
  · exact h' _ 0 0 (by ext; decide)
  · exact h' _ 0 1 (by ext; decide)
  · exact h' _ 0 2 (by ext; decide)
  · exact h' _ 1 0 (by ext; decide)
  · exact h' _ 1 1 (by ext; decide)
  · exact h' _ 1 2 (by ext; decide)
  · exact h' _ 2 0 (by ext; decide)
  · exact h' _ 2 1 (by ext; decide)
  · exact h' _ 2 2 (by ext; decide)

private lemma lexIndex_two_symm_eq_0 :
    (lexIndex (q := 3) 2).symm 0 = ![0, 0] := lexIndex_two_symm_eq 0
private lemma lexIndex_two_symm_eq_1 :
    (lexIndex (q := 3) 2).symm 1 = ![0, 1] := lexIndex_two_symm_eq 1
private lemma lexIndex_two_symm_eq_2 :
    (lexIndex (q := 3) 2).symm 2 = ![0, 2] := lexIndex_two_symm_eq 2
private lemma lexIndex_two_symm_eq_3 :
    (lexIndex (q := 3) 2).symm 3 = ![1, 0] := lexIndex_two_symm_eq 3
private lemma lexIndex_two_symm_eq_4 :
    (lexIndex (q := 3) 2).symm 4 = ![1, 1] := lexIndex_two_symm_eq 4
private lemma lexIndex_two_symm_eq_5 :
    (lexIndex (q := 3) 2).symm 5 = ![1, 2] := lexIndex_two_symm_eq 5
private lemma lexIndex_two_symm_eq_6 :
    (lexIndex (q := 3) 2).symm 6 = ![2, 0] := lexIndex_two_symm_eq 6
private lemma lexIndex_two_symm_eq_7 :
    (lexIndex (q := 3) 2).symm 7 = ![2, 1] := lexIndex_two_symm_eq 7
private lemma lexIndex_two_symm_eq_8 :
    (lexIndex (q := 3) 2).symm 8 = ![2, 2] := lexIndex_two_symm_eq 8

private lemma sum_zmodThree {M : Type*} [AddCommMonoid M] (g : ZMod 3 → M) :
    ∑ i : ZMod 3, g i = g (0 : ZMod 3) + g (1 : ZMod 3) + g (2 : ZMod 3) := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

private lemma sum_finTwo_zmodThree {M : Type*} [AddCommMonoid M]
    (f : (Fin 2 → ZMod 3) → M) :
    ∑ x : Fin 2 → ZMod 3, f x =
      f ![0, 0] + f ![0, 1] + f ![0, 2] +
      f ![1, 0] + f ![1, 1] + f ![1, 2] +
      f ![2, 0] + f ![2, 1] + f ![2, 2] := by
  let e : (Fin 2 → ZMod 3) ≃ ZMod 3 × ZMod 3 :=
    (Fin.consEquiv fun _ : Fin 2 ↦ ZMod 3).symm.trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) (ZMod 3)))
  have he : ∀ x : Fin 2 → ZMod 3, f x = f ![((e x).1), ((e x).2)] := fun x ↦ by
    congr 1; ext k; fin_cases k <;> rfl
  rw [Fintype.sum_equiv e f (fun p : ZMod 3 × ZMod 3 ↦ f ![p.1, p.2]) he,
    Fintype.sum_prod_type]
  simp_rw [sum_zmodThree]
  abel

private lemma example1_eval_at (ξ : ℂ) (a b c d e : ℤ) (u v : ZMod 3) :
    vilenkinTransform ξ 3 (example1Fun a b c d e) ![u, v] =
      (a : ℂ) + b * (ξ ^ v.val + ξ ^ (v.val * 2)) + c * (ξ ^ u.val + ξ ^ (u.val * 2)) +
        d * (ξ ^ (u.val + v.val) + ξ ^ (u.val * 2 + v.val * 2)) +
        e * (ξ ^ (u.val + v.val * 2) + ξ ^ (u.val * 2 + v.val)) := by
  have hvals := example1FunInt_values a b c d e
  have hv0 : (0 : ZMod 3).val = 0 := by decide
  have hv1 : (1 : ZMod 3).val = 1 := by decide
  have hv2 : (2 : ZMod 3).val = 2 := by decide
  rw [vilenkinTransform_def, sum_finTwo_zmodThree]
  simp only [example1Fun_def, hvals, vilenkinKernel_def, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, hv0, hv1, hv2, mul_zero, add_zero, zero_add,
    mul_one, pow_zero]
  ring

/-- Exact 9-component lexicographical Vilenkin-Chrestenson transform truth table of `example1Fun`
for any primitive cube root of unity `ξ`. -/
theorem example1_truthTable_vilenkinTransform {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (a b c d e : ℤ) :
    truthTable (vilenkinTransform ξ 3 (example1Fun a b c d e)) =
      ![(a : ℂ) + 2 * b + 2 * c + 2 * d + 2 * e,
        (a : ℂ) - b + 2 * c - d - e,
        (a : ℂ) - b + 2 * c - d - e,
        (a : ℂ) + 2 * b - c - d - e,
        (a : ℂ) - b - c - d + 2 * e,
        (a : ℂ) - b - c + 2 * d - e,
        (a : ℂ) + 2 * b - c - d - e,
        (a : ℂ) - b - c + 2 * d - e,
        (a : ℂ) - b - c - d + 2 * e] := by
  have hsum0 : 1 + ξ + ξ ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using hξ.geom_sum_eq_zero (by decide : 1 < 3)
  have hsq : ξ ^ 2 = -1 - ξ := by linear_combination hsum0
  have hpow3 : ξ ^ 3 = 1 := hξ.pow_eq_one
  have hpow4 : ξ ^ 4 = ξ := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, hpow3, one_mul]
  have hpow5 : ξ ^ 5 = ξ ^ 2 := by rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, hpow3, one_mul]
  have hpow6 : ξ ^ 6 = 1 := by rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hpow3, one_pow]
  have hpow8 : ξ ^ 8 = ξ ^ 2 := by
    rw [show (8 : ℕ) = 3 * 2 + 2 by rfl, pow_add, pow_mul, hpow3, one_pow, one_mul]
  have hv0 : (0 : ZMod 3).val = 0 := by decide
  have hv1 : (1 : ZMod 3).val = 1 := by decide
  have hv2 : (2 : ZMod 3).val = 2 := by decide
  let v : Fin 9 → ℂ :=
    ![(a : ℂ) + 2 * b + 2 * c + 2 * d + 2 * e,
      (a : ℂ) - b + 2 * c - d - e, (a : ℂ) - b + 2 * c - d - e,
      (a : ℂ) + 2 * b - c - d - e, (a : ℂ) - b - c - d + 2 * e,
      (a : ℂ) - b - c + 2 * d - e, (a : ℂ) + 2 * b - c - d - e,
      (a : ℂ) - b - c + 2 * d - e, (a : ℂ) - b - c - d + 2 * e]
  change truthTable (vilenkinTransform ξ 3 (example1Fun a b c d e)) = v
  ext i
  fin_cases i <;> dsimp only <;> rw [truthTable_def]
  · rw [show (⟨0, by decide⟩ : Fin 9) = 0 from rfl, lexIndex_two_symm_eq_0, example1_eval_at,
      show v 0 = (a : ℂ) + 2 * b + 2 * c + 2 * d + 2 * e from rfl]
    simp only [hv0]; norm_num; ring
  · rw [show (⟨1, by decide⟩ : Fin 9) = 1 from rfl, lexIndex_two_symm_eq_1, example1_eval_at,
      show v 1 = (a : ℂ) - b + 2 * c - d - e from rfl]
    simp only [hv0, hv1]; norm_num; rw [hsq]; ring
  · rw [show (⟨2, by decide⟩ : Fin 9) = 2 from rfl, lexIndex_two_symm_eq_2, example1_eval_at,
      show v 2 = (a : ℂ) - b + 2 * c - d - e from rfl]
    simp only [hv0, hv2]; norm_num; rw [hpow4, hsq]; ring
  · rw [show (⟨3, by decide⟩ : Fin 9) = 3 from rfl, lexIndex_two_symm_eq_3, example1_eval_at,
      show v 3 = (a : ℂ) + 2 * b - c - d - e from rfl]
    simp only [hv0, hv1]; norm_num; rw [hsq]; ring
  · rw [show (⟨4, by decide⟩ : Fin 9) = 4 from rfl, lexIndex_two_symm_eq_4, example1_eval_at,
      show v 4 = (a : ℂ) - b - c - d + 2 * e from rfl]
    simp only [hv1]; norm_num; rw [hpow3, hpow4, hsq]; ring
  · rw [show (⟨5, by decide⟩ : Fin 9) = 5 from rfl, lexIndex_two_symm_eq_5, example1_eval_at,
      show v 5 = (a : ℂ) - b - c + 2 * d - e from rfl]
    simp only [hv1, hv2]; norm_num; rw [hpow3, hpow4, hpow5, hpow6, hsq]; ring
  · rw [show (⟨6, by decide⟩ : Fin 9) = 6 from rfl, lexIndex_two_symm_eq_6, example1_eval_at,
      show v 6 = (a : ℂ) + 2 * b - c - d - e from rfl]
    simp only [hv0, hv2]; norm_num; rw [hpow4, hsq]; ring
  · rw [show (⟨7, by decide⟩ : Fin 9) = 7 from rfl, lexIndex_two_symm_eq_7, example1_eval_at,
      show v 7 = (a : ℂ) - b - c + 2 * d - e from rfl]
    simp only [hv1, hv2]; norm_num; rw [hpow3, hpow4, hpow5, hpow6, hsq]; ring
  · rw [show (⟨8, by decide⟩ : Fin 9) = 8 from rfl, lexIndex_two_symm_eq_8, example1_eval_at,
      show v 8 = (a : ℂ) - b - c - d + 2 * e from rfl]
    simp only [hv2]; norm_num; rw [hpow4, hpow6, hpow8, hsq]; ring

/-- Matrix-vector truth-table verification `V_2 · TT(h)` matching
`example1_truthTable_vilenkinTransform`. -/
theorem example1_vilenkinMatrixRec_mulVec_truthTable {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (a b c d e : ℤ) :
    vilenkinMatrixRec ξ 3 2 *ᵥ truthTable (example1Fun a b c d e) =
      ![(a : ℂ) + 2 * b + 2 * c + 2 * d + 2 * e,
        (a : ℂ) - b + 2 * c - d - e,
        (a : ℂ) - b + 2 * c - d - e,
        (a : ℂ) + 2 * b - c - d - e,
        (a : ℂ) - b - c - d + 2 * e,
        (a : ℂ) - b - c + 2 * d - e,
        (a : ℂ) + 2 * b - c - d - e,
        (a : ℂ) - b - c + 2 * d - e,
        (a : ℂ) - b - c - d + 2 * e] := by
  rw [← truthTable_vilenkinTransform, example1_truthTable_vilenkinTransform hξ]

/-- Length `θ(3, 2) = 4`. -/
theorem example1_qarySimplexLength : TauCeti.qarySimplexLength 3 2 = 4 := by
  rw [TauCeti.qarySimplexLength_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  norm_num

/-- The 4 columns of `simplexGenMatrix enumThree 2` are `![0, 1], ![1, 1], ![2, 1], ![1, 0]`. -/
theorem example1_simplexGenMatrix :
    (fun j : Fin 4 ↦
      (simplexGenMatrix enumThree 2).col (Fin.cast example1_qarySimplexLength.symm j)) =
      ![![(0 : ZMod 3), 1], ![1, 1], ![2, 1], ![1, 0]] := by
  have hcol1 : (simplexGenMatrix enumThree 1).col ⟨0, qarySimplexLength_pos (by decide)⟩ =
      ![(1 : ZMod 3)] := by
    ext i; fin_cases i; simp [Matrix.col_apply, simplexGenMatrix_one_apply]
  have hcast : ∀ (u : Fin 3) {j : Fin 4}, j.1 = u.1 →
      (simplexGenMatrix enumThree 2).col (Fin.cast example1_qarySimplexLength.symm j) =
        Fin.cons (enumThree u) ![1] := fun u j hj ↦ by
    have hq : Fin.cast example1_qarySimplexLength.symm j =
        Fin.cast (qarySimplexLength_succ_comm 3 0).symm
          (Fin.castSucc (finProdFinEquiv
            (u, ⟨0, qarySimplexLength_pos (by decide)⟩))) := by
      ext; simp [TauCeti.qarySimplexLength_one, hj]
    rw [hq, simplexGenMatrix_col_castSucc, hcol1]
  ext j r
  fin_cases j <;> dsimp only
  · rw [hcast 0 rfl, enumThree_zero]; fin_cases r <;> rfl
  · rw [hcast 1 rfl, enumThree_one]; fin_cases r <;> rfl
  · rw [hcast 2 rfl, enumThree_two]; fin_cases r <;> rfl
  · have h3 : Fin.cast example1_qarySimplexLength.symm ⟨3, by decide⟩ =
        Fin.cast (qarySimplexLength_succ_comm 3 0).symm
          (Fin.last (3 * TauCeti.qarySimplexLength 3 1)) := by
      ext; simp [TauCeti.qarySimplexLength_one]
    rw [h3, simplexGenMatrix_col_last]
    fin_cases r <;> rfl

/-- Explicit entries of the `4 × 4` support-indicator matrix `N(M_2)`. -/
def example1SupportFun (i j : Fin 4) : ℤ :=
  match i with
  | 0 => ![1, 1, 1, 0] j | 1 => ![1, 1, 0, 1] j
  | 2 => ![1, 0, 1, 1] j | 3 => ![0, 1, 1, 1] j

/-- The `4 × 4` support-indicator matrix `N(M_2)` for `q = 3, s = 2`. -/
theorem example1_supportIndicator_gram :
    Matrix.reindex (finCongr example1_qarySimplexLength)
        (finCongr example1_qarySimplexLength)
        (supportIndicator (simplexGramMatrix enumThree 2)) =
      Matrix.of example1SupportFun := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
    supportIndicator_apply, simplexGramMatrix_apply, Matrix.of_apply]
  have hci := congrFun example1_simplexGenMatrix i
  have hcj := congrFun example1_simplexGenMatrix j
  rw [hci, hcj]
  fin_cases i <;> fin_cases j <;> decide

/-- Index equivalence identifying `Fin 1 ⊕ Fin θ(3, 2)` with `Fin 5`. -/
def example1BlockEquiv :
    Fin 1 ⊕ Fin (TauCeti.qarySimplexLength 3 2) ≃ Fin 5 :=
  (Equiv.sumCongr (Equiv.refl (Fin 1)) (finCongr example1_qarySimplexLength)).trans
    finSumFinEquiv

private lemma example1BlockEquiv_symm_zero :
    example1BlockEquiv.symm 0 = Sum.inl 0 := by
  apply example1BlockEquiv.injective; rw [Equiv.apply_symm_apply]; rfl

private lemma example1BlockEquiv_symm_succ (j : Fin 4) :
    example1BlockEquiv.symm j.succ = Sum.inr (Fin.cast example1_qarySimplexLength.symm j) := by
  apply example1BlockEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change (j.succ : ℕ) = (finSumFinEquiv (Sum.inr (finCongr example1_qarySimplexLength
    (Fin.cast example1_qarySimplexLength.symm j))) : ℕ)
  rw [finSumFinEquiv_apply_right, Fin.val_natAdd, finCongr_apply]
  simp
  omega

/-- Explicit entries of the `5 × 5` reduced block matrix for `q = 3, s = 2`. -/
def example1ReducedFun (i j : Fin 5) : ℤ :=
  match i with
  | 0 => ![1, 2, 2, 2, 2] j | 1 => ![1, -1, -1, -1, 2] j
  | 2 => ![1, -1, -1, 2, -1] j | 3 => ![1, -1, 2, -1, -1] j
  | 4 => ![1, 2, -1, -1, -1] j

/-- The `5 × 5` reduced block matrix for `q = 3, s = 2`. -/
theorem example1_reducedBlockMatrix :
    Matrix.reindex example1BlockEquiv example1BlockEquiv
        (reducedBlockMatrix enumThree 2) =
      Matrix.of example1ReducedFun := by
  have hsup : ∀ i j : Fin 4,
      supportIndicator (simplexGramMatrix enumThree 2)
        (Fin.cast example1_qarySimplexLength.symm i)
        (Fin.cast example1_qarySimplexLength.symm j) = example1SupportFun i j := by
    intro i j
    have h := congrFun (congrFun example1_supportIndicator_gram i) j
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using h
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, reducedBlockMatrix_def, Matrix.of_apply]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · rw [example1BlockEquiv_symm_zero]; simp [Matrix.fromBlocks_apply₁₁, example1ReducedFun]
  · rw [example1BlockEquiv_symm_zero, example1BlockEquiv_symm_succ]
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply]; fin_cases j <;> decide
  · rw [example1BlockEquiv_symm_succ, example1BlockEquiv_symm_zero]
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply]; fin_cases i <;> decide
  · rw [example1BlockEquiv_symm_succ, example1BlockEquiv_symm_succ]
    simp only [Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, hsup]
    fin_cases i <;> fin_cases j <;> decide

/-- Multiplication by the reduced block matrix computes
`(ĥ(0), ĥ(01), ĥ(11), ĥ(21), ĥ(10))`. -/
theorem example1_reducedBlockMatrix_mulVec {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (a b c d e : ℤ) :
    (fun p : Fin 5 ↦
      ((reducedBlockMatrix enumThree 2 *ᵥ
        Sum.elim (fun _ : Fin 1 ↦ example1FunInt a b c d e 0)
          (fun j ↦ example1FunInt a b c d e ((simplexGenMatrix enumThree 2).col j)))
          (example1BlockEquiv.symm p) : ℂ)) =
      ![vilenkinTransform ξ 3 (example1Fun a b c d e) ![0, 0],
        vilenkinTransform ξ 3 (example1Fun a b c d e) ![0, 1],
        vilenkinTransform ξ 3 (example1Fun a b c d e) ![1, 1],
        vilenkinTransform ξ 3 (example1Fun a b c d e) ![2, 1],
        vilenkinTransform ξ 3 (example1Fun a b c d e) ![1, 0]] ∧
    (fun p : Fin 5 ↦
      ((reducedBlockMatrix enumThree 2 *ᵥ
        Sum.elim (fun _ : Fin 1 ↦ example1FunInt a b c d e 0)
          (fun j ↦ example1FunInt a b c d e ((simplexGenMatrix enumThree 2).col j)))
          (example1BlockEquiv.symm p) : ℂ)) =
      ![(a : ℂ) + 2 * b + 2 * d + 2 * e + 2 * c,
        (a : ℂ) - b - d - e + 2 * c,
        (a : ℂ) - b - d + 2 * e - c,
        (a : ℂ) - b + 2 * d - e - c,
        (a : ℂ) + 2 * b - d - e - c] := by
  have hrb := reducedBlockMatrix_mulVec_eq_vilenkinTransform hξ enumThree
    (by simp [enumThree_zero])
    (example1FunInt a b c d e) (example1FunInt_smul_invariant a b c d e)
  have hcol := example1_simplexGenMatrix
  have hfirst :
      (fun p : Fin 5 ↦
        ((reducedBlockMatrix enumThree 2 *ᵥ
          Sum.elim (fun _ : Fin 1 ↦ example1FunInt a b c d e 0)
            (fun j ↦ example1FunInt a b c d e ((simplexGenMatrix enumThree 2).col j)))
            (example1BlockEquiv.symm p) : ℂ)) =
        ![vilenkinTransform ξ 3 (example1Fun a b c d e) ![0, 0],
          vilenkinTransform ξ 3 (example1Fun a b c d e) ![0, 1],
          vilenkinTransform ξ 3 (example1Fun a b c d e) ![1, 1],
          vilenkinTransform ξ 3 (example1Fun a b c d e) ![2, 1],
          vilenkinTransform ξ 3 (example1Fun a b c d e) ![1, 0]] := by
    ext p
    have hp := congrFun hrb (example1BlockEquiv.symm p)
    change ((reducedBlockMatrix enumThree 2 *ᵥ
      Sum.elim (fun _ : Fin 1 ↦ example1FunInt a b c d e 0)
        (fun j ↦ example1FunInt a b c d e ((simplexGenMatrix enumThree 2).col j)))
        (example1BlockEquiv.symm p) : ℂ) = _
    rw [hp]
    have h00 : (0 : Fin 2 → ZMod 3) = ![0, 0] := by ext k; fin_cases k <;> rfl
    fin_cases p
    · change Sum.elim _ _ (example1BlockEquiv.symm 0) = _
      rw [example1BlockEquiv_symm_zero, Sum.elim_inl, h00]; rfl
    · change Sum.elim _ _ (example1BlockEquiv.symm (0 : Fin 4).succ) = _
      rw [example1BlockEquiv_symm_succ 0, Sum.elim_inr, congrFun hcol 0]; rfl
    · change Sum.elim _ _ (example1BlockEquiv.symm (1 : Fin 4).succ) = _
      rw [example1BlockEquiv_symm_succ 1, Sum.elim_inr, congrFun hcol 1]; rfl
    · change Sum.elim _ _ (example1BlockEquiv.symm (2 : Fin 4).succ) = _
      rw [example1BlockEquiv_symm_succ 2, Sum.elim_inr, congrFun hcol 2]; rfl
    · change Sum.elim _ _ (example1BlockEquiv.symm (3 : Fin 4).succ) = _
      rw [example1BlockEquiv_symm_succ 3, Sum.elim_inr, congrFun hcol 3]; rfl
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  have htt := example1_truthTable_vilenkinTransform hξ a b c d e
  have hv : ∀ (k : Fin 9) (x : Fin 2 → ZMod 3), (lexIndex (q := 3) 2).symm k = x →
      vilenkinTransform ξ 3 (example1Fun a b c d e) x =
        truthTable (vilenkinTransform ξ 3 (example1Fun a b c d e)) k := fun k x hx ↦ by
    rw [truthTable_def, hx]
  rw [hv 0 _ lexIndex_two_symm_eq_0, hv 1 _ lexIndex_two_symm_eq_1,
    hv 4 _ lexIndex_two_symm_eq_4, hv 7 _ lexIndex_two_symm_eq_7,
    hv 3 _ lexIndex_two_symm_eq_3, htt]
  ext p
  fin_cases p <;> simp <;> ring

end ExampleOne

/-! ### 3. Ternary `[6, 3]` Parity-Check Code, Transform Table, and Covering Radius -/

section ExampleTwo

/-- Parity-check matrix `[[0, 0, 2, 1, 0, 0], [0, 1, 0, 0, 1, 0], [1, 0, 0, 0, 0, 1]]` over
`ZMod 3`. -/
def example2H : Matrix (Fin 3) (Fin 6) (ZMod 3) :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 2 => 2 | 0, 3 => 1 | 1, 1 => 1
    | 1, 4 => 1 | 2, 0 => 1 | 2, 5 => 1 | _, _ => 0

/-- Definitional expansion of `example2H`. -/
theorem example2H_def :
    example2H = Matrix.of fun r c ↦ match r, c with
      | 0, 2 => 2 | 0, 3 => 1 | 1, 1 => 1
      | 1, 4 => 1 | 2, 0 => 1 | 2, 5 => 1 | _, _ => 0 := by rfl

/-- Entrywise evaluation of `example2H`. -/
@[simp]
theorem example2H_apply (r : Fin 3) (c : Fin 6) :
    example2H r c = match r, c with
      | 0, 2 => 2 | 0, 3 => 1 | 1, 1 => 1
      | 1, 4 => 1 | 2, 0 => 1 | 2, 5 => 1 | _, _ => 0 := by rfl

/-- The ternary `[6, 3]` linear code checked by `example2H`. -/
def example2Code : TauCeti.LinearCode (ZMod 3) (Fin 6) :=
  example2H.checkedBy

/-- Definitional expansion of `example2Code`. -/
theorem example2Code_def : example2Code = example2H.checkedBy := by rfl

/-- `example2H` is a parity-check matrix for `example2Code`. -/
theorem example2H_isParityCheckMatrix : example2Code.IsParityCheckMatrix example2H := by
  rw [example2Code_def]
  exact Matrix.isParityCheckMatrix_checkedBy example2H

/-- The rows of `example2H` are linearly independent over `ZMod 3`. -/
theorem example2H_linearIndependent_row : LinearIndependent (ZMod 3) example2H.row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h3 := congrFun ha 3
  have h4 := congrFun ha 4
  have h5 := congrFun ha 5
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply,
    Fin.sum_univ_three, example2H_apply] at h3 h4 h5
  fin_cases i
  · simpa using h3
  · simpa using h4
  · simpa using h5

/-- The dimension of `example2Code` over `ZMod 3` is `3`. -/
theorem example2Code_finrank : Module.finrank (ZMod 3) example2Code = 3 := by
  rw [example2Code_def, Matrix.finrank_checkedBy, example2H_linearIndependent_row.rank_matrix,
    Fintype.card_fin, Fintype.card_fin]

/-- `example2Code` has full length (no coordinate vanishes identically on the code). -/
theorem example2Code_isFullLength : example2Code.IsFullLength := by
  rw [TauCeti.LinearCode.isFullLength_iff]
  let g0 : Fin 6 → ZMod 3 := ![1, 0, 0, 0, 0, 2]
  let g1 : Fin 6 → ZMod 3 := ![0, 1, 0, 0, 2, 0]
  let g2 : Fin 6 → ZMod 3 := ![0, 0, 1, 1, 0, 0]
  have hmem : ∀ g : Fin 6 → ZMod 3, example2H *ᵥ g = 0 → g ∈ example2Code := fun g hg ↦ by
    rw [example2Code_def, Matrix.mem_checkedBy_iff]; exact hg
  have hg0 : g0 ∈ example2Code := hmem g0 (by ext r; fin_cases r <;> decide)
  have hg1 : g1 ∈ example2Code := hmem g1 (by ext r; fin_cases r <;> decide)
  have hg2 : g2 ∈ example2Code := hmem g2 (by ext r; fin_cases r <;> decide)
  intro j
  fin_cases j
  · exact ⟨g0, hg0, by decide⟩
  · exact ⟨g1, hg1, by decide⟩
  · exact ⟨g2, hg2, by decide⟩
  · exact ⟨g2, hg2, by decide⟩
  · exact ⟨g1, hg1, by decide⟩
  · exact ⟨g0, hg0, by decide⟩

/-- Length `θ(3, 3) = 13`. -/
theorem example2_qarySimplexLength : TauCeti.qarySimplexLength 3 3 = 13 := by
  rw [TauCeti.qarySimplexLength_succ, example1_qarySimplexLength]
  norm_num

/-- The 13 columns of `simplexGenMatrix enumThree 3`. -/
def example2Cols : Fin 13 → (Fin 3 → ZMod 3) :=
  ![![0, 0, 1], ![0, 1, 1], ![0, 2, 1], ![0, 1, 0],
    ![1, 0, 1], ![1, 1, 1], ![1, 2, 1], ![1, 1, 0],
    ![2, 0, 1], ![2, 1, 1], ![2, 2, 1], ![2, 1, 0],
    ![1, 0, 0]]

private lemma example2_simplexGenMatrix_col_castSucc (u : Fin 3) (j' : Fin 4)
    {j : Fin 13} (hj : j.1 = j'.1 + 4 * u.1) :
    (simplexGenMatrix enumThree 3).col (Fin.cast example2_qarySimplexLength.symm j) =
      Fin.cons (enumThree u)
        ((simplexGenMatrix enumThree 2).col (Fin.cast example1_qarySimplexLength.symm j')) := by
  have hcast : Fin.cast example2_qarySimplexLength.symm j =
      Fin.cast (qarySimplexLength_succ_comm 3 1).symm
        (Fin.castSucc (finProdFinEquiv (u, Fin.cast example1_qarySimplexLength.symm j'))) := by
    ext
    simp [example1_qarySimplexLength, hj]
  rw [hcast, simplexGenMatrix_col_castSucc]

/-- Explicit values of all 13 columns of `simplexGenMatrix enumThree 3`. -/
theorem example2_simplexGenMatrix :
    (fun j : Fin 13 ↦
      (simplexGenMatrix enumThree 3).col (Fin.cast example2_qarySimplexLength.symm j)) =
      example2Cols := by
  have hcol := example1_simplexGenMatrix
  have h01 : (simplexGenMatrix enumThree 2).col
      (Fin.cast example1_qarySimplexLength.symm 0) = ![0, 1] := congrFun hcol 0
  have h11 : (simplexGenMatrix enumThree 2).col
      (Fin.cast example1_qarySimplexLength.symm 1) = ![1, 1] := congrFun hcol 1
  have h21 : (simplexGenMatrix enumThree 2).col
      (Fin.cast example1_qarySimplexLength.symm 2) = ![2, 1] := congrFun hcol 2
  have h10 : (simplexGenMatrix enumThree 2).col
      (Fin.cast example1_qarySimplexLength.symm 3) = ![1, 0] := congrFun hcol 3
  ext j r
  fin_cases j <;> dsimp only
  · rw [example2_simplexGenMatrix_col_castSucc 0 0 rfl, enumThree_zero, h01]; fin_cases r <;> rfl
  · rw [example2_simplexGenMatrix_col_castSucc 0 1 rfl, enumThree_zero, h11]; fin_cases r <;> rfl
  · rw [example2_simplexGenMatrix_col_castSucc 0 2 rfl, enumThree_zero, h21]; fin_cases r <;> rfl
  · rw [example2_simplexGenMatrix_col_castSucc 0 3 rfl, enumThree_zero, h10]; fin_cases r <;> rfl
  · rw [example2_simplexGenMatrix_col_castSucc 1 0 rfl, enumThree_one, h01]; fin_cases r <;> rfl
  · rw [example2_simplexGenMatrix_col_castSucc 1 1 rfl, enumThree_one, h11]; fin_cases r <;> rfl
  · rw [example2_simplexGenMatrix_col_castSucc 1 2 rfl, enumThree_one, h21]; fin_cases r <;> rfl
  · rw [example2_simplexGenMatrix_col_castSucc 1 3 rfl, enumThree_one, h10]; fin_cases r <;> rfl
  · rw [example2_simplexGenMatrix_col_castSucc 2 0 rfl, enumThree_two, h01]; fin_cases r <;> rfl
  · rw [example2_simplexGenMatrix_col_castSucc 2 1 rfl, enumThree_two, h11]; fin_cases r <;> rfl
  · rw [example2_simplexGenMatrix_col_castSucc 2 2 rfl, enumThree_two, h21]; fin_cases r <;> rfl
  · rw [example2_simplexGenMatrix_col_castSucc 2 3 rfl, enumThree_two, h10]; fin_cases r <;> rfl
  · have hlast : Fin.cast example2_qarySimplexLength.symm ⟨12, by decide⟩ =
        Fin.cast (qarySimplexLength_succ_comm 3 1).symm
          (Fin.last (3 * TauCeti.qarySimplexLength 3 2)) := by
      ext; simp [example1_qarySimplexLength]
    rw [hlast, simplexGenMatrix_col_last]
    fin_cases r <;> rfl

/-- Explicit computable `{0, 1}`-valued indicator of nonzero scalar multiples of columns of
`example2H`. -/
def example2CharFunInt (x : Fin 3 → ZMod 3) : ℤ :=
  if (x 0 ≠ 0 ∧ x 1 = 0 ∧ x 2 = 0) ∨
      (x 0 = 0 ∧ x 1 ≠ 0 ∧ x 2 = 0) ∨
      (x 0 = 0 ∧ x 1 = 0 ∧ x 2 ≠ 0) then 1 else 0

/-- Definitional expansion of `example2CharFunInt`. -/
theorem example2CharFunInt_def (x : Fin 3 → ZMod 3) :
    example2CharFunInt x =
      if (x 0 ≠ 0 ∧ x 1 = 0 ∧ x 2 = 0) ∨
          (x 0 = 0 ∧ x 1 ≠ 0 ∧ x 2 = 0) ∨
          (x 0 = 0 ∧ x 1 = 0 ∧ x 2 ≠ 0) then 1 else 0 := by rfl

/-- `example2CharFunInt` agrees everywhere with `charFunParityCheckInt example2H`. -/
theorem example2_charFunInt_eq (x : Fin 3 → ZMod 3) :
    charFunParityCheckInt example2H x = example2CharFunInt x := by
  have hiff : (∃ (u : (ZMod 3)ˣ) (i : Fin 6), (u : ZMod 3) • example2H.col i = x) ↔
      ((x 0 ≠ 0 ∧ x 1 = 0 ∧ x 2 = 0) ∨
        (x 0 = 0 ∧ x 1 ≠ 0 ∧ x 2 = 0) ∨
        (x 0 = 0 ∧ x 1 = 0 ∧ x 2 ≠ 0)) := by
    constructor
    · rintro ⟨u, i, rfl⟩
      fin_cases i
      · exact Or.inr (Or.inr ⟨by simp, by simp, by simp [u.ne_zero]⟩)
      · exact Or.inr (Or.inl ⟨by simp, by simp [u.ne_zero], by simp⟩)
      · exact Or.inl ⟨by simp [zmod3_ne.2.1, u.ne_zero], by simp, by simp⟩
      · exact Or.inl ⟨by simp [u.ne_zero], by simp, by simp⟩
      · exact Or.inr (Or.inl ⟨by simp, by simp [u.ne_zero], by simp⟩)
      · exact Or.inr (Or.inr ⟨by simp, by simp, by simp [u.ne_zero]⟩)
    · rintro (⟨hx0, hx1, hx2⟩ | ⟨hx0, hx1, hx2⟩ | ⟨hx0, hx1, hx2⟩)
      · refine ⟨Units.mk0 (x 0) hx0, 3, ?_⟩
        ext r; fin_cases r <;> simp [hx1, hx2]
      · refine ⟨Units.mk0 (x 1) hx1, 1, ?_⟩
        ext r; fin_cases r <;> simp [hx0, hx2]
      · refine ⟨Units.mk0 (x 2) hx2, 0, ?_⟩
        ext r; fin_cases r <;> simp [hx0, hx1]
  rw [example2CharFunInt_def]
  split_ifs with h
  · exact (charFunParityCheckInt_eq_one_iff example2H x).mpr (hiff.mpr h)
  · exact (charFunParityCheckInt_eq_zero_iff example2H x).mpr (fun h' ↦ h (hiff.mp h'))

/-- Nonzero-scalar invariance of `example2CharFunInt`. -/
theorem example2CharFunInt_smul_invariant (u : ZMod 3) (x : Fin 3 → ZMod 3) (hu : u ≠ 0) :
    example2CharFunInt (u • x) = example2CharFunInt x := by
  have hz : ∀ t : ZMod 3, u * t = 0 ↔ t = 0 := fun t ↦ by simp [mul_eq_zero, hu]
  simp [example2CharFunInt_def, hz]

/-- Index equivalence identifying `Fin 1 ⊕ Fin θ(3, 3)` with `Fin 14`. -/
def example2BlockEquiv :
    Fin 1 ⊕ Fin (TauCeti.qarySimplexLength 3 3) ≃ Fin 14 :=
  (Equiv.sumCongr (Equiv.refl (Fin 1)) (finCongr example2_qarySimplexLength)).trans
    finSumFinEquiv

private lemma example2BlockEquiv_symm_zero :
    example2BlockEquiv.symm 0 = Sum.inl 0 := by
  apply example2BlockEquiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

private lemma example2BlockEquiv_symm_succ (j : Fin 13) :
    example2BlockEquiv.symm j.succ =
      Sum.inr ((finCongr example2_qarySimplexLength).symm j) := by
  apply example2BlockEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change (j.succ : ℕ) = (finSumFinEquiv (Sum.inr (finCongr example2_qarySimplexLength
    ((finCongr example2_qarySimplexLength).symm j))) : ℕ)
  rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right, Fin.val_natAdd]
  simp
  omega

private lemma example2_col_finCongr (j : Fin 13) :
    (simplexGenMatrix enumThree 3).col ((finCongr example2_qarySimplexLength).symm j) =
      example2Cols j := by
  simpa [finCongr_symm, finCongr_apply] using congrFun example2_simplexGenMatrix j

/-- Computable `14`-component reduced-distribution block-matrix step for `q = 3, s = 3`. -/
def example2ReducedStep (v0 : ℤ) (v : Fin 13 → ℤ) : Fin 14 → ℤ :=
  Fin.cons (v0 + 2 * ∑ j : Fin 13, v j)
    (fun i ↦ v0 + ∑ j : Fin 13,
      (if example2Cols i ⬝ᵥ example2Cols j = 0 then 2 else -1) * v j)

private lemma example2_vilenkinTransform_table_eq_reducedStep
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (h : (Fin 3 → ZMod 3) → ℤ)
    (h_inv : ∀ (u : ZMod 3) (x : Fin 3 → ZMod 3), u ≠ 0 → h (u • x) = h x) :
    (fun p : Fin 14 ↦
      Sum.elim (fun _ : Fin 1 ↦ vilenkinTransform ξ 3 (fun x ↦ (h x : ℂ)) 0)
        (fun i ↦ vilenkinTransform ξ 3 (fun x ↦ (h x : ℂ))
          ((simplexGenMatrix enumThree 3).col i)) (example2BlockEquiv.symm p)) =
      (fun p : Fin 14 ↦ (example2ReducedStep (h 0) (fun j ↦ h (example2Cols j)) p : ℂ)) := by
  have hrb := reducedBlockMatrix_mulVec_eq_vilenkinTransform hξ enumThree
    (by simp [enumThree_zero]) h h_inv
  have hdist := reducedBlockMatrix_mulVec_eq_reducedDist enumThree
    (by simp [enumThree_zero]) 3 h
  let heqv : Fin (TauCeti.qarySimplexLength 3 3) ≃ Fin 13 :=
    finCongr example2_qarySimplexLength
  ext p
  have hp := congrFun hrb (example2BlockEquiv.symm p)
  have hdp := congrFun hdist (example2BlockEquiv.symm p)
  rw [← hp, hdp]
  rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨i, rfl⟩
  · rw [example2BlockEquiv_symm_zero, Sum.elim_inl]
    simp only [example2ReducedStep, Fin.cons_zero]
    have hsum : ∑ j : Fin (TauCeti.qarySimplexLength 3 3),
        h ((simplexGenMatrix enumThree 3).col j) = ∑ j : Fin 13, h (example2Cols j) := by
      rw [Fintype.sum_equiv heqv _ (fun j ↦ h (example2Cols j)) (fun j ↦ by
        rw [← example2_col_finCongr (heqv j)]; simp [heqv])]
    rw [hsum]
    norm_num
  · rw [example2BlockEquiv_symm_succ i, Sum.elim_inr]
    simp only [example2ReducedStep, Fin.cons_succ]
    rw [reducedDist_eq enumThree (by simp [enumThree_zero]) 3
      (fun j ↦ h ((simplexGenMatrix enumThree 3).col j))]
    simp only [Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, supportIndicator_apply, simplexGramMatrix_apply]
    congr 1
    congr 1
    nth_rw 1 [dotProduct]
    rw [Fintype.sum_equiv heqv _ (fun j ↦
        (if example2Cols i ⬝ᵥ example2Cols j = 0 then (2 : ℤ) else -1) * h (example2Cols j))]
    intro j
    have hc : (simplexGenMatrix enumThree 3).col j = example2Cols (heqv j) := by
      simpa [heqv] using example2_col_finCongr (heqv j)
    rw [example2_col_finCongr i, hc]
    split_ifs <;> ring

/-- Table 1 column `h_H` on `000` and the 13 columns of `simplexGenMatrix enumThree 3`. -/
theorem example2_table1_charFun :
    (fun p : Fin 14 ↦
      Sum.elim (fun _ : Fin 1 ↦ charFunParityCheckInt example2H 0)
        (fun j ↦ charFunParityCheckInt example2H ((simplexGenMatrix enumThree 3).col j))
        (example2BlockEquiv.symm p)) =
      ![0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  ext p
  rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨i, rfl⟩
  · rw [example2BlockEquiv_symm_zero, Sum.elim_inl, example2_charFunInt_eq]
    decide
  · rw [example2BlockEquiv_symm_succ i, Sum.elim_inr, example2_charFunInt_eq,
      example2_col_finCongr i]
    fin_cases i <;> decide

private lemma example2_eval_of_smul_invariant
    (f : (Fin 3 → ZMod 3) → ℂ) (g : (Fin 3 → ZMod 3) → ℤ)
    (hf_inv : ∀ (u : ZMod 3) (y : Fin 3 → ZMod 3), u ≠ 0 → f (u • y) = f y)
    (hg_inv : ∀ (u : ZMod 3) (y : Fin 3 → ZMod 3), u ≠ 0 → g (u • y) = g y)
    (h0 : f 0 = (g 0 : ℂ))
    (hcols : ∀ j : Fin 13, f (example2Cols j) = (g (example2Cols j) : ℂ))
    (y : Fin 3 → ZMod 3) : f y = (g y : ℂ) := by
  by_cases hy : y = 0
  · subst hy; exact h0
  · obtain ⟨⟨i, u⟩, ⟨hu0, hyi⟩, _⟩ :=
      existsUnique_simplexGenMatrix_col_smul enumThree (by decide : 1 ≤ 3) hy
    rw [hyi, hf_inv u _ hu0, hg_inv u _ hu0]
    let j : Fin 13 := finCongr example2_qarySimplexLength i
    have hij : i = (finCongr example2_qarySimplexLength).symm j :=
      ((finCongr example2_qarySimplexLength).symm_apply_apply i).symm
    rw [hij, example2_col_finCongr j]
    exact hcols j

/-- Closed integer formula for `ĥ_H(ω)` on `Fin 3 → ZMod 3`. -/
def example2HatInt (ω : Fin 3 → ZMod 3) : ℤ :=
  (if ω 0 = 0 then 2 else -1) +
    (if ω 1 = 0 then 2 else -1) +
    (if ω 2 = 0 then 2 else -1)

/-- Definitional expansion of `example2HatInt`. -/
theorem example2HatInt_def (ω : Fin 3 → ZMod 3) :
    example2HatInt ω =
      (if ω 0 = 0 then 2 else -1) +
        (if ω 1 = 0 then 2 else -1) +
        (if ω 2 = 0 then 2 else -1) := by rfl

/-- Nonzero-scalar invariance of `example2HatInt`. -/
theorem example2HatInt_smul_invariant (u : ZMod 3) (ω : Fin 3 → ZMod 3) (hu : u ≠ 0) :
    example2HatInt (u • ω) = example2HatInt ω := by
  have hz : ∀ t : ZMod 3, u * t = 0 ↔ t = 0 := fun t ↦ by simp [mul_eq_zero, hu]
  simp [example2HatInt_def, hz]

/-- Table 1 column `ĥ` on `000` and the 13 columns of `simplexGenMatrix enumThree 3`. -/
theorem example2_table1_hat {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) :
    (fun p : Fin 14 ↦
      Sum.elim (fun _ : Fin 1 ↦ vilenkinTransform ξ 3 (charFunParityCheck example2H) 0)
        (fun i ↦ vilenkinTransform ξ 3 (charFunParityCheck example2H)
          ((simplexGenMatrix enumThree 3).col i)) (example2BlockEquiv.symm p)) =
      ![6, 3, 0, 0, 3, 0, -3, -3, 0, 0, -3, -3, 0, 3] := by
  have hcf : charFunParityCheck example2H = fun x ↦ (example2CharFunInt x : ℂ) := by
    ext x; rw [charFunParityCheck_def, example2_charFunInt_eq]
  rw [hcf, example2_vilenkinTransform_table_eq_reducedStep hξ example2CharFunInt
    example2CharFunInt_smul_invariant]
  have hstep : example2ReducedStep (example2CharFunInt 0)
      (fun j ↦ example2CharFunInt (example2Cols j)) =
      ![6, 3, 0, 0, 3, 0, -3, -3, 0, 0, -3, -3, 0, 3] := by
    ext p; fin_cases p <;> decide
  rw [hstep]
  ext p; fin_cases p <;> norm_num

private lemma example2_eval_of_table
    (f : (Fin 3 → ZMod 3) → ℂ) (g : (Fin 3 → ZMod 3) → ℤ)
    (hf_inv : ∀ (u : ZMod 3) (y : Fin 3 → ZMod 3), u ≠ 0 → f (u • y) = f y)
    (hg_inv : ∀ (u : ZMod 3) (y : Fin 3 → ZMod 3), u ≠ 0 → g (u • y) = g y)
    (v : Fin 14 → ℂ) (w : Fin 14 → ℤ)
    (htab : (fun p : Fin 14 ↦ Sum.elim (fun _ : Fin 1 ↦ f 0)
      (fun i ↦ f ((simplexGenMatrix enumThree 3).col i)) (example2BlockEquiv.symm p)) = v)
    (hvw : ∀ p : Fin 14, v p = (w p : ℂ))
    (hw0 : w 0 = g 0) (hw_cols : ∀ j : Fin 13, w j.succ = g (example2Cols j))
    (y : Fin 3 → ZMod 3) : f y = (g y : ℂ) := by
  refine example2_eval_of_smul_invariant f g hf_inv hg_inv ?_ ?_ y
  · have hp0 := congrFun htab 0
    rw [example2BlockEquiv_symm_zero, Sum.elim_inl, hvw 0] at hp0
    rw [hp0, hw0]
  · intro j
    have hp := congrFun htab j.succ
    rw [example2BlockEquiv_symm_succ j, Sum.elim_inr, example2_col_finCongr j, hvw j.succ] at hp
    rw [hp, hw_cols j]

private lemma example2_hat_eq_all {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (ω : Fin 3 → ZMod 3) :
    vilenkinTransform ξ 3 (charFunParityCheck example2H) ω = (example2HatInt ω : ℂ) :=
  example2_eval_of_table _ example2HatInt
    (fun u x hu ↦ vilenkinTransform_smul_invariant hξ.pow_eq_one _
      (fun c y hc ↦ charFunParityCheck_smul example2H hc y) u hu x)
    example2HatInt_smul_invariant
    ![6, 3, 0, 0, 3, 0, -3, -3, 0, 0, -3, -3, 0, 3]
    ![6, 3, 0, 0, 3, 0, -3, -3, 0, 0, -3, -3, 0, 3]
    (example2_table1_hat hξ) (fun p ↦ by fin_cases p <;> norm_num)
    (by decide) (fun j ↦ by fin_cases j <;> decide) ω

/-- Table 1 column `ĥ^2` on `000` and the 13 columns of `simplexGenMatrix enumThree 3`. -/
theorem example2_table1_hat_sq {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) :
    (fun p : Fin 14 ↦
      Sum.elim (fun _ : Fin 1 ↦ (vilenkinTransform ξ 3 (charFunParityCheck example2H) 0) ^ 2)
        (fun i ↦ (vilenkinTransform ξ 3 (charFunParityCheck example2H)
          ((simplexGenMatrix enumThree 3).col i)) ^ 2) (example2BlockEquiv.symm p)) =
      ![36, 9, 0, 0, 9, 0, 9, 9, 0, 0, 9, 9, 0, 9] := by
  have h1 := example2_table1_hat hξ
  ext p
  have hp := congrFun h1 p
  rcases hq : example2BlockEquiv.symm p with _ | i <;>
    simp only [hq, Sum.elim_inl, Sum.elim_inr] at hp ⊢ <;>
    rw [hp] <;>
    fin_cases p <;>
    norm_num

/-- Table 1 column `widehat{ĥ^2}` on `000` and the 13 columns of `simplexGenMatrix enumThree 3`. -/
theorem example2_table1_doubleHat_sq {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) :
    (fun p : Fin 14 ↦
      Sum.elim
        (fun _ : Fin 1 ↦ vilenkinTransform ξ 3
          (fun ω ↦ (vilenkinTransform ξ 3 (charFunParityCheck example2H) ω) ^ 2) 0)
        (fun i ↦ vilenkinTransform ξ 3
          (fun ω ↦ (vilenkinTransform ξ 3 (charFunParityCheck example2H) ω) ^ 2)
          ((simplexGenMatrix enumThree 3).col i))
        (example2BlockEquiv.symm p)) =
      ![162, 27, 54, 54, 27, 54, 0, 0, 54, 54, 0, 0, 54, 27] := by
  have hsq_eq : (fun ω : Fin 3 → ZMod 3 ↦
      (vilenkinTransform ξ 3 (charFunParityCheck example2H) ω) ^ 2) =
      fun ω ↦ (((example2HatInt ω) ^ 2 : ℤ) : ℂ) := by
    ext ω; rw [example2_hat_eq_all hξ ω]; push_cast; rfl
  have hsq_inv : ∀ (u : ZMod 3) (ω : Fin 3 → ZMod 3), u ≠ 0 →
      (example2HatInt (u • ω)) ^ 2 = (example2HatInt ω) ^ 2 := fun u ω hu ↦ by
    rw [example2HatInt_smul_invariant u ω hu]
  rw [hsq_eq, example2_vilenkinTransform_table_eq_reducedStep hξ
    (fun ω ↦ (example2HatInt ω) ^ 2) hsq_inv]
  have hstep : example2ReducedStep ((example2HatInt 0) ^ 2)
      (fun j ↦ (example2HatInt (example2Cols j)) ^ 2) =
      ![162, 27, 54, 54, 27, 54, 0, 0, 54, 54, 0, 0, 54, 27] := by
    ext p; fin_cases p <;> decide
  rw [hstep]
  ext p; fin_cases p <;> norm_num

/-- Table 1 column `ĥ^3` on `000` and the 13 columns of `simplexGenMatrix enumThree 3`. -/
theorem example2_table1_hat_cube {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) :
    (fun p : Fin 14 ↦
      Sum.elim (fun _ : Fin 1 ↦ (vilenkinTransform ξ 3 (charFunParityCheck example2H) 0) ^ 3)
        (fun i ↦ (vilenkinTransform ξ 3 (charFunParityCheck example2H)
          ((simplexGenMatrix enumThree 3).col i)) ^ 3) (example2BlockEquiv.symm p)) =
      ![216, 27, 0, 0, 27, 0, -27, -27, 0, 0, -27, -27, 0, 27] := by
  have h1 := example2_table1_hat hξ
  ext p
  have hp := congrFun h1 p
  rcases hq : example2BlockEquiv.symm p with _ | i <;>
    simp only [hq, Sum.elim_inl, Sum.elim_inr] at hp ⊢ <;>
    rw [hp] <;>
    fin_cases p <;>
    norm_num

/-- Table 1 column `widehat{ĥ^3}` on `000` and the 13 columns of `simplexGenMatrix enumThree 3`. -/
theorem example2_table1_doubleHat_cube {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) :
    (fun p : Fin 14 ↦
      Sum.elim
        (fun _ : Fin 1 ↦ vilenkinTransform ξ 3
          (fun ω ↦ (vilenkinTransform ξ 3 (charFunParityCheck example2H) ω) ^ 3) 0)
        (fun i ↦ vilenkinTransform ξ 3
          (fun ω ↦ (vilenkinTransform ξ 3 (charFunParityCheck example2H) ω) ^ 3)
          ((simplexGenMatrix enumThree 3).col i))
        (example2BlockEquiv.symm p)) =
      ![162, 405, 162, 162, 405, 162, 162, 162, 162, 162, 162, 162, 162, 405] := by
  have hcb_eq : (fun ω : Fin 3 → ZMod 3 ↦
      (vilenkinTransform ξ 3 (charFunParityCheck example2H) ω) ^ 3) =
      fun ω ↦ (((example2HatInt ω) ^ 3 : ℤ) : ℂ) := by
    ext ω; rw [example2_hat_eq_all hξ ω]; push_cast; rfl
  have hcb_inv : ∀ (u : ZMod 3) (ω : Fin 3 → ZMod 3), u ≠ 0 →
      (example2HatInt (u • ω)) ^ 3 = (example2HatInt ω) ^ 3 := fun u ω hu ↦ by
    rw [example2HatInt_smul_invariant u ω hu]
  rw [hcb_eq, example2_vilenkinTransform_table_eq_reducedStep hξ
    (fun ω ↦ (example2HatInt ω) ^ 3) hcb_inv]
  have hstep : example2ReducedStep ((example2HatInt 0) ^ 3)
      (fun j ↦ (example2HatInt (example2Cols j)) ^ 3) =
      ![162, 405, 162, 162, 405, 162, 162, 162, 162, 162, 162, 162, 162, 405] := by
    ext p; fin_cases p <;> decide
  rw [hstep]
  ext p; fin_cases p <;> norm_num

private def example2NZ (y : Fin 3 → ZMod 3) : ℕ :=
  (if y 0 = 0 then 0 else 1) + (if y 1 = 0 then 0 else 1) + (if y 2 = 0 then 0 else 1)

private lemma example2NZ_smul (u : ZMod 3) (y : Fin 3 → ZMod 3) (hu : u ≠ 0) :
    example2NZ (u • y) = example2NZ y := by
  have hz : ∀ t : ZMod 3, u * t = 0 ↔ t = 0 := fun t ↦ by simp [mul_eq_zero, hu]
  simp [example2NZ, hz]

private def example2DoubleHatSqInt (y : Fin 3 → ZMod 3) : ℤ :=
  match example2NZ y with
  | 0 => 162
  | 1 => 27
  | 2 => 54
  | _ => 0

private def example2DoubleHatCubeInt (y : Fin 3 → ZMod 3) : ℤ :=
  if example2NZ y = 1 then 405 else 162

private lemma example2_doubleHat_sq_eq_all {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (y : Fin 3 → ZMod 3) :
    vilenkinTransform ξ 3
      (fun ω ↦ (vilenkinTransform ξ 3 (charFunParityCheck example2H) ω) ^ 2) y =
      (example2DoubleHatSqInt y : ℂ) :=
  example2_eval_of_table _ example2DoubleHatSqInt
    (fun u ω hu ↦ vilenkinTransform_smul_invariant hξ.pow_eq_one _
      (fun c x hc ↦ by
        rw [vilenkinTransform_smul_invariant hξ.pow_eq_one _
          (fun d z hd ↦ charFunParityCheck_smul example2H hd z) c hc x]) u hu ω)
    (fun u ω hu ↦ by simp [example2DoubleHatSqInt, example2NZ_smul u _ hu])
    ![162, 27, 54, 54, 27, 54, 0, 0, 54, 54, 0, 0, 54, 27]
    ![162, 27, 54, 54, 27, 54, 0, 0, 54, 54, 0, 0, 54, 27]
    (example2_table1_doubleHat_sq hξ) (fun p ↦ by fin_cases p <;> norm_num)
    (by decide) (fun j ↦ by fin_cases j <;> decide) y

private lemma example2_doubleHat_cube_eq_all {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (y : Fin 3 → ZMod 3) :
    vilenkinTransform ξ 3
      (fun ω ↦ (vilenkinTransform ξ 3 (charFunParityCheck example2H) ω) ^ 3) y =
      (example2DoubleHatCubeInt y : ℂ) :=
  example2_eval_of_table _ example2DoubleHatCubeInt
    (fun u ω hu ↦ vilenkinTransform_smul_invariant hξ.pow_eq_one _
      (fun c x hc ↦ by
        rw [vilenkinTransform_smul_invariant hξ.pow_eq_one _
          (fun d z hd ↦ charFunParityCheck_smul example2H hd z) c hc x]) u hu ω)
    (fun u ω hu ↦ by simp [example2DoubleHatCubeInt, example2NZ_smul u _ hu])
    ![162, 405, 162, 162, 405, 162, 162, 162, 162, 162, 162, 162, 162, 405]
    ![162, 405, 162, 162, 405, 162, 162, 162, 162, 162, 162, 162, 162, 405]
    (example2_table1_doubleHat_cube hξ) (fun p ↦ by fin_cases p <;> norm_num)
    (by decide) (fun j ↦ by fin_cases j <;> decide) y

/-- The covering radius of `example2Code` is `3`. -/
theorem example2Code_coveringRadius :
    TauCeti.coveringRadius (example2Code : Set (Fin 6 → ZMod 3)) = 3 := by
  let ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hξ : IsPrimitiveRoot ξ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  rw [coveringRadius_eq_sInf_vilenkinTransform_simplexCols_of_linearIndependent
    (by decide : 3 ≠ 2) hξ enumThree example2H_isParityCheckMatrix
    example2H_linearIndependent_row]
  let heqv : Fin (TauCeti.qarySimplexLength 3 3) ≃ Fin 13 :=
    finCongr example2_qarySimplexLength
  have htab3 := example2_table1_doubleHat_cube hξ
  have htab2 := example2_table1_doubleHat_sq hξ
  have h3_in :
      3 ∈ {j : ℕ | ∀ i : Fin (TauCeti.qarySimplexLength 3 3),
        vilenkinTransform ξ 3
          (fun ω ↦ (vilenkinTransform ξ 3 (charFunParityCheck example2H) ω) ^ j)
          ((simplexGenMatrix enumThree 3).col i) ≠ 0} := by
    intro i
    obtain ⟨k, hk⟩ : ∃ k : Fin 13, heqv i = k := ⟨heqv i, rfl⟩
    have hik : i = heqv.symm k := by rw [← hk, Equiv.symm_apply_apply]
    have hp := congrFun htab3 k.succ
    rw [example2BlockEquiv_symm_succ k, Sum.elim_inr] at hp
    rw [hik]
    change vilenkinTransform ξ 3
      (fun ω ↦ (vilenkinTransform ξ 3 (charFunParityCheck example2H) ω) ^ 3)
      ((simplexGenMatrix enumThree 3).col (heqv.symm k)) ≠ 0
    rw [hp]
    fin_cases k <;> norm_num
  have hi5_zero :
      vilenkinTransform ξ 3
        (fun ω ↦ (vilenkinTransform ξ 3 (charFunParityCheck example2H) ω) ^ 2)
        ((simplexGenMatrix enumThree 3).col (heqv.symm 5)) = 0 := by
    have hp := congrFun htab2 (5 : Fin 13).succ
    rw [example2BlockEquiv_symm_succ 5, Sum.elim_inr] at hp
    change vilenkinTransform ξ 3
      (fun ω ↦ (vilenkinTransform ξ 3 (charFunParityCheck example2H) ω) ^ 2)
      ((simplexGenMatrix enumThree 3).col (heqv.symm 5)) = 0
    rw [hp]
    norm_num
  have hcol5_ne : (simplexGenMatrix enumThree 3).col (heqv.symm 5) ≠ 0 :=
    simplexGenMatrix_col_ne_zero enumThree (by decide : 1 ≤ 3) _
  refine le_antisymm (Nat.sInf_le h3_in) (le_csInf ⟨3, h3_in⟩ ?_)
  intro j hj
  by_contra hlt
  have hj3 : j < 3 := by omega
  have hall := hj (heqv.symm 5)
  interval_cases j
  · have h1 := vilenkinTransform_pow_charFunParityCheck_ne_zero_succ (by decide : 3 ≠ 2) hξ
      example2H hcol5_ne hall
    have h2 := vilenkinTransform_pow_charFunParityCheck_ne_zero_succ (by decide : 3 ≠ 2) hξ
      example2H hcol5_ne h1
    exact h2 hi5_zero
  · have h2 := vilenkinTransform_pow_charFunParityCheck_ne_zero_succ (by decide : 3 ≠ 2) hξ
      example2H hcol5_ne hall
    exact h2 hi5_zero
  · exact hall hi5_zero

/-- Coset-leader weight distribution of `example2Code`: `1` coset of weight `0`, `6` of weight
`1`, `12` of weight `2`, and `8` of weight `3`. -/
theorem example2Code_cosetWeight_counts :
    Nat.card {u : (Fin 6 → ZMod 3) ⧸ example2Code //
        TauCeti.LinearCode.cosetWeight example2Code u = 0} = 1 ∧
      Nat.card {u : (Fin 6 → ZMod 3) ⧸ example2Code //
        TauCeti.LinearCode.cosetWeight example2Code u = 1} = 6 ∧
      Nat.card {u : (Fin 6 → ZMod 3) ⧸ example2Code //
        TauCeti.LinearCode.cosetWeight example2Code u = 2} = 12 ∧
      Nat.card {u : (Fin 6 → ZMod 3) ⧸ example2Code //
        TauCeti.LinearCode.cosetWeight example2Code u = 3} = 8 := by
  let ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hξ : IsPrimitiveRoot ξ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have h0 : Nat.card {u : (Fin 6 → ZMod 3) ⧸ example2Code //
      TauCeti.LinearCode.cosetWeight example2Code u = 0} = 1 :=
    card_cosetWeight_eq_zero example2Code
  have hcf_ne : ∀ y : Fin 3 → ZMod 3,
      charFunParityCheck example2H y ≠ 0 ↔ example2CharFunInt y = 1 := fun y ↦ by
    rw [charFunParityCheck_def, Int.cast_ne_zero, example2_charFunInt_eq, example2CharFunInt_def]
    split_ifs <;> simp
  have h1 : Nat.card {u : (Fin 6 → ZMod 3) ⧸ example2Code //
      TauCeti.LinearCode.cosetWeight example2Code u = 1} = 6 := by
    rw [card_cosetWeight_eq_one_of_linearIndependent example2H_isParityCheckMatrix
      example2H_linearIndependent_row]
    have hfilt :
        (@Finset.filter (Fin 3 → ZMod 3)
            (fun y ↦ y ≠ 0 ∧ charFunParityCheck example2H y ≠ 0)
            (Classical.decPred _) Finset.univ) =
          Finset.univ.filter (fun y : Fin 3 → ZMod 3 ↦ y ≠ 0 ∧ example2CharFunInt y = 1) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcf_ne y]
    rw [hfilt]
    decide
  have h1_zero : ∀ y : Fin 3 → ZMod 3, y ≠ 0 →
      (vilenkinTransform ξ 3
          (fun ω ↦ (vilenkinTransform ξ 3 (charFunParityCheck example2H) ω) ^ 1) y = 0 ↔
        example2CharFunInt y = 0) := fun y hy ↦ by
    have hiff : vilenkinTransform ξ 3 (fun ω ↦ (vilenkinTransform ξ 3
        (charFunParityCheck example2H) ω) ^ 1) y ≠ 0 ↔ charFunParityCheck example2H y ≠ 0 := by
      rw [vilenkinTransform_pow_charFunParityCheck_ne_zero_iff (by decide : 3 ≠ 2) hξ
        example2H 1 hy, isLinearCombCols_one_iff_charFunParityCheck_ne_zero example2H hy]
    rw [← not_iff_not]
    change (vilenkinTransform ξ 3 (fun ω ↦ (vilenkinTransform ξ 3
        (charFunParityCheck example2H) ω) ^ 1) y ≠ 0) ↔ example2CharFunInt y ≠ 0
    rw [hiff, hcf_ne y, example2CharFunInt_def]
    split_ifs <;> simp
  have h2 : Nat.card {u : (Fin 6 → ZMod 3) ⧸ example2Code //
      TauCeti.LinearCode.cosetWeight example2Code u = 2} = 12 := by
    rw [card_cosetWeight_eq_of_two_le_of_linearIndependent (by decide : 3 ≠ 2) hξ
      example2H_isParityCheckMatrix example2H_linearIndependent_row (j := 2) le_rfl]
    have hfilt :
        (@Finset.filter (Fin 3 → ZMod 3)
            (fun y ↦ y ≠ 0 ∧
              vilenkinTransform ξ 3
                (fun ω ↦ (vilenkinTransform ξ 3 (charFunParityCheck example2H) ω) ^ 2) y ≠ 0 ∧
              vilenkinTransform ξ 3
                (fun ω ↦ (vilenkinTransform ξ 3 (charFunParityCheck example2H) ω) ^ (2 - 1)) y = 0)
            (Classical.decPred _) Finset.univ) =
          Finset.univ.filter (fun y : Fin 3 → ZMod 3 ↦
            y ≠ 0 ∧ example2DoubleHatSqInt y ≠ 0 ∧ example2CharFunInt y = 0) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, example2_doubleHat_sq_eq_all hξ y,
        Int.cast_ne_zero]
      constructor
      · rintro ⟨hy, h2n, h1z⟩; exact ⟨hy, h2n, (h1_zero y hy).mp (by simpa using h1z)⟩
      · rintro ⟨hy, h2n, h1z⟩; exact ⟨hy, h2n, by simpa using (h1_zero y hy).mpr h1z⟩
    rw [hfilt]
    decide
  have h3 : Nat.card {u : (Fin 6 → ZMod 3) ⧸ example2Code //
      TauCeti.LinearCode.cosetWeight example2Code u = 3} = 8 := by
    rw [card_cosetWeight_eq_of_two_le_of_linearIndependent (by decide : 3 ≠ 2) hξ
      example2H_isParityCheckMatrix example2H_linearIndependent_row (j := 3) (by decide)]
    have hfilt :
        (@Finset.filter (Fin 3 → ZMod 3)
            (fun y ↦ y ≠ 0 ∧
              vilenkinTransform ξ 3
                (fun ω ↦ (vilenkinTransform ξ 3 (charFunParityCheck example2H) ω) ^ 3) y ≠ 0 ∧
              vilenkinTransform ξ 3
                (fun ω ↦ (vilenkinTransform ξ 3 (charFunParityCheck example2H) ω) ^ (3 - 1)) y = 0)
            (Classical.decPred _) Finset.univ) =
          Finset.univ.filter (fun y : Fin 3 → ZMod 3 ↦
            y ≠ 0 ∧ example2DoubleHatCubeInt y ≠ 0 ∧ example2DoubleHatSqInt y = 0) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, example2_doubleHat_cube_eq_all hξ y,
        example2_doubleHat_sq_eq_all hξ y, Int.cast_ne_zero, Int.cast_eq_zero]
    rw [hfilt]
    decide
  exact ⟨h0, h1, h2, h3⟩

end ExampleTwo

/-! ### 4. Composite-Field Non-Vacuity Checks -/

section CompositeNonVacuity

/-- The `2 × 3` parity-check matrix with columns `![1, 0]`, `![0, 1]`, `![1, 1]` over any field
`F`. -/
def compositeCheckH (F : Type*) [Field F] : Matrix (Fin 2) (Fin 3) F :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1

/-- Definitional expansion of `compositeCheckH`. -/
theorem compositeCheckH_def (F : Type*) [Field F] :
    compositeCheckH F = Matrix.of fun r c ↦ match r, c with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 := by rfl

/-- Entrywise evaluation of `compositeCheckH`. -/
@[simp]
theorem compositeCheckH_apply (F : Type*) [Field F] (r : Fin 2) (c : Fin 3) :
    compositeCheckH F r c = match r, c with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 := by rfl

/-- The `[3, 1]` linear code over `F` checked by `compositeCheckH F`. -/
def compositeCheckCode (F : Type*) [Field F] : TauCeti.LinearCode F (Fin 3) :=
  (compositeCheckH F).checkedBy

/-- Definitional expansion of `compositeCheckCode`. -/
theorem compositeCheckCode_def (F : Type*) [Field F] :
    compositeCheckCode F = (compositeCheckH F).checkedBy := by rfl

/-- `compositeCheckH F` is a parity-check matrix for `compositeCheckCode F`. -/
theorem compositeCheckH_isParityCheckMatrix (F : Type*) [Field F] :
    (compositeCheckCode F).IsParityCheckMatrix (compositeCheckH F) := by
  rw [compositeCheckCode_def]
  exact Matrix.isParityCheckMatrix_checkedBy (compositeCheckH F)

/-- The two rows of `compositeCheckH F` are linearly independent over `F`. -/
theorem compositeCheckH_linearIndependent_row (F : Type*) [Field F] :
    LinearIndependent F (compositeCheckH F).row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply,
    Fin.sum_univ_two, compositeCheckH_apply, mul_one, mul_zero, add_zero, zero_add] at h0 h1
  fin_cases i
  · exact h0
  · exact h1

/-- `compositeCheckCode F` has dimension `1` over `F`, and redundancy `s = 3 - 1 = 2`. -/
theorem compositeCheckCode_finrank (F : Type*) [Field F] :
    Module.finrank F (compositeCheckCode F) = 1 ∧
      2 = Fintype.card (Fin 3) - Module.finrank F (compositeCheckCode F) := by
  have hdim : Module.finrank F (compositeCheckCode F) = 1 := by
    rw [compositeCheckCode_def, Matrix.finrank_checkedBy,
      (compositeCheckH_linearIndependent_row F).rank_matrix, Fintype.card_fin, Fintype.card_fin]
  exact ⟨hdim, by simp [hdim]⟩

/-- `compositeCheckCode F` has full length over every field `F`. -/
theorem compositeCheckCode_isFullLength (F : Type*) [Field F] :
    (compositeCheckCode F).IsFullLength := by
  rw [TauCeti.LinearCode.isFullLength_iff]
  let c : Fin 3 → F := ![1, 1, -1]
  have hc : c ∈ compositeCheckCode F := by
    rw [compositeCheckCode_def, Matrix.mem_checkedBy_iff]
    ext r
    fin_cases r <;>
      simp [c, Matrix.mulVec, dotProduct, Fin.sum_univ_three, compositeCheckH_apply]
  intro j
  fin_cases j
  · exact ⟨c, hc, by simp [c]⟩
  · exact ⟨c, hc, by simp [c]⟩
  · exact ⟨c, hc, by simp [c]⟩

/-- Over any finite field `F` with `2 < |F|`, `compositeCheckCode F` has covering radius `2`. -/
theorem compositeCheckCode_coveringRadius (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < Fintype.card F) :
    TauCeti.coveringRadius (compositeCheckCode F : Set (Fin 3 → F)) = 2 := by
  have hle : TauCeti.coveringRadius (compositeCheckCode F : Set (Fin 3 → F)) ≤ 2 := by
    have hb := TauCeti.LinearCode.coveringRadius_le_card_sub_finrank (compositeCheckCode F)
    rw [Fintype.card_fin, (compositeCheckCode_finrank F).1] at hb
    exact hb
  have hex : ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
    by_contra hnot
    push Not at hnot
    have hsub : (Finset.univ : Finset F) ⊆ ({0, 1} : Finset F) := fun x _ ↦ by
      by_cases hx0 : x = 0
      · simp [hx0]
      · simp [hnot x hx0]
    have hle2 : Fintype.card F ≤ ({0, 1} : Finset F).card :=
      (Finset.card_le_card hsub)
    have hcard2 : ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨a, ha0, ha1⟩ := hex
  let y : Fin 2 → F := ![1, a]
  have hnot1 : ¬ isLinearCombCols (compositeCheckH F) 1 y := by
    rw [isLinearCombCols_one_iff_charFunParityCheck_ne_zero (compositeCheckH F) (fun h0 ↦ by
      have hy0 := congrFun h0 0
      simp [y] at hy0)]
    rw [charFunParityCheck_ne_zero_iff]
    rintro ⟨u, i, hui⟩
    fin_cases i
    · have h1 := congrFun hui 1
      simp [y, compositeCheckH_apply] at h1
      exact ha0 h1.symm
    · have h0 := congrFun hui 0
      simp [y, compositeCheckH_apply] at h0
    · have h0 := congrFun hui 0
      have h1 := congrFun hui 1
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, compositeCheckH_apply, mul_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, y] at h0 h1
      exact ha1 (h0.symm.trans h1).symm
  have hge : 2 ≤ TauCeti.coveringRadius (compositeCheckCode F : Set (Fin 3 → F)) := by
    by_contra hlt
    have hle1 : TauCeti.coveringRadius (compositeCheckCode F : Set (Fin 3 → F)) ≤ 1 := by omega
    have hcomb :=
      (IsParityCheckMatrix.coveringRadius_le_iff_forall_isLinearCombCols_of_linearIndependent
        (compositeCheckH_isParityCheckMatrix F) (compositeCheckH_linearIndependent_row F)).mp
        hle1 y
    exact hnot1 hcomb
  exact le_antisymm hle hge

/-- Finite instance for `GaloisField p n`. -/
noncomputable scoped instance instFintypeGaloisFieldPapers (p n : ℕ) [Fact (Nat.Prime p)] :
    Fintype (GaloisField p n) :=
  Fintype.ofFinite (GaloisField p n)

/-- Classical decidable-equality instance for `GaloisField p n`. -/
noncomputable scoped instance instDecidableEqGaloisFieldPapers (p n : ℕ) [Fact (Nat.Prime p)] :
    DecidableEq (GaloisField p n) :=
  Classical.decEq (GaloisField p n)

/-- Non-vacuity check in characteristic `2`: `GaloisField 2 2` has degree `2` over `ZMod 2`, and
both `coveringRadius_eq_sInf_traceTransform_even` and its `_simplexCols` reduction evaluate to `2`
on `compositeCheckCode (GaloisField 2 2)` with `ζ = -1`. -/
theorem compositeCheckCode_coveringRadius_gf4 :
    Module.finrank (ZMod 2) (GaloisField 2 2) = 2 ∧
      Fintype.card (GaloisField 2 2) = 4 ∧
      TauCeti.coveringRadius
        (compositeCheckCode (GaloisField 2 2) : Set (Fin 3 → GaloisField 2 2)) = 2 ∧
      sInf {j : ℕ | ∀ y : Fin 2 → GaloisField 2 2, y ≠ 0 →
        traceTransform (-1 : ℂ) 2
          (traceEvenPartialSum (-1 : ℂ) (charFunParityCheck (compositeCheckH (GaloisField 2 2))) j)
          y ≠ 0} = 2 ∧
      (∀ {q : ℕ} (α : Fin q ≃ GaloisField 2 2),
        sInf {j : ℕ | ∀ i : Fin (TauCeti.qarySimplexLength q 2),
          traceTransform (-1 : ℂ) 2
            (traceEvenPartialSum (-1 : ℂ)
              (charFunParityCheck (compositeCheckH (GaloisField 2 2))) j)
            ((simplexGenMatrix α 2).col i) ≠ 0} = 2) ∧
      Nonempty (Fin 4 ≃ GaloisField 2 2) := by
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank 2 (by decide)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by decide)]
    norm_num
  have hcov : TauCeti.coveringRadius
      (compositeCheckCode (GaloisField 2 2) : Set (Fin 3 → GaloisField 2 2)) = 2 :=
    compositeCheckCode_coveringRadius (GaloisField 2 2) (by omega)
  have hzeta : IsPrimitiveRoot (-1 : ℂ) 2 :=
    IsPrimitiveRoot.neg_one 0 (by decide : (0 : ℕ) ≠ 2)
  have heven := coveringRadius_eq_sInf_traceTransform_even hzeta
    (compositeCheckH_isParityCheckMatrix (GaloisField 2 2))
    (compositeCheckCode_finrank (GaloisField 2 2)).2
  refine ⟨hfin, hcard, hcov, heven.symm.trans hcov, fun α ↦ ?_,
    ⟨(Fintype.equivFinOfCardEq hcard).symm⟩⟩
  exact (coveringRadius_eq_sInf_traceTransform_even_simplexCols hzeta α
    (compositeCheckH_isParityCheckMatrix (GaloisField 2 2))
    (compositeCheckCode_finrank (GaloisField 2 2)).2).symm.trans hcov

/-- Non-vacuity check in odd composite characteristic `3`: `GaloisField 3 2` has degree `2` over
`ZMod 3`, and both `coveringRadius_eq_sInf_traceTransform_odd` and its `_simplexCols` reduction
evaluate to `2` on `compositeCheckCode (GaloisField 3 2)` with `ζ = exp(2πi/3)`. -/
theorem compositeCheckCode_coveringRadius_gf9 :
    Module.finrank (ZMod 3) (GaloisField 3 2) = 2 ∧
      Fintype.card (GaloisField 3 2) = 9 ∧
      TauCeti.coveringRadius
        (compositeCheckCode (GaloisField 3 2) : Set (Fin 3 → GaloisField 3 2)) = 2 ∧
      sInf {j : ℕ | ∀ y : Fin 2 → GaloisField 3 2, y ≠ 0 →
        traceTransform (Complex.exp (2 * Real.pi * Complex.I / 3)) 3
          (fun ω ↦ (traceTransform (Complex.exp (2 * Real.pi * Complex.I / 3)) 3
            (charFunParityCheck (compositeCheckH (GaloisField 3 2))) ω) ^ j) y ≠ 0} = 2 ∧
      (∀ {q : ℕ} (α : Fin q ≃ GaloisField 3 2),
        sInf {j : ℕ | ∀ i : Fin (TauCeti.qarySimplexLength q 2),
          traceTransform (Complex.exp (2 * Real.pi * Complex.I / 3)) 3
            (fun ω ↦ (traceTransform (Complex.exp (2 * Real.pi * Complex.I / 3)) 3
              (charFunParityCheck (compositeCheckH (GaloisField 3 2))) ω) ^ j)
            ((simplexGenMatrix α 2).col i) ≠ 0} = 2) ∧
      Nonempty (Fin 9 ≃ GaloisField 3 2) := by
  have hfin : Module.finrank (ZMod 3) (GaloisField 3 2) = 2 :=
    GaloisField.finrank 3 (by decide)
  have hcard : Fintype.card (GaloisField 3 2) = 9 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 2 (by decide)]
    norm_num
  have hcov : TauCeti.coveringRadius
      (compositeCheckCode (GaloisField 3 2) : Set (Fin 3 → GaloisField 3 2)) = 2 :=
    compositeCheckCode_coveringRadius (GaloisField 3 2) (by omega)
  have hzeta : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by decide)
  have hodd := coveringRadius_eq_sInf_traceTransform_odd (by decide : 3 ≠ 2) hzeta
    (compositeCheckH_isParityCheckMatrix (GaloisField 3 2))
    (compositeCheckCode_finrank (GaloisField 3 2)).2
  refine ⟨hfin, hcard, hcov, hodd.symm.trans hcov, fun α ↦ ?_,
    ⟨(Fintype.equivFinOfCardEq hcard).symm⟩⟩
  exact (coveringRadius_eq_sInf_traceTransform_odd_simplexCols (by decide : 3 ≠ 2) hzeta α
    (compositeCheckH_isParityCheckMatrix (GaloisField 3 2))
    (compositeCheckCode_finrank (GaloisField 3 2)).2).symm.trans hcov

end CompositeNonVacuity

end Papers.arxiv_2202_12111
