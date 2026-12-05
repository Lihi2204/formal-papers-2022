module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Mancini, "Biderivations of
   low-dimensional Leibniz algebras", arXiv:2209.07892, https://arxiv.org/abs/2209.07892v1, DOI:
   https://doi.org/10.1007/978-3-031-32707-0_8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07892.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Coordinate API, Structure-Constant Verification, and Commutator Characterizations

This module develops the coordinate `@[simp]` API and `RightLeibnizAlgebra` instances for
`TableLeibniz F n c`, proves the explicit equation lemmas, right Leibniz identities, and `Fact`
instances for all sixteen structure-constant tables in `Papers.arxiv_2209_07892.Defs`, and
establishes the basis criterion for derivations (Remark 2.2), adjoint commutator characterizations
(Remark 3.1), and the inner biderivation subalgebra `innerBiderivSubalgebra`.

## Main declarations

- `TableLeibniz.zero_val`, `TableLeibniz.add_val`, `TableLeibniz.neg_val`,
  `TableLeibniz.sub_val`, `TableLeibniz.smul_val`, `TableLeibniz.bracket_val`,
  `TableLeibniz.equivFun_apply`, `TableLeibniz.equivFun_symm_apply`, `TableLeibniz.basis_val`,
  `TableLeibniz.bracket_basis_val`: coordinate simplification lemmas for `TableLeibniz F n c`.
- `TableLeibniz.jacobi_of_table`, `TableLeibniz.rightLeibnizRingOfJacobi`,
  `TableLeibniz.rightLeibnizAlgebraOfJacobi`, `TableLeibniz.instRightLeibnizRing`,
  `TableLeibniz.instRightLeibnizAlgebra`: right Leibniz ring and algebra structures from
  `IsRightLeibnizTable c`.
- `dieudonne1Table_apply` .. `threeDimL15Table_apply`,
  `dieudonne1Table_isRightLeibniz` .. `threeDimL15Table_isRightLeibniz`,
  `instFactDieudonne1Table` .. `instFactThreeDimL15Table`: explicit table equations, right
  Leibniz proofs, and `Fact` instances for `𝔡₁`, 2D `L₁, L₂`, and 3D `L₁`–`L₁₅`.
- `isDerivation_iff_basis`, `isDerivation_iff_comm_rightMul`,
  `isAntiDerivation_iff_comm_rightMul`, `isDerMatrix_iff_comm_adMatrix`,
  `isAntiDerMatrix_iff_comm_adMatrix`, `innerBiderivSubalgebra`,
  `mem_innerBiderivSubalgebra_iff`: basis criterion, commutator characterizations, and inner
  biderivation subalgebra.

## Source correspondence

- `Biderivations_of_low-dimensional_Leibniz_algebras.tex`, lines 149–179 (Remark 2.2):
  `isDerivation_iff_basis`.
- `Biderivations_of_low-dimensional_Leibniz_algebras.tex`, lines 196–228, 308–312, 371–404:
  `innerBiderivSubalgebra`, `mem_innerBiderivSubalgebra_iff`, and structure-constant tables.
- `Biderivations_of_low-dimensional_Leibniz_algebras.tex`, lines 407–425 (Remark 3.1):
  `isDerivation_iff_comm_rightMul`, `isAntiDerivation_iff_comm_rightMul`,
  `isDerMatrix_iff_comm_adMatrix`, `isAntiDerMatrix_iff_comm_adMatrix`.

## Notes

None.
-/

public section

namespace Papers.arxiv_2209_07892

open Finset Matrix

namespace TableLeibniz

section CoordinateAPI

variable {F : Type*} [CommRing F] {n : ℕ} {c : Fin n → Fin n → Fin n → F}

@[simp] theorem zero_val (l : Fin n) : (0 : TableLeibniz F n c).val l = 0 := rfl
@[simp] theorem add_val (x y : TableLeibniz F n c) (l : Fin n) :
    (x + y).val l = x.val l + y.val l := rfl
@[simp] theorem neg_val (x : TableLeibniz F n c) (l : Fin n) :
    (-x).val l = -x.val l := rfl
@[simp] theorem sub_val (x y : TableLeibniz F n c) (l : Fin n) :
    (x - y).val l = x.val l - y.val l := rfl
@[simp] theorem smul_val (r : F) (x : TableLeibniz F n c) (l : Fin n) :
    (r • x).val l = r * x.val l := rfl
@[simp] theorem bracket_val (x y : TableLeibniz F n c) (l : Fin n) :
    ⁅x, y⁆.val l = ∑ i : Fin n, ∑ j : Fin n, x.val i * y.val j * c i j l := rfl
@[simp] theorem equivFun_apply (x : TableLeibniz F n c) : equivFun x = x.val := rfl
@[simp] theorem equivFun_symm_apply (c : Fin n → Fin n → Fin n → F) (v : Fin n → F) :
    (equivFun (c := c)).symm v = ⟨v⟩ := rfl
@[simp] theorem basis_val (i l : Fin n) :
    (basis c i).val l = if l = i then 1 else 0 := by
  rw [basis_def]
  simp [Pi.basisFun_apply, Pi.single_apply]
theorem bracket_basis_val (i j l : Fin n) :
    ⁅basis c i, basis c j⁆.val l = c i j l := by
  simp

/-- Right Leibniz identity on `TableLeibniz F n c` from `IsRightLeibnizTable c`. -/
theorem jacobi_of_table (hc : IsRightLeibnizTable c) (x y z : TableLeibniz F n c) :
    ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆ := by
  ext l
  simp only [sub_val, bracket_val]
  have h1 :
      (∑ i, ∑ m, x.val i * (∑ j, ∑ k, y.val j * z.val k * c j k m) * c i m l) =
        ∑ i, ∑ j, ∑ k, x.val i * y.val j * z.val k * ∑ m, c j k m * c i m l := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  have h2 :
      (∑ m, ∑ k, (∑ i, ∑ j, x.val i * y.val j * c i j m) * z.val k * c m k l) =
        ∑ i, ∑ j, ∑ k, x.val i * y.val j * z.val k * ∑ m, c i j m * c m k l := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      rw [Finset.sum_comm]; arg 2; ext k; rw [Finset.sum_comm]; arg 2; ext i; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun m _ ↦ by ring
  have h3 :
      (∑ m, ∑ j, (∑ i, ∑ k, x.val i * z.val k * c i k m) * y.val j * c m j l) =
        ∑ i, ∑ j, ∑ k, x.val i * y.val j * z.val k * ∑ m, c i k m * c m j l := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      rw [Finset.sum_comm]; arg 2; ext j; rw [Finset.sum_comm]; arg 2; ext i; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  rw [h1, h2, h3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hc i j k l]; ring

/-- Constructs a `RightLeibnizRing` instance from `IsRightLeibnizTable c`. -/
@[expose, instance_reducible]
def rightLeibnizRingOfJacobi (hc : IsRightLeibnizTable c) :
    RightLeibnizRing (TableLeibniz F n c) where
  toAddCommGroup := TableLeibniz.instAddCommGroup
  toBracket := TableLeibniz.instBracket
  add_lie _ _ _ := by ext l; simp only [bracket_val, add_val, add_mul, Finset.sum_add_distrib]
  lie_add _ _ _ := by
    ext l; simp only [bracket_val, add_val, mul_add, add_mul, Finset.sum_add_distrib]
  lie_leibniz := jacobi_of_table hc

/-- Constructs a `RightLeibnizAlgebra F` instance from `IsRightLeibnizTable c`. -/
@[expose, instance_reducible]
def rightLeibnizAlgebraOfJacobi (hc : IsRightLeibnizTable c) :
    @RightLeibnizAlgebra F (TableLeibniz F n c) _ (rightLeibnizRingOfJacobi hc) :=
  let _ : RightLeibnizRing (TableLeibniz F n c) := rightLeibnizRingOfJacobi hc
  { toModule := TableLeibniz.instModule
    smul_lie := fun r x y ↦ by
      ext l; simp only [bracket_val, smul_val, mul_assoc, Finset.mul_sum]
    lie_smul := fun r x y ↦ by
      ext l; simp only [bracket_val, smul_val, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }

instance instRightLeibnizRing [Fact (IsRightLeibnizTable c)] :
    RightLeibnizRing (TableLeibniz F n c) :=
  rightLeibnizRingOfJacobi Fact.out

instance instRightLeibnizAlgebra [Fact (IsRightLeibnizTable c)] :
    RightLeibnizAlgebra F (TableLeibniz F n c) :=
  rightLeibnizAlgebraOfJacobi Fact.out

end CoordinateAPI

end TableLeibniz

section AlgebraTableEquations

theorem dieudonne1Table_apply (F : Type*) [Zero F] [One F] [Neg F] (i j l : Fin 4) :
    dieudonne1Table F i j l =
      if l = 3 then
        if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
        else if i = 2 ∧ j = 0 then -1
        else 0
      else 0 := rfl

theorem twoDimL1Table_apply (F : Type*) [Zero F] [One F] (i j l : Fin 2) :
    twoDimL1Table F i j l = if i = 1 ∧ j = 1 ∧ l = 0 then 1 else 0 := rfl

theorem twoDimL2Table_apply (F : Type*) [Zero F] [One F] (i j l : Fin 2) :
    twoDimL2Table F i j l =
      if (i = 0 ∧ j = 1 ∧ l = 0) ∨ (i = 1 ∧ j = 1 ∧ l = 0) then 1 else 0 := rfl

theorem threeDimL1Table_apply (F : Type*) [Zero F] [One F] [Neg F] [OfNat F 2] (i j l : Fin 3) :
    threeDimL1Table F i j l =
      if i = 0 ∧ j = 2 ∧ l = 0 then -2
      else if i = 1 ∧ j = 1 ∧ l = 0 then 1
      else if i = 2 ∧ j = 1 ∧ l = 1 then 1
      else if i = 1 ∧ j = 2 ∧ l = 1 then -1
      else 0 := rfl

theorem threeDimL2Table_apply (F : Type*) [Zero F] [One F] [Neg F] (α : F) (i j l : Fin 3) :
    threeDimL2Table F α i j l =
      if i = 0 ∧ j = 2 ∧ l = 0 then α
      else if i = 2 ∧ j = 1 ∧ l = 1 then 1
      else if i = 1 ∧ j = 2 ∧ l = 1 then -1
      else 0 := rfl

theorem threeDimL3Table_apply (F : Type*) [Zero F] [One F] [Neg F] (i j l : Fin 3) :
    threeDimL3Table F i j l =
      if i = 2 ∧ j = 1 ∧ l = 1 then 1
      else if i = 1 ∧ j = 2 ∧ l = 1 then -1
      else if i = 2 ∧ j = 2 ∧ l = 0 then -1
      else 0 := rfl

theorem threeDimL4Table_apply (F : Type*) [Zero F] [One F] (i j l : Fin 3) :
    threeDimL4Table F i j l =
      if (i = 1 ∧ j = 1 ∧ l = 0) ∨ (i = 2 ∧ j = 2 ∧ l = 0) then 1 else 0 := rfl

theorem threeDimL5Table_apply (F : Type*) [Zero F] [One F] [Neg F] (i j l : Fin 3) :
    threeDimL5Table F i j l =
      if i = 1 ∧ j = 1 ∧ l = 0 then 1
      else if i = 2 ∧ j = 2 ∧ l = 0 then -1
      else 0 := rfl

theorem threeDimL7Table_apply (F : Type*) [Zero F] [One F] (α : F) (i j l : Fin 3) :
    threeDimL7Table F α i j l =
      if (i = 1 ∧ j = 1 ∧ l = 0) ∨ (i = 1 ∧ j = 2 ∧ l = 0) then 1
      else if i = 2 ∧ j = 2 ∧ l = 0 then α
      else 0 := rfl

theorem threeDimL8Table_apply (F : Type*) [Zero F] [One F] (i j l : Fin 3) :
    threeDimL8Table F i j l = if i = 1 ∧ j = 2 ∧ l = 0 then 1 else 0 := rfl

theorem threeDimL9Table_apply (F : Type*) [Zero F] [One F] (i j l : Fin 3) :
    threeDimL9Table F i j l =
      if (i = 0 ∧ j = 2 ∧ l = 1) ∨ (i = 1 ∧ j = 2 ∧ l = 0) then 1 else 0 := rfl

theorem threeDimL10Table_apply (F : Type*) [Zero F] [One F] [Neg F] (i j l : Fin 3) :
    threeDimL10Table F i j l =
      if i = 0 ∧ j = 2 ∧ l = 1 then 1
      else if i = 1 ∧ j = 2 ∧ l = 0 then -1
      else 0 := rfl

theorem threeDimL12Table_apply (F : Type*) [Zero F] [One F] (α : F) (i j l : Fin 3) :
    threeDimL12Table F α i j l =
      if i = 0 ∧ j = 2 ∧ l = 1 then 1
      else if i = 1 ∧ j = 2 ∧ l = 0 then α
      else if i = 1 ∧ j = 2 ∧ l = 1 then 1
      else 0 := rfl

theorem threeDimL13Table_apply (F : Type*) [Zero F] [One F] (i j l : Fin 3) :
    threeDimL13Table F i j l =
      if (i = 0 ∧ j = 2 ∧ l = 0) ∨ (i = 1 ∧ j = 2 ∧ l = 1) then 1 else 0 := rfl

theorem threeDimL14Table_apply (F : Type*) [Zero F] [One F] (i j l : Fin 3) :
    threeDimL14Table F i j l =
      if (i = 0 ∧ j = 2 ∧ l = 1) ∨ (i = 2 ∧ j = 2 ∧ l = 0) then 1 else 0 := rfl

theorem threeDimL15Table_apply (F : Type*) [Zero F] [One F] (i j l : Fin 3) :
    threeDimL15Table F i j l =
      if (i = 0 ∧ j = 2 ∧ l = 0) ∨ (i = 0 ∧ j = 2 ∧ l = 1) ∨ (i = 2 ∧ j = 2 ∧ l = 0) then 1
      else 0 := rfl

end AlgebraTableEquations

section AlgebraTableVerification

variable (F : Type*) [CommRing F]

theorem dieudonne1Table_isRightLeibniz : IsRightLeibnizTable (dieudonne1Table F) := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [dieudonne1Table_apply, Fin.sum_univ_four]

theorem twoDimL1Table_isRightLeibniz : IsRightLeibnizTable (twoDimL1Table F) := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [twoDimL1Table_apply]

theorem twoDimL2Table_isRightLeibniz : IsRightLeibnizTable (twoDimL2Table F) := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [twoDimL2Table_apply]

theorem threeDimL1Table_isRightLeibniz : IsRightLeibnizTable (threeDimL1Table F) := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [threeDimL1Table_apply] <;> ring

theorem threeDimL2Table_isRightLeibniz (α : F) : IsRightLeibnizTable (threeDimL2Table F α) := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [threeDimL2Table_apply]

theorem threeDimL3Table_isRightLeibniz : IsRightLeibnizTable (threeDimL3Table F) := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [threeDimL3Table_apply]

theorem threeDimL4Table_isRightLeibniz : IsRightLeibnizTable (threeDimL4Table F) := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [threeDimL4Table_apply]

theorem threeDimL5Table_isRightLeibniz : IsRightLeibnizTable (threeDimL5Table F) := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [threeDimL5Table_apply]

theorem threeDimL7Table_isRightLeibniz (α : F) : IsRightLeibnizTable (threeDimL7Table F α) := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [threeDimL7Table_apply, Fin.sum_univ_three]

theorem threeDimL8Table_isRightLeibniz : IsRightLeibnizTable (threeDimL8Table F) := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [threeDimL8Table_apply]

theorem threeDimL9Table_isRightLeibniz : IsRightLeibnizTable (threeDimL9Table F) := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [threeDimL9Table_apply]

theorem threeDimL10Table_isRightLeibniz : IsRightLeibnizTable (threeDimL10Table F) := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [threeDimL10Table_apply]

theorem threeDimL12Table_isRightLeibniz (α : F) : IsRightLeibnizTable (threeDimL12Table F α) := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [threeDimL12Table_apply]

theorem threeDimL13Table_isRightLeibniz : IsRightLeibnizTable (threeDimL13Table F) := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [threeDimL13Table_apply]

theorem threeDimL14Table_isRightLeibniz : IsRightLeibnizTable (threeDimL14Table F) := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [threeDimL14Table_apply]

theorem threeDimL15Table_isRightLeibniz : IsRightLeibnizTable (threeDimL15Table F) := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [threeDimL15Table_apply]

instance instFactDieudonne1Table : Fact (IsRightLeibnizTable (dieudonne1Table F)) :=
  ⟨dieudonne1Table_isRightLeibniz F⟩
instance instFactTwoDimL1Table : Fact (IsRightLeibnizTable (twoDimL1Table F)) :=
  ⟨twoDimL1Table_isRightLeibniz F⟩
instance instFactTwoDimL2Table : Fact (IsRightLeibnizTable (twoDimL2Table F)) :=
  ⟨twoDimL2Table_isRightLeibniz F⟩
instance instFactThreeDimL1Table : Fact (IsRightLeibnizTable (threeDimL1Table F)) :=
  ⟨threeDimL1Table_isRightLeibniz F⟩
instance instFactThreeDimL2Table (α : F) : Fact (IsRightLeibnizTable (threeDimL2Table F α)) :=
  ⟨threeDimL2Table_isRightLeibniz F α⟩
instance instFactThreeDimL3Table : Fact (IsRightLeibnizTable (threeDimL3Table F)) :=
  ⟨threeDimL3Table_isRightLeibniz F⟩
instance instFactThreeDimL4Table : Fact (IsRightLeibnizTable (threeDimL4Table F)) :=
  ⟨threeDimL4Table_isRightLeibniz F⟩
instance instFactThreeDimL5Table : Fact (IsRightLeibnizTable (threeDimL5Table F)) :=
  ⟨threeDimL5Table_isRightLeibniz F⟩
instance instFactThreeDimL7Table (α : F) : Fact (IsRightLeibnizTable (threeDimL7Table F α)) :=
  ⟨threeDimL7Table_isRightLeibniz F α⟩
instance instFactThreeDimL8Table : Fact (IsRightLeibnizTable (threeDimL8Table F)) :=
  ⟨threeDimL8Table_isRightLeibniz F⟩
instance instFactThreeDimL9Table : Fact (IsRightLeibnizTable (threeDimL9Table F)) :=
  ⟨threeDimL9Table_isRightLeibniz F⟩
instance instFactThreeDimL10Table : Fact (IsRightLeibnizTable (threeDimL10Table F)) :=
  ⟨threeDimL10Table_isRightLeibniz F⟩
instance instFactThreeDimL12Table (α : F) : Fact (IsRightLeibnizTable (threeDimL12Table F α)) :=
  ⟨threeDimL12Table_isRightLeibniz F α⟩
instance instFactThreeDimL13Table : Fact (IsRightLeibnizTable (threeDimL13Table F)) :=
  ⟨threeDimL13Table_isRightLeibniz F⟩
instance instFactThreeDimL14Table : Fact (IsRightLeibnizTable (threeDimL14Table F)) :=
  ⟨threeDimL14Table_isRightLeibniz F⟩
instance instFactThreeDimL15Table : Fact (IsRightLeibnizTable (threeDimL15Table F)) :=
  ⟨threeDimL15Table_isRightLeibniz F⟩

end AlgebraTableVerification

section AbstractProperties

variable {R : Type*} {A : Type*} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- Remark 2.2: An `R`-linear endomorphism `f` of `A` is a derivation iff it satisfies the
derivation identity on all pairs of elements of a basis `b`. -/
theorem isDerivation_iff_basis {ι : Type*} (b : Module.Basis ι R A) (f : A →ₗ[R] A) :
    (∀ x y : A, f ⁅x, y⁆ = ⁅f x, y⁆ + ⁅x, f y⁆) ↔
      ∀ i j : ι, f ⁅b i, b j⁆ = ⁅f (b i), b j⁆ + ⁅b i, f (b j)⁆ :=
  ⟨fun hf i j ↦ hf (b i) (b j), fun h ↦ (RightLeibnizDerivation.ofBasis b f h).leibniz'⟩

/-- Remark 3.1: `f` is a derivation iff `[f, rightMul y] = rightMul (f y)` for every `y`. -/
theorem isDerivation_iff_comm_rightMul (f : A →ₗ[R] A) :
    (∀ x y : A, f ⁅x, y⁆ = ⁅f x, y⁆ + ⁅x, f y⁆) ↔
      ∀ y : A,
        f.comp (RightLeibnizAlgebra.rightMul R A y) -
          (RightLeibnizAlgebra.rightMul R A y).comp f =
          RightLeibnizAlgebra.rightMul R A (f y) := by
  constructor
  · intro hf y; ext x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, RightLeibnizAlgebra.rightMul_apply]
    rw [hf x y, add_sub_cancel_left]
  · intro hcomm x y
    have h := LinearMap.congr_fun (hcomm y) x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, RightLeibnizAlgebra.rightMul_apply] at h
    rw [add_comm]; exact eq_add_of_sub_eq h

/-- Remark 3.1: `f` is an anti-derivation iff `[f, rightMul y] = -leftMul (f y)` for all `y`. -/
theorem isAntiDerivation_iff_comm_rightMul (f : A →ₗ[R] A) :
    (∀ x y : A, f ⁅x, y⁆ = ⁅f x, y⁆ - ⁅f y, x⁆) ↔
      ∀ y : A,
        f.comp (RightLeibnizAlgebra.rightMul R A y) -
          (RightLeibnizAlgebra.rightMul R A y).comp f =
          -RightLeibnizAlgebra.leftMul R A (f y) := by
  constructor
  · intro hf y; ext x
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      RightLeibnizAlgebra.rightMul_apply, RightLeibnizAlgebra.leftMul_apply]
    rw [hf x y, sub_sub_cancel_left]
  · intro hcomm x y
    have h := LinearMap.congr_fun (hcomm y) x
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      RightLeibnizAlgebra.rightMul_apply, RightLeibnizAlgebra.leftMul_apply] at h
    rw [sub_eq_add_neg, add_comm]; exact eq_add_of_sub_eq h

end AbstractProperties

section MatrixCommutators

variable {F : Type*} [CommRing F] {n : ℕ}

/-- Remark 3.1: `IsDerMatrix c M` iff `[M, ad_{e_j}] = ad_{M e_j}` for every `j`. -/
theorem isDerMatrix_iff_comm_adMatrix (c : Fin n → Fin n → Fin n → F)
    (M : Matrix (Fin n) (Fin n) F) :
    IsDerMatrix c M ↔
      ∀ j : Fin n,
        M * adMatrix c j - adMatrix c j * M =
          ∑ m : Fin n, M m j • adMatrix c m := by
  constructor
  · intro hM j; ext l i
    simp only [Matrix.sub_apply, Matrix.mul_apply, adMatrix_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : (∑ m, M l m * c i j m) = ∑ m, c i j m * M l m :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h2 : (∑ m, c m j l * M m i) = ∑ m, M m i * c m j l :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h1, h2, hM i j l]; ring
  · intro hcomm i j l
    have h := congrFun (congrFun (hcomm j) l) i
    simp only [Matrix.sub_apply, Matrix.mul_apply, adMatrix_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
    have h1 : (∑ m, c i j m * M l m) = ∑ m, M l m * c i j m :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h2 : (∑ m, M m i * c m j l) = ∑ m, c m j l * M m i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h1, h2, add_comm]; exact eq_add_of_sub_eq h

/-- Remark 3.1: `IsAntiDerMatrix c N` iff `[N, ad_{e_j}] = -Ad_{N e_j}` for every `j`. -/
theorem isAntiDerMatrix_iff_comm_adMatrix (c : Fin n → Fin n → Fin n → F)
    (N : Matrix (Fin n) (Fin n) F) :
    IsAntiDerMatrix c N ↔
      ∀ j : Fin n,
        N * adMatrix c j - adMatrix c j * N =
          -∑ m : Fin n, N m j • adLeftMatrix c m := by
  constructor
  · intro hN j; ext l i
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, adMatrix_apply,
      adLeftMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : (∑ m, N l m * c i j m) = ∑ m, c i j m * N l m :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h2 : (∑ m, c m j l * N m i) = ∑ m, N m i * c m j l :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h1, h2, hN i j l]; ring
  · intro hcomm i j l
    have h := congrFun (congrFun (hcomm j) l) i
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, adMatrix_apply,
      adLeftMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
    have h1 : (∑ m, c i j m * N l m) = ∑ m, N l m * c i j m :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h2 : (∑ m, N m i * c m j l) = ∑ m, c m j l * N m i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h1, h2, sub_eq_add_neg, add_comm]; exact eq_add_of_sub_eq h

end MatrixCommutators

section InnerBiderivSubalgebra

/-- The subalgebra of inner biderivations `{innerBideriv R A x | x ∈ A}` inside
`RightLeibnizBiderivation R A`. -/
@[expose]
def innerBiderivSubalgebra (R : Type*) (A : Type*) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] :
    RightLeibnizSubalgebra R (RightLeibnizBiderivation R A) :=
  RightLeibnizSubalgebra.map (RightLeibnizAlgebra.innerBideriv R A) ⊤

@[simp] theorem mem_innerBiderivSubalgebra_iff {R : Type*} {A : Type*} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] {b : RightLeibnizBiderivation R A} :
    b ∈ innerBiderivSubalgebra R A ↔ ∃ x : A, RightLeibnizAlgebra.innerBideriv R A x = b := by
  simp [innerBiderivSubalgebra]

end InnerBiderivSubalgebra

end Papers.arxiv_2209_07892
