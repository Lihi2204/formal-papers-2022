module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
U. A. Rozikov, M. V. Velasco, and B. A. Narkuziev,
"Classification in a rotational flow of two-dimensional algebras", arXiv:2204.13910v3 (2024-01-18),
https://arxiv.org/abs/2204.13910. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cubic Matrices, Flows of Algebras, and the Two-Dimensional Rotational Flow

Algebraic carriers and definitions for cubic matrices, finite-dimensional non-associative algebras
defined by cubic matrices of structure constants, the `m = 2` bridge to
`TwoDimAlgebra.StructMatrix`, flows of algebras, and the two-dimensional rotational flow with its
distinguished special matrices.

## Main declarations

- `CubicMatrix`, `CubicMatrix.basisMatrix`, `CubicMatrix.eq_sum_basisMatrix`,
  `CubicMatrix.assocMul`, `CubicMatrix.typeCMul`
- `CubicMatrix.Alg`, `CubicMatrix.stdBasis`, `CubicMatrix.finrank_alg`,
  `CubicMatrix.stdBasis_mul_stdBasis`, `CubicMatrix.isCommutative_alg_iff`
- `CubicMatrix.toStructMatrix`, `CubicMatrix.ofStructMatrix`,
  `CubicMatrix.toStructMatrix_ofStructMatrix`, `CubicMatrix.ofStructMatrix_toStructMatrix`,
  `CubicMatrix.toStructMatrixAlgEquiv`
- `CubicMatrix.IsFlowOfAlgebras`, `CubicMatrix.IsTimeHomogeneous`
- `RotationalFlow.rotMatrix2x2`, `RotationalFlow.rotCubicMatrix`, `RotationalFlow.rotFlow`,
  `RotationalFlow.rotStructMatrix`, `RotationalFlow.matA1`, `RotationalFlow.matANeg1`,
  `RotationalFlow.matA0Pos`, `RotationalFlow.matA0Neg`, `RotationalFlow.matACosPos`,
  `RotationalFlow.matACosNeg`, `RotationalFlow.matA2`, `RotationalFlow.matANeg2`, and special
  angle/parameter identities

## Source correspondence

- `RVN_Class_flow.tex` (`arXiv:2204.13910v3`):
  Section 1.1 and `\eqref{1.1}` (`CubicMatrix`, `basisMatrix`, `eq_sum_basisMatrix`, `assocMul`),
  Section 1.2 and `\eqref{1.2}` (`toStructMatrix`, `ofStructMatrix`, `toStructMatrixAlgEquiv`),
  Section 1.3, Definitions 1-2, and `\eqref{Chapman-Kolmogorov}` (`IsFlowOfAlgebras`,
  `IsTimeHomogeneous`), Section 2, `\eqref{multC}`, `\eqref{2.4}`, `\eqref{2.5}`, and distinguished
  matrices (`typeCMul`, `RotationalFlow.*`).
-/

@[expose] public section

namespace Papers.arxiv_2204_13910

/-- An `m × m × m` cubic matrix with entries in `R`. -/
@[ext]
structure CubicMatrix (R : Type*) (m : ℕ) where
  /-- The `(i, j, k)` entry of the cubic matrix. -/
  entry : Fin m → Fin m → Fin m → R

namespace CubicMatrix

/-! ### Vector-space structure, basis matrices, and cubic multiplications -/

section VectorSpace
variable {R : Type*} {m : ℕ}

/-- Zero cubic matrix. -/
instance [Zero R] : Zero (CubicMatrix R m) := ⟨⟨fun _ _ _ ↦ 0⟩⟩
/-- Entrywise addition of cubic matrices. -/
instance [Add R] : Add (CubicMatrix R m) := ⟨fun A B ↦ ⟨fun i j k ↦ A.entry i j k + B.entry i j k⟩⟩
/-- Entrywise negation of a cubic matrix. -/
instance [Neg R] : Neg (CubicMatrix R m) := ⟨fun A ↦ ⟨fun i j k ↦ -A.entry i j k⟩⟩
/-- Entrywise subtraction of cubic matrices. -/
instance [Sub R] : Sub (CubicMatrix R m) := ⟨fun A B ↦ ⟨fun i j k ↦ A.entry i j k - B.entry i j k⟩⟩
/-- Entrywise scalar multiplication on cubic matrices. -/
instance [Mul R] : SMul R (CubicMatrix R m) := ⟨fun r A ↦ ⟨fun i j k ↦ r * A.entry i j k⟩⟩

section EntryAPI
variable (r : R) (A B : CubicMatrix R m) (i j k : Fin m)
@[simp, grind =] theorem zero_entry [Zero R] : (0 : CubicMatrix R m).entry i j k = 0 := rfl
@[simp, grind =] theorem add_entry [Add R] :
    (A + B).entry i j k = A.entry i j k + B.entry i j k := rfl
@[simp, grind =] theorem neg_entry [Neg R] : (-A).entry i j k = -A.entry i j k := rfl
@[simp, grind =] theorem sub_entry [Sub R] :
    (A - B).entry i j k = A.entry i j k - B.entry i j k := rfl
@[simp, grind =] theorem smul_entry [Mul R] : (r • A).entry i j k = r * A.entry i j k := rfl
end EntryAPI

/-- Additive commutative monoid structure on `CubicMatrix R m`. -/
instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (CubicMatrix R m) where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  nsmul := nsmulRec
  add_comm _ _ := by ext; simp [add_comm]

/-- Additive commutative group structure on `CubicMatrix R m`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (CubicMatrix R m) where
  neg_add_cancel _ := by ext; simp
  sub_eq_add_neg _ _ := by ext; simp [sub_eq_add_neg]
  zsmul := zsmulRec

/-- Entrywise evaluation of a finite sum of cubic matrices. -/
@[simp, grind =] theorem sum_entry [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → CubicMatrix R m) (i j k : Fin m) :
    (∑ x ∈ s, f x).entry i j k = ∑ x ∈ s, (f x).entry i j k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- `R`-module structure on `CubicMatrix R m`. -/
instance instModule [CommRing R] : Module R (CubicMatrix R m) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [mul_add]
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp

end VectorSpace

section BasisAndMul
variable {R : Type*} {m : ℕ}

/-- The cubic basis matrix `E_{ijk}` having `1` at `(i, j, k)` and `0` elsewhere. -/
def basisMatrix [Zero R] [One R] (i j k : Fin m) : CubicMatrix R m where
  entry i' j' k' := if i' = i ∧ j' = j ∧ k' = k then 1 else 0

@[simp, grind =] theorem basisMatrix_entry [Zero R] [One R] (i j k i' j' k' : Fin m) :
    (basisMatrix (R := R) i j k).entry i' j' k' =
      if i' = i ∧ j' = j ∧ k' = k then 1 else 0 := rfl

/-- Unique expansion of a cubic matrix in the basis `basisMatrix i j k`. -/
theorem eq_sum_basisMatrix [CommRing R] (Q : CubicMatrix R m) :
    Q = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, Q.entry i j k • basisMatrix i j k := by
  ext i' j' k'
  simp only [sum_entry, smul_entry, basisMatrix_entry, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i' (fun i _ hi ↦ by simp [hi.symm]) (by simp),
    Finset.sum_eq_single j' (fun j _ hj ↦ by simp [hj.symm]) (by simp),
    Finset.sum_eq_single k' (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
  simp

/-- Associative cubic matrix multiplication `A *ₐ B` determined by `a : Fin m → Fin m → Fin m`. -/
def assocMul [Semiring R] (a : Fin m → Fin m → Fin m)
    (A B : CubicMatrix R m) : CubicMatrix R m where
  entry i p r := ∑ j : Fin m, ∑ n : Fin m,
    if a j n = p then ∑ k : Fin m, A.entry i j k * B.entry k n r else 0

theorem assocMul_def [Semiring R] (a : Fin m → Fin m → Fin m) (A B : CubicMatrix R m) :
    A.assocMul a B = ⟨fun i p r ↦ ∑ j : Fin m, ∑ n : Fin m,
      if a j n = p then ∑ k : Fin m, A.entry i j k * B.entry k n r else 0⟩ := rfl

@[simp, grind =] theorem assocMul_entry [Semiring R] (a : Fin m → Fin m → Fin m)
    (A B : CubicMatrix R m) (i p r : Fin m) :
    (A.assocMul a B).entry i p r = ∑ j : Fin m, ∑ n : Fin m,
      if a j n = p then ∑ k : Fin m, A.entry i j k * B.entry k n r else 0 := rfl
@[simp, grind =] theorem zero_assocMul [Semiring R] (a : Fin m → Fin m → Fin m)
    (B : CubicMatrix R m) : (0 : CubicMatrix R m).assocMul a B = 0 := by ext; simp
@[simp, grind =] theorem assocMul_zero [Semiring R] (a : Fin m → Fin m → Fin m)
    (A : CubicMatrix R m) : A.assocMul a 0 = 0 := by ext; simp

/-- Basis multiplication law for `assocMul`. -/
@[simp, grind =] theorem basisMatrix_assocMul_basisMatrix [Semiring R] (a : Fin m → Fin m → Fin m)
    (i j k l n r : Fin m) :
    (basisMatrix (R := R) i j k).assocMul a (basisMatrix l n r) =
      if k = l then basisMatrix i (a j n) r else 0 := by
  ext i' p' r'
  simp only [assocMul_entry, basisMatrix_entry]
  rw [Finset.sum_eq_single j (fun j' _ hj ↦ by simp [hj]) (by simp),
    Finset.sum_eq_single n (fun n' _ hn ↦ by simp [hn]) (by simp)]
  by_cases hkl : k = l
  · subst hkl
    rw [Finset.sum_eq_single k (fun k' _ hk ↦ by simp [hk]) (by simp)]
    by_cases ha : a j n = p'
    · by_cases hi : i' = i <;> by_cases hr : r' = r <;> simp [ha, hi, hr]
    · simp only [ha, ↓reduceIte, basisMatrix_entry]
      split_ifs with h1
      · exact (ha h1.2.1.symm).elim
      · rfl
  · simp only [hkl, ↓reduceIte, zero_entry]
    split_ifs <;> try rfl
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    by_cases hk : k' = k <;> simp [hk, hkl]

/-- Type `C` multiplication of cubic matrices:
`(A.typeCMul B).entry i j r = ∑ k, A.entry i j k * B.entry k j r`. -/
def typeCMul [Semiring R] (A B : CubicMatrix R m) : CubicMatrix R m where
  entry i j r := ∑ k : Fin m, A.entry i j k * B.entry k j r

theorem typeCMul_def [Semiring R] (A B : CubicMatrix R m) :
    A.typeCMul B = ⟨fun i j r ↦ ∑ k : Fin m, A.entry i j k * B.entry k j r⟩ := rfl
@[simp, grind =] theorem typeCMul_entry [Semiring R] (A B : CubicMatrix R m) (i j r : Fin m) :
    (A.typeCMul B).entry i j r = ∑ k : Fin m, A.entry i j k * B.entry k j r := rfl
@[simp, grind =] theorem zero_typeCMul [Semiring R] (B : CubicMatrix R m) :
    (0 : CubicMatrix R m).typeCMul B = 0 := by ext; simp
@[simp, grind =] theorem typeCMul_zero [Semiring R] (A : CubicMatrix R m) :
    A.typeCMul 0 = 0 := by ext; simp

/-- Basis multiplication law for `typeCMul`. -/
@[simp, grind =] theorem basisMatrix_typeCMul_basisMatrix [Semiring R] (i j k l n r : Fin m) :
    (basisMatrix (R := R) i j k).typeCMul (basisMatrix l n r) =
      if k = l ∧ j = n then basisMatrix i j r else 0 := by
  ext i' j' r'
  simp only [typeCMul_entry, basisMatrix_entry]
  by_cases h : k = l ∧ j = n
  · rcases h with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single k (fun k' _ hk ↦ by simp [hk]) (by simp)]
    by_cases hi : i' = i <;> by_cases hj : j' = j <;> by_cases hr : r' = r <;> simp [hi, hj, hr]
  · simp only [h, ↓reduceIte, zero_entry]
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    split_ifs with h1 h2
    · exact (h ⟨h1.2.2.symm.trans h2.1, h1.2.1.symm.trans h2.2.1⟩).elim
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _

end BasisAndMul

/-! ### Non-associative algebra determined by a cubic matrix -/

/-- The `m`-dimensional non-associative algebra carrier associated to a cubic matrix `Q`. -/
@[ext]
structure Alg {R : Type*} {m : ℕ} (Q : CubicMatrix R m) where
  /-- Coordinate vector with respect to the standard basis. -/
  coords : Fin m → R

section AlgSection
variable {R : Type*} {m : ℕ} [CommRing R] (Q : CubicMatrix R m)

/-- Zero element of `Q.Alg`. -/
instance instZeroAlg : Zero Q.Alg := ⟨⟨fun _ ↦ 0⟩⟩
/-- Addition on `Q.Alg`. -/
instance instAddAlg : Add Q.Alg := ⟨fun u v ↦ ⟨fun i ↦ u.coords i + v.coords i⟩⟩
/-- Negation on `Q.Alg`. -/
instance instNegAlg : Neg Q.Alg := ⟨fun u ↦ ⟨fun i ↦ -u.coords i⟩⟩
/-- Subtraction on `Q.Alg`. -/
instance instSubAlg : Sub Q.Alg := ⟨fun u v ↦ ⟨fun i ↦ u.coords i - v.coords i⟩⟩
/-- Bilinear multiplication on `Q.Alg` determined by `Q`. -/
instance instMulAlg : Mul Q.Alg :=
  ⟨fun u v ↦ ⟨fun r ↦ ∑ i : Fin m, ∑ j : Fin m, u.coords i * v.coords j * Q.entry i j r⟩⟩
/-- Scalar multiplication by `R` on `Q.Alg`. -/
instance instSMulAlg : SMul R Q.Alg := ⟨fun a u ↦ ⟨fun i ↦ a * u.coords i⟩⟩

section CoordsAPI
variable (a : R) (u v : Q.Alg) (i : Fin m)
@[simp, grind =] theorem zero_coords : (0 : Q.Alg).coords i = 0 := rfl
@[simp, grind =] theorem add_coords : (u + v).coords i = u.coords i + v.coords i := rfl
@[simp, grind =] theorem neg_coords : (-u).coords i = -u.coords i := rfl
@[simp, grind =] theorem sub_coords : (u - v).coords i = u.coords i - v.coords i := rfl
@[simp, grind =] theorem smul_coords : (a • u).coords i = a * u.coords i := rfl
@[simp, grind =] theorem mul_coords :
    (u * v).coords i = ∑ j : Fin m, ∑ k : Fin m, u.coords j * v.coords k * Q.entry j k i := rfl
end CoordsAPI

/-- Non-unital non-associative ring structure on `Q.Alg`. -/
instance instNonUnitalNonAssocRingAlg : NonUnitalNonAssocRing Q.Alg where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm _ _ := by ext; simp [add_comm]
  neg_add_cancel _ := by ext; simp
  sub_eq_add_neg _ _ := by ext; simp [sub_eq_add_neg]
  left_distrib _ _ _ := by ext; simp [mul_add, add_mul, Finset.sum_add_distrib]
  right_distrib _ _ _ := by ext; simp [add_mul, Finset.sum_add_distrib]
  zero_mul _ := by ext; simp
  mul_zero _ := by ext; simp

/-- `R`-module structure on `Q.Alg`. -/
instance instModuleAlg : Module R Q.Alg where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [mul_add]
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp

/-- Left scalar associativity on `Q.Alg`. -/
instance instIsScalarTowerAlg : IsScalarTower R Q.Alg Q.Alg where
  smul_assoc a u v := by
    ext r; simp only [smul_eq_mul, mul_coords, smul_coords, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Right scalar commutativity on `Q.Alg`. -/
instance instSMulCommClassAlg : SMulCommClass R Q.Alg Q.Alg where
  smul_comm a u v := by
    ext r; simp only [smul_eq_mul, mul_coords, smul_coords, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Coordinatewise evaluation of a finite sum in `Q.Alg`. -/
@[simp, grind =] theorem sum_coords {ι : Type*} (s : Finset ι) (f : ι → Q.Alg) (r : Fin m) :
    (∑ x ∈ s, f x).coords r = ∑ x ∈ s, (f x).coords r := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The standard `R`-basis of `Q.Alg`. -/
noncomputable def stdBasis : Module.Basis (Fin m) R Q.Alg :=
  Module.Basis.ofEquivFun
    { toFun := Alg.coords, invFun := Alg.mk
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem stdBasis_coords (i k : Fin m) :
    (Q.stdBasis i).coords k = if k = i then 1 else 0 := by
  simp [stdBasis, Module.Basis.ofEquivFun, Pi.single_apply]
@[simp, grind =] theorem stdBasis_repr (u : Q.Alg) (i : Fin m) :
    Q.stdBasis.repr u i = u.coords i := rfl

/-- Multiplication table of the standard basis of `Q.Alg`. -/
theorem stdBasis_mul_stdBasis (i j : Fin m) :
    Q.stdBasis i * Q.stdBasis j = ∑ k : Fin m, Q.entry i j k • Q.stdBasis k := by
  ext r; simp [mul_ite]

/-- Multiplication on `Q.Alg` is commutative iff `Q.entry i j k = Q.entry j i k` for all indices. -/
theorem isCommutative_alg_iff :
    (∀ u v : Q.Alg, u * v = v * u) ↔ ∀ i j k : Fin m, Q.entry i j k = Q.entry j i k := by
  refine ⟨fun h i j k ↦ ?_, fun h u v ↦ ?_⟩
  · have hk := congrArg (fun x : Q.Alg ↦ x.coords k) (h (Q.stdBasis i) (Q.stdBasis j))
    simpa [mul_ite] using hk
  · ext r; simp only [mul_coords]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h i j r]; ring

end AlgSection

/-- Every algebra `Q.Alg` over a field `F` has dimension `m`. -/
theorem finrank_alg {F : Type*} {m : ℕ} [Field F] (Q : CubicMatrix F m) :
    Module.finrank F Q.Alg = m := by
  rw [Module.finrank_eq_card_basis Q.stdBasis, Fintype.card_fin]

/-! ### Bridge between `CubicMatrix R 2` and `TwoDimAlgebra.StructMatrix R` -/

section Bridge
variable {R : Type*}

/-- Convert a `2 × 2 × 2` cubic matrix to a `TwoDimAlgebra.StructMatrix`. -/
def toStructMatrix (Q : CubicMatrix R 2) : TwoDimAlgebra.StructMatrix R where
  α₁ := Q.entry 0 0 0; α₂ := Q.entry 0 1 0; α₃ := Q.entry 1 0 0; α₄ := Q.entry 1 1 0
  β₁ := Q.entry 0 0 1; β₂ := Q.entry 0 1 1; β₃ := Q.entry 1 0 1; β₄ := Q.entry 1 1 1

/-- Convert a `TwoDimAlgebra.StructMatrix` to a `2 × 2 × 2` cubic matrix. -/
def ofStructMatrix (M : TwoDimAlgebra.StructMatrix R) : CubicMatrix R 2 where
  entry i j k := match i, j, k with
    | 0, 0, 0 => M.α₁ | 0, 1, 0 => M.α₂ | 1, 0, 0 => M.α₃ | 1, 1, 0 => M.α₄
    | 0, 0, 1 => M.β₁ | 0, 1, 1 => M.β₂ | 1, 0, 1 => M.β₃ | 1, 1, 1 => M.β₄

section BridgeAPI
variable (Q : CubicMatrix R 2) (M : TwoDimAlgebra.StructMatrix R)
@[simp, grind =] theorem toStructMatrix_α₁ : Q.toStructMatrix.α₁ = Q.entry 0 0 0 := rfl
@[simp, grind =] theorem toStructMatrix_α₂ : Q.toStructMatrix.α₂ = Q.entry 0 1 0 := rfl
@[simp, grind =] theorem toStructMatrix_α₃ : Q.toStructMatrix.α₃ = Q.entry 1 0 0 := rfl
@[simp, grind =] theorem toStructMatrix_α₄ : Q.toStructMatrix.α₄ = Q.entry 1 1 0 := rfl
@[simp, grind =] theorem toStructMatrix_β₁ : Q.toStructMatrix.β₁ = Q.entry 0 0 1 := rfl
@[simp, grind =] theorem toStructMatrix_β₂ : Q.toStructMatrix.β₂ = Q.entry 0 1 1 := rfl
@[simp, grind =] theorem toStructMatrix_β₃ : Q.toStructMatrix.β₃ = Q.entry 1 0 1 := rfl
@[simp, grind =] theorem toStructMatrix_β₄ : Q.toStructMatrix.β₄ = Q.entry 1 1 1 := rfl
@[simp, grind =] theorem ofStructMatrix_0_0_0 : (ofStructMatrix M).entry 0 0 0 = M.α₁ := rfl
@[simp, grind =] theorem ofStructMatrix_0_1_0 : (ofStructMatrix M).entry 0 1 0 = M.α₂ := rfl
@[simp, grind =] theorem ofStructMatrix_1_0_0 : (ofStructMatrix M).entry 1 0 0 = M.α₃ := rfl
@[simp, grind =] theorem ofStructMatrix_1_1_0 : (ofStructMatrix M).entry 1 1 0 = M.α₄ := rfl
@[simp, grind =] theorem ofStructMatrix_0_0_1 : (ofStructMatrix M).entry 0 0 1 = M.β₁ := rfl
@[simp, grind =] theorem ofStructMatrix_0_1_1 : (ofStructMatrix M).entry 0 1 1 = M.β₂ := rfl
@[simp, grind =] theorem ofStructMatrix_1_0_1 : (ofStructMatrix M).entry 1 0 1 = M.β₃ := rfl
@[simp, grind =] theorem ofStructMatrix_1_1_1 : (ofStructMatrix M).entry 1 1 1 = M.β₄ := rfl
@[simp, grind =] theorem toStructMatrix_ofStructMatrix : (ofStructMatrix M).toStructMatrix = M := by
  ext <;> rfl
@[simp, grind =] theorem ofStructMatrix_toStructMatrix : ofStructMatrix Q.toStructMatrix = Q := by
  ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
end BridgeAPI

/-- The canonical non-unital `R`-algebra equivalence between `Q.Alg` and `Q.toStructMatrix.Alg`. -/
def toStructMatrixAlgEquiv [CommRing R] (Q : CubicMatrix R 2) :
    Q.Alg ≃ₙₐ[R] Q.toStructMatrix.Alg where
  toFun u := ⟨u.coords 0, u.coords 1⟩
  invFun v := ⟨![v.fst, v.snd]⟩
  left_inv u := by ext i; fin_cases i <;> simp
  right_inv _ := rfl
  map_mul' u v := by ext <;> (simp [Fin.sum_univ_two]; ring)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem toStructMatrixAlgEquiv_apply [CommRing R] (Q : CubicMatrix R 2)
    (u : Q.Alg) : Q.toStructMatrixAlgEquiv u = ⟨u.coords 0, u.coords 1⟩ := rfl
@[simp, grind =] theorem toStructMatrixAlgEquiv_symm_apply [CommRing R] (Q : CubicMatrix R 2)
    (v : Q.toStructMatrix.Alg) : Q.toStructMatrixAlgEquiv.symm v = ⟨![v.fst, v.snd]⟩ := rfl

end Bridge

/-! ### Flows of algebras and time homogeneity -/

section Flow
variable {R : Type*} {m : ℕ}
  (μ : CubicMatrix R m → CubicMatrix R m → CubicMatrix R m) (M : ℝ → ℝ → CubicMatrix R m)

/-- A family `M` of cubic matrices is a flow of algebras of type `μ` if it satisfies the
Chapman-Kolmogorov equation `M s t = μ (M s τ) (M τ t)` for all `0 ≤ s < τ < t`. -/
def IsFlowOfAlgebras : Prop := ∀ s τ t : ℝ, 0 ≤ s → s < τ → τ < t → M s t = μ (M s τ) (M τ t)
theorem isFlowOfAlgebras_def :
    IsFlowOfAlgebras μ M = (∀ s τ t : ℝ, 0 ≤ s → s < τ → τ < t → M s t = μ (M s τ) (M τ t)) := rfl
@[simp, grind =] theorem isFlowOfAlgebras_iff :
    IsFlowOfAlgebras μ M ↔ ∀ s τ t : ℝ, 0 ≤ s → s < τ → τ < t → M s t = μ (M s τ) (M τ t) :=
  Iff.rfl

/-- A flow of algebras `M` is time-homogeneous if `M s t` depends only on `t - s` for
`0 ≤ s ≤ t`. -/
def IsTimeHomogeneous : Prop :=
  ∃ M₀ : ℝ → CubicMatrix R m, ∀ s t : ℝ, 0 ≤ s → s ≤ t → M s t = M₀ (t - s)
theorem isTimeHomogeneous_def : IsTimeHomogeneous M =
    (∃ M₀ : ℝ → CubicMatrix R m, ∀ s t : ℝ, 0 ≤ s → s ≤ t → M s t = M₀ (t - s)) := rfl
@[simp, grind =] theorem isTimeHomogeneous_iff : IsTimeHomogeneous M ↔
    ∃ M₀ : ℝ → CubicMatrix R m, ∀ s t : ℝ, 0 ≤ s → s ≤ t → M s t = M₀ (t - s) := Iff.rfl

end Flow

end CubicMatrix

/-! ### Two-dimensional rotational flow and distinguished special algebras -/

namespace RotationalFlow

/-- The `2 × 2` linear rotation matrix at angle `t`. -/
noncomputable def rotMatrix2x2 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos t | 0, 1 => Real.sin t | 1, 0 => -Real.sin t | 1, 1 => Real.cos t

section RotAPI
variable (t : ℝ)
@[simp, grind =] theorem rotMatrix2x2_0_0 : rotMatrix2x2 t 0 0 = Real.cos t := rfl
@[simp, grind =] theorem rotMatrix2x2_0_1 : rotMatrix2x2 t 0 1 = Real.sin t := rfl
@[simp, grind =] theorem rotMatrix2x2_1_0 : rotMatrix2x2 t 1 0 = -Real.sin t := rfl
@[simp, grind =] theorem rotMatrix2x2_1_1 : rotMatrix2x2 t 1 1 = Real.cos t := rfl
end RotAPI

/-- The time-homogeneous cubic matrix of structure constants for the rotational flow at `t`. -/
noncomputable def rotCubicMatrix (t : ℝ) : CubicMatrix ℝ 2 where
  entry i j k := match i, j, k with
    | 0, 0, 0 => Real.cos t  | 0, 0, 1 => Real.sin t
    | 0, 1, 0 => Real.cos t  | 0, 1, 1 => -Real.sin t
    | 1, 0, 0 => -Real.sin t | 1, 0, 1 => Real.cos t
    | 1, 1, 0 => Real.sin t  | 1, 1, 1 => Real.cos t

section RotCubicAPI
variable (t : ℝ)
@[simp, grind =] theorem rotCubicMatrix_0_0_0 : (rotCubicMatrix t).entry 0 0 0 = Real.cos t := rfl
@[simp, grind =] theorem rotCubicMatrix_0_0_1 : (rotCubicMatrix t).entry 0 0 1 = Real.sin t := rfl
@[simp, grind =] theorem rotCubicMatrix_0_1_0 : (rotCubicMatrix t).entry 0 1 0 = Real.cos t := rfl
@[simp, grind =] theorem rotCubicMatrix_0_1_1 : (rotCubicMatrix t).entry 0 1 1 = -Real.sin t := rfl
@[simp, grind =] theorem rotCubicMatrix_1_0_0 : (rotCubicMatrix t).entry 1 0 0 = -Real.sin t := rfl
@[simp, grind =] theorem rotCubicMatrix_1_0_1 : (rotCubicMatrix t).entry 1 0 1 = Real.cos t := rfl
@[simp, grind =] theorem rotCubicMatrix_1_1_0 : (rotCubicMatrix t).entry 1 1 0 = Real.sin t := rfl
@[simp, grind =] theorem rotCubicMatrix_1_1_1 : (rotCubicMatrix t).entry 1 1 1 = Real.cos t := rfl
end RotCubicAPI

/-- The two-parameter rotational flow of cubic matrices `M^{[s,t]} = M^{[t - s]}`. -/
noncomputable def rotFlow (s t : ℝ) : CubicMatrix ℝ 2 := rotCubicMatrix (t - s)
theorem rotFlow_def (s t : ℝ) : rotFlow s t = rotCubicMatrix (t - s) := rfl
@[simp, grind =] theorem rotFlow_entry (s t : ℝ) (i j k : Fin 2) :
    (rotFlow s t).entry i j k = (rotCubicMatrix (t - s)).entry i j k := rfl

/-- The `2 × 4` structure-constants matrix associated to `rotCubicMatrix t`. -/
noncomputable def rotStructMatrix (t : ℝ) : TwoDimAlgebra.StructMatrix ℝ :=
  (rotCubicMatrix t).toStructMatrix
theorem rotStructMatrix_def (t : ℝ) : rotStructMatrix t = (rotCubicMatrix t).toStructMatrix := rfl

section RotStructAPI
variable (t : ℝ)
@[simp, grind =] theorem rotStructMatrix_α₁ : (rotStructMatrix t).α₁ = Real.cos t := rfl
@[simp, grind =] theorem rotStructMatrix_α₂ : (rotStructMatrix t).α₂ = Real.cos t := rfl
@[simp, grind =] theorem rotStructMatrix_α₃ : (rotStructMatrix t).α₃ = -Real.sin t := rfl
@[simp, grind =] theorem rotStructMatrix_α₄ : (rotStructMatrix t).α₄ = Real.sin t := rfl
@[simp, grind =] theorem rotStructMatrix_β₁ : (rotStructMatrix t).β₁ = Real.sin t := rfl
@[simp, grind =] theorem rotStructMatrix_β₂ : (rotStructMatrix t).β₂ = -Real.sin t := rfl
@[simp, grind =] theorem rotStructMatrix_β₃ : (rotStructMatrix t).β₃ = Real.cos t := rfl
@[simp, grind =] theorem rotStructMatrix_β₄ : (rotStructMatrix t).β₄ = Real.cos t := rfl
end RotStructAPI

/-- Distinguished cubic matrix `M₁` occurring at `t = 2πk`. -/
def matA1 : CubicMatrix ℝ 2 where
  entry i j k := match i, j, k with
    | 0, 0, 0 => 1 | 0, 0, 1 => 0 | 0, 1, 0 => 1 | 0, 1, 1 => 0
    | 1, 0, 0 => 0 | 1, 0, 1 => 1 | 1, 1, 0 => 0 | 1, 1, 1 => 1
/-- Distinguished cubic matrix `M_{-1} = -M₁` occurring at `t = π + 2πk`. -/
def matANeg1 : CubicMatrix ℝ 2 := -matA1
/-- Distinguished cubic matrix `M₀⁺` occurring at `t = π/2 + 2πk`. -/
def matA0Pos : CubicMatrix ℝ 2 where
  entry i j k := match i, j, k with
    | 0, 0, 0 => 0  | 0, 0, 1 => 1 | 0, 1, 0 => 0 | 0, 1, 1 => -1
    | 1, 0, 0 => -1 | 1, 0, 1 => 0 | 1, 1, 0 => 1 | 1, 1, 1 => 0
/-- Distinguished cubic matrix `M₀⁻ = -M₀⁺` occurring at `t = 3π/2 + 2πk`. -/
def matA0Neg : CubicMatrix ℝ 2 := -matA0Pos
/-- Parameterized cubic matrix `M_c⁺` with `sin t = √(1 - c²)`. -/
noncomputable def matACosPos (c : ℝ) : CubicMatrix ℝ 2 where
  entry i j k := let s := Real.sqrt (1 - c ^ 2); match i, j, k with
    | 0, 0, 0 => c  | 0, 0, 1 => s | 0, 1, 0 => c | 0, 1, 1 => -s
    | 1, 0, 0 => -s | 1, 0, 1 => c | 1, 1, 0 => s | 1, 1, 1 => c
/-- Parameterized cubic matrix `M_c⁻` with `sin t = -√(1 - c²)`. -/
noncomputable def matACosNeg (c : ℝ) : CubicMatrix ℝ 2 where
  entry i j k := let s := Real.sqrt (1 - c ^ 2); match i, j, k with
    | 0, 0, 0 => c | 0, 0, 1 => -s | 0, 1, 0 => c  | 0, 1, 1 => s
    | 1, 0, 0 => s | 1, 0, 1 => c  | 1, 1, 0 => -s | 1, 1, 1 => c
/-- Distinguished commutative cubic matrix `M₂` occurring at `t = 7π/4 + 2πk`. -/
noncomputable def matA2 : CubicMatrix ℝ 2 where
  entry i j k := let r := Real.sqrt 2 / 2; match i, j, k with
    | 0, 0, 0 => r | 0, 0, 1 => -r | 0, 1, 0 => r  | 0, 1, 1 => r
    | 1, 0, 0 => r | 1, 0, 1 => r  | 1, 1, 0 => -r | 1, 1, 1 => r
/-- Distinguished commutative cubic matrix `M_{-2} = -M₂` occurring at `t = 3π/4 + 2πk`. -/
noncomputable def matANeg2 : CubicMatrix ℝ 2 := -matA2

@[simp, grind =] theorem matA1_0_0_0 : matA1.entry 0 0 0 = 1 := rfl
@[simp, grind =] theorem matA1_0_0_1 : matA1.entry 0 0 1 = 0 := rfl
@[simp, grind =] theorem matA1_0_1_0 : matA1.entry 0 1 0 = 1 := rfl
@[simp, grind =] theorem matA1_0_1_1 : matA1.entry 0 1 1 = 0 := rfl
@[simp, grind =] theorem matA1_1_0_0 : matA1.entry 1 0 0 = 0 := rfl
@[simp, grind =] theorem matA1_1_0_1 : matA1.entry 1 0 1 = 1 := rfl
@[simp, grind =] theorem matA1_1_1_0 : matA1.entry 1 1 0 = 0 := rfl
@[simp, grind =] theorem matA1_1_1_1 : matA1.entry 1 1 1 = 1 := rfl
@[simp, grind =] theorem matANeg1_0_0_0 : matANeg1.entry 0 0 0 = -1 := rfl
@[simp, grind =] theorem matANeg1_0_0_1 : matANeg1.entry 0 0 1 = 0 := neg_zero
@[simp, grind =] theorem matANeg1_0_1_0 : matANeg1.entry 0 1 0 = -1 := rfl
@[simp, grind =] theorem matANeg1_0_1_1 : matANeg1.entry 0 1 1 = 0 := neg_zero
@[simp, grind =] theorem matANeg1_1_0_0 : matANeg1.entry 1 0 0 = 0 := neg_zero
@[simp, grind =] theorem matANeg1_1_0_1 : matANeg1.entry 1 0 1 = -1 := rfl
@[simp, grind =] theorem matANeg1_1_1_0 : matANeg1.entry 1 1 0 = 0 := neg_zero
@[simp, grind =] theorem matANeg1_1_1_1 : matANeg1.entry 1 1 1 = -1 := rfl
@[simp, grind =] theorem matA0Pos_0_0_0 : matA0Pos.entry 0 0 0 = 0 := rfl
@[simp, grind =] theorem matA0Pos_0_0_1 : matA0Pos.entry 0 0 1 = 1 := rfl
@[simp, grind =] theorem matA0Pos_0_1_0 : matA0Pos.entry 0 1 0 = 0 := rfl
@[simp, grind =] theorem matA0Pos_0_1_1 : matA0Pos.entry 0 1 1 = -1 := rfl
@[simp, grind =] theorem matA0Pos_1_0_0 : matA0Pos.entry 1 0 0 = -1 := rfl
@[simp, grind =] theorem matA0Pos_1_0_1 : matA0Pos.entry 1 0 1 = 0 := rfl
@[simp, grind =] theorem matA0Pos_1_1_0 : matA0Pos.entry 1 1 0 = 1 := rfl
@[simp, grind =] theorem matA0Pos_1_1_1 : matA0Pos.entry 1 1 1 = 0 := rfl
@[simp, grind =] theorem matA0Neg_0_0_0 : matA0Neg.entry 0 0 0 = 0 := neg_zero
@[simp, grind =] theorem matA0Neg_0_0_1 : matA0Neg.entry 0 0 1 = -1 := rfl
@[simp, grind =] theorem matA0Neg_0_1_0 : matA0Neg.entry 0 1 0 = 0 := neg_zero
@[simp, grind =] theorem matA0Neg_0_1_1 : matA0Neg.entry 0 1 1 = 1 := neg_neg 1
@[simp, grind =] theorem matA0Neg_1_0_0 : matA0Neg.entry 1 0 0 = 1 := neg_neg 1
@[simp, grind =] theorem matA0Neg_1_0_1 : matA0Neg.entry 1 0 1 = 0 := neg_zero
@[simp, grind =] theorem matA0Neg_1_1_0 : matA0Neg.entry 1 1 0 = -1 := rfl
@[simp, grind =] theorem matA0Neg_1_1_1 : matA0Neg.entry 1 1 1 = 0 := neg_zero

section MatACosEntries
variable (c : ℝ)
@[simp, grind =] theorem matACosPos_0_0_0 : (matACosPos c).entry 0 0 0 = c := rfl
@[simp, grind =] theorem matACosPos_0_0_1 :
    (matACosPos c).entry 0 0 1 = Real.sqrt (1 - c ^ 2) := rfl
@[simp, grind =] theorem matACosPos_0_1_0 : (matACosPos c).entry 0 1 0 = c := rfl
@[simp, grind =] theorem matACosPos_0_1_1 :
    (matACosPos c).entry 0 1 1 = -Real.sqrt (1 - c ^ 2) := rfl
@[simp, grind =] theorem matACosPos_1_0_0 :
    (matACosPos c).entry 1 0 0 = -Real.sqrt (1 - c ^ 2) := rfl
@[simp, grind =] theorem matACosPos_1_0_1 : (matACosPos c).entry 1 0 1 = c := rfl
@[simp, grind =] theorem matACosPos_1_1_0 :
    (matACosPos c).entry 1 1 0 = Real.sqrt (1 - c ^ 2) := rfl
@[simp, grind =] theorem matACosPos_1_1_1 : (matACosPos c).entry 1 1 1 = c := rfl
@[simp, grind =] theorem matACosNeg_0_0_0 : (matACosNeg c).entry 0 0 0 = c := rfl
@[simp, grind =] theorem matACosNeg_0_0_1 :
    (matACosNeg c).entry 0 0 1 = -Real.sqrt (1 - c ^ 2) := rfl
@[simp, grind =] theorem matACosNeg_0_1_0 : (matACosNeg c).entry 0 1 0 = c := rfl
@[simp, grind =] theorem matACosNeg_0_1_1 :
    (matACosNeg c).entry 0 1 1 = Real.sqrt (1 - c ^ 2) := rfl
@[simp, grind =] theorem matACosNeg_1_0_0 :
    (matACosNeg c).entry 1 0 0 = Real.sqrt (1 - c ^ 2) := rfl
@[simp, grind =] theorem matACosNeg_1_0_1 : (matACosNeg c).entry 1 0 1 = c := rfl
@[simp, grind =] theorem matACosNeg_1_1_0 :
    (matACosNeg c).entry 1 1 0 = -Real.sqrt (1 - c ^ 2) := rfl
@[simp, grind =] theorem matACosNeg_1_1_1 : (matACosNeg c).entry 1 1 1 = c := rfl
end MatACosEntries

@[simp, grind =] theorem matA2_0_0_0 : matA2.entry 0 0 0 = Real.sqrt 2 / 2 := rfl
@[simp, grind =] theorem matA2_0_0_1 : matA2.entry 0 0 1 = -(Real.sqrt 2 / 2) := rfl
@[simp, grind =] theorem matA2_0_1_0 : matA2.entry 0 1 0 = Real.sqrt 2 / 2 := rfl
@[simp, grind =] theorem matA2_0_1_1 : matA2.entry 0 1 1 = Real.sqrt 2 / 2 := rfl
@[simp, grind =] theorem matA2_1_0_0 : matA2.entry 1 0 0 = Real.sqrt 2 / 2 := rfl
@[simp, grind =] theorem matA2_1_0_1 : matA2.entry 1 0 1 = Real.sqrt 2 / 2 := rfl
@[simp, grind =] theorem matA2_1_1_0 : matA2.entry 1 1 0 = -(Real.sqrt 2 / 2) := rfl
@[simp, grind =] theorem matA2_1_1_1 : matA2.entry 1 1 1 = Real.sqrt 2 / 2 := rfl
@[simp, grind =] theorem matANeg2_0_0_0 : matANeg2.entry 0 0 0 = -(Real.sqrt 2 / 2) := rfl
@[simp, grind =] theorem matANeg2_0_0_1 : matANeg2.entry 0 0 1 = Real.sqrt 2 / 2 := neg_neg _
@[simp, grind =] theorem matANeg2_0_1_0 : matANeg2.entry 0 1 0 = -(Real.sqrt 2 / 2) := rfl
@[simp, grind =] theorem matANeg2_0_1_1 : matANeg2.entry 0 1 1 = -(Real.sqrt 2 / 2) := rfl
@[simp, grind =] theorem matANeg2_1_0_0 : matANeg2.entry 1 0 0 = -(Real.sqrt 2 / 2) := rfl
@[simp, grind =] theorem matANeg2_1_0_1 : matANeg2.entry 1 0 1 = -(Real.sqrt 2 / 2) := rfl
@[simp, grind =] theorem matANeg2_1_1_0 : matANeg2.entry 1 1 0 = Real.sqrt 2 / 2 := neg_neg _
@[simp, grind =] theorem matANeg2_1_1_1 : matANeg2.entry 1 1 1 = -(Real.sqrt 2 / 2) := rfl

@[simp, grind =] theorem toStructMatrix_matA1 :
    matA1.toStructMatrix = ⟨1, 1, 0, 0, 0, 0, 1, 1⟩ := rfl
@[simp, grind =] theorem toStructMatrix_matANeg1 :
    matANeg1.toStructMatrix = ⟨-1, -1, 0, 0, 0, 0, -1, -1⟩ := by ext <;> simp
@[simp, grind =] theorem toStructMatrix_matA0Pos :
    matA0Pos.toStructMatrix = ⟨0, 0, -1, 1, 1, -1, 0, 0⟩ := rfl
@[simp, grind =] theorem toStructMatrix_matA0Neg :
    matA0Neg.toStructMatrix = ⟨0, 0, 1, -1, -1, 1, 0, 0⟩ := by ext <;> simp
@[simp, grind =] theorem toStructMatrix_matACosPos (c : ℝ) :
    (matACosPos c).toStructMatrix = ⟨c, c, -Real.sqrt (1 - c ^ 2), Real.sqrt (1 - c ^ 2),
      Real.sqrt (1 - c ^ 2), -Real.sqrt (1 - c ^ 2), c, c⟩ := rfl
@[simp, grind =] theorem toStructMatrix_matACosNeg (c : ℝ) :
    (matACosNeg c).toStructMatrix = ⟨c, c, Real.sqrt (1 - c ^ 2), -Real.sqrt (1 - c ^ 2),
      -Real.sqrt (1 - c ^ 2), Real.sqrt (1 - c ^ 2), c, c⟩ := rfl
@[simp, grind =] theorem toStructMatrix_matA2 : matA2.toStructMatrix =
    ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2, Real.sqrt 2 / 2, -(Real.sqrt 2 / 2),
      -(Real.sqrt 2 / 2), Real.sqrt 2 / 2, Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ := rfl
@[simp, grind =] theorem toStructMatrix_matANeg2 : matANeg2.toStructMatrix =
    ⟨-(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2), Real.sqrt 2 / 2,
      Real.sqrt 2 / 2, -(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2)⟩ := by
  ext <;> simp

/-- At `t = 0`, the rotational cubic matrix equals `matA1`. -/
theorem rotCubicMatrix_zero : rotCubicMatrix 0 = matA1 := by
  ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
/-- At `t = π`, the rotational cubic matrix equals `matANeg1`. -/
theorem rotCubicMatrix_pi : rotCubicMatrix Real.pi = matANeg1 := by
  ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
/-- At `t = π / 2`, the rotational cubic matrix equals `matA0Pos`. -/
theorem rotCubicMatrix_pi_div_two : rotCubicMatrix (Real.pi / 2) = matA0Pos := by
  ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
/-- At `t = 3π / 4`, the rotational cubic matrix equals `matANeg2`. -/
theorem rotCubicMatrix_three_pi_div_four : rotCubicMatrix (3 * Real.pi / 4) = matANeg2 := by
  have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [hcos, hsin]
/-- At `t = 7π / 4`, the rotational cubic matrix equals `matA2`. -/
theorem rotCubicMatrix_seven_pi_div_four : rotCubicMatrix (7 * Real.pi / 4) = matA2 := by
  have hcos : Real.cos (7 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show (7 * Real.pi / 4 : ℝ) = 2 * Real.pi - Real.pi / 4 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_four]
  have hsin : Real.sin (7 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show (7 * Real.pi / 4 : ℝ) = 2 * Real.pi - Real.pi / 4 by ring, Real.sin_two_pi_sub,
      Real.sin_pi_div_four]
  ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [hcos, hsin]

private theorem sqrt_one_sub_sq_sqrt_two_div_two :
    Real.sqrt (1 - (Real.sqrt 2 / 2) ^ 2) = Real.sqrt 2 / 2 := by
  have hsq : 1 - (Real.sqrt 2 / 2) ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; ring
  rw [hsq, Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg 2) zero_le_two)]
/-- At `c = √2 / 2`, `matACosNeg c` equals `matA2`. -/
theorem matACosNeg_sqrt_two_div_two : matACosNeg (Real.sqrt 2 / 2) = matA2 := by
  ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [sqrt_one_sub_sq_sqrt_two_div_two]
/-- At `c = -√2 / 2`, `matACosPos c` equals `matANeg2`. -/
theorem matACosPos_neg_sqrt_two_div_two : matACosPos (-(Real.sqrt 2 / 2)) = matANeg2 := by
  ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [sqrt_one_sub_sq_sqrt_two_div_two]

end RotationalFlow

end Papers.arxiv_2204_13910
