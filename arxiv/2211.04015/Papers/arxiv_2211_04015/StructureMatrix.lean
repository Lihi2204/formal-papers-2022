module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sin-Ei Takahasi, Kiyoshi Shirayanagi,
   Makoto Tsukada, "A Classification of Two-dimensional Endo-commutative Algebras over F_2",
   arXiv:2211.04015v1, https://arxiv.org/abs/2211.04015. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04015.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open scoped Papers.arxiv_2211_04015.NonUnitalAlgEquiv

/-!
# Square-First Structure Matrices and Isomorphism Criterion over `F_2`

Formalizes Sections 2 and 3 (and the three-variable monomial independence lemma of Section 5) of
Takahasi, Shirayanagi, and Tsukada, *A Classification of Two-dimensional Endo-commutative Algebras
over `F_2`* (`arXiv:2211.04015` v1):

- **Structure matrices and two-dimensional `ZMod 2`-algebras**: `StructMat`, `structMat`,
  `bilinOfMat`, `AlgOfMat`, standard basis `AlgOfMat.e₀`, `AlgOfMat.e₁`, `AlgOfMat.basis`,
  coordinate structure matrix `structMatOfBasis`, and isomorphism `nonUnitalAlgEquivAlgOfMat`.
- **Tensor lift and isomorphism criterion**: `tensorLift`, group homomorphism
  `tensorLiftHom : GL (Fin 2) (ZMod 2) →* GL (Fin 4) (ZMod 2)`, isomorphism criterion
  `algEquiv_algOfMat_iff_exists_gl2` and `algEquiv_iff_exists_gl2`, and rank invariance
  `matrix_rank_eq_of_algEquiv` (connecting `Matrix.rank` to `NonAssocAlgebra.productRank`).
- **Monomial linear independence and endo-commutativity equations**: linear independence of the
  nine bivariate-pair monomials `polyX` and eight trivariate monomials `polyZ` over `ZMod 2`, and
  the eight-equation polynomial characterization `isEndoCommutative_algOfMat_iff`.

## Main declarations

- `Papers.arxiv_2211_04015.StructMat`, `Papers.arxiv_2211_04015.structMat`,
  `Papers.arxiv_2211_04015.AlgOfMat`, `Papers.arxiv_2211_04015.structMatOfBasis`,
  `Papers.arxiv_2211_04015.nonUnitalAlgEquivAlgOfMat`
- `Papers.arxiv_2211_04015.tensorLift`, `Papers.arxiv_2211_04015.tensorLiftHom`,
  `Papers.arxiv_2211_04015.algEquiv_algOfMat_iff_exists_gl2`,
  `Papers.arxiv_2211_04015.algEquiv_iff_exists_gl2`,
  `Papers.arxiv_2211_04015.matrix_rank_eq_of_algEquiv`
- `Papers.arxiv_2211_04015.polyX`, `Papers.arxiv_2211_04015.linearIndependent_polyX`,
  `Papers.arxiv_2211_04015.linearIndependent_evalPolyX`,
  `Papers.arxiv_2211_04015.polyZ`, `Papers.arxiv_2211_04015.linearIndependent_polyZ`,
  `Papers.arxiv_2211_04015.linearIndependent_evalPolyZ`
- `Papers.arxiv_2211_04015.IsEndoCommutativeMat`,
  `Papers.arxiv_2211_04015.isEndoCommutative_algOfMat_iff`

## Source correspondence

- `arXiv:2211.04015` v1:
  - Section 2:
    - Lemma 1: `tensorLiftHom`
    - Proposition 1: `algEquiv_algOfMat_iff_exists_gl2`, `algEquiv_iff_exists_gl2`
    - Corollary 1: `matrix_rank_eq_of_algEquiv`, `matrix_rank_eq_productRank`
  - Section 3:
    - Lemma 2: `linearIndependent_polyX`, `linearIndependent_evalPolyX`
    - Proposition 2: `IsEndoCommutativeMat`, `isEndoCommutative_algOfMat_iff`
  - Section 5:
    - Lemma 7: `linearIndependent_polyZ`, `linearIndependent_evalPolyZ`
-/

@[expose] public section

namespace Papers.arxiv_2211_04015

open NonAssocAlgebra

private theorem zmod2_mul_two (x : ZMod 2) : x * 2 = 0 := by decide +revert
private theorem zmod2_mul_three (x : ZMod 2) : x * 3 = x := by decide +revert
private theorem zmod2_mul_four (x : ZMod 2) : x * 4 = 0 := by decide +revert
private theorem zmod2_pow_two (x : ZMod 2) : x ^ 2 = x := by decide +revert
private theorem zmod2_pow_three (x : ZMod 2) : x ^ 3 = x := by decide +revert

/-! ### 1. Structure Matrices and Two-Dimensional Algebras over `ZMod 2` -/

/-- A `4 × 2` square-first structure matrix over `F_2 = ZMod 2`, whose rows encode `e²`, `f²`,
`e * f`, and `f * e` in an ordered basis `(e, f)`. -/
abbrev StructMat := Matrix (Fin 4) (Fin 2) (ZMod 2)

/-- Construct a `4 × 2` structure matrix from its eight entries `(a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄)`
representing `e² = a₁ e + b₁ f`, `f² = a₂ e + b₂ f`, `ef = a₃ e + b₃ f`, and
`fe = a₄ e + b₄ f`. -/
def structMat (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ZMod 2) : StructMat :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a₁ | 0, 1 => b₁
    | 1, 0 => a₂ | 1, 1 => b₂
    | 2, 0 => a₃ | 2, 1 => b₃
    | 3, 0 => a₄ | 3, 1 => b₄

@[simp, grind =] theorem structMat_apply_zero_zero (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ZMod 2) :
    structMat a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 0 = a₁ := rfl
@[simp, grind =] theorem structMat_apply_zero_one (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ZMod 2) :
    structMat a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 0 1 = b₁ := rfl
@[simp, grind =] theorem structMat_apply_one_zero (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ZMod 2) :
    structMat a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 1 0 = a₂ := rfl
@[simp, grind =] theorem structMat_apply_one_one (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ZMod 2) :
    structMat a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 1 1 = b₂ := rfl
@[simp, grind =] theorem structMat_apply_two_zero (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ZMod 2) :
    structMat a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 2 0 = a₃ := rfl
@[simp, grind =] theorem structMat_apply_two_one (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ZMod 2) :
    structMat a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 2 1 = b₃ := rfl
@[simp, grind =] theorem structMat_apply_three_zero (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ZMod 2) :
    structMat a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 3 0 = a₄ := rfl
@[simp, grind =] theorem structMat_apply_three_one (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ZMod 2) :
    structMat a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ 3 1 = b₄ := rfl

/-- Every `4 × 2` matrix over `ZMod 2` decomposes via `structMat`. -/
theorem structMat_eta (M : StructMat) :
    structMat (M 0 0) (M 0 1) (M 1 0) (M 1 1) (M 2 0) (M 2 1) (M 3 0) (M 3 1) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The `ZMod 2`-bilinear product on `(ZMod 2) × (ZMod 2)` determined by a structure matrix `M`. -/
def bilinOfMat (M : StructMat) :
    ((ZMod 2) × (ZMod 2)) →ₗ[ZMod 2] ((ZMod 2) × (ZMod 2)) →ₗ[ZMod 2] ((ZMod 2) × (ZMod 2)) where
  toFun x :=
    { toFun := fun y ↦
        (x.1 * y.1 * M 0 0 + x.2 * y.2 * M 1 0 + x.1 * y.2 * M 2 0 + x.2 * y.1 * M 3 0,
         x.1 * y.1 * M 0 1 + x.2 * y.2 * M 1 1 + x.1 * y.2 * M 2 1 + x.2 * y.1 * M 3 1)
      map_add' := fun y₁ y₂ ↦ by ext <;> simp <;> ring
      map_smul' := fun c y ↦ by ext <;> simp <;> ring }
  map_add' x₁ x₂ := by apply LinearMap.ext; intro y; ext <;> simp <;> ring
  map_smul' c x := by apply LinearMap.ext; intro y; ext <;> simp <;> ring

@[simp, grind =] theorem bilinOfMat_apply (M : StructMat) (x y : (ZMod 2) × (ZMod 2)) :
    bilinOfMat M x y =
      (x.1 * y.1 * M 0 0 + x.2 * y.2 * M 1 0 + x.1 * y.2 * M 2 0 + x.2 * y.1 * M 3 0,
       x.1 * y.1 * M 0 1 + x.2 * y.2 * M 1 1 + x.1 * y.2 * M 2 1 + x.2 * y.1 * M 3 1) := rfl

/-- The two-dimensional nonassociative `ZMod 2`-algebra with structure matrix `M` on the standard
basis `(e₀, e₁)`. -/
abbrev AlgOfMat (M : StructMat) := OfBilin (bilinOfMat M)

/-- First standard basis vector `e₀ = (1, 0)` of `AlgOfMat M`. -/
def AlgOfMat.e₀ (M : StructMat) : AlgOfMat M := ⟨(1, 0)⟩

/-- Second standard basis vector `e₁ = (0, 1)` of `AlgOfMat M`. -/
def AlgOfMat.e₁ (M : StructMat) : AlgOfMat M := ⟨(0, 1)⟩

@[simp, grind =] theorem AlgOfMat.e₀_val (M : StructMat) : (AlgOfMat.e₀ M).val = (1, 0) := rfl
@[simp, grind =] theorem AlgOfMat.e₁_val (M : StructMat) : (AlgOfMat.e₁ M).val = (0, 1) := rfl

/-- Coordinate value of multiplication in `AlgOfMat M`. -/
theorem AlgOfMat.mul_val (M : StructMat) (x y : AlgOfMat M) :
    (x * y).val = bilinOfMat M x.val y.val := rfl

/-- Coordinate value of `0` in `AlgOfMat M`. -/
theorem AlgOfMat.zero_val (M : StructMat) : (0 : AlgOfMat M).val = 0 := rfl

/-- Basis multiplication rules in `AlgOfMat M`. -/
theorem AlgOfMat.basis_mul (M : StructMat) :
    e₀ M * e₀ M = M 0 0 • e₀ M + M 0 1 • e₁ M ∧
    e₁ M * e₁ M = M 1 0 • e₀ M + M 1 1 • e₁ M ∧
    e₀ M * e₁ M = M 2 0 • e₀ M + M 2 1 • e₁ M ∧
    e₁ M * e₀ M = M 3 0 • e₀ M + M 3 1 • e₁ M := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext <;> simp)

/-- Linear equivalence `(Fin 2 → ZMod 2) ≃ₗ[ZMod 2] AlgOfMat M` sending standard basis vectors to
`e₀` and `e₁`. -/
def AlgOfMat.linearEquivFin (M : StructMat) : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] AlgOfMat M :=
  (LinearEquiv.finTwoArrow (ZMod 2) (ZMod 2)).trans
    (ofBilinLinearEquiv (bilinOfMat M)).symm

@[simp, grind =] theorem AlgOfMat.linearEquivFin_apply (M : StructMat) (v : Fin 2 → ZMod 2) :
    AlgOfMat.linearEquivFin M v = ⟨(v 0, v 1)⟩ := rfl

@[simp, grind =] theorem AlgOfMat.linearEquivFin_symm_apply (M : StructMat) (x : AlgOfMat M)
    (i : Fin 2) :
    (AlgOfMat.linearEquivFin M).symm x i = match i with | 0 => x.val.1 | 1 => x.val.2 := by
  fin_cases i <;> rfl

/-- Standard ordered `ZMod 2`-basis `(e₀, e₁)` of `AlgOfMat M`. -/
noncomputable def AlgOfMat.basis (M : StructMat) : Module.Basis (Fin 2) (ZMod 2) (AlgOfMat M) :=
  Module.Basis.ofEquivFun (AlgOfMat.linearEquivFin M).symm

@[simp, grind =] theorem AlgOfMat.basis_zero (M : StructMat) :
    AlgOfMat.basis M 0 = AlgOfMat.e₀ M := by
  ext <;> simp [AlgOfMat.basis]

@[simp, grind =] theorem AlgOfMat.basis_one (M : StructMat) :
    AlgOfMat.basis M 1 = AlgOfMat.e₁ M := by
  ext <;> simp [AlgOfMat.basis]

/-- Every `AlgOfMat M` has `ZMod 2`-dimension `2`. -/
theorem finrank_algOfMat (M : StructMat) : Module.finrank (ZMod 2) (AlgOfMat M) = 2 := by
  rw [finrank_ofBilin, Module.finrank_prod, Module.finrank_self]

/-- The `4 × 2` square-first structure matrix of a two-dimensional nonassociative `ZMod 2`-algebra
`A` with respect to an ordered `ZMod 2`-basis `b : Module.Basis (Fin 2) (ZMod 2) A`. -/
noncomputable def structMatOfBasis {A : Type*} [NonUnitalNonAssocRing A] [Module (ZMod 2) A]
    (b : Module.Basis (Fin 2) (ZMod 2) A) : StructMat :=
  structMat
    (b.repr (b 0 * b 0) 0) (b.repr (b 0 * b 0) 1)
    (b.repr (b 1 * b 1) 0) (b.repr (b 1 * b 1) 1)
    (b.repr (b 0 * b 1) 0) (b.repr (b 0 * b 1) 1)
    (b.repr (b 1 * b 0) 0) (b.repr (b 1 * b 0) 1)

@[simp, grind =] theorem structMatOfBasis_apply_zero_zero {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] (b : Module.Basis (Fin 2) (ZMod 2) A) :
    structMatOfBasis b 0 0 = b.repr (b 0 * b 0) 0 := rfl
@[simp, grind =] theorem structMatOfBasis_apply_zero_one {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] (b : Module.Basis (Fin 2) (ZMod 2) A) :
    structMatOfBasis b 0 1 = b.repr (b 0 * b 0) 1 := rfl
@[simp, grind =] theorem structMatOfBasis_apply_one_zero {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] (b : Module.Basis (Fin 2) (ZMod 2) A) :
    structMatOfBasis b 1 0 = b.repr (b 1 * b 1) 0 := rfl
@[simp, grind =] theorem structMatOfBasis_apply_one_one {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] (b : Module.Basis (Fin 2) (ZMod 2) A) :
    structMatOfBasis b 1 1 = b.repr (b 1 * b 1) 1 := rfl
@[simp, grind =] theorem structMatOfBasis_apply_two_zero {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] (b : Module.Basis (Fin 2) (ZMod 2) A) :
    structMatOfBasis b 2 0 = b.repr (b 0 * b 1) 0 := rfl
@[simp, grind =] theorem structMatOfBasis_apply_two_one {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] (b : Module.Basis (Fin 2) (ZMod 2) A) :
    structMatOfBasis b 2 1 = b.repr (b 0 * b 1) 1 := rfl
@[simp, grind =] theorem structMatOfBasis_apply_three_zero {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] (b : Module.Basis (Fin 2) (ZMod 2) A) :
    structMatOfBasis b 3 0 = b.repr (b 1 * b 0) 0 := rfl
@[simp, grind =] theorem structMatOfBasis_apply_three_one {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] (b : Module.Basis (Fin 2) (ZMod 2) A) :
    structMatOfBasis b 3 1 = b.repr (b 1 * b 0) 1 := rfl

/-- Coordinate expansion of any element of `A` in a `2`-element basis `b`. -/
theorem basis_two_decomp {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (b : Module.Basis (Fin 2) (ZMod 2) A) (x : A) :
    x = b.repr x 0 • b 0 + b.repr x 1 • b 1 := by
  have h := b.sum_repr x
  rw [Fin.sum_univ_two] at h
  exact h.symm

/-- Canonical `ZMod 2`-algebra isomorphism `A ≃ₙₐ[ZMod 2] AlgOfMat (structMatOfBasis b)` induced
by an ordered basis `b` of a two-dimensional nonassociative `ZMod 2`-algebra `A`. -/
noncomputable def nonUnitalAlgEquivAlgOfMat {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] (b : Module.Basis (Fin 2) (ZMod 2) A) :
    A ≃ₙₐ[ZMod 2] AlgOfMat (structMatOfBasis b) where
  toFun x := ⟨(b.repr x 0, b.repr x 1)⟩
  invFun v := v.val.1 • b 0 + v.val.2 • b 1
  left_inv x := (basis_two_decomp b x).symm
  right_inv v := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp
  map_mul' x y := by
    have : IsScalarTower (ZMod 2) A A := isScalarTower_zmod_two A
    have : SMulCommClass (ZMod 2) A A := smulCommClass_zmod_two A
    have hx := basis_two_decomp b x
    have hy := basis_two_decomp b y
    apply OfBilin.ext
    ext
    · calc
        (b.repr (x * y)) 0 =
            (b.repr (((b.repr x) 0 • b 0 + (b.repr x) 1 • b 1) *
              ((b.repr y) 0 • b 0 + (b.repr y) 1 • b 1))) 0 := by rw [← hx, ← hy]
        _ = (bilinOfMat (structMatOfBasis b)
              ((b.repr x) 0, (b.repr x) 1) ((b.repr y) 0, (b.repr y) 1)).1 := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
            Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            bilinOfMat_apply, structMatOfBasis, structMat_apply_zero_zero,
            structMat_apply_one_zero, structMat_apply_two_zero, structMat_apply_three_zero]
          ring
        _ = ({ val := ((b.repr x) 0, (b.repr x) 1) } *
              { val := ((b.repr y) 0, (b.repr y) 1) } : AlgOfMat (structMatOfBasis b)).val.1 := rfl
    · calc
        (b.repr (x * y)) 1 =
            (b.repr (((b.repr x) 0 • b 0 + (b.repr x) 1 • b 1) *
              ((b.repr y) 0 • b 0 + (b.repr y) 1 • b 1))) 1 := by rw [← hx, ← hy]
        _ = (bilinOfMat (structMatOfBasis b)
              ((b.repr x) 0, (b.repr x) 1) ((b.repr y) 0, (b.repr y) 1)).2 := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
            Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            bilinOfMat_apply, structMatOfBasis, structMat_apply_zero_one,
            structMat_apply_one_one, structMat_apply_two_one, structMat_apply_three_one]
          ring
        _ = ({ val := ((b.repr x) 0, (b.repr x) 1) } *
              { val := ((b.repr y) 0, (b.repr y) 1) } : AlgOfMat (structMatOfBasis b)).val.2 := rfl

/-- Every two-dimensional nonassociative `ZMod 2`-algebra is isomorphic to `AlgOfMat M` for some
structure matrix `M : StructMat`. -/
theorem exists_algEquiv_algOfMat {A : Type*} [NonUnitalNonAssocRing A] [Module (ZMod 2) A]
    (hdim : Module.finrank (ZMod 2) A = 2) :
    ∃ M : StructMat, Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat M) := by
  have : Module.Finite (ZMod 2) A := Module.finite_of_finrank_pos (by omega)
  let b : Module.Basis (Fin 2) (ZMod 2) A := Module.finBasisOfFinrankEq (ZMod 2) A hdim
  exact ⟨structMatOfBasis b, ⟨nonUnitalAlgEquivAlgOfMat b⟩⟩

/-! ### 2. Tensor Lift and Isomorphism Criterion (Section 2) -/

/-- The `4 × 4` square-first tensor lift `X̃` of a `2 × 2` matrix `X` over `ZMod 2`. -/
def tensorLift (X : Matrix (Fin 2) (Fin 2) (ZMod 2)) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  let a := X 0 0; let b := X 0 1; let c := X 1 0; let d := X 1 1
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a     | 0, 1 => b     | 0, 2 => a * b | 0, 3 => a * b
    | 1, 0 => c     | 1, 1 => d     | 1, 2 => c * d | 1, 3 => c * d
    | 2, 0 => a * c | 2, 1 => b * d | 2, 2 => a * d | 2, 3 => b * c
    | 3, 0 => a * c | 3, 1 => b * d | 3, 2 => b * c | 3, 3 => a * d

/-- `tensorLift` sends the `2 × 2` identity matrix to the `4 × 4` identity matrix. -/
theorem tensorLift_one : tensorLift 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tensorLift]

/-- `tensorLift` preserves matrix multiplication over `ZMod 2`. -/
theorem tensorLift_mul (X Y : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    tensorLift (X * Y) = tensorLift X * tensorLift Y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (dsimp only [tensorLift]
     simp only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four]
     ring_nf)
  all_goals simp only [zmod2_pow_two, zmod2_mul_two, add_zero]
  all_goals ring

/-- **Lemma 1 (`lem:homo`)**: The mapping `X ↦ X̃` is a group homomorphism from `GL_2(F_2)` into
`GL_4(F_2)`. -/
def tensorLiftHom :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) →* Matrix.GeneralLinearGroup (Fin 4) (ZMod 2) where
  toFun X :=
    { val := tensorLift X.val
      inv := tensorLift X⁻¹.val
      val_inv := by rw [← tensorLift_mul, Units.mul_inv, tensorLift_one]
      inv_val := by rw [← tensorLift_mul, Units.inv_mul, tensorLift_one] }
  map_one' := Units.ext tensorLift_one
  map_mul' X Y := Units.ext (tensorLift_mul X.val Y.val)

@[simp, grind =] theorem tensorLiftHom_apply_val (X : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) :
    (tensorLiftHom X).val = tensorLift X.val := rfl

/-- Auxiliary equivalence between multiplicativity of a coordinate linear map
`AlgOfMat M → AlgOfMat M'` with matrix `X` and the matrix identity `tensorLift X * M' = M * X`. -/
theorem algHom_iff_tensorLift_mul (M M' : StructMat)
    (X : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    let φ : AlgOfMat M → AlgOfMat M' := fun v ↦
      ⟨(v.val.1 * X 0 0 + v.val.2 * X 1 0, v.val.1 * X 0 1 + v.val.2 * X 1 1)⟩
    (∀ u v : AlgOfMat M, φ (u * v) = φ u * φ v) ↔ tensorLift X * M' = M * X := by
  intro φ
  constructor
  · intro hmul
    have h00 := hmul (AlgOfMat.e₀ M) (AlgOfMat.e₀ M)
    have h11 := hmul (AlgOfMat.e₁ M) (AlgOfMat.e₁ M)
    have h01 := hmul (AlgOfMat.e₀ M) (AlgOfMat.e₁ M)
    have h10 := hmul (AlgOfMat.e₁ M) (AlgOfMat.e₀ M)
    have h00_1 := congrArg (Prod.fst ∘ OfBilin.val) h00
    have h00_2 := congrArg (Prod.snd ∘ OfBilin.val) h00
    have h11_1 := congrArg (Prod.fst ∘ OfBilin.val) h11
    have h11_2 := congrArg (Prod.snd ∘ OfBilin.val) h11
    have h01_1 := congrArg (Prod.fst ∘ OfBilin.val) h01
    have h01_2 := congrArg (Prod.snd ∘ OfBilin.val) h01
    have h10_1 := congrArg (Prod.fst ∘ OfBilin.val) h10
    have h10_2 := congrArg (Prod.snd ∘ OfBilin.val) h10
    dsimp only [φ, AlgOfMat.e₀, AlgOfMat.e₁, Function.comp_apply] at h00_1 h00_2 h11_1 h11_2
    dsimp only [φ, AlgOfMat.e₀, AlgOfMat.e₁, Function.comp_apply] at h01_1 h01_2 h10_1 h10_2
    simp only [OfBilin.mul_val, bilinOfMat_apply, zero_mul, one_mul, add_zero] at h00_1 h00_2
    simp only [OfBilin.mul_val, bilinOfMat_apply, zero_mul, one_mul, zero_add, add_zero] at h11_1
    simp only [OfBilin.mul_val, bilinOfMat_apply, zero_mul, one_mul, zero_add, add_zero] at h11_2
    simp only [OfBilin.mul_val, bilinOfMat_apply, zero_mul, one_mul, zero_add, add_zero] at h01_1
    simp only [OfBilin.mul_val, bilinOfMat_apply, zero_mul, one_mul, zero_add, add_zero] at h01_2
    simp only [OfBilin.mul_val, bilinOfMat_apply, zero_mul, one_mul, zero_add, add_zero] at h10_1
    simp only [OfBilin.mul_val, bilinOfMat_apply, zero_mul, one_mul, zero_add, add_zero] at h10_2
    have sq00 : X 0 0 * X 0 0 = X 0 0 := by rw [← sq]; exact zmod2_pow_two (X 0 0)
    have sq01 : X 0 1 * X 0 1 = X 0 1 := by rw [← sq]; exact zmod2_pow_two (X 0 1)
    have sq10 : X 1 0 * X 1 0 = X 1 0 := by rw [← sq]; exact zmod2_pow_two (X 1 0)
    have sq11 : X 1 1 * X 1 1 = X 1 1 := by rw [← sq]; exact zmod2_pow_two (X 1 1)
    simp only [sq00, sq01, sq10, sq11] at h00_1 h00_2 h11_1 h11_2
    have hFin4 : ∀ (P : Fin 4 → Prop), P 0 → P 1 → P 2 → P 3 → ∀ i, P i := by
      intro P h0 h1 h2 h3 i; fin_cases i <;> assumption
    have hFin2 : ∀ (P : Fin 2 → Prop), P 0 → P 1 → ∀ j, P j := by
      intro P h0 h1 j; fin_cases j <;> assumption
    ext i j
    revert i j
    refine hFin4 _ ?_ ?_ ?_ ?_ <;> refine hFin2 _ ?_ ?_ <;>
      (dsimp only [tensorLift]
       simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_four])
    · rw [h00_1]; ring
    · rw [h00_2]; ring
    · rw [h11_1]; ring
    · rw [h11_2]; ring
    · rw [h01_1]
    · rw [h01_2]
    · rw [h10_1]; ring
    · rw [h10_2]; ring
  · intro hmat u v
    have h00 := congrFun₂ hmat 0 0
    have h01 := congrFun₂ hmat 0 1
    have h10 := congrFun₂ hmat 1 0
    have h11 := congrFun₂ hmat 1 1
    have h20 := congrFun₂ hmat 2 0
    have h21 := congrFun₂ hmat 2 1
    have h30 := congrFun₂ hmat 3 0
    have h31 := congrFun₂ hmat 3 1
    dsimp only [tensorLift] at h00 h01 h10 h11 h20 h21 h30 h31
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
      Fin.sum_univ_four] at h00 h01 h10 h11 h20 h21 h30 h31
    apply OfBilin.ext
    ext
    · simp only [φ, OfBilin.mul_val, bilinOfMat_apply]
      calc
        (u.val.1 * v.val.1 * M 0 0 + u.val.2 * v.val.2 * M 1 0 +
            u.val.1 * v.val.2 * M 2 0 + u.val.2 * v.val.1 * M 3 0) * X 0 0 +
          (u.val.1 * v.val.1 * M 0 1 + u.val.2 * v.val.2 * M 1 1 +
            u.val.1 * v.val.2 * M 2 1 + u.val.2 * v.val.1 * M 3 1) * X 1 0
        _ = u.val.1 * v.val.1 * (M 0 0 * X 0 0 + M 0 1 * X 1 0) +
            u.val.2 * v.val.2 * (M 1 0 * X 0 0 + M 1 1 * X 1 0) +
            u.val.1 * v.val.2 * (M 2 0 * X 0 0 + M 2 1 * X 1 0) +
            u.val.2 * v.val.1 * (M 3 0 * X 0 0 + M 3 1 * X 1 0) := by ring
        _ = _ := by
          rw [← h00, ← h10, ← h20, ← h30]
          ring_nf
          simp only [zmod2_pow_two]
          ring
    · simp only [φ, OfBilin.mul_val, bilinOfMat_apply]
      calc
        (u.val.1 * v.val.1 * M 0 0 + u.val.2 * v.val.2 * M 1 0 +
            u.val.1 * v.val.2 * M 2 0 + u.val.2 * v.val.1 * M 3 0) * X 0 1 +
          (u.val.1 * v.val.1 * M 0 1 + u.val.2 * v.val.2 * M 1 1 +
            u.val.1 * v.val.2 * M 2 1 + u.val.2 * v.val.1 * M 3 1) * X 1 1
        _ = u.val.1 * v.val.1 * (M 0 0 * X 0 1 + M 0 1 * X 1 1) +
            u.val.2 * v.val.2 * (M 1 0 * X 0 1 + M 1 1 * X 1 1) +
            u.val.1 * v.val.2 * (M 2 0 * X 0 1 + M 2 1 * X 1 1) +
            u.val.2 * v.val.1 * (M 3 0 * X 0 1 + M 3 1 * X 1 1) := by ring
        _ = _ := by
          rw [← h01, ← h11, ← h21, ← h31]
          ring_nf
          simp only [zmod2_pow_two]
          ring

/-- Construct an algebra isomorphism `AlgOfMat M ≃ₙₐ[ZMod 2] AlgOfMat M'` from an invertible matrix
`X : GL (Fin 2) (ZMod 2)` satisfying `tensorLift X.val * M' = M * X.val`. -/
def algEquivOfGL2 {M M' : StructMat}
    (X : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2))
    (hmat : tensorLift X.val * M' = M * X.val) :
    AlgOfMat M ≃ₙₐ[ZMod 2] AlgOfMat M' where
  toFun v := ⟨(v.val.1 * X.val 0 0 + v.val.2 * X.val 1 0,
    v.val.1 * X.val 0 1 + v.val.2 * X.val 1 1)⟩
  invFun w := ⟨(w.val.1 * X⁻¹.val 0 0 + w.val.2 * X⁻¹.val 1 0,
    w.val.1 * X⁻¹.val 0 1 + w.val.2 * X⁻¹.val 1 1)⟩
  left_inv v := by
    have h00 := congrFun₂ X.mul_inv 0 0
    have h01 := congrFun₂ X.mul_inv 0 1
    have h10 := congrFun₂ X.mul_inv 1 0
    have h11 := congrFun₂ X.mul_inv 1 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h01 h10 h11
    ext
    · calc
        (v.val.1 * X.val 0 0 + v.val.2 * X.val 1 0) * X⁻¹.val 0 0 +
            (v.val.1 * X.val 0 1 + v.val.2 * X.val 1 1) * X⁻¹.val 1 0
          = v.val.1 * (X.val 0 0 * X⁻¹.val 0 0 + X.val 0 1 * X⁻¹.val 1 0) +
            v.val.2 * (X.val 1 0 * X⁻¹.val 0 0 + X.val 1 1 * X⁻¹.val 1 0) := by ring
        _ = v.val.1 := by rw [h00, h10]; simp
    · calc
        (v.val.1 * X.val 0 0 + v.val.2 * X.val 1 0) * X⁻¹.val 0 1 +
            (v.val.1 * X.val 0 1 + v.val.2 * X.val 1 1) * X⁻¹.val 1 1
          = v.val.1 * (X.val 0 0 * X⁻¹.val 0 1 + X.val 0 1 * X⁻¹.val 1 1) +
            v.val.2 * (X.val 1 0 * X⁻¹.val 0 1 + X.val 1 1 * X⁻¹.val 1 1) := by ring
        _ = v.val.2 := by rw [h01, h11]; simp
  right_inv w := by
    have h00 := congrFun₂ X.inv_mul 0 0
    have h01 := congrFun₂ X.inv_mul 0 1
    have h10 := congrFun₂ X.inv_mul 1 0
    have h11 := congrFun₂ X.inv_mul 1 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h01 h10 h11
    ext
    · calc
        (w.val.1 * X⁻¹.val 0 0 + w.val.2 * X⁻¹.val 1 0) * X.val 0 0 +
            (w.val.1 * X⁻¹.val 0 1 + w.val.2 * X⁻¹.val 1 1) * X.val 1 0
          = w.val.1 * (X⁻¹.val 0 0 * X.val 0 0 + X⁻¹.val 0 1 * X.val 1 0) +
            w.val.2 * (X⁻¹.val 1 0 * X.val 0 0 + X⁻¹.val 1 1 * X.val 1 0) := by ring
        _ = w.val.1 := by rw [h00, h10]; simp
    · calc
        (w.val.1 * X⁻¹.val 0 0 + w.val.2 * X⁻¹.val 1 0) * X.val 0 1 +
            (w.val.1 * X⁻¹.val 0 1 + w.val.2 * X⁻¹.val 1 1) * X.val 1 1
          = w.val.1 * (X⁻¹.val 0 0 * X.val 0 1 + X⁻¹.val 0 1 * X.val 1 1) +
            w.val.2 * (X⁻¹.val 1 0 * X.val 0 1 + X⁻¹.val 1 1 * X.val 1 1) := by ring
        _ = w.val.2 := by rw [h01, h11]; simp
  map_add' v₁ v₂ := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring
  map_mul' := (algHom_iff_tensorLift_mul M M' X.val).mpr hmat

/-- **Proposition 1 (`pro:iso-criterion`, matrix form)**: `AlgOfMat M` and `AlgOfMat M'` are
isomorphic if and only if there exists `X ∈ GL_2(F_2)` such that `M' = (X⁻¹)~ M X`
(equivalently `X~ M' = M X`). -/
theorem algEquiv_algOfMat_iff_exists_gl2 (M M' : StructMat) :
    Nonempty (AlgOfMat M ≃ₙₐ[ZMod 2] AlgOfMat M') ↔
      ∃ X : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2),
        M' = tensorLift X⁻¹.val * M * X.val := by
  constructor
  · rintro ⟨φ⟩
    let X0 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => (φ (AlgOfMat.e₀ M)).val.1 | 0, 1 => (φ (AlgOfMat.e₀ M)).val.2
        | 1, 0 => (φ (AlgOfMat.e₁ M)).val.1 | 1, 1 => (φ (AlgOfMat.e₁ M)).val.2
    let Y0 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => (φ.symm (AlgOfMat.e₀ M')).val.1 | 0, 1 => (φ.symm (AlgOfMat.e₀ M')).val.2
        | 1, 0 => (φ.symm (AlgOfMat.e₁ M')).val.1 | 1, 1 => (φ.symm (AlgOfMat.e₁ M')).val.2
    have hφ : ∀ v : AlgOfMat M, φ v =
        ⟨(v.val.1 * X0 0 0 + v.val.2 * X0 1 0, v.val.1 * X0 0 1 + v.val.2 * X0 1 1)⟩ := by
      intro v
      have hv : v = v.val.1 • AlgOfMat.e₀ M + v.val.2 • AlgOfMat.e₁ M := by
        ext <;> simp [AlgOfMat.e₀, AlgOfMat.e₁]
      conv_lhs => rw [hv, map_add, map_smul, map_smul]
      ext <;> simp [X0]
    have hφsymm : ∀ w : AlgOfMat M', φ.symm w =
        ⟨(w.val.1 * Y0 0 0 + w.val.2 * Y0 1 0, w.val.1 * Y0 0 1 + w.val.2 * Y0 1 1)⟩ := by
      intro w
      have hw : w = w.val.1 • AlgOfMat.e₀ M' + w.val.2 • AlgOfMat.e₁ M' := by
        ext <;> simp [AlgOfMat.e₀, AlgOfMat.e₁]
      conv_lhs => rw [hw, map_add, map_smul, map_smul]
      ext <;> simp [Y0]
    have hXY : X0 * Y0 = 1 := by
      have h0 := φ.symm_apply_apply (AlgOfMat.e₀ M)
      have h1 := φ.symm_apply_apply (AlgOfMat.e₁ M)
      rw [hφ, hφsymm] at h0 h1
      ext i j; fin_cases i <;> fin_cases j
      · simpa [Matrix.mul_apply, Fin.sum_univ_two, AlgOfMat.e₀] using
          congrArg (Prod.fst ∘ OfBilin.val) h0
      · simpa [Matrix.mul_apply, Fin.sum_univ_two, AlgOfMat.e₀] using
          congrArg (Prod.snd ∘ OfBilin.val) h0
      · simpa [Matrix.mul_apply, Fin.sum_univ_two, AlgOfMat.e₁] using
          congrArg (Prod.fst ∘ OfBilin.val) h1
      · simpa [Matrix.mul_apply, Fin.sum_univ_two, AlgOfMat.e₁] using
          congrArg (Prod.snd ∘ OfBilin.val) h1
    have hYX : Y0 * X0 = 1 := by
      have h0 := φ.apply_symm_apply (AlgOfMat.e₀ M')
      have h1 := φ.apply_symm_apply (AlgOfMat.e₁ M')
      rw [hφsymm, hφ] at h0 h1
      ext i j; fin_cases i <;> fin_cases j
      · simpa [Matrix.mul_apply, Fin.sum_univ_two, AlgOfMat.e₀] using
          congrArg (Prod.fst ∘ OfBilin.val) h0
      · simpa [Matrix.mul_apply, Fin.sum_univ_two, AlgOfMat.e₀] using
          congrArg (Prod.snd ∘ OfBilin.val) h0
      · simpa [Matrix.mul_apply, Fin.sum_univ_two, AlgOfMat.e₁] using
          congrArg (Prod.fst ∘ OfBilin.val) h1
      · simpa [Matrix.mul_apply, Fin.sum_univ_two, AlgOfMat.e₁] using
          congrArg (Prod.snd ∘ OfBilin.val) h1
    let X : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) := ⟨X0, Y0, hXY, hYX⟩
    have hmat : tensorLift X.val * M' = M * X.val := by
      refine (algHom_iff_tensorLift_mul M M' X.val).mp fun u v ↦ ?_
      simpa only [X, hφ] using map_mul φ u v
    refine ⟨X, ?_⟩
    calc
      M' = 1 * M' := (Matrix.one_mul M').symm
      _ = (tensorLift X⁻¹.val * tensorLift X.val) * M' := by
        rw [← tensorLift_mul, Units.inv_mul, tensorLift_one]
      _ = tensorLift X⁻¹.val * (tensorLift X.val * M') := Matrix.mul_assoc _ _ _
      _ = tensorLift X⁻¹.val * M * X.val := by rw [hmat, Matrix.mul_assoc]
  · rintro ⟨X, rfl⟩
    refine ⟨algEquivOfGL2 X ?_⟩
    calc
      tensorLift X.val * (tensorLift X⁻¹.val * M * X.val)
        = (tensorLift X.val * tensorLift X⁻¹.val) * (M * X.val) := by
          simp only [Matrix.mul_assoc]
      _ = M * X.val := by
          rw [← tensorLift_mul, Units.mul_inv, tensorLift_one, Matrix.one_mul]

/-- **Proposition 1 (`pro:iso-criterion`, general basis form)**: Two two-dimensional
nonassociative `ZMod 2`-algebras `A` and `A'` with ordered bases `b` and `b'` are isomorphic if
and only if there exists `X ∈ GL_2(F_2)` such that `M' = (X⁻¹)~ M X`. -/
theorem algEquiv_iff_exists_gl2 {A A' : Type*} [NonUnitalNonAssocRing A] [Module (ZMod 2) A]
    [NonUnitalNonAssocRing A'] [Module (ZMod 2) A']
    (b : Module.Basis (Fin 2) (ZMod 2) A) (b' : Module.Basis (Fin 2) (ZMod 2) A') :
    Nonempty (A ≃ₙₐ[ZMod 2] A') ↔
      ∃ X : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2),
        structMatOfBasis b' = tensorLift X⁻¹.val * structMatOfBasis b * X.val := by
  rw [← algEquiv_algOfMat_iff_exists_gl2]
  exact ⟨fun ⟨φ⟩ ↦ ⟨(nonUnitalAlgEquivAlgOfMat b).symm.trans
      (φ.trans (nonUnitalAlgEquivAlgOfMat b'))⟩,
    fun ⟨ψ⟩ ↦ ⟨(nonUnitalAlgEquivAlgOfMat b).trans
      (ψ.trans (nonUnitalAlgEquivAlgOfMat b').symm)⟩⟩

/-- The matrix rank of `M : StructMat` equals the product rank `dim_{F_2}(A²)` of `AlgOfMat M`. -/
theorem matrix_rank_eq_productRank (M : StructMat) :
    M.rank = productRank (ZMod 2) (AlgOfMat M) := by
  rw [productRank_def]
  have hsub :
      (Submodule.span (ZMod 2) (Set.range (Matrix.col (Matrix.transpose M)))).map
        (AlgOfMat.linearEquivFin M).toLinearMap =
      derivedSquareSubmodule (ZMod 2) (AlgOfMat M) := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe]
      fin_cases i
      · convert mul_mem_derivedSquareSubmodule (AlgOfMat.e₀ M) (AlgOfMat.e₀ M) using 1
        apply OfBilin.ext; ext <;> simp [AlgOfMat.e₀]
      · convert mul_mem_derivedSquareSubmodule (AlgOfMat.e₁ M) (AlgOfMat.e₁ M) using 1
        apply OfBilin.ext; ext <;> simp [AlgOfMat.e₁]
      · convert mul_mem_derivedSquareSubmodule (AlgOfMat.e₀ M) (AlgOfMat.e₁ M) using 1
        apply OfBilin.ext; ext <;> simp [AlgOfMat.e₀, AlgOfMat.e₁]
      · convert mul_mem_derivedSquareSubmodule (AlgOfMat.e₁ M) (AlgOfMat.e₀ M) using 1
        apply OfBilin.ext; ext <;> simp [AlgOfMat.e₀, AlgOfMat.e₁]
    · rw [derivedSquareSubmodule_le_iff]
      intro x y
      refine Submodule.mem_map.mpr ⟨fun j : Fin 2 ↦ (x * y).val.1 * (if j = 0 then 1 else 0) +
        (x * y).val.2 * (if j = 1 then 1 else 0), ?_, ?_⟩
      · have hcomb :
            (fun j : Fin 2 ↦ (x * y).val.1 * (if j = 0 then 1 else 0) +
              (x * y).val.2 * (if j = 1 then 1 else 0)) =
            (x.val.1 * y.val.1) • Matrix.col (Matrix.transpose M) 0 +
            (x.val.2 * y.val.2) • Matrix.col (Matrix.transpose M) 1 +
            (x.val.1 * y.val.2) • Matrix.col (Matrix.transpose M) 2 +
            (x.val.2 * y.val.1) • Matrix.col (Matrix.transpose M) 3 := by
          ext j; fin_cases j <;>
            simp [OfBilin.mul_val, bilinOfMat_apply]
        rw [hcomb]
        refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      · apply OfBilin.ext; ext <;> simp
  rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols, ← hsub]
  exact ((AlgOfMat.linearEquivFin M).submoduleMap _).finrank_eq

/-- **Corollary 1 (`cor:rank`)**: Isomorphic two-dimensional algebras over `ZMod 2` have equal
structure-matrix rank. -/
theorem matrix_rank_eq_of_algEquiv {M M' : StructMat}
    (φ : AlgOfMat M ≃ₙₐ[ZMod 2] AlgOfMat M') : M.rank = M'.rank := by
  rw [matrix_rank_eq_productRank, matrix_rank_eq_productRank]
  exact productRank_congr φ

/-! ### 3. Linear Independence of Monomials and Endo-Commutativity Criterion (Section 3) -/

/-- The nine multivariate polynomials `X₁, ..., X₉ ∈ F_2[x₁, x₂, y₁, y₂]` of Section 3:
`x₁ y₁`, `x₂ y₂`, `x₁ y₂`, `x₂ y₁`, `x₁ x₂ y₁ y₂`, `x₁ y₁ y₂`, `x₁ x₂ y₁`, `x₁ x₂ y₂`,
`x₂ y₁ y₂`. -/
noncomputable def polyX (i : Fin 9) : MvPolynomial (Fin 4) (ZMod 2) :=
  let x₁ : MvPolynomial (Fin 4) (ZMod 2) := MvPolynomial.X 0
  let x₂ : MvPolynomial (Fin 4) (ZMod 2) := MvPolynomial.X 1
  let y₁ : MvPolynomial (Fin 4) (ZMod 2) := MvPolynomial.X 2
  let y₂ : MvPolynomial (Fin 4) (ZMod 2) := MvPolynomial.X 3
  match i with
  | 0 => x₁ * y₁
  | 1 => x₂ * y₂
  | 2 => x₁ * y₂
  | 3 => x₂ * y₁
  | 4 => x₁ * x₂ * y₁ * y₂
  | 5 => x₁ * y₁ * y₂
  | 6 => x₁ * x₂ * y₁
  | 7 => x₁ * x₂ * y₂
  | 8 => x₂ * y₁ * y₂

/-- Evaluation of `polyX i` at `(x₁, x₂, y₁, y₂) : (ZMod 2)^4`. -/
def evalPolyX (i : Fin 9) (x₁ x₂ y₁ y₂ : ZMod 2) : ZMod 2 :=
  match i with
  | 0 => x₁ * y₁
  | 1 => x₂ * y₂
  | 2 => x₁ * y₂
  | 3 => x₂ * y₁
  | 4 => x₁ * x₂ * y₁ * y₂
  | 5 => x₁ * y₁ * y₂
  | 6 => x₁ * x₂ * y₁
  | 7 => x₁ * x₂ * y₂
  | 8 => x₂ * y₁ * y₂

private theorem eval_polyX (i : Fin 9) (v : Fin 4 → ZMod 2) :
    MvPolynomial.eval v (polyX i) = evalPolyX i (v 0) (v 1) (v 2) (v 3) := by
  fin_cases i <;> simp [polyX, evalPolyX]

private theorem sum_fin9_eq (f : Fin 9 → ZMod 2) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  have h : ∑ i : Fin 9, f i =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  rw [h]
  ring

/-- **Lemma 2 (`lem:lin-indep`, function form)**: The nine polynomial functions `X₁, ..., X₉` on
`F_2⁴` are linearly independent over `F_2`. -/
theorem linearIndependent_evalPolyX :
    LinearIndependent (ZMod 2)
      (fun i (v : Fin 4 → ZMod 2) ↦ evalPolyX i (v 0) (v 1) (v 2) (v 3)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hev (a b c d : ZMod 2) :
      g 0 * evalPolyX 0 a b c d + g 1 * evalPolyX 1 a b c d + g 2 * evalPolyX 2 a b c d +
      g 3 * evalPolyX 3 a b c d + g 4 * evalPolyX 4 a b c d + g 5 * evalPolyX 5 a b c d +
      g 6 * evalPolyX 6 a b c d + g 7 * evalPolyX 7 a b c d + g 8 * evalPolyX 8 a b c d = 0 := by
    have h0 := congrFun hg (fun k : Fin 4 ↦ match k with | 0 => a | 1 => b | 2 => c | 3 => d)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    rw [sum_fin9_eq] at h0
    exact h0
  have h00 := hev 1 0 1 0
  have h01 := hev 0 1 0 1
  have h02 := hev 1 0 0 1
  have h03 := hev 0 1 1 0
  have h05 := hev 1 0 1 1
  have h06 := hev 1 1 1 0
  have h07 := hev 1 1 0 1
  have h08 := hev 0 1 1 1
  have h04 := hev 1 1 1 1
  simp only [evalPolyX, mul_zero, mul_one, add_zero, zero_add] at h00 h01 h02
  simp only [evalPolyX, mul_zero, mul_one, add_zero, zero_add] at h03 h04 h05
  simp only [evalPolyX, mul_zero, mul_one, add_zero, zero_add] at h06 h07 h08
  rw [h00, h02, zero_add, zero_add] at h05
  rw [h00, h03, zero_add, zero_add] at h06
  rw [h01, h02, zero_add, zero_add] at h07
  rw [h01, h03, zero_add, zero_add] at h08
  rw [h00, h01, h02, h03, h05, h06, h07, h08] at h04
  simp only [zero_add, add_zero] at h04
  intro i
  fin_cases i <;> assumption

/-- **Lemma 2 (`lem:lin-indep`, polynomial form)**: The nine polynomials `X₁, ..., X₉` are
linearly independent over `F_2`. -/
theorem linearIndependent_polyX : LinearIndependent (ZMod 2) polyX := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine Fintype.linearIndependent_iff.mp linearIndependent_evalPolyX g ?_
  ext v
  have hv := congrArg (MvPolynomial.eval v) hg
  simp only [map_sum, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
    eval_polyX, Finset.sum_apply, map_zero, Pi.zero_apply] at hv ⊢
  exact hv

/-- A linear combination of the nine monomials `evalPolyX i` vanishes identically on `F_2⁴` if and
only if every coefficient is `0`. -/
theorem forall_sum_evalPolyX_eq_zero_iff (c : Fin 9 → ZMod 2) :
    (∀ x₁ x₂ y₁ y₂ : ZMod 2, ∑ i : Fin 9, c i * evalPolyX i x₁ x₂ y₁ y₂ = 0) ↔
      ∀ i : Fin 9, c i = 0 := by
  constructor
  · intro hall
    have hfun : ∑ i : Fin 9, c i • (fun v : Fin 4 → ZMod 2 ↦ evalPolyX i (v 0) (v 1) (v 2) (v 3)) =
        0 := by
      ext v
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
        hall (v 0) (v 1) (v 2) (v 3)
    exact Fintype.linearIndependent_iff.mp linearIndependent_evalPolyX c hfun
  · intro hc x₁ x₂ y₁ y₂
    simp [hc]

/-- The eight trilinear polynomials `Z₁, ..., Z₈ ∈ F_2[x₁, x₂, y₁, y₂, z₁, z₂]` of Section 5:
`x₁ y₁ z₁`, `x₁ y₁ z₂`, `x₁ y₂ z₁`, `x₁ y₂ z₂`, `x₂ y₁ z₁`, `x₂ y₁ z₂`, `x₂ y₂ z₁`,
`x₂ y₂ z₂`. -/
noncomputable def polyZ (i : Fin 8) : MvPolynomial (Fin 6) (ZMod 2) :=
  let x₁ : MvPolynomial (Fin 6) (ZMod 2) := MvPolynomial.X 0
  let x₂ : MvPolynomial (Fin 6) (ZMod 2) := MvPolynomial.X 1
  let y₁ : MvPolynomial (Fin 6) (ZMod 2) := MvPolynomial.X 2
  let y₂ : MvPolynomial (Fin 6) (ZMod 2) := MvPolynomial.X 3
  let z₁ : MvPolynomial (Fin 6) (ZMod 2) := MvPolynomial.X 4
  let z₂ : MvPolynomial (Fin 6) (ZMod 2) := MvPolynomial.X 5
  match i with
  | 0 => x₁ * y₁ * z₁
  | 1 => x₁ * y₁ * z₂
  | 2 => x₁ * y₂ * z₁
  | 3 => x₁ * y₂ * z₂
  | 4 => x₂ * y₁ * z₁
  | 5 => x₂ * y₁ * z₂
  | 6 => x₂ * y₂ * z₁
  | 7 => x₂ * y₂ * z₂

/-- Evaluation of `polyZ i` at `(x₁, x₂, y₁, y₂, z₁, z₂) : (ZMod 2)^6`. -/
def evalPolyZ (i : Fin 8) (x₁ x₂ y₁ y₂ z₁ z₂ : ZMod 2) : ZMod 2 :=
  match i with
  | 0 => x₁ * y₁ * z₁
  | 1 => x₁ * y₁ * z₂
  | 2 => x₁ * y₂ * z₁
  | 3 => x₁ * y₂ * z₂
  | 4 => x₂ * y₁ * z₁
  | 5 => x₂ * y₁ * z₂
  | 6 => x₂ * y₂ * z₁
  | 7 => x₂ * y₂ * z₂

private theorem eval_polyZ (i : Fin 8) (v : Fin 6 → ZMod 2) :
    MvPolynomial.eval v (polyZ i) = evalPolyZ i (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  fin_cases i <;> simp [polyZ, evalPolyZ]

/-- **Lemma 7 (`lem:lin-indep2`, function form)**: The eight trilinear polynomial functions
`Z₁, ..., Z₈` on `F_2⁶` are linearly independent over `F_2`. -/
theorem linearIndependent_evalPolyZ :
    LinearIndependent (ZMod 2)
      (fun i (v : Fin 6 → ZMod 2) ↦ evalPolyZ i (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hev (a b c d e f : ZMod 2) :
      ∑ i : Fin 8, g i * evalPolyZ i a b c d e f = 0 := by
    have h0 := congrFun hg (fun k : Fin 6 ↦
      match k with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f)
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h0
  intro i
  fin_cases i
  · simpa [Fin.sum_univ_eight, evalPolyZ] using hev 1 0 1 0 1 0
  · simpa [Fin.sum_univ_eight, evalPolyZ] using hev 1 0 1 0 0 1
  · simpa [Fin.sum_univ_eight, evalPolyZ] using hev 1 0 0 1 1 0
  · simpa [Fin.sum_univ_eight, evalPolyZ] using hev 1 0 0 1 0 1
  · simpa [Fin.sum_univ_eight, evalPolyZ] using hev 0 1 1 0 1 0
  · simpa [Fin.sum_univ_eight, evalPolyZ] using hev 0 1 1 0 0 1
  · simpa [Fin.sum_univ_eight, evalPolyZ] using hev 0 1 0 1 1 0
  · simpa [Fin.sum_univ_eight, evalPolyZ] using hev 0 1 0 1 0 1

/-- **Lemma 7 (`lem:lin-indep2`, polynomial form)**: The eight polynomials `Z₁, ..., Z₈` are
linearly independent over `F_2`. -/
theorem linearIndependent_polyZ : LinearIndependent (ZMod 2) polyZ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine Fintype.linearIndependent_iff.mp linearIndependent_evalPolyZ g ?_
  ext v
  have hv := congrArg (MvPolynomial.eval v) hg
  simp only [map_sum, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
    eval_polyZ, Finset.sum_apply, map_zero, Pi.zero_apply] at hv ⊢
  exact hv

/-- The eight polynomial equations (Section 3, eq. (8)) characterizing endo-commutativity of a
two-dimensional `F_2`-algebra with structure matrix `M`. -/
def IsEndoCommutativeMat (M : StructMat) : Prop :=
  let a₁ := M 0 0; let b₁ := M 0 1; let a₂ := M 1 0; let b₂ := M 1 1
  let a₃ := M 2 0; let b₃ := M 2 1; let a₄ := M 3 0; let b₄ := M 3 1
  (a₁ * a₂ + a₂ * b₁ * b₂ + a₁ * a₃ * b₂ + a₂ * a₄ * b₁ +
      a₁ * a₃ + a₂ * b₃ + a₃ * b₃ + a₃ * a₄ * b₃ = 0) ∧
  (a₁ * a₂ + a₂ * b₁ * b₂ + a₂ * a₃ * b₁ + a₁ * a₄ * b₂ +
      a₁ * a₄ + a₂ * b₄ + a₃ * a₄ * b₄ + a₄ * b₄ = 0) ∧
  (a₁ * a₃ + a₁ * a₄ + a₄ * b₁ + a₂ * b₁ * b₃ +
      a₂ * b₁ * b₄ + a₁ * a₃ * b₄ + a₃ * b₁ + a₁ * a₄ * b₃ = 0) ∧
  (a₁ * a₂ * a₄ + a₂ * a₄ * b₄ + a₂ * b₂ * b₄ +
      a₁ * a₂ * a₃ + a₂ * b₂ * b₃ + a₂ * a₃ * b₃ = 0) ∧
  (a₁ * a₂ * b₁ + b₁ * b₂ + a₁ * b₂ * b₃ + a₂ * b₁ * b₄ +
      a₃ * b₁ + b₂ * b₃ + a₃ * b₃ + a₃ * b₃ * b₄ = 0) ∧
  (a₁ * a₂ * b₁ + b₁ * b₂ + a₂ * b₁ * b₃ + a₁ * b₂ * b₄ +
      a₄ * b₁ + b₂ * b₄ + a₄ * b₃ * b₄ + a₄ * b₄ = 0) ∧
  (a₁ * a₃ * b₁ + a₁ * a₄ * b₁ + a₄ * b₁ * b₄ +
      b₁ * b₂ * b₃ + b₁ * b₂ * b₄ + a₃ * b₁ * b₃ = 0) ∧
  (a₂ * a₃ * b₁ + a₂ * a₄ * b₁ + a₄ * b₂ * b₃ +
      b₂ * b₃ + b₂ * b₄ + a₂ * b₄ + a₂ * b₃ + a₃ * b₂ * b₄ = 0)

/-- Definitional characterization of `IsEndoCommutativeMat M`. -/
theorem IsEndoCommutativeMat_def (M : StructMat) :
    IsEndoCommutativeMat M ↔
      let a₁ := M 0 0; let b₁ := M 0 1; let a₂ := M 1 0; let b₂ := M 1 1
      let a₃ := M 2 0; let b₃ := M 2 1; let a₄ := M 3 0; let b₄ := M 3 1
      (a₁ * a₂ + a₂ * b₁ * b₂ + a₁ * a₃ * b₂ + a₂ * a₄ * b₁ +
          a₁ * a₃ + a₂ * b₃ + a₃ * b₃ + a₃ * a₄ * b₃ = 0) ∧
      (a₁ * a₂ + a₂ * b₁ * b₂ + a₂ * a₃ * b₁ + a₁ * a₄ * b₂ +
          a₁ * a₄ + a₂ * b₄ + a₃ * a₄ * b₄ + a₄ * b₄ = 0) ∧
      (a₁ * a₃ + a₁ * a₄ + a₄ * b₁ + a₂ * b₁ * b₃ +
          a₂ * b₁ * b₄ + a₁ * a₃ * b₄ + a₃ * b₁ + a₁ * a₄ * b₃ = 0) ∧
      (a₁ * a₂ * a₄ + a₂ * a₄ * b₄ + a₂ * b₂ * b₄ +
          a₁ * a₂ * a₃ + a₂ * b₂ * b₃ + a₂ * a₃ * b₃ = 0) ∧
      (a₁ * a₂ * b₁ + b₁ * b₂ + a₁ * b₂ * b₃ + a₂ * b₁ * b₄ +
          a₃ * b₁ + b₂ * b₃ + a₃ * b₃ + a₃ * b₃ * b₄ = 0) ∧
      (a₁ * a₂ * b₁ + b₁ * b₂ + a₂ * b₁ * b₃ + a₁ * b₂ * b₄ +
          a₄ * b₁ + b₂ * b₄ + a₄ * b₃ * b₄ + a₄ * b₄ = 0) ∧
      (a₁ * a₃ * b₁ + a₁ * a₄ * b₁ + a₄ * b₁ * b₄ +
          b₁ * b₂ * b₃ + b₁ * b₂ * b₄ + a₃ * b₁ * b₃ = 0) ∧
      (a₂ * a₃ * b₁ + a₂ * a₄ * b₁ + a₄ * b₂ * b₃ +
          b₂ * b₃ + b₂ * b₄ + a₂ * b₄ + a₂ * b₃ + a₃ * b₂ * b₄ = 0) := Iff.rfl

/-- Coefficient vector in `Fin 9 → ZMod 2` of the first-coordinate discrepancy
`(x² * y²)₁ + ((x * y)²)₁` in the monomial basis `X₁, ..., X₉`. -/
private def ecCoeffFst (M : StructMat) (i : Fin 9) : ZMod 2 :=
  let a₁ := M 0 0; let b₁ := M 0 1; let a₂ := M 1 0; let b₂ := M 1 1
  let a₃ := M 2 0; let b₃ := M 2 1; let a₄ := M 3 0; let b₄ := M 3 1
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => a₁ * a₂ + a₂ * b₁ * b₂ + a₁ * a₃ * b₂ + a₂ * a₄ * b₁ +
      a₁ * a₃ + a₂ * b₃ + a₃ * b₃ + a₃ * a₄ * b₃
  | 3 => a₁ * a₂ + a₂ * b₁ * b₂ + a₂ * a₃ * b₁ + a₁ * a₄ * b₂ +
      a₁ * a₄ + a₂ * b₄ + a₃ * a₄ * b₄ + a₄ * b₄
  | 4 => (a₁ + b₃ + b₄) * (a₃ + a₄) + a₂ * (b₃ + b₄) +
      (a₃ + a₄) * (a₁ * b₂ + a₂ * b₁ + a₃ * b₄ + a₄ * b₃)
  | 5 => (a₁ + a₄ * b₁) * (a₃ + a₄) + (a₂ * b₁ + a₁ * a₃) * (b₃ + b₄) +
      (a₃ + a₄) * (a₁ * b₃ + a₃ * b₁)
  | 6 => (a₁ + a₃ * b₁) * (a₃ + a₄) + (a₂ * b₁ + a₁ * a₄) * (b₃ + b₄) +
      (a₃ + a₄) * (a₁ * b₄ + a₄ * b₁)
  | 7 => (a₁ * a₂ + a₃ * b₂) * (a₃ + a₄) + a₂ * (a₄ + b₂) * (b₃ + b₄) +
      (a₃ + a₄) * (a₂ * b₃ + a₃ * b₂)
  | 8 => (a₁ * a₂ + a₄ * b₂) * (a₃ + a₄) + a₂ * (a₃ + b₂) * (b₃ + b₄) +
      (a₃ + a₄) * (a₂ * b₄ + a₄ * b₂)

/-- Coefficient vector in `Fin 9 → ZMod 2` of the second-coordinate discrepancy
`(x² * y²)₂ + ((x * y)²)₂` in the monomial basis `X₁, ..., X₉`. -/
private def ecCoeffSnd (M : StructMat) (i : Fin 9) : ZMod 2 :=
  let a₁ := M 0 0; let b₁ := M 0 1; let a₂ := M 1 0; let b₂ := M 1 1
  let a₃ := M 2 0; let b₃ := M 2 1; let a₄ := M 3 0; let b₄ := M 3 1
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => a₁ * a₂ * b₁ + b₁ * b₂ + a₁ * b₂ * b₃ + a₂ * b₁ * b₄ +
      a₃ * b₁ + b₂ * b₃ + a₃ * b₃ + a₃ * b₃ * b₄
  | 3 => a₁ * a₂ * b₁ + b₁ * b₂ + a₂ * b₁ * b₃ + a₁ * b₂ * b₄ +
      a₄ * b₁ + b₂ * b₄ + a₄ * b₃ * b₄ + a₄ * b₄
  | 4 => b₁ * (a₃ + a₄) + (b₂ + a₃ + a₄) * (b₃ + b₄) +
      (b₃ + b₄) * (a₁ * b₂ + a₂ * b₁ + a₃ * b₄ + a₄ * b₃)
  | 5 => b₁ * (a₁ + b₄) * (a₃ + a₄) + (b₁ * b₂ + a₁ * b₃) * (b₃ + b₄) +
      (b₃ + b₄) * (a₁ * b₃ + a₃ * b₁)
  | 6 => b₁ * (a₁ + b₃) * (a₃ + a₄) + (b₁ * b₂ + a₁ * b₄) * (b₃ + b₄) +
      (b₃ + b₄) * (a₁ * b₄ + a₄ * b₁)
  | 7 => (a₂ * b₁ + b₂ * b₃) * (a₃ + a₄) + (b₂ + a₂ * b₄) * (b₃ + b₄) +
      (b₃ + b₄) * (a₂ * b₃ + a₃ * b₂)
  | 8 => (a₂ * b₁ + b₂ * b₄) * (a₃ + a₄) + (b₂ + a₂ * b₃) * (b₃ + b₄) +
      (b₃ + b₄) * (a₂ * b₄ + a₄ * b₂)

private theorem ec_coord_fst_expansion (M : StructMat) (x₁ x₂ y₁ y₂ : ZMod 2) :
    (((⟨(x₁, x₂)⟩ : AlgOfMat M) * ⟨(x₁, x₂)⟩) * (⟨(y₁, y₂)⟩ * ⟨(y₁, y₂)⟩)).val.1 +
      ((⟨(x₁, x₂)⟩ : AlgOfMat M) * ⟨(y₁, y₂)⟩ * (⟨(x₁, x₂)⟩ * ⟨(y₁, y₂)⟩)).val.1 =
    ∑ i : Fin 9, ecCoeffFst M i * evalPolyX i x₁ x₂ y₁ y₂ := by
  rw [sum_fin9_eq]
  simp only [ecCoeffFst, evalPolyX, OfBilin.mul_val, bilinOfMat_apply, zero_mul, zero_add, add_zero]
  ring_nf
  simp only [zmod2_pow_two, zmod2_pow_three, zmod2_mul_two, zmod2_mul_three, zmod2_mul_four,
    add_zero]
  ring_nf
  simp only [zmod2_mul_two, add_zero]

private theorem ec_coord_snd_expansion (M : StructMat) (x₁ x₂ y₁ y₂ : ZMod 2) :
    (((⟨(x₁, x₂)⟩ : AlgOfMat M) * ⟨(x₁, x₂)⟩) * (⟨(y₁, y₂)⟩ * ⟨(y₁, y₂)⟩)).val.2 +
      ((⟨(x₁, x₂)⟩ : AlgOfMat M) * ⟨(y₁, y₂)⟩ * (⟨(x₁, x₂)⟩ * ⟨(y₁, y₂)⟩)).val.2 =
    ∑ i : Fin 9, ecCoeffSnd M i * evalPolyX i x₁ x₂ y₁ y₂ := by
  rw [sum_fin9_eq]
  simp only [ecCoeffSnd, evalPolyX, OfBilin.mul_val, bilinOfMat_apply, zero_mul, zero_add, add_zero]
  ring_nf
  simp only [zmod2_pow_two, zmod2_pow_three, zmod2_mul_two, zmod2_mul_three, zmod2_mul_four,
    add_zero]
  ring_nf
  simp only [zmod2_mul_two, add_zero]

private theorem ecCoeffs_eq_zero_iff (M : StructMat) :
    ((∀ i : Fin 9, ecCoeffFst M i = 0) ∧ (∀ i : Fin 9, ecCoeffSnd M i = 0)) ↔
      IsEndoCommutativeMat M := by
  have hfst_all : (∀ i : Fin 9, ecCoeffFst M i = 0) ↔
      ecCoeffFst M 2 = 0 ∧ ecCoeffFst M 3 = 0 ∧ ecCoeffFst M 4 = 0 ∧
      ecCoeffFst M 5 = 0 ∧ ecCoeffFst M 6 = 0 ∧ ecCoeffFst M 7 = 0 ∧ ecCoeffFst M 8 = 0 :=
    ⟨fun h ↦ ⟨h 2, h 3, h 4, h 5, h 6, h 7, h 8⟩,
     fun ⟨h2, h3, h4, h5, h6, h7, h8⟩ i ↦ by fin_cases i <;> first | rfl | assumption⟩
  have hsnd_all : (∀ i : Fin 9, ecCoeffSnd M i = 0) ↔
      ecCoeffSnd M 2 = 0 ∧ ecCoeffSnd M 3 = 0 ∧ ecCoeffSnd M 4 = 0 ∧
      ecCoeffSnd M 5 = 0 ∧ ecCoeffSnd M 6 = 0 ∧ ecCoeffSnd M 7 = 0 ∧ ecCoeffSnd M 8 = 0 :=
    ⟨fun h ↦ ⟨h 2, h 3, h 4, h 5, h 6, h 7, h 8⟩,
     fun ⟨h2, h3, h4, h5, h6, h7, h8⟩ i ↦ by fin_cases i <;> first | rfl | assumption⟩
  rw [hfst_all, hsnd_all]
  simp only [ecCoeffFst, ecCoeffSnd, IsEndoCommutativeMat]
  constructor
  · rintro ⟨⟨h1, h2, _, h3, _, h4, _⟩, ⟨h5, h6, _, h7, _, h8, _⟩⟩
    refine ⟨h1, h2, ?_, ?_, h5, h6, ?_, ?_⟩
    · convert h3 using 1; ring_nf; simp only [zmod2_pow_two, zmod2_mul_two, add_zero]
    · convert h4 using 1; ring_nf; simp only [zmod2_pow_two, zmod2_mul_two, add_zero]
    · convert h7 using 1; ring_nf; simp only [zmod2_pow_two, zmod2_mul_two, add_zero]
    · convert h8 using 1; ring_nf; simp only [zmod2_pow_two, zmod2_mul_two, add_zero]
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨⟨h1, h2, ?_, ?_, ?_, ?_, ?_⟩, ⟨h5, h6, ?_, ?_, ?_, ?_, ?_⟩⟩
    · have hsum : (M 0 0 * M 1 0 + M 1 0 * M 0 1 * M 1 1 + M 0 0 * M 2 0 * M 1 1 +
          M 1 0 * M 3 0 * M 0 1 + M 0 0 * M 2 0 + M 1 0 * M 2 1 + M 2 0 * M 2 1 +
          M 2 0 * M 3 0 * M 2 1) +
        (M 0 0 * M 1 0 + M 1 0 * M 0 1 * M 1 1 + M 1 0 * M 2 0 * M 0 1 +
          M 0 0 * M 3 0 * M 1 1 + M 0 0 * M 3 0 + M 1 0 * M 3 1 + M 2 0 * M 3 0 * M 3 1 +
          M 3 0 * M 3 1) = 0 := by rw [h1, h2, add_zero]
      convert hsum using 1; ring_nf
      simp only [zmod2_pow_two, (by decide : (2 : ZMod 2) = 0), mul_zero, add_zero]
      ring_nf; simp only [zmod2_mul_two, add_zero]
    · convert h3 using 1; ring_nf; simp only [zmod2_pow_two, zmod2_mul_two, add_zero]
    · convert h3 using 1; ring_nf; simp only [zmod2_pow_two, zmod2_mul_two, add_zero]
    · convert h4 using 1; ring_nf; simp only [zmod2_pow_two, zmod2_mul_two, add_zero]
    · convert h4 using 1; ring_nf; simp only [zmod2_pow_two, zmod2_mul_two, add_zero]
    · have hsum : (M 0 0 * M 1 0 * M 0 1 + M 0 1 * M 1 1 + M 0 0 * M 1 1 * M 2 1 +
          M 1 0 * M 0 1 * M 3 1 + M 2 0 * M 0 1 + M 1 1 * M 2 1 + M 2 0 * M 2 1 +
          M 2 0 * M 2 1 * M 3 1) +
        (M 0 0 * M 1 0 * M 0 1 + M 0 1 * M 1 1 + M 1 0 * M 0 1 * M 2 1 +
          M 0 0 * M 1 1 * M 3 1 + M 3 0 * M 0 1 + M 1 1 * M 3 1 + M 3 0 * M 2 1 * M 3 1 +
          M 3 0 * M 3 1) = 0 := by rw [h5, h6, add_zero]
      convert hsum using 1; ring_nf
      simp only [zmod2_pow_two, (by decide : (2 : ZMod 2) = 0), mul_zero, add_zero]
      ring_nf; simp only [zmod2_mul_two, add_zero]
    · convert h7 using 1; ring_nf; simp only [zmod2_pow_two, zmod2_mul_two, add_zero]
    · convert h7 using 1; ring_nf; simp only [zmod2_pow_two, zmod2_mul_two, add_zero]
    · convert h8 using 1; ring_nf; simp only [zmod2_pow_two, zmod2_mul_two, add_zero]
    · convert h8 using 1; ring_nf; simp only [zmod2_pow_two, zmod2_mul_two, add_zero]

/-- **Proposition 2 (`pro:struc-matrix`)**: The two-dimensional `ZMod 2`-algebra `AlgOfMat M`
is endo-commutative if and only if the eight entries of `M` satisfy the polynomial system
`IsEndoCommutativeMat M`. -/
theorem isEndoCommutative_algOfMat_iff (M : StructMat) :
    IsEndoCommutative (AlgOfMat M) ↔ IsEndoCommutativeMat M := by
  have hadd_zero : ∀ u v : ZMod 2, u + v = 0 ↔ u = v := by decide +revert
  rw [← ecCoeffs_eq_zero_iff, ← forall_sum_evalPolyX_eq_zero_iff (ecCoeffFst M),
    ← forall_sum_evalPolyX_eq_zero_iff (ecCoeffSnd M), isEndoCommutative_iff]
  constructor
  · intro h
    refine ⟨fun x₁ x₂ y₁ y₂ ↦ ?_, fun x₁ x₂ y₁ y₂ ↦ ?_⟩
    · rw [← ec_coord_fst_expansion, hadd_zero]
      exact congrArg (Prod.fst ∘ OfBilin.val) (h ⟨(x₁, x₂)⟩ ⟨(y₁, y₂)⟩)
    · rw [← ec_coord_snd_expansion, hadd_zero]
      exact congrArg (Prod.snd ∘ OfBilin.val) (h ⟨(x₁, x₂)⟩ ⟨(y₁, y₂)⟩)
  · rintro ⟨hfst, hsnd⟩ x y
    ext
    · exact (hadd_zero _ _).mp ((ec_coord_fst_expansion M x.val.1 x.val.2 y.val.1 y.val.2).trans
        (hfst x.val.1 x.val.2 y.val.1 y.val.2))
    · exact (hadd_zero _ _).mp ((ec_coord_snd_expansion M x.val.1 x.val.2 y.val.1 y.val.2).trans
        (hsnd x.val.1 x.val.2 y.val.1 y.val.2))

end Papers.arxiv_2211_04015
