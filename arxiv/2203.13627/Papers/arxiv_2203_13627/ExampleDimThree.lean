module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Militaru, "On the structure and
   classification of Bernstein algebras", arXiv:2203.13627, https://arxiv.org/abs/2203.13627,
   DOI: https://doi.org/10.1142/s0219498825501774. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13627.Classification
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Classification of Bernstein Algebras with a Three-Dimensional Non-Abelian 4-Algebra Bar-Ideal

This module formalizes the complete classification and automorphism group computation for
4-dimensional Bernstein algebras whose bar-ideal is isomorphic to the 3-dimensional non-abelian
4-algebra `(V, ·)` with basis `{e₁, e₂, e₃}` and nonzero product `e₁ · e₂ = e₂ · e₁ = e₁`, from
G. Militaru, *On the structure and classification of Bernstein algebras* (`arXiv:2203.13627`):

* Construction of `ExDimThreeAlg k`, its `k`-algebra structure, basis multiplication table, and
  verification that it is a 3-dimensional non-abelian 4-algebra.
* Explicit description of all Bernstein operators `bernsteinOperators k (ExDimThreeAlg k)` as two
  2-parameter families `omegaFamily1 α β` and `omegaFamily2 γ δ`, together with the multiplication
  tables of the three representative semidirect product Bernstein algebras for `omega1`, `omega2`,
  and `omega3`.
* Determination of the algebra automorphism group `ExDimThreeAlgAut k` and its isomorphism with
  the upper-triangular matrix subgroup `exDimThreeMatrixSubgroup k` of `GL_3(k)`.
* Classification of `BernsteinOpQuotient k (ExDimThreeAlg k)` into three distinct equivalence
  classes and the resulting bijection `BernsteinTypesWithBaricKer k (ExDimThreeAlg k) ≃ Fin 3`
  over an infinite field of characteristic not `2`.

The explicit group isomorphisms for the baric automorphism groups of the three resulting
4-dimensional Bernstein algebras are proved in `ExampleDimThreeAut`.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_13627

open NonAssocRing

/-! ### The Three-Dimensional Non-Abelian 4-Algebra -/

section ExDimThreeAlgebra

/-- The 3-dimensional non-abelian 4-algebra over `k` with basis `{e₁, e₂, e₃}` and multiplication
`e₁ · e₂ = e₂ · e₁ = e₁`, represented by coordinates `(c0, c1, c2)`. -/
@[ext]
structure ExDimThreeAlg (k : Type*) where
  /-- Coordinate along `e₁`. -/
  c0 : k
  /-- Coordinate along `e₂`. -/
  c1 : k
  /-- Coordinate along `e₃`. -/
  c2 : k

namespace ExDimThreeAlg

variable {k : Type*} [Field k]

/-- Zero element of `ExDimThreeAlg k`. -/
instance instZero : Zero (ExDimThreeAlg k) where
  zero := ⟨0, 0, 0⟩

/-- Componentwise addition on `ExDimThreeAlg k`. -/
instance instAdd : Add (ExDimThreeAlg k) where
  add x y := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩

/-- Componentwise negation on `ExDimThreeAlg k`. -/
instance instNeg : Neg (ExDimThreeAlg k) where
  neg x := ⟨-x.c0, -x.c1, -x.c2⟩

/-- Componentwise subtraction on `ExDimThreeAlg k`. -/
instance instSub : Sub (ExDimThreeAlg k) where
  sub x y := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩

/-- Componentwise scalar multiplication on `ExDimThreeAlg k`. -/
instance instSMul : SMul k (ExDimThreeAlg k) where
  smul r x := ⟨r * x.c0, r * x.c1, r * x.c2⟩

/-- Commutative non-associative multiplication sending `⟨x0, x1, x2⟩` and `⟨y0, y1, y2⟩` to
`⟨x0 * y1 + x1 * y0, 0, 0⟩`. -/
instance instMul : Mul (ExDimThreeAlg k) where
  mul x y := ⟨x.c0 * y.c1 + x.c1 * y.c0, 0, 0⟩

/-- First coordinate of `0`. -/
@[simp, grind =] theorem zero_c0 : (0 : ExDimThreeAlg k).c0 = 0 := by rfl
/-- Second coordinate of `0`. -/
@[simp, grind =] theorem zero_c1 : (0 : ExDimThreeAlg k).c1 = 0 := by rfl
/-- Third coordinate of `0`. -/
@[simp, grind =] theorem zero_c2 : (0 : ExDimThreeAlg k).c2 = 0 := by rfl
/-- First coordinate of `x + y`. -/
@[simp, grind =] theorem add_c0 (x y : ExDimThreeAlg k) : (x + y).c0 = x.c0 + y.c0 := by rfl
/-- Second coordinate of `x + y`. -/
@[simp, grind =] theorem add_c1 (x y : ExDimThreeAlg k) : (x + y).c1 = x.c1 + y.c1 := by rfl
/-- Third coordinate of `x + y`. -/
@[simp, grind =] theorem add_c2 (x y : ExDimThreeAlg k) : (x + y).c2 = x.c2 + y.c2 := by rfl
/-- First coordinate of `-x`. -/
@[simp, grind =] theorem neg_c0 (x : ExDimThreeAlg k) : (-x).c0 = -x.c0 := by rfl
/-- Second coordinate of `-x`. -/
@[simp, grind =] theorem neg_c1 (x : ExDimThreeAlg k) : (-x).c1 = -x.c1 := by rfl
/-- Third coordinate of `-x`. -/
@[simp, grind =] theorem neg_c2 (x : ExDimThreeAlg k) : (-x).c2 = -x.c2 := by rfl
/-- First coordinate of `x - y`. -/
@[simp, grind =] theorem sub_c0 (x y : ExDimThreeAlg k) : (x - y).c0 = x.c0 - y.c0 := by rfl
/-- Second coordinate of `x - y`. -/
@[simp, grind =] theorem sub_c1 (x y : ExDimThreeAlg k) : (x - y).c1 = x.c1 - y.c1 := by rfl
/-- Third coordinate of `x - y`. -/
@[simp, grind =] theorem sub_c2 (x y : ExDimThreeAlg k) : (x - y).c2 = x.c2 - y.c2 := by rfl
/-- First coordinate of `r • x`. -/
@[simp, grind =] theorem smul_c0 (r : k) (x : ExDimThreeAlg k) : (r • x).c0 = r * x.c0 := by rfl
/-- Second coordinate of `r • x`. -/
@[simp, grind =] theorem smul_c1 (r : k) (x : ExDimThreeAlg k) : (r • x).c1 = r * x.c1 := by rfl
/-- Third coordinate of `r • x`. -/
@[simp, grind =] theorem smul_c2 (r : k) (x : ExDimThreeAlg k) : (r • x).c2 = r * x.c2 := by rfl
/-- First coordinate of `x * y`. -/
@[simp, grind =]
theorem mul_c0 (x y : ExDimThreeAlg k) : (x * y).c0 = x.c0 * y.c1 + x.c1 * y.c0 := by rfl
/-- Second coordinate of `x * y`. -/
@[simp, grind =] theorem mul_c1 (x y : ExDimThreeAlg k) : (x * y).c1 = 0 := by rfl
/-- Third coordinate of `x * y`. -/
@[simp, grind =] theorem mul_c2 (x y : ExDimThreeAlg k) : (x * y).c2 = 0 := by rfl

/-- Additive commutative group structure on `ExDimThreeAlg k`. -/
instance instAddCommGroup : AddCommGroup (ExDimThreeAlg k) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

/-- `k`-module structure on `ExDimThreeAlg k`. -/
instance instModule : Module k (ExDimThreeAlg k) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [mul_add]
  add_smul r s a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

/-- Non-unital non-associative commutative ring structure on `ExDimThreeAlg k`. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (ExDimThreeAlg k) where
  __ := instAddCommGroup
  __ := instMul
  left_distrib a b c := by
    ext
    · simp; ring
    · simp
    · simp
  right_distrib a b c := by
    ext
    · simp; ring
    · simp
    · simp
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by
    ext
    · simp; ring
    · simp
    · simp

/-- Left scalar compatibility on `ExDimThreeAlg k`. -/
instance instIsScalarTower : IsScalarTower k (ExDimThreeAlg k) (ExDimThreeAlg k) where
  smul_assoc r a b := by
    ext
    · simp; ring
    · simp
    · simp

/-- Right scalar compatibility on `ExDimThreeAlg k`. -/
instance instSMulCommClass : SMulCommClass k (ExDimThreeAlg k) (ExDimThreeAlg k) where
  smul_comm r a b := by
    ext
    · simp; ring
    · simp
    · simp

/-- First standard basis element `e₁ = ⟨1, 0, 0⟩`. -/
def e1 : ExDimThreeAlg k := ⟨1, 0, 0⟩
/-- Second standard basis element `e₂ = ⟨0, 1, 0⟩`. -/
def e2 : ExDimThreeAlg k := ⟨0, 1, 0⟩
/-- Third standard basis element `e₃ = ⟨0, 0, 1⟩`. -/
def e3 : ExDimThreeAlg k := ⟨0, 0, 1⟩

/-- Definitional unfolding of `e1`. -/
theorem e1_def : (e1 : ExDimThreeAlg k) = ⟨1, 0, 0⟩ := by rfl
/-- Definitional unfolding of `e2`. -/
theorem e2_def : (e2 : ExDimThreeAlg k) = ⟨0, 1, 0⟩ := by rfl
/-- Definitional unfolding of `e3`. -/
theorem e3_def : (e3 : ExDimThreeAlg k) = ⟨0, 0, 1⟩ := by rfl

/-- First coordinate of `e1`. -/
@[simp, grind =] theorem e1_c0 : (e1 : ExDimThreeAlg k).c0 = 1 := by rfl
/-- Second coordinate of `e1`. -/
@[simp, grind =] theorem e1_c1 : (e1 : ExDimThreeAlg k).c1 = 0 := by rfl
/-- Third coordinate of `e1`. -/
@[simp, grind =] theorem e1_c2 : (e1 : ExDimThreeAlg k).c2 = 0 := by rfl
/-- First coordinate of `e2`. -/
@[simp, grind =] theorem e2_c0 : (e2 : ExDimThreeAlg k).c0 = 0 := by rfl
/-- Second coordinate of `e2`. -/
@[simp, grind =] theorem e2_c1 : (e2 : ExDimThreeAlg k).c1 = 1 := by rfl
/-- Third coordinate of `e2`. -/
@[simp, grind =] theorem e2_c2 : (e2 : ExDimThreeAlg k).c2 = 0 := by rfl
/-- First coordinate of `e3`. -/
@[simp, grind =] theorem e3_c0 : (e3 : ExDimThreeAlg k).c0 = 0 := by rfl
/-- Second coordinate of `e3`. -/
@[simp, grind =] theorem e3_c1 : (e3 : ExDimThreeAlg k).c1 = 0 := by rfl
/-- Third coordinate of `e3`. -/
@[simp, grind =] theorem e3_c2 : (e3 : ExDimThreeAlg k).c2 = 1 := by rfl

/-- Decomposition of an arbitrary element in terms of `e1`, `e2`, `e3`. -/
theorem eq_linear_comb (x : ExDimThreeAlg k) :
    x = x.c0 • e1 + x.c1 • e2 + x.c2 • e3 := by
  ext <;> simp

/-- Basis product `e₁ * e₂ = e₁`. -/
@[simp, grind =] theorem e1_mul_e2 : (e1 : ExDimThreeAlg k) * e2 = e1 := by ext <;> simp
/-- Basis product `e₂ * e₁ = e₁`. -/
@[simp, grind =] theorem e2_mul_e1 : (e2 : ExDimThreeAlg k) * e1 = e1 := by ext <;> simp
/-- Basis product `e₁ * e₁ = 0`. -/
@[simp, grind =] theorem e1_mul_e1 : (e1 : ExDimThreeAlg k) * e1 = 0 := by ext <;> simp
/-- Basis product `e₂ * e₂ = 0`. -/
@[simp, grind =] theorem e2_mul_e2 : (e2 : ExDimThreeAlg k) * e2 = 0 := by ext <;> simp
/-- Basis product `e₃ * e₃ = 0`. -/
@[simp, grind =] theorem e3_mul_e3 : (e3 : ExDimThreeAlg k) * e3 = 0 := by ext <;> simp
/-- Basis product `e₁ * e₃ = 0`. -/
@[simp, grind =] theorem e1_mul_e3 : (e1 : ExDimThreeAlg k) * e3 = 0 := by ext <;> simp
/-- Basis product `e₃ * e₁ = 0`. -/
@[simp, grind =] theorem e3_mul_e1 : (e3 : ExDimThreeAlg k) * e1 = 0 := by ext <;> simp
/-- Basis product `e₂ * e₃ = 0`. -/
@[simp, grind =] theorem e2_mul_e3 : (e2 : ExDimThreeAlg k) * e3 = 0 := by ext <;> simp
/-- Basis product `e₃ * e₂ = 0`. -/
@[simp, grind =] theorem e3_mul_e2 : (e3 : ExDimThreeAlg k) * e2 = 0 := by ext <;> simp

/-- `ExDimThreeAlg k` has nonzero multiplication (`e₁ * e₂ ≠ 0`). -/
theorem e1_mul_e2_ne_zero : (e1 : ExDimThreeAlg k) * e2 ≠ 0 := by
  rw [e1_mul_e2]
  intro h
  have h0 := congrArg c0 h
  simp at h0

/-- Canonical `k`-linear equivalence between `ExDimThreeAlg k` and `Fin 3 → k`. -/
def linearEquivFin3 : ExDimThreeAlg k ≃ₗ[k] (Fin 3 → k) where
  toFun x := ![x.c0, x.c1, x.c2]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv x := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl

/-- The standard basis `{e₁, e₂, e₃}` of `ExDimThreeAlg k`. -/
noncomputable def basis : Module.Basis (Fin 3) k (ExDimThreeAlg k) :=
  (Pi.basisFun k (Fin 3)).map linearEquivFin3.symm

/-- The `0`-th basis vector is `e1`. -/
@[simp] theorem basis_zero : (basis (k := k)) 0 = e1 := by
  ext <;> simp [basis, linearEquivFin3]

/-- The `1`-st basis vector is `e2`. -/
@[simp] theorem basis_one : (basis (k := k)) 1 = e2 := by
  ext <;> simp [basis, linearEquivFin3]

/-- The `2`-nd basis vector is `e3`. -/
@[simp] theorem basis_two : (basis (k := k)) 2 = e3 := by
  ext <;> simp [basis, linearEquivFin3]

/-- `ExDimThreeAlg k` has `k`-dimension `3`. -/
theorem rank_eq_three : Module.rank k (ExDimThreeAlg k) = 3 := by
  rw [linearEquivFin3.rank_eq, rank_fun']
  simp

end ExDimThreeAlg

/-- `ExDimThreeAlg k` is a commutative 4-algebra: `(x * x) * (x * x) = 0` for all `x`. -/
theorem exDimThreeAlg_isFourAlgebra {k : Type*} [Field k] :
    IsFourAlgebra (ExDimThreeAlg k) := by
  rw [isFourAlgebra_iff]
  intro x
  ext <;> simp

end ExDimThreeAlgebra

/-! ### Step 1: Classification of Bernstein Operators on `ExDimThreeAlg k` -/

section BernsteinOperatorsExDimThree

variable {k : Type*} [Field k]

/-- First 2-parameter family of Bernstein operators on `ExDimThreeAlg k`, sending
`⟨x0, x1, x2⟩ ↦ ⟨x0 + α * x1, 0, β * x1 + x2⟩`. -/
def omegaFamily1 (α β : k) : Module.End k (ExDimThreeAlg k) where
  toFun x := ⟨x.c0 + α * x.c1, 0, β * x.c1 + x.c2⟩
  map_add' x y := by
    ext
    · simp; ring
    · simp
    · simp; ring
  map_smul' r x := by
    ext
    · simp; ring
    · simp
    · simp; ring

/-- Evaluating `omegaFamily1 α β` on `x`. -/
@[simp, grind =]
theorem omegaFamily1_apply (α β : k) (x : ExDimThreeAlg k) :
    omegaFamily1 α β x = ⟨x.c0 + α * x.c1, 0, β * x.c1 + x.c2⟩ := by rfl

/-- Second 2-parameter family of Bernstein operators on `ExDimThreeAlg k`, sending
`⟨x0, x1, x2⟩ ↦ ⟨x0 + γ * x1 + δ * x2, 0, 0⟩`. -/
def omegaFamily2 (γ δ : k) : Module.End k (ExDimThreeAlg k) where
  toFun x := ⟨x.c0 + γ * x.c1 + δ * x.c2, 0, 0⟩
  map_add' x y := by
    ext
    · simp; ring
    · simp
    · simp
  map_smul' r x := by
    ext
    · simp; ring
    · simp
    · simp

/-- Evaluating `omegaFamily2 γ δ` on `x`. -/
@[simp, grind =]
theorem omegaFamily2_apply (γ δ : k) (x : ExDimThreeAlg k) :
    omegaFamily2 γ δ x = ⟨x.c0 + γ * x.c1 + δ * x.c2, 0, 0⟩ := by rfl

/-- First canonical representative Bernstein operator `Ω₁ = omegaFamily1 0 0`. -/
abbrev omega1 : Module.End k (ExDimThreeAlg k) := omegaFamily1 0 0

/-- Second canonical representative Bernstein operator `Ω₂ = omegaFamily2 0 0`. -/
abbrev omega2 : Module.End k (ExDimThreeAlg k) := omegaFamily2 0 0

/-- Third canonical representative Bernstein operator `Ω₃ = omegaFamily2 0 1`. -/
abbrev omega3 : Module.End k (ExDimThreeAlg k) := omegaFamily2 0 1

/-- Every operator `omegaFamily1 α β` is a Bernstein operator on `ExDimThreeAlg k`. -/
theorem isBernsteinOperator_omegaFamily1 (α β : k) :
    IsBernsteinOperator (omegaFamily1 α β) := by
  rw [isBernsteinOperator_iff]
  refine ⟨?_, fun x => ⟨?_, ?_⟩⟩
  · ext x <;> simp
  · ext <;> simp
  · ext <;> simp

/-- Every operator `omegaFamily2 γ δ` is a Bernstein operator on `ExDimThreeAlg k`. -/
theorem isBernsteinOperator_omegaFamily2 (γ δ : k) :
    IsBernsteinOperator (omegaFamily2 γ δ) := by
  rw [isBernsteinOperator_iff]
  refine ⟨?_, fun x => ⟨?_, ?_⟩⟩
  · ext x <;> simp
  · ext <;> simp
  · ext <;> simp

/-- `omega1` is a Bernstein operator on `ExDimThreeAlg k`. -/
theorem isBernsteinOperator_omega1 : IsBernsteinOperator (omega1 (k := k)) :=
  isBernsteinOperator_omegaFamily1 0 0

/-- `omega2` is a Bernstein operator on `ExDimThreeAlg k`. -/
theorem isBernsteinOperator_omega2 : IsBernsteinOperator (omega2 (k := k)) :=
  isBernsteinOperator_omegaFamily2 0 0

/-- `omega3` is a Bernstein operator on `ExDimThreeAlg k`. -/
theorem isBernsteinOperator_omega3 : IsBernsteinOperator (omega3 (k := k)) :=
  isBernsteinOperator_omegaFamily2 0 1

/-- Every Bernstein operator on `ExDimThreeAlg k` over a field of characteristic not `2` belongs
to either `omegaFamily1` or `omegaFamily2`. -/
theorem mem_bernsteinOperators_exDimThree_iff [NeZero (2 : k)]
    (Ω : Module.End k (ExDimThreeAlg k)) :
    Ω ∈ bernsteinOperators k (ExDimThreeAlg k) ↔
      (∃ α β : k, Ω = omegaFamily1 α β) ∨ (∃ γ δ : k, Ω = omegaFamily2 γ δ) := by
  rw [mem_bernsteinOperators]
  constructor
  · intro hΩ
    have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
    have hc1_sq : ∀ x : ExDimThreeAlg k, (2 : k) * x.c0 * x.c1 * (Ω x).c1 = 0 := by
      intro x
      have h := congrArg ExDimThreeAlg.c0 (hΩ.sq_mul_apply x)
      simp only [ExDimThreeAlg.mul_c0, ExDimThreeAlg.mul_c1, ExDimThreeAlg.zero_c0,
        zero_mul, add_zero] at h
      linear_combination h
    have h12_add : (Ω ExDimThreeAlg.e1).c1 + (Ω ExDimThreeAlg.e2).c1 = 0 := by
      have h := hc1_sq (ExDimThreeAlg.e1 + ExDimThreeAlg.e2)
      simp only [ExDimThreeAlg.add_c0, ExDimThreeAlg.add_c1, ExDimThreeAlg.e1_c0,
        ExDimThreeAlg.e1_c1, ExDimThreeAlg.e2_c0, ExDimThreeAlg.e2_c1, add_zero, zero_add,
        mul_one, map_add] at h
      exact (mul_eq_zero.mp h).resolve_left h2
    have h12_sub : (Ω ExDimThreeAlg.e1).c1 - (Ω ExDimThreeAlg.e2).c1 = 0 := by
      have h := hc1_sq (ExDimThreeAlg.e1 - ExDimThreeAlg.e2)
      simp only [ExDimThreeAlg.sub_c0, ExDimThreeAlg.sub_c1, ExDimThreeAlg.e1_c0,
        ExDimThreeAlg.e1_c1, ExDimThreeAlg.e2_c0, ExDimThreeAlg.e2_c1, sub_zero, zero_sub,
        mul_one, mul_neg, map_sub] at h
      have h' : (-((2 : k))) * ((Ω ExDimThreeAlg.e1).c1 - (Ω ExDimThreeAlg.e2).c1) = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp h').resolve_left (neg_ne_zero.mpr h2)
    have ha12 : (Ω ExDimThreeAlg.e1).c1 = 0 := by
      have hsum : (2 : k) * (Ω ExDimThreeAlg.e1).c1 = 0 := by linear_combination h12_add + h12_sub
      exact (mul_eq_zero.mp hsum).resolve_left h2
    have ha22 : (Ω ExDimThreeAlg.e2).c1 = 0 := by linear_combination h12_add - ha12
    have ha32 : (Ω ExDimThreeAlg.e3).c1 = 0 := by
      have h := hc1_sq (ExDimThreeAlg.e1 + ExDimThreeAlg.e2 + ExDimThreeAlg.e3)
      simp only [ExDimThreeAlg.add_c0, ExDimThreeAlg.add_c1, ExDimThreeAlg.e1_c0,
        ExDimThreeAlg.e1_c1, ExDimThreeAlg.e2_c0, ExDimThreeAlg.e2_c1, ExDimThreeAlg.e3_c0,
        ExDimThreeAlg.e3_c1, add_zero, zero_add, mul_one, map_add, ha12, ha22] at h
      exact (mul_eq_zero.mp h).resolve_left h2
    have hΩc1 : ∀ x : ExDimThreeAlg k, (Ω x).c1 = 0 := by
      intro x
      rw [ExDimThreeAlg.eq_linear_comb x, map_add, map_add, map_smul, map_smul, map_smul]
      simp [ha12, ha22, ha32]
    have hΩe1 : Ω ExDimThreeAlg.e1 = ExDimThreeAlg.e1 := by
      have h := hΩ.apply_sq_add_apply_sq (ExDimThreeAlg.e1 + ExDimThreeAlg.e2)
      have hsq0 : Ω (ExDimThreeAlg.e1 + ExDimThreeAlg.e2) *
          Ω (ExDimThreeAlg.e1 + ExDimThreeAlg.e2) = 0 := by ext <;> simp [hΩc1]
      have hprod : (ExDimThreeAlg.e1 (k := k) + ExDimThreeAlg.e2) *
          (ExDimThreeAlg.e1 + ExDimThreeAlg.e2) = (2 : k) • ExDimThreeAlg.e1 := by
        ext <;> simp; ring
      rw [hsq0, zero_add, hprod, map_smul] at h
      have h' := congrArg (fun z : ExDimThreeAlg k => (2 : k)⁻¹ • z) h
      simpa [smul_smul, inv_mul_cancel₀ h2] using h'
    have hΩ_apply : ∀ x : ExDimThreeAlg k,
        Ω x = ⟨x.c0 + (Ω ExDimThreeAlg.e2).c0 * x.c1 + (Ω ExDimThreeAlg.e3).c0 * x.c2,
          0, (Ω ExDimThreeAlg.e2).c2 * x.c1 + (Ω ExDimThreeAlg.e3).c2 * x.c2⟩ := by
      intro x
      conv_lhs => rw [ExDimThreeAlg.eq_linear_comb x]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hΩe1]
      ext
      · simp; ring
      · simp [ha22, ha32]
      · simp; ring
    have hidem3 := hΩ.idem_apply ExDimThreeAlg.e3
    rw [hΩ_apply (Ω ExDimThreeAlg.e3)] at hidem3
    have h3c2 : (Ω ExDimThreeAlg.e3).c2 * ((Ω ExDimThreeAlg.e3).c2 - 1) = 0 := by
      have h := congrArg ExDimThreeAlg.c2 hidem3
      simp only [ha32, mul_zero, zero_add] at h
      linear_combination h
    have h3c0 : (Ω ExDimThreeAlg.e3).c0 * (Ω ExDimThreeAlg.e3).c2 = 0 := by
      have h := congrArg ExDimThreeAlg.c0 hidem3
      simp only [ha32, mul_zero, add_zero] at h
      linear_combination h
    have hidem2 := hΩ.idem_apply ExDimThreeAlg.e2
    rw [hΩ_apply (Ω ExDimThreeAlg.e2)] at hidem2
    have h2c2 : (Ω ExDimThreeAlg.e3).c2 * (Ω ExDimThreeAlg.e2).c2 = (Ω ExDimThreeAlg.e2).c2 := by
      have h := congrArg ExDimThreeAlg.c2 hidem2
      simpa [ha22, mul_comm] using h
    rcases mul_eq_zero.mp h3c2 with h33_zero | h33_one
    · right
      have ha23 : (Ω ExDimThreeAlg.e2).c2 = 0 := by simpa [h33_zero] using h2c2.symm
      refine ⟨(Ω ExDimThreeAlg.e2).c0, (Ω ExDimThreeAlg.e3).c0, ?_⟩
      ext x <;> simp [hΩ_apply x, ha23, h33_zero]
    · left
      have h33 : (Ω ExDimThreeAlg.e3).c2 = 1 := sub_eq_zero.mp h33_one
      have ha31 : (Ω ExDimThreeAlg.e3).c0 = 0 := by simpa [h33] using h3c0
      refine ⟨(Ω ExDimThreeAlg.e2).c0, (Ω ExDimThreeAlg.e2).c2, ?_⟩
      ext x <;> simp [hΩ_apply x, ha31, h33]
  · rintro (⟨α, β, rfl⟩ | ⟨γ, δ, rfl⟩)
    · exact isBernsteinOperator_omegaFamily1 α β
    · exact isBernsteinOperator_omegaFamily2 γ δ

/-- Basis multiplication relations in `SemidirectBernstein k (ExDimThreeAlg k) omega1`:
`f² = f`, `e₁ · e₂ = e₁`, `e₁ · f = (1/2) e₁`, `e₂ · f = 0`, `e₃ · f = (1/2) e₃`. -/
theorem semidirect_omega1_mul_table :
    let f := SemidirectBernstein.distinguishedElem (omega1 (k := k))
    let b1 := SemidirectBernstein.basisElem (omega1 (k := k)) ExDimThreeAlg.e1
    let b2 := SemidirectBernstein.basisElem (omega1 (k := k)) ExDimThreeAlg.e2
    let b3 := SemidirectBernstein.basisElem (omega1 (k := k)) ExDimThreeAlg.e3
    f * f = f ∧ b1 * b2 = b1 ∧ b1 * f = (2 : k)⁻¹ • b1 ∧ b2 * f = 0 ∧
      b3 * f = (2 : k)⁻¹ • b3 := by
  refine ⟨SemidirectBernstein.distinguishedElem_sq _, by simp, ?_, ?_, ?_⟩ <;> ext <;> simp

/-- Basis multiplication relations in `SemidirectBernstein k (ExDimThreeAlg k) omega2`:
`f² = f`, `e₁ · e₂ = e₁`, `e₁ · f = (1/2) e₁`, `e₂ · f = 0`, `e₃ · f = 0`. -/
theorem semidirect_omega2_mul_table :
    let f := SemidirectBernstein.distinguishedElem (omega2 (k := k))
    let b1 := SemidirectBernstein.basisElem (omega2 (k := k)) ExDimThreeAlg.e1
    let b2 := SemidirectBernstein.basisElem (omega2 (k := k)) ExDimThreeAlg.e2
    let b3 := SemidirectBernstein.basisElem (omega2 (k := k)) ExDimThreeAlg.e3
    f * f = f ∧ b1 * b2 = b1 ∧ b1 * f = (2 : k)⁻¹ • b1 ∧ b2 * f = 0 ∧ b3 * f = 0 := by
  refine ⟨SemidirectBernstein.distinguishedElem_sq _, by simp, ?_, ?_, ?_⟩ <;> ext <;> simp

/-- Basis multiplication relations in `SemidirectBernstein k (ExDimThreeAlg k) omega3`:
`f² = f`, `e₁ · e₂ = e₁`, `e₁ · f = (1/2) e₁`, `e₂ · f = 0`, `e₃ · f = (1/2) e₁`. -/
theorem semidirect_omega3_mul_table :
    let f := SemidirectBernstein.distinguishedElem (omega3 (k := k))
    let b1 := SemidirectBernstein.basisElem (omega3 (k := k)) ExDimThreeAlg.e1
    let b2 := SemidirectBernstein.basisElem (omega3 (k := k)) ExDimThreeAlg.e2
    let b3 := SemidirectBernstein.basisElem (omega3 (k := k)) ExDimThreeAlg.e3
    f * f = f ∧ b1 * b2 = b1 ∧ b1 * f = (2 : k)⁻¹ • b1 ∧ b2 * f = 0 ∧
      b3 * f = (2 : k)⁻¹ • b1 := by
  refine ⟨SemidirectBernstein.distinguishedElem_sq _, by simp, ?_, ?_, ?_⟩ <;> ext <;> simp

end BernsteinOperatorsExDimThree

/-! ### Step 2: Automorphism Group of `ExDimThreeAlg k` -/

section ExDimThreeAutomorphisms

variable {k : Type*} [Field k]

/-- Algebra automorphism of `ExDimThreeAlg k` parameterized by `a, c ∈ kˣ` and `b ∈ k`, sending
`⟨x0, x1, x2⟩ ↦ ⟨a * x0, x1, b * x1 + c * x2⟩`. -/
def exDimThreeAutOfParams (a c : kˣ) (b : k) : ExDimThreeAlg k ≃ₙₐ[k] ExDimThreeAlg k where
  toFun x := ⟨(a : k) * x.c0, x.c1, b * x.c1 + (c : k) * x.c2⟩
  invFun y := ⟨((a⁻¹ : kˣ) : k) * y.c0, y.c1,
    -(((c⁻¹ : kˣ) : k) * b) * y.c1 + ((c⁻¹ : kˣ) : k) * y.c2⟩
  left_inv x := by
    have ha : ((a⁻¹ : kˣ) : k) * (a : k) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hc : ((c⁻¹ : kˣ) : k) * (c : k) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    ext
    · change ((a⁻¹ : kˣ) : k) * ((a : k) * x.c0) = x.c0
      rw [← mul_assoc, ha, one_mul]
    · rfl
    · change -(((c⁻¹ : kˣ) : k) * b) * x.c1 +
          ((c⁻¹ : kˣ) : k) * (b * x.c1 + (c : k) * x.c2) = x.c2
      linear_combination x.c2 * hc
  right_inv y := by
    have ha : (a : k) * ((a⁻¹ : kˣ) : k) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hc : (c : k) * ((c⁻¹ : kˣ) : k) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    ext
    · change (a : k) * (((a⁻¹ : kˣ) : k) * y.c0) = y.c0
      rw [← mul_assoc, ha, one_mul]
    · rfl
    · change b * y.c1 + (c : k) *
          (-(((c⁻¹ : kˣ) : k) * b) * y.c1 + ((c⁻¹ : kˣ) : k) * y.c2) = y.c2
      linear_combination (y.c2 - b * y.c1) * hc
  map_mul' x y := by
    ext
    · simp; ring
    · simp
    · simp
  map_add' x y := by
    ext
    · simp; ring
    · simp
    · simp; ring
  map_smul' r x := by
    ext
    · simp; ring
    · simp
    · simp; ring

/-- Evaluating `exDimThreeAutOfParams a c b` on `x`. -/
@[simp, grind =]
theorem exDimThreeAutOfParams_apply (a c : kˣ) (b : k) (x : ExDimThreeAlg k) :
    exDimThreeAutOfParams a c b x = ⟨(a : k) * x.c0, x.c1, b * x.c1 + (c : k) * x.c2⟩ := by
  rfl

/-- Evaluating `(exDimThreeAutOfParams a c b).symm` on `y`. -/
@[simp, grind =]
theorem exDimThreeAutOfParams_symm_apply (a c : kˣ) (b : k) (y : ExDimThreeAlg k) :
    (exDimThreeAutOfParams a c b).symm y =
      ⟨((a⁻¹ : kˣ) : k) * y.c0, y.c1,
        -(((c⁻¹ : kˣ) : k) * b) * y.c1 + ((c⁻¹ : kˣ) : k) * y.c2⟩ := by
  rfl

/-- Composition of two parameterized automorphisms of `ExDimThreeAlg k`. -/
theorem exDimThreeAutOfParams_trans (a c a' c' : kˣ) (b b' : k) :
    (exDimThreeAutOfParams a c b).trans (exDimThreeAutOfParams a' c' b') =
      exDimThreeAutOfParams (a' * a) (c' * c) (b' + (c' : k) * b) := by
  ext x
  · simp; ring
  · simp
  · simp; ring

/-- Injectivity of the parameterization `exDimThreeAutOfParams`. -/
theorem exDimThreeAutOfParams_injective {a₁ c₁ a₂ c₂ : kˣ} {b₁ b₂ : k}
    (h : exDimThreeAutOfParams a₁ c₁ b₁ = exDimThreeAutOfParams a₂ c₂ b₂) :
    a₁ = a₂ ∧ c₁ = c₂ ∧ b₁ = b₂ := by
  have he1 := congrArg (fun f => (f ExDimThreeAlg.e1).c0) h
  have he2 := congrArg (fun f => (f ExDimThreeAlg.e2).c2) h
  have he3 := congrArg (fun f => (f ExDimThreeAlg.e3).c2) h
  simp only [exDimThreeAutOfParams_apply, ExDimThreeAlg.e1_c0, ExDimThreeAlg.e2_c1,
    ExDimThreeAlg.e2_c2, ExDimThreeAlg.e3_c1, ExDimThreeAlg.e3_c2, mul_one, mul_zero,
    add_zero, zero_add] at he1 he2 he3
  exact ⟨Units.ext he1, Units.ext he3, he2⟩

/-- Over a field of characteristic not `2`, every algebra automorphism of `ExDimThreeAlg k` is
uniquely of the form `exDimThreeAutOfParams a c b`. -/
theorem exDimThreeAut_exists_unique [NeZero (2 : k)]
    (f : ExDimThreeAlg k ≃ₙₐ[k] ExDimThreeAlg k) :
    ∃! p : kˣ × kˣ × k, f = exDimThreeAutOfParams p.1 p.2.1 p.2.2 := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  have hf1_eq : f ExDimThreeAlg.e1 = f ExDimThreeAlg.e1 * f ExDimThreeAlg.e2 := by
    rw [← map_mul, ExDimThreeAlg.e1_mul_e2]
  have hf1_c1 : (f ExDimThreeAlg.e1).c1 = 0 := by simpa using congrArg ExDimThreeAlg.c1 hf1_eq
  have hf1_c2 : (f ExDimThreeAlg.e1).c2 = 0 := by simpa using congrArg ExDimThreeAlg.c2 hf1_eq
  have hf1_c0_ne : (f ExDimThreeAlg.e1).c0 ≠ 0 := by
    intro h0
    have hfe1_zero : f ExDimThreeAlg.e1 = 0 := by ext <;> assumption
    have h10 := congrArg ExDimThreeAlg.c0 (f.injective (hfe1_zero.trans (map_zero f).symm))
    simp at h10
  have hf2_c1 : (f ExDimThreeAlg.e2).c1 = 1 := by
    have h := congrArg ExDimThreeAlg.c0 hf1_eq
    simp only [ExDimThreeAlg.mul_c0, hf1_c1, zero_mul, add_zero] at h
    have h' : (f ExDimThreeAlg.e1).c0 * ((f ExDimThreeAlg.e2).c1 - 1) = 0 := by
      linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hf1_c0_ne)
  have hf2_c0 : (f ExDimThreeAlg.e2).c0 = 0 := by
    have hsq : f ExDimThreeAlg.e2 * f ExDimThreeAlg.e2 = 0 := by
      rw [← map_mul, ExDimThreeAlg.e2_mul_e2, map_zero]
    have h := congrArg ExDimThreeAlg.c0 hsq
    simp only [ExDimThreeAlg.mul_c0, hf2_c1, mul_one, one_mul, ExDimThreeAlg.zero_c0] at h
    have h' : (2 : k) * (f ExDimThreeAlg.e2).c0 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left h2
  have hf3_c1 : (f ExDimThreeAlg.e3).c1 = 0 := by
    have hmul : f ExDimThreeAlg.e1 * f ExDimThreeAlg.e3 = 0 := by
      rw [← map_mul, ExDimThreeAlg.e1_mul_e3, map_zero]
    have h := congrArg ExDimThreeAlg.c0 hmul
    simp only [ExDimThreeAlg.mul_c0, hf1_c1, zero_mul, add_zero, ExDimThreeAlg.zero_c0] at h
    exact (mul_eq_zero.mp h).resolve_left hf1_c0_ne
  have hf3_c0 : (f ExDimThreeAlg.e3).c0 = 0 := by
    have hmul : f ExDimThreeAlg.e2 * f ExDimThreeAlg.e3 = 0 := by
      rw [← map_mul, ExDimThreeAlg.e2_mul_e3, map_zero]
    have h := congrArg ExDimThreeAlg.c0 hmul
    simpa [hf2_c0, hf2_c1] using h
  have hf3_c2_ne : (f ExDimThreeAlg.e3).c2 ≠ 0 := by
    intro h0
    have hfe3_zero : f ExDimThreeAlg.e3 = 0 := by ext <;> assumption
    have h10 := congrArg ExDimThreeAlg.c2 (f.injective (hfe3_zero.trans (map_zero f).symm))
    simp at h10
  let a : kˣ := Units.mk0 (f ExDimThreeAlg.e1).c0 hf1_c0_ne
  let c : kˣ := Units.mk0 (f ExDimThreeAlg.e3).c2 hf3_c2_ne
  let b : k := (f ExDimThreeAlg.e2).c2
  have hfeq : f = exDimThreeAutOfParams a c b := by
    ext x
    · conv_lhs => rw [ExDimThreeAlg.eq_linear_comb x]
      rw [map_add, map_add, map_smul, map_smul, map_smul]
      simp [a, hf2_c0, hf3_c0, mul_comm]
    · conv_lhs => rw [ExDimThreeAlg.eq_linear_comb x]
      rw [map_add, map_add, map_smul, map_smul, map_smul]
      simp [hf1_c1, hf2_c1, hf3_c1]
    · conv_lhs => rw [ExDimThreeAlg.eq_linear_comb x]
      rw [map_add, map_add, map_smul, map_smul, map_smul]
      simp [b, c, hf1_c2, mul_comm]
  refine ⟨(a, c, b), hfeq, ?_⟩
  rintro ⟨a', c', b'⟩ hf'
  obtain ⟨ha, hc, hb⟩ := exDimThreeAutOfParams_injective (hf'.symm.trans hfeq)
  exact Prod.ext ha (Prod.ext hc hb)

end ExDimThreeAutomorphisms

/-- The automorphism group `Aut_Alg(ExDimThreeAlg k)` equipped with composition `g * f = g ∘ f`. -/
@[ext]
structure ExDimThreeAlgAut (k : Type*) [Field k] where
  /-- The underlying non-unital `k`-algebra automorphism. -/
  toEquiv : ExDimThreeAlg k ≃ₙₐ[k] ExDimThreeAlg k

section ExDimThreeAutomorphismsMatrix

variable {k : Type*} [Field k]

namespace ExDimThreeAlgAut

/-- Group structure on `ExDimThreeAlgAut k` given by composition `g * f = f.trans g`. -/
instance instGroup : Group (ExDimThreeAlgAut k) where
  one := ⟨NonUnitalAlgEquiv.refl k (ExDimThreeAlg k)⟩
  mul g f := ⟨f.toEquiv.trans g.toEquiv⟩
  inv f := ⟨f.toEquiv.symm⟩
  mul_assoc h g f := by apply ExDimThreeAlgAut.ext; ext x <;> rfl
  one_mul f := by apply ExDimThreeAlgAut.ext; ext x <;> rfl
  mul_one f := by apply ExDimThreeAlgAut.ext; ext x <;> rfl
  inv_mul_cancel f := by
    apply ExDimThreeAlgAut.ext
    ext x
    · exact congrArg ExDimThreeAlg.c0 (f.toEquiv.symm_apply_apply x)
    · exact congrArg ExDimThreeAlg.c1 (f.toEquiv.symm_apply_apply x)
    · exact congrArg ExDimThreeAlg.c2 (f.toEquiv.symm_apply_apply x)

/-- Underlying equivalence of `1 : ExDimThreeAlgAut k`. -/
@[simp, grind =]
theorem one_toEquiv :
    (1 : ExDimThreeAlgAut k).toEquiv = NonUnitalAlgEquiv.refl k (ExDimThreeAlg k) := by rfl

/-- Underlying equivalence of a product in `ExDimThreeAlgAut k`. -/
@[simp, grind =]
theorem mul_toEquiv (g f : ExDimThreeAlgAut k) :
    (g * f).toEquiv = f.toEquiv.trans g.toEquiv := by rfl

/-- Underlying equivalence of an inverse in `ExDimThreeAlgAut k`. -/
@[simp, grind =]
theorem inv_toEquiv (f : ExDimThreeAlgAut k) :
    f⁻¹.toEquiv = f.toEquiv.symm := by rfl

end ExDimThreeAlgAut

/-- Upper-triangular `3 × 3` matrix `!![a, 0, 0; 0, 1, b; 0, 0, c]` over `k`. -/
def exDimThreeMatrix (a c : kˣ) (b : k) : Matrix (Fin 3) (Fin 3) k :=
  !![(a : k), 0, 0; 0, 1, b; 0, 0, (c : k)]

/-- Product formula for two matrices `exDimThreeMatrix`. -/
theorem exDimThreeMatrix_mul (a' c' a c : kˣ) (b' b : k) :
    exDimThreeMatrix a' c' b' * exDimThreeMatrix a c b =
      exDimThreeMatrix (a' * a) (c' * c) (b + b' * (c : k)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exDimThreeMatrix, Matrix.mul_apply, Fin.sum_univ_three]

/-- `exDimThreeMatrix 1 1 0` is the identity matrix. -/
theorem exDimThreeMatrix_one :
    exDimThreeMatrix (1 : kˣ) (1 : kˣ) (0 : k) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exDimThreeMatrix]

/-- Element of `GL_3(k)` given by `exDimThreeMatrix a c b`. -/
def exDimThreeGL (a c : kˣ) (b : k) : Matrix.GeneralLinearGroup (Fin 3) k :=
  Units.mk (exDimThreeMatrix a c b) (exDimThreeMatrix a⁻¹ c⁻¹ (-b * ((c⁻¹ : kˣ) : k)))
    (by
      rw [exDimThreeMatrix_mul, mul_inv_cancel, mul_inv_cancel]
      have h0 : -b * ((c⁻¹ : kˣ) : k) + b * ((c⁻¹ : kˣ) : k) = 0 := by ring
      rw [h0, exDimThreeMatrix_one])
    (by
      rw [exDimThreeMatrix_mul, inv_mul_cancel, inv_mul_cancel]
      have h0 : b + -b * ((c⁻¹ : kˣ) : k) * (c : k) = 0 := by
        rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, add_neg_cancel]
      rw [h0, exDimThreeMatrix_one])

/-- Underlying matrix of `exDimThreeGL a c b`. -/
@[simp, grind =]
theorem coe_exDimThreeGL (a c : kˣ) (b : k) :
    (exDimThreeGL a c b : Matrix (Fin 3) (Fin 3) k) = exDimThreeMatrix a c b := by rfl

end ExDimThreeAutomorphismsMatrix

/-- The subgroup of `GL_3(k)` consisting of invertible matrices of the form
`!![a, 0, 0; 0, 1, b; 0, 0, c]` with `a, c ∈ kˣ` and `b ∈ k`. -/
def exDimThreeMatrixSubgroup (k : Type*) [Field k] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 3) k) where
  carrier :=
    {g : Matrix.GeneralLinearGroup (Fin 3) k |
      ∃ (a c : kˣ) (b : k), (g : Matrix (Fin 3) (Fin 3) k) = exDimThreeMatrix a c b}
  one_mem' := ⟨1, 1, 0, by rw [Matrix.GeneralLinearGroup.coe_one, exDimThreeMatrix_one]⟩
  mul_mem' := by
    rintro g h ⟨a', c', b', hg⟩ ⟨a, c, b, hh⟩
    refine ⟨a' * a, c' * c, b + b' * (c : k), ?_⟩
    rw [Matrix.GeneralLinearGroup.coe_mul, hg, hh, exDimThreeMatrix_mul]
  inv_mem' := by
    rintro g ⟨a, c, b, hg⟩
    refine ⟨a⁻¹, c⁻¹, -b * ((c⁻¹ : kˣ) : k), ?_⟩
    have hg_eq : g = exDimThreeGL a c b := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      exact congrFun (congrFun hg i) j
    rw [hg_eq]
    rfl

section ExDimThreeAutomorphismsIso

variable {k : Type*} [Field k]

/-- Membership criterion for `exDimThreeMatrixSubgroup k`. -/
@[simp]
theorem mem_exDimThreeMatrixSubgroup (g : Matrix.GeneralLinearGroup (Fin 3) k) :
    g ∈ exDimThreeMatrixSubgroup k ↔
      ∃ (a c : kˣ) (b : k), (g : Matrix (Fin 3) (Fin 3) k) = exDimThreeMatrix a c b :=
  Iff.rfl

private def paramsOfAlgAut [NeZero (2 : k)]
    (f : ExDimThreeAlg k ≃ₙₐ[k] ExDimThreeAlg k) : kˣ × kˣ × k :=
  have ha : (f ExDimThreeAlg.e1).c0 ≠ 0 := by
    obtain ⟨⟨a, c, b⟩, hf, _⟩ := exDimThreeAut_exists_unique f
    rw [hf]; simp [a.ne_zero]
  have hc : (f ExDimThreeAlg.e3).c2 ≠ 0 := by
    obtain ⟨⟨a, c, b⟩, hf, _⟩ := exDimThreeAut_exists_unique f
    rw [hf]; simp [c.ne_zero]
  (Units.mk0 (f ExDimThreeAlg.e1).c0 ha, Units.mk0 (f ExDimThreeAlg.e3).c2 hc,
    (f ExDimThreeAlg.e2).c2)

private theorem paramsOfAlgAut_ofParams [NeZero (2 : k)] (a c : kˣ) (b : k) :
    paramsOfAlgAut (exDimThreeAutOfParams a c b) = (a, c, b) := by
  apply Prod.ext
  · apply Units.ext; simp [paramsOfAlgAut]
  · apply Prod.ext
    · apply Units.ext; simp [paramsOfAlgAut]
    · simp [paramsOfAlgAut]

private theorem ofParams_paramsOfAlgAut [NeZero (2 : k)]
    (f : ExDimThreeAlg k ≃ₙₐ[k] ExDimThreeAlg k) :
    exDimThreeAutOfParams (paramsOfAlgAut f).1 (paramsOfAlgAut f).2.1
      (paramsOfAlgAut f).2.2 = f := by
  obtain ⟨⟨a, c, b⟩, hf, _⟩ := exDimThreeAut_exists_unique f
  rw [hf, paramsOfAlgAut_ofParams]

private def paramsOfMatrix (g : exDimThreeMatrixSubgroup k) : kˣ × kˣ × k :=
  have ha : (g.1 : Matrix (Fin 3) (Fin 3) k) 0 0 ≠ 0 := by
    obtain ⟨a, c, b, hg⟩ := g.2
    rw [hg]; simp [exDimThreeMatrix, a.ne_zero]
  have hc : (g.1 : Matrix (Fin 3) (Fin 3) k) 2 2 ≠ 0 := by
    obtain ⟨a, c, b, hg⟩ := g.2
    rw [hg]; simp [exDimThreeMatrix, c.ne_zero]
  (Units.mk0 ((g.1 : Matrix (Fin 3) (Fin 3) k) 0 0) ha,
    Units.mk0 ((g.1 : Matrix (Fin 3) (Fin 3) k) 2 2) hc,
    (g.1 : Matrix (Fin 3) (Fin 3) k) 1 2)

private theorem paramsOfMatrix_exDimThreeGL (a c : kˣ) (b : k) :
    paramsOfMatrix (⟨exDimThreeGL a c b, ⟨a, c, b, rfl⟩⟩ : exDimThreeMatrixSubgroup k) =
      (a, c, b) := by
  apply Prod.ext
  · apply Units.ext; simp [paramsOfMatrix, exDimThreeMatrix]
  · apply Prod.ext
    · apply Units.ext; simp [paramsOfMatrix, exDimThreeMatrix]
    · simp [paramsOfMatrix, exDimThreeMatrix]

private theorem exDimThreeGL_paramsOfMatrix (g : exDimThreeMatrixSubgroup k) :
    (⟨exDimThreeGL (paramsOfMatrix g).1 (paramsOfMatrix g).2.1 (paramsOfMatrix g).2.2,
      ⟨(paramsOfMatrix g).1, (paramsOfMatrix g).2.1, (paramsOfMatrix g).2.2, rfl⟩⟩ :
      exDimThreeMatrixSubgroup k) = g := by
  obtain ⟨a, c, b, hg⟩ := g.2
  have hg' : g = ⟨exDimThreeGL a c b, ⟨a, c, b, rfl⟩⟩ := by
    apply Subtype.ext
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    exact congrFun (congrFun hg i) j
  rw [hg', paramsOfMatrix_exDimThreeGL]

/-- Group isomorphism between `ExDimThreeAlgAut k` and `exDimThreeMatrixSubgroup k` over a field
of characteristic not `2`. -/
def exDimThreeAlgAutEquivMatrix [NeZero (2 : k)] :
    ExDimThreeAlgAut k ≃* exDimThreeMatrixSubgroup k where
  toFun f :=
    let p := paramsOfAlgAut f.toEquiv
    ⟨exDimThreeGL p.1 p.2.1⁻¹ (-(((p.2.1⁻¹ : kˣ) : k) * p.2.2)),
      ⟨p.1, p.2.1⁻¹, -(((p.2.1⁻¹ : kˣ) : k) * p.2.2), rfl⟩⟩
  invFun g :=
    let p := paramsOfMatrix g
    ⟨exDimThreeAutOfParams p.1 p.2.1⁻¹ (-(((p.2.1⁻¹ : kˣ) : k) * p.2.2))⟩
  left_inv f := by
    dsimp only
    rw [paramsOfMatrix_exDimThreeGL]
    dsimp only
    rw [inv_inv]
    have hc : ((paramsOfAlgAut f.toEquiv).2.1 : k) *
        ((((paramsOfAlgAut f.toEquiv).2.1⁻¹ : kˣ) : k)) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hb : -(((paramsOfAlgAut f.toEquiv).2.1 : k) *
        -((((paramsOfAlgAut f.toEquiv).2.1⁻¹ : kˣ) : k) * (paramsOfAlgAut f.toEquiv).2.2)) =
        (paramsOfAlgAut f.toEquiv).2.2 := by
      linear_combination (paramsOfAlgAut f.toEquiv).2.2 * hc
    apply ExDimThreeAlgAut.ext
    dsimp only
    rw [hb, ofParams_paramsOfAlgAut]
  right_inv g := by
    dsimp only
    rw [paramsOfAlgAut_ofParams]
    dsimp only
    rw [inv_inv]
    have hc : ((paramsOfMatrix g).2.1 : k) * (((paramsOfMatrix g).2.1⁻¹ : kˣ) : k) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hb : -(((paramsOfMatrix g).2.1 : k) *
        -((((paramsOfMatrix g).2.1⁻¹ : kˣ) : k) * (paramsOfMatrix g).2.2)) =
        (paramsOfMatrix g).2.2 := by
      linear_combination (paramsOfMatrix g).2.2 * hc
    apply Subtype.ext
    dsimp only
    rw [hb]
    exact congrArg Subtype.val (exDimThreeGL_paramsOfMatrix g)
  map_mul' g f := by
    obtain ⟨⟨a', c', b'⟩, hg, _⟩ := exDimThreeAut_exists_unique g.toEquiv
    obtain ⟨⟨a, c, b⟩, hf, _⟩ := exDimThreeAut_exists_unique f.toEquiv
    have hgf : (g * f).toEquiv = exDimThreeAutOfParams (a' * a) (c' * c) (b' + (c' : k) * b) := by
      rw [ExDimThreeAlgAut.mul_toEquiv, hf, hg, exDimThreeAutOfParams_trans]
    dsimp only
    rw [hgf, hg, hf, paramsOfAlgAut_ofParams, paramsOfAlgAut_ofParams, paramsOfAlgAut_ofParams]
    dsimp only
    apply Subtype.ext
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change exDimThreeMatrix (a' * a) (c' * c)⁻¹ (-((((c' * c)⁻¹ : kˣ) : k) * (b' + (c' : k) * b)))
        i j =
      (exDimThreeMatrix a' c'⁻¹ (-(((c'⁻¹ : kˣ) : k) * b')) *
        exDimThreeMatrix a c⁻¹ (-(((c⁻¹ : kˣ) : k) * b))) i j
    rw [exDimThreeMatrix_mul]
    have hc_inv : (c' * c)⁻¹ = c'⁻¹ * c⁻¹ := by rw [mul_inv_rev, mul_comm]
    have hc' : ((c'⁻¹ : kˣ) : k) * (c' : k) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hcoeff : -((((c'⁻¹ * c⁻¹ : kˣ) : k)) * (b' + (c' : k) * b)) =
        -(((c⁻¹ : kˣ) : k) * b) + -(((c'⁻¹ : kˣ) : k) * b') * ((c⁻¹ : kˣ) : k) := by
      rw [Units.val_mul]
      linear_combination -(((c⁻¹ : kˣ) : k) * b) * hc'
    rw [hc_inv, hcoeff]

end ExDimThreeAutomorphismsIso

/-! ### Step 3: Equivalence Classes of Bernstein Operators and Fiber Classification -/

section EquivalenceClassesExDimThree

universe u

variable {k : Type u} [Field k]

/-- Every operator `omegaFamily1 α β` is equivalent to `omega1`. -/
theorem bernsteinOpEquiv_omegaFamily1 [NeZero (2 : k)] (α β : k) :
    BernsteinOpEquiv (omegaFamily1 α β) (omega1 (k := k)) := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  rw [bernsteinOpEquiv_iff]
  refine ⟨⟨(2 : k)⁻¹ * α, 0, 0⟩, exDimThreeAutOfParams 1 1 β, fun x => ?_, ?_⟩
  · ext
    · simp only [omegaFamily1_apply, exDimThreeAutOfParams_apply,
        exDimThreeAutOfParams_symm_apply, ExDimThreeAlg.sub_c0, ExDimThreeAlg.smul_c0,
        ExDimThreeAlg.mul_c0, Units.val_one, inv_one, one_mul, zero_mul, add_zero, mul_zero]
      linear_combination (α * x.c1) * mul_inv_cancel₀ h2
    · simp
    · simp only [omegaFamily1_apply, exDimThreeAutOfParams_apply,
        exDimThreeAutOfParams_symm_apply, ExDimThreeAlg.sub_c2, ExDimThreeAlg.smul_c2,
        ExDimThreeAlg.mul_c2, Units.val_one, inv_one, one_mul, mul_zero, zero_add, sub_zero]
      ring
  · ext <;> simp

/-- Every operator `omegaFamily2 γ 0` is equivalent to `omega2`. -/
theorem bernsteinOpEquiv_omegaFamily2_zero [NeZero (2 : k)] (γ : k) :
    BernsteinOpEquiv (omegaFamily2 γ 0) (omega2 (k := k)) := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  rw [bernsteinOpEquiv_iff]
  refine ⟨⟨(2 : k)⁻¹ * γ, 0, 0⟩, exDimThreeAutOfParams 1 1 0, fun x => ?_, ?_⟩
  · ext
    · simp only [omegaFamily2_apply, exDimThreeAutOfParams_apply,
        exDimThreeAutOfParams_symm_apply, ExDimThreeAlg.sub_c0, ExDimThreeAlg.smul_c0,
        ExDimThreeAlg.mul_c0, Units.val_one, inv_one, one_mul, zero_mul, add_zero, mul_zero]
      linear_combination (γ * x.c1) * mul_inv_cancel₀ h2
    · simp
    · simp
  · ext <;> simp

/-- Every operator `omegaFamily2 γ δ` with `δ ≠ 0` is equivalent to `omega3`. -/
theorem bernsteinOpEquiv_omegaFamily2_ne_zero [NeZero (2 : k)] (γ : k) {δ : k} (hδ : δ ≠ 0) :
    BernsteinOpEquiv (omegaFamily2 γ δ) (omega3 (k := k)) := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  rw [bernsteinOpEquiv_iff]
  refine ⟨⟨(2 : k)⁻¹ * γ, 0, 0⟩, exDimThreeAutOfParams 1 (Units.mk0 δ hδ) 0, fun x => ?_, ?_⟩
  · ext
    · simp only [omegaFamily2_apply, exDimThreeAutOfParams_apply,
        exDimThreeAutOfParams_symm_apply, ExDimThreeAlg.sub_c0, ExDimThreeAlg.smul_c0,
        ExDimThreeAlg.mul_c0, Units.val_one, inv_one, one_mul, zero_mul, add_zero, mul_zero,
        neg_zero, zero_add]
      have hδ' : δ * (((Units.mk0 δ hδ)⁻¹ : kˣ) : k) = 1 := by
        change ((Units.mk0 δ hδ : kˣ) : k) * (((Units.mk0 δ hδ)⁻¹ : kˣ) : k) = 1
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      linear_combination (γ * x.c1) * mul_inv_cancel₀ h2 - x.c2 * hδ'
    · simp
    · simp
  · ext <;> simp

/-- `omega1` and `omega2` are not equivalent Bernstein operators. -/
theorem not_bernsteinOpEquiv_omega1_omega2 [NeZero (2 : k)] :
    ¬ BernsteinOpEquiv (omega1 (k := k)) (omega2 (k := k)) := by
  rw [bernsteinOpEquiv_iff]
  rintro ⟨v₀, f, h1, _⟩
  obtain ⟨⟨a, c, b⟩, hf, _⟩ := exDimThreeAut_exists_unique f
  have he3 := congrArg ExDimThreeAlg.c2 (h1 ExDimThreeAlg.e3)
  rw [hf] at he3
  simp only [omegaFamily2_apply, omegaFamily1_apply, exDimThreeAutOfParams_apply,
    exDimThreeAutOfParams_symm_apply, ExDimThreeAlg.e3_c0, ExDimThreeAlg.e3_c1,
    ExDimThreeAlg.e3_c2, ExDimThreeAlg.sub_c2, ExDimThreeAlg.smul_c2, ExDimThreeAlg.mul_c2,
    mul_zero, zero_add, add_zero, mul_one, sub_zero] at he3
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one] at he3
  exact zero_ne_one he3

/-- `omega1` and `omega3` are not equivalent Bernstein operators. -/
theorem not_bernsteinOpEquiv_omega1_omega3 [NeZero (2 : k)] :
    ¬ BernsteinOpEquiv (omega1 (k := k)) (omega3 (k := k)) := by
  rw [bernsteinOpEquiv_iff]
  rintro ⟨v₀, f, h1, _⟩
  obtain ⟨⟨a, c, b⟩, hf, _⟩ := exDimThreeAut_exists_unique f
  have he3 := congrArg ExDimThreeAlg.c2 (h1 ExDimThreeAlg.e3)
  rw [hf] at he3
  simp only [omegaFamily2_apply, omegaFamily1_apply, exDimThreeAutOfParams_apply,
    exDimThreeAutOfParams_symm_apply, ExDimThreeAlg.e3_c0, ExDimThreeAlg.e3_c1,
    ExDimThreeAlg.e3_c2, ExDimThreeAlg.sub_c2, ExDimThreeAlg.smul_c2, ExDimThreeAlg.mul_c2,
    mul_zero, zero_add, add_zero, mul_one, sub_zero] at he3
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one] at he3
  exact zero_ne_one he3

/-- `omega2` and `omega3` are not equivalent Bernstein operators. -/
theorem not_bernsteinOpEquiv_omega2_omega3 [NeZero (2 : k)] :
    ¬ BernsteinOpEquiv (omega2 (k := k)) (omega3 (k := k)) := by
  rw [bernsteinOpEquiv_iff]
  rintro ⟨v₀, f, h1, _⟩
  obtain ⟨⟨a, c, b⟩, hf, _⟩ := exDimThreeAut_exists_unique f
  have he3 := congrArg ExDimThreeAlg.c0 (h1 ExDimThreeAlg.e3)
  rw [hf] at he3
  simp only [omegaFamily2_apply, exDimThreeAutOfParams_apply, exDimThreeAutOfParams_symm_apply,
    ExDimThreeAlg.e3_c0, ExDimThreeAlg.e3_c1, ExDimThreeAlg.e3_c2, ExDimThreeAlg.sub_c0,
    ExDimThreeAlg.smul_c0, ExDimThreeAlg.mul_c0, mul_zero, zero_mul, add_zero, zero_add,
    one_mul, sub_zero] at he3
  exact one_ne_zero he3

end EquivalenceClassesExDimThree

/-- The three representative Bernstein operators on `ExDimThreeAlg k`, indexed by `Fin 3`. -/
def exDimThreeRepOp (k : Type*) [Field k] : Fin 3 → Module.End k (ExDimThreeAlg k)
  | 0 => omega1
  | 1 => omega2
  | 2 => omega3

section EquivalenceClassesExDimThreeFiber

universe u

variable {k : Type u} [Field k]

/-- Each representative operator `exDimThreeRepOp k i` is a Bernstein operator. -/
theorem isBernsteinOperator_exDimThreeRepOp (i : Fin 3) :
    IsBernsteinOperator (exDimThreeRepOp k i) := by
  fin_cases i
  · exact isBernsteinOperator_omega1
  · exact isBernsteinOperator_omega2
  · exact isBernsteinOperator_omega3

private theorem exDimThreeRepOp_equiv_iff [NeZero (2 : k)] (i j : Fin 3) :
    BernsteinOpEquiv (exDimThreeRepOp k i) (exDimThreeRepOp k j) ↔ i = j := by
  have heqv := bernsteinOpEquiv_equivalence (k := k) (V := ExDimThreeAlg k)
  constructor
  · intro hrel
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hrel not_bernsteinOpEquiv_omega1_omega2
    · exact absurd hrel not_bernsteinOpEquiv_omega1_omega3
    · exact absurd (heqv.symm hrel) not_bernsteinOpEquiv_omega1_omega2
    · rfl
    · exact absurd hrel not_bernsteinOpEquiv_omega2_omega3
    · exact absurd (heqv.symm hrel) not_bernsteinOpEquiv_omega1_omega3
    · exact absurd (heqv.symm hrel) not_bernsteinOpEquiv_omega2_omega3
    · rfl
  · rintro rfl
    exact heqv.refl _

private theorem exists_rep_bernsteinOpEquiv [NeZero (2 : k)]
    {Ω : Module.End k (ExDimThreeAlg k)} (hΩ : IsBernsteinOperator Ω) :
    ∃ i : Fin 3, BernsteinOpEquiv Ω (exDimThreeRepOp k i) := by
  rcases (mem_bernsteinOperators_exDimThree_iff Ω).mp (mem_bernsteinOperators.mpr hΩ) with
    ⟨α, β, rfl⟩ | ⟨γ, δ, rfl⟩
  · exact ⟨0, bernsteinOpEquiv_omegaFamily1 α β⟩
  · by_cases hδ : δ = 0
    · subst hδ
      exact ⟨1, bernsteinOpEquiv_omegaFamily2_zero γ⟩
    · exact ⟨2, bernsteinOpEquiv_omegaFamily2_ne_zero γ hδ⟩

private def finThreeToBernsteinOpQuotient [NeZero (2 : k)] :
    Fin 3 → BernsteinOpQuotient k (ExDimThreeAlg k) :=
  fun i =>
    Quotient.mk (bernsteinOpSetoid k (ExDimThreeAlg k))
      ⟨exDimThreeRepOp k i, mem_bernsteinOperators.mpr (isBernsteinOperator_exDimThreeRepOp i)⟩

private theorem finThreeToBernsteinOpQuotient_bijective [NeZero (2 : k)] :
    Function.Bijective (finThreeToBernsteinOpQuotient (k := k)) := by
  have heqv := bernsteinOpEquiv_equivalence (k := k) (V := ExDimThreeAlg k)
  constructor
  · intro i j hij
    exact (exDimThreeRepOp_equiv_iff i j).mp
      ((bernsteinOpQuotient_eq_iff k (ExDimThreeAlg k) _ _).mp hij)
  · intro q
    refine Quotient.inductionOn q fun ⟨Ω, hΩ⟩ => ?_
    obtain ⟨i, hi⟩ := exists_rep_bernsteinOpEquiv (mem_bernsteinOperators.mp hΩ)
    exact ⟨i, (bernsteinOpQuotient_eq_iff k (ExDimThreeAlg k) _ _).mpr (heqv.symm hi)⟩

/-- Bijection `BO(ExDimThreeAlg k) / ≈ ≃ Fin 3` over any field of characteristic not `2`. -/
noncomputable def bernsteinOpQuotientExDimThreeEquivFinThree [NeZero (2 : k)] :
    BernsteinOpQuotient k (ExDimThreeAlg k) ≃ Fin 3 :=
  (Equiv.ofBijective (finThreeToBernsteinOpQuotient (k := k))
    (finThreeToBernsteinOpQuotient_bijective (k := k))).symm

/-- Bijection between isomorphism classes of Bernstein algebras with bar-ideal isomorphic to
`ExDimThreeAlg k` and `Fin 3`, over an infinite field of characteristic not `2`. -/
noncomputable def bernsteinTypesExDimThreeEquivFinThree [Infinite k] [NeZero (2 : k)] :
    BernsteinTypesWithBaricKer k (ExDimThreeAlg k) ≃ Fin 3 :=
  (fiberClassifyingEquiv (k := k) (V := ExDimThreeAlg k) exDimThreeAlg_isFourAlgebra).symm.trans
    (bernsteinOpQuotientExDimThreeEquivFinThree (k := k))

/-- Any Bernstein algebra over an infinite field of characteristic not `2` whose bar-ideal is
isomorphic to `ExDimThreeAlg k` is barically isomorphic to a unique one of the three semidirect
product Bernstein algebras `SemidirectBernstein k (ExDimThreeAlg k) (exDimThreeRepOp k i)`. -/
theorem exists_unique_baricEquiv_exDimThree {A : Type u} [NonUnitalNonAssocCommRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] [Infinite k] [NeZero (2 : k)]
    {ω : A →ₙₐ[k] k} (hω : IsBernsteinWeight ω)
    (hker : Nonempty (baricKer ω ≃ₙₐ[k] ExDimThreeAlg k)) :
    ∃! i : Fin 3,
      Nonempty (BaricEquiv ω (SemidirectBernstein.weightProj (exDimThreeRepOp k i))) := by
  obtain ⟨_, Ω₀, ψ₀, hΩ₀, _⟩ := structure_bernstein hω
  obtain ⟨e⟩ := hker
  let Ω : Module.End k (ExDimThreeAlg k) :=
    { toFun := fun y => e (Ω₀ (e.symm y))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun r x => by simp }
  have hΩ : IsBernsteinOperator Ω := by
    rw [isBernsteinOperator_iff]
    refine ⟨?_, fun y => ⟨?_, ?_⟩⟩
    · apply LinearMap.ext
      intro y
      change e (Ω₀ (e.symm (e (Ω₀ (e.symm y))))) = e (Ω₀ (e.symm y))
      rw [e.symm_apply_apply, hΩ₀.idem_apply]
    · change (y * y) * e (Ω₀ (e.symm y)) = 0
      have hy : y * y = e (e.symm y * e.symm y) := by rw [map_mul, e.apply_symm_apply]
      rw [hy, ← map_mul, hΩ₀.sq_mul_apply, map_zero]
    · change e (Ω₀ (e.symm y)) * e (Ω₀ (e.symm y)) + e (Ω₀ (e.symm (y * y))) = y * y
      rw [← map_mul, map_mul e.symm, ← map_add, hΩ₀.apply_sq_add_apply_sq, map_mul,
        e.apply_symm_apply]
  let ψe : BaricEquiv (SemidirectBernstein.weightProj Ω₀) (SemidirectBernstein.weightProj Ω) :=
    semidirectEquivOfPair (0 : ExDimThreeAlg k) e
      (fun x => by
        change e (Ω₀ x) - e (Ω₀ (e.symm (e x))) = (2 : k) • (e x * 0)
        rw [e.symm_apply_apply, sub_self, mul_zero, smul_zero])
      (by
        change e (Ω₀ (e.symm 0)) = 0 - 0 * 0
        simp)
  obtain ⟨i, hi⟩ := exists_rep_bernsteinOpEquiv hΩ
  obtain ⟨ψi⟩ := (bernsteinOpEquiv_iff_nonempty_baricEquiv Ω (exDimThreeRepOp k i)).mp hi
  refine ⟨i, ⟨(ψ₀.symm.trans ψe).trans ψi⟩, ?_⟩
  intro j ⟨ψj⟩
  have hij : Nonempty (BaricEquiv (SemidirectBernstein.weightProj (exDimThreeRepOp k j))
      (SemidirectBernstein.weightProj (exDimThreeRepOp k i))) :=
    ⟨ψj.symm.trans ((ψ₀.symm.trans ψe).trans ψi)⟩
  exact (exDimThreeRepOp_equiv_iff j i).mp
    ((bernsteinOpEquiv_iff_nonempty_baricEquiv _ _).mpr hij)

end EquivalenceClassesExDimThreeFiber

end Papers.arxiv_2203_13627
