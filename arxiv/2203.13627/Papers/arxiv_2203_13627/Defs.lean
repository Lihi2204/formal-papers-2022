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

public import PaperLib.Algebra.NonAssociative.BernsteinAlgebra
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Basis.Basic

import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Tactic.Abel

/-!
# Definitions for the Structure and Classification of Bernstein Algebras

This module formalizes the core definitions and foundational remarks from Sections 1 and 2 of
G. Militaru, *On the structure and classification of Bernstein algebras* (`arXiv:2203.13627`):

* The canonical affine semidirect product `(V, +) ⋊ GL_k(V)` (`AffineSemidirect`) with group law
  `(w, g) * (v, f) = (w + g v, g * f)`.
* Bernstein operators (`IsBernsteinOperator`, `bernsteinOperators`) and normal Bernstein operators
  (`IsNormalBernsteinOperator`, `normalBernsteinOperators`) on commutative non-associative
  `k`-algebras.
* Remarks on 4-algebras, inclusions of normal Bernstein operators into Bernstein operators,
  characterization of the trivial idempotents `0` and `id`, and linearization of the defining
  identity in characteristic not `2`.
* The semidirect product algebra `SemidirectBernstein k V Ω` (`V ⋊_{(·, Ω)} k`) with its weight
  projection `SemidirectBernstein.weightProj`, distinguished idempotent, basis elements, and
  linear equivalence with `V × k`.
* The abelian / zero algebra `ZeroAlg k V` and trivial, constant, and unit Bernstein algebras
  (`TrivialBernstein`, `ConstantBernstein`, `UnitBernstein`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_13627

open NonAssocRing

/-! ### Section 1: Canonical Semidirect Product `(V, +) ⋊ GL_k(V)` -/

section AffineSemidirect

variable (k V : Type*) [Field k] [AddCommGroup V] [Module k V]

/-- The canonical action of `GL_k(V)` on `(V, +)` (viewed as `Multiplicative V`) by linear
automorphisms. -/
def linearEquivMulAut : (V ≃ₗ[k] V) →* MulAut (Multiplicative V) where
  toFun g :=
    { toFun := fun x => Multiplicative.ofAdd (g (Multiplicative.toAdd x))
      invFun := fun x => Multiplicative.ofAdd (g.symm (Multiplicative.toAdd x))
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_mul' := fun x y => by
        change Multiplicative.ofAdd (g (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
          Multiplicative.ofAdd (g (Multiplicative.toAdd x)) *
          Multiplicative.ofAdd (g (Multiplicative.toAdd y))
        rw [map_add, ofAdd_add] }
  map_one' := by
    ext x
    simp
  map_mul' g f := by
    ext x
    simp

/-- Evaluating `linearEquivMulAut k V g` on `x : Multiplicative V`. -/
@[simp, grind =]
theorem linearEquivMulAut_apply (g : V ≃ₗ[k] V) (x : Multiplicative V) :
    linearEquivMulAut k V g x = Multiplicative.ofAdd (g (Multiplicative.toAdd x)) := by
  rfl

/-- Evaluating the inverse of `linearEquivMulAut k V g` on `x : Multiplicative V`. -/
@[simp, grind =]
theorem linearEquivMulAut_symm_apply (g : V ≃ₗ[k] V) (x : Multiplicative V) :
    (linearEquivMulAut k V g).symm x = Multiplicative.ofAdd (g.symm (Multiplicative.toAdd x)) := by
  rfl

/-- The canonical semidirect product `(V, +) ⋊ GL_k(V)` with multiplication
`(w, g) * (v, f) = (w + g v, g * f)`. -/
abbrev AffineSemidirect :=
  Multiplicative V ⋊[linearEquivMulAut k V] (V ≃ₗ[k] V)

namespace AffineSemidirect

variable {k V}

/-- Construct an element `(v, f)` of the affine semidirect product `(V, +) ⋊ GL_k(V)`. -/
def mk (v : V) (f : V ≃ₗ[k] V) : AffineSemidirect k V :=
  SemidirectProduct.mk (Multiplicative.ofAdd v) f

/-- Definitional unfolding of `AffineSemidirect.mk`. -/
theorem mk_def (v : V) (f : V ≃ₗ[k] V) :
    mk v f = SemidirectProduct.mk (Multiplicative.ofAdd v) f := by
  rfl

/-- The translation (vector) component of an element of `AffineSemidirect k V`. -/
def vec (x : AffineSemidirect k V) : V :=
  Multiplicative.toAdd x.left

/-- Definitional unfolding of `AffineSemidirect.vec`. -/
theorem vec_def (x : AffineSemidirect k V) : vec x = Multiplicative.toAdd x.left := by
  rfl

/-- The linear automorphism component of an element of `AffineSemidirect k V`. -/
def lin (x : AffineSemidirect k V) : V ≃ₗ[k] V :=
  x.right

/-- Definitional unfolding of `AffineSemidirect.lin`. -/
theorem lin_def (x : AffineSemidirect k V) : lin x = x.right := by
  rfl

/-- The vector component of `AffineSemidirect.mk v f` is `v`. -/
@[simp, grind =]
theorem vec_mk (v : V) (f : V ≃ₗ[k] V) : (mk v f).vec = v := by
  rw [vec_def, mk_def]
  simp

/-- The linear component of `AffineSemidirect.mk v f` is `f`. -/
@[simp, grind =]
theorem lin_mk (v : V) (f : V ≃ₗ[k] V) : (mk v f).lin = f := by
  rw [lin_def, mk_def]

/-- Reconstructing an element of `AffineSemidirect k V` from its components. -/
@[simp, grind =]
theorem mk_vec_lin (x : AffineSemidirect k V) : mk x.vec x.lin = x := by
  rw [mk_def, vec_def, lin_def]
  ext
  · simp
  · rfl

/-- Two elements of `AffineSemidirect k V` are equal if their vector and linear components
agree. -/
@[ext]
theorem ext {x y : AffineSemidirect k V} (hv : x.vec = y.vec) (hl : x.lin = y.lin) : x = y := by
  rw [← mk_vec_lin x, ← mk_vec_lin y, hv, hl]

/-- The vector component of the identity element is `0`. -/
@[simp, grind =]
theorem vec_one : (1 : AffineSemidirect k V).vec = 0 := by
  rw [vec_def]
  rfl

/-- The linear component of the identity element is `1`. -/
@[simp, grind =]
theorem lin_one : (1 : AffineSemidirect k V).lin = 1 := by
  rw [lin_def]
  rfl

/-- `AffineSemidirect.mk 0 1` is the identity element. -/
@[simp, grind =]
theorem mk_one : mk (0 : V) (1 : V ≃ₗ[k] V) = 1 := by
  ext <;> simp

/-- Multiplication in `AffineSemidirect k V` satisfies `(w, g) * (v, f) = (w + g v, g * f)`. -/
@[simp, grind =]
theorem mk_mul (w : V) (g : V ≃ₗ[k] V) (v : V) (f : V ≃ₗ[k] V) :
    mk w g * mk v f = mk (w + g v) (g * f) := by
  rw [mk_def, mk_def, mk_def]
  ext
  · change Multiplicative.ofAdd w * linearEquivMulAut k V g (Multiplicative.ofAdd v) =
      Multiplicative.ofAdd (w + g v)
    rw [linearEquivMulAut_apply, toAdd_ofAdd, ofAdd_add]
  · rfl

/-- The vector component of a product in `AffineSemidirect k V`. -/
@[simp, grind =]
theorem vec_mul (x y : AffineSemidirect k V) : (x * y).vec = x.vec + x.lin y.vec := by
  conv_lhs => rw [← mk_vec_lin x, ← mk_vec_lin y]
  rw [mk_mul, vec_mk]

/-- The linear component of a product in `AffineSemidirect k V`. -/
@[simp, grind =]
theorem lin_mul (x y : AffineSemidirect k V) : (x * y).lin = x.lin * y.lin := by
  conv_lhs => rw [← mk_vec_lin x, ← mk_vec_lin y]
  rw [mk_mul, lin_mk]

/-- Inversion in `AffineSemidirect k V` satisfies `(v, f)⁻¹ = (-(f.symm v), f⁻¹)`. -/
@[simp, grind =]
theorem mk_inv (v : V) (f : V ≃ₗ[k] V) : (mk v f)⁻¹ = mk (-(f.symm v)) f⁻¹ := by
  apply inv_eq_of_mul_eq_one_left
  rw [mk_mul]
  have h1 : -(f.symm v) + f⁻¹ v = 0 := by
    change -(f.symm v) + f.symm v = 0
    exact neg_add_cancel (f.symm v)
  rw [h1, inv_mul_cancel, mk_one]

/-- The vector component of an inverse in `AffineSemidirect k V`. -/
@[simp, grind =]
theorem vec_inv (x : AffineSemidirect k V) : x⁻¹.vec = -(x.lin.symm x.vec) := by
  conv_lhs => rw [← mk_vec_lin x]
  rw [mk_inv, vec_mk]

/-- The linear component of an inverse in `AffineSemidirect k V`. -/
@[simp, grind =]
theorem lin_inv (x : AffineSemidirect k V) : x⁻¹.lin = x.lin⁻¹ := by
  conv_lhs => rw [← mk_vec_lin x]
  rw [mk_inv, lin_mk]

end AffineSemidirect

end AffineSemidirect

/-! ### Section 2: Bernstein Operators and Normal Bernstein Operators -/

section BernsteinOperators

variable {k V : Type*} [Field k] [NonUnitalNonAssocCommRing V] [Module k V]

/-- A linear endomorphism `Ω : Module.End k V` is a *Bernstein operator* on `(V, ·)` if
`Ω * Ω = Ω`, `(x * x) * Ω x = 0`, and `Ω x * Ω x + Ω (x * x) = x * x` for all `x : V`. -/
def IsBernsteinOperator (Ω : Module.End k V) : Prop :=
  Ω * Ω = Ω ∧ ∀ x : V, (x * x) * Ω x = 0 ∧ Ω x * Ω x + Ω (x * x) = x * x

/-- Characterization of a Bernstein operator. -/
theorem isBernsteinOperator_iff (Ω : Module.End k V) :
    IsBernsteinOperator Ω ↔
      Ω * Ω = Ω ∧ ∀ x : V, (x * x) * Ω x = 0 ∧ Ω x * Ω x + Ω (x * x) = x * x := by
  rfl

/-- A Bernstein operator is idempotent. -/
theorem IsBernsteinOperator.idem {Ω : Module.End k V} (h : IsBernsteinOperator Ω) :
    Ω * Ω = Ω :=
  h.1

/-- Pointwise idempotence of a Bernstein operator. -/
theorem IsBernsteinOperator.idem_apply {Ω : Module.End k V} (h : IsBernsteinOperator Ω) (x : V) :
    Ω (Ω x) = Ω x :=
  DFunLike.congr_fun h.1 x

/-- A Bernstein operator satisfies `(x * x) * Ω x = 0` for every `x : V`. -/
theorem IsBernsteinOperator.sq_mul_apply {Ω : Module.End k V} (h : IsBernsteinOperator Ω)
    (x : V) : (x * x) * Ω x = 0 :=
  (h.2 x).1

/-- A Bernstein operator satisfies `Ω x * Ω x + Ω (x * x) = x * x` for every `x : V`. -/
theorem IsBernsteinOperator.apply_sq_add_apply_sq {Ω : Module.End k V}
    (h : IsBernsteinOperator Ω) (x : V) : Ω x * Ω x + Ω (x * x) = x * x :=
  (h.2 x).2

/-- A linear endomorphism `Ω : Module.End k V` is a *normal Bernstein operator* on `(V, ·)` if
`Ω * Ω = Ω`, `Ω (x * x) = 0`, and `Ω x * y = x * y` for all `x, y : V`. -/
def IsNormalBernsteinOperator (Ω : Module.End k V) : Prop :=
  Ω * Ω = Ω ∧ ∀ x y : V, Ω (x * x) = 0 ∧ Ω x * y = x * y

/-- Characterization of a normal Bernstein operator. -/
theorem isNormalBernsteinOperator_iff (Ω : Module.End k V) :
    IsNormalBernsteinOperator Ω ↔ Ω * Ω = Ω ∧ ∀ x y : V, Ω (x * x) = 0 ∧ Ω x * y = x * y := by
  rfl

/-- A normal Bernstein operator is idempotent. -/
theorem IsNormalBernsteinOperator.idem {Ω : Module.End k V} (h : IsNormalBernsteinOperator Ω) :
    Ω * Ω = Ω :=
  h.1

/-- Pointwise idempotence of a normal Bernstein operator. -/
theorem IsNormalBernsteinOperator.idem_apply {Ω : Module.End k V}
    (h : IsNormalBernsteinOperator Ω) (x : V) : Ω (Ω x) = Ω x :=
  DFunLike.congr_fun h.1 x

/-- A normal Bernstein operator annihilates every square. -/
theorem IsNormalBernsteinOperator.apply_sq {Ω : Module.End k V}
    (h : IsNormalBernsteinOperator Ω) (x : V) : Ω (x * x) = 0 :=
  (h.2 x x).1

/-- A normal Bernstein operator satisfies `Ω x * y = x * y` for all `x, y : V`. -/
theorem IsNormalBernsteinOperator.apply_mul {Ω : Module.End k V}
    (h : IsNormalBernsteinOperator Ω) (x y : V) : Ω x * y = x * y :=
  (h.2 x y).2

/-- In a commutative algebra admitting a normal Bernstein operator, `(x * x) * y = 0` for all
`x, y`. -/
theorem IsNormalBernsteinOperator.sq_mul {Ω : Module.End k V}
    (h : IsNormalBernsteinOperator Ω) (x y : V) : (x * x) * y = 0 := by
  rw [← h.apply_mul (x * x) y, h.apply_sq x, zero_mul]

/-- Every normal Bernstein operator is a Bernstein operator. -/
theorem IsNormalBernsteinOperator.isBernsteinOperator {Ω : Module.End k V}
    (h : IsNormalBernsteinOperator Ω) : IsBernsteinOperator Ω := by
  rw [isBernsteinOperator_iff]
  refine ⟨h.idem, fun x => ⟨h.sq_mul x (Ω x), ?_⟩⟩
  rw [h.apply_sq x, add_zero, h.apply_mul x (Ω x), mul_comm x (Ω x), h.apply_mul x x]

end BernsteinOperators

section BernsteinOperatorSets

variable (k V : Type*) [Field k] [NonUnitalNonAssocCommRing V] [Module k V]

/-- The set of all Bernstein operators on `(V, ·)`. -/
def bernsteinOperators : Set (Module.End k V) :=
  {Ω | IsBernsteinOperator Ω}

/-- The set of all normal Bernstein operators on `(V, ·)`. -/
def normalBernsteinOperators : Set (Module.End k V) :=
  {Ω | IsNormalBernsteinOperator Ω}

/-- The set of normal Bernstein operators is contained in the set of Bernstein operators. -/
theorem normalBernsteinOperators_subset_bernsteinOperators :
    normalBernsteinOperators k V ⊆ bernsteinOperators k V :=
  fun _ h => h.isBernsteinOperator

end BernsteinOperatorSets

section BernsteinOperatorsRemarks

variable {k V : Type*} [Field k] [NonUnitalNonAssocCommRing V] [Module k V]

/-- Membership in `bernsteinOperators k V` is equivalent to `IsBernsteinOperator`. -/
@[simp, grind =]
theorem mem_bernsteinOperators {Ω : Module.End k V} :
    Ω ∈ bernsteinOperators k V ↔ IsBernsteinOperator Ω := by
  rfl

/-- Membership in `normalBernsteinOperators k V` is equivalent to `IsNormalBernsteinOperator`. -/
@[simp, grind =]
theorem mem_normalBernsteinOperators {Ω : Module.End k V} :
    Ω ∈ normalBernsteinOperators k V ↔ IsNormalBernsteinOperator Ω := by
  rfl

/-! ### Remarks on 4-Algebras and Bernstein Operators -/

/-- The bar-ideal of a Bernstein algebra is a commutative 4-algebra. -/
theorem baricKer_isFourAlgebra {A : Type*} [NonUnitalNonAssocCommRing A] [Module k A]
    {ω : A →ₙₐ[k] k} (hω : IsBernsteinWeight ω) : IsFourAlgebra (baricKer ω) :=
  hω.baricKer_isFourAlgebra

private theorem eq_zero_of_two_smul_eq_zero [NeZero (2 : k)] {v : V} (h : (2 : k) • v = 0) :
    v = 0 := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  calc
    v = (1 : k) • v := (one_smul k v).symm
    _ = ((2 : k)⁻¹ * (2 : k)) • v := by rw [inv_mul_cancel₀ h2]
    _ = (2 : k)⁻¹ • ((2 : k) • v) := mul_smul (2 : k)⁻¹ (2 : k) v
    _ = 0 := by rw [h, smul_zero]

private theorem mul_eq_zero_of_sq_eq_zero [NeZero (2 : k)] (hsq : ∀ x : V, x * x = 0)
    (x y : V) : x * y = 0 := by
  apply eq_zero_of_two_smul_eq_zero (k := k)
  rw [two_smul]
  have h := hsq (x + y)
  rw [add_mul, mul_add, mul_add, hsq x, hsq y, mul_comm y x, zero_add, add_zero] at h
  exact h

/-- Over a field of characteristic not `2`, `0` is a Bernstein operator on `(V, ·)` if and only
if `(V, ·)` is the zero (abelian) algebra. -/
theorem zero_mem_bernsteinOperators_iff [NeZero (2 : k)] :
    (0 : Module.End k V) ∈ bernsteinOperators k V ↔ ∀ x y : V, x * y = 0 := by
  rw [mem_bernsteinOperators, isBernsteinOperator_iff]
  constructor
  · rintro ⟨_, h⟩
    refine mul_eq_zero_of_sq_eq_zero (k := k) fun x => ?_
    have hx := (h x).2
    simp only [LinearMap.zero_apply, zero_mul, zero_add] at hx
    exact hx.symm
  · intro h
    refine ⟨mul_zero 0, fun x => ?_⟩
    simp [h]

/-- Over a field of characteristic not `2`, `LinearMap.id` is a Bernstein operator on `(V, ·)` if
and only if `(V, ·)` is the zero (abelian) algebra. -/
theorem id_mem_bernsteinOperators_iff [NeZero (2 : k)] :
    (LinearMap.id : Module.End k V) ∈ bernsteinOperators k V ↔ ∀ x y : V, x * y = 0 := by
  rw [mem_bernsteinOperators, isBernsteinOperator_iff]
  constructor
  · rintro ⟨_, h⟩
    refine mul_eq_zero_of_sq_eq_zero (k := k) fun x => ?_
    have hx := (h x).2
    simp only [LinearMap.id_apply] at hx
    exact left_eq_add.mp hx.symm
  · intro h
    refine ⟨mul_one LinearMap.id, fun x => ?_⟩
    simp [h]

/-- Linearized characterization of Bernstein operators in characteristic not `2`. -/
theorem isBernsteinOperator_iff_linearized [NeZero (2 : k)] (Ω : Module.End k V) :
    IsBernsteinOperator Ω ↔
      Ω * Ω = Ω ∧ (∀ x : V, (x * x) * Ω x = 0) ∧
        (∀ x y : V, Ω x * Ω y + Ω (x * y) = x * y) := by
  rw [isBernsteinOperator_iff]
  constructor
  · rintro ⟨hidem, h⟩
    refine ⟨hidem, fun x => (h x).1, fun x y => ?_⟩
    have hx := (h x).2
    have hy := (h y).2
    have hxy := (h (x + y)).2
    rw [map_add, add_mul, mul_add, mul_add, add_mul, mul_add, mul_add,
      map_add, map_add, map_add, mul_comm y x, mul_comm (Ω y) (Ω x)] at hxy
    have hdiff : (2 : k) • (Ω x * Ω y + Ω (x * y) - x * y) = 0 := by
      rw [two_smul]
      have h1 :
          (Ω x * Ω x + Ω (x * x)) + (Ω y * Ω y + Ω (y * y)) +
            ((Ω x * Ω y + Ω (x * y)) + (Ω x * Ω y + Ω (x * y))) =
          (x * x + y * y) + (x * y + x * y) := by
        calc
          (Ω x * Ω x + Ω (x * x)) + (Ω y * Ω y + Ω (y * y)) +
              ((Ω x * Ω y + Ω (x * y)) + (Ω x * Ω y + Ω (x * y)))
              = Ω x * Ω x + Ω x * Ω y + (Ω x * Ω y + Ω y * Ω y) +
                  (Ω (x * x) + Ω (x * y) + (Ω (x * y) + Ω (y * y))) := by abel
          _ = x * x + x * y + (x * y + y * y) := hxy
          _ = (x * x + y * y) + (x * y + x * y) := by abel
      rw [hx, hy] at h1
      have h2 := add_left_cancel h1
      calc
        Ω x * Ω y + Ω (x * y) - x * y + (Ω x * Ω y + Ω (x * y) - x * y)
            = ((Ω x * Ω y + Ω (x * y)) + (Ω x * Ω y + Ω (x * y))) - (x * y + x * y) := by abel
        _ = 0 := sub_eq_zero.mpr h2
    exact sub_eq_zero.mp (eq_zero_of_two_smul_eq_zero (k := k) hdiff)
  · rintro ⟨hidem, h1, h2⟩
    exact ⟨hidem, fun x => ⟨h1 x, h2 x x⟩⟩

end BernsteinOperatorsRemarks

/-! ### Section 3: The Semidirect Product Algebra `V ⋊_{(·, Ω)} k` -/

section SemidirectBernstein

/-- The semidirect product algebra `V ⋊_{(·, Ω)} k` associated to a bilinear multiplication on `V`
and a linear endomorphism `Ω : Module.End k V`. As a `k`-vector space it is `V × k`, with
multiplication `(x, α) * (y, β) = (x * y + (2 : k)⁻¹ • (α • Ω y + β • Ω x), α * β)`. -/
structure SemidirectBernstein (k V : Type*) [Field k] [NonUnitalNonAssocRing V] [Module k V]
    (Ω : Module.End k V) where
  /-- The `V`-component of an element of `V ⋊_{(·, Ω)} k`. -/
  fst : V
  /-- The scalar `k`-component of an element of `V ⋊_{(·, Ω)} k`. -/
  snd : k

namespace SemidirectBernstein

variable {k V : Type*} [Field k] [NonUnitalNonAssocRing V] [Module k V] {Ω : Module.End k V}

/-- Two elements of `SemidirectBernstein k V Ω` are equal if their `fst` and `snd` components
agree. -/
@[ext]
theorem ext {p q : SemidirectBernstein k V Ω} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) :
    p = q := by
  cases p
  cases q
  congr

/-- Reconstructing an element of `SemidirectBernstein k V Ω` from its components. -/
@[simp, grind =]
theorem mk_fst_snd (p : SemidirectBernstein k V Ω) :
    (⟨p.fst, p.snd⟩ : SemidirectBernstein k V Ω) = p := by
  cases p
  rfl

/-- Componentwise additive commutative group structure on `SemidirectBernstein k V Ω`. -/
instance instAddCommGroup (Ω : Module.End k V) : AddCommGroup (SemidirectBernstein k V Ω) where
  zero := ⟨0, 0⟩
  add p q := ⟨p.fst + q.fst, p.snd + q.snd⟩
  neg p := ⟨-p.fst, -p.snd⟩
  sub p q := ⟨p.fst - q.fst, p.snd - q.snd⟩
  nsmul n p := ⟨n • p.fst, n • p.snd⟩
  zsmul n p := ⟨n • p.fst, n • p.snd⟩
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _

/-- The `fst` component of `0`. -/
@[simp, grind =]
theorem fst_zero : (0 : SemidirectBernstein k V Ω).fst = 0 := by
  rfl

/-- The `snd` component of `0`. -/
@[simp, grind =]
theorem snd_zero : (0 : SemidirectBernstein k V Ω).snd = 0 := by
  rfl

/-- `⟨0, 0⟩` is the zero element of `SemidirectBernstein k V Ω`. -/
@[simp, grind =]
theorem mk_zero : (⟨0, 0⟩ : SemidirectBernstein k V Ω) = 0 := by
  rfl

/-- The `fst` component of a sum. -/
@[simp, grind =]
theorem fst_add (p q : SemidirectBernstein k V Ω) : (p + q).fst = p.fst + q.fst := by
  rfl

/-- The `snd` component of a sum. -/
@[simp, grind =]
theorem snd_add (p q : SemidirectBernstein k V Ω) : (p + q).snd = p.snd + q.snd := by
  rfl

/-- Addition of constructor terms in `SemidirectBernstein k V Ω`. -/
@[simp, grind =]
theorem mk_add_mk (x y : V) (α β : k) :
    (⟨x, α⟩ : SemidirectBernstein k V Ω) + ⟨y, β⟩ = ⟨x + y, α + β⟩ := by
  rfl

/-- The `fst` component of a negation. -/
@[simp, grind =]
theorem fst_neg (p : SemidirectBernstein k V Ω) : (-p).fst = -p.fst := by
  rfl

/-- The `snd` component of a negation. -/
@[simp, grind =]
theorem snd_neg (p : SemidirectBernstein k V Ω) : (-p).snd = -p.snd := by
  rfl

/-- Negation of a constructor term in `SemidirectBernstein k V Ω`. -/
@[simp, grind =]
theorem mk_neg (x : V) (α : k) :
    -(⟨x, α⟩ : SemidirectBernstein k V Ω) = ⟨-x, -α⟩ := by
  rfl

/-- The `fst` component of a difference. -/
@[simp, grind =]
theorem fst_sub (p q : SemidirectBernstein k V Ω) : (p - q).fst = p.fst - q.fst := by
  rfl

/-- The `snd` component of a difference. -/
@[simp, grind =]
theorem snd_sub (p q : SemidirectBernstein k V Ω) : (p - q).snd = p.snd - q.snd := by
  rfl

/-- Subtraction of constructor terms in `SemidirectBernstein k V Ω`. -/
@[simp, grind =]
theorem mk_sub_mk (x y : V) (α β : k) :
    (⟨x, α⟩ : SemidirectBernstein k V Ω) - ⟨y, β⟩ = ⟨x - y, α - β⟩ := by
  rfl

/-- Componentwise `k`-module structure on `SemidirectBernstein k V Ω`. -/
instance instModule (Ω : Module.End k V) : Module k (SemidirectBernstein k V Ω) where
  smul c p := ⟨c • p.fst, c * p.snd⟩
  one_smul p := by
    ext
    · exact one_smul k p.fst
    · exact one_mul p.snd
  mul_smul c d p := by
    ext
    · exact mul_smul c d p.fst
    · exact mul_assoc c d p.snd
  smul_zero c := by
    ext
    · exact smul_zero c
    · exact mul_zero c
  smul_add c p q := by
    ext
    · exact smul_add c p.fst q.fst
    · exact mul_add c p.snd q.snd
  add_smul c d p := by
    ext
    · exact add_smul c d p.fst
    · exact add_mul c d p.snd
  zero_smul p := by
    ext
    · exact zero_smul k p.fst
    · exact zero_mul p.snd

/-- The `fst` component of a scalar multiple. -/
@[simp, grind =]
theorem fst_smul (c : k) (p : SemidirectBernstein k V Ω) : (c • p).fst = c • p.fst := by
  rfl

/-- The `snd` component of a scalar multiple. -/
@[simp, grind =]
theorem snd_smul (c : k) (p : SemidirectBernstein k V Ω) : (c • p).snd = c * p.snd := by
  rfl

/-- Scalar multiplication of a constructor term in `SemidirectBernstein k V Ω`. -/
@[simp, grind =]
theorem mk_smul (c : k) (x : V) (α : k) :
    c • (⟨x, α⟩ : SemidirectBernstein k V Ω) = ⟨c • x, c * α⟩ := by
  rfl

/-- Semidirect product multiplication
`(x, α) * (y, β) = (x * y + (2 : k)⁻¹ • (α • Ω y + β • Ω x), α * β)`. -/
instance instMul (Ω : Module.End k V) : Mul (SemidirectBernstein k V Ω) where
  mul p q := ⟨p.fst * q.fst + (2 : k)⁻¹ • (p.snd • Ω q.fst + q.snd • Ω p.fst), p.snd * q.snd⟩

/-- The `fst` component of a product in `SemidirectBernstein k V Ω`. -/
@[simp, grind =]
theorem fst_mul (p q : SemidirectBernstein k V Ω) :
    (p * q).fst = p.fst * q.fst + (2 : k)⁻¹ • (p.snd • Ω q.fst + q.snd • Ω p.fst) := by
  rfl

/-- The `snd` component of a product in `SemidirectBernstein k V Ω`. -/
@[simp, grind =]
theorem snd_mul (p q : SemidirectBernstein k V Ω) : (p * q).snd = p.snd * q.snd := by
  rfl

/-- Multiplication of constructor terms in `SemidirectBernstein k V Ω`. -/
@[simp, grind =]
theorem mk_mul_mk (x y : V) (α β : k) :
    (⟨x, α⟩ : SemidirectBernstein k V Ω) * ⟨y, β⟩ =
      ⟨x * y + (2 : k)⁻¹ • (α • Ω y + β • Ω x), α * β⟩ := by
  rfl

/-- The `fst` component of a square in `SemidirectBernstein k V Ω` when `char k ≠ 2`. -/
theorem fst_sq [NeZero (2 : k)] (p : SemidirectBernstein k V Ω) :
    (p * p).fst = p.fst * p.fst + p.snd • Ω p.fst := by
  rw [fst_mul, ← two_smul k (p.snd • Ω p.fst), ← mul_smul,
    inv_mul_cancel₀ (NeZero.ne (2 : k)), one_smul]

/-- The `snd` component of a square in `SemidirectBernstein k V Ω`. -/
theorem snd_sq (p : SemidirectBernstein k V Ω) : (p * p).snd = p.snd ^ 2 := by
  rw [snd_mul, sq]

/-- Non-unital non-associative ring structure on `SemidirectBernstein k V Ω`. -/
instance instNonUnitalNonAssocRing (Ω : Module.End k V) :
    NonUnitalNonAssocRing (SemidirectBernstein k V Ω) where
  __ := instAddCommGroup Ω
  __ := instMul Ω
  left_distrib a b c := by
    ext
    · change a.fst * (b.fst + c.fst) +
          (2 : k)⁻¹ • (a.snd • Ω (b.fst + c.fst) + (b.snd + c.snd) • Ω a.fst) =
        (a.fst * b.fst + (2 : k)⁻¹ • (a.snd • Ω b.fst + b.snd • Ω a.fst)) +
        (a.fst * c.fst + (2 : k)⁻¹ • (a.snd • Ω c.fst + c.snd • Ω a.fst))
      rw [mul_add, map_add, smul_add, add_smul, smul_add, smul_add, smul_add, smul_add, smul_add]
      abel
    · exact mul_add a.snd b.snd c.snd
  right_distrib a b c := by
    ext
    · change (a.fst + b.fst) * c.fst +
          (2 : k)⁻¹ • ((a.snd + b.snd) • Ω c.fst + c.snd • Ω (a.fst + b.fst)) =
        (a.fst * c.fst + (2 : k)⁻¹ • (a.snd • Ω c.fst + c.snd • Ω a.fst)) +
        (b.fst * c.fst + (2 : k)⁻¹ • (b.snd • Ω c.fst + c.snd • Ω b.fst))
      rw [add_mul, add_smul, map_add, smul_add, smul_add, smul_add, smul_add, smul_add, smul_add]
      abel
    · exact add_mul a.snd b.snd c.snd
  zero_mul a := by
    ext
    · change (0 : V) * a.fst + (2 : k)⁻¹ • ((0 : k) • Ω a.fst + a.snd • Ω 0) = 0
      simp
    · exact zero_mul a.snd
  mul_zero a := by
    ext
    · change a.fst * (0 : V) + (2 : k)⁻¹ • (a.snd • Ω 0 + (0 : k) • Ω a.fst) = 0
      simp
    · exact mul_zero a.snd

/-- Left scalar compatibility `c • (p * q) = (c • p) * q` on `SemidirectBernstein k V Ω`. -/
instance instIsScalarTower [IsScalarTower k V V] (Ω : Module.End k V) :
    IsScalarTower k (SemidirectBernstein k V Ω) (SemidirectBernstein k V Ω) where
  smul_assoc c p q := by
    ext
    · change ((c • p) * q).fst = (c • (p * q)).fst
      simp only [fst_mul, fst_smul, snd_smul, smul_mul_assoc, map_smul, smul_add]
      congr 1
      rw [mul_smul, smul_comm (2 : k)⁻¹ c, smul_comm q.snd c, smul_comm (2 : k)⁻¹ c]
    · change ((c • p) * q).snd = (c • (p * q)).snd
      simp only [snd_mul, snd_smul]
      exact mul_assoc c p.snd q.snd

/-- Right scalar compatibility `p * (c • q) = c • (p * q)` on `SemidirectBernstein k V Ω`. -/
instance instSMulCommClass [SMulCommClass k V V] (Ω : Module.End k V) :
    SMulCommClass k (SemidirectBernstein k V Ω) (SemidirectBernstein k V Ω) where
  smul_comm c p q := by
    ext
    · change (c • (p * q)).fst = (p * (c • q)).fst
      simp only [fst_mul, fst_smul, snd_smul, mul_smul_comm, map_smul, smul_add]
      congr 1
      rw [mul_smul, smul_comm c (2 : k)⁻¹, smul_comm c p.snd, smul_comm c (2 : k)⁻¹]
    · change (c • (p * q)).snd = (p * (c • q)).snd
      simp only [snd_mul, snd_smul]
      exact (mul_left_comm p.snd c q.snd).symm

/-- The semidirect product multiplication on `V ⋊_{(·, Ω)} k` is commutative if and only if the
multiplication on `V` is commutative. -/
theorem mul_comm_iff (Ω : Module.End k V) :
    (∀ a b : SemidirectBernstein k V Ω, a * b = b * a) ↔ ∀ x y : V, x * y = y * x := by
  constructor
  · intro h x y
    have hxy := congrArg SemidirectBernstein.fst (h ⟨x, 0⟩ ⟨y, 0⟩)
    simpa [fst_mul] using hxy
  · intro h a b
    ext
    · simp only [fst_mul, h a.fst b.fst, add_comm (a.snd • Ω b.fst)]
    · exact mul_comm a.snd b.snd

/-- The canonical weight projection `π₂ : V ⋊_{(·, Ω)} k →ₙₐ[k] k`, `(x, α) ↦ α`. -/
def weightProj (Ω : Module.End k V) : SemidirectBernstein k V Ω →ₙₐ[k] k where
  toFun p := p.snd
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Evaluating `weightProj Ω` on `p` returns `p.snd`. -/
@[simp, grind =]
theorem weightProj_apply (Ω : Module.End k V) (p : SemidirectBernstein k V Ω) :
    weightProj Ω p = p.snd := by
  rfl

/-- The canonical embedding `x ↦ (x, 0)` of `V` into `SemidirectBernstein k V Ω`. -/
def basisElem (Ω : Module.End k V) (x : V) : SemidirectBernstein k V Ω :=
  ⟨x, 0⟩

/-- Definitional unfolding of `SemidirectBernstein.basisElem`. -/
theorem basisElem_def (Ω : Module.End k V) (x : V) : basisElem Ω x = ⟨x, 0⟩ := by
  rfl

/-- The `fst` component of `basisElem Ω x` is `x`. -/
@[simp, grind =]
theorem fst_basisElem (Ω : Module.End k V) (x : V) : (basisElem Ω x).fst = x := by
  rfl

/-- The `snd` component of `basisElem Ω x` is `0`. -/
@[simp, grind =]
theorem snd_basisElem (Ω : Module.End k V) (x : V) : (basisElem Ω x).snd = 0 := by
  rfl

/-- The distinguished weight-`1` idempotent `f = (0, 1)` of `SemidirectBernstein k V Ω`. -/
def distinguishedElem (Ω : Module.End k V) : SemidirectBernstein k V Ω :=
  ⟨0, 1⟩

/-- Definitional unfolding of `SemidirectBernstein.distinguishedElem`. -/
theorem distinguishedElem_def (Ω : Module.End k V) : distinguishedElem Ω = ⟨0, 1⟩ := by
  rfl

/-- The `fst` component of `distinguishedElem Ω` is `0`. -/
@[simp, grind =]
theorem fst_distinguishedElem (Ω : Module.End k V) : (distinguishedElem Ω).fst = 0 := by
  rfl

/-- The `snd` component of `distinguishedElem Ω` is `1`. -/
@[simp, grind =]
theorem snd_distinguishedElem (Ω : Module.End k V) : (distinguishedElem Ω).snd = 1 := by
  rfl

/-- The canonical weight projection `weightProj Ω` is nonzero. -/
theorem weightProj_ne_zero (Ω : Module.End k V) : weightProj Ω ≠ 0 := by
  intro h0
  have h1 := DFunLike.congr_fun h0 (distinguishedElem Ω)
  simp only [weightProj_apply, snd_distinguishedElem, NonUnitalAlgHom.zero_apply] at h1
  exact one_ne_zero h1

/-- The distinguished element `f = (0, 1)` is idempotent: `f * f = f`. -/
@[simp, grind =]
theorem distinguishedElem_sq (Ω : Module.End k V) :
    distinguishedElem Ω * distinguishedElem Ω = distinguishedElem Ω := by
  ext
  · simp [fst_mul]
  · simp [snd_mul]

/-- Multiplication of embedded elements `basisElem Ω x * basisElem Ω y = basisElem Ω (x * y)`. -/
@[simp, grind =]
theorem basisElem_mul_basisElem (Ω : Module.End k V) (x y : V) :
    basisElem Ω x * basisElem Ω y = basisElem Ω (x * y) := by
  ext
  · simp [fst_mul]
  · simp [snd_mul]

/-- Right multiplication of `basisElem Ω x` by `distinguishedElem Ω` yields
`basisElem Ω ((2 : k)⁻¹ • Ω x)`. -/
@[simp, grind =]
theorem basisElem_mul_distinguishedElem (Ω : Module.End k V) (x : V) :
    basisElem Ω x * distinguishedElem Ω = basisElem Ω ((2 : k)⁻¹ • Ω x) := by
  ext
  · simp [fst_mul]
  · simp [snd_mul]

/-- Left multiplication of `basisElem Ω x` by `distinguishedElem Ω` yields
`basisElem Ω ((2 : k)⁻¹ • Ω x)`. -/
@[simp, grind =]
theorem distinguishedElem_mul_basisElem (Ω : Module.End k V) (x : V) :
    distinguishedElem Ω * basisElem Ω x = basisElem Ω ((2 : k)⁻¹ • Ω x) := by
  ext
  · simp [fst_mul]
  · simp [snd_mul]

/-- The weight of `distinguishedElem Ω` is `1`. -/
@[grind =]
theorem weightProj_distinguishedElem (Ω : Module.End k V) :
    weightProj Ω (distinguishedElem Ω) = 1 := by
  rfl

/-- The weight of `basisElem Ω x` is `0`. -/
@[grind =]
theorem weightProj_basisElem (Ω : Module.End k V) (x : V) :
    weightProj Ω (basisElem Ω x) = 0 := by
  rfl

/-- Every element `p` decomposes as `basisElem Ω p.fst + p.snd • distinguishedElem Ω`. -/
theorem eq_basisElem_add_smul_distinguishedElem (p : SemidirectBernstein k V Ω) :
    p = basisElem Ω p.fst + p.snd • distinguishedElem Ω := by
  ext
  · simp
  · simp

/-- The underlying `k`-linear equivalence `SemidirectBernstein k V Ω ≃ₗ[k] V × k`. -/
def linearEquivProd (Ω : Module.End k V) : SemidirectBernstein k V Ω ≃ₗ[k] V × k where
  toFun p := (p.fst, p.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `linearEquivProd Ω` on `p`. -/
@[simp, grind =]
theorem linearEquivProd_apply (Ω : Module.End k V) (p : SemidirectBernstein k V Ω) :
    linearEquivProd Ω p = (p.fst, p.snd) := by
  rfl

/-- Evaluating `(linearEquivProd Ω).symm` on `(x, α)`. -/
@[simp, grind =]
theorem linearEquivProd_symm_apply (Ω : Module.End k V) (x : V) (α : k) :
    (linearEquivProd Ω).symm (x, α) = ⟨x, α⟩ := by
  rfl

/-- A basis `b` of `V` extends by the distinguished element `f = (0, 1)` to a basis of
`SemidirectBernstein k V Ω` indexed by `Option ι`. -/
noncomputable def basis {ι : Type*} (Ω : Module.End k V) (b : Module.Basis ι k V) :
    Module.Basis (Option ι) k (SemidirectBernstein k V Ω) :=
  ((b.prod (Module.Basis.singleton Unit k)).map (linearEquivProd Ω).symm).reindex
    { toFun := Sum.elim some (fun _ => none)
      invFun := fun o => o.elim (Sum.inr ()) Sum.inl
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun o => by cases o <;> rfl }

/-- The `none` basis vector of `SemidirectBernstein.basis Ω b` is `distinguishedElem Ω`. -/
@[simp]
theorem basis_none {ι : Type*} (Ω : Module.End k V) (b : Module.Basis ι k V) :
    basis Ω b none = distinguishedElem Ω := by
  rw [basis]
  simp [distinguishedElem_def]

/-- The `some i` basis vector of `SemidirectBernstein.basis Ω b` is `basisElem Ω (b i)`. -/
@[simp]
theorem basis_some {ι : Type*} (Ω : Module.End k V) (b : Module.Basis ι k V) (i : ι) :
    basis Ω b (some i) = basisElem Ω (b i) := by
  rw [basis]
  simp [basisElem_def]

end SemidirectBernstein

end SemidirectBernstein

section SemidirectBernsteinComm

variable {k V : Type*} [Field k] [NonUnitalNonAssocCommRing V] [Module k V]

/-- When `(V, ·)` is commutative, `SemidirectBernstein k V Ω` is a commutative non-associative
ring. -/
instance SemidirectBernstein.instNonUnitalNonAssocCommRing (Ω : Module.End k V) :
    NonUnitalNonAssocCommRing (SemidirectBernstein k V Ω) where
  __ := SemidirectBernstein.instNonUnitalNonAssocRing Ω
  mul_comm a b := by
    ext
    · simp only [SemidirectBernstein.fst_mul, mul_comm a.fst b.fst, add_comm (a.snd • Ω b.fst)]
    · exact mul_comm a.snd b.snd

end SemidirectBernsteinComm

/-! ### Section 4: Abelian (Zero) Algebra and Trivial Bernstein Algebras -/

section ZeroAlg

/-- The abelian (zero) algebra on a `k`-vector space `V`, equipped with identically zero
multiplication `x * y = 0`. -/
structure ZeroAlg (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  /-- The underlying vector in `V`. -/
  val : V

namespace ZeroAlg

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Two elements of `ZeroAlg k V` are equal if their underlying vectors in `V` are equal. -/
@[ext]
theorem ext {x y : ZeroAlg k V} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

/-- Reconstructing an element of `ZeroAlg k V` from its underlying vector. -/
@[simp, grind =]
theorem mk_val (x : ZeroAlg k V) : (⟨x.val⟩ : ZeroAlg k V) = x := by
  cases x
  rfl

/-- Additive commutative group structure on `ZeroAlg k V` inherited from `V`. -/
instance instAddCommGroup : AddCommGroup (ZeroAlg k V) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _
  nsmul_zero a := by ext; exact zero_nsmul _
  nsmul_succ n a := by ext; exact succ_nsmul _ _
  zsmul_zero' a := by ext; exact zero_zsmul _
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' n _

/-- The underlying vector of `0 : ZeroAlg k V` is `0`. -/
@[simp, grind =]
theorem val_zero : (0 : ZeroAlg k V).val = 0 := by
  rfl

/-- The underlying vector of a sum in `ZeroAlg k V`. -/
@[simp, grind =]
theorem val_add (x y : ZeroAlg k V) : (x + y).val = x.val + y.val := by
  rfl

/-- The underlying vector of a negation in `ZeroAlg k V`. -/
@[simp, grind =]
theorem val_neg (x : ZeroAlg k V) : (-x).val = -x.val := by
  rfl

/-- The underlying vector of a difference in `ZeroAlg k V`. -/
@[simp, grind =]
theorem val_sub (x y : ZeroAlg k V) : (x - y).val = x.val - y.val := by
  rfl

/-- `k`-module structure on `ZeroAlg k V` inherited from `V`. -/
instance instModule : Module k (ZeroAlg k V) where
  smul c x := ⟨c • x.val⟩
  one_smul x := by ext; exact one_smul k x.val
  mul_smul c d x := by ext; exact mul_smul c d x.val
  smul_zero c := by ext; exact smul_zero c
  smul_add c x y := by ext; exact smul_add c x.val y.val
  add_smul c d x := by ext; exact add_smul c d x.val
  zero_smul x := by ext; exact zero_smul k x.val

/-- The underlying vector of a scalar multiple in `ZeroAlg k V`. -/
@[simp, grind =]
theorem val_smul (c : k) (x : ZeroAlg k V) : (c • x).val = c • x.val := by
  rfl

/-- Zero multiplication on `ZeroAlg k V`. -/
instance instMul : Mul (ZeroAlg k V) where
  mul _ _ := 0

/-- Every product in `ZeroAlg k V` is `0`. -/
@[simp, grind =]
theorem mul_eq_zero (x y : ZeroAlg k V) : x * y = 0 := by
  rfl

/-- `ZeroAlg k V` is a commutative non-associative ring with zero multiplication. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (ZeroAlg k V) where
  __ := instAddCommGroup
  __ := instMul
  left_distrib _ _ _ := by simp
  right_distrib _ _ _ := by simp
  zero_mul _ := by simp
  mul_zero _ := by simp
  mul_comm _ _ := by simp

/-- Left scalar compatibility on `ZeroAlg k V`. -/
instance instIsScalarTower : IsScalarTower k (ZeroAlg k V) (ZeroAlg k V) where
  smul_assoc _ _ _ := by simp

/-- Right scalar compatibility on `ZeroAlg k V`. -/
instance instSMulCommClass : SMulCommClass k (ZeroAlg k V) (ZeroAlg k V) where
  smul_comm _ _ _ := by simp

end ZeroAlg

section ZeroAlgExplicit

variable (k V : Type*) [Field k] [AddCommGroup V] [Module k V]

/-- The canonical `k`-linear equivalence between `ZeroAlg k V` and `V`. -/
def ZeroAlg.linearEquiv : ZeroAlg k V ≃ₗ[k] V where
  toFun x := x.val
  invFun v := ⟨v⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The zero algebra `ZeroAlg k V` is a 4-algebra. -/
theorem ZeroAlg.isFourAlgebra : IsFourAlgebra (ZeroAlg k V) := by
  rw [isFourAlgebra_iff]
  intro x
  simp

end ZeroAlgExplicit

namespace ZeroAlg

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Evaluating `ZeroAlg.linearEquiv k V` returns the underlying vector. -/
@[simp, grind =]
theorem linearEquiv_apply (x : ZeroAlg k V) : linearEquiv k V x = x.val := by
  rfl

/-- Evaluating `(ZeroAlg.linearEquiv k V).symm` wraps a vector in `ZeroAlg k V`. -/
@[simp, grind =]
theorem linearEquiv_symm_apply (v : V) : (linearEquiv k V).symm v = ⟨v⟩ := by
  rfl

end ZeroAlg

/-- On the zero algebra `ZeroAlg k V`, the Bernstein operators are precisely the idempotent
endomorphisms. -/
theorem bernsteinOperators_zeroAlg (k V : Type*) [Field k] [AddCommGroup V] [Module k V] :
    bernsteinOperators k (ZeroAlg k V) = {Ω : Module.End k (ZeroAlg k V) | Ω * Ω = Ω} := by
  ext Ω
  rw [mem_bernsteinOperators, isBernsteinOperator_iff]
  simp

/-- On the zero algebra `ZeroAlg k V`, the normal Bernstein operators are precisely the
idempotent endomorphisms. -/
theorem normalBernsteinOperators_zeroAlg (k V : Type*) [Field k] [AddCommGroup V] [Module k V] :
    normalBernsteinOperators k (ZeroAlg k V) = {Ω : Module.End k (ZeroAlg k V) | Ω * Ω = Ω} := by
  ext Ω
  rw [mem_normalBernsteinOperators, isNormalBernsteinOperator_iff]
  simp

/-- The *trivial Bernstein algebra* `B_0(V, Ω) = V ⋊_{(0, Ω)} k` associated to an endomorphism
`Ω` of `ZeroAlg k V`. -/
abbrev TrivialBernstein (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    (Ω : Module.End k (ZeroAlg k V)) :=
  SemidirectBernstein k (ZeroAlg k V) Ω

/-- The *constant Bernstein algebra* `B_0(V, 0)`. -/
abbrev ConstantBernstein (k V : Type*) [Field k] [AddCommGroup V] [Module k V] :=
  TrivialBernstein k V 0

/-- The *unit Bernstein algebra* `B_0(V, id)`. -/
abbrev UnitBernstein (k V : Type*) [Field k] [AddCommGroup V] [Module k V] :=
  TrivialBernstein k V LinearMap.id

end ZeroAlg

end Papers.arxiv_2203_13627
