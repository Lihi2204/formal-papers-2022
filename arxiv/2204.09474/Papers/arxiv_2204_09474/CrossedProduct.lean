module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Militaru, "Crossed products of
   4-algebras. Applications", arXiv:2204.09474, https://arxiv.org/abs/2204.09474, DOI:
   https://doi.org/10.1016/j.jalgebra.2022.10.002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.FourAlgebra.Basic
public import PaperLib.Algebra.NonAssociative.FourAlgebra.IdealQuotient
public import PaperLib.Algebra.NonAssociative.FourAlgebra.Module

import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Crossed Products of $4$-Algebras, Specializations, and Extensions

Section 2a of G. Militaru, *Crossed products of $4$-algebras. Applications*
(`main.tex`, lines 266–506, excluding `\exlabel{unumic}`).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `CrossedProduct`, `CrossedProduct.inl`, `CrossedProduct.sndHom`, `crossedProduct_exact_seq`
- `IsCrossedTriple`, `crossedSystems`, `IsCrossedTriple.isFourAlgebra_crossedProduct`,
  `isFourAlgebra_crossedProduct_iff`, `crossedProduct_isFourAlgebra_iff`,
  `exists_nontrivial_isCrossedTriple_rat`, `not_isCrossedTriple_witness_rat`
- `semidirectProduct_isCrossedTriple_iff`, `trivialExt_isCrossedTriple_iff`,
  `trivialExtEquivCrossedProduct`, `twistedProduct_isCrossedTriple_iff`,
  `twistedProduct_basis_mul_fst`, `twistedProduct_basis_mul_snd`,
  `abelianKernel_isCrossedTriple_iff`, `trivialAction_isCrossedTriple_iff`
- `actOfSection`, `fOfSection`, `mulKer`, `sectionEquiv`, `sectionEquiv_inl`,
  `sndHom_comp_sectionEquiv`, `isCrossedTriple_ofSection`, `surjection_crossedProduct_isomorphism`,
  `twistedProduct_decomposition`, `splitEpimorphism_iff_semidirectProduct`

## Source correspondence

`\delabel{cdat}`, `\eqlabel{hoproduct2}`, `\eqlabel{extenho1}`, `\prlabel{crossprod}`,
`\exlabel{abelian}` (1)–(4) (with the corrected basis rule `eᵢ ∘ eⱼ = eᵢ ·_V eⱼ` in
`twistedProduct_basis_mul_fst` for the misprinted `eⱼ ·_V eⱼ` at line 363), `\prlabel{hocechiv}`,
`\colabel{imptwisted}`, and `\colabel{splialg}`.
-/

public section

namespace Papers.arxiv_2204_09474

open FourAlgebra

/-! ### 1. Crossed data, crossed product `V # A`, and exact sequence -/

/-- The crossed product algebra `V # A` on `V × A` associated to bilinear crossed data
`(act, f, mulV)`, with `(x, a) * (y, b) = (mulV x y + act a y + act b x + f a b, a * b)`. -/
@[ext]
structure CrossedProduct {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [AddCommMonoid V] [Module R V] [SMulCommClass R R V]
    (_act : A →ₗ[R] V →ₗ[R] V) (_f : A →ₗ[R] A →ₗ[R] V) (_mulV : V →ₗ[R] V →ₗ[R] V) where
  /-- Kernel component in `V`. -/
  fst : V
  /-- Base algebra component in `A`. -/
  snd : A

namespace CrossedProduct

section AddCommMonoid
variable {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommMonoid V] [Module R V] [SMulCommClass R R V]
variable {act : A →ₗ[R] V →ₗ[R] V} {f : A →ₗ[R] A →ₗ[R] V} {mulV : V →ₗ[R] V →ₗ[R] V}

/-- Zero element `(0, 0)` of `CrossedProduct act f mulV`. -/
instance instZero : Zero (CrossedProduct act f mulV) := ⟨⟨0, 0⟩⟩
/-- Inhabited instance for `CrossedProduct act f mulV`. -/
instance instInhabited : Inhabited (CrossedProduct act f mulV) := ⟨0⟩
/-- Componentwise addition on `CrossedProduct act f mulV`. -/
instance instAdd : Add (CrossedProduct act f mulV) := ⟨fun u v ↦ ⟨u.fst + v.fst, u.snd + v.snd⟩⟩
/-- Componentwise `R`-scalar multiplication on `CrossedProduct act f mulV`. -/
instance instSMul : SMul R (CrossedProduct act f mulV) := ⟨fun r u ↦ ⟨r • u.fst, r • u.snd⟩⟩
/-- Crossed product multiplication on `CrossedProduct act f mulV`. -/
instance instMul : Mul (CrossedProduct act f mulV) :=
  ⟨fun u v ↦ ⟨mulV u.fst v.fst + act u.snd v.fst + act v.snd u.fst + f u.snd v.snd,
    u.snd * v.snd⟩⟩

section Coords
variable (u v : CrossedProduct act f mulV)
@[simp, grind =] theorem zero_fst : (0 : CrossedProduct act f mulV).fst = 0 := by rfl
@[simp, grind =] theorem zero_snd : (0 : CrossedProduct act f mulV).snd = 0 := by rfl
@[simp, grind =] theorem add_fst : (u + v).fst = u.fst + v.fst := by rfl
@[simp, grind =] theorem add_snd : (u + v).snd = u.snd + v.snd := by rfl
@[simp, grind =] theorem smul_fst (r : R) : (r • u).fst = r • u.fst := by rfl
@[simp, grind =] theorem smul_snd (r : R) : (r • u).snd = r • u.snd := by rfl
@[simp, grind =] theorem mul_fst :
    (u * v).fst = mulV u.fst v.fst + act u.snd v.fst + act v.snd u.fst + f u.snd v.snd := by rfl
@[simp, grind =] theorem mul_snd : (u * v).snd = u.snd * v.snd := by rfl
end Coords

/-- Additive commutative monoid structure on `CrossedProduct act f mulV`. -/
instance instAddCommMonoid : AddCommMonoid (CrossedProduct act f mulV) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n u := ⟨n • u.fst, n • u.snd⟩
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ n
  add_comm _ _ := by ext <;> exact add_comm _ _

@[simp] theorem nsmul_fst (n : ℕ) (u : CrossedProduct act f mulV) : (n • u).fst = n • u.fst := by
  rfl
@[simp] theorem nsmul_snd (n : ℕ) (u : CrossedProduct act f mulV) : (n • u).snd = n • u.snd := by
  rfl

/-- `R`-module structure on `CrossedProduct act f mulV`. -/
instance instModule : Module R (CrossedProduct act f mulV) where
  one_smul _ := by ext <;> exact one_smul R _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul R _

/-- `NonUnitalNonAssocSemiring` structure on `CrossedProduct act f mulV`. -/
instance instNonUnitalNonAssocSemiring : NonUnitalNonAssocSemiring (CrossedProduct act f mulV) :=
  { instAddCommMonoid with
    mul := (· * ·)
    left_distrib := fun u v w ↦ by
      ext <;> [simp only [mul_fst, add_fst, add_snd, map_add, LinearMap.add_apply, add_assoc,
        add_left_comm, add_comm]; exact mul_add u.snd v.snd w.snd]
    right_distrib := fun u v w ↦ by
      ext <;> [simp only [mul_fst, add_fst, add_snd, map_add, LinearMap.add_apply, add_assoc,
        add_left_comm, add_comm]; exact add_mul u.snd v.snd w.snd]
    zero_mul := fun _ ↦ by ext <;> simp
    mul_zero := fun _ ↦ by ext <;> simp }

/-- Left `R`-scalar compatibility on `CrossedProduct act f mulV`. -/
instance instIsScalarTower [IsScalarTower R A A] :
    IsScalarTower R (CrossedProduct act f mulV) (CrossedProduct act f mulV) :=
  ⟨fun r u v ↦ by
    change (r • u) * v = r • (u * v)
    ext <;> [simp only [mul_fst, smul_fst, smul_snd, map_smul, LinearMap.smul_apply, smul_add];
      exact smul_mul_assoc r u.snd v.snd]⟩

/-- Right `R`-scalar compatibility on `CrossedProduct act f mulV`. -/
instance instSMulCommClass [SMulCommClass R A A] :
    SMulCommClass R (CrossedProduct act f mulV) (CrossedProduct act f mulV) :=
  ⟨fun r u v ↦ by
    change r • (u * v) = u * (r • v)
    ext <;> [simp only [mul_fst, smul_fst, smul_snd, map_smul, LinearMap.smul_apply, smul_add];
      exact (mul_smul_comm r u.snd v.snd).symm]⟩

/-- `CrossedProduct act f mulV` is nontrivial whenever `V` is nontrivial. -/
instance instNontrivialLeft [Nontrivial V] : Nontrivial (CrossedProduct act f mulV) :=
  ⟨let ⟨x, y, h⟩ := exists_pair_ne V; ⟨⟨x, 0⟩, ⟨y, 0⟩, fun heq ↦ h (congrArg fst heq)⟩⟩

/-- `CrossedProduct act f mulV` is nontrivial whenever `A` is nontrivial. -/
instance instNontrivialRight [Nontrivial A] : Nontrivial (CrossedProduct act f mulV) :=
  ⟨let ⟨a, b, h⟩ := exists_pair_ne A; ⟨⟨0, a⟩, ⟨0, b⟩, fun heq ↦ h (congrArg snd heq)⟩⟩

/-- Canonical projection `CrossedProduct act f mulV →ₙₐ[R] A` onto the second coordinate. -/
def sndHom : CrossedProduct act f mulV →ₙₐ[R] A where
  toFun u := u.snd; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem sndHom_apply (u : CrossedProduct act f mulV) : sndHom u = u.snd := by rfl

/-- `CrossedProduct.sndHom` is surjective. -/
theorem sndHom_surjective : Function.Surjective (sndHom (act := act) (f := f) (mulV := mulV)) :=
  fun a ↦ ⟨⟨0, a⟩, rfl⟩

end AddCommMonoid

section ExactSeqBilin
variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommGroup V] [Module R V]
variable {act : A →ₗ[R] V →ₗ[R] V} {f : A →ₗ[R] A →ₗ[R] V} {mulV : V →ₗ[R] V →ₗ[R] V}

/-- Canonical inclusion `LinearMap.BilinAlg mulV →ₙₐ[R] CrossedProduct act f mulV`,
`x ↦ (x.val, 0)`. -/
def inl : LinearMap.BilinAlg mulV →ₙₐ[R] CrossedProduct act f mulV where
  toFun x := ⟨x.val, 0⟩
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp, grind =] theorem inl_fst (x : LinearMap.BilinAlg mulV) :
    (inl (act := act) (f := f) x).fst = x.val := by rfl
@[simp, grind =] theorem inl_snd (x : LinearMap.BilinAlg mulV) :
    (inl (act := act) (f := f) x).snd = 0 := by rfl

/-- Multiplication of embedded kernel elements agrees with `LinearMap.BilinAlg mulV`. -/
theorem inl_mul_inl (x y : LinearMap.BilinAlg mulV) :
    inl (act := act) (f := f) x * inl y = inl (x * y) :=
  (map_mul (inl (act := act) (f := f)) x y).symm

/-- `CrossedProduct.inl` is injective. -/
theorem inl_injective : Function.Injective (inl (act := act) (f := f) (mulV := mulV)) :=
  fun _ _ h ↦ LinearMap.BilinAlg.ext (congrArg fst h)

/-- `sndHom ∘ inl = 0`. -/
@[simp] theorem sndHom_comp_inl :
    (sndHom (act := act) (f := f) (mulV := mulV)).comp inl = 0 := by ext x; simp

/-- The linear kernel of `sndHom` coincides with the range of `inl`. -/
theorem ker_sndHom :
    LinearMap.ker (sndHom (act := act) (f := f) (mulV := mulV) :
      CrossedProduct act f mulV →ₗ[R] A) =
      LinearMap.range (inl (act := act) (f := f) (mulV := mulV) :
        LinearMap.BilinAlg mulV →ₗ[R] CrossedProduct act f mulV) := by
  ext u
  refine ⟨fun hu ↦ ⟨⟨u.fst⟩, ?_⟩, fun ⟨_, hx⟩ ↦ by rw [← hx]; simp⟩
  ext <;> [simp; exact hu.symm]

/-- Exactness of `0 → LinearMap.BilinAlg mulV →[inl] CrossedProduct act f mulV →[sndHom] A → 0`.
-/
theorem exact_seq : Function.Exact (inl (act := act) (f := f) (mulV := mulV)) sndHom := by
  intro u
  refine ⟨fun h ↦ ⟨⟨u.fst⟩, ?_⟩, fun ⟨_, hx⟩ ↦ by rw [← hx]; simp⟩
  ext <;> [simp; exact h.symm]

end ExactSeqBilin

section AddCommGroup
variable {R A V : Type*} [Semiring R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V] [SMulCommClass R R V]
variable {act : A →ₗ[R] V →ₗ[R] V} {f : A →ₗ[R] A →ₗ[R] V} {mulV : V →ₗ[R] V →ₗ[R] V}

/-- Componentwise negation on `CrossedProduct act f mulV`. -/
instance instNeg : Neg (CrossedProduct act f mulV) := ⟨fun u ↦ ⟨-u.fst, -u.snd⟩⟩
/-- Componentwise subtraction on `CrossedProduct act f mulV`. -/
instance instSub : Sub (CrossedProduct act f mulV) := ⟨fun u v ↦ ⟨u.fst - v.fst, u.snd - v.snd⟩⟩

section GroupCoords
variable (u v : CrossedProduct act f mulV)
@[simp, grind =] theorem neg_fst : (-u).fst = -u.fst := by rfl
@[simp, grind =] theorem neg_snd : (-u).snd = -u.snd := by rfl
@[simp, grind =] theorem sub_fst : (u - v).fst = u.fst - v.fst := by rfl
@[simp, grind =] theorem sub_snd : (u - v).snd = u.snd - v.snd := by rfl
end GroupCoords

/-- Additive commutative group structure on `CrossedProduct act f mulV`. -/
instance instAddCommGroup : AddCommGroup (CrossedProduct act f mulV) :=
  { instAddCommMonoid (act := act) (f := f) (mulV := mulV) with
    neg := Neg.neg, sub := Sub.sub, sub_eq_add_neg := fun _ _ ↦ by ext <;> exact sub_eq_add_neg _ _
    zsmul := fun z u ↦ ⟨z • u.fst, z • u.snd⟩
    zsmul_zero' := fun _ ↦ by ext <;> exact zero_zsmul _
    zsmul_succ' := fun n u ↦ by
      ext <;> [change ((n : ℤ) + 1) • u.fst = (n : ℤ) • u.fst + u.fst;
        change ((n : ℤ) + 1) • u.snd = (n : ℤ) • u.snd + u.snd] <;> rw [add_zsmul, one_zsmul]
    zsmul_neg' := fun n u ↦ by
      ext <;> [change Int.negSucc n • u.fst = -(((n : ℤ) + 1) • u.fst);
        change Int.negSucc n • u.snd = -(((n : ℤ) + 1) • u.snd)] <;>
        rw [negSucc_zsmul, ← natCast_zsmul, Nat.cast_add, Nat.cast_one]
    neg_add_cancel := fun _ ↦ by ext <;> exact neg_add_cancel _ }

@[simp] theorem zsmul_fst (z : ℤ) (u : CrossedProduct act f mulV) : (z • u).fst = z • u.fst := by
  rfl
@[simp] theorem zsmul_snd (z : ℤ) (u : CrossedProduct act f mulV) : (z • u).snd = z • u.snd := by
  rfl

/-- `NonUnitalNonAssocRing` structure on `CrossedProduct act f mulV`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (CrossedProduct act f mulV) :=
  { instAddCommGroup (act := act) (f := f) (mulV := mulV),
    instNonUnitalNonAssocSemiring (act := act) (f := f) (mulV := mulV) with }

end AddCommGroup

end CrossedProduct

/-- Canonical short exact sequence
`0 → LinearMap.BilinAlg mulV → CrossedProduct act f mulV → A → 0`. -/
theorem crossedProduct_exact_seq {R A V : Type*} [CommRing R] [NonUnitalNonAssocSemiring A]
    [Module R A] [AddCommGroup V] [Module R V]
    (act : A →ₗ[R] V →ₗ[R] V) (f : A →ₗ[R] A →ₗ[R] V) (mulV : V →ₗ[R] V →ₗ[R] V) :
    Function.Injective (CrossedProduct.inl (act := act) (f := f) (mulV := mulV)) ∧
      Function.Surjective (CrossedProduct.sndHom (act := act) (f := f) (mulV := mulV)) ∧
      (CrossedProduct.sndHom (act := act) (f := f) (mulV := mulV)).comp CrossedProduct.inl = 0 ∧
      LinearMap.ker (CrossedProduct.sndHom (act := act) (f := f) (mulV := mulV) :
        CrossedProduct act f mulV →ₗ[R] A) =
        LinearMap.range (CrossedProduct.inl (act := act) (f := f) (mulV := mulV) :
          LinearMap.BilinAlg mulV →ₗ[R] CrossedProduct act f mulV) ∧
      Function.Exact (CrossedProduct.inl (act := act) (f := f) (mulV := mulV))
        CrossedProduct.sndHom :=
  ⟨CrossedProduct.inl_injective, CrossedProduct.sndHom_surjective, CrossedProduct.sndHom_comp_inl,
   CrossedProduct.ker_sndHom, CrossedProduct.exact_seq⟩

/-! ### 2. Characterization `(CS1)`–`(CS3)` of crossed systems -/

section Definitions
variable {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommMonoid V] [Module R V] [SMulCommClass R R V]

/-- Compatibility conditions `(CS1)`–`(CS3)` for bilinear crossed data `(act, f, mulV)`. -/
def IsCrossedTriple (act : A →ₗ[R] V →ₗ[R] V) (f : A →ₗ[R] A →ₗ[R] V)
    (mulV : V →ₗ[R] V →ₗ[R] V) : Prop :=
  (IsFourAlgMul mulV ∧ ∀ a b : A, f a b = f b a) ∧
    (∀ a : A, f (a * a) (a * a) + mulV (f a a) (f a a) + (2 : R) • act (a * a) (f a a) = 0) ∧
    (∀ (a : A) (x : V), act (a * a) (mulV x x) + mulV (mulV x x) (f a a) +
      (2 : R) • mulV (mulV x x) (act a x) + (2 : R) • mulV (act a x) (act a x) +
      (2 : R) • mulV (act a x) (f a a) + (2 : R) • act (a * a) (act a x) = 0)

/-- Definitional unfolding of `IsCrossedTriple`. -/
theorem isCrossedTriple_def (act : A →ₗ[R] V →ₗ[R] V) (f : A →ₗ[R] A →ₗ[R] V)
    (mulV : V →ₗ[R] V →ₗ[R] V) : IsCrossedTriple act f mulV =
      ((IsFourAlgMul mulV ∧ ∀ a b : A, f a b = f b a) ∧
        (∀ a : A, f (a * a) (a * a) + mulV (f a a) (f a a) + (2 : R) • act (a * a) (f a a) = 0) ∧
        (∀ (a : A) (x : V), act (a * a) (mulV x x) + mulV (mulV x x) (f a a) +
          (2 : R) • mulV (mulV x x) (act a x) + (2 : R) • mulV (act a x) (act a x) +
          (2 : R) • mulV (act a x) (f a a) + (2 : R) • act (a * a) (act a x) = 0)) := by rfl

@[simp, grind =] theorem isCrossedTriple_iff (act : A →ₗ[R] V →ₗ[R] V)
    (f : A →ₗ[R] A →ₗ[R] V) (mulV : V →ₗ[R] V →ₗ[R] V) : IsCrossedTriple act f mulV ↔
      (IsFourAlgMul mulV ∧ ∀ a b : A, f a b = f b a) ∧
        (∀ a : A, f (a * a) (a * a) + mulV (f a a) (f a a) + (2 : R) • act (a * a) (f a a) = 0) ∧
        (∀ (a : A) (x : V), act (a * a) (mulV x x) + mulV (mulV x x) (f a a) +
          (2 : R) • mulV (mulV x x) (act a x) + (2 : R) • mulV (act a x) (act a x) +
          (2 : R) • mulV (act a x) (f a a) + (2 : R) • act (a * a) (act a x) = 0) := Iff.rfl

private theorem sq_sq_crossedProduct_fst {act : A →ₗ[R] V →ₗ[R] V} {f : A →ₗ[R] A →ₗ[R] V}
    {mulV : V →ₗ[R] V →ₗ[R] V} (hmul : ∀ x y : V, mulV x y = mulV y x)
    (u : CrossedProduct act f mulV) :
    ((u * u) * (u * u)).fst =
      mulV (mulV u.fst u.fst) (mulV u.fst u.fst) +
        (f (u.snd * u.snd) (u.snd * u.snd) + mulV (f u.snd u.snd) (f u.snd u.snd) +
          (2 : R) • act (u.snd * u.snd) (f u.snd u.snd)) +
        (2 : R) • (act (u.snd * u.snd) (mulV u.fst u.fst) +
          mulV (mulV u.fst u.fst) (f u.snd u.snd) +
          (2 : R) • mulV (mulV u.fst u.fst) (act u.snd u.fst) +
          (2 : R) • mulV (act u.snd u.fst) (act u.snd u.fst) +
          (2 : R) • mulV (act u.snd u.fst) (f u.snd u.snd) +
          (2 : R) • act (u.snd * u.snd) (act u.snd u.fst)) := by
  set x := u.fst; set a := u.snd
  set X := mulV x x; set Y := act a x; set Z := f a a
  have hsq : u * u = ⟨X + (2 : R) • Y + Z, a * a⟩ := by
    ext <;> [simp only [CrossedProduct.mul_fst, X, Y, Z, x, a, add_assoc, ← two_smul R Y]; rfl]
  rw [hsq, CrossedProduct.mul_fst]
  simp only [map_add, LinearMap.add_apply, hmul Y X, hmul Z X, hmul Z Y, smul_add, two_smul,
    add_assoc]
  ac_rfl

/-- Forward direction: any crossed system `(act, f, mulV)` over a `4`-algebra `A` equips
`CrossedProduct act f mulV` with a `4`-algebra structure (without inverting `2`). -/
theorem IsCrossedTriple.isFourAlgebra_crossedProduct [IsFourAlgebra A]
    {act : A →ₗ[R] V →ₗ[R] V} {f : A →ₗ[R] A →ₗ[R] V} {mulV : V →ₗ[R] V →ₗ[R] V}
    (h : IsCrossedTriple act f mulV) : IsFourAlgebra (CrossedProduct act f mulV) := by
  obtain ⟨⟨hV, hf⟩, hCS2, hCS3⟩ := (isCrossedTriple_iff act f mulV).mp h
  obtain ⟨hVcomm, hVsq⟩ := (isFourAlgMul_iff mulV).mp hV
  refine IsFourAlgebra.of_comm_sq_sq_zero (fun u v ↦ ?_) (fun u ↦ ?_)
  · ext
    · simp only [CrossedProduct.mul_fst, hVcomm u.fst v.fst, hf u.snd v.snd, add_left_comm,
        add_comm]
    · exact IsFourAlgebra.mul_comm u.snd v.snd
  · ext
    · rw [sq_sq_crossedProduct_fst hVcomm u, hVsq u.fst, hCS2 u.snd, hCS3 u.snd u.fst,
        smul_zero, add_zero, add_zero]; simp
    · exact IsFourAlgebra.sq_sq_zero u.snd

end Definitions

/-- The set `CS(A, V)` of all crossed systems `(act, f, mulV)` of `A` by `V`. -/
def crossedSystems (R A V : Type*) [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [AddCommMonoid V] [Module R V] [SMulCommClass R R V] :
    Set ((A →ₗ[R] V →ₗ[R] V) × (A →ₗ[R] A →ₗ[R] V) × (V →ₗ[R] V →ₗ[R] V)) :=
  {c | IsCrossedTriple c.1 c.2.1 c.2.2}
/-- Definitional unfolding of `crossedSystems`. -/
theorem crossedSystems_def (R A V : Type*) [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [AddCommMonoid V] [Module R V] [SMulCommClass R R V] :
    crossedSystems R A V = {c | IsCrossedTriple c.1 c.2.1 c.2.2} := by rfl
@[simp, grind =] theorem mem_crossedSystems_iff (R A V : Type*) [Semiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [AddCommMonoid V] [Module R V] [SMulCommClass R R V]
    (c : (A →ₗ[R] V →ₗ[R] V) × (A →ₗ[R] A →ₗ[R] V) × (V →ₗ[R] V →ₗ[R] V)) :
    c ∈ crossedSystems R A V ↔ IsCrossedTriple c.1 c.2.1 c.2.2 := Iff.rfl

private theorem cancel_two_smul {R V : Type*} [Semiring R] [Invertible (2 : R)] [AddCommMonoid V]
    [Module R V] {x : V} (hx : (2 : R) • x = 0) : x = 0 := by
  rw [← one_smul R x, ← invOf_mul_self (2 : R), mul_smul, hx, smul_zero]

section Characterization
variable {R A V : Type*} [Semiring R] [Invertible (2 : R)] [NonUnitalNonAssocSemiring A]
  [Module R A] [IsFourAlgebra A] [AddCommMonoid V] [Module R V] [SMulCommClass R R V]

/-- Characterization of crossed systems: over a `4`-algebra `A` with `2` invertible,
`CrossedProduct act f mulV` is a `4`-algebra iff `IsCrossedTriple act f mulV`. -/
theorem isFourAlgebra_crossedProduct_iff (act : A →ₗ[R] V →ₗ[R] V) (f : A →ₗ[R] A →ₗ[R] V)
    (mulV : V →ₗ[R] V →ₗ[R] V) :
    IsFourAlgebra (CrossedProduct act f mulV) ↔ IsCrossedTriple act f mulV := by
  refine ⟨fun hCP ↦ ?_, fun h ↦ h.isFourAlgebra_crossedProduct⟩
  have hmul : ∀ x y : V, mulV x y = mulV y x := fun x y ↦ by
    simpa using congrArg CrossedProduct.fst (hCP.mul_comm ⟨x, 0⟩ ⟨y, 0⟩)
  have hfsymm : ∀ a b : A, f a b = f b a := fun a b ↦ by
    simpa using congrArg CrossedProduct.fst (hCP.mul_comm ⟨0, a⟩ ⟨0, b⟩)
  have hsq : ∀ (a : A) (x : V),
      ((⟨x, a⟩ * ⟨x, a⟩ : CrossedProduct act f mulV) * (⟨x, a⟩ * ⟨x, a⟩)).fst = 0 :=
    fun a x ↦ congrArg CrossedProduct.fst (hCP.sq_sq_zero ⟨x, a⟩)
  have hV4 : ∀ x : V, mulV (mulV x x) (mulV x x) = 0 := fun x ↦ by
    have h0 := hsq 0 x; rw [sq_sq_crossedProduct_fst hmul ⟨x, 0⟩] at h0; simpa using h0
  have hCS2 : ∀ a : A,
      f (a * a) (a * a) + mulV (f a a) (f a a) + (2 : R) • act (a * a) (f a a) = 0 := fun a ↦ by
    have h0 := hsq a 0; rw [sq_sq_crossedProduct_fst hmul ⟨0, a⟩] at h0; simpa using h0
  have hCS3 : ∀ (a : A) (x : V), act (a * a) (mulV x x) + mulV (mulV x x) (f a a) +
      (2 : R) • mulV (mulV x x) (act a x) + (2 : R) • mulV (act a x) (act a x) +
      (2 : R) • mulV (act a x) (f a a) + (2 : R) • act (a * a) (act a x) = 0 := fun a x ↦ by
    have hax := hsq a x
    rw [sq_sq_crossedProduct_fst hmul ⟨x, a⟩, hV4 x, hCS2 a, zero_add, zero_add] at hax
    exact cancel_two_smul hax
  exact ⟨⟨(isFourAlgMul_iff mulV).mpr ⟨hmul, hV4⟩, hfsymm⟩, hCS2, hCS3⟩

/-- Expanded `(CS1)`–`(CS3)` characterization of when `CrossedProduct act f mulV` is a
`4`-algebra. -/
theorem crossedProduct_isFourAlgebra_iff (act : A →ₗ[R] V →ₗ[R] V) (f : A →ₗ[R] A →ₗ[R] V)
    (mulV : V →ₗ[R] V →ₗ[R] V) :
    IsFourAlgebra (CrossedProduct act f mulV) ↔
      IsFourAlgMul mulV ∧ (∀ a b : A, f a b = f b a) ∧
        (∀ a : A, f (a * a) (a * a) + mulV (f a a) (f a a) + (2 : R) • act (a * a) (f a a) = 0) ∧
        (∀ (a : A) (x : V), act (a * a) (mulV x x) + mulV (mulV x x) (f a a) +
          (2 : R) • mulV (mulV x x) (act a x) + (2 : R) • mulV (act a x) (act a x) +
          (2 : R) • mulV (act a x) (f a a) + (2 : R) • act (a * a) (act a x) = 0) := by
  rw [isFourAlgebra_crossedProduct_iff, isCrossedTriple_iff, and_assoc]

end Characterization

/-- Positive non-vacuity witness over `ℚ`: a crossed system `(act, f, mulV)` on
`LinearMap.BilinAlg metabelianTwoDimMul` and `Fin 2 → ℚ` with `act ≠ 0`, `f ≠ 0`, and
`mulV ≠ 0`. -/
theorem exists_nontrivial_isCrossedTriple_rat :
    ∃ (act : LinearMap.BilinAlg metabelianTwoDimMul →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ))
      (f : LinearMap.BilinAlg metabelianTwoDimMul →ₗ[ℚ]
        LinearMap.BilinAlg metabelianTwoDimMul →ₗ[ℚ] (Fin 2 → ℚ))
      (mulV : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)),
      act ≠ 0 ∧ f ≠ 0 ∧ mulV ≠ 0 ∧ IsCrossedTriple act f mulV := by
  let toVec := (LinearMap.ofBilinAlg metabelianTwoDimMul).toLinearMap
  let act := metabelianTwoDimMul.comp toVec
  let f : LinearMap.BilinAlg metabelianTwoDimMul →ₗ[ℚ]
      LinearMap.BilinAlg metabelianTwoDimMul →ₗ[ℚ] (Fin 2 → ℚ) :=
    (act.flip.comp toVec).flip
  have hmul : IsFourAlgMul metabelianTwoDimMul :=
    (isFourAlgebra_bilinAlg_iff metabelianTwoDimMul).mp isFourAlgebra_metabelianTwoDim
  have hact_sq : ∀ (a : LinearMap.BilinAlg metabelianTwoDimMul) (y : Fin 2 → ℚ),
      act (a * a) y = 0 :=
    fun a y ↦ by ext i; fin_cases i <;> simp [act, toVec]
  have hf_sq : ∀ a : LinearMap.BilinAlg metabelianTwoDimMul, f (a * a) (a * a) = 0 := fun a ↦ by
    ext i; fin_cases i <;> simp [f, act, toVec]
  refine ⟨act, f, metabelianTwoDimMul,
    fun h ↦ by simpa [act, toVec] using congrFun (congrArg (· ⟨![1, 0]⟩ ![1, 0]) h) 1,
    fun h ↦ by simpa [f, act, toVec] using congrFun (congrArg (· ⟨![1, 0]⟩ ⟨![1, 0]⟩) h) 1,
    fun h ↦ by simpa using congrFun (congrArg (· ![1, 0] ![1, 0]) h) 1,
    ⟨⟨hmul, fun a b ↦ by ext i; fin_cases i <;> simp [f, act, toVec]; ring⟩,
      fun a ↦ by rw [hf_sq, hact_sq]; ext i; fin_cases i <;> simp [f, act, toVec],
      fun a x ↦ by rw [hact_sq, hact_sq]; ext i; fin_cases i <;> simp [f, act, toVec]⟩⟩

/-- Negative non-crossed witness over `ℚ`: `(act, 0, 0)` on
`LinearMap.BilinAlg metabelianTwoDimMul` and `ℚ` satisfies `(CS1)` and `(CS2)` yet violates
`(CS3)`. -/
theorem not_isCrossedTriple_witness_rat :
    ∃ (act : LinearMap.BilinAlg metabelianTwoDimMul →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ),
      ¬ IsCrossedTriple act 0 0 := by
  let φ : LinearMap.BilinAlg metabelianTwoDimMul →ₗ[ℚ] ℚ :=
    { toFun := fun a ↦ a.val 0 + a.val 1
      map_add' := fun a b ↦ by simp; ring, map_smul' := fun r a ↦ by simp; ring }
  refine ⟨(LinearMap.mul ℚ ℚ).comp φ, fun h ↦ ?_⟩
  have hCS3 := ((isCrossedTriple_iff _ 0 0).mp h).2.2 ⟨![1, 0]⟩ 1
  simp [φ, LinearMap.BilinAlg.mul_val, metabelianTwoDimMul_apply] at hCS3

/-! ### 3. Classical specializations of crossed systems -/

section Specializations
variable {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommMonoid V] [Module R V] [SMulCommClass R R V]

private theorem isFourAlgMul_zero : IsFourAlgMul (0 : V →ₗ[R] V →ₗ[R] V) :=
  (isFourAlgMul_iff (0 : V →ₗ[R] V →ₗ[R] V)).mpr ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- Semidirect product specialization (`f = 0`). -/
theorem semidirectProduct_isCrossedTriple_iff (act : A →ₗ[R] V →ₗ[R] V)
    (mulV : V →ₗ[R] V →ₗ[R] V) :
    IsCrossedTriple act 0 mulV ↔
      IsFourAlgMul mulV ∧ ∀ (a : A) (x : V),
        act (a * a) (mulV x x) + (2 : R) • mulV (mulV x x) (act a x) +
          (2 : R) • mulV (act a x) (act a x) + (2 : R) • act (a * a) (act a x) = 0 := by
  rw [isCrossedTriple_iff]
  simp only [LinearMap.zero_apply, forall_const, true_and, and_true, map_zero, add_zero, smul_zero]

/-- Trivial extension specialization (`f = 0`, `mulV = 0`) when `2` is invertible. -/
theorem trivialExt_isCrossedTriple_iff [Invertible (2 : R)] (act : A →ₗ[R] V →ₗ[R] V) :
    IsCrossedTriple act 0 0 ↔ IsModule act := by
  rw [semidirectProduct_isCrossedTriple_iff, isModule_iff]
  simp only [isFourAlgMul_zero, true_and, LinearMap.zero_apply, map_zero, smul_zero, add_zero,
    zero_add]
  exact ⟨fun h a x ↦ cancel_two_smul (h a x), fun h a x ↦ by rw [h a x, smul_zero]⟩

/-- Canonical non-unital `R`-algebra isomorphism identifying Eilenberg's trivial extension
`TrivialExt act` with `CrossedProduct act 0 0`. -/
def trivialExtEquivCrossedProduct (act : A →ₗ[R] V →ₗ[R] V) :
    TrivialExt act ≃ₙₐ[R] CrossedProduct act 0 0 where
  toFun u := ⟨u.fst, u.snd⟩; invFun u := ⟨u.fst, u.snd⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp, grind =] theorem trivialExtEquivCrossedProduct_fst (act : A →ₗ[R] V →ₗ[R] V)
    (u : TrivialExt act) : (trivialExtEquivCrossedProduct act u).fst = u.fst := by rfl
@[simp, grind =] theorem trivialExtEquivCrossedProduct_snd (act : A →ₗ[R] V →ₗ[R] V)
    (u : TrivialExt act) : (trivialExtEquivCrossedProduct act u).snd = u.snd := by rfl
@[simp, grind =] theorem trivialExtEquivCrossedProduct_symm_fst (act : A →ₗ[R] V →ₗ[R] V)
    (u : CrossedProduct act 0 0) : ((trivialExtEquivCrossedProduct act).symm u).fst = u.fst := by
  rfl
@[simp, grind =] theorem trivialExtEquivCrossedProduct_symm_snd (act : A →ₗ[R] V →ₗ[R] V)
    (u : CrossedProduct act 0 0) : ((trivialExtEquivCrossedProduct act).symm u).snd = u.snd := by
  rfl

/-- Twisted product specialization (`A * A = 0`). -/
theorem twistedProduct_isCrossedTriple_iff (act : A →ₗ[R] V →ₗ[R] V) (f : A →ₗ[R] A →ₗ[R] V)
    (mulV : V →ₗ[R] V →ₗ[R] V) (hmul : ∀ a b : A, a * b = 0) :
    IsCrossedTriple act f mulV ↔
      IsFourAlgMul mulV ∧ (∀ a b : A, f a b = f b a) ∧ (∀ a : A, mulV (f a a) (f a a) = 0) ∧
        (∀ (a : A) (x : V),
          mulV (mulV x x) (f a a) + (2 : R) • mulV (mulV x x) (act a x) +
            (2 : R) • mulV (act a x) (act a x) + (2 : R) • mulV (act a x) (f a a) = 0) := by
  rw [isCrossedTriple_iff]
  simp only [hmul, map_zero, LinearMap.zero_apply, zero_add, smul_zero, add_zero, and_assoc]

/-- First-coordinate basis multiplication rules in a twisted product, proving the corrected rule
`(eᵢ, 0) * (eⱼ, 0) = (mulV eᵢ eⱼ, 0)` in place of the misprinted `eⱼ ·_V eⱼ`. -/
theorem twistedProduct_basis_mul_fst {ι κ : Type*} (act : A →ₗ[R] V →ₗ[R] V)
    (f : A →ₗ[R] A →ₗ[R] V) (mulV : V →ₗ[R] V →ₗ[R] V) (e : ι → V) (fl : κ → A) :
    (∀ i j : ι, ((⟨e i, 0⟩ : CrossedProduct act f mulV) * ⟨e j, 0⟩).fst = mulV (e i) (e j)) ∧
    (∀ (i : ι) (l : κ),
      ((⟨e i, 0⟩ : CrossedProduct act f mulV) * ⟨0, fl l⟩).fst = act (fl l) (e i)) ∧
    (∀ (l : κ) (i : ι),
      ((⟨0, fl l⟩ : CrossedProduct act f mulV) * ⟨e i, 0⟩).fst = act (fl l) (e i)) ∧
    (∀ l m : κ, ((⟨0, fl l⟩ : CrossedProduct act f mulV) * ⟨0, fl m⟩).fst = f (fl l) (fl m)) := by
  refine ⟨fun i j ↦ ?_, fun i l ↦ ?_, fun l i ↦ ?_, fun l m ↦ ?_⟩ <;> simp

/-- Second-coordinate basis multiplication in a twisted product (`A * A = 0`). -/
theorem twistedProduct_basis_mul_snd (act : A →ₗ[R] V →ₗ[R] V) (f : A →ₗ[R] A →ₗ[R] V)
    (mulV : V →ₗ[R] V →ₗ[R] V) (hmul : ∀ a b : A, a * b = 0) (u v : CrossedProduct act f mulV) :
    (u * v).snd = 0 := by rw [CrossedProduct.mul_snd, hmul]

/-- Abelian kernel specialization (`mulV = 0`) when `2` is invertible. -/
theorem abelianKernel_isCrossedTriple_iff [Invertible (2 : R)] (act : A →ₗ[R] V →ₗ[R] V)
    (f : A →ₗ[R] A →ₗ[R] V) :
    IsCrossedTriple act f 0 ↔
      IsModule act ∧ (∀ a b : A, f a b = f b a) ∧
        (∀ a : A, f (a * a) (a * a) + (2 : R) • act (a * a) (f a a) = 0) := by
  rw [isCrossedTriple_iff, isModule_iff]
  simp only [isFourAlgMul_zero, true_and, LinearMap.zero_apply, map_zero, add_zero, smul_zero,
    zero_add]
  exact ⟨fun ⟨hf, h2, h3⟩ ↦ ⟨fun a x ↦ cancel_two_smul (h3 a x), hf, h2⟩,
    fun ⟨hm, hf, h2⟩ ↦ ⟨hf, h2, fun a x ↦ by rw [hm a x, smul_zero]⟩⟩

/-- Trivial action specialization (`act = 0`). -/
theorem trivialAction_isCrossedTriple_iff (f : A →ₗ[R] A →ₗ[R] V) (mulV : V →ₗ[R] V →ₗ[R] V) :
    IsCrossedTriple 0 f mulV ↔
      IsFourAlgMul mulV ∧ (∀ a b : A, f a b = f b a) ∧
        (∀ a : A, f (a * a) (a * a) + mulV (f a a) (f a a) = 0) ∧
        (∀ (a : A) (x : V), mulV (mulV x x) (f a a) = 0) := by
  rw [isCrossedTriple_iff]
  simp only [LinearMap.zero_apply, smul_zero, add_zero, zero_add, map_zero, and_assoc]

end Specializations

/-! ### 4. Sections, surjection classification, twisted decomposition, and split epimorphisms -/

section SectionConstruction
variable {R E A : Type*} [CommRing R] [NonUnitalNonAssocRing E] [Module R E]
  [IsScalarTower R E E] [SMulCommClass R E E] [NonUnitalNonAssocRing A] [Module R A]

/-- Action of `A` on `ker π` induced by a linear section `s` of `π : E →ₙₐ[R] A`. -/
def actOfSection (π : E →ₙₐ[R] A) (s : A →ₗ[R] E) :
    A →ₗ[R] LinearMap.ker (π : E →ₗ[R] A) →ₗ[R] LinearMap.ker (π : E →ₗ[R] A) where
  toFun a :=
    { toFun := fun x ↦ ⟨s a * x.1, by
        have hx : π x.1 = 0 := x.2; change π (s a * x.1) = 0; rw [map_mul, hx, mul_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (mul_smul_comm _ _ _) }
  map_add' a b := LinearMap.ext fun x ↦ Subtype.ext (by
    change s (a + b) * x.1 = s a * x.1 + s b * x.1; rw [map_add, add_mul])
  map_smul' r a := LinearMap.ext fun x ↦ Subtype.ext (by
    change s (r • a) * x.1 = r • (s a * x.1); rw [map_smul, smul_mul_assoc])

/-- Definitional unfolding of `actOfSection`. -/
theorem actOfSection_def (π : E →ₙₐ[R] A) (s : A →ₗ[R] E) (a : A)
    (x : LinearMap.ker (π : E →ₗ[R] A)) :
    actOfSection π s a x = ⟨s a * x.1, by
      have hx : π x.1 = 0 := x.2; change π (s a * x.1) = 0; rw [map_mul, hx, mul_zero]⟩ := by rfl

@[simp, grind =] theorem actOfSection_apply (π : E →ₙₐ[R] A) (s : A →ₗ[R] E)
    (a : A) (x : LinearMap.ker (π : E →ₗ[R] A)) :
    ((actOfSection π s a x : LinearMap.ker (π : E →ₗ[R] A)) : E) = s a * x := by rfl

/-- Non-abelian `2`-cocycle `A × A → ker π` induced by a linear section `s` of `π : E →ₙₐ[R] A`. -/
def fOfSection (π : E →ₙₐ[R] A) (s : A →ₗ[R] E) (hs : ∀ a : A, π (s a) = a) :
    A →ₗ[R] A →ₗ[R] LinearMap.ker (π : E →ₗ[R] A) where
  toFun a :=
    { toFun := fun b ↦ ⟨s a * s b - s (a * b), by
        change π (s a * s b - s (a * b)) = 0
        rw [map_sub, map_mul, hs, hs, hs, sub_self]⟩
      map_add' := fun b₁ b₂ ↦ Subtype.ext (by
        change s a * s (b₁ + b₂) - s (a * (b₁ + b₂)) =
          (s a * s b₁ - s (a * b₁)) + (s a * s b₂ - s (a * b₂))
        rw [map_add, mul_add, mul_add, map_add]; abel)
      map_smul' := fun r b ↦ Subtype.ext (by
        change s a * s (r • b) - s (a * (r • b)) = r • (s a * s b - s (a * b))
        have hr : a * (r • b) = r • (a * b) := by
          conv_lhs => rw [← hs a, ← hs (r • b)]
          rw [map_smul, ← map_mul, mul_smul_comm, map_smul, map_mul, hs, hs]
        rw [map_smul, mul_smul_comm, hr, map_smul, smul_sub]) }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ Subtype.ext (by
    change s (a₁ + a₂) * s b - s ((a₁ + a₂) * b) =
      (s a₁ * s b - s (a₁ * b)) + (s a₂ * s b - s (a₂ * b))
    rw [map_add, add_mul, add_mul, map_add]; abel)
  map_smul' r a := LinearMap.ext fun b ↦ Subtype.ext (by
    change s (r • a) * s b - s ((r • a) * b) = r • (s a * s b - s (a * b))
    have hr : (r • a) * b = r • (a * b) := by
      conv_lhs => rw [← hs (r • a), ← hs b]
      rw [map_smul, ← map_mul, smul_mul_assoc, map_smul, map_mul, hs, hs]
    rw [map_smul, smul_mul_assoc, hr, map_smul, smul_sub])

/-- Definitional unfolding of `fOfSection`. -/
theorem fOfSection_def (π : E →ₙₐ[R] A) (s : A →ₗ[R] E) (hs : ∀ a : A, π (s a) = a) (a b : A) :
    fOfSection π s hs a b = ⟨s a * s b - s (a * b), by
      change π (s a * s b - s (a * b)) = 0
      rw [map_sub, map_mul, hs, hs, hs, sub_self]⟩ := by rfl

@[simp, grind =] theorem fOfSection_apply (π : E →ₙₐ[R] A) (s : A →ₗ[R] E)
    (hs : ∀ a : A, π (s a) = a) (a b : A) :
    ((fOfSection π s hs a b : LinearMap.ker (π : E →ₗ[R] A)) : E) = s a * s b - s (a * b) := by
  rfl

/-- Restricted multiplication on `ker π` for an algebra homomorphism `π : E →ₙₐ[R] A`. -/
def mulKer (π : E →ₙₐ[R] A) :
    LinearMap.ker (π : E →ₗ[R] A) →ₗ[R] LinearMap.ker (π : E →ₗ[R] A) →ₗ[R]
      LinearMap.ker (π : E →ₗ[R] A) where
  toFun x :=
    { toFun := fun y ↦ ⟨x.1 * y.1, by
        have hx : π x.1 = 0 := x.2; change π (x.1 * y.1) = 0; rw [map_mul, hx, zero_mul]⟩
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (mul_smul_comm _ _ _) }
  map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (add_mul _ _ _)
  map_smul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (smul_mul_assoc _ _ _)

/-- Definitional unfolding of `mulKer`. -/
theorem mulKer_def (π : E →ₙₐ[R] A) (x y : LinearMap.ker (π : E →ₗ[R] A)) :
    mulKer π x y = ⟨x.1 * y.1, by
      have hx : π x.1 = 0 := x.2; change π (x.1 * y.1) = 0; rw [map_mul, hx, zero_mul]⟩ := by rfl

@[simp, grind =] theorem mulKer_apply (π : E →ₙₐ[R] A) (x y : LinearMap.ker (π : E →ₗ[R] A)) :
    ((mulKer π x y : LinearMap.ker (π : E →ₗ[R] A)) : E) = x * y := by rfl

section SectionEquiv
variable [IsFourAlgebra E] (π : E →ₙₐ[R] A) (s : A →ₗ[R] E) (hs : ∀ a : A, π (s a) = a)

/-- Given a linear section `s` of `π : E →ₙₐ[R] A` from a `4`-algebra `E`, `(x, a) ↦ x + s a` is
a non-unital `R`-algebra isomorphism
`CrossedProduct (actOfSection π s) (fOfSection π s hs) (mulKer π) ≃ₙₐ[R] E`. -/
def sectionEquiv :
    CrossedProduct (actOfSection π s) (fOfSection π s hs) (mulKer π) ≃ₙₐ[R] E where
  toFun u := u.fst.1 + s u.snd
  invFun y := ⟨⟨y - s (π y), by
    change π (y - s (π y)) = 0; rw [map_sub, hs (π y), sub_self]⟩, π y⟩
  left_inv u := by
    have hx : π u.fst.1 = 0 := u.fst.2
    have hπsum : π (u.fst.1 + s u.snd) = u.snd := by rw [map_add, hx, zero_add, hs]
    exact CrossedProduct.ext (Subtype.ext (by simp [hπsum])) hπsum
  right_inv y := sub_add_cancel y _
  map_mul' u v := by
    simp only [CrossedProduct.mul_fst, CrossedProduct.mul_snd, Submodule.coe_add, mulKer_apply,
      actOfSection_apply, fOfSection_apply, add_mul, mul_add]
    rw [IsFourAlgebra.mul_comm u.fst.1 (s v.snd)]; abel
  map_add' _ _ := by
    simp only [CrossedProduct.add_fst, CrossedProduct.add_snd, Submodule.coe_add, map_add]; abel
  map_smul' _ _ := by
    simp only [CrossedProduct.smul_fst, CrossedProduct.smul_snd, SetLike.val_smul, map_smul,
      smul_add]

@[simp, grind =] theorem sectionEquiv_apply
    (u : CrossedProduct (actOfSection π s) (fOfSection π s hs) (mulKer π)) :
    sectionEquiv π s hs u = u.fst.1 + s u.snd := by rfl
@[simp, grind =] theorem sectionEquiv_symm_fst (y : E) :
    ((sectionEquiv π s hs).symm y).fst.1 = y - s (π y) := by rfl
@[simp, grind =] theorem sectionEquiv_symm_snd (y : E) :
    ((sectionEquiv π s hs).symm y).snd = π y := by rfl

/-- `sectionEquiv π s hs` stabilizes `ker π`: it agrees with the canonical inclusion on `inl`. -/
theorem sectionEquiv_inl (x : LinearMap.BilinAlg (mulKer π)) :
    sectionEquiv π s hs (CrossedProduct.inl x) = x.val.1 := by simp

/-- `sectionEquiv π s hs` co-stabilizes `A`:
`CrossedProduct.sndHom ∘ (sectionEquiv π s hs).symm = π`. -/
theorem sndHom_comp_sectionEquiv :
    CrossedProduct.sndHom.comp (sectionEquiv π s hs).symm.toNonUnitalAlgHom = π := by ext y; simp

/-- `π ∘ sectionEquiv π s hs = CrossedProduct.sndHom`. -/
theorem pi_comp_sectionEquiv :
    π.comp (sectionEquiv π s hs).toNonUnitalAlgHom = CrossedProduct.sndHom := by
  ext u; have hx : π u.fst.1 = 0 := u.fst.2
  change π (u.fst.1 + s u.snd) = u.snd; rw [map_add, hx, zero_add, hs]

end SectionEquiv

omit [IsScalarTower R E E] [SMulCommClass R E E] in
private theorem isFourAlgebra_of_surjective {π : E →ₙₐ[R] A} (hπ : Function.Surjective π)
    [IsFourAlgebra E] : IsFourAlgebra A where
  mul_comm a b := by
    obtain ⟨x, rfl⟩ := hπ a; obtain ⟨y, rfl⟩ := hπ b
    rw [← map_mul, ← map_mul, IsFourAlgebra.mul_comm]
  sq_sq_zero a := by
    obtain ⟨x, rfl⟩ := hπ a; rw [← map_mul, ← map_mul, IsFourAlgebra.sq_sq_zero, map_zero]

/-- When `2` is invertible and `E` is a `4`-algebra, `(actOfSection π s, fOfSection π s hs,
mulKer π)` is a crossed system. -/
theorem isCrossedTriple_ofSection [Invertible (2 : R)] [IsFourAlgebra E] (π : E →ₙₐ[R] A)
    (s : A →ₗ[R] E) (hs : ∀ a : A, π (s a) = a) :
    IsCrossedTriple (actOfSection π s) (fOfSection π s hs) (mulKer π) := by
  let _ : IsFourAlgebra A := isFourAlgebra_of_surjective fun a ↦ ⟨s a, hs a⟩
  have hCP : IsFourAlgebra (CrossedProduct (actOfSection π s) (fOfSection π s hs) (mulKer π)) :=
    (isFourAlgebra_congr (sectionEquiv π s hs)).mpr inferInstance
  exact (isFourAlgebra_crossedProduct_iff _ _ _).mp hCP

end SectionConstruction

section SurjectionAndTwisted
variable {k E A : Type*} [Field k] [Invertible (2 : k)]
  [NonUnitalNonAssocRing E] [Module k E] [IsScalarTower k E E] [SMulCommClass k E E]
  [IsFourAlgebra E] [NonUnitalNonAssocRing A] [Module k A]

/-- Over a field `k` with `2` invertible, any surjective algebra homomorphism `π : E →ₙₐ[k] A`
from a `4`-algebra `E` realizes `E` as a crossed product `ker π # A` via an algebra isomorphism
stabilizing `ker π` and co-stabilizing `A`. -/
theorem surjection_crossedProduct_isomorphism (π : E →ₙₐ[k] A) (hπ : Function.Surjective π) :
    ∃ (act : A →ₗ[k] LinearMap.ker (π : E →ₗ[k] A) →ₗ[k] LinearMap.ker (π : E →ₗ[k] A))
      (f : A →ₗ[k] A →ₗ[k] LinearMap.ker (π : E →ₗ[k] A)),
      IsCrossedTriple act f (mulKer π) ∧
        ∃ e : CrossedProduct act f (mulKer π) ≃ₙₐ[k] E,
          (∀ x : LinearMap.BilinAlg (mulKer π), e (CrossedProduct.inl x) = x.val.1) ∧
          CrossedProduct.sndHom = π.comp e.toNonUnitalAlgHom := by
  obtain ⟨s, hs⟩ := (π : E →ₗ[k] A).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hπ)
  have hs' : ∀ a : A, π (s a) = a := LinearMap.congr_fun hs
  exact ⟨actOfSection π s, fOfSection π s hs', isCrossedTriple_ofSection π s hs',
    sectionEquiv π s hs', sectionEquiv_inl π s hs', (pi_comp_sectionEquiv π s hs').symm⟩

/-- Every `4`-algebra `E` over a field `k` with `2` invertible is isomorphic to a twisted product
of its derived algebra `E² = FourAlgebra.squareIdeal k E` (with `finrank k (ker π) = finrank k I`)
and the abelian quotient `E ⧸ FourAlgebra.squareIdeal k E`. -/
theorem twistedProduct_decomposition :
    let I := FourAlgebra.squareIdeal k E
    let A := E ⧸ I
    let π := I.mkQ
    (∀ a b : A, a * b = 0) ∧
      LinearMap.ker (π : E →ₗ[k] A) = I.toSubmodule ∧
      Module.finrank k (LinearMap.ker (π : E →ₗ[k] A)) = Module.finrank k I ∧
      ∃ (act : A →ₗ[k] LinearMap.ker (π : E →ₗ[k] A) →ₗ[k] LinearMap.ker (π : E →ₗ[k] A))
        (f : A →ₗ[k] A →ₗ[k] LinearMap.ker (π : E →ₗ[k] A)),
        IsCrossedTriple act f (mulKer π) ∧
          Nonempty (CrossedProduct act f (mulKer π) ≃ₙₐ[k] E) := by
  intro I A π
  have hker : LinearMap.ker (π : E →ₗ[k] A) = I.toSubmodule := by
    ext x; exact NonAssocAlgebra.Ideal.mkQ_eq_zero_iff
  let _ : IsFourAlgebra A := FourAlgebra.isFourAlgebra_quotient_squareIdeal
  obtain ⟨act, f, hCT, e, _⟩ := surjection_crossedProduct_isomorphism π I.mkQ_surjective
  exact ⟨FourAlgebra.quotient_squareIdeal_mul_eq_zero, hker,
    (LinearEquiv.ofEq _ _ hker).finrank_eq, act, f, hCT, ⟨e⟩⟩

end SurjectionAndTwisted

/-- An algebra homomorphism `π : B →ₙₐ[R] A` from a `4`-algebra `B` over a commutative ring `R`
with `2` invertible is a split epimorphism if and only if `B` is isomorphic (stabilizing `ker π`
and co-stabilizing `A`) to a semidirect product `CrossedProduct act 0 (mulKer π)`. -/
theorem splitEpimorphism_iff_semidirectProduct {R B A : Type*} [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    [IsFourAlgebra B] [NonUnitalNonAssocRing A] [Module R A] (π : B →ₙₐ[R] A) :
    (∃ s : A →ₙₐ[R] B, π.comp s = NonUnitalAlgHom.id R A) ↔
      ∃ (act : A →ₗ[R] LinearMap.ker (π : B →ₗ[R] A) →ₗ[R] LinearMap.ker (π : B →ₗ[R] A)),
        IsCrossedTriple act 0 (mulKer π) ∧
          ∃ e : CrossedProduct act 0 (mulKer π) ≃ₙₐ[R] B,
            (∀ x : LinearMap.BilinAlg (mulKer π), e (CrossedProduct.inl x) = x.val.1) ∧
            CrossedProduct.sndHom = π.comp e.toNonUnitalAlgHom := by
  constructor
  · rintro ⟨s, hs⟩
    let sL : A →ₗ[R] B := (s : A →ₗ[R] B)
    have hs' : ∀ a : A, π (sL a) = a := fun a ↦ congrArg (fun φ : A →ₙₐ[R] A ↦ φ a) hs
    have hf0 : fOfSection π sL hs' = 0 := by
      ext a b; simp [fOfSection_apply, sL, map_mul, sub_self]
    let eCast : CrossedProduct (actOfSection π sL) 0 (mulKer π) ≃ₙₐ[R]
        CrossedProduct (actOfSection π sL) (fOfSection π sL hs') (mulKer π) :=
      { toFun := fun u ↦ ⟨u.fst, u.snd⟩, invFun := fun u ↦ ⟨u.fst, u.snd⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun u v ↦ by ext <;> simp [hf0]
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    refine ⟨actOfSection π sL, by rw [← hf0]; exact isCrossedTriple_ofSection π sL hs',
      eCast.trans (sectionEquiv π sL hs'), fun x ↦ ?_, ?_⟩
    · change sectionEquiv π sL hs' (eCast (CrossedProduct.inl x)) = x.val.1
      simp [eCast, sectionEquiv_apply]
    · ext u
      have h := NonUnitalAlgHom.congr_fun (pi_comp_sectionEquiv π sL hs') (eCast u)
      exact h.symm
  · rintro ⟨act, _, e, _, hcostab⟩
    let s₀ : A →ₙₐ[R] CrossedProduct act 0 (mulKer π) :=
      { toFun := fun a ↦ ⟨0, a⟩, map_mul' := fun _ _ ↦ by ext <;> simp, map_zero' := rfl
        map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp }
    refine ⟨e.toNonUnitalAlgHom.comp s₀, ?_⟩
    ext a; change π (e (s₀ a)) = a
    have ha := congrArg (fun φ : CrossedProduct act 0 (mulKer π) →ₙₐ[R] A ↦ φ (s₀ a)) hcostab
    simpa [s₀] using ha.symm

end Papers.arxiv_2204_09474
