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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Foundations for Nonassociative Algebras and Endo-Commutativity

Self-contained definitions and basic isomorphism-invariance results for nonassociative algebras
used throughout the formalization of Takahasi, Shirayanagi, and Tsukada (`arXiv:2211.04015` v1):

- Nonunital, nonassociative algebra equivalences `NonUnitalAlgEquiv` (scoped notation `≃ₙₐ[R]`).
- Algebraic predicates: `IsEndoCommutative`, `IsZeropotent`, `IsUnitalMul`, `IsCommutativeMul`,
  `IsAssociativeMul`, `IsCurled`, and `IsStraight`, together with isomorphism invariance
  (`*_congr`).
- Derived square submodule `derivedSquareSubmodule` and product rank `productRank`.
- Bilinear-form algebras `OfBilin` and scalar-action helpers over `ZMod 2`.
-/

@[expose] public section

namespace Papers.arxiv_2211_04015

/-- An `R`-linear multiplicative equivalence between nonunital, nonassociative `R`-algebras. -/
structure NonUnitalAlgEquiv (R A B : Type*) [Semiring R]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B]
    [Module R A] [Module R B] extends A ≃ B where
  map_add' : ∀ x y : A, toFun (x + y) = toFun x + toFun y
  map_smul' : ∀ (r : R) (x : A), toFun (r • x) = r • toFun x
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x * toFun y

namespace NonUnitalAlgEquiv

scoped notation:25 A " ≃ₙₐ[" R "] " B => NonUnitalAlgEquiv R A B

section

variable {R A B C : Type*} [Semiring R]
  [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [NonUnitalNonAssocSemiring C]
  [Module R A] [Module R B] [Module R C]

instance : EquivLike (NonUnitalAlgEquiv R A B) A B where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h1 _ := by
    rcases f with ⟨f, _, _, _⟩
    rcases g with ⟨g, _, _, _⟩
    have hfg : f = g := Equiv.ext (congrFun h1)
    subst hfg
    rfl

instance : LinearMapClass (NonUnitalAlgEquiv R A B) R A B where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

instance : MulHomClass (NonUnitalAlgEquiv R A B) A B where
  map_mul f := f.map_mul'

/-- The inverse of a nonunital algebra equivalence. -/
def symm (f : NonUnitalAlgEquiv R A B) : NonUnitalAlgEquiv R B A where
  toEquiv := f.toEquiv.symm
  map_add' x y := f.toEquiv.injective (by
    change f.toFun (f.invFun (x + y)) = f.toFun (f.invFun x + f.invFun y)
    rw [f.map_add', f.right_inv, f.right_inv, f.right_inv])
  map_smul' r x := f.toEquiv.injective (by
    change f.toFun (f.invFun (r • x)) = f.toFun (r • f.invFun x)
    rw [f.map_smul', f.right_inv, f.right_inv])
  map_mul' x y := f.toEquiv.injective (by
    change f.toFun (f.invFun (x * y)) = f.toFun (f.invFun x * f.invFun y)
    rw [f.map_mul', f.right_inv, f.right_inv, f.right_inv])

@[simp] theorem symm_apply_apply (f : NonUnitalAlgEquiv R A B) (x : A) :
    f.symm (f x) = x := f.left_inv x

@[simp] theorem apply_symm_apply (f : NonUnitalAlgEquiv R A B) (y : B) :
    f (f.symm y) = y := f.right_inv y

/-- Composition of nonunital algebra equivalences. -/
def trans (f : NonUnitalAlgEquiv R A B) (g : NonUnitalAlgEquiv R B C) :
    NonUnitalAlgEquiv R A C where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_add' x y := by
    change g (f (x + y)) = g (f x) + g (f y)
    rw [map_add, map_add]
  map_smul' r x := by
    change g (f (r • x)) = r • g (f x)
    rw [map_smul, map_smul]
  map_mul' x y := by
    change g (f (x * y)) = g (f x) * g (f y)
    rw [map_mul, map_mul]

/-- The underlying `R`-linear equivalence of a nonunital algebra equivalence. -/
def toLinearEquiv (f : NonUnitalAlgEquiv R A B) : A ≃ₗ[R] B where
  toEquiv := f.toEquiv
  map_add' := f.map_add'
  map_smul' := f.map_smul'

end

end NonUnitalAlgEquiv

open scoped NonUnitalAlgEquiv

namespace NonAssocAlgebra

/-- An algebra is *endo-commutative* if its squaring map preserves multiplication:
`(x * x) * (y * y) = (x * y) * (x * y)` for all `x, y`. -/
structure IsEndoCommutative (A : Type*) [Mul A] : Prop where
  endo_comm : ∀ x y : A, (x * x) * (y * y) = (x * y) * (x * y)

theorem isEndoCommutative_iff {A : Type*} [Mul A] :
    IsEndoCommutative A ↔ ∀ x y : A, (x * x) * (y * y) = (x * y) * (x * y) :=
  ⟨fun h => h.endo_comm, fun h => ⟨h⟩⟩

theorem isEndoCommutative_congr {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]
    (φ : A ≃ₙₐ[R] B) : IsEndoCommutative A ↔ IsEndoCommutative B := by
  constructor
  · intro h
    refine ⟨fun x y => ?_⟩
    have hx := congrArg φ (h.endo_comm (φ.symm x) (φ.symm y))
    simpa only [map_mul, φ.apply_symm_apply] using hx
  · intro h
    refine ⟨fun x y => ?_⟩
    have hx := congrArg φ.symm (h.endo_comm (φ x) (φ y))
    simpa only [map_mul, φ.symm_apply_apply] using hx

/-- An algebra is *zeropotent* if `x * x = 0` for all `x`. -/
structure IsZeropotent (A : Type*) [Mul A] [Zero A] : Prop where
  mul_self_eq_zero : ∀ x : A, x * x = 0

theorem isZeropotent_congr {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]
    (φ : A ≃ₙₐ[R] B) : IsZeropotent A ↔ IsZeropotent B := by
  constructor
  · intro h
    refine ⟨fun x => ?_⟩
    have hx := congrArg φ (h.mul_self_eq_zero (φ.symm x))
    have h0 : φ 0 = 0 := by simp
    simpa only [map_mul, h0, φ.apply_symm_apply] using hx
  · intro h
    refine ⟨fun x => ?_⟩
    have hx := congrArg φ.symm (h.mul_self_eq_zero (φ x))
    have h0 : φ.symm 0 = 0 := by simp
    simpa only [map_mul, h0, φ.symm_apply_apply] using hx

/-- An algebra is *unital* if it has a two-sided multiplicative identity element. -/
def IsUnitalMul (A : Type*) [Mul A] : Prop :=
  ∃ u : A, ∀ x : A, u * x = x ∧ x * u = x

theorem isUnitalMul_congr {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]
    (φ : A ≃ₙₐ[R] B) : IsUnitalMul A ↔ IsUnitalMul B := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨φ u, fun y => ?_⟩
    rcases hu (φ.symm y) with ⟨h1, h2⟩
    exact ⟨by simpa only [map_mul, φ.apply_symm_apply] using congrArg φ h1,
           by simpa only [map_mul, φ.apply_symm_apply] using congrArg φ h2⟩
  · rintro ⟨u, hu⟩
    refine ⟨φ.symm u, fun x => ?_⟩
    rcases hu (φ x) with ⟨h1, h2⟩
    exact ⟨by simpa only [map_mul, φ.symm_apply_apply] using congrArg φ.symm h1,
           by simpa only [map_mul, φ.symm_apply_apply] using congrArg φ.symm h2⟩

/-- An algebra is *commutative* if `x * y = y * x` for all `x, y`. -/
structure IsCommutativeMul (A : Type*) [Mul A] : Prop where
  mul_comm' : ∀ x y : A, x * y = y * x

theorem isCommutativeMul_congr {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]
    (φ : A ≃ₙₐ[R] B) : IsCommutativeMul A ↔ IsCommutativeMul B := by
  constructor
  · intro h
    refine ⟨fun x y => ?_⟩
    have hx := congrArg φ (h.mul_comm' (φ.symm x) (φ.symm y))
    simpa only [map_mul, φ.apply_symm_apply] using hx
  · intro h
    refine ⟨fun x y => ?_⟩
    have hx := congrArg φ.symm (h.mul_comm' (φ x) (φ y))
    simpa only [map_mul, φ.symm_apply_apply] using hx

/-- An algebra is *associative* if `(x * y) * z = x * (y * z)` for all `x, y, z`. -/
structure IsAssociativeMul (A : Type*) [Mul A] : Prop where
  mul_assoc' : ∀ x y z : A, (x * y) * z = x * (y * z)

theorem isAssociativeMul_congr {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]
    (φ : A ≃ₙₐ[R] B) : IsAssociativeMul A ↔ IsAssociativeMul B := by
  constructor
  · intro h
    refine ⟨fun x y z => ?_⟩
    have hx := congrArg φ (h.mul_assoc' (φ.symm x) (φ.symm y) (φ.symm z))
    simpa only [map_mul, φ.apply_symm_apply] using hx
  · intro h
    refine ⟨fun x y z => ?_⟩
    have hx := congrArg φ.symm (h.mul_assoc' (φ x) (φ y) (φ z))
    simpa only [map_mul, φ.symm_apply_apply] using hx

/-- An `R`-algebra `A` is *curled* if every element `x` satisfies `x * x = c • x` for some
scalar `c : R`. -/
def IsCurled (R A : Type*) [Mul A] [SMul R A] : Prop :=
  ∀ x : A, ∃ c : R, x * x = c • x

theorem isCurled_iff {R A : Type*} [Mul A] [SMul R A] :
    IsCurled R A ↔ ∀ x : A, ∃ c : R, x * x = c • x := Iff.rfl

theorem isCurled_congr {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]
    (φ : A ≃ₙₐ[R] B) : IsCurled R A ↔ IsCurled R B := by
  constructor
  · intro h y
    rcases h (φ.symm y) with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    simpa only [map_mul, map_smul, φ.apply_symm_apply] using congrArg φ hc
  · intro h x
    rcases h (φ x) with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    simpa only [map_mul, map_smul, φ.symm_apply_apply] using congrArg φ.symm hc

/-- An `R`-algebra `A` is *straight* if it is not curled. -/
def IsStraight (R A : Type*) [Mul A] [SMul R A] : Prop :=
  ¬IsCurled R A

theorem isStraight_iff {R A : Type*} [Mul A] [SMul R A] :
    IsStraight R A ↔ ¬IsCurled R A := Iff.rfl

theorem isStraight_iff_exists (R A : Type*) [Mul A] [SMul R A] :
    IsStraight R A ↔ ∃ x : A, ∀ c : R, x * x ≠ c • x := by
  simp [IsStraight, IsCurled]

theorem isStraight_congr {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]
    (φ : A ≃ₙₐ[R] B) : IsStraight R A ↔ IsStraight R B :=
  not_congr (isCurled_congr φ)

/-- The derived square submodule `A² = span_R {x * y | x, y ∈ A}`. -/
def derivedSquareSubmodule (R A : Type*) [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] : Submodule R A :=
  Submodule.span R {z : A | ∃ x y : A, x * y = z}

theorem mul_mem_derivedSquareSubmodule {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] (x y : A) : x * y ∈ derivedSquareSubmodule R A :=
  Submodule.subset_span ⟨x, y, rfl⟩

theorem derivedSquareSubmodule_le_iff {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] {p : Submodule R A} :
    derivedSquareSubmodule R A ≤ p ↔ ∀ x y : A, x * y ∈ p := by
  rw [derivedSquareSubmodule, Submodule.span_le]
  constructor
  · intro h x y
    exact h ⟨x, y, rfl⟩
  · rintro h _ ⟨x, y, rfl⟩
    exact h x y

/-- The product rank `dim_R(A²)` of a nonassociative `R`-algebra `A`. -/
noncomputable def productRank (R A : Type*) [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] : ℕ :=
  Module.finrank R (derivedSquareSubmodule R A)

theorem productRank_def {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] : productRank R A = Module.finrank R (derivedSquareSubmodule R A) := rfl

theorem productRank_congr {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]
    (φ : A ≃ₙₐ[R] B) : productRank R A = productRank R B := by
  have hmap : (derivedSquareSubmodule R A).map φ.toLinearEquiv.toLinearMap =
      derivedSquareSubmodule R B := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, derivedSquareSubmodule_le_iff]
      intro x y
      change φ (x * y) ∈ derivedSquareSubmodule R B
      rw [map_mul]
      exact mul_mem_derivedSquareSubmodule (φ x) (φ y)
    · rw [derivedSquareSubmodule_le_iff]
      intro x y
      refine Submodule.mem_map.mpr ⟨φ.symm x * φ.symm y,
        mul_mem_derivedSquareSubmodule (φ.symm x) (φ.symm y), ?_⟩
      change φ (φ.symm x * φ.symm y) = x * y
      rw [map_mul, φ.apply_symm_apply, φ.apply_symm_apply]
  rw [productRank_def, productRank_def, ← hmap]
  exact (φ.toLinearEquiv.submoduleMap (derivedSquareSubmodule R A)).finrank_eq

/-- Wrapper equipping an `R`-module `M` with the nonassociative multiplication defined by a
bilinear map `B : M →ₗ[R] M →ₗ[R] M`. -/
@[ext]
structure OfBilin {R M : Type*} [CommSemiring R] [AddCommGroup M] [Module R M]
    (B : M →ₗ[R] M →ₗ[R] M) where
  val : M

section OfBilin

variable {R M : Type*} [CommSemiring R] [AddCommGroup M] [Module R M]
  (B : M →ₗ[R] M →ₗ[R] M)

instance : NonUnitalNonAssocRing (OfBilin B) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := OfBilin.ext (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := OfBilin.ext (zero_add x.val)
  add_zero x := OfBilin.ext (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := OfBilin.ext (AddMonoid.nsmul_zero x.val)
  nsmul_succ n x := OfBilin.ext (AddMonoid.nsmul_succ n x.val)
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg x y := OfBilin.ext (sub_eq_add_neg x.val y.val)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := OfBilin.ext (SubNegMonoid.zsmul_zero' x.val)
  zsmul_succ' n x := OfBilin.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := OfBilin.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := OfBilin.ext (neg_add_cancel x.val)
  add_comm x y := OfBilin.ext (add_comm x.val y.val)
  mul x y := ⟨B x.val y.val⟩
  left_distrib x y z := OfBilin.ext (map_add (B x.val) y.val z.val)
  right_distrib x y z := OfBilin.ext (by
    change B (x.val + y.val) z.val = B x.val z.val + B y.val z.val
    rw [map_add, LinearMap.add_apply])
  zero_mul x := OfBilin.ext (by
    change B 0 x.val = 0
    rw [map_zero, LinearMap.zero_apply])
  mul_zero x := OfBilin.ext (map_zero (B x.val))

instance : Module R (OfBilin B) where
  smul r x := ⟨r • x.val⟩
  one_smul x := OfBilin.ext (one_smul R x.val)
  mul_smul r s x := OfBilin.ext (mul_smul r s x.val)
  smul_zero r := OfBilin.ext (smul_zero r)
  smul_add r x y := OfBilin.ext (smul_add r x.val y.val)
  add_smul r s x := OfBilin.ext (add_smul r s x.val)
  zero_smul x := OfBilin.ext (zero_smul R x.val)

instance : IsScalarTower R (OfBilin B) (OfBilin B) where
  smul_assoc r x y := OfBilin.ext (by
    change B (r • x.val) y.val = r • B x.val y.val
    rw [map_smul, LinearMap.smul_apply])

instance : SMulCommClass R (OfBilin B) (OfBilin B) where
  smul_comm r x y := OfBilin.ext (map_smul (B x.val) r y.val).symm

@[simp] theorem OfBilin.zero_val : (0 : OfBilin B).val = 0 := rfl
@[simp] theorem OfBilin.add_val (x y : OfBilin B) : (x + y).val = x.val + y.val := rfl
@[simp] theorem OfBilin.neg_val (x : OfBilin B) : (-x).val = -x.val := rfl
@[simp] theorem OfBilin.sub_val (x y : OfBilin B) : (x - y).val = x.val - y.val := rfl
@[simp] theorem OfBilin.smul_val (r : R) (x : OfBilin B) : (r • x).val = r • x.val := rfl
@[simp] theorem OfBilin.mul_val (x y : OfBilin B) : (x * y).val = B x.val y.val := rfl

/-- The canonical `R`-linear equivalence `OfBilin B ≃ₗ[R] M`. -/
def ofBilinLinearEquiv : OfBilin B ≃ₗ[R] M where
  toFun x := x.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_ofBilin {B : M →ₗ[R] M →ₗ[R] M} :
    Module.finrank R (OfBilin B) = Module.finrank R M :=
  (ofBilinLinearEquiv B).finrank_eq

end OfBilin

/-- Any `ZMod 2`-module structure on a nonunital nonassociative ring automatically satisfies
left scalar associativity with multiplication. -/
theorem isScalarTower_zmod_two (A : Type*) [NonUnitalNonAssocRing A] [Module (ZMod 2) A] :
    IsScalarTower (ZMod 2) A A := by
  refine ⟨fun c x y => ?_⟩
  have hc : c = 0 ∨ c = 1 := by revert c; decide
  rcases hc with rfl | rfl
  · change (0 : ZMod 2) • x * y = (0 : ZMod 2) • (x * y)
    rw [zero_smul (ZMod 2), zero_mul, zero_smul (ZMod 2)]
  · change (1 : ZMod 2) • x * y = (1 : ZMod 2) • (x * y)
    rw [one_smul (ZMod 2), one_smul (ZMod 2)]

/-- Any `ZMod 2`-module structure on a nonunital nonassociative ring automatically commutes with
right multiplication. -/
theorem smulCommClass_zmod_two (A : Type*) [NonUnitalNonAssocRing A] [Module (ZMod 2) A] :
    SMulCommClass (ZMod 2) A A := by
  refine ⟨fun c x y => ?_⟩
  have hc : c = 0 ∨ c = 1 := by revert c; decide
  rcases hc with rfl | rfl
  · change (0 : ZMod 2) • (x * y) = x * ((0 : ZMod 2) • y)
    rw [zero_smul (ZMod 2), zero_smul (ZMod 2), mul_zero]
  · change (1 : ZMod 2) • (x * y) = x * ((1 : ZMod 2) • y)
    rw [one_smul (ZMod 2), one_smul (ZMod 2)]

end NonAssocAlgebra

end Papers.arxiv_2211_04015
