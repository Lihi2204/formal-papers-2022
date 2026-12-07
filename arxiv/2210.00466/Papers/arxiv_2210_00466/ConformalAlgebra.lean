module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhao, Bo Hou, "The cohomology of
   left-symmetric conformal algebra and its applications", arXiv:2210.00466,
   https://arxiv.org/abs/2210.00466. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00466.Basic

/-!
# Lie Conformal Algebras, Left-Symmetric Conformal Algebras, and Sub-Adjacent Lie Algebras

This module formalizes the algebra and module classes of Sections 2 and 3 of Zhao and Hou
(*The cohomology of left-symmetric conformal algebra and its applications*, `arXiv:2210.00466`):

1. **Lie conformal algebras and modules**: `LieConformalAlgebra`, `LieConformalHom`,
   `LieConformalModule`, and the adjoint module `LieConformalAlgebra.adjointModule`.
2. **Left-symmetric conformal algebras**: `LeftSymmetricConformalAlgebra`,
   `LeftSymmetricConformalHom`, `LeftSymmetricConformalEquiv`.
3. **The sub-adjacent Lie conformal algebra $g(A)$**: `SubAdjacentLie`, the bracket
   `subAdjBracket`, and `SubAdjacentLie.instLieConformalAlgebra`.

## Main declarations

- `Papers.arxiv_2210_00466.LieConformalAlgebra`, `Papers.arxiv_2210_00466.LieConformalHom`,
  `Papers.arxiv_2210_00466.LieConformalModule`,
  `Papers.arxiv_2210_00466.LieConformalAlgebra.adjointModule`
- `Papers.arxiv_2210_00466.LeftSymmetricConformalAlgebra`,
  `Papers.arxiv_2210_00466.LeftSymmetricConformalHom`,
  `Papers.arxiv_2210_00466.LeftSymmetricConformalEquiv`
- `Papers.arxiv_2210_00466.SubAdjacentLie`,
  `Papers.arxiv_2210_00466.SubAdjacentLie.subAdjBracket`,
  `Papers.arxiv_2210_00466.SubAdjacentLie.instLieConformalAlgebra`
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section LieConformal

/-- A Lie conformal algebra over a commutative ring $K$ is a $K[\partial]$-module $R$ equipped with
a $K$-bilinear $\lambda$-bracket `bracket : R →ₗ[K] R →ₗ[K] PolynomialModule K R` satisfying
conformal sesquilinearity, skew-symmetry, and the Jacobi identity. -/
class LieConformalAlgebra (K R : Type*) [CommRing K] [AddCommGroup R] [Module K R]
    [Module K[X] R] [IsScalarTower K K[X] R] where
  /-- The $\lambda$-bracket $[a_\lambda b] \in R[\lambda]$. -/
  bracket : R →ₗ[K] R →ₗ[K] PolynomialModule K R
  /-- Left sesquilinearity $[(\partial a)_\lambda b] = -\lambda [a_\lambda b]$. -/
  bracket_partial_left (a b : R) :
    bracket ((Polynomial.X : K[X]) • a) b = -((Polynomial.X : K[X]) • bracket a b)
  /-- Right sesquilinearity $[a_\lambda (\partial b)] = (\partial + \lambda)[a_\lambda b]$. -/
  bracket_partial_right (a b : R) :
    bracket a ((Polynomial.X : K[X]) • b) = shiftMul K R (bracket a b)
  /-- Skew-symmetry $[a_\lambda b] = -[b_{-\partial - \lambda} a]$. -/
  bracket_skew (a b : R) :
    bracket a b = -substNegShift K R (bracket b a)
  /-- Jacobi identity $[a_\lambda [b_\mu c]] = [[a_\lambda b]_{\lambda+\mu} c] +
  [b_\mu [a_\lambda c]]$. -/
  bracket_jacobi (a b c : R) :
    evalMapAt K R (Fin 2) (MvPolynomial.X 0) (bracket a)
        (evalOnePolyAt K R (Fin 2) (MvPolynomial.X 1) (bracket b c)) =
      evalMapAt K R (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (bracket.flip c)
          (evalOnePolyAt K R (Fin 2) (MvPolynomial.X 0) (bracket a b)) +
        evalMapAt K R (Fin 2) (MvPolynomial.X 1) (bracket b)
          (evalOnePolyAt K R (Fin 2) (MvPolynomial.X 0) (bracket a c))

/-- A homomorphism of Lie conformal algebras over $K$. -/
@[ext]
structure LieConformalHom (K R₁ R₂ : Type*) [CommRing K]
    [AddCommGroup R₁] [Module K R₁] [Module K[X] R₁] [IsScalarTower K K[X] R₁]
    [AddCommGroup R₂] [Module K R₂] [Module K[X] R₂] [IsScalarTower K K[X] R₂]
    [LieConformalAlgebra K R₁] [LieConformalAlgebra K R₂] where
  /-- Underlying $K[\partial]$-linear map. -/
  toLinearMap : R₁ →ₗ[K[X]] R₂
  /-- Bracket preservation $\phi([a_\lambda b]) = [\phi(a)_\lambda \phi(b)]$. -/
  map_bracket' (a b : R₁) :
    PolynomialModule.map K (toLinearMap.restrictScalars K) (LieConformalAlgebra.bracket a b) =
      LieConformalAlgebra.bracket (toLinearMap a) (toLinearMap b)

/-- A (left) conformal module over a Lie conformal algebra $R$. -/
class LieConformalModule (K R M : Type*) [CommRing K]
    [AddCommGroup R] [Module K R] [Module K[X] R] [IsScalarTower K K[X] R]
    [LieConformalAlgebra K R]
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M] where
  /-- The $\lambda$-action $a_\lambda v \in M[\lambda]$. -/
  lsmul : R →ₗ[K] M →ₗ[K] PolynomialModule K M
  /-- Left sesquilinearity $(\partial a)_\lambda v = -\lambda a_\lambda v$. -/
  lsmul_partial_left (a : R) (v : M) :
    lsmul ((Polynomial.X : K[X]) • a) v = -((Polynomial.X : K[X]) • lsmul a v)
  /-- Right sesquilinearity $a_\lambda (\partial v) = (\partial + \lambda) a_\lambda v$. -/
  lsmul_partial_right (a : R) (v : M) :
    lsmul a ((Polynomial.X : K[X]) • v) = shiftMul K M (lsmul a v)
  /-- Module compatibility $a_\lambda (b_\mu v) - b_\mu (a_\lambda v) =
  [a_\lambda b]_{\lambda+\mu} v$. -/
  lsmul_bracket (a b : R) (v : M) :
    evalMapAt K M (Fin 2) (MvPolynomial.X 0) (lsmul a)
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1) (lsmul b v)) -
      evalMapAt K M (Fin 2) (MvPolynomial.X 1) (lsmul b)
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 0) (lsmul a v)) =
      evalMapAt K M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (lsmul.flip v)
        (evalOnePolyAt K R (Fin 2) (MvPolynomial.X 0) (LieConformalAlgebra.bracket a b))

/-- Every Lie conformal algebra $R$ is a conformal module over itself via the adjoint action. -/
instance LieConformalAlgebra.adjointModule (K R : Type*) [CommRing K]
    [AddCommGroup R] [Module K R] [Module K[X] R] [IsScalarTower K K[X] R]
    [LieConformalAlgebra K R] : LieConformalModule K R R where
  lsmul := LieConformalAlgebra.bracket
  lsmul_partial_left := LieConformalAlgebra.bracket_partial_left
  lsmul_partial_right := LieConformalAlgebra.bracket_partial_right
  lsmul_bracket a b c := by
    rw [LieConformalAlgebra.bracket_jacobi a b c]
    abel

end LieConformal

section LeftSymmetricConformal

/-- A left-symmetric conformal algebra over $K$ is a $K[\partial]$-module $A$ equipped with a
$K$-bilinear $\lambda$-product `lprod : A →ₗ[K] A →ₗ[K] PolynomialModule K A` satisfying conformal
sesquilinearity and left-symmetry of the conformal associator. -/
class LeftSymmetricConformalAlgebra (K A : Type*) [CommRing K]
    [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A] where
  /-- The $\lambda$-product $a_\lambda b \in A[\lambda]$. -/
  lprod : A →ₗ[K] A →ₗ[K] PolynomialModule K A
  /-- Left sesquilinearity $(\partial a)_\lambda b = -\lambda a_\lambda b$. -/
  lprod_partial_left (a b : A) :
    lprod ((Polynomial.X : K[X]) • a) b = -((Polynomial.X : K[X]) • lprod a b)
  /-- Right sesquilinearity $a_\lambda (\partial b) = (\partial + \lambda) a_\lambda b$. -/
  lprod_partial_right (a b : A) :
    lprod a ((Polynomial.X : K[X]) • b) = shiftMul K A (lprod a b)
  /-- Left-symmetry $(a_\lambda b)_{\lambda+\mu} c - a_\lambda (b_\mu c) =
  (b_\mu a)_{\lambda+\mu} c - b_\mu (a_\lambda c)$. -/
  lprod_assoc_symm (a b c : A) :
    evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (lprod.flip c)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (lprod a b)) -
      evalMapAt K A (Fin 2) (MvPolynomial.X 0) (lprod a)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (lprod b c)) =
      evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (lprod.flip c)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (lprod b a)) -
      evalMapAt K A (Fin 2) (MvPolynomial.X 1) (lprod b)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (lprod a c))

/-- A homomorphism of left-symmetric conformal algebras over $K$ (Eq. (4) (`main.tex:270`)). -/
@[ext]
structure LeftSymmetricConformalHom (K A B : Type*) [CommRing K]
    [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
    [AddCommGroup B] [Module K B] [Module K[X] B] [IsScalarTower K K[X] B]
    [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalAlgebra K B] where
  /-- Underlying $K[\partial]$-linear map. -/
  toLinearMap : A →ₗ[K[X]] B
  /-- Product preservation $\phi(a_\lambda b) = \phi(a)_\lambda \phi(b)$. -/
  map_lprod' (a b : A) :
    PolynomialModule.map K (toLinearMap.restrictScalars K)
        (LeftSymmetricConformalAlgebra.lprod a b) =
      LeftSymmetricConformalAlgebra.lprod (toLinearMap a) (toLinearMap b)

namespace LeftSymmetricConformalHom

/-- Identity homomorphism of a left-symmetric conformal algebra. -/
def id (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    [Module K[X] A] [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A] :
    LeftSymmetricConformalHom K A A where
  toLinearMap := LinearMap.id
  map_lprod' a b := by
    let P := LeftSymmetricConformalAlgebra.lprod (K := K) a b
    change PolynomialModule.map K LinearMap.id P = P
    induction P using PolynomialModule.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single k m => simp

variable {K A B C : Type*} [CommRing K]
  [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
  [AddCommGroup B] [Module K B] [Module K[X] B] [IsScalarTower K K[X] B]
  [AddCommGroup C] [Module K C] [Module K[X] C] [IsScalarTower K K[X] C]
  [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalAlgebra K B]
  [LeftSymmetricConformalAlgebra K C]

instance instFunLike : FunLike (LeftSymmetricConformalHom K A B) A B where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr 1; exact LinearMap.ext (congrFun h)

@[simp]
theorem map_lprod (f : LeftSymmetricConformalHom K A B) (a b : A) :
    PolynomialModule.map K (f.toLinearMap.restrictScalars K)
        (LeftSymmetricConformalAlgebra.lprod a b) =
      LeftSymmetricConformalAlgebra.lprod (f a) (f b) :=
  f.map_lprod' a b

/-- Composition of homomorphisms of left-symmetric conformal algebras. -/
def comp (g : LeftSymmetricConformalHom K B C) (f : LeftSymmetricConformalHom K A B) :
    LeftSymmetricConformalHom K A C where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_lprod' a b := by
    have hcomp : (g.toLinearMap.comp f.toLinearMap).restrictScalars K =
        (g.toLinearMap.restrictScalars K).comp (f.toLinearMap.restrictScalars K) := rfl
    have hmap : ∀ (u : PolynomialModule K A),
        PolynomialModule.map K
            ((g.toLinearMap.restrictScalars K).comp (f.toLinearMap.restrictScalars K)) u =
          PolynomialModule.map K (g.toLinearMap.restrictScalars K)
            (PolynomialModule.map K (f.toLinearMap.restrictScalars K) u) := by
      intro u
      induction u using PolynomialModule.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | single k x => simp
    rw [hcomp, hmap, f.map_lprod', g.map_lprod']
    rfl

end LeftSymmetricConformalHom

/-- An isomorphism of left-symmetric conformal algebras over $K$. -/
@[ext]
structure LeftSymmetricConformalEquiv (K A B : Type*) [CommRing K]
    [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
    [AddCommGroup B] [Module K B] [Module K[X] B] [IsScalarTower K K[X] B]
    [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalAlgebra K B] where
  /-- Underlying $K[\partial]$-linear equivalence. -/
  toLinearEquiv : A ≃ₗ[K[X]] B
  /-- Product preservation $\phi(a_\lambda b) = \phi(a)_\lambda \phi(b)$. -/
  map_lprod' (a b : A) :
    PolynomialModule.map K (toLinearEquiv.toLinearMap.restrictScalars K)
        (LeftSymmetricConformalAlgebra.lprod a b) =
      LeftSymmetricConformalAlgebra.lprod (toLinearEquiv a) (toLinearEquiv b)

namespace LeftSymmetricConformalEquiv

variable {K A B : Type*} [CommRing K]
  [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
  [AddCommGroup B] [Module K B] [Module K[X] B] [IsScalarTower K K[X] B]
  [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalAlgebra K B]

instance instFunLike : FunLike (LeftSymmetricConformalEquiv K A B) A B where
  coe f := f.toLinearEquiv
  coe_injective f g h := by
    cases f; cases g; congr 1; exact LinearEquiv.ext (congrFun h)

/-- View a left-symmetric conformal algebra isomorphism as a homomorphism. -/
def toHom (e : LeftSymmetricConformalEquiv K A B) : LeftSymmetricConformalHom K A B where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_lprod' := e.map_lprod'

/-- Inverse isomorphism of left-symmetric conformal algebras. -/
def symm (e : LeftSymmetricConformalEquiv K A B) : LeftSymmetricConformalEquiv K B A where
  toLinearEquiv := e.toLinearEquiv.symm
  map_lprod' x y := by
    have hinj : Function.Injective
        (PolynomialModule.map K (e.toLinearEquiv.toLinearMap.restrictScalars K)) := by
      intro u v huv
      have hcomp : ∀ w : PolynomialModule K A,
          PolynomialModule.map K (e.toLinearEquiv.symm.toLinearMap.restrictScalars K)
            (PolynomialModule.map K (e.toLinearEquiv.toLinearMap.restrictScalars K) w) = w := by
        intro w
        induction w using PolynomialModule.induction_linear with
        | zero => simp
        | add p q hp hq => simp only [map_add, hp, hq]
        | single k a => simp
      rw [← hcomp u, ← hcomp v, huv]
    apply hinj
    have hcomp2 : ∀ w : PolynomialModule K B,
        PolynomialModule.map K (e.toLinearEquiv.toLinearMap.restrictScalars K)
          (PolynomialModule.map K (e.toLinearEquiv.symm.toLinearMap.restrictScalars K) w) = w := by
      intro w
      induction w using PolynomialModule.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | single k b => simp
    rw [hcomp2, e.map_lprod']
    simp

end LeftSymmetricConformalEquiv

/-- Type wrapper equipping a left-symmetric conformal algebra $A$ with its sub-adjacent Lie
conformal algebra $g(A)$ (`[a_λ b] = a_λ b - b_{-∂-λ} a`). -/
@[ext]
structure SubAdjacentLie (A : Type*) where
  /-- Underlying element of $A$. -/
  val : A

namespace SubAdjacentLie

variable {K A : Type*}

instance [Zero A] : Zero (SubAdjacentLie A) := ⟨⟨0⟩⟩
instance [Inhabited A] : Inhabited (SubAdjacentLie A) := ⟨⟨default⟩⟩
instance [Add A] : Add (SubAdjacentLie A) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance [Neg A] : Neg (SubAdjacentLie A) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance [Sub A] : Sub (SubAdjacentLie A) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance [SMul ℕ A] : SMul ℕ (SubAdjacentLie A) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance [SMul ℤ A] : SMul ℤ (SubAdjacentLie A) := ⟨fun z x ↦ ⟨z • x.val⟩⟩
instance [SMul K A] : SMul K (SubAdjacentLie A) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
instance [CommRing K] [SMul K[X] A] : SMul K[X] (SubAdjacentLie A) := ⟨fun p x ↦ ⟨p • x.val⟩⟩

@[simp] theorem zero_val [Zero A] : (0 : SubAdjacentLie A).val = 0 := rfl
@[simp] theorem add_val [Add A] (x y : SubAdjacentLie A) : (x + y).val = x.val + y.val := rfl
@[simp] theorem neg_val [Neg A] (x : SubAdjacentLie A) : (-x).val = -x.val := rfl
@[simp] theorem sub_val [Sub A] (x y : SubAdjacentLie A) : (x - y).val = x.val - y.val := rfl
@[simp] theorem smul_val [SMul K A] (r : K) (x : SubAdjacentLie A) : (r • x).val = r • x.val := rfl
@[simp] theorem poly_smul_val [CommRing K] [SMul K[X] A] (p : K[X]) (x : SubAdjacentLie A) :
    (p • x).val = p • x.val := rfl

instance instAddCommGroup [AddCommGroup A] : AddCommGroup (SubAdjacentLie A) :=
  Function.Injective.addCommGroup SubAdjacentLie.val
    (fun x y h ↦ by cases x; cases y; cases h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleK [CommRing K] [AddCommGroup A] [Module K A] :
    Module K (SubAdjacentLie A) where
  one_smul x := by ext; exact one_smul _ _
  mul_smul r s x := by ext; exact mul_smul _ _ _
  smul_zero r := by ext; exact smul_zero _
  smul_add r x y := by ext; exact smul_add _ _ _
  add_smul r s x := by ext; exact add_smul _ _ _
  zero_smul x := by ext; exact zero_smul _ _

instance instModulePoly [CommRing K] [AddCommGroup A] [Module K[X] A] :
    Module K[X] (SubAdjacentLie A) where
  one_smul x := by ext; exact one_smul _ _
  mul_smul p q x := by ext; exact mul_smul _ _ _
  smul_zero p := by ext; exact smul_zero _
  smul_add p x y := by ext; exact smul_add _ _ _
  add_smul p q x := by ext; exact add_smul _ _ _
  zero_smul x := by ext; exact zero_smul _ _

instance instIsScalarTower [CommRing K] [AddCommGroup A] [Module K A] [Module K[X] A]
    [IsScalarTower K K[X] A] : IsScalarTower K K[X] (SubAdjacentLie A) where
  smul_assoc r p x := by ext; exact smul_assoc _ _ _

/-- Canonical $K[\partial]$-linear equivalence `SubAdjacentLie A ≃ₗ[K[X]] A`. -/
@[expose] def equiv (K A : Type*) [CommRing K] [AddCommGroup A] [Module K[X] A] :
    SubAdjacentLie A ≃ₗ[K[X]] A where
  toFun x := x.val
  invFun a := ⟨a⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem equiv_apply [CommRing K] [AddCommGroup A] [Module K[X] A] (x : SubAdjacentLie A) :
    equiv K A x = x.val := rfl

@[simp]
theorem equiv_symm_apply [CommRing K] [AddCommGroup A] [Module K[X] A] (a : A) :
    (equiv K A).symm a = ⟨a⟩ := rfl

instance [CommRing K] [AddCommGroup A] [Module K[X] A] [Module.Finite K[X] A] :
    Module.Finite K[X] (SubAdjacentLie A) :=
  Module.Finite.equiv (equiv K A).symm

instance [CommRing K] [AddCommGroup A] [Module K[X] A] [Module.Free K[X] A] :
    Module.Free K[X] (SubAdjacentLie A) :=
  Module.Free.of_equiv (equiv K A).symm

section Bracket

variable (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A] [Module K[X] A]
  [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A]

/-- The sub-adjacent Lie conformal bracket on `A`: `[a_λ b] = a_λ b - b_{-∂-λ} a`. -/
@[expose] def subAdjBracket : A →ₗ[K] A →ₗ[K] PolynomialModule K A where
  toFun a :=
    { toFun := fun b ↦
        LeftSymmetricConformalAlgebra.lprod a b -
          substNegShift K A (LeftSymmetricConformalAlgebra.lprod b a)
      map_add' := fun b₁ b₂ ↦ by
        simp only [map_add, LinearMap.add_apply]
        abel
      map_smul' := fun r b ↦ by
        simp only [RingHom.id_apply, map_smul, LinearMap.smul_apply, smul_sub] }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
    abel
  map_smul' r a := LinearMap.ext fun b ↦ by
    simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      map_smul, smul_sub]

@[simp]
theorem subAdjBracket_apply (a b : A) :
    subAdjBracket K A a b =
      LeftSymmetricConformalAlgebra.lprod a b -
        substNegShift K A (LeftSymmetricConformalAlgebra.lprod b a) := rfl

theorem subAdjBracket_partial_left (a b : A) :
    subAdjBracket K A ((Polynomial.X : K[X]) • a) b =
      -((Polynomial.X : K[X]) • subAdjBracket K A a b) := by
  simp only [subAdjBracket_apply, LeftSymmetricConformalAlgebra.lprod_partial_left,
    LeftSymmetricConformalAlgebra.lprod_partial_right, substNegShift_shiftMul]
  rw [smul_sub, neg_sub]
  abel

theorem subAdjBracket_partial_right (a b : A) :
    subAdjBracket K A a ((Polynomial.X : K[X]) • b) = shiftMul K A (subAdjBracket K A a b) := by
  simp only [subAdjBracket_apply, LeftSymmetricConformalAlgebra.lprod_partial_right,
    LeftSymmetricConformalAlgebra.lprod_partial_left, map_neg, substNegShift_X_smul, neg_neg,
    map_sub]

theorem subAdjBracket_skew (a b : A) :
    subAdjBracket K A a b = -substNegShift K A (subAdjBracket K A b a) := by
  simp only [subAdjBracket_apply, map_sub, substNegShift_substNegShift, neg_sub]

private lemma polySubst_evalMapAt_evalOnePolyAt_conformal {M N : Type*}
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
    {σ τ : Type*} (g : σ → MvPolynomial τ K[X])
    (p q : MvPolynomial σ K[X]) (F : N →ₗ[K] PolynomialModule K M)
    (hF : ∀ n, F ((Polynomial.X : K[X]) • n) = shiftMul K M (F n))
    (k : ℕ) (n : N) :
    polySubst K M g (evalMapAt K M σ p F (evalOnePolyAt K N σ q (PolynomialModule.single K k n))) =
      polyEndHom K M τ
          ((polySubstAlg K g (substPartial K (MvPolynomial.C Polynomial.X + p) q)) ^ k)
          (evalOnePolyAt K M τ (polySubstAlg K g p) (F n)) := by
  rw [evalMapAt_evalOnePolyAt_single_of_conformal K p q F hF, polySubst_polyEndHom, map_pow,
    polySubst_evalOnePolyAt]

private lemma polySubst_evalMapAt_evalOnePolyAt_anticonformal {M N : Type*}
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
    {σ τ : Type*} (g : σ → MvPolynomial τ K[X])
    (p q : MvPolynomial σ K[X]) (G : N →ₗ[K] PolynomialModule K M)
    (hG : ∀ n, G ((Polynomial.X : K[X]) • n) = -((Polynomial.X : K[X]) • G n))
    (k : ℕ) (n : N) :
    polySubst K M g (evalMapAt K M σ p G (evalOnePolyAt K N σ q (PolynomialModule.single K k n))) =
      polyEndHom K M τ ((polySubstAlg K g (substPartial K (-p) q)) ^ k)
        (evalOnePolyAt K M τ (polySubstAlg K g p) (G n)) := by
  rw [evalMapAt_evalOnePolyAt_single_of_anticonformal K p q G hG, polySubst_polyEndHom, map_pow,
    polySubst_evalOnePolyAt]

private lemma lprod_flip_anticonformal (c m : A) :
    (LeftSymmetricConformalAlgebra.lprod (K := K)).flip c ((Polynomial.X : K[X]) • m) =
      -((Polynomial.X : K[X]) • (LeftSymmetricConformalAlgebra.lprod (K := K)).flip c m) :=
  LeftSymmetricConformalAlgebra.lprod_partial_left m c

private lemma lprod_conformal (a m : A) :
    LeftSymmetricConformalAlgebra.lprod (K := K) a ((Polynomial.X : K[X]) • m) =
      shiftMul K A (LeftSymmetricConformalAlgebra.lprod a m) :=
  LeftSymmetricConformalAlgebra.lprod_partial_right a m

private lemma evalMapAt_subAdjBracket_expand (p : MvPolynomial (Fin 2) K[X]) (x : A)
    (P Q : PolynomialModule K A) (q : MvPolynomial (Fin 2) K[X]) :
    evalMapAt K A (Fin 2) p (subAdjBracket K A x)
        (evalOnePolyAt K A (Fin 2) q (P - substNegShift K A Q)) =
      evalMapAt K A (Fin 2) p (LeftSymmetricConformalAlgebra.lprod x)
          (evalOnePolyAt K A (Fin 2) q P) -
        evalMapAt K A (Fin 2) p (LeftSymmetricConformalAlgebra.lprod x)
          (evalOnePolyAt K A (Fin 2) (-MvPolynomial.C Polynomial.X - q) Q) -
        evalMapAt K A (Fin 2) (-MvPolynomial.C Polynomial.X - p)
          ((LeftSymmetricConformalAlgebra.lprod (K := K)).flip x)
          (evalOnePolyAt K A (Fin 2) q P) +
        evalMapAt K A (Fin 2) (-MvPolynomial.C Polynomial.X - p)
          ((LeftSymmetricConformalAlgebra.lprod (K := K)).flip x)
          (evalOnePolyAt K A (Fin 2) (-MvPolynomial.C Polynomial.X - q) Q) := by
  have hsub : subAdjBracket K A x =
      LeftSymmetricConformalAlgebra.lprod x -
        (substNegShift K A).comp ((LeftSymmetricConformalAlgebra.lprod (K := K)).flip x) := by
    ext y k; simp
  rw [hsub, evalMapAt_sub_left, evalMapAt_substNegShift]
  simp only [map_sub, evalOnePolyAt_substNegShift]
  abel

private lemma evalMapAt_subAdjBracket_flip_expand (p : MvPolynomial (Fin 2) K[X]) (z : A)
    (P Q : PolynomialModule K A) (q : MvPolynomial (Fin 2) K[X]) :
    evalMapAt K A (Fin 2) p ((subAdjBracket K A).flip z)
        (evalOnePolyAt K A (Fin 2) q (P - substNegShift K A Q)) =
      evalMapAt K A (Fin 2) p ((LeftSymmetricConformalAlgebra.lprod (K := K)).flip z)
          (evalOnePolyAt K A (Fin 2) q P) -
        evalMapAt K A (Fin 2) p ((LeftSymmetricConformalAlgebra.lprod (K := K)).flip z)
          (evalOnePolyAt K A (Fin 2) (-MvPolynomial.C Polynomial.X - q) Q) -
        evalMapAt K A (Fin 2) (-MvPolynomial.C Polynomial.X - p)
          (LeftSymmetricConformalAlgebra.lprod z) (evalOnePolyAt K A (Fin 2) q P) +
        evalMapAt K A (Fin 2) (-MvPolynomial.C Polynomial.X - p)
          (LeftSymmetricConformalAlgebra.lprod z)
          (evalOnePolyAt K A (Fin 2) (-MvPolynomial.C Polynomial.X - q) Q) := by
  have hsub : (subAdjBracket K A).flip z =
      (LeftSymmetricConformalAlgebra.lprod (K := K)).flip z -
        (substNegShift K A).comp (LeftSymmetricConformalAlgebra.lprod z) := by
    ext y k; simp
  rw [hsub, evalMapAt_sub_left, evalMapAt_substNegShift]
  simp only [map_sub, evalOnePolyAt_substNegShift]
  abel

theorem subAdjBracket_jacobi (a b c : A) :
    evalMapAt K A (Fin 2) (MvPolynomial.X 0) (subAdjBracket K A a)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (subAdjBracket K A b c)) =
      evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
          ((subAdjBracket K A).flip c)
          (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (subAdjBracket K A a b)) +
        evalMapAt K A (Fin 2) (MvPolynomial.X 1) (subAdjBracket K A b)
          (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (subAdjBracket K A a c)) := by
  let lp : A →ₗ[K] A →ₗ[K] PolynomialModule K A := LeftSymmetricConformalAlgebra.lprod (K := K)
  let x0 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 1
  let dX : MvPolynomial (Fin 2) K[X] := MvPolynomial.C Polynomial.X
  have hl := evalMapAt_subAdjBracket_expand K A x0 a (lp b c) (lp c b) x1
  have hr1 := evalMapAt_subAdjBracket_flip_expand K A (x0 + x1) c (lp a b) (lp b a) x0
  have hr2 := evalMapAt_subAdjBracket_expand K A x1 b (lp a c) (lp c a) x0
  have hflip1 :
      evalMapAt K A (Fin 2) (x0 + x1) (lp.flip c)
          (evalOnePolyAt K A (Fin 2) (-dX - x0) (lp b a)) =
        evalMapAt K A (Fin 2) (x0 + x1) (lp.flip c)
          (evalOnePolyAt K A (Fin 2) x1 (lp b a)) := by
    have hid := polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K MvPolynomial.X
      (x0 + x1) (-dX - x0) (x0 + x1) x1 (lp.flip c) (lprod_flip_anticonformal K A c)
      (by simp [x0, x1])
      (by
        dsimp only [x0, x1, dX]
        simp only [map_sub, map_neg, substPartial_C, substPartial_X, Polynomial.aeval_X,
          polySubstAlg_X, map_add]
        ring)
      (lp b a)
    simpa only [polySubst_X] using hid
  have hflip3 :
      evalMapAt K A (Fin 2) (-dX - x0 - x1) (lp c)
          (evalOnePolyAt K A (Fin 2) (-dX - x0) (lp b a)) =
        evalMapAt K A (Fin 2) (-dX - x0 - x1) (lp c)
          (evalOnePolyAt K A (Fin 2) x1 (lp b a)) := by
    have hid := polySubst_evalMapAt_evalOnePolyAt_conformal_eq K MvPolynomial.X
      (-dX - x0 - x1) (-dX - x0) (-dX - x0 - x1) x1 (lp c) (lprod_conformal K A c)
      (by simp [x0, x1, dX])
      (by
        dsimp only [x0, x1, dX]
        simp only [map_sub, map_neg, substPartial_C, substPartial_X, Polynomial.aeval_X,
          polySubstAlg_X, map_add]
        ring)
      (lp b a)
    simpa only [polySubst_X] using hid
  have hS1 :
      evalMapAt K A (Fin 2) (x0 + x1) (lp.flip c) (evalOnePolyAt K A (Fin 2) x0 (lp a b)) -
        evalMapAt K A (Fin 2) x0 (lp a) (evalOnePolyAt K A (Fin 2) x1 (lp b c)) -
        evalMapAt K A (Fin 2) (x0 + x1) (lp.flip c)
          (evalOnePolyAt K A (Fin 2) (-dX - x0) (lp b a)) +
        evalMapAt K A (Fin 2) x1 (lp b) (evalOnePolyAt K A (Fin 2) x0 (lp a c)) = 0 := by
    rw [hflip1]
    have h := sub_eq_zero.mpr (LeftSymmetricConformalAlgebra.lprod_assoc_symm (K := K) a b c)
    change evalMapAt K A (Fin 2) (x0 + x1) (lp.flip c) (evalOnePolyAt K A (Fin 2) x0 (lp a b)) -
        evalMapAt K A (Fin 2) x0 (lp a) (evalOnePolyAt K A (Fin 2) x1 (lp b c)) -
        (evalMapAt K A (Fin 2) (x0 + x1) (lp.flip c) (evalOnePolyAt K A (Fin 2) x1 (lp b a)) -
          evalMapAt K A (Fin 2) x1 (lp b) (evalOnePolyAt K A (Fin 2) x0 (lp a c))) = 0 at h
    rw [← h]; abel
  let g1 : Fin 2 → MvPolynomial (Fin 2) K[X] :=
    fun i ↦ if i = 0 then MvPolynomial.X 0 else -MvPolynomial.C Polynomial.X - MvPolynomial.X 0 -
      MvPolynomial.X 1
  have hg1_0 : polySubstAlg K g1 (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [g1]
  have hg1_1 : polySubstAlg K g1 (MvPolynomial.X 1) =
      -MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1 := by simp [g1]
  have hS2 :
      evalMapAt K A (Fin 2) (-dX - x1) (lp.flip b) (evalOnePolyAt K A (Fin 2) x0 (lp a c)) -
        evalMapAt K A (Fin 2) x0 (lp a) (evalOnePolyAt K A (Fin 2) (-dX - x1) (lp c b)) -
        evalMapAt K A (Fin 2) (-dX - x1) (lp.flip b)
          (evalOnePolyAt K A (Fin 2) (-dX - x0) (lp c a)) +
        evalMapAt K A (Fin 2) (-dX - x0 - x1) (lp c)
          (evalOnePolyAt K A (Fin 2) x0 (lp a b)) = 0 := by
    have h1 := polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K g1 (x0 + x1) x0
      (-dX - x1) x0 (lp.flip b) (lprod_flip_anticonformal K A b)
      (by dsimp only [x0, x1, dX]; rw [map_add, hg1_0, hg1_1]; ring) (by simp [x0, g1]) (lp a c)
    have h2 := polySubst_evalMapAt_evalOnePolyAt_conformal_eq K g1 x0 x1
      x0 (-dX - x1) (lp a) (lprod_conformal K A a) hg1_0
      (by
        dsimp only [x0, x1, dX]
        simp only [map_sub, map_neg, substPartial_C, substPartial_X, Polynomial.aeval_X,
          hg1_1]
        ring)
      (lp c b)
    have h3 := polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K g1 (x0 + x1) x1
      (-dX - x1) (-dX - x0) (lp.flip b) (lprod_flip_anticonformal K A b)
      (by dsimp only [x0, x1, dX]; rw [map_add, hg1_0, hg1_1]; ring)
      (by
        dsimp only [x0, x1, dX]
        simp only [map_sub, map_neg, substPartial_C, substPartial_X, Polynomial.aeval_X,
          hg1_1]
        ring)
      (lp c a)
    have h4 := polySubst_evalMapAt_evalOnePolyAt_conformal_eq K g1 x1 x0
      (-dX - x0 - x1) x0 (lp c) (lprod_conformal K A c) hg1_1
      (by simp [x0, g1]) (lp a b)
    have hs : polySubst K A g1
        (evalMapAt K A (Fin 2) (x0 + x1) (lp.flip b) (evalOnePolyAt K A (Fin 2) x0 (lp a c)) -
          evalMapAt K A (Fin 2) x0 (lp a) (evalOnePolyAt K A (Fin 2) x1 (lp c b)) -
          (evalMapAt K A (Fin 2) (x0 + x1) (lp.flip b) (evalOnePolyAt K A (Fin 2) x1 (lp c a)) -
            evalMapAt K A (Fin 2) x1 (lp c) (evalOnePolyAt K A (Fin 2) x0 (lp a b)))) = 0 := by
      rw [LeftSymmetricConformalAlgebra.lprod_assoc_symm (K := K) a c b, sub_self, map_zero]
    simp only [map_sub, h1, h2, h3, h4] at hs
    rw [← hs]; abel
  let g2 : Fin 2 → MvPolynomial (Fin 2) K[X] :=
    fun i ↦ if i = 0 then MvPolynomial.X 1 else -MvPolynomial.C Polynomial.X - MvPolynomial.X 0 -
      MvPolynomial.X 1
  have hg2_0 : polySubstAlg K g2 (MvPolynomial.X 0) = MvPolynomial.X 1 := by simp [g2]
  have hg2_1 : polySubstAlg K g2 (MvPolynomial.X 1) =
      -MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1 := by simp [g2]
  have hS3 :
      evalMapAt K A (Fin 2) (-dX - x0) (lp.flip a) (evalOnePolyAt K A (Fin 2) x1 (lp b c)) -
        evalMapAt K A (Fin 2) x1 (lp b) (evalOnePolyAt K A (Fin 2) (-dX - x0) (lp c a)) -
        evalMapAt K A (Fin 2) (-dX - x0) (lp.flip a)
          (evalOnePolyAt K A (Fin 2) (-dX - x1) (lp c b)) +
        evalMapAt K A (Fin 2) (-dX - x0 - x1) (lp c)
          (evalOnePolyAt K A (Fin 2) x1 (lp b a)) = 0 := by
    have h1 := polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K g2 (x0 + x1) x0
      (-dX - x0) x1 (lp.flip a) (lprod_flip_anticonformal K A a)
      (by dsimp only [x0, x1, dX]; rw [map_add, hg2_0, hg2_1]; ring)
      (by simp [x0, x1, g2]) (lp b c)
    have h2 := polySubst_evalMapAt_evalOnePolyAt_conformal_eq K g2 x0 x1
      x1 (-dX - x0) (lp b) (lprod_conformal K A b) hg2_0
      (by
        dsimp only [x0, x1, dX]
        simp only [map_sub, map_neg, substPartial_C, substPartial_X, Polynomial.aeval_X,
          hg2_1]
        ring)
      (lp c a)
    have h3 := polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K g2 (x0 + x1) x1
      (-dX - x0) (-dX - x1) (lp.flip a) (lprod_flip_anticonformal K A a)
      (by dsimp only [x0, x1, dX]; rw [map_add, hg2_0, hg2_1]; ring)
      (by
        dsimp only [x0, x1, dX]
        simp only [map_sub, map_neg, substPartial_C, substPartial_X, Polynomial.aeval_X,
          hg2_1]
        ring)
      (lp c b)
    have h4 := polySubst_evalMapAt_evalOnePolyAt_conformal_eq K g2 x1 x0
      (-dX - x0 - x1) x1 (lp c) (lprod_conformal K A c) hg2_1
      (by simp [x0, x1, g2]) (lp b a)
    have hs : polySubst K A g2
        (evalMapAt K A (Fin 2) (x0 + x1) (lp.flip a) (evalOnePolyAt K A (Fin 2) x0 (lp b c)) -
          evalMapAt K A (Fin 2) x0 (lp b) (evalOnePolyAt K A (Fin 2) x1 (lp c a)) -
          (evalMapAt K A (Fin 2) (x0 + x1) (lp.flip a) (evalOnePolyAt K A (Fin 2) x1 (lp c b)) -
            evalMapAt K A (Fin 2) x1 (lp c) (evalOnePolyAt K A (Fin 2) x0 (lp b a)))) = 0 := by
      rw [LeftSymmetricConformalAlgebra.lprod_assoc_symm (K := K) b c a, sub_self, map_zero]
    simp only [map_sub, h1, h2, h3, h4] at hs
    rw [← hs]; abel
  apply sub_eq_zero.mp
  change evalMapAt K A (Fin 2) x0 (subAdjBracket K A a)
      (evalOnePolyAt K A (Fin 2) x1 (subAdjBracket K A b c)) -
    (evalMapAt K A (Fin 2) (x0 + x1) ((subAdjBracket K A).flip c)
      (evalOnePolyAt K A (Fin 2) x0 (subAdjBracket K A a b)) +
      evalMapAt K A (Fin 2) x1 (subAdjBracket K A b)
        (evalOnePolyAt K A (Fin 2) x0 (subAdjBracket K A a c))) = 0
  simp only [subAdjBracket_apply]
  rw [hl, hr1, hr2]
  have hnorm : -dX - (x0 + x1) = -dX - x0 - x1 := by ring
  dsimp only [lp, x0, x1, dX] at hflip3 hS1 hS2 hS3 hnorm ⊢
  rw [hnorm, hflip3]
  have hzero :
      -(evalMapAt K A (Fin 2) (x0 + x1) (lp.flip c) (evalOnePolyAt K A (Fin 2) x0 (lp a b)) -
            evalMapAt K A (Fin 2) x0 (lp a) (evalOnePolyAt K A (Fin 2) x1 (lp b c)) -
            evalMapAt K A (Fin 2) (x0 + x1) (lp.flip c)
              (evalOnePolyAt K A (Fin 2) (-dX - x0) (lp b a)) +
            evalMapAt K A (Fin 2) x1 (lp b) (evalOnePolyAt K A (Fin 2) x0 (lp a c))) +
        (evalMapAt K A (Fin 2) (-dX - x1) (lp.flip b) (evalOnePolyAt K A (Fin 2) x0 (lp a c)) -
            evalMapAt K A (Fin 2) x0 (lp a) (evalOnePolyAt K A (Fin 2) (-dX - x1) (lp c b)) -
            evalMapAt K A (Fin 2) (-dX - x1) (lp.flip b)
              (evalOnePolyAt K A (Fin 2) (-dX - x0) (lp c a)) +
            evalMapAt K A (Fin 2) (-dX - x0 - x1) (lp c) (evalOnePolyAt K A (Fin 2) x0 (lp a b))) -
        (evalMapAt K A (Fin 2) (-dX - x0) (lp.flip a) (evalOnePolyAt K A (Fin 2) x1 (lp b c)) -
            evalMapAt K A (Fin 2) x1 (lp b) (evalOnePolyAt K A (Fin 2) (-dX - x0) (lp c a)) -
            evalMapAt K A (Fin 2) (-dX - x0) (lp.flip a)
              (evalOnePolyAt K A (Fin 2) (-dX - x1) (lp c b)) +
            evalMapAt K A (Fin 2) (-dX - x0 - x1) (lp c) (evalOnePolyAt K A (Fin 2) x1 (lp b a))) =
      0 := by rw [hS1, hS2, hS3]; abel
  rw [← hzero]
  dsimp only [lp, x0, x1, dX]
  abel

end Bracket

section Instance

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A] [Module K[X] A]
  [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A]

/-- The sub-adjacent Lie conformal algebra $g(A)$ of a left-symmetric conformal algebra $A$. -/
instance instLieConformalAlgebra : LieConformalAlgebra K (SubAdjacentLie A) where
  bracket :=
    { toFun := fun a ↦
        { toFun := fun b ↦
            PolynomialModule.map K ((equiv K A).symm.toLinearMap.restrictScalars K)
              (subAdjBracket K A a.val b.val)
          map_add' := fun b₁ b₂ ↦ by simp only [add_val, map_add]
          map_smul' := fun r b ↦ by simp only [RingHom.id_apply, smul_val, map_smul] }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ by simp only [add_val, map_add,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
      map_smul' := fun r a ↦ LinearMap.ext fun b ↦ by simp only [RingHom.id_apply, smul_val,
        map_smul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply] }
  bracket_partial_left a b := by
    change PolynomialModule.map K _ (subAdjBracket K A ((Polynomial.X : K[X]) • a.val) b.val) =
      -((Polynomial.X : K[X]) • PolynomialModule.map K _ (subAdjBracket K A a.val b.val))
    rw [subAdjBracket_partial_left, map_neg, PolynomialModule.map_smul, Algebra.algebraMap_self,
      Polynomial.map_id]
  bracket_partial_right a b := by
    change PolynomialModule.map K _ (subAdjBracket K A a.val ((Polynomial.X : K[X]) • b.val)) =
      shiftMul K (SubAdjacentLie A) (PolynomialModule.map K _ (subAdjBracket K A a.val b.val))
    rw [subAdjBracket_partial_right]
    have hshift : ∀ P : PolynomialModule K A,
        PolynomialModule.map K ((equiv K A).symm.toLinearMap.restrictScalars K) (shiftMul K A P) =
          shiftMul K (SubAdjacentLie A)
            (PolynomialModule.map K ((equiv K A).symm.toLinearMap.restrictScalars K) P) := by
      intro P
      rw [shiftMul_apply, map_add, shiftMul_apply, PolynomialModule.map_smul,
        Algebra.algebraMap_self, Polynomial.map_id]
      congr 1
      induction P using PolynomialModule.induction_linear with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | single k m => simp [partialPolyMap_single]
    exact hshift _
  bracket_skew a b := by
    change PolynomialModule.map K _ (subAdjBracket K A a.val b.val) =
      -substNegShift K (SubAdjacentLie A) (PolynomialModule.map K _ (subAdjBracket K A b.val a.val))
    rw [subAdjBracket_skew, map_neg, substNegShift_comp_map]
  bracket_jacobi a b c := by
    let e : A →ₗ[K[X]] SubAdjacentLie A := (equiv K A).symm.toLinearMap
    let hM : A →ₗ[K] SubAdjacentLie A := e.restrictScalars K
    let br : SubAdjacentLie A →ₗ[K] SubAdjacentLie A →ₗ[K] PolynomialModule K (SubAdjacentLie A) :=
      { toFun := fun x ↦
          { toFun := fun y ↦ PolynomialModule.map K hM (subAdjBracket K A x.val y.val)
            map_add' := fun y₁ y₂ ↦ by simp only [add_val, map_add]
            map_smul' := fun r y ↦ by simp only [RingHom.id_apply, smul_val, map_smul] }
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp only [add_val, map_add,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by simp only [RingHom.id_apply, smul_val,
          map_smul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply] }
    have hlt := congrArg (LinearMap.lTensor (MvPolynomial (Fin 2) K) hM)
      (subAdjBracket_jacobi K A a.val b.val c.val)
    have hF1 : ∀ (x : SubAdjacentLie A) (y : A),
        PolynomialModule.map K hM (subAdjBracket K A x.val y) = br x (e y) := fun _ _ ↦ rfl
    have hFflip : ∀ (z : SubAdjacentLie A) (y : A),
        PolynomialModule.map K hM ((subAdjBracket K A).flip z.val y) =
          br.flip z (e y) := fun _ _ ↦ rfl
    rw [map_add] at hlt
    rw [evalMapAt_lTensor K hM e _ _ _ (hF1 a) _, evalOnePolyAt_map K A (Fin 2) e,
      evalMapAt_lTensor K hM e _ _ _ (hFflip c) _, evalOnePolyAt_map K A (Fin 2) e,
      evalMapAt_lTensor K hM e _ _ _ (hF1 b) _, evalOnePolyAt_map K A (Fin 2) e] at hlt
    exact hlt

end Instance

end SubAdjacentLie

/-- Transport a `LeftSymmetricConformalAlgebra` structure backward across a $K[\partial]$-linear
equivalence. -/
@[instance_reducible]
def LeftSymmetricConformalAlgebra.ofEquiv {K A B : Type*} [CommRing K]
    [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
    [AddCommGroup B] [Module K B] [Module K[X] B] [IsScalarTower K K[X] B]
    (instA : LeftSymmetricConformalAlgebra K A) (e : B ≃ₗ[K[X]] A) :
    LeftSymmetricConformalAlgebra K B :=
  let eK : B →ₗ[K] A := e.toLinearMap.restrictScalars K
  let eSymmK : A →ₗ[K] B := e.symm.toLinearMap.restrictScalars K
  let lp' : B →ₗ[K] B →ₗ[K] PolynomialModule K B :=
    { toFun := fun b₁ ↦
        (PolynomialModule.map K eSymmK).comp ((instA.lprod (e b₁)).comp eK)
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        have hx : e (r • x) = r • e x := eK.map_smul r x
        simp only [RingHom.id_apply, LinearMap.comp_apply, hx, map_smul, LinearMap.smul_apply] }
  { lprod := lp'
    lprod_partial_left := fun x y ↦ by
      have hX : e ((Polynomial.X : K[X]) • x) = (Polynomial.X : K[X]) • e x := e.map_smul _ _
      change PolynomialModule.map K eSymmK (instA.lprod (e ((Polynomial.X : K[X]) • x)) (e y)) =
        -((Polynomial.X : K[X]) • PolynomialModule.map K eSymmK (instA.lprod (e x) (e y)))
      rw [hX, instA.lprod_partial_left, map_neg, PolynomialModule.map_smul,
        Algebra.algebraMap_self, Polynomial.map_id]
    lprod_partial_right := fun x y ↦ by
      have hX : e ((Polynomial.X : K[X]) • y) = (Polynomial.X : K[X]) • e y := e.map_smul _ _
      change PolynomialModule.map K eSymmK (instA.lprod (e x) (e ((Polynomial.X : K[X]) • y))) =
        shiftMul K B (PolynomialModule.map K eSymmK (instA.lprod (e x) (e y)))
      rw [hX, instA.lprod_partial_right, shiftMul_apply, map_add, shiftMul_apply,
        PolynomialModule.map_smul, Algebra.algebraMap_self, Polynomial.map_id]
      congr 1
      induction instA.lprod (e x) (e y) using PolynomialModule.induction_linear with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | single k m => simp [partialPolyMap_single, eSymmK]
    lprod_assoc_symm := fun x y z ↦ by
      have hlt := congrArg (LinearMap.lTensor (MvPolynomial (Fin 2) K) eSymmK)
        (instA.lprod_assoc_symm (e x) (e y) (e z))
      have hF1 : ∀ (u : B) (a : A),
          PolynomialModule.map K eSymmK (instA.lprod (e u) a) =
            lp' u (e.symm.toLinearMap a) := fun u a ↦ by
        change PolynomialModule.map K eSymmK (instA.lprod (e u) a) =
          PolynomialModule.map K eSymmK (instA.lprod (e u) (e (e.symm a)))
        rw [e.apply_symm_apply]
      have hFflip : ∀ (w : B) (a : A),
          PolynomialModule.map K eSymmK (instA.lprod.flip (e w) a) =
            lp'.flip w (e.symm.toLinearMap a) := fun w a ↦ by
        change PolynomialModule.map K eSymmK (instA.lprod a (e w)) =
          PolynomialModule.map K eSymmK (instA.lprod (e (e.symm a)) (e w))
        rw [e.apply_symm_apply]
      rw [map_sub, map_sub,
        evalMapAt_lTensor K eSymmK e.symm.toLinearMap _ _ _ (hFflip z),
        evalOnePolyAt_map K A (Fin 2) e.symm.toLinearMap,
        evalMapAt_lTensor K eSymmK e.symm.toLinearMap _ _ _ (hF1 x),
        evalOnePolyAt_map K A (Fin 2) e.symm.toLinearMap,
        evalMapAt_lTensor K eSymmK e.symm.toLinearMap _ _ _ (hFflip z),
        evalOnePolyAt_map K A (Fin 2) e.symm.toLinearMap,
        evalMapAt_lTensor K eSymmK e.symm.toLinearMap _ _ _ (hF1 y),
        evalOnePolyAt_map K A (Fin 2) e.symm.toLinearMap] at hlt
      exact hlt }

@[simp]
theorem LeftSymmetricConformalAlgebra.ofEquiv_lprod {K A B : Type*} [CommRing K]
    [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
    [AddCommGroup B] [Module K B] [Module K[X] B] [IsScalarTower K K[X] B]
    (instA : LeftSymmetricConformalAlgebra K A) (e : B ≃ₗ[K[X]] A) (x y : B) :
    (LeftSymmetricConformalAlgebra.ofEquiv instA e).lprod x y =
      PolynomialModule.map K (e.symm.toLinearMap.restrictScalars K)
        (instA.lprod (e x) (e y)) := by rfl

end LeftSymmetricConformal

end Papers.arxiv_2210_00466
