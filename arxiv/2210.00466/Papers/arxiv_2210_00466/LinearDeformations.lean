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

public import Papers.arxiv_2210_00466.ConformalAlgebra

/-!
# Conformal 2-Cochains and Linear Deformations of Left-Symmetric Conformal Algebras

This module formalizes the foundations of Section 4 of Zhao and Hou
(*The cohomology of left-symmetric conformal algebra and its applications*, `arXiv:2210.00466`):

1. **Conformal $2$-cochains, coboundaries, and second cohomology**: `LeftSymmTwoCochain`
   ($C^2(A, M)$), `LieTwoCochain` ($C^2_{\mathrm{Lie}}(R, M)$), `leftSymmCoboundaryOne`
   ($\delta N$), `LeftSymmTwoCochain.toLieTwoCochain`, `leftSymmAssocCross`,
   `IsLeftSymmTwoCocycle`, `leftSymmCoboundaryOne_isCocycle`, `LeftSymmTwoCocycle`,
   `LeftSymmTwoCoboundarySubmodule`, and `LeftSymmSecondCohomology` ($H^2(A, A)$).
2. **Formal linear deformation space**: `DeformSpace` ($A[t]$ over $K[t]$ with coefficientwise
   $K[t][\partial]$-action `deformPartialEnd`), `constDeform`, `coeffDeform`, `liftPolyMod`,
   `extendPolyLinear`, `liftBilin`, and `mkDeformPolyLinear`.
3. **Linear deformations (Definition 4.1)**: `linearDeformBilin`, `IsLinearDeformation`, and
   `deformedLeftSymmAlg`.

## Main declarations

- `Papers.arxiv_2210_00466.LeftSymmTwoCochain`, `Papers.arxiv_2210_00466.LieTwoCochain`,
  `Papers.arxiv_2210_00466.leftSymmCoboundaryOne`,
  `Papers.arxiv_2210_00466.LeftSymmTwoCochain.toLieTwoCochain`
- `Papers.arxiv_2210_00466.leftSymmAssocCross`, `Papers.arxiv_2210_00466.IsLeftSymmTwoCocycle`,
  `Papers.arxiv_2210_00466.leftSymmCoboundaryOne_isCocycle`,
  `Papers.arxiv_2210_00466.LeftSymmTwoCocycle`,
  `Papers.arxiv_2210_00466.LeftSymmTwoCoboundarySubmodule`,
  `Papers.arxiv_2210_00466.LeftSymmSecondCohomology`
- `Papers.arxiv_2210_00466.DeformSpace`, `Papers.arxiv_2210_00466.DeformSpace.constDeform`,
  `Papers.arxiv_2210_00466.DeformSpace.coeffDeform`,
  `Papers.arxiv_2210_00466.DeformSpace.deformPartialEnd`
- `Papers.arxiv_2210_00466.liftPolyMod`, `Papers.arxiv_2210_00466.extendPolyLinear`,
  `Papers.arxiv_2210_00466.liftBilin`, `Papers.arxiv_2210_00466.mkDeformPolyLinear`
- `Papers.arxiv_2210_00466.linearDeformBilin`, `Papers.arxiv_2210_00466.IsLinearDeformation`,
  `Papers.arxiv_2210_00466.deformedLeftSymmAlg`
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section TwoCochains

private lemma polyMap_id {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (P : PolynomialModule R M) : PolynomialModule.map R LinearMap.id P = P := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single k m => simp

private lemma polyMap_zero_lin {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (Q : PolynomialModule R M) : PolynomialModule.map R (0 : M →ₗ[R] N) Q = 0 := by
  induction Q using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | single k m => simp

private lemma polyMap_add_lin {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f g : M →ₗ[R] N) (Q : PolynomialModule R M) :
    PolynomialModule.map R (f + g) Q =
      PolynomialModule.map R f Q + PolynomialModule.map R g Q := by
  induction Q using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]; abel
  | single k m => simp only [PolynomialModule.map_single, LinearMap.add_apply,
      PolynomialModule.single_add]

private lemma polyMap_smul_lin {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (r : R) (f : M →ₗ[R] N) (Q : PolynomialModule R M) :
    PolynomialModule.map R (r • f) Q = r • PolynomialModule.map R f Q := by
  induction Q using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq, smul_add]
  | single k m => simp only [PolynomialModule.map_single, LinearMap.smul_apply,
      PolynomialModule.single_smul]

/-- A $K[\partial]$-linear map commutes with `shiftMul` on polynomial modules. -/
theorem polyMap_shiftMul {K M N : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
    (f : M →ₗ[K[X]] N) (P : PolynomialModule K M) :
    PolynomialModule.map K (f.restrictScalars K) (shiftMul K M P) =
      shiftMul K N (PolynomialModule.map K (f.restrictScalars K) P) := by
  rw [shiftMul_apply, map_add, shiftMul_apply, PolynomialModule.map_smul,
    Algebra.algebraMap_self, Polynomial.map_id]
  congr 1
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single k m =>
    simp only [partialPolyMap_single, PolynomialModule.map_single, LinearMap.coe_restrictScalars,
      f.map_smul]

private lemma polyMap_X_smul {K M N : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (f : M →ₗ[K] N) (P : PolynomialModule K M) :
    PolynomialModule.map K f ((Polynomial.X : K[X]) • P) =
      (Polynomial.X : K[X]) • PolynomialModule.map K f P := by
  rw [PolynomialModule.map_smul, Algebra.algebraMap_self, Polynomial.map_id]

/-- A conformal $2$-cochain $\omega \in C^2(A, M) = \mathrm{CHom}(A \otimes A, M)$, i.e., a
$K$-bilinear map $\omega_\lambda : A \otimes A \to M[\lambda]$ satisfying
$\omega_\lambda(\partial a, b) = -\lambda \omega_\lambda(a, b)$ and
$\omega_\lambda(a, \partial b) = (\partial + \lambda)\omega_\lambda(a, b)$. -/
structure LeftSymmTwoCochain (K A M : Type*) [CommRing K]
    [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M] where
  /-- Underlying $K$-bilinear $\lambda$-map. -/
  toBilin : A →ₗ[K] A →ₗ[K] PolynomialModule K M
  /-- Left sesquilinearity $\omega_\lambda(\partial a, b) = -\lambda \omega_\lambda(a, b)$. -/
  map_partial_left' (a b : A) :
    toBilin ((Polynomial.X : K[X]) • a) b = -((Polynomial.X : K[X]) • toBilin a b)
  /-- Right sesquilinearity $\omega_\lambda(a, \partial b) =
  (\partial + \lambda)\omega_\lambda(a, b)$. -/
  map_partial_right' (a b : A) :
    toBilin a ((Polynomial.X : K[X]) • b) = shiftMul K M (toBilin a b)

namespace LeftSymmTwoCochain

variable {K A M : Type*} [CommRing K]
  [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]

instance instFunLike :
    FunLike (LeftSymmTwoCochain K A M) A (A →ₗ[K] PolynomialModule K M) where
  coe ω := ω.toBilin
  coe_injective ω₁ ω₂ h := by cases ω₁; cases ω₂; congr 1; exact LinearMap.ext (congrFun h)

@[ext]
theorem ext {ω₁ ω₂ : LeftSymmTwoCochain K A M} (h : ∀ a b, ω₁ a b = ω₂ a b) : ω₁ = ω₂ :=
  DFunLike.ext ω₁ ω₂ fun a ↦ LinearMap.ext (h a)

@[simp]
theorem toBilin_apply (ω : LeftSymmTwoCochain K A M) (a b : A) : ω.toBilin a b = ω a b := rfl
@[simp] theorem map_zero_left (ω : LeftSymmTwoCochain K A M) (b : A) : ω 0 b = 0 := by
  rw [← toBilin_apply, map_zero, LinearMap.zero_apply]
@[simp] theorem map_zero_right (ω : LeftSymmTwoCochain K A M) (a : A) : ω a 0 = 0 := (ω a).map_zero
@[simp] theorem map_add_left (ω : LeftSymmTwoCochain K A M) (a₁ a₂ b : A) :
    ω (a₁ + a₂) b = ω a₁ b + ω a₂ b := by rw [← toBilin_apply, map_add, LinearMap.add_apply]; rfl
@[simp] theorem map_add_right (ω : LeftSymmTwoCochain K A M) (a b₁ b₂ : A) :
    ω a (b₁ + b₂) = ω a b₁ + ω a b₂ := (ω a).map_add b₁ b₂
@[simp] theorem map_sub_left (ω : LeftSymmTwoCochain K A M) (a₁ a₂ b : A) :
    ω (a₁ - a₂) b = ω a₁ b - ω a₂ b := by rw [← toBilin_apply, map_sub, LinearMap.sub_apply]; rfl
@[simp] theorem map_sub_right (ω : LeftSymmTwoCochain K A M) (a b₁ b₂ : A) :
    ω a (b₁ - b₂) = ω a b₁ - ω a b₂ := (ω a).map_sub b₁ b₂
@[simp] theorem map_neg_left (ω : LeftSymmTwoCochain K A M) (a b : A) : ω (-a) b = -ω a b := by
  rw [← toBilin_apply, map_neg, LinearMap.neg_apply]; rfl
@[simp] theorem map_neg_right (ω : LeftSymmTwoCochain K A M) (a b : A) : ω a (-b) = -ω a b :=
  (ω a).map_neg b
@[simp] theorem map_smul_left (ω : LeftSymmTwoCochain K A M) (r : K) (a b : A) :
    ω (r • a) b = r • ω a b := by rw [← toBilin_apply, map_smul, LinearMap.smul_apply]; rfl
theorem map_smul_right (ω : LeftSymmTwoCochain K A M) (r : K) (a b : A) :
    ω a (r • b) = r • ω a b := (ω a).map_smul r b
@[simp] theorem map_partial_left (ω : LeftSymmTwoCochain K A M) (a b : A) :
    ω ((Polynomial.X : K[X]) • a) b = -((Polynomial.X : K[X]) • ω a b) := ω.map_partial_left' a b
@[simp] theorem map_partial_right (ω : LeftSymmTwoCochain K A M) (a b : A) :
    ω a ((Polynomial.X : K[X]) • b) = shiftMul K M (ω a b) := ω.map_partial_right' a b

instance instZero : Zero (LeftSymmTwoCochain K A M) :=
  ⟨⟨0, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩
@[simp] theorem zero_apply (a b : A) : (0 : LeftSymmTwoCochain K A M) a b = 0 := rfl

instance instAdd : Add (LeftSymmTwoCochain K A M) :=
  ⟨fun ω₁ ω₂ ↦ ⟨ω₁.toBilin + ω₂.toBilin,
    fun a b ↦ by
      simp only [LinearMap.add_apply, toBilin_apply, map_partial_left, smul_add, neg_add_rev]
      abel,
    fun a b ↦ by simp only [LinearMap.add_apply, toBilin_apply, map_partial_right, map_add]⟩⟩
@[simp] theorem add_apply (ω₁ ω₂ : LeftSymmTwoCochain K A M) (a b : A) :
    (ω₁ + ω₂) a b = ω₁ a b + ω₂ a b := rfl

instance instNeg : Neg (LeftSymmTwoCochain K A M) :=
  ⟨fun ω ↦ ⟨-ω.toBilin,
    fun a b ↦ by simp only [LinearMap.neg_apply, toBilin_apply, map_partial_left, smul_neg],
    fun a b ↦ by simp only [LinearMap.neg_apply, toBilin_apply, map_partial_right, map_neg]⟩⟩
@[simp] theorem neg_apply (ω : LeftSymmTwoCochain K A M) (a b : A) : (-ω) a b = -ω a b := rfl

instance instSub : Sub (LeftSymmTwoCochain K A M) :=
  ⟨fun ω₁ ω₂ ↦ ⟨ω₁.toBilin - ω₂.toBilin,
    fun a b ↦ by
      simp only [LinearMap.sub_apply, toBilin_apply, map_partial_left, smul_sub, neg_sub]
      abel,
    fun a b ↦ by simp only [LinearMap.sub_apply, toBilin_apply, map_partial_right, map_sub]⟩⟩
@[simp] theorem sub_apply (ω₁ ω₂ : LeftSymmTwoCochain K A M) (a b : A) :
    (ω₁ - ω₂) a b = ω₁ a b - ω₂ a b := rfl

instance instSMulNat : SMul ℕ (LeftSymmTwoCochain K A M) :=
  ⟨fun n ω ↦ ⟨n • ω.toBilin,
    fun a b ↦ by
      simp only [LinearMap.smul_apply, toBilin_apply, map_partial_left,
        ← Nat.cast_smul_eq_nsmul K, smul_neg, smul_comm (n : K)],
    fun a b ↦ by simp only [LinearMap.smul_apply, toBilin_apply, map_partial_right, map_nsmul]⟩⟩

instance instSMulInt : SMul ℤ (LeftSymmTwoCochain K A M) :=
  ⟨fun z ω ↦ ⟨z • ω.toBilin,
    fun a b ↦ by
      simp only [LinearMap.smul_apply, toBilin_apply, map_partial_left,
        ← Int.cast_smul_eq_zsmul K, smul_neg, smul_comm (z : K)],
    fun a b ↦ by simp only [LinearMap.smul_apply, toBilin_apply, map_partial_right, map_zsmul]⟩⟩

instance instAddCommGroup : AddCommGroup (LeftSymmTwoCochain K A M) :=
  Function.Injective.addCommGroup LeftSymmTwoCochain.toBilin
    (fun ω₁ ω₂ h ↦ by cases ω₁; cases ω₂; cases h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instSMulK : SMul K (LeftSymmTwoCochain K A M) :=
  ⟨fun r ω ↦ ⟨r • ω.toBilin,
    fun a b ↦ by
      simp only [LinearMap.smul_apply, toBilin_apply, map_partial_left, smul_neg,
        smul_comm r (Polynomial.X : K[X])],
    fun a b ↦ by simp only [LinearMap.smul_apply, toBilin_apply, map_partial_right, map_smul]⟩⟩

instance instModuleK : Module K (LeftSymmTwoCochain K A M) :=
  Function.Injective.module K
    { toFun := LeftSymmTwoCochain.toBilin, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun ω₁ ω₂ h ↦ by cases ω₁; cases ω₂; cases h; rfl)
    (fun _ _ ↦ rfl)

@[simp] theorem smul_apply (r : K) (ω : LeftSymmTwoCochain K A M) (a b : A) :
    (r • ω) a b = r • ω a b := rfl

/-- Construct a `LeftSymmetricConformalAlgebra` on `A` from a `LeftSymmTwoCochain K A A`
satisfying left-symmetry of the conformal associator (Eq. (8), `main.tex:463`). -/
@[expose, instance_reducible]
def toLeftSymmetricConformalAlgebra (ω : LeftSymmTwoCochain K A A)
    (hassoc : ∀ a b c : A,
      evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (ω.toBilin.flip c)
          (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (ω a b)) -
        evalMapAt K A (Fin 2) (MvPolynomial.X 0) (ω a)
          (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (ω b c)) =
        evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (ω.toBilin.flip c)
          (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (ω b a)) -
        evalMapAt K A (Fin 2) (MvPolynomial.X 1) (ω b)
          (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (ω a c))) :
    LeftSymmetricConformalAlgebra K A where
  lprod := ω.toBilin
  lprod_partial_left := ω.map_partial_left
  lprod_partial_right := ω.map_partial_right
  lprod_assoc_symm := hassoc

end LeftSymmTwoCochain

/-- A Lie conformal $2$-cochain
$\omega \in C^2_{\mathrm{Lie}}(R, M) = \mathrm{CHom}(R^{\otimes 2}, M)$,
adding skew-symmetry $\omega_\lambda(a, b) = -\omega_{-\partial - \lambda}(b, a)$ to conformal
sesquilinearity. -/
structure LieTwoCochain (K R M : Type*) [CommRing K]
    [AddCommGroup R] [Module K R] [Module K[X] R] [IsScalarTower K K[X] R]
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M] where
  /-- Underlying $K$-bilinear $\lambda$-map. -/
  toBilin : R →ₗ[K] R →ₗ[K] PolynomialModule K M
  /-- Left sesquilinearity $\omega_\lambda(\partial a, b) = -\lambda \omega_\lambda(a, b)$. -/
  map_partial_left' (a b : R) :
    toBilin ((Polynomial.X : K[X]) • a) b = -((Polynomial.X : K[X]) • toBilin a b)
  /-- Right sesquilinearity $\omega_\lambda(a, \partial b) =
  (\partial + \lambda)\omega_\lambda(a, b)$. -/
  map_partial_right' (a b : R) :
    toBilin a ((Polynomial.X : K[X]) • b) = shiftMul K M (toBilin a b)
  /-- Skew-symmetry $\omega_\lambda(a, b) = -\omega_{-\partial - \lambda}(b, a)$. -/
  map_skew' (a b : R) : toBilin a b = -substNegShift K M (toBilin b a)

namespace LieTwoCochain

variable {K R M : Type*} [CommRing K]
  [AddCommGroup R] [Module K R] [Module K[X] R] [IsScalarTower K K[X] R]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]

/-- View a Lie conformal $2$-cochain as a `LeftSymmTwoCochain`. -/
def toLeftSymmTwoCochain (ω : LieTwoCochain K R M) : LeftSymmTwoCochain K R M where
  toBilin := ω.toBilin
  map_partial_left' := ω.map_partial_left'
  map_partial_right' := ω.map_partial_right'

instance instFunLike :
    FunLike (LieTwoCochain K R M) R (R →ₗ[K] PolynomialModule K M) where
  coe ω := ω.toBilin
  coe_injective ω₁ ω₂ h := by cases ω₁; cases ω₂; congr 1; exact LinearMap.ext (congrFun h)

@[ext]
theorem ext {ω₁ ω₂ : LieTwoCochain K R M} (h : ∀ a b, ω₁ a b = ω₂ a b) : ω₁ = ω₂ :=
  DFunLike.ext ω₁ ω₂ fun a ↦ LinearMap.ext (h a)

@[simp]
theorem toBilin_apply (ω : LieTwoCochain K R M) (a b : R) : ω.toBilin a b = ω a b := rfl
@[simp] theorem map_partial_left (ω : LieTwoCochain K R M) (a b : R) :
    ω ((Polynomial.X : K[X]) • a) b = -((Polynomial.X : K[X]) • ω a b) := ω.map_partial_left' a b
@[simp] theorem map_partial_right (ω : LieTwoCochain K R M) (a b : R) :
    ω a ((Polynomial.X : K[X]) • b) = shiftMul K M (ω a b) := ω.map_partial_right' a b
theorem map_skew (ω : LieTwoCochain K R M) (a b : R) :
    ω a b = -substNegShift K M (ω b a) := ω.map_skew' a b

instance instZero : Zero (LieTwoCochain K R M) :=
  ⟨⟨0, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩
@[simp] theorem zero_apply (a b : R) : (0 : LieTwoCochain K R M) a b = 0 := rfl

instance instAdd : Add (LieTwoCochain K R M) :=
  ⟨fun ω₁ ω₂ ↦ ⟨ω₁.toBilin + ω₂.toBilin,
    fun a b ↦ by
      simp only [LinearMap.add_apply, toBilin_apply, map_partial_left, smul_add, neg_add_rev]
      abel,
    fun a b ↦ by simp only [LinearMap.add_apply, toBilin_apply, map_partial_right, map_add],
    fun a b ↦ by
      simp only [LinearMap.add_apply, toBilin_apply, map_add, neg_add_rev]
      rw [ω₁.map_skew, ω₂.map_skew]
      abel⟩⟩
@[simp] theorem add_apply (ω₁ ω₂ : LieTwoCochain K R M) (a b : R) :
    (ω₁ + ω₂) a b = ω₁ a b + ω₂ a b := rfl

instance instNeg : Neg (LieTwoCochain K R M) :=
  ⟨fun ω ↦ ⟨-ω.toBilin,
    fun a b ↦ by simp only [LinearMap.neg_apply, toBilin_apply, map_partial_left, smul_neg],
    fun a b ↦ by simp only [LinearMap.neg_apply, toBilin_apply, map_partial_right, map_neg],
    fun a b ↦ by
      simp only [LinearMap.neg_apply, toBilin_apply, map_neg]
      rw [ω.map_skew]⟩⟩
@[simp] theorem neg_apply (ω : LieTwoCochain K R M) (a b : R) : (-ω) a b = -ω a b := rfl

instance instSub : Sub (LieTwoCochain K R M) :=
  ⟨fun ω₁ ω₂ ↦ ⟨ω₁.toBilin - ω₂.toBilin,
    fun a b ↦ by
      simp only [LinearMap.sub_apply, toBilin_apply, map_partial_left, smul_sub, neg_sub]
      abel,
    fun a b ↦ by simp only [LinearMap.sub_apply, toBilin_apply, map_partial_right, map_sub],
    fun a b ↦ by
      simp only [LinearMap.sub_apply, toBilin_apply, map_sub, neg_sub]
      rw [ω₁.map_skew, ω₂.map_skew]
      abel⟩⟩
@[simp] theorem sub_apply (ω₁ ω₂ : LieTwoCochain K R M) (a b : R) :
    (ω₁ - ω₂) a b = ω₁ a b - ω₂ a b := rfl

instance instSMulNat : SMul ℕ (LieTwoCochain K R M) :=
  ⟨fun n ω ↦ ⟨n • ω.toBilin,
    fun a b ↦ by
      simp only [LinearMap.smul_apply, toBilin_apply, map_partial_left,
        ← Nat.cast_smul_eq_nsmul K, smul_neg, smul_comm (n : K)],
    fun a b ↦ by simp only [LinearMap.smul_apply, toBilin_apply, map_partial_right, map_nsmul],
    fun a b ↦ by
      simp only [LinearMap.smul_apply, toBilin_apply, map_nsmul]
      rw [ω.map_skew, ← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K, smul_neg]⟩⟩

instance instSMulInt : SMul ℤ (LieTwoCochain K R M) :=
  ⟨fun z ω ↦ ⟨z • ω.toBilin,
    fun a b ↦ by
      simp only [LinearMap.smul_apply, toBilin_apply, map_partial_left,
        ← Int.cast_smul_eq_zsmul K, smul_neg, smul_comm (z : K)],
    fun a b ↦ by simp only [LinearMap.smul_apply, toBilin_apply, map_partial_right, map_zsmul],
    fun a b ↦ by
      simp only [LinearMap.smul_apply, toBilin_apply, map_zsmul]
      rw [ω.map_skew, ← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K, smul_neg]⟩⟩

instance instAddCommGroup : AddCommGroup (LieTwoCochain K R M) :=
  Function.Injective.addCommGroup LieTwoCochain.toBilin
    (fun ω₁ ω₂ h ↦ by cases ω₁; cases ω₂; cases h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instSMulK : SMul K (LieTwoCochain K R M) :=
  ⟨fun r ω ↦ ⟨r • ω.toBilin,
    fun a b ↦ by
      simp only [LinearMap.smul_apply, toBilin_apply, map_partial_left, smul_neg,
        smul_comm r (Polynomial.X : K[X])],
    fun a b ↦ by simp only [LinearMap.smul_apply, toBilin_apply, map_partial_right, map_smul],
    fun a b ↦ by
      simp only [LinearMap.smul_apply, toBilin_apply, map_smul]
      rw [ω.map_skew, smul_neg]⟩⟩

instance instModuleK : Module K (LieTwoCochain K R M) :=
  Function.Injective.module K
    { toFun := LieTwoCochain.toBilin, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun ω₁ ω₂ h ↦ by cases ω₁; cases ω₂; cases h; rfl)
    (fun _ _ ↦ rfl)

@[simp] theorem smul_apply (r : K) (ω : LieTwoCochain K R M) (a b : R) :
    (r • ω) a b = r • ω a b := rfl

end LieTwoCochain

section CoboundaryAndCocycle

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
  [Module K[X] A] [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A]

/-- The $1$-coboundary $\delta N \in C^2(A, A)$ of a $K[\partial]$-linear endomorphism
$N : A \to_{K[\partial]} A$, given by $(\delta N)_\lambda(a, b) = N(a)_\lambda b + a_\lambda N(b) -
N(a_\lambda b)$. -/
@[expose]
def leftSymmCoboundaryOne (N : A →ₗ[K[X]] A) : LeftSymmTwoCochain K A A where
  toBilin :=
    { toFun := fun a ↦
        { toFun := fun b ↦
            LeftSymmetricConformalAlgebra.lprod (N a) b +
              LeftSymmetricConformalAlgebra.lprod a (N b) -
              PolynomialModule.map K (N.restrictScalars K)
                (LeftSymmetricConformalAlgebra.lprod a b)
          map_add' := fun b₁ b₂ ↦ by simp only [map_add]; abel
          map_smul' := fun r b ↦ by
            simp only [RingHom.id_apply, N.map_smul_of_tower, map_smul, smul_add, smul_sub] }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]; abel
      map_smul' := fun r a ↦ LinearMap.ext fun b ↦ by
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          N.map_smul_of_tower, map_smul, smul_add, smul_sub] }
  map_partial_left' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, N.map_smul,
      LeftSymmetricConformalAlgebra.lprod_partial_left, map_neg, polyMap_X_smul, smul_add,
      smul_sub, neg_sub]
    abel
  map_partial_right' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, N.map_smul,
      LeftSymmetricConformalAlgebra.lprod_partial_right, map_add, map_sub, polyMap_shiftMul]

@[simp]
theorem leftSymmCoboundaryOne_apply (N : A →ₗ[K[X]] A) (a b : A) :
    leftSymmCoboundaryOne N a b =
      LeftSymmetricConformalAlgebra.lprod (N a) b +
        LeftSymmetricConformalAlgebra.lprod a (N b) -
        PolynomialModule.map K (N.restrictScalars K)
          (LeftSymmetricConformalAlgebra.lprod a b) := rfl

/-- Skew-symmetrization $\tilde{\omega}_\lambda(a, b) = \omega_\lambda(a, b) -
\omega_{-\partial - \lambda}(b, a)$ of $\omega \in C^2(A, A)$, viewed as a Lie conformal
$2$-cochain in $C^2_{\mathrm{Lie}}(g(A), g(A))$ (Proposition 4.9). -/
@[expose]
def LeftSymmTwoCochain.toLieTwoCochain (ω : LeftSymmTwoCochain K A A) :
    LieTwoCochain K (SubAdjacentLie A) (SubAdjacentLie A) where
  toBilin :=
    { toFun := fun a ↦
        { toFun := fun b ↦
            PolynomialModule.map K ((SubAdjacentLie.equiv K A).symm.toLinearMap.restrictScalars K)
              (ω a.val b.val - substNegShift K A (ω b.val a.val))
          map_add' := fun b₁ b₂ ↦ by
            simp only [SubAdjacentLie.add_val, LeftSymmTwoCochain.map_add_left, map_add, map_sub]
            abel
          map_smul' := fun r b ↦ by
            simp only [RingHom.id_apply, SubAdjacentLie.smul_val,
              LeftSymmTwoCochain.map_smul_left, map_smul, ← smul_sub] }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, SubAdjacentLie.add_val,
          LeftSymmTwoCochain.map_add_left, map_add, map_sub, LinearMap.add_apply]
        abel
      map_smul' := fun r a ↦ LinearMap.ext fun b ↦ by
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          SubAdjacentLie.smul_val, LeftSymmTwoCochain.map_smul_left, map_smul, ← smul_sub] }
  map_partial_left' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, SubAdjacentLie.poly_smul_val,
      LeftSymmTwoCochain.map_partial_left, LeftSymmTwoCochain.map_partial_right,
      substNegShift_shiftMul, map_sub, map_neg, polyMap_X_smul, smul_sub]
    abel
  map_partial_right' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, SubAdjacentLie.poly_smul_val,
      LeftSymmTwoCochain.map_partial_right, LeftSymmTwoCochain.map_partial_left, map_neg,
      substNegShift_X_smul, neg_neg, map_sub, polyMap_shiftMul]
  map_skew' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sub, substNegShift_comp_map,
      substNegShift_substNegShift, neg_sub]

/-- Cross-associator expression for two $K$-bilinear $\lambda$-products `B₁` and `B₂`:
`B₁_{λ+μ}(B₂_λ(a,b), c) - B₁_λ(a, B₂_μ(b,c)) - B₁_{λ+μ}(B₂_μ(b,a), c) + B₁_μ(b, B₂_λ(a,c))`. -/
@[expose]
def leftSymmAssocCross {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]
    (B₁ B₂ : M →ₗ[R] M →ₗ[R] PolynomialModule R M) (a b c : M) :
    MvPolynomial (Fin 2) R ⊗[R] M :=
  evalMapAt R M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (B₁.flip c)
      (evalOnePolyAt R M (Fin 2) (MvPolynomial.X 0) (B₂ a b)) -
    evalMapAt R M (Fin 2) (MvPolynomial.X 0) (B₁ a)
      (evalOnePolyAt R M (Fin 2) (MvPolynomial.X 1) (B₂ b c)) -
    (evalMapAt R M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (B₁.flip c)
      (evalOnePolyAt R M (Fin 2) (MvPolynomial.X 1) (B₂ b a)) -
    evalMapAt R M (Fin 2) (MvPolynomial.X 1) (B₁ b)
      (evalOnePolyAt R M (Fin 2) (MvPolynomial.X 0) (B₂ a c)))

theorem leftSymmAssocCross_def {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]
    (B₁ B₂ : M →ₗ[R] M →ₗ[R] PolynomialModule R M) (a b c : M) :
    leftSymmAssocCross B₁ B₂ a b c =
      evalMapAt R M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (B₁.flip c)
          (evalOnePolyAt R M (Fin 2) (MvPolynomial.X 0) (B₂ a b)) -
        evalMapAt R M (Fin 2) (MvPolynomial.X 0) (B₁ a)
          (evalOnePolyAt R M (Fin 2) (MvPolynomial.X 1) (B₂ b c)) -
        (evalMapAt R M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (B₁.flip c)
          (evalOnePolyAt R M (Fin 2) (MvPolynomial.X 1) (B₂ b a)) -
        evalMapAt R M (Fin 2) (MvPolynomial.X 1) (B₁ b)
          (evalOnePolyAt R M (Fin 2) (MvPolynomial.X 0) (B₂ a c))) := rfl

section CrossLinearity

variable {R M : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

theorem leftSymmAssocCross_zero_left
    (B₂ : M →ₗ[R] M →ₗ[R] PolynomialModule R M) (a b c : M) :
    leftSymmAssocCross (0 : M →ₗ[R] M →ₗ[R] PolynomialModule R M) B₂ a b c = 0 := by
  have hflip : (0 : M →ₗ[R] M →ₗ[R] PolynomialModule R M).flip c = 0 := by ext x; simp
  simp only [leftSymmAssocCross, hflip, LinearMap.zero_apply, evalMapAt_zero_left, sub_self]

theorem leftSymmAssocCross_zero_right
    (B₁ : M →ₗ[R] M →ₗ[R] PolynomialModule R M) (a b c : M) :
    leftSymmAssocCross B₁ (0 : M →ₗ[R] M →ₗ[R] PolynomialModule R M) a b c = 0 := by
  simp only [leftSymmAssocCross, LinearMap.zero_apply, map_zero, sub_self]

theorem leftSymmAssocCross_add_left
    (B₁ B₁' B₂ : M →ₗ[R] M →ₗ[R] PolynomialModule R M) (a b c : M) :
    leftSymmAssocCross (B₁ + B₁') B₂ a b c =
      leftSymmAssocCross B₁ B₂ a b c + leftSymmAssocCross B₁' B₂ a b c := by
  have hflip : (B₁ + B₁').flip c = B₁.flip c + B₁'.flip c := by ext x; simp
  simp only [leftSymmAssocCross, hflip, LinearMap.add_apply, evalMapAt_add_left]; abel

theorem leftSymmAssocCross_add_right
    (B₁ B₂ B₂' : M →ₗ[R] M →ₗ[R] PolynomialModule R M) (a b c : M) :
    leftSymmAssocCross B₁ (B₂ + B₂') a b c =
      leftSymmAssocCross B₁ B₂ a b c + leftSymmAssocCross B₁ B₂' a b c := by
  simp only [leftSymmAssocCross, LinearMap.add_apply, map_add]; abel

theorem leftSymmAssocCross_smul_left (r : R)
    (B₁ B₂ : M →ₗ[R] M →ₗ[R] PolynomialModule R M) (a b c : M) :
    leftSymmAssocCross (r • B₁) B₂ a b c = r • leftSymmAssocCross B₁ B₂ a b c := by
  have hflip : (r • B₁).flip c = r • B₁.flip c := by ext x; simp
  simp only [leftSymmAssocCross, hflip, LinearMap.smul_apply, evalMapAt_smul_left, smul_sub]

theorem leftSymmAssocCross_smul_right (r : R)
    (B₁ B₂ : M →ₗ[R] M →ₗ[R] PolynomialModule R M) (a b c : M) :
    leftSymmAssocCross B₁ (r • B₂) a b c = r • leftSymmAssocCross B₁ B₂ a b c := by
  simp only [leftSymmAssocCross, LinearMap.smul_apply, map_smul, smul_sub]

end CrossLinearity

/-- Post-composing a $\lambda$-map with a $K[\partial]$-linear map commutes with `evalMapAt`. -/
theorem lTensor_evalMapAt {M : Type*}
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    (N : M →ₗ[K[X]] M) (p : MvPolynomial (Fin 2) K[X])
    (F : M →ₗ[K] PolynomialModule K M) (v : MvPolynomial (Fin 2) K ⊗[K] M) :
    LinearMap.lTensor (MvPolynomial (Fin 2) K) (N.restrictScalars K) (evalMapAt K M (Fin 2) p F v) =
      evalMapAt K M (Fin 2) p ((PolynomialModule.map K (N.restrictScalars K)).comp F) v := by
  have h := evalMapAt_lTensor K (LinearMap.id : M →ₗ[K] M) N p F
    ((PolynomialModule.map K (N.restrictScalars K)).comp F) (fun _ ↦ rfl) v
  simpa only [LinearMap.lTensor_id, LinearMap.id_apply] using h

/-- Pre-composing a $\lambda$-map with a $K[\partial]$-linear map factors through `lTensor`. -/
theorem evalMapAt_comp_left {M : Type*}
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    (N : M →ₗ[K[X]] M) (p : MvPolynomial (Fin 2) K[X])
    (F : M →ₗ[K] PolynomialModule K M) (v : MvPolynomial (Fin 2) K ⊗[K] M) :
    evalMapAt K M (Fin 2) p (F.comp (N.restrictScalars K)) v =
      evalMapAt K M (Fin 2) p F
        (LinearMap.lTensor (MvPolynomial (Fin 2) K) (N.restrictScalars K) v) := by
  have h := evalMapAt_lTensor K (N.restrictScalars K) (LinearMap.id : M →ₗ[K[X]] M) p
    (F.comp (N.restrictScalars K)) F (fun x ↦ polyMap_id (F (N x))) v
  simpa only [LinearMap.restrictScalars_id, LinearMap.lTensor_id, LinearMap.id_apply] using h

/-- Applying `lTensor` to `leftSymmAssocCross` post-composes the outer $\lambda$-map with $N$. -/
theorem lTensor_leftSymmAssocCross {M : Type*}
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    (N : M →ₗ[K[X]] M) (B₁ B₂ : M →ₗ[K] M →ₗ[K] PolynomialModule K M) (a b c : M) :
    LinearMap.lTensor (MvPolynomial (Fin 2) K) (N.restrictScalars K)
        (leftSymmAssocCross B₁ B₂ a b c) =
      evalMapAt K M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
          ((PolynomialModule.map K (N.restrictScalars K)).comp (B₁.flip c))
          (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 0) (B₂ a b)) -
        evalMapAt K M (Fin 2) (MvPolynomial.X 0)
          ((PolynomialModule.map K (N.restrictScalars K)).comp (B₁ a))
          (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1) (B₂ b c)) -
        (evalMapAt K M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
          ((PolynomialModule.map K (N.restrictScalars K)).comp (B₁.flip c))
          (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1) (B₂ b a)) -
        evalMapAt K M (Fin 2) (MvPolynomial.X 1)
          ((PolynomialModule.map K (N.restrictScalars K)).comp (B₁ b))
          (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 0) (B₂ a c))) := by
  dsimp only [leftSymmAssocCross]
  simp only [map_sub, lTensor_evalMapAt]

/-- Condition for $\omega \in C^2(A, A)$ to be a $2$-cocycle of the left-symmetric conformal
algebra $A$ with coefficients in the adjoint module (Eq. (7), `main.tex:463`). -/
@[expose]
def IsLeftSymmTwoCocycle (ω : LeftSymmTwoCochain K A A) : Prop :=
  ∀ a b c : A,
    leftSymmAssocCross (LeftSymmetricConformalAlgebra.lprod (K := K)) ω.toBilin a b c +
      leftSymmAssocCross ω.toBilin (LeftSymmetricConformalAlgebra.lprod (K := K)) a b c = 0

/-- Every $1$-coboundary $\delta N$ ($N : A \to_{K[\partial]} A$) is a $2$-cocycle of $A$. -/
theorem leftSymmCoboundaryOne_isCocycle (N : A →ₗ[K[X]] A) :
    IsLeftSymmTwoCocycle (leftSymmCoboundaryOne N) := by
  intro a b c
  let lp : A →ₗ[K] A →ₗ[K] PolynomialModule K A := LeftSymmetricConformalAlgebra.lprod (K := K)
  let mN : PolynomialModule K A →ₗ[K] PolynomialModule K A :=
    PolynomialModule.map K (N.restrictScalars K)
  have hS : ∀ x y z : A, leftSymmAssocCross lp lp x y z = 0 :=
    fun x y z ↦ sub_eq_zero.mpr (LeftSymmetricConformalAlgebra.lprod_assoc_symm x y z)
  have hflip : ∀ u : A, (leftSymmCoboundaryOne N).toBilin.flip u =
      lp.flip (N u) + (lp.flip u).comp (N.restrictScalars K) - mN.comp (lp.flip u) := by
    intro u; ext v; simp [lp, mN, add_comm]
  have hleft : ∀ u : A, (leftSymmCoboundaryOne N).toBilin u =
      lp (N u) + (lp u).comp (N.restrictScalars K) - mN.comp (lp u) := by
    intro u; ext v; simp [lp, mN]
  have hid :
      leftSymmAssocCross lp (leftSymmCoboundaryOne N).toBilin a b c +
        leftSymmAssocCross (leftSymmCoboundaryOne N).toBilin lp a b c =
      leftSymmAssocCross lp lp (N a) b c + leftSymmAssocCross lp lp a (N b) c +
        leftSymmAssocCross lp lp a b (N c) -
        LinearMap.lTensor (MvPolynomial (Fin 2) K) (N.restrictScalars K)
          (leftSymmAssocCross lp lp a b c) := by
    rw [lTensor_leftSymmAssocCross]
    dsimp only [leftSymmAssocCross]
    rw [hflip c, hleft a, hleft b]
    simp only [evalMapAt_add_left, evalMapAt_sub_left, evalMapAt_comp_left,
      evalOnePolyAt_map, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.coe_restrictScalars, map_add, map_sub]
    dsimp only [lp, mN]
    generalize
      evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (lp.flip c)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (lp (N a) b)) = t1,
      evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (lp.flip c)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (lp a (N b))) = t2,
      evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (lp.flip c)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (mN (lp a b))) = t3,
      evalMapAt K A (Fin 2) (MvPolynomial.X 0) (lp a)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (lp (N b) c)) = t4,
      evalMapAt K A (Fin 2) (MvPolynomial.X 0) (lp a)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (lp b (N c))) = t5,
      evalMapAt K A (Fin 2) (MvPolynomial.X 0) (lp a)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (mN (lp b c))) = t6,
      evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (lp.flip c)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (lp (N b) a)) = t7,
      evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (lp.flip c)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (lp b (N a))) = t8,
      evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (lp.flip c)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (mN (lp b a))) = t9,
      evalMapAt K A (Fin 2) (MvPolynomial.X 1) (lp b)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (lp (N a) c)) = t10,
      evalMapAt K A (Fin 2) (MvPolynomial.X 1) (lp b)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (lp a (N c))) = t11,
      evalMapAt K A (Fin 2) (MvPolynomial.X 1) (lp b)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (mN (lp a c))) = t12,
      evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (lp.flip (N c))
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (lp a b)) = t13,
      evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (mN.comp (lp.flip c))
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (lp a b)) = t14,
      evalMapAt K A (Fin 2) (MvPolynomial.X 0) (lp (N a))
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (lp b c)) = t15,
      evalMapAt K A (Fin 2) (MvPolynomial.X 0) (mN.comp (lp a))
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (lp b c)) = t16,
      evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (lp.flip (N c))
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (lp b a)) = t17,
      evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (mN.comp (lp.flip c))
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (lp b a)) = t18,
      evalMapAt K A (Fin 2) (MvPolynomial.X 1) (lp (N b))
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (lp a c)) = t19,
      evalMapAt K A (Fin 2) (MvPolynomial.X 1) (mN.comp (lp b))
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (lp a c)) = t20
    abel
  rw [hid]
  simp only [hS, map_zero, add_zero, sub_self]

end CoboundaryAndCocycle

section CohomologySubmodules

/-- The $K$-submodule $Z^2(A, A) \subseteq C^2(A, A)$ of left-symmetric conformal $2$-cocycles. -/
@[expose]
def LeftSymmTwoCocycle (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    [Module K[X] A] [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A] :
    Submodule K (LeftSymmTwoCochain K A A) where
  carrier := {ω | IsLeftSymmTwoCocycle ω}
  zero_mem' a b c := by
    change leftSymmAssocCross _ (0 : A →ₗ[K] A →ₗ[K] PolynomialModule K A) a b c +
      leftSymmAssocCross (0 : A →ₗ[K] A →ₗ[K] PolynomialModule K A) _ a b c = 0
    rw [leftSymmAssocCross_zero_right, leftSymmAssocCross_zero_left, add_zero]
  add_mem' {ω₁ ω₂} h₁ h₂ a b c := by
    have hadd : (ω₁ + ω₂).toBilin = ω₁.toBilin + ω₂.toBilin := rfl
    rw [hadd, leftSymmAssocCross_add_right, leftSymmAssocCross_add_left]
    have h1 := h₁ a b c
    have h2 := h₂ a b c
    calc
      leftSymmAssocCross _ ω₁.toBilin a b c + leftSymmAssocCross _ ω₂.toBilin a b c +
          (leftSymmAssocCross ω₁.toBilin _ a b c + leftSymmAssocCross ω₂.toBilin _ a b c)
        = (leftSymmAssocCross _ ω₁.toBilin a b c + leftSymmAssocCross ω₁.toBilin _ a b c) +
            (leftSymmAssocCross _ ω₂.toBilin a b c + leftSymmAssocCross ω₂.toBilin _ a b c) := by
            abel
      _ = 0 := by rw [h1, h2, add_zero]
  smul_mem' r {ω} h a b c := by
    have hsmul : (r • ω).toBilin = r • ω.toBilin :=
      LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ LeftSymmTwoCochain.smul_apply r ω u v
    rw [hsmul, leftSymmAssocCross_smul_right, leftSymmAssocCross_smul_left, ← smul_add,
      h a b c, smul_zero]

/-- The $K$-submodule $B^2(A, A) \subseteq Z^2(A, A)$ of $2$-coboundaries $\delta N$. -/
@[expose]
def LeftSymmTwoCoboundarySubmodule (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    [Module K[X] A] [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A] :
    Submodule K (LeftSymmTwoCocycle K A) where
  carrier := {ω | ∃ N : A →ₗ[K[X]] A, ω.1 = leftSymmCoboundaryOne N}
  zero_mem' := ⟨0, LeftSymmTwoCochain.ext fun _ _ ↦ by simp [polyMap_zero_lin]⟩
  add_mem' := by
    rintro _ _ ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    refine ⟨N₁ + N₂, LeftSymmTwoCochain.ext fun a b ↦ ?_⟩
    change (↑_ + ↑_ : LeftSymmTwoCochain K A A) a b = leftSymmCoboundaryOne (N₁ + N₂) a b
    rw [LeftSymmTwoCochain.add_apply, h₁, h₂]
    have hres : (N₁ + N₂).restrictScalars K = N₁.restrictScalars K + N₂.restrictScalars K := rfl
    simp only [leftSymmCoboundaryOne_apply, LinearMap.add_apply, map_add, hres, polyMap_add_lin]
    abel
  smul_mem' := by
    rintro r _ ⟨N, h⟩
    refine ⟨r • N, LeftSymmTwoCochain.ext fun a b ↦ ?_⟩
    change (r • (↑_ : LeftSymmTwoCochain K A A)) a b = leftSymmCoboundaryOne (r • N) a b
    rw [LeftSymmTwoCochain.smul_apply, h]
    have hres : (r • N).restrictScalars K = r • N.restrictScalars K := rfl
    simp only [leftSymmCoboundaryOne_apply, LinearMap.smul_apply, map_smul, hres,
      polyMap_smul_lin, smul_add, smul_sub]

/-- The second cohomology space $H^2(A, A) = Z^2(A, A) / B^2(A, A)$ of a left-symmetric
conformal algebra $A$ with coefficients in the adjoint module. -/
abbrev LeftSymmSecondCohomology (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    [Module K[X] A] [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A] :=
  LeftSymmTwoCocycle K A ⧸ LeftSymmTwoCoboundarySubmodule K A

end CohomologySubmodules

end TwoCochains

section LinearDeformation

/-- The formal linear deformation space $A[t] = \mathrm{PolynomialModule}\,K\,A$, equipped with
its $K[t]$-module structure ($t = X \in K[X]$) and coefficientwise $K[t][\partial]$-module
structure ($\partial = X \in K[X][X]$). -/
@[ext]
structure DeformSpace (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A] where
  /-- Underlying polynomial in $t$ with coefficients in $A$. -/
  toPoly : PolynomialModule K A

namespace DeformSpace

section Basic

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]

instance instZero : Zero (DeformSpace K A) := ⟨⟨0⟩⟩
instance instAdd : Add (DeformSpace K A) := ⟨fun x y ↦ ⟨x.toPoly + y.toPoly⟩⟩
instance instNeg : Neg (DeformSpace K A) := ⟨fun x ↦ ⟨-x.toPoly⟩⟩
instance instSub : Sub (DeformSpace K A) := ⟨fun x y ↦ ⟨x.toPoly - y.toPoly⟩⟩
instance instSMulNat : SMul ℕ (DeformSpace K A) := ⟨fun n x ↦ ⟨n • x.toPoly⟩⟩
instance instSMulInt : SMul ℤ (DeformSpace K A) := ⟨fun z x ↦ ⟨z • x.toPoly⟩⟩

@[simp] theorem zero_toPoly : (0 : DeformSpace K A).toPoly = 0 := rfl
@[simp] theorem add_toPoly (x y : DeformSpace K A) : (x + y).toPoly = x.toPoly + y.toPoly := rfl
@[simp] theorem neg_toPoly (x : DeformSpace K A) : (-x).toPoly = -x.toPoly := rfl
@[simp] theorem sub_toPoly (x y : DeformSpace K A) : (x - y).toPoly = x.toPoly - y.toPoly := rfl

instance instAddCommGroup : AddCommGroup (DeformSpace K A) :=
  Function.Injective.addCommGroup DeformSpace.toPoly
    (fun x y h ↦ by cases x; cases y; cases h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instSMulPoly : SMul K[X] (DeformSpace K A) := ⟨fun p x ↦ ⟨p • x.toPoly⟩⟩

instance instModulePoly : Module K[X] (DeformSpace K A) where
  one_smul _ := DeformSpace.ext (one_smul _ _)
  mul_smul _ _ _ := DeformSpace.ext (mul_smul _ _ _)
  smul_zero _ := DeformSpace.ext (smul_zero _)
  smul_add _ _ _ := DeformSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := DeformSpace.ext (add_smul _ _ _)
  zero_smul _ := DeformSpace.ext (zero_smul _ _)

@[simp] theorem poly_smul_toPoly (p : K[X]) (x : DeformSpace K A) :
    (p • x).toPoly = p • x.toPoly := rfl

instance instModuleK : Module K (DeformSpace K A) :=
  Module.compHom (DeformSpace K A) (algebraMap K K[X])

instance instIsScalarTowerK : IsScalarTower K K[X] (DeformSpace K A) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

@[simp] theorem smul_toPoly (r : K) (x : DeformSpace K A) : (r • x).toPoly = r • x.toPoly := by
  change (algebraMap K K[X] r • x.toPoly) = r • x.toPoly
  exact algebraMap_smul K[X] r x.toPoly

end Basic

/-- Constant embedding $a \mapsto a \cdot t^0$ from $A$ into $A[t]$. -/
@[expose]
def constDeform (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A] :
    A →ₗ[K] DeformSpace K A where
  toFun a := ⟨PolynomialModule.single K 0 a⟩
  map_add' a b := DeformSpace.ext (PolynomialModule.single_add 0 a b)
  map_smul' r a := DeformSpace.ext (by
    simp only [RingHom.id_apply, smul_toPoly, PolynomialModule.single_smul])

@[simp]
theorem constDeform_toPoly {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A] (a : A) :
    (constDeform K A a).toPoly = PolynomialModule.single K 0 a := rfl

/-- Extract the coefficient of $t^k$ from an element of $A[t]$. -/
@[expose]
def coeffDeform (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A] (k : ℕ) :
    DeformSpace K A →ₗ[K] A where
  toFun x := x.toPoly.coeff k
  map_add' x y := by
    simp only [add_toPoly, PolynomialModule.coeff_add, Finsupp.add_apply]
  map_smul' r x := by
    simp only [RingHom.id_apply, smul_toPoly]; rfl

@[simp]
theorem coeffDeform_constDeform {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
    (k : ℕ) (a : A) :
    coeffDeform K A k (constDeform K A a) = if k = 0 then a else 0 := by
  simp only [coeffDeform, LinearMap.coe_mk, AddHom.coe_mk, constDeform_toPoly,
    PolynomialModule.coeff_single, Finsupp.single_apply, eq_comm]

theorem coeffDeform_X_pow_smul_constDeform {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
    (m k : ℕ) (a : A) :
    coeffDeform K A k (((Polynomial.X : K[X]) ^ m) • constDeform K A a) =
      if k = m then a else 0 := by
  have hsingle : (((Polynomial.X : K[X]) ^ m) • constDeform K A a).toPoly =
      PolynomialModule.single K m a := by
    rw [poly_smul_toPoly, constDeform_toPoly, ← Polynomial.monomial_one_right_eq_X_pow,
      PolynomialModule.monomial_smul_single, add_zero, one_smul]
  simp only [coeffDeform, LinearMap.coe_mk, AddHom.coe_mk, hsingle,
    PolynomialModule.coeff_single, Finsupp.single_apply, eq_comm]

section PartialAction

/-- Coefficientwise action of $\partial$ as a $K[t]$-linear endomorphism of $A[t]$. -/
def deformPartialEnd (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    [Module K[X] A] [IsScalarTower K K[X] A] : Module.End K[X] (DeformSpace K A) where
  toFun x := ⟨partialPolyMap K A x.toPoly⟩
  map_add' x y := DeformSpace.ext (by
    rw [add_toPoly, (partialPolyMap K A).map_add, add_toPoly])
  map_smul' p x := DeformSpace.ext (by
    rw [RingHom.id_apply, poly_smul_toPoly, partialPolyMap_smul, poly_smul_toPoly])

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
  [Module K[X] A] [IsScalarTower K K[X] A]

instance instSMulPolyPoly : SMul K[X][X] (DeformSpace K A) where
  smul P x := Polynomial.aeval (deformPartialEnd K A) P x

instance instModulePolyPoly : Module K[X][X] (DeformSpace K A) where
  one_smul x := by change Polynomial.aeval (deformPartialEnd K A) 1 x = x; simp
  mul_smul P Q x := by
    change Polynomial.aeval (deformPartialEnd K A) (P * Q) x =
      Polynomial.aeval (deformPartialEnd K A) P (Polynomial.aeval (deformPartialEnd K A) Q x)
    simp [mul_apply_eq_comp]
  smul_zero P := (Polynomial.aeval (deformPartialEnd K A) P).map_zero
  smul_add P x y := (Polynomial.aeval (deformPartialEnd K A) P).map_add x y
  add_smul P Q x := by
    change Polynomial.aeval (deformPartialEnd K A) (P + Q) x =
      Polynomial.aeval (deformPartialEnd K A) P x + Polynomial.aeval (deformPartialEnd K A) Q x
    simp
  zero_smul x := by change Polynomial.aeval (deformPartialEnd K A) 0 x = 0; simp

instance instIsScalarTowerPoly : IsScalarTower K[X] K[X][X] (DeformSpace K A) where
  smul_assoc p P x := by
    change Polynomial.aeval (deformPartialEnd K A) (p • P) x =
      p • Polynomial.aeval (deformPartialEnd K A) P x
    rw [Polynomial.smul_eq_C_mul, map_mul, Polynomial.C_eq_algebraMap, AlgHom.commutes,
      mul_apply_eq_comp]
    rfl

@[simp]
theorem polyPoly_X_smul (x : DeformSpace K A) :
    (Polynomial.X : K[X][X]) • x = deformPartialEnd K A x := by
  change Polynomial.aeval (deformPartialEnd K A) Polynomial.X x = _; simp

theorem polyPoly_X_smul_constDeform (a : A) :
    (Polynomial.X : K[X][X]) • constDeform K A a =
      constDeform K A ((Polynomial.X : K[X]) • a) :=
  DeformSpace.ext (by simp [deformPartialEnd])

end PartialAction

end DeformSpace

section DeformBilin

/-- Embed $A[\lambda]$ into $(A[t])[\lambda]$ via constant polynomials in $t$. -/
def liftPolyMod (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A] :
    PolynomialModule K A →ₗ[K] PolynomialModule K[X] (DeformSpace K A) :=
  evalPolyEnd ((lambdaMul K[X] (DeformSpace K A)).restrictScalars K)
    (((PolynomialModule.lsingle K[X] 0).restrictScalars K).comp (DeformSpace.constDeform K A))

/-- Multiplication by $t = X \in K[t]$ as a $K$-linear endomorphism of a $K[t]$-module. -/
def polyXEnd (K M : Type*) [CommRing K] [AddCommGroup M] [Module K M] [Module K[X] M]
    [IsScalarTower K K[X] M] : Module.End K M where
  toFun m := (Polynomial.X : K[X]) • m
  map_add' _ _ := smul_add _ _ _
  map_smul' r m := by simp only [RingHom.id_apply]; rw [smul_comm]

section LiftProps

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]

@[simp]
theorem liftPolyMod_single (k : ℕ) (m : A) :
    liftPolyMod K A (PolynomialModule.single K k m) =
      PolynomialModule.single K[X] k (DeformSpace.constDeform K A m) := by
  rw [liftPolyMod, evalPolyEnd_single]
  induction k with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, LinearMap.comp_apply, LinearMap.coe_restrictScalars]
    rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.coe_restrictScalars, lambdaMul_apply,
      ← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_single, one_smul,
      add_comm]

theorem liftPolyMod_X_smul (P : PolynomialModule K A) :
    liftPolyMod K A ((Polynomial.X : K[X]) • P) =
      (Polynomial.X : K[X][X]) • liftPolyMod K A P := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [smul_add, map_add, hp, hq]
  | single k m =>
    rw [← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_single, one_smul,
      add_comm, liftPolyMod_single, liftPolyMod_single,
      ← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_single, one_smul,
      add_comm]

/-- Upgrade any $K$-linear map $g : A \to_K M$ into a $K[t]$-linear map
$A[t] \to_{K[t]} M$ for any $K[t]$-module $M$. -/
@[expose]
def extendPolyLinear {M : Type*} [AddCommGroup M] [Module K M] [Module K[X] M]
    [IsScalarTower K K[X] M] (g : A →ₗ[K] M) : DeformSpace K A →ₗ[K[X]] M where
  toFun x := evalPolyEnd (polyXEnd K M) g x.toPoly
  map_add' x y := by
    simp only [DeformSpace.add_toPoly, map_add]
  map_smul' p x := by
    simp only [RingHom.id_apply, DeformSpace.poly_smul_toPoly]
    revert x
    refine Polynomial.induction_on' p (fun p q hp hq x ↦ ?_) (fun n r x ↦ ?_)
    · simp only [add_smul, map_add, hp, hq]
    · have hx : ∀ Q : PolynomialModule K A,
          evalPolyEnd (polyXEnd K M) g ((Polynomial.X : K[X]) • Q) =
            (Polynomial.X : K[X]) • evalPolyEnd (polyXEnd K M) g Q := by
        intro Q
        induction Q using PolynomialModule.induction_linear with
        | zero => simp
        | add u v hu hv => simp only [smul_add, map_add, hu, hv]
        | single k m =>
          rw [← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_single,
            one_smul, add_comm, evalPolyEnd_single, evalPolyEnd_single, pow_succ',
            mul_apply_eq_comp]
          rfl
      have hpow : ∀ (k : ℕ) (Q : PolynomialModule K A),
          evalPolyEnd (polyXEnd K M) g ((Polynomial.X : K[X]) ^ k • Q) =
            (Polynomial.X : K[X]) ^ k • evalPolyEnd (polyXEnd K M) g Q := by
        intro k Q
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', mul_smul, hx, ih, ← mul_smul]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap, mul_smul,
        IsScalarTower.algebraMap_smul K[X] r, map_smul, hpow,
        ← IsScalarTower.algebraMap_smul K[X] r, ← mul_smul]

@[simp]
theorem extendPolyLinear_constDeform {M : Type*} [AddCommGroup M] [Module K M] [Module K[X] M]
    [IsScalarTower K K[X] M] (g : A →ₗ[K] M) (a : A) :
    extendPolyLinear g (DeformSpace.constDeform K A a) = g a := by
  simp [extendPolyLinear]

/-- Extend a $K$-bilinear $\lambda$-map $B : A \to_K A \to_K A[\lambda]$ to a
$K[t]$-bilinear $\lambda$-map on $A[t]$. -/
def liftBilin (B : A →ₗ[K] A →ₗ[K] PolynomialModule K A) :
    DeformSpace K A →ₗ[K[X]] DeformSpace K A →ₗ[K[X]]
      PolynomialModule K[X] (DeformSpace K A) :=
  extendPolyLinear
    { toFun := fun a ↦ extendPolyLinear ((liftPolyMod K A).comp (B a))
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun y ↦ by
        simp only [extendPolyLinear, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        induction y.toPoly using PolynomialModule.induction_linear with
        | zero => simp
        | add u v hu hv =>
          rw [map_add] at hu hv
          simp only [map_add, hu, hv]
          abel
        | single k b => simp [map_add]
      map_smul' := fun r a ↦ LinearMap.ext fun y ↦ by
        simp only [RingHom.id_apply, extendPolyLinear, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply]
        induction y.toPoly using PolynomialModule.induction_linear with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv, smul_add]
        | single k b => simp [map_smul] }

@[simp]
theorem liftBilin_constDeform (B : A →ₗ[K] A →ₗ[K] PolynomialModule K A) (a b : A) :
    liftBilin B (DeformSpace.constDeform K A a) (DeformSpace.constDeform K A b) =
      liftPolyMod K A (B a b) := by
  simp [liftBilin]

theorem deformSpace_eq_zero_of_constDeform {M : Type*} [AddCommGroup M] [Module K[X] M]
    (L : DeformSpace K A →ₗ[K[X]] M) (h : ∀ a : A, L (DeformSpace.constDeform K A a) = 0)
    (x : DeformSpace K A) : L x = 0 := by
  have hP : ∀ P : PolynomialModule K A, L ⟨P⟩ = 0 := by
    intro P
    induction P using PolynomialModule.induction_linear with
    | zero => change L 0 = 0; exact map_zero L
    | add p q hp hq => change L (⟨p⟩ + ⟨q⟩) = 0; rw [map_add, hp, hq, add_zero]
    | single k a =>
      have hs : (⟨PolynomialModule.single K k a⟩ : DeformSpace K A) =
          ((Polynomial.X : K[X]) ^ k) • DeformSpace.constDeform K A a :=
        DeformSpace.ext (by
          rw [DeformSpace.poly_smul_toPoly, DeformSpace.constDeform_toPoly,
            ← Polynomial.monomial_one_right_eq_X_pow, PolynomialModule.monomial_smul_single,
            add_zero, one_smul])
      rw [hs, map_smul, h a, smul_zero]
  exact hP x.toPoly

theorem liftBilin_eq_of_constDeform
    {F₁ F₂ : DeformSpace K A →ₗ[K[X]] DeformSpace K A →ₗ[K[X]]
      PolynomialModule K[X] (DeformSpace K A)}
    (h : ∀ a b : A,
      F₁ (DeformSpace.constDeform K A a) (DeformSpace.constDeform K A b) =
        F₂ (DeformSpace.constDeform K A a) (DeformSpace.constDeform K A b))
    (x y : DeformSpace K A) : F₁ x y = F₂ x y := by
  apply sub_eq_zero.mp
  refine deformSpace_eq_zero_of_constDeform (F₁.flip y - F₂.flip y) (fun a ↦ ?_) x
  simp only [LinearMap.sub_apply, LinearMap.flip_apply]
  refine deformSpace_eq_zero_of_constDeform (F₁ (DeformSpace.constDeform K A a) -
    F₂ (DeformSpace.constDeform K A a)) (fun b ↦ sub_eq_zero.mpr (h a b)) y

end LiftProps

section DeformedAlgebra

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
  [Module K[X] A] [IsScalarTower K K[X] A]

/-- Upgrade a $K[t]$-linear map $f : A[t] \to_{K[t]} B[t]$ that commutes with $\partial$ on
constant elements to a $K[t][\partial]$-linear map. -/
@[expose]
def mkDeformPolyLinear {B : Type*} [AddCommGroup B] [Module K B]
    [Module K[X] B] [IsScalarTower K K[X] B]
    (f : DeformSpace K A →ₗ[K[X]] DeformSpace K B)
    (hf : ∀ a : A, f ((Polynomial.X : K[X][X]) • DeformSpace.constDeform K A a) =
      (Polynomial.X : K[X][X]) • f (DeformSpace.constDeform K A a)) :
    DeformSpace K A →ₗ[K[X][X]] DeformSpace K B where
  toFun := f
  map_add' := f.map_add
  map_smul' P x := by
    simp only [RingHom.id_apply]
    have hcomm : ∀ u : DeformSpace K A,
        f (DeformSpace.deformPartialEnd K A u) = DeformSpace.deformPartialEnd K B (f u) := by
      let D : DeformSpace K A →ₗ[K[X]] DeformSpace K B :=
        f.comp (DeformSpace.deformPartialEnd K A) - (DeformSpace.deformPartialEnd K B).comp f
      intro u
      have h0 := deformSpace_eq_zero_of_constDeform D (fun a ↦ by
        dsimp only [D, LinearMap.sub_apply, LinearMap.comp_apply]
        rw [← DeformSpace.polyPoly_X_smul, ← DeformSpace.polyPoly_X_smul, hf a, sub_self]) u
      dsimp only [D, LinearMap.sub_apply, LinearMap.comp_apply] at h0
      exact sub_eq_zero.mp h0
    change f (Polynomial.aeval (DeformSpace.deformPartialEnd K A) P x) =
      Polynomial.aeval (DeformSpace.deformPartialEnd K B) P (f x)
    revert x
    refine Polynomial.induction_on' P (fun p q hp hq x ↦ ?_) (fun n p x ↦ ?_)
    · simp only [map_add, LinearMap.add_apply, hp, hq]
    · have hpow : ∀ (k : ℕ) (u : DeformSpace K A),
          f ((DeformSpace.deformPartialEnd K A ^ k) u) =
            (DeformSpace.deformPartialEnd K B ^ k) (f u) := by
        intro k u
        induction k with
        | zero => rfl
        | succ k ih =>
          simp only [pow_succ', mul_apply_eq_comp, hcomm, ih]
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, one_apply_eq_self, map_smul, hpow]

theorem liftPolyMod_shiftMul (P : PolynomialModule K A) :
    liftPolyMod K A (shiftMul K A P) =
      shiftMul K[X] (DeformSpace K A) (liftPolyMod K A P) := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single k m =>
    simp only [shiftMul_apply, partialPolyMap_single, map_add, liftPolyMod_single,
      DeformSpace.polyPoly_X_smul_constDeform, liftPolyMod_X_smul]

theorem liftBilin_add_X_smul_partial_left
    {B₁ B₂ : A →ₗ[K] A →ₗ[K] PolynomialModule K A}
    (h₁ : ∀ a b : A, B₁ ((Polynomial.X : K[X]) • a) b = -((Polynomial.X : K[X]) • B₁ a b))
    (h₂ : ∀ a b : A, B₂ ((Polynomial.X : K[X]) • a) b = -((Polynomial.X : K[X]) • B₂ a b))
    (x y : DeformSpace K A) :
    (liftBilin B₁ + (Polynomial.X : K[X]) • liftBilin B₂) ((Polynomial.X : K[X][X]) • x) y =
      -((Polynomial.X : K[X][X]) •
        (liftBilin B₁ + (Polynomial.X : K[X]) • liftBilin B₂) x y) := by
  let F := liftBilin B₁ + (Polynomial.X : K[X]) • liftBilin B₂
  let L₁ : DeformSpace K A →ₗ[K[X]] DeformSpace K A →ₗ[K[X]]
      PolynomialModule K[X] (DeformSpace K A) :=
    F.comp (DeformSpace.deformPartialEnd K A)
  let L₂ : DeformSpace K A →ₗ[K[X]] DeformSpace K A →ₗ[K[X]]
      PolynomialModule K[X] (DeformSpace K A) :=
    { toFun := fun u ↦
        { toFun := fun v ↦ -((Polynomial.X : K[X][X]) • F u v)
          map_add' := fun _ _ ↦ by simp only [map_add, smul_add, neg_add_rev]; abel
          map_smul' := fun p _ ↦ by
            simp only [RingHom.id_apply, map_smul, smul_neg,
              smul_comm p (Polynomial.X : K[X][X])] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply, smul_add,
          neg_add_rev]; abel
      map_smul' := fun p _ ↦ LinearMap.ext fun _ ↦ by
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          map_smul, smul_neg, smul_comm p (Polynomial.X : K[X][X])] }
  have hconst : ∀ a b : A,
      L₁ (DeformSpace.constDeform K A a) (DeformSpace.constDeform K A b) =
        L₂ (DeformSpace.constDeform K A a) (DeformSpace.constDeform K A b) := by
    intro a b
    dsimp only [L₁, L₂, F, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, LinearMap.smul_apply]
    rw [← DeformSpace.polyPoly_X_smul, DeformSpace.polyPoly_X_smul_constDeform,
      liftBilin_constDeform, liftBilin_constDeform, liftBilin_constDeform, liftBilin_constDeform,
      h₁, h₂, map_neg, map_neg, liftPolyMod_X_smul, liftPolyMod_X_smul,
      smul_neg, smul_add, neg_add_rev, smul_comm (Polynomial.X : K[X][X]) (Polynomial.X : K[X])]
    abel
  have heq := liftBilin_eq_of_constDeform hconst x y
  dsimp only [L₁, L₂, F, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk] at heq
  rw [DeformSpace.polyPoly_X_smul]; exact heq

theorem liftBilin_add_X_smul_partial_right
    {B₁ B₂ : A →ₗ[K] A →ₗ[K] PolynomialModule K A}
    (h₁ : ∀ a b : A, B₁ a ((Polynomial.X : K[X]) • b) = shiftMul K A (B₁ a b))
    (h₂ : ∀ a b : A, B₂ a ((Polynomial.X : K[X]) • b) = shiftMul K A (B₂ a b))
    (x y : DeformSpace K A) :
    (liftBilin B₁ + (Polynomial.X : K[X]) • liftBilin B₂) x ((Polynomial.X : K[X][X]) • y) =
      shiftMul K[X] (DeformSpace K A)
        ((liftBilin B₁ + (Polynomial.X : K[X]) • liftBilin B₂) x y) := by
  let F := liftBilin B₁ + (Polynomial.X : K[X]) • liftBilin B₂
  let L₁ : DeformSpace K A →ₗ[K[X]] DeformSpace K A →ₗ[K[X]]
      PolynomialModule K[X] (DeformSpace K A) :=
    { toFun := fun u ↦ (F u).comp (DeformSpace.deformPartialEnd K A)
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  let L₂ : DeformSpace K A →ₗ[K[X]] DeformSpace K A →ₗ[K[X]]
      PolynomialModule K[X] (DeformSpace K A) :=
    { toFun := fun u ↦ (shiftMul K[X] (DeformSpace K A)).comp (F u)
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  have hconst : ∀ a b : A,
      L₁ (DeformSpace.constDeform K A a) (DeformSpace.constDeform K A b) =
        L₂ (DeformSpace.constDeform K A a) (DeformSpace.constDeform K A b) := by
    intro a b
    dsimp only [L₁, L₂, F, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, LinearMap.smul_apply]
    rw [← DeformSpace.polyPoly_X_smul, DeformSpace.polyPoly_X_smul_constDeform,
      liftBilin_constDeform, liftBilin_constDeform, liftBilin_constDeform, liftBilin_constDeform,
      h₁, h₂, liftPolyMod_shiftMul, liftPolyMod_shiftMul, map_add,
      (shiftMul K[X] (DeformSpace K A)).map_smul]
  have heq := liftBilin_eq_of_constDeform hconst x y
  dsimp only [L₁, L₂, F, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk] at heq
  rw [DeformSpace.polyPoly_X_smul]; exact heq

variable [LeftSymmetricConformalAlgebra K A]

/-- The deformed $\lambda$-product $a \cdot^\omega_\lambda b = a_\lambda b + t \omega_\lambda(a, b)$
on $A[t]$ over $K[t]$ (Definition 4.1). -/
@[expose]
def linearDeformBilin (ω : LeftSymmTwoCochain K A A) :
    DeformSpace K A →ₗ[K[X]] DeformSpace K A →ₗ[K[X]]
      PolynomialModule K[X] (DeformSpace K A) :=
  liftBilin (LeftSymmetricConformalAlgebra.lprod (K := K)) +
    (Polynomial.X : K[X]) • liftBilin ω.toBilin

theorem linearDeformBilin_def (ω : LeftSymmTwoCochain K A A) :
    linearDeformBilin ω =
      liftBilin (LeftSymmetricConformalAlgebra.lprod (K := K)) +
        (Polynomial.X : K[X]) • liftBilin ω.toBilin := rfl

@[simp]
theorem linearDeformBilin_constDeform (ω : LeftSymmTwoCochain K A A) (a b : A) :
    linearDeformBilin ω (DeformSpace.constDeform K A a) (DeformSpace.constDeform K A b) =
      liftPolyMod K A (LeftSymmetricConformalAlgebra.lprod a b) +
        (Polynomial.X : K[X]) • liftPolyMod K A (ω a b) := by
  simp [linearDeformBilin]

theorem linearDeformBilin_partial_left (ω : LeftSymmTwoCochain K A A) (x y : DeformSpace K A) :
    linearDeformBilin ω ((Polynomial.X : K[X][X]) • x) y =
      -((Polynomial.X : K[X][X]) • linearDeformBilin ω x y) :=
  liftBilin_add_X_smul_partial_left
    (LeftSymmetricConformalAlgebra.lprod_partial_left (K := K)) ω.map_partial_left x y

theorem linearDeformBilin_partial_right (ω : LeftSymmTwoCochain K A A) (x y : DeformSpace K A) :
    linearDeformBilin ω x ((Polynomial.X : K[X][X]) • y) =
      shiftMul K[X] (DeformSpace K A) (linearDeformBilin ω x y) :=
  liftBilin_add_X_smul_partial_right
    (LeftSymmetricConformalAlgebra.lprod_partial_right (K := K)) ω.map_partial_right x y

/-- Definition 4.1: $\omega \in C^2(A, A)$ generates a linear deformation of $A$ if
$a \cdot^\omega_\lambda b = a_\lambda b + t \omega_\lambda(a, b)$ defines a left-symmetric
conformal algebra structure on $A[t]$ over $K[t]$. -/
@[expose]
def IsLinearDeformation (ω : LeftSymmTwoCochain K A A) : Prop :=
  ∀ x y z : DeformSpace K A,
    leftSymmAssocCross (linearDeformBilin ω) (linearDeformBilin ω) x y z = 0

/-- The deformed left-symmetric conformal algebra $(A[t], \cdot^\omega)$ over $K[t]$ when
$\omega$ generates a linear deformation of $A$. -/
@[expose, instance_reducible]
def deformedLeftSymmAlg (ω : LeftSymmTwoCochain K A A) (hω : IsLinearDeformation ω) :
    LeftSymmetricConformalAlgebra K[X] (DeformSpace K A) where
  lprod := (linearDeformBilin ω).restrictScalars K[X]
  lprod_partial_left := linearDeformBilin_partial_left ω
  lprod_partial_right := linearDeformBilin_partial_right ω
  lprod_assoc_symm x y z := sub_eq_zero.mp (hω x y z)

end DeformedAlgebra

end DeformBilin

end LinearDeformation

end Papers.arxiv_2210_00466
