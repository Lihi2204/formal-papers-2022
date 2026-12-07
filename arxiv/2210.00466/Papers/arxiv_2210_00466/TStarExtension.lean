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

public import Papers.arxiv_2210_00466.LinearDeformations
public import Papers.arxiv_2210_00466.CoadjointModules

/-!
# $T^*$-Extensions of Left-Symmetric Conformal Algebras

This module formalizes Section 6 of Zhao and Hou (*The cohomology of left-symmetric conformal
algebra and its applications*, `arXiv:2210.00466`), under standard Lean axioms:

1. **Conformal bilinear forms and quadratic left-symmetric conformal algebras**
   (Definitions 6.1 & 6.2): `ConformalBilinearForm`, `ConformalBilinearForm.IsSymmetric`,
   `ConformalBilinearForm.IsInvariant`, `ConformalBilinearForm.toDualHom`,
   `ConformalBilinearForm.IsNonDegenerate`, `IsQuadraticLeftSymmAlg`, and
   `AreIsometricQuadraticAlgs`.
2. **Coadjoint and $T^*$-extensions** (Propositions 6.3 & 6.4):
   `IsLeftSymmModuleTwoCocycle`, `twistedSemidirectLprod`,
   `coadjointExtensionLprod`, `coadjointExtensionLprod_isLeftSymmAlg_iff`,
   `tStarExtensionLprod`, `tStarExtensionLprod_isLeftSymmAlg_iff`, and `TStarExtension`.
3. **Canonical bilinear form on $T^*$-extensions** (Lemma 6.5):
   `tStarCanonicalForm`, `tStarCanonicalForm_isSymmetric`, `IsInvariantTwoCochain`,
   `tStarCanonicalForm_isInvariant_iff`, `tStarCanonicalForm_isNonDegenerate`,
   `tStarExtensionCanonicalForm`, `tStarExtension_isQuadratic`, and
   `tStarExtension_isQuadratic_iff`.
4. **Equivalence and isometric equivalence of $T^*$-extensions** (Theorem 6.6): formalized in
   `TStarExtensionEquiv`.

## Main declarations

- `Papers.arxiv_2210_00466.ConformalBilinearForm`,
  `Papers.arxiv_2210_00466.ConformalBilinearForm.IsSymmetric`,
  `Papers.arxiv_2210_00466.ConformalBilinearForm.IsInvariant`,
  `Papers.arxiv_2210_00466.ConformalBilinearForm.toDualHom`,
  `Papers.arxiv_2210_00466.ConformalBilinearForm.IsNonDegenerate`,
  `Papers.arxiv_2210_00466.IsQuadraticLeftSymmAlg`,
  `Papers.arxiv_2210_00466.AreIsometricQuadraticAlgs`
- `Papers.arxiv_2210_00466.IsLeftSymmModuleTwoCocycle`,
  `Papers.arxiv_2210_00466.coadjointExtensionLprod`,
  `Papers.arxiv_2210_00466.coadjointExtensionLprod_isLeftSymmAlg_iff`,
  `Papers.arxiv_2210_00466.tStarExtensionLprod`,
  `Papers.arxiv_2210_00466.tStarExtensionLprod_isLeftSymmAlg_iff`,
  `Papers.arxiv_2210_00466.TStarExtension`
- `Papers.arxiv_2210_00466.tStarCanonicalForm`,
  `Papers.arxiv_2210_00466.IsInvariantTwoCochain`,
  `Papers.arxiv_2210_00466.tStarCanonicalForm_isInvariant_iff`,
  `Papers.arxiv_2210_00466.tStarCanonicalForm_isNonDegenerate`,
  `Papers.arxiv_2210_00466.tStarExtensionCanonicalForm`,
  `Papers.arxiv_2210_00466.tStarExtension_isQuadratic`,
  `Papers.arxiv_2210_00466.tStarExtension_isQuadratic_iff`
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section Helpers

theorem polyMod_map_id {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    (P : PolynomialModule K M) : PolynomialModule.map K LinearMap.id P = P :=
  polyMod_linear_eq (K := K) (PolynomialModule.map K LinearMap.id) LinearMap.id
    (fun _ _ ↦ by simp) P

theorem polyMod_map_zero_lin {K M N : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (P : PolynomialModule K M) :
    PolynomialModule.map K (0 : M →ₗ[K] N) P = 0 :=
  polyMod_linear_eq (K := K) (PolynomialModule.map K (0 : M →ₗ[K] N)) 0 (fun _ _ ↦ by simp) P

theorem polyMod_map_comp {K M₁ M₂ M₃ : Type*} [CommRing K]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [AddCommGroup M₃] [Module K M₃] (g : M₂ →ₗ[K] M₃) (f : M₁ →ₗ[K] M₂)
    (P : PolynomialModule K M₁) :
    PolynomialModule.map K (g.comp f) P = PolynomialModule.map K g (PolynomialModule.map K f P) :=
  polyMod_linear_eq (K := K) (PolynomialModule.map K (g.comp f))
    ((PolynomialModule.map K g).comp (PolynomialModule.map K f)) (fun _ _ ↦ by simp) P

theorem polyMod_map_add_lin {K M₁ M₂ : Type*} [CommRing K]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (f g : M₁ →ₗ[K] M₂) (P : PolynomialModule K M₁) :
    PolynomialModule.map K (f + g) P = PolynomialModule.map K f P + PolynomialModule.map K g P :=
  polyMod_linear_eq (K := K) (PolynomialModule.map K (f + g))
    (PolynomialModule.map K f + PolynomialModule.map K g)
    (fun _ _ ↦ by simp only [PolynomialModule.map_single, LinearMap.add_apply,
      PolynomialModule.single_add]) P

private lemma lTensor_comp_apply {K R M₁ M₂ M₃ : Type*} [CommRing K] [CommSemiring R] [Algebra K R]
    [AddCommMonoid M₁] [Module K M₁] [AddCommMonoid M₂] [Module K M₂]
    [AddCommMonoid M₃] [Module K M₃] (g : M₂ →ₗ[K] M₃) (f : M₁ →ₗ[K] M₂) (v : R ⊗[K] M₁) :
    LinearMap.lTensor R g (LinearMap.lTensor R f v) = LinearMap.lTensor R (g.comp f) v :=
  tensor_linear_eq (K := K) ((LinearMap.lTensor R g).comp (LinearMap.lTensor R f))
    (LinearMap.lTensor R (g.comp f)) (fun _ _ ↦ by simp) v

private lemma lTensor_zero_apply {K R M₁ M₂ : Type*} [CommRing K] [CommSemiring R] [Algebra K R]
    [AddCommMonoid M₁] [Module K M₁] [AddCommMonoid M₂] [Module K M₂] (v : R ⊗[K] M₁) :
    LinearMap.lTensor R (0 : M₁ →ₗ[K] M₂) v = 0 :=
  tensor_linear_eq (K := K) (LinearMap.lTensor R (0 : M₁ →ₗ[K] M₂)) 0 (fun _ _ ↦ by simp) v

private lemma evalMapAt_comp {K σ N₁ N₂ M₁ : Type*} [CommRing K]
    [AddCommGroup N₁] [Module K N₁] [AddCommGroup N₂] [Module K N₂]
    [AddCommGroup M₁] [Module K M₁] [Module K[X] M₁] [IsScalarTower K K[X] M₁]
    (p : MvPolynomial σ K[X]) (F : N₂ →ₗ[K] PolynomialModule K M₁) (h : N₁ →ₗ[K] N₂)
    (v : MvPolynomial σ K ⊗[K] N₁) :
    evalMapAt K M₁ σ p (F.comp h) v =
      evalMapAt K M₁ σ p F (LinearMap.lTensor (MvPolynomial σ K) h v) :=
  tensor_linear_eq (K := K) (evalMapAt K M₁ σ p (F.comp h))
    ((evalMapAt K M₁ σ p F).comp (LinearMap.lTensor (MvPolynomial σ K) h))
    (fun _ _ ↦ by simp) v

section ProdHelpers

variable {K U V : Type*} [CommRing K] [AddCommGroup U] [Module K U] [Module K[X] U]
  [IsScalarTower K K[X] U] [AddCommGroup V] [Module K V] [Module K[X] V] [IsScalarTower K K[X] V]

private lemma prod_fst_inl : ((LinearMap.fst K[X] U V).restrictScalars K).comp
    ((LinearMap.inl K[X] U V).restrictScalars K) = LinearMap.id := rfl
private lemma prod_fst_inr : ((LinearMap.fst K[X] U V).restrictScalars K).comp
    ((LinearMap.inr K[X] U V).restrictScalars K) = 0 := rfl

end ProdHelpers

theorem prod_snd_inl (K U V : Type*) [CommRing K]
    [AddCommGroup U] [Module K U] [Module K[X] U] [IsScalarTower K K[X] U]
    [AddCommGroup V] [Module K V] [Module K[X] V] [IsScalarTower K K[X] V] :
    ((LinearMap.snd K[X] U V).restrictScalars K).comp
      ((LinearMap.inl K[X] U V).restrictScalars K) = 0 := rfl

theorem prod_snd_inr (K U V : Type*) [CommRing K]
    [AddCommGroup U] [Module K U] [Module K[X] U] [IsScalarTower K K[X] U]
    [AddCommGroup V] [Module K V] [Module K[X] V] [IsScalarTower K K[X] V] :
    ((LinearMap.snd K[X] U V).restrictScalars K).comp
      ((LinearMap.inr K[X] U V).restrictScalars K) = LinearMap.id := rfl

theorem poly_smul_comp (K : Type*) [CommRing K] (r : K) (p q : K[X]) :
    (r • p).comp q = r • p.comp q := by
  rw [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp, ← Polynomial.smul_eq_C_mul]

end Helpers

section ConformalBilinearForms

/-- A conformal bilinear form on a $K[\partial]$-module $A$ (Definition 6.1): a $K$-bilinear map
$B_\lambda : A \times A \to K[\lambda]$ satisfying
$B_\lambda(\partial a, b) = -\lambda B_\lambda(a, b)$ and
$B_\lambda(a, \partial b) = \lambda B_\lambda(a, b)$. -/
structure ConformalBilinearForm (K A : Type*) [CommRing K]
    [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A] where
  /-- Underlying $K$-bilinear polynomial pairing $B_\lambda(a, b) \in K[\lambda]$. -/
  toBilin : A →ₗ[K] A →ₗ[K] K[X]
  /-- Left sesquilinearity $B_\lambda(\partial a, b) = -\lambda B_\lambda(a, b)$. -/
  map_partial_left' (a b : A) :
    toBilin ((Polynomial.X : K[X]) • a) b = -((Polynomial.X : K[X]) • toBilin a b)
  /-- Right sesquilinearity $B_\lambda(a, \partial b) = \lambda B_\lambda(a, b)$. -/
  map_partial_right' (a b : A) :
    toBilin a ((Polynomial.X : K[X]) • b) = (Polynomial.X : K[X]) • toBilin a b

namespace ConformalBilinearForm

variable {K A : Type*} [CommRing K]
  [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]

instance instFunLike : FunLike (ConformalBilinearForm K A) A (A →ₗ[K] K[X]) where
  coe B := B.toBilin
  coe_injective B₁ B₂ h := by cases B₁; cases B₂; congr 1; exact LinearMap.ext (congrFun h)

@[ext]
theorem ext {B₁ B₂ : ConformalBilinearForm K A} (h : ∀ a b, B₁ a b = B₂ a b) : B₁ = B₂ :=
  DFunLike.ext B₁ B₂ fun a ↦ LinearMap.ext (h a)

@[simp] theorem toBilin_apply (B : ConformalBilinearForm K A) (a b : A) :
    B.toBilin a b = B a b := rfl
@[simp] theorem coe_mk (f : A →ₗ[K] A →ₗ[K] K[X]) (h1 h2) (a b : A) :
    (⟨f, h1, h2⟩ : ConformalBilinearForm K A) a b = f a b := rfl
@[simp] theorem map_zero_left (B : ConformalBilinearForm K A) (b : A) : B 0 b = 0 := by
  simp [← toBilin_apply]
@[simp] theorem map_zero_right (B : ConformalBilinearForm K A) (a : A) : B a 0 = 0 := (B a).map_zero
@[simp] theorem map_add_left (B : ConformalBilinearForm K A) (a₁ a₂ b : A) :
    B (a₁ + a₂) b = B a₁ b + B a₂ b := by simp [← toBilin_apply]
@[simp] theorem map_add_right (B : ConformalBilinearForm K A) (a b₁ b₂ : A) :
    B a (b₁ + b₂) = B a b₁ + B a b₂ := (B a).map_add b₁ b₂
@[simp] theorem map_sub_left (B : ConformalBilinearForm K A) (a₁ a₂ b : A) :
    B (a₁ - a₂) b = B a₁ b - B a₂ b := by simp [← toBilin_apply]
@[simp] theorem map_sub_right (B : ConformalBilinearForm K A) (a b₁ b₂ : A) :
    B a (b₁ - b₂) = B a b₁ - B a b₂ := (B a).map_sub b₁ b₂
@[simp] theorem map_neg_left (B : ConformalBilinearForm K A) (a b : A) : B (-a) b = -B a b := by
  simp [← toBilin_apply]
@[simp] theorem map_neg_right (B : ConformalBilinearForm K A) (a b : A) : B a (-b) = -B a b :=
  (B a).map_neg b
@[simp] theorem map_smul_left (B : ConformalBilinearForm K A) (r : K) (a b : A) :
    B (r • a) b = r • B a b := by simp [← toBilin_apply]
theorem map_smul_right (B : ConformalBilinearForm K A) (r : K) (a b : A) :
    B a (r • b) = r • B a b := (B a).map_smul r b
@[simp] theorem map_partial_left (B : ConformalBilinearForm K A) (a b : A) :
    B ((Polynomial.X : K[X]) • a) b = -((Polynomial.X : K[X]) • B a b) := B.map_partial_left' a b
@[simp] theorem map_partial_right (B : ConformalBilinearForm K A) (a b : A) :
    B a ((Polynomial.X : K[X]) • b) = (Polynomial.X : K[X]) • B a b := B.map_partial_right' a b

instance instZero : Zero (ConformalBilinearForm K A) :=
  ⟨⟨0, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩
@[simp] theorem zero_apply (a b : A) : (0 : ConformalBilinearForm K A) a b = 0 := rfl

instance instSMulK : SMul K (ConformalBilinearForm K A) :=
  ⟨fun r B ↦ ⟨r • B.toBilin,
    fun a b ↦ by simp [toBilin_apply, smul_neg],
    fun a b ↦ by simp [toBilin_apply]⟩⟩

@[simp] theorem smul_apply (r : K) (B : ConformalBilinearForm K A) (a b : A) :
    (r • B) a b = r • B a b := rfl

/-- View a conformal bilinear form $B_\lambda : A \times A \to K[\lambda]$ in
`PolynomialModule K (TrivialPartial K)` via `trivPolyEquiv`. -/
def toPolyBilin (B : ConformalBilinearForm K A) :
    A →ₗ[K] A →ₗ[K] PolynomialModule K (TrivialPartial K) where
  toFun a := ((trivPolyEquiv K).symm.toLinearMap.restrictScalars K).comp (B.toBilin a)
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ by simp [toBilin_apply]
  map_smul' r a := LinearMap.ext fun b ↦ by
    change (trivPolyEquiv K).symm (B (r • a) b) = r • (trivPolyEquiv K).symm (B a b)
    rw [map_smul_left, trivPolyEquiv_symm_smul]

@[simp]
theorem toPolyBilin_apply (B : ConformalBilinearForm K A) (a b : A) :
    B.toPolyBilin a b = (trivPolyEquiv K).symm (B a b) := by
  simp [toPolyBilin, toBilin_apply]

theorem toPolyBilin_conformal (B : ConformalBilinearForm K A) (a b : A) :
    B.toPolyBilin a ((Polynomial.X : K[X]) • b) =
      shiftMul K (TrivialPartial K) (B.toPolyBilin a b) := by
  rw [toPolyBilin_apply, map_partial_right, LinearEquiv.map_smul, shiftMul_trivialPartial_eq,
    toPolyBilin_apply]

/-- A conformal bilinear form $B$ is symmetric if $B_\lambda(a, b) = B_{-\lambda}(b, a)$
(Definition 6.1). -/
@[expose] def IsSymmetric (B : ConformalBilinearForm K A) : Prop :=
  ∀ a b : A, B a b = (B b a).comp (-Polynomial.X)

/-- A conformal bilinear form $B$ on a left-symmetric conformal algebra $A$ is invariant if
$B_{\lambda+\mu}(a_\lambda b, c) - B_\lambda(a, b_\mu c) =
B_{\lambda+\mu}(b_\mu a, c) - B_\mu(b, a_\lambda c)$ (Definition 6.1). -/
@[expose]
def IsInvariant [LeftSymmetricConformalAlgebra K A] (B : ConformalBilinearForm K A) : Prop :=
  ∀ a b c : A,
    evalMapAt K (TrivialPartial K) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
        (B.toPolyBilin.flip c) (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0)
          (LeftSymmetricConformalAlgebra.lprod a b)) -
      evalMapAt K (TrivialPartial K) (Fin 2) (MvPolynomial.X 0) (B.toPolyBilin a)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1)
          (LeftSymmetricConformalAlgebra.lprod b c)) =
    evalMapAt K (TrivialPartial K) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
        (B.toPolyBilin.flip c) (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1)
          (LeftSymmetricConformalAlgebra.lprod b a)) -
      evalMapAt K (TrivialPartial K) (Fin 2) (MvPolynomial.X 1) (B.toPolyBilin b)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0)
          (LeftSymmetricConformalAlgebra.lprod a c))

/-- The $K[\partial]$-module homomorphism $\varphi : A \to A^{*c}$ induced by $B$, defined by
$\varphi(a)_\lambda(b) = B_\lambda(a, b)$ (Definition 6.1). -/
def toDualHom (B : ConformalBilinearForm K A) : A →ₗ[K[X]] ConformalDual K A :=
  partialLinearOfX
    { toFun := fun a ↦
        { toLinearMap := B.toPolyBilin a
          map_partial' := B.toPolyBilin_conformal a }
      map_add' := fun a₁ a₂ ↦ ConformalLinearMap.ext fun b ↦ by simp
      map_smul' := fun r a ↦ ConformalLinearMap.ext fun b ↦ by simp }
    (fun a ↦ ConformalLinearMap.ext fun b ↦ by
      change B.toPolyBilin ((Polynomial.X : K[X]) • a) b =
        ((Polynomial.X : K[X]) •
          ({ toLinearMap := B.toPolyBilin a, map_partial' := B.toPolyBilin_conformal a } :
            ConformalDual K A)) b
      rw [ConformalLinearMap.partial_smul_apply, toPolyBilin_apply, map_partial_left, map_neg,
        LinearEquiv.map_smul]
      change -((Polynomial.X : K[X]) • (trivPolyEquiv K).symm (B a b)) =
        -((Polynomial.X : K[X]) • B.toPolyBilin a b)
      rw [toPolyBilin_apply])

@[simp]
theorem toDualHom_apply (B : ConformalBilinearForm K A) (a b : A) :
    B.toDualHom a b = B.toPolyBilin a b := by
  simp [toDualHom]

/-- A conformal bilinear form $B$ is non-degenerate if $\varphi : A \to A^{*c}$ is a
$K[\partial]$-module isomorphism (Definition 6.1). -/
@[expose] def IsNonDegenerate (B : ConformalBilinearForm K A) : Prop :=
  Function.Bijective B.toDualHom

/-- The $K[\partial]$-linear equivalence $A \simeq_{K[\partial]} A^{*c}$ associated to a
non-degenerate conformal bilinear form $B$. -/
def toDualEquiv {B : ConformalBilinearForm K A} (hB : B.IsNonDegenerate) :
    A ≃ₗ[K[X]] ConformalDual K A :=
  LinearEquiv.ofBijective B.toDualHom hB

end ConformalBilinearForm

/-- A left-symmetric conformal algebra $A$ equipped with a conformal bilinear form $B$ is a
quadratic left-symmetric conformal algebra if $B$ is symmetric, invariant, and non-degenerate
(Definition 6.2). -/
@[expose] def IsQuadraticLeftSymmAlg (K A : Type*) [CommRing K]
    [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
    [LeftSymmetricConformalAlgebra K A] (B : ConformalBilinearForm K A) : Prop :=
  B.IsSymmetric ∧ B.IsInvariant ∧ B.IsNonDegenerate

/-- Two quadratic left-symmetric conformal algebras $(A, B)$ and $(A', B')$ are isometric if
there exists a left-symmetric conformal algebra isomorphism $\varphi : A \to A'$ satisfying
$B'_\lambda(\varphi(a), \varphi(b)) = B_\lambda(a, b)$ for all $a, b \in A$
(Definition 6.2). -/
@[expose] def AreIsometricQuadraticAlgs (K A A' : Type*) [CommRing K]
    [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
    [LeftSymmetricConformalAlgebra K A]
    [AddCommGroup A'] [Module K A'] [Module K[X] A'] [IsScalarTower K K[X] A']
    [LeftSymmetricConformalAlgebra K A']
    (B : ConformalBilinearForm K A) (B' : ConformalBilinearForm K A') : Prop :=
  ∃ φ : LeftSymmetricConformalEquiv K A A', ∀ a b : A, B' (φ a) (φ b) = B a b

end ConformalBilinearForms

section ModuleTwoCocyclesAndExtensions

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
  [Module K[X] A] [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A]

/-- Condition for a conformal $2$-cochain $\omega \in C^2(A, M)$ to be a $2$-cocycle of $A$
with coefficients in a conformal $A$-module $M$ (Eq. (19), `main.tex:693`). -/
@[expose] def IsLeftSymmModuleTwoCocycle {M : Type*} [AddCommGroup M] [Module K M]
    [Module K[X] M] [IsScalarTower K K[X] M] [LeftSymmetricConformalModule K A M]
    (ω : LeftSymmTwoCochain K A M) : Prop :=
  ∀ a b c : A,
    evalMapAt K M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (ω.toBilin.flip c)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (LeftSymmetricConformalAlgebra.lprod a b)) +
      evalMapAt K M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
        (LeftSymmetricConformalModule.rsmul.flip c)
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 0) (ω a b)) -
      evalMapAt K M (Fin 2) (MvPolynomial.X 0) (ω a)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (LeftSymmetricConformalAlgebra.lprod b c)) -
      evalMapAt K M (Fin 2) (MvPolynomial.X 0) (LeftSymmetricConformalModule.lsmul a)
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1) (ω b c)) =
    evalMapAt K M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (ω.toBilin.flip c)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (LeftSymmetricConformalAlgebra.lprod b a)) +
      evalMapAt K M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
        (LeftSymmetricConformalModule.rsmul.flip c)
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1) (ω b a)) -
      evalMapAt K M (Fin 2) (MvPolynomial.X 1) (ω b)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (LeftSymmetricConformalAlgebra.lprod a c)) -
      evalMapAt K M (Fin 2) (MvPolynomial.X 1) (LeftSymmetricConformalModule.lsmul b)
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 0) (ω a c))

/-- Explicit-module shorthand for `IsLeftSymmModuleTwoCocycle`. -/
abbrev IsModuleTwoCocycle {M : Type*} [AddCommGroup M] [Module K M]
    [Module K[X] M] [IsScalarTower K K[X] M]
    (inst : LeftSymmetricConformalModule K A M) (ω : LeftSymmTwoCochain K A M) : Prop :=
  @IsLeftSymmModuleTwoCocycle K A _ _ _ _ _ _ M _ _ _ _ inst ω

theorem isLeftSymmModuleTwoCocycle_zero {M : Type*} [AddCommGroup M] [Module K M]
    [Module K[X] M] [IsScalarTower K K[X] M] [LeftSymmetricConformalModule K A M] :
    IsLeftSymmModuleTwoCocycle (0 : LeftSymmTwoCochain K A M) := fun _ _ _ ↦ by
  have h0 : (0 : LeftSymmTwoCochain K A M).toBilin = 0 := rfl
  have h0' : ∀ x : A, (0 : LeftSymmTwoCochain K A M) x = 0 := fun _ ↦ rfl
  have hfl : ∀ c : A, (0 : A →ₗ[K] A →ₗ[K] PolynomialModule K M).flip c = 0 := fun c ↦ by
    ext; simp
  simp [h0, h0', hfl, evalMapAt_zero_left]

/-- For coefficients in the adjoint module $(A, L_A, R_A)$, `IsLeftSymmModuleTwoCocycle` coincides
with `IsLeftSymmTwoCocycle`. -/
theorem isLeftSymmModuleTwoCocycle_adjoint_iff (ω : LeftSymmTwoCochain K A A) :
    IsModuleTwoCocycle (LeftSymmetricConformalAlgebra.adjointModule K A) ω ↔
      IsLeftSymmTwoCocycle ω := by
  refine forall₃_congr fun a b c ↦ ?_
  dsimp only [LeftSymmetricConformalModule.lsmul, LeftSymmetricConformalModule.rsmul]
  rw [leftSymmAssocCross_def, leftSymmAssocCross_def, ← sub_eq_zero]
  have hw : ∀ x : A, ω.toBilin x = ω x := fun _ ↦ rfl
  simp only [hw]
  constructor <;> (intro h; refine Eq.trans ?_ h; abel)

private lemma shiftMul_polyMod_map {N₁ N₂ : Type*} [AddCommGroup N₁] [Module K N₁]
    [Module K[X] N₁] [IsScalarTower K K[X] N₁] [AddCommGroup N₂] [Module K N₂]
    [Module K[X] N₂] [IsScalarTower K K[X] N₂]
    (h : N₁ →ₗ[K[X]] N₂) (P : PolynomialModule K N₁) :
    shiftMul K N₂ (PolynomialModule.map K (h.restrictScalars K) P) =
      PolynomialModule.map K (h.restrictScalars K) (shiftMul K N₁ P) := by
  rw [shiftMul_apply, shiftMul_apply, map_add, PolynomialModule.map_smul,
    Algebra.algebraMap_self, Polynomial.map_id]
  congr 1
  refine polyMod_linear_eq (K := K)
    ((partialPolyMap K N₂).comp (PolynomialModule.map K (h.restrictScalars K)))
    ((PolynomialModule.map K (h.restrictScalars K)).comp (partialPolyMap K N₁))
    (fun k n ↦ by simp [partialPolyMap_single, h.map_smul]) P

/-- The twisted semidirect product $\lambda$-product on $A \times M$:
$(a + u) \cdot^\omega_\lambda (b + v) = a_\lambda b + \omega_\lambda(a, b) + l(a)_\lambda v +
r(b)_{-\partial-\lambda} u$. -/
def twistedSemidirectLprod {M : Type*} [AddCommGroup M] [Module K M]
    [Module K[X] M] [IsScalarTower K K[X] M]
    (l r : A →ₗ[K[X]] Cend K M) (ω : LeftSymmTwoCochain K A M) :
    (A × M) →ₗ[K] (A × M) →ₗ[K] PolynomialModule K (A × M) where
  toFun x :=
    { toFun := fun y ↦
        PolynomialModule.map K ((LinearMap.inl K[X] A M).restrictScalars K)
            (LeftSymmetricConformalAlgebra.lprod x.1 y.1) +
          PolynomialModule.map K ((LinearMap.inr K[X] A M).restrictScalars K)
            (ω x.1 y.1 + l x.1 y.2 + substNegShift K M (r y.1 x.2))
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, ConformalLinearMap.map_add,
          ConformalLinearMap.add_apply]; abel
      map_smul' := fun s y ↦ by
        have hr : r (s • y.1) = s • r y.1 := (r.restrictScalars K).map_smul s y.1
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, hr, map_add, map_smul,
          ConformalLinearMap.map_smul, ConformalLinearMap.smul_apply, smul_add] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [Prod.fst_add, Prod.snd_add, LeftSymmTwoCochain.map_add_left, map_add,
      ConformalLinearMap.map_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      ConformalLinearMap.add_apply]; abel
  map_smul' s x := LinearMap.ext fun y ↦ by
    have hl : l (s • x.1) = s • l x.1 := (l.restrictScalars K).map_smul s x.1
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, LeftSymmTwoCochain.map_smul_left,
      hl, map_add, map_smul, ConformalLinearMap.map_smul, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, ConformalLinearMap.smul_apply, smul_add]

@[simp]
theorem twistedSemidirectLprod_apply {M : Type*} [AddCommGroup M] [Module K M]
    [Module K[X] M] [IsScalarTower K K[X] M]
    (l r : A →ₗ[K[X]] Cend K M) (ω : LeftSymmTwoCochain K A M) (x y : A × M) :
    twistedSemidirectLprod l r ω x y =
      PolynomialModule.map K ((LinearMap.inl K[X] A M).restrictScalars K)
          (LeftSymmetricConformalAlgebra.lprod x.1 y.1) +
        PolynomialModule.map K ((LinearMap.inr K[X] A M).restrictScalars K)
          (ω x.1 y.1 + l x.1 y.2 + substNegShift K M (r y.1 x.2)) := by rfl

private lemma twistedSemidirect_assoc_components {M : Type*} [AddCommGroup M] [Module K M]
    [Module K[X] M] [IsScalarTower K K[X] M]
    (l r : A →ₗ[K[X]] Cend K M) (ω : LeftSymmTwoCochain K A M) (x y z : A × M) :
    let lp := twistedSemidirectLprod l r ω
    let x0 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 1
    let lhs := evalMapAt K (A × M) (Fin 2) (x0 + x1) (lp.flip z)
        (evalOnePolyAt K (A × M) (Fin 2) x0 (lp x y)) -
      evalMapAt K (A × M) (Fin 2) x0 (lp x) (evalOnePolyAt K (A × M) (Fin 2) x1 (lp y z))
    let rhs := evalMapAt K (A × M) (Fin 2) (x0 + x1) (lp.flip z)
        (evalOnePolyAt K (A × M) (Fin 2) x1 (lp y x)) -
      evalMapAt K (A × M) (Fin 2) x1 (lp y) (evalOnePolyAt K (A × M) (Fin 2) x0 (lp x z))
    LinearMap.lTensor (MvPolynomial (Fin 2) K)
        ((LinearMap.fst K[X] A M).restrictScalars K) (lhs - rhs) =
      (evalMapAt K A (Fin 2) (x0 + x1) (LeftSymmetricConformalAlgebra.lprod.flip z.1)
          (evalOnePolyAt K A (Fin 2) x0 (LeftSymmetricConformalAlgebra.lprod x.1 y.1)) -
        evalMapAt K A (Fin 2) x0 (LeftSymmetricConformalAlgebra.lprod x.1)
          (evalOnePolyAt K A (Fin 2) x1 (LeftSymmetricConformalAlgebra.lprod y.1 z.1))) -
      (evalMapAt K A (Fin 2) (x0 + x1) (LeftSymmetricConformalAlgebra.lprod.flip z.1)
          (evalOnePolyAt K A (Fin 2) x1 (LeftSymmetricConformalAlgebra.lprod y.1 x.1)) -
        evalMapAt K A (Fin 2) x1 (LeftSymmetricConformalAlgebra.lprod y.1)
          (evalOnePolyAt K A (Fin 2) x0 (LeftSymmetricConformalAlgebra.lprod x.1 z.1))) ∧
    LinearMap.lTensor (MvPolynomial (Fin 2) K)
        ((LinearMap.snd K[X] A M).restrictScalars K) (lhs - rhs) =
      ((evalMapAt K M (Fin 2) (x0 + x1) ((lsmulOfMaps l).flip z.2)
          (evalOnePolyAt K A (Fin 2) x0 (LeftSymmetricConformalAlgebra.lprod x.1 y.1)) -
        evalMapAt K M (Fin 2) x0 (lsmulOfMaps l x.1)
          (evalOnePolyAt K M (Fin 2) x1 (lsmulOfMaps l y.1 z.2))) -
      (evalMapAt K M (Fin 2) (x0 + x1) ((lsmulOfMaps l).flip z.2)
          (evalOnePolyAt K A (Fin 2) x1 (LeftSymmetricConformalAlgebra.lprod y.1 x.1)) -
        evalMapAt K M (Fin 2) x1 (lsmulOfMaps l y.1)
          (evalOnePolyAt K M (Fin 2) x0 (lsmulOfMaps l x.1 z.2)))) +
      ((evalMapAt K M (Fin 2) (x0 + x1) ((rsmulOfMaps r).flip z.1)
          (evalOnePolyAt K M (Fin 2) x0 (lsmulOfMaps l x.1 y.2)) -
        evalMapAt K M (Fin 2) x0 (lsmulOfMaps l x.1)
          (evalOnePolyAt K M (Fin 2) x1 (rsmulOfMaps r y.2 z.1))) -
      (evalMapAt K M (Fin 2) (x0 + x1) ((rsmulOfMaps r).flip z.1)
          (evalOnePolyAt K M (Fin 2) x1 (rsmulOfMaps r y.2 x.1)) -
        evalMapAt K M (Fin 2) x1 (rsmulOfMaps r y.2)
          (evalOnePolyAt K A (Fin 2) x0 (LeftSymmetricConformalAlgebra.lprod x.1 z.1)))) -
      ((evalMapAt K M (Fin 2) (x0 + x1) ((rsmulOfMaps r).flip z.1)
          (evalOnePolyAt K M (Fin 2) x1 (lsmulOfMaps l y.1 x.2)) -
        evalMapAt K M (Fin 2) x1 (lsmulOfMaps l y.1)
          (evalOnePolyAt K M (Fin 2) x0 (rsmulOfMaps r x.2 z.1))) -
      (evalMapAt K M (Fin 2) (x0 + x1) ((rsmulOfMaps r).flip z.1)
          (evalOnePolyAt K M (Fin 2) x0 (rsmulOfMaps r x.2 y.1)) -
        evalMapAt K M (Fin 2) x0 (rsmulOfMaps r x.2)
          (evalOnePolyAt K A (Fin 2) x1 (LeftSymmetricConformalAlgebra.lprod y.1 z.1)))) +
      ((evalMapAt K M (Fin 2) (x0 + x1) (ω.toBilin.flip z.1)
          (evalOnePolyAt K A (Fin 2) x0 (LeftSymmetricConformalAlgebra.lprod x.1 y.1)) +
        evalMapAt K M (Fin 2) (x0 + x1) ((rsmulOfMaps r).flip z.1)
          (evalOnePolyAt K M (Fin 2) x0 (ω x.1 y.1)) -
        evalMapAt K M (Fin 2) x0 (ω x.1)
          (evalOnePolyAt K A (Fin 2) x1 (LeftSymmetricConformalAlgebra.lprod y.1 z.1)) -
        evalMapAt K M (Fin 2) x0 (lsmulOfMaps l x.1)
          (evalOnePolyAt K M (Fin 2) x1 (ω y.1 z.1))) -
      (evalMapAt K M (Fin 2) (x0 + x1) (ω.toBilin.flip z.1)
          (evalOnePolyAt K A (Fin 2) x1 (LeftSymmetricConformalAlgebra.lprod y.1 x.1)) +
        evalMapAt K M (Fin 2) (x0 + x1) ((rsmulOfMaps r).flip z.1)
          (evalOnePolyAt K M (Fin 2) x1 (ω y.1 x.1)) -
        evalMapAt K M (Fin 2) x1 (ω y.1)
          (evalOnePolyAt K A (Fin 2) x0 (LeftSymmetricConformalAlgebra.lprod x.1 z.1)) -
        evalMapAt K M (Fin 2) x1 (lsmulOfMaps l y.1)
          (evalOnePolyAt K M (Fin 2) x0 (ω x.1 z.1)))) := by
  dsimp only
  let x0 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 1
  let fstKX := LinearMap.fst K[X] A M
  let sndKX := LinearMap.snd K[X] A M
  let inlKX := LinearMap.inl K[X] A M
  let inrKX := LinearMap.inr K[X] A M
  let fstK := fstKX.restrictScalars K
  let sndK := sndKX.restrictScalars K
  let inlK := inlKX.restrictScalars K
  let inrK := inrKX.restrictScalars K
  have hfst_gen : ∀ (p q : MvPolynomial (Fin 2) K[X])
      (F : (A × M) →ₗ[K] PolynomialModule K (A × M))
      (FA : A →ₗ[K] PolynomialModule K A) (u v : A × M),
      (∀ t : A × M, PolynomialModule.map K fstK (F t) = FA t.1) →
      LinearMap.lTensor (MvPolynomial (Fin 2) K) fstK
        (evalMapAt K (A × M) (Fin 2) p F (evalOnePolyAt K (A × M) (Fin 2) q
          (twistedSemidirectLprod l r ω u v))) =
      evalMapAt K A (Fin 2) p FA
        (evalOnePolyAt K A (Fin 2) q (LeftSymmetricConformalAlgebra.lprod u.1 v.1)) := by
    intro p q F FA u v hF
    rw [evalMapAt_lTensor K fstK fstKX p F FA hF]
    simp only [twistedSemidirectLprod_apply, map_add, ← evalOnePolyAt_map, lTensor_comp_apply]
    simp only [fstK, fstKX, prod_fst_inl, prod_fst_inr, LinearMap.lTensor_id, LinearMap.id_apply,
      lTensor_zero_apply, map_zero, add_zero]
  have hsnd_split : ∀ (p q : MvPolynomial (Fin 2) K[X]) (u v : A × M)
      (F : (A × M) →ₗ[K] PolynomialModule K (A × M))
      (FA : A →ₗ[K] PolynomialModule K M) (FM : M →ₗ[K] PolynomialModule K M),
      (∀ t : A × M, PolynomialModule.map K sndK (F t) = FA t.1 + FM t.2) →
      LinearMap.lTensor (MvPolynomial (Fin 2) K) sndK
        (evalMapAt K (A × M) (Fin 2) p F (evalOnePolyAt K (A × M) (Fin 2) q
          (twistedSemidirectLprod l r ω u v))) =
      evalMapAt K M (Fin 2) p FA
          (evalOnePolyAt K A (Fin 2) q (LeftSymmetricConformalAlgebra.lprod u.1 v.1)) +
        evalMapAt K M (Fin 2) p FM
          (evalOnePolyAt K M (Fin 2) q
            (ω u.1 v.1 + l u.1 v.2 + substNegShift K M (r v.1 u.2))) := by
    intro p q u v F FA FM hF
    rw [evalMapAt_lTensor K (LinearMap.id : (A × M) →ₗ[K] (A × M)) sndKX p F
      (FA.comp fstK + FM.comp sndK)
      (fun t ↦ by dsimp only [fstK, sndK, fstKX, sndKX]; exact hF t)]
    simp only [LinearMap.lTensor_id, LinearMap.id_apply, twistedSemidirectLprod_apply, map_add,
      ← evalOnePolyAt_map, evalMapAt_add_left, evalMapAt_comp, lTensor_comp_apply]
    simp only [fstK, sndK, fstKX, sndKX, prod_fst_inl, prod_fst_inr, prod_snd_inl, prod_snd_inr,
      LinearMap.lTensor_id, LinearMap.id_apply, lTensor_zero_apply, map_zero, add_zero, zero_add]
  have hsnd_out : ∀ (p q : MvPolynomial (Fin 2) K[X]) (u v w : A × M),
      LinearMap.lTensor (MvPolynomial (Fin 2) K) sndK
        (evalMapAt K (A × M) (Fin 2) p ((twistedSemidirectLprod l r ω).flip w)
          (evalOnePolyAt K (A × M) (Fin 2) q (twistedSemidirectLprod l r ω u v))) =
      evalMapAt K M (Fin 2) p (ω.toBilin.flip w.1)
          (evalOnePolyAt K A (Fin 2) q (LeftSymmetricConformalAlgebra.lprod u.1 v.1)) +
        evalMapAt K M (Fin 2) p ((lsmulOfMaps l).flip w.2)
          (evalOnePolyAt K A (Fin 2) q (LeftSymmetricConformalAlgebra.lprod u.1 v.1)) +
        evalMapAt K M (Fin 2) p ((rsmulOfMaps r).flip w.1)
          (evalOnePolyAt K M (Fin 2) q (ω u.1 v.1)) +
        evalMapAt K M (Fin 2) p ((rsmulOfMaps r).flip w.1)
          (evalOnePolyAt K M (Fin 2) q (lsmulOfMaps l u.1 v.2)) +
        evalMapAt K M (Fin 2) p ((rsmulOfMaps r).flip w.1)
          (evalOnePolyAt K M (Fin 2) q (rsmulOfMaps r u.2 v.1)) := by
    intro p q u v w
    rw [hsnd_split p q u v _ (ω.toBilin.flip w.1 + (lsmulOfMaps l).flip w.2)
      ((rsmulOfMaps r).flip w.1) (fun t ↦ by
        simp only [sndK, sndKX, LinearMap.flip_apply, twistedSemidirectLprod_apply, map_add,
          ← polyMod_map_comp, prod_snd_inl, prod_snd_inr, polyMod_map_zero_lin, polyMod_map_id,
          zero_add, LinearMap.add_apply, LeftSymmTwoCochain.toBilin_apply, lsmulOfMaps_apply,
          rsmulOfMaps_apply])]
    simp only [map_add, evalMapAt_add_left]; abel
  have hsnd_in : ∀ (p q : MvPolynomial (Fin 2) K[X]) (u v w : A × M),
      LinearMap.lTensor (MvPolynomial (Fin 2) K) sndK
        (evalMapAt K (A × M) (Fin 2) p (twistedSemidirectLprod l r ω u)
          (evalOnePolyAt K (A × M) (Fin 2) q (twistedSemidirectLprod l r ω v w))) =
      evalMapAt K M (Fin 2) p (ω u.1)
          (evalOnePolyAt K A (Fin 2) q (LeftSymmetricConformalAlgebra.lprod v.1 w.1)) +
        evalMapAt K M (Fin 2) p (lsmulOfMaps l u.1)
          (evalOnePolyAt K M (Fin 2) q (ω v.1 w.1)) +
        evalMapAt K M (Fin 2) p (lsmulOfMaps l u.1)
          (evalOnePolyAt K M (Fin 2) q (lsmulOfMaps l v.1 w.2)) +
        evalMapAt K M (Fin 2) p (lsmulOfMaps l u.1)
          (evalOnePolyAt K M (Fin 2) q (rsmulOfMaps r v.2 w.1)) +
        evalMapAt K M (Fin 2) p (rsmulOfMaps r u.2)
          (evalOnePolyAt K A (Fin 2) q (LeftSymmetricConformalAlgebra.lprod v.1 w.1)) := by
    intro p q u v w
    rw [hsnd_split p q v w _ (ω u.1 + rsmulOfMaps r u.2) (lsmulOfMaps l u.1) (fun t ↦ by
      simp only [sndK, sndKX, twistedSemidirectLprod_apply, map_add, ← polyMod_map_comp,
        prod_snd_inl, prod_snd_inr, polyMod_map_zero_lin, polyMod_map_id, zero_add,
        LinearMap.add_apply, lsmulOfMaps_apply, rsmulOfMaps_apply]; abel)]
    simp only [map_add, evalMapAt_add_left]; abel
  have hfst_fl : ∀ (t w : A × M),
      PolynomialModule.map K fstK ((twistedSemidirectLprod l r ω).flip w t) =
      LeftSymmetricConformalAlgebra.lprod.flip w.1 t.1 := fun _ _ ↦ by
    simp only [fstK, fstKX, LinearMap.flip_apply, twistedSemidirectLprod_apply, map_add,
      ← polyMod_map_comp, prod_fst_inl, prod_fst_inr, polyMod_map_id, polyMod_map_zero_lin,
      add_zero]
  have hfst_ap : ∀ (u t : A × M),
      PolynomialModule.map K fstK (twistedSemidirectLprod l r ω u t) =
      LeftSymmetricConformalAlgebra.lprod u.1 t.1 := fun _ _ ↦ by
    simp only [fstK, fstKX, twistedSemidirectLprod_apply, map_add, ← polyMod_map_comp,
      prod_fst_inl, prod_fst_inr, polyMod_map_id, polyMod_map_zero_lin, add_zero]
  constructor
  · rw [map_sub, map_sub, map_sub, hfst_gen (x0 + x1) x0 _ _ x y (hfst_fl · z),
      hfst_gen x0 x1 _ _ y z (hfst_ap x), hfst_gen (x0 + x1) x1 _ _ y x (hfst_fl · z),
      hfst_gen x1 x0 _ _ x z (hfst_ap y)]
  · rw [map_sub, map_sub, map_sub, hsnd_out, hsnd_in, hsnd_out, hsnd_in]; abel

/-- Construct a `LeftSymmetricConformalAlgebra` structure on `A × M` with product
`twistedSemidirectLprod l r ω` from a conformal $A$-module `(M, l, r)` and a $2$-cocycle
`ω : LeftSymmTwoCochain K A M`. -/
@[instance_reducible]
def twistedSemidirectLeftSymmAlg {M : Type*} [AddCommGroup M] [Module K M]
    [Module K[X] M] [IsScalarTower K K[X] M]
    (l r : A →ₗ[K[X]] Cend K M) (h : IsLeftSymmModuleMaps l r)
    (ω : LeftSymmTwoCochain K A M)
    (hω : IsModuleTwoCocycle (LeftSymmetricConformalModule.ofMaps l r h) ω) :
    LeftSymmetricConformalAlgebra K (A × M) where
  lprod := twistedSemidirectLprod l r ω
  lprod_partial_left x y := by
    simp only [twistedSemidirectLprod_apply, Prod.smul_fst, Prod.smul_snd,
      LeftSymmetricConformalAlgebra.lprod_partial_left, ω.map_partial_left, l.map_smul,
      ConformalLinearMap.partial_smul_apply, (r y.1).map_partial, substNegShift_shiftMul]
    simp only [map_add, map_neg, PolynomialModule.map_smul, Algebra.algebraMap_self,
      Polynomial.map_id, smul_add]
    abel
  lprod_partial_right x y := by
    simp only [twistedSemidirectLprod_apply, Prod.smul_fst, Prod.smul_snd,
      LeftSymmetricConformalAlgebra.lprod_partial_right, ω.map_partial_right,
      (l x.1).map_partial, r.map_smul, ConformalLinearMap.partial_smul_apply, map_neg,
      substNegShift_X_smul, neg_neg, map_add, shiftMul_polyMod_map]
  lprod_assoc_symm x y z := by
    have hcomp := twistedSemidirect_assoc_components l r ω x y z
    dsimp only at hcomp
    let modInst := LeftSymmetricConformalModule.ofMaps l r h
    have hl_sym := modInst.lsmul_assoc_symm x.1 y.1 z.2
    have hm1 := modInst.mixed_assoc_symm x.1 z.1 y.2
    have hm2 := modInst.mixed_assoc_symm y.1 z.1 x.2
    have hω_xyz := hω x.1 y.1 z.1
    rw [LeftSymmetricConformalModule.ofMaps_lsmul] at hl_sym
    rw [LeftSymmetricConformalModule.ofMaps_lsmul, LeftSymmetricConformalModule.ofMaps_rsmul]
      at hm1 hm2 hω_xyz
    have hm2_swap :
        evalMapAt K M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) ((rsmulOfMaps r).flip z.1)
            (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1) (lsmulOfMaps l y.1 x.2)) -
          evalMapAt K M (Fin 2) (MvPolynomial.X 1) (lsmulOfMaps l y.1)
            (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 0) (rsmulOfMaps r x.2 z.1)) =
        evalMapAt K M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) ((rsmulOfMaps r).flip z.1)
            (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 0) (rsmulOfMaps r x.2 y.1)) -
          evalMapAt K M (Fin 2) (MvPolynomial.X 0) (rsmulOfMaps r x.2)
            (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1)
              (LeftSymmetricConformalAlgebra.lprod y.1 z.1)) := by
      let g : Fin 2 → MvPolynomial (Fin 2) K[X] :=
        fun i ↦ if i = 0 then MvPolynomial.X 1 else MvPolynomial.X 0
      have hs := congrArg (polySubst K M g) hm2
      have hx0 : polySubstAlg K g (MvPolynomial.X 0) = MvPolynomial.X 1 := by simp [g]
      have hx1 : polySubstAlg K g (MvPolynomial.X 1) = MvPolynomial.X 0 := by simp [g]
      have hsum : polySubstAlg K g (MvPolynomial.X 0 + MvPolynomial.X 1) =
          MvPolynomial.X 0 + MvPolynomial.X 1 := by simp [hx0, hx1, add_comm]
      have hrfl : ∀ u : M, ((rsmulOfMaps r).flip z.1) ((Polynomial.X : K[X]) • u) =
          -((Polynomial.X : K[X]) • ((rsmulOfMaps r).flip z.1) u) := fun u ↦ by
        simpa [LeftSymmetricConformalModule.ofMaps_rsmul]
          using modInst.rsmul_partial_left u z.1
      have hl : ∀ u : M, (lsmulOfMaps l y.1) ((Polynomial.X : K[X]) • u) =
          shiftMul K M ((lsmulOfMaps l y.1) u) := fun u ↦
        (l y.1).map_partial u
      have hr : ∀ u : A, (rsmulOfMaps r x.2) ((Polynomial.X : K[X]) • u) =
          shiftMul K M ((rsmulOfMaps r x.2) u) := fun u ↦ by
        simpa [LeftSymmetricConformalModule.ofMaps_rsmul]
          using modInst.rsmul_partial_right x.2 u
      simp only [map_sub,
        polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K g
          (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 0)
          (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 1)
          ((rsmulOfMaps r).flip z.1) hrfl hsum (by simp [hx0]),
        polySubst_evalMapAt_evalOnePolyAt_conformal_eq K g
          (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 1) (MvPolynomial.X 0)
          (lsmulOfMaps l y.1) hl hx0 (by simp [hx1]),
        polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K g
          (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 1)
          (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 0)
          ((rsmulOfMaps r).flip z.1) hrfl hsum (by simp [hx1]),
        polySubst_evalMapAt_evalOnePolyAt_conformal_eq K g
          (MvPolynomial.X 1) (MvPolynomial.X 0) (MvPolynomial.X 0) (MvPolynomial.X 1)
          (rsmulOfMaps r x.2) hr hx1 (by simp [hx0])] at hs
      exact hs
    apply sub_eq_zero.mp
    let W := (evalMapAt K (A × M) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
        ((twistedSemidirectLprod l r ω).flip z)
        (evalOnePolyAt K (A × M) (Fin 2) (MvPolynomial.X 0)
          (twistedSemidirectLprod l r ω x y)) -
      evalMapAt K (A × M) (Fin 2) (MvPolynomial.X 0) (twistedSemidirectLprod l r ω x)
        (evalOnePolyAt K (A × M) (Fin 2) (MvPolynomial.X 1)
          (twistedSemidirectLprod l r ω y z))) -
      (evalMapAt K (A × M) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
        ((twistedSemidirectLprod l r ω).flip z)
        (evalOnePolyAt K (A × M) (Fin 2) (MvPolynomial.X 1)
          (twistedSemidirectLprod l r ω y x)) -
      evalMapAt K (A × M) (Fin 2) (MvPolynomial.X 1) (twistedSemidirectLprod l r ω y)
        (evalOnePolyAt K (A × M) (Fin 2) (MvPolynomial.X 0)
          (twistedSemidirectLprod l r ω x z)))
    change W = 0
    have hfst : LinearMap.lTensor (MvPolynomial (Fin 2) K)
        ((LinearMap.fst K[X] A M).restrictScalars K) W = 0 := by
      rw [hcomp.1, sub_eq_zero.mpr (LeftSymmetricConformalAlgebra.lprod_assoc_symm x.1 y.1 z.1)]
    have hsnd : LinearMap.lTensor (MvPolynomial (Fin 2) K)
        ((LinearMap.snd K[X] A M).restrictScalars K) W = 0 := by
      rw [hcomp.2, sub_eq_zero.mpr hl_sym, sub_eq_zero.mpr hm1, sub_eq_zero.mpr hm2_swap,
        sub_eq_zero.mpr hω_xyz]
      simp only [add_zero, sub_zero]
    have hdecomp : ∀ w : MvPolynomial (Fin 2) K ⊗[K] (A × M),
        w = LinearMap.lTensor (MvPolynomial (Fin 2) K)
              ((LinearMap.inl K[X] A M).restrictScalars K)
              (LinearMap.lTensor (MvPolynomial (Fin 2) K)
                ((LinearMap.fst K[X] A M).restrictScalars K) w) +
            LinearMap.lTensor (MvPolynomial (Fin 2) K)
              ((LinearMap.inr K[X] A M).restrictScalars K)
              (LinearMap.lTensor (MvPolynomial (Fin 2) K)
                ((LinearMap.snd K[X] A M).restrictScalars K) w) := by
      intro w; induction w using TensorProduct.inductionOn with
      | tmul q t =>
        cases t with
        | mk u v =>
          simp only [LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply,
            LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.inl_apply, LinearMap.inr_apply,
            ← TensorProduct.tmul_add, Prod.mk_add_mk, add_zero, zero_add]
      | add a b ha hb =>
        rw [map_add, map_add, map_add, map_add]
        (conv_lhs => rw [ha, hb])
        abel
    rw [hdecomp W, hfst, hsnd, map_zero, map_zero, add_zero]

@[simp]
theorem twistedSemidirectLeftSymmAlg_lprod {M : Type*} [AddCommGroup M] [Module K M]
    [Module K[X] M] [IsScalarTower K K[X] M]
    (l r : A →ₗ[K[X]] Cend K M) (h : IsLeftSymmModuleMaps l r)
    (ω : LeftSymmTwoCochain K A M)
    (hω : IsModuleTwoCocycle (LeftSymmetricConformalModule.ofMaps l r h) ω) :
    (twistedSemidirectLeftSymmAlg l r h ω hω).lprod = twistedSemidirectLprod l r ω := by rfl

/-- Characterization of twisted semidirect products: `twistedSemidirectLprod l r ω` makes
`A × M` a left-symmetric conformal algebra if and only if `ω` is a $2$-cocycle with coefficients
in `(M, l, r)`. -/
theorem twistedSemidirectLprod_isLeftSymmAlg_iff {M : Type*} [AddCommGroup M] [Module K M]
    [Module K[X] M] [IsScalarTower K K[X] M]
    (l r : A →ₗ[K[X]] Cend K M) (h : IsLeftSymmModuleMaps l r)
    (ω : LeftSymmTwoCochain K A M) :
    IsModuleTwoCocycle (LeftSymmetricConformalModule.ofMaps l r h) ω ↔
      ∃ (inst : LeftSymmetricConformalAlgebra K (A × M)),
        inst.lprod = twistedSemidirectLprod l r ω := by
  constructor
  · intro hω; exact ⟨twistedSemidirectLeftSymmAlg l r h ω hω,
      twistedSemidirectLeftSymmAlg_lprod l r h ω hω⟩
  · rintro ⟨inst, hlp⟩ a b c
    have ha := congrArg (LinearMap.lTensor (MvPolynomial (Fin 2) K)
        ((LinearMap.snd K[X] A M).restrictScalars K))
        (inst.lprod_assoc_symm (a, 0) (b, 0) (c, 0))
    rw [hlp, ← sub_eq_zero, ← map_sub] at ha
    have hcomp := (twistedSemidirect_assoc_components l r ω (a, 0) (b, 0) (c, 0)).2
    dsimp only at hcomp
    have hfl0 : (lsmulOfMaps l).flip (0 : M) = 0 := LinearMap.ext fun _ ↦ by
      simp only [LinearMap.flip_apply, lsmulOfMaps_apply, ConformalLinearMap.map_zero,
        LinearMap.zero_apply]
    have hrs0 : rsmulOfMaps r (0 : M) = 0 := LinearMap.ext fun _ ↦ by
      rw [rsmulOfMaps_apply, ConformalLinearMap.map_zero, _root_.map_zero]
      rfl
    rw [ha] at hcomp
    simp only [hfl0, hrs0, evalMapAt_zero_left, LinearMap.zero_apply, _root_.map_zero,
      sub_self, add_zero, zero_add] at hcomp
    rw [LeftSymmetricConformalModule.ofMaps_lsmul, LeftSymmetricConformalModule.ofMaps_rsmul]
    exact sub_eq_zero.mp hcomp.symm

variable (K A)

/-- The coadjoint conformal $A$-module $(A^{*c}, L^*_A - R^*_A, -R^*_A)$ built from
`coadjointMaps_isLeftSymmModuleMaps` (Proposition 6.3). -/
abbrev coadjointMod [Module.Finite K[X] A] :
    LeftSymmetricConformalModule K A (ConformalDual K A) :=
  LeftSymmetricConformalModule.ofMaps
    (coadjointLeftMap K A - coadjointRightMap K A) (-coadjointRightMap K A)
    (coadjointMaps_isLeftSymmModuleMaps K A).1

/-- The left-coadjoint conformal $A$-module $A^{*c}_L = (A^{*c}, L^*_A, 0)$ built from
`coadjointMaps_isLeftSymmModuleMaps` (Proposition 6.4). -/
abbrev coadjointLeftMod [Module.Finite K[X] A] :
    LeftSymmetricConformalModule K A (ConformalDual K A) :=
  LeftSymmetricConformalModule.ofMaps (coadjointLeftMap K A) 0
    (coadjointMaps_isLeftSymmModuleMaps K A).2

/-- The $\lambda$-product on $A \oplus A^{*c}$ twisted by $\omega \in C^2(A, A^{*c})$ with
respect to the coadjoint module $(A^{*c}, L^*_A - R^*_A, -R^*_A)$
(Proposition 6.3, `main.tex:691`). -/
def coadjointExtensionLprod [Module.Finite K[X] A]
    (ω : LeftSymmTwoCochain K A (ConformalDual K A)) :
    (A × ConformalDual K A) →ₗ[K] (A × ConformalDual K A) →ₗ[K]
      PolynomialModule K (A × ConformalDual K A) :=
  twistedSemidirectLprod
    (coadjointLeftMap K A - coadjointRightMap K A) (-coadjointRightMap K A) ω

theorem coadjointExtensionLprod_apply [Module.Finite K[X] A]
    (ω : LeftSymmTwoCochain K A (ConformalDual K A)) (x y : A × ConformalDual K A) :
    coadjointExtensionLprod K A ω x y =
      PolynomialModule.map K ((LinearMap.inl K[X] A (ConformalDual K A)).restrictScalars K)
          (LeftSymmetricConformalAlgebra.lprod x.1 y.1) +
        PolynomialModule.map K ((LinearMap.inr K[X] A (ConformalDual K A)).restrictScalars K)
          (ω x.1 y.1 + (coadjointLeftMap K A - coadjointRightMap K A) x.1 y.2 +
            substNegShift K (ConformalDual K A) ((-coadjointRightMap K A) y.1 x.2)) := by
  simp [coadjointExtensionLprod]

/-- Proposition 6.3 (`main.tex:691`): $(A \oplus A^{*c}, \cdot^\omega)$ with product
`coadjointExtensionLprod K A ω` is a left-symmetric conformal algebra if and only if $\omega$ is
a $2$-cocycle with coefficients in the coadjoint module $(A^{*c}, L^*_A - R^*_A, -R^*_A)$. -/
theorem coadjointExtensionLprod_isLeftSymmAlg_iff [Module.Finite K[X] A]
    (ω : LeftSymmTwoCochain K A (ConformalDual K A)) :
    IsModuleTwoCocycle (coadjointMod K A) ω ↔
      ∃ (inst : LeftSymmetricConformalAlgebra K (A × ConformalDual K A)),
        inst.lprod = coadjointExtensionLprod K A ω :=
  twistedSemidirectLprod_isLeftSymmAlg_iff
    (coadjointLeftMap K A - coadjointRightMap K A) (-coadjointRightMap K A)
    (coadjointMaps_isLeftSymmModuleMaps K A).1 ω

/-- The $T^*$-extension $\lambda$-product on $A \oplus A^{*c}$ (Proposition 6.4, `main.tex:708`):
$(a + f) \cdot^\omega_\lambda (b + g) = a_\lambda b + \omega_\lambda(a, b) +
L^*_A(a)_\lambda g$. -/
def tStarExtensionLprod [Module.Finite K[X] A]
    (ω : LeftSymmTwoCochain K A (ConformalDual K A)) :
    (A × ConformalDual K A) →ₗ[K] (A × ConformalDual K A) →ₗ[K]
      PolynomialModule K (A × ConformalDual K A) :=
  twistedSemidirectLprod (coadjointLeftMap K A) 0 ω

theorem tStarExtensionLprod_apply [Module.Finite K[X] A]
    (ω : LeftSymmTwoCochain K A (ConformalDual K A)) (x y : A × ConformalDual K A) :
    tStarExtensionLprod K A ω x y =
      PolynomialModule.map K ((LinearMap.inl K[X] A (ConformalDual K A)).restrictScalars K)
          (LeftSymmetricConformalAlgebra.lprod x.1 y.1) +
        PolynomialModule.map K ((LinearMap.inr K[X] A (ConformalDual K A)).restrictScalars K)
          (ω x.1 y.1 + coadjointLeftMap K A x.1 y.2) := by
  simp [tStarExtensionLprod]

/-- Left-symmetric conformal algebra structure on $A \times A^{*c}$ induced by a $2$-cocycle
$\omega \in C^2(A, A^{*c}_L)$ (Proposition 6.4, `main.tex:708`). -/
@[instance_reducible]
def tStarExtensionAlg [Module.Finite K[X] A]
    (ω : LeftSymmTwoCochain K A (ConformalDual K A))
    (hω : IsModuleTwoCocycle (coadjointLeftMod K A) ω) :
    LeftSymmetricConformalAlgebra K (A × ConformalDual K A) :=
  twistedSemidirectLeftSymmAlg (coadjointLeftMap K A) 0
    (coadjointMaps_isLeftSymmModuleMaps K A).2 ω hω

theorem tStarExtensionAlg_lprod [Module.Finite K[X] A]
    (ω : LeftSymmTwoCochain K A (ConformalDual K A))
    (hω : IsModuleTwoCocycle (coadjointLeftMod K A) ω) :
    (tStarExtensionAlg K A ω hω).lprod = tStarExtensionLprod K A ω := by rfl

/-- Proposition 6.4 (`main.tex:708`): $(A \oplus A^{*c}, \cdot^\omega)$ with product
`tStarExtensionLprod K A ω` is a left-symmetric conformal algebra if and only if $\omega$ is
a $2$-cocycle with coefficients in the module $A^{*c}_L = (A^{*c}, L^*_A, 0)$. -/
theorem tStarExtensionLprod_isLeftSymmAlg_iff [Module.Finite K[X] A]
    (ω : LeftSymmTwoCochain K A (ConformalDual K A)) :
    IsModuleTwoCocycle (coadjointLeftMod K A) ω ↔
      ∃ (inst : LeftSymmetricConformalAlgebra K (A × ConformalDual K A)),
        inst.lprod = tStarExtensionLprod K A ω :=
  twistedSemidirectLprod_isLeftSymmAlg_iff (coadjointLeftMap K A) 0
    (coadjointMaps_isLeftSymmModuleMaps K A).2 ω

end ModuleTwoCocyclesAndExtensions

section TStarExtensionType

/-- Dedicated wrapper type $T^*_\omega A$ equipping $A \times A^{*c}$ with the $T^*$-extension
left-symmetric conformal algebra structure (`main.tex:740`). -/
@[ext]
structure TStarExtension (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    [Module K[X] A] [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A]
    [Module.Finite K[X] A] (ω : LeftSymmTwoCochain K A (ConformalDual K A))
    (_hω : IsModuleTwoCocycle (coadjointLeftMod K A) ω) where
  /-- Underlying element of $A \oplus A^{*c}$. -/
  val : A × ConformalDual K A

namespace TStarExtension

section Instances

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
  [Module K[X] A] [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A]
  [Module.Finite K[X] A] (ω : LeftSymmTwoCochain K A (ConformalDual K A))
  (hω : IsModuleTwoCocycle (coadjointLeftMod K A) ω)

instance : Zero (TStarExtension K A ω hω) := ⟨⟨0⟩⟩
instance : Inhabited (TStarExtension K A ω hω) := ⟨⟨0⟩⟩
instance : Add (TStarExtension K A ω hω) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (TStarExtension K A ω hω) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (TStarExtension K A ω hω) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℕ (TStarExtension K A ω hω) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℤ (TStarExtension K A ω hω) := ⟨fun z x ↦ ⟨z • x.val⟩⟩
instance : SMul K (TStarExtension K A ω hω) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
instance : SMul K[X] (TStarExtension K A ω hω) := ⟨fun p x ↦ ⟨p • x.val⟩⟩

@[simp] theorem zero_val : (0 : TStarExtension K A ω hω).val = 0 := rfl
@[simp] theorem add_val (x y : TStarExtension K A ω hω) : (x + y).val = x.val + y.val := rfl
@[simp] theorem neg_val (x : TStarExtension K A ω hω) : (-x).val = -x.val := rfl
@[simp] theorem sub_val (x y : TStarExtension K A ω hω) : (x - y).val = x.val - y.val := rfl
@[simp] theorem smul_val (r : K) (x : TStarExtension K A ω hω) : (r • x).val = r • x.val := rfl
@[simp] theorem poly_smul_val (p : K[X]) (x : TStarExtension K A ω hω) :
    (p • x).val = p • x.val := rfl

instance instAddCommGroup : AddCommGroup (TStarExtension K A ω hω) :=
  Function.Injective.addCommGroup TStarExtension.val
    (fun x y h ↦ by cases x; cases y; cases h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleK : Module K (TStarExtension K A ω hω) where
  one_smul x := TStarExtension.ext (one_smul _ x.val)
  mul_smul r s x := TStarExtension.ext (mul_smul r s x.val)
  smul_zero r := TStarExtension.ext (smul_zero r)
  smul_add r x y := TStarExtension.ext (smul_add r x.val y.val)
  add_smul r s x := TStarExtension.ext (add_smul r s x.val)
  zero_smul x := TStarExtension.ext (zero_smul K x.val)

instance instModulePoly : Module K[X] (TStarExtension K A ω hω) where
  one_smul x := TStarExtension.ext (one_smul _ x.val)
  mul_smul p q x := TStarExtension.ext (mul_smul p q x.val)
  smul_zero p := TStarExtension.ext (smul_zero p)
  smul_add p x y := TStarExtension.ext (smul_add p x.val y.val)
  add_smul p q x := TStarExtension.ext (add_smul p q x.val)
  zero_smul x := TStarExtension.ext (zero_smul K[X] x.val)

instance instIsScalarTower : IsScalarTower K K[X] (TStarExtension K A ω hω) where
  smul_assoc r p x := TStarExtension.ext (smul_assoc r p x.val)

/-- Canonical $K[\partial]$-linear equivalence `TStarExtension K A ω hω ≃ₗ[K[X]] A × A^{*c}`. -/
@[expose] def equiv : TStarExtension K A ω hω ≃ₗ[K[X]] (A × ConformalDual K A) where
  toFun x := x.val
  invFun p := ⟨p⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem equiv_apply (x : TStarExtension K A ω hω) : equiv ω hω x = x.val := rfl
@[simp] theorem equiv_symm_apply (p : A × ConformalDual K A) : (equiv ω hω).symm p = ⟨p⟩ := rfl

end Instances

end TStarExtension

section TStarExtensionAlgebra

variable (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
  [Module K[X] A] [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A]

instance instLeftSymmAlgTStarExtension [Module.Finite K[X] A]
    (ω : LeftSymmTwoCochain K A (ConformalDual K A))
    (hω : IsModuleTwoCocycle (coadjointLeftMod K A) ω) :
    LeftSymmetricConformalAlgebra K (TStarExtension K A ω hω) :=
  LeftSymmetricConformalAlgebra.ofEquiv (tStarExtensionAlg K A ω hω) (TStarExtension.equiv ω hω)

theorem instLeftSymmAlgTStarExtension_lprod [Module.Finite K[X] A]
    (ω : LeftSymmTwoCochain K A (ConformalDual K A))
    (hω : IsModuleTwoCocycle (coadjointLeftMod K A) ω) (x y : TStarExtension K A ω hω) :
    (instLeftSymmAlgTStarExtension K A ω hω).lprod x y =
      PolynomialModule.map K ((TStarExtension.equiv ω hω).symm.toLinearMap.restrictScalars K)
        (tStarExtensionLprod K A ω x.val y.val) := by
  rw [instLeftSymmAlgTStarExtension, LeftSymmetricConformalAlgebra.ofEquiv_lprod,
    tStarExtensionAlg_lprod]
  simp only [TStarExtension.equiv_apply]

end TStarExtensionAlgebra

end TStarExtensionType

section CanonicalFormAndLemma65

variable (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
  [Module K[X] A] [IsScalarTower K K[X] A]

/-- The canonical conformal bilinear form on $A \oplus A^{*c}$ defined by
$B_\lambda(a + f, b + g) = f_\lambda(b) + g_{-\lambda}(a)$ (`main.tex:714`). -/
def tStarCanonicalForm : ConformalBilinearForm K (A × ConformalDual K A) where
  toBilin :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            trivPolyEquiv K (x.2 y.1) + (trivPolyEquiv K (y.2 x.1)).comp (-Polynomial.X)
          map_add' := fun _ _ ↦ by
            simp only [Prod.fst_add, Prod.snd_add, ConformalLinearMap.map_add,
              ConformalLinearMap.add_apply, map_add, Polynomial.add_comp]; abel
          map_smul' := fun _ _ ↦ by
            simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,
              ConformalLinearMap.map_smul, ConformalLinearMap.smul_apply, trivPolyEquiv_smul,
              poly_smul_comp, smul_add] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
          ConformalLinearMap.add_apply, ConformalLinearMap.map_add, map_add,
          Polynomial.add_comp, LinearMap.add_apply]; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst,
          Prod.smul_snd, ConformalLinearMap.smul_apply, ConformalLinearMap.map_smul,
          trivPolyEquiv_smul, poly_smul_comp, LinearMap.smul_apply, smul_add] }
  map_partial_left' x y := by
    change trivPolyEquiv K (((Polynomial.X : K[X]) • x.2) y.1) +
        (trivPolyEquiv K (y.2 ((Polynomial.X : K[X]) • x.1))).comp (-Polynomial.X) =
      -((Polynomial.X : K[X]) •
        (trivPolyEquiv K (x.2 y.1) + (trivPolyEquiv K (y.2 x.1)).comp (-Polynomial.X)))
    rw [ConformalLinearMap.partial_smul_apply, map_neg, LinearEquiv.map_smul, smul_eq_mul,
      conformalDual_map_poly_smul, LinearEquiv.map_smul, smul_eq_mul, Polynomial.mul_comp,
      Polynomial.X_comp, smul_eq_mul, neg_mul]
    ring
  map_partial_right' x y := by
    change trivPolyEquiv K (x.2 ((Polynomial.X : K[X]) • y.1)) +
        (trivPolyEquiv K (((Polynomial.X : K[X]) • y.2) x.1)).comp (-Polynomial.X) =
      (Polynomial.X : K[X]) •
        (trivPolyEquiv K (x.2 y.1) + (trivPolyEquiv K (y.2 x.1)).comp (-Polynomial.X))
    rw [conformalDual_map_poly_smul, LinearEquiv.map_smul, smul_eq_mul,
      ConformalLinearMap.partial_smul_apply, map_neg, LinearEquiv.map_smul, smul_eq_mul,
      Polynomial.neg_comp, Polynomial.mul_comp, Polynomial.X_comp, smul_eq_mul]
    ring

@[simp]
theorem tStarCanonicalForm_apply (x y : A × ConformalDual K A) :
    tStarCanonicalForm K A x y =
      trivPolyEquiv K (x.2 y.1) + (trivPolyEquiv K (y.2 x.1)).comp (-Polynomial.X) := by rfl

/-- The canonical bilinear form `tStarCanonicalForm K A` is symmetric (Lemma 6.5). -/
theorem tStarCanonicalForm_isSymmetric : (tStarCanonicalForm K A).IsSymmetric := by
  intro x y
  simp only [tStarCanonicalForm_apply, Polynomial.add_comp, Polynomial.comp_neg_X_comp_neg_X]
  abel

variable {K A}

theorem trivPolyEquiv_symm_comp_neg_X (p : K[X]) :
    (trivPolyEquiv K).symm (p.comp (-Polynomial.X)) =
      substNegShift K (TrivialPartial K) ((trivPolyEquiv K).symm p) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp only [Polynomial.add_comp, map_add, h₁, h₂]
  | monomial k c =>
    have hsingle : ∀ n : ℕ, (trivPolyEquiv K).symm (Polynomial.monomial n c) =
        PolynomialModule.single K n (Module.AEval.of K K (0 : K) c) := fun n ↦ by
      apply (trivPolyEquiv K).injective
      rw [LinearEquiv.apply_symm_apply, trivPolyEquiv_single, LinearEquiv.symm_apply_apply]
    rw [hsingle k, substNegShift_single]
    induction k with
    | zero =>
      simp only [Polynomial.monomial_zero_left, Polynomial.C_comp, pow_zero, one_apply_eq_self]
      exact hsingle 0
    | succ k ih =>
      have hmon : (Polynomial.monomial (k + 1) c).comp (-Polynomial.X) =
          (-Polynomial.X : K[X]) * (Polynomial.monomial k c).comp (-Polynomial.X) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp,
          Polynomial.X_pow_comp]; ring
      rw [hmon, ← smul_eq_mul, LinearEquiv.map_smul, ih, pow_succ', mul_apply_eq_comp,
        LinearMap.neg_apply, shiftMul_trivialPartial_eq, neg_smul]

private lemma polyEndHom_trivialPartial_C_X {σ : Type*} :
    polyEndHom K (TrivialPartial K) σ (MvPolynomial.C Polynomial.X) = 0 :=
  LinearMap.ext fun v ↦ tensor_linear_eq (K := K) _ 0 (fun q x ↦ by
    rw [polyEndHom_C_tmul, trivialPartial_X_smul, tmul_zero, LinearMap.zero_apply]) v

private lemma polyEndHom_trivialPartial_C_X_add {σ : Type*} (p : MvPolynomial σ K[X]) :
    polyEndHom K (TrivialPartial K) σ (MvPolynomial.C Polynomial.X + p) =
      polyEndHom K (TrivialPartial K) σ p := by
  rw [map_add, polyEndHom_trivialPartial_C_X, zero_add]

private lemma polyEndHom_trivialPartial_substPartial_C_X_add {σ : Type*}
    (ξ q : MvPolynomial σ K[X]) :
    polyEndHom K (TrivialPartial K) σ (substPartial K (MvPolynomial.C Polynomial.X + ξ) q) =
      polyEndHom K (TrivialPartial K) σ (substPartial K ξ q) := by
  induction q using MvPolynomial.induction_on with
  | C g =>
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial n c =>
      simp only [substPartial_C, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, polyEndHom_trivialPartial_C_X_add]
  | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X q s h => simp only [map_mul, substPartial_X, h]

private lemma evalOnePolyAt_trivialPartial_neg_dX_sub {σ : Type*}
    (p : MvPolynomial σ K[X]) (P : PolynomialModule K (TrivialPartial K)) :
    evalOnePolyAt K (TrivialPartial K) σ (-MvPolynomial.C Polynomial.X - p) P =
      evalOnePolyAt K (TrivialPartial K) σ (-p) P := by
  refine polyMod_linear_eq (K := K) _ _ (fun k u ↦ ?_) P
  simp only [evalOnePolyAt_single, map_pow]
  have h1 : (-MvPolynomial.C Polynomial.X - p : MvPolynomial σ K[X]) =
      -(MvPolynomial.C Polynomial.X + p) := by ring
  rw [h1, map_neg, polyEndHom_trivialPartial_C_X_add, ← map_neg]

theorem evalMapAt_trivialPartial_neg_dX_sub_conf {σ N : Type*}
    [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
    (p q : MvPolynomial σ K[X]) (F : N →ₗ[K] PolynomialModule K (TrivialPartial K))
    (hF : ∀ n, F ((Polynomial.X : K[X]) • n) = shiftMul K (TrivialPartial K) (F n))
    (P : PolynomialModule K N) :
    evalMapAt K (TrivialPartial K) σ (-MvPolynomial.C Polynomial.X - p) F
        (evalOnePolyAt K N σ q P) =
      evalMapAt K (TrivialPartial K) σ (-p) F (evalOnePolyAt K N σ q P) := by
  refine polyMod_linear_eq (K := K)
    ((evalMapAt K (TrivialPartial K) σ (-MvPolynomial.C Polynomial.X - p) F).comp
      (evalOnePolyAt K N σ q))
    ((evalMapAt K (TrivialPartial K) σ (-p) F).comp (evalOnePolyAt K N σ q))
    (fun k m ↦ ?_) P
  simp only [LinearMap.comp_apply, evalMapAt_evalOnePolyAt_single_of_conformal K _ q F hF]
  have hp1 : MvPolynomial.C Polynomial.X + (-MvPolynomial.C Polynomial.X - p) = -p := by ring
  rw [hp1, map_pow, map_pow, polyEndHom_trivialPartial_substPartial_C_X_add,
    evalOnePolyAt_trivialPartial_neg_dX_sub]

theorem evalMapAt_trivialPartial_neg_dX_sub_anti {σ N : Type*}
    [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
    (p q : MvPolynomial σ K[X]) (G : N →ₗ[K] PolynomialModule K (TrivialPartial K))
    (hG : ∀ n, G ((Polynomial.X : K[X]) • n) = -((Polynomial.X : K[X]) • G n))
    (P : PolynomialModule K N) :
    evalMapAt K (TrivialPartial K) σ (-MvPolynomial.C Polynomial.X - p) G
        (evalOnePolyAt K N σ q P) =
      evalMapAt K (TrivialPartial K) σ (-p) G (evalOnePolyAt K N σ q P) := by
  refine polyMod_linear_eq (K := K)
    ((evalMapAt K (TrivialPartial K) σ (-MvPolynomial.C Polynomial.X - p) G).comp
      (evalOnePolyAt K N σ q))
    ((evalMapAt K (TrivialPartial K) σ (-p) G).comp (evalOnePolyAt K N σ q))
    (fun k m ↦ ?_) P
  simp only [LinearMap.comp_apply, evalMapAt_evalOnePolyAt_single_of_anticonformal K _ q G hG]
  have hp1 : (-(-MvPolynomial.C Polynomial.X - p) : MvPolynomial σ K[X]) =
      MvPolynomial.C Polynomial.X + p := by ring
  rw [hp1, neg_neg, map_pow, map_pow, polyEndHom_trivialPartial_substPartial_C_X_add,
    evalOnePolyAt_trivialPartial_neg_dX_sub]

/-- A conformal $2$-cochain $\omega \in C^2(A, A^{*c})$ is invariant if
$\omega_\lambda(a, b)_{\lambda+\mu} c - \omega_\mu(b, c)_{-\lambda} a =
\omega_\mu(b, a)_{\lambda+\mu} c - \omega_\lambda(a, c)_{-\mu} b$ (Lemma 6.5, `main.tex:734`). -/
@[expose]
def IsInvariantTwoCochain (ω : LeftSymmTwoCochain K A (ConformalDual K A)) : Prop :=
  ∀ a b c : A,
    evalMapAt K (TrivialPartial K) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
        (chomEvalAt K (TrivialPartial K) c)
        (evalOnePolyAt K (ConformalDual K A) (Fin 2) (MvPolynomial.X 0) (ω a b)) -
      evalMapAt K (TrivialPartial K) (Fin 2) (-MvPolynomial.X 0)
        (chomEvalAt K (TrivialPartial K) a)
        (evalOnePolyAt K (ConformalDual K A) (Fin 2) (MvPolynomial.X 1) (ω b c)) =
    evalMapAt K (TrivialPartial K) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
        (chomEvalAt K (TrivialPartial K) c)
        (evalOnePolyAt K (ConformalDual K A) (Fin 2) (MvPolynomial.X 1) (ω b a)) -
      evalMapAt K (TrivialPartial K) (Fin 2) (-MvPolynomial.X 1)
        (chomEvalAt K (TrivialPartial K) b)
        (evalOnePolyAt K (ConformalDual K A) (Fin 2) (MvPolynomial.X 0) (ω a c))

/-- Invariance half of Lemma 6.5: on $(A \oplus A^{*c}, \cdot^\omega)$, the canonical bilinear
form `tStarCanonicalForm K A` is invariant if and only if $\omega$ is invariant. -/
theorem tStarCanonicalForm_isInvariant_iff [LeftSymmetricConformalAlgebra K A]
    [Module.Finite K[X] A] (ω : LeftSymmTwoCochain K A (ConformalDual K A))
    (hω : IsModuleTwoCocycle (coadjointLeftMod K A) ω) :
    @ConformalBilinearForm.IsInvariant K (A × ConformalDual K A) _ _ _ _ _
        (tStarExtensionAlg K A ω hω) (tStarCanonicalForm K A) ↔
      IsInvariantTwoCochain ω := by
  let B := tStarCanonicalForm K A
  let lp := LeftSymmetricConformalAlgebra.lprod (K := K) (A := A)
  let x0 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 1
  let dX : MvPolynomial (Fin 2) K[X] := MvPolynomial.C Polynomial.X
  let inlKX := LinearMap.inl K[X] A (ConformalDual K A)
  let inrKX := LinearMap.inr K[X] A (ConformalDual K A)
  let inlK := inlKX.restrictScalars K
  let inrK := inrKX.restrictScalars K
  let idT : TrivialPartial K →ₗ[K[X]] TrivialPartial K := LinearMap.id
  have hBpoly : ∀ u v : A × ConformalDual K A,
      B.toPolyBilin u v = u.2 v.1 + substNegShift K (TrivialPartial K) (v.2 u.1) := fun u v ↦ by
    simp only [B, ConformalBilinearForm.toPolyBilin_apply, tStarCanonicalForm_apply, map_add,
      LinearEquiv.symm_apply_apply, trivPolyEquiv_symm_comp_neg_X]
  have hterm_out : ∀ (p q : MvPolynomial (Fin 2) K[X]) (u v w : A × ConformalDual K A),
      evalMapAt K (TrivialPartial K) (Fin 2) p (B.toPolyBilin.flip w)
          (evalOnePolyAt K (A × ConformalDual K A) (Fin 2) q (tStarExtensionLprod K A ω u v)) =
        evalMapAt K (TrivialPartial K) (Fin 2) (-dX - p) w.2.toLinearMap
          (evalOnePolyAt K A (Fin 2) q (lp u.1 v.1)) +
        evalMapAt K (TrivialPartial K) (Fin 2) p (chomEvalAt K (TrivialPartial K) w.1)
          (evalOnePolyAt K (ConformalDual K A) (Fin 2) q (ω u.1 v.1)) +
        evalMapAt K (TrivialPartial K) (Fin 2) p (chomEvalAt K (TrivialPartial K) w.1)
          (evalOnePolyAt K (ConformalDual K A) (Fin 2) q (coadjointLeftMap K A u.1 v.2)) := by
    intro p q u v w
    rw [tStarExtensionLprod_apply, map_add, map_add, ← evalOnePolyAt_map, ← evalOnePolyAt_map]
    have h1 := evalMapAt_lTensor K inlK idT p
      ((substNegShift K (TrivialPartial K)).comp w.2.toLinearMap) (B.toPolyBilin.flip w)
      (fun a ↦ by
        simp [inlK, inlKX, idT, hBpoly, polyMod_map_id, ConformalLinearMap.toLinearMap_apply])
      (evalOnePolyAt K A (Fin 2) q (lp u.1 v.1))
    have h2 := evalMapAt_lTensor K inrK idT p
      (chomEvalAt K (TrivialPartial K) w.1) (B.toPolyBilin.flip w)
      (fun g ↦ by simp [inrK, inrKX, idT, hBpoly, polyMod_map_id])
      (evalOnePolyAt K (ConformalDual K A) (Fin 2) q (ω u.1 v.1 + coadjointLeftMap K A u.1 v.2))
    simp only [idT, LinearMap.restrictScalars_id, LinearMap.lTensor_id, LinearMap.id_apply,
      evalMapAt_substNegShift, map_add] at h1 h2
    simp only [map_add]; rw [← h1, ← h2]; dsimp only [dX]; abel
  have hterm_in : ∀ (p q : MvPolynomial (Fin 2) K[X]) (u v w : A × ConformalDual K A),
      evalMapAt K (TrivialPartial K) (Fin 2) p (B.toPolyBilin u)
          (evalOnePolyAt K (A × ConformalDual K A) (Fin 2) q (tStarExtensionLprod K A ω v w)) =
        evalMapAt K (TrivialPartial K) (Fin 2) p u.2.toLinearMap
          (evalOnePolyAt K A (Fin 2) q (lp v.1 w.1)) +
        evalMapAt K (TrivialPartial K) (Fin 2) (-dX - p) (chomEvalAt K (TrivialPartial K) u.1)
          (evalOnePolyAt K (ConformalDual K A) (Fin 2) q (ω v.1 w.1)) +
        evalMapAt K (TrivialPartial K) (Fin 2) (-dX - p) (chomEvalAt K (TrivialPartial K) u.1)
          (evalOnePolyAt K (ConformalDual K A) (Fin 2) q (coadjointLeftMap K A v.1 w.2)) := by
    intro p q u v w
    rw [tStarExtensionLprod_apply, map_add, map_add, ← evalOnePolyAt_map, ← evalOnePolyAt_map]
    have h1 := evalMapAt_lTensor K inlK idT p u.2.toLinearMap (B.toPolyBilin u)
      (fun a ↦ by
        simp [inlK, inlKX, idT, hBpoly, polyMod_map_id, ConformalLinearMap.toLinearMap_apply])
      (evalOnePolyAt K A (Fin 2) q (lp v.1 w.1))
    have h2 := evalMapAt_lTensor K inrK idT p
      ((substNegShift K (TrivialPartial K)).comp (chomEvalAt K (TrivialPartial K) u.1))
      (B.toPolyBilin u)
      (fun g ↦ by simp [inrK, inrKX, idT, hBpoly, polyMod_map_id])
      (evalOnePolyAt K (ConformalDual K A) (Fin 2) q (ω v.1 w.1 + coadjointLeftMap K A v.1 w.2))
    simp only [idT, LinearMap.restrictScalars_id, LinearMap.lTensor_id, LinearMap.id_apply,
      evalMapAt_substNegShift, map_add] at h1 h2
    simp only [map_add]; rw [← h1, ← h2]; dsimp only [dX]; abel
  have hrew : ∀ x y z : A × ConformalDual K A,
      (evalMapAt K (TrivialPartial K) (Fin 2) (x0 + x1) (B.toPolyBilin.flip z)
          (evalOnePolyAt K (A × ConformalDual K A) (Fin 2) x0 (tStarExtensionLprod K A ω x y)) -
        evalMapAt K (TrivialPartial K) (Fin 2) x0 (B.toPolyBilin x)
          (evalOnePolyAt K (A × ConformalDual K A) (Fin 2) x1
            (tStarExtensionLprod K A ω y z))) -
      (evalMapAt K (TrivialPartial K) (Fin 2) (x0 + x1) (B.toPolyBilin.flip z)
          (evalOnePolyAt K (A × ConformalDual K A) (Fin 2) x1 (tStarExtensionLprod K A ω y x)) -
        evalMapAt K (TrivialPartial K) (Fin 2) x1 (B.toPolyBilin y)
          (evalOnePolyAt K (A × ConformalDual K A) (Fin 2) x0
            (tStarExtensionLprod K A ω x z))) =
      (evalMapAt K (TrivialPartial K) (Fin 2) (x0 + x1) (chomEvalAt K (TrivialPartial K) z.1)
          (evalOnePolyAt K (ConformalDual K A) (Fin 2) x0 (ω x.1 y.1)) -
        evalMapAt K (TrivialPartial K) (Fin 2) (-x0) (chomEvalAt K (TrivialPartial K) x.1)
          (evalOnePolyAt K (ConformalDual K A) (Fin 2) x1 (ω y.1 z.1))) -
      (evalMapAt K (TrivialPartial K) (Fin 2) (x0 + x1) (chomEvalAt K (TrivialPartial K) z.1)
          (evalOnePolyAt K (ConformalDual K A) (Fin 2) x1 (ω y.1 x.1)) -
        evalMapAt K (TrivialPartial K) (Fin 2) (-x1) (chomEvalAt K (TrivialPartial K) y.1)
          (evalOnePolyAt K (ConformalDual K A) (Fin 2) x0 (ω x.1 z.1))) := fun x y z ↦ by
    rw [hterm_out, hterm_in, hterm_out, hterm_in,
      coadjointLeftMap_eval K A (x0 + x1) x0 (fun _ ↦ by simp [x0]) x.1 y.2 z.1,
      coadjointLeftMap_eval K A (-dX - x0) x1 (fun _ ↦ by simp [x1]) y.1 z.2 x.1,
      coadjointLeftMap_eval K A (x0 + x1) x1 (fun _ ↦ by simp [x1]) y.1 x.2 z.1,
      coadjointLeftMap_eval K A (-dX - x1) x0 (fun _ ↦ by simp [x0]) x.1 z.2 y.1,
      show x0 + x1 - x0 = x1 by dsimp only [x0, x1]; ring,
      show -dX - x0 - x1 = -dX - (x0 + x1) by dsimp only [x0, x1, dX]; ring,
      show x0 + x1 - x1 = x0 by dsimp only [x0, x1]; ring,
      show -dX - x1 - x0 = -dX - (x0 + x1) by dsimp only [x0, x1, dX]; ring,
      evalMapAt_trivialPartial_neg_dX_sub_anti x0 x1 _ (fun g' ↦ g'.partial_smul_apply x.1),
      evalMapAt_trivialPartial_neg_dX_sub_anti x1 x0 _ (fun g' ↦ g'.partial_smul_apply y.1)]
    abel
  constructor
  · intro hinv a b c
    have h0 := sub_eq_zero.mpr (hinv (a, 0) (b, 0) (c, 0))
    simp only [tStarExtensionAlg_lprod] at h0
    rw [hrew (a, 0) (b, 0) (c, 0)] at h0
    exact sub_eq_zero.mp h0
  · intro hinv x y z
    apply sub_eq_zero.mp
    simp only [tStarExtensionAlg_lprod]
    rw [hrew x y z]
    exact sub_eq_zero.mpr (hinv x.1 y.1 z.1)

variable (K A)

/-- Canonical $K[\partial]$-linear equivalence
$(U \times V)^{*c} \simeq_{K[\partial]} U^{*c} \times V^{*c}$. -/
def conformalDualProdEquiv (U V : Type*) [AddCommGroup U] [Module K U] [Module K[X] U]
    [IsScalarTower K K[X] U] [AddCommGroup V] [Module K V] [Module K[X] V]
    [IsScalarTower K K[X] V] :
    ConformalDual K (U × V) ≃ₗ[K[X]] ConformalDual K U × ConformalDual K V where
  toFun Φ :=
    ({ toLinearMap := Φ.toLinearMap.comp ((LinearMap.inl K U V).restrictScalars K)
       map_partial' := fun u ↦ by
         have hsm : ((Polynomial.X : K[X]) • u, (0 : V)) = (Polynomial.X : K[X]) • (u, 0) := by simp
         exact (congrArg Φ hsm).trans (Φ.map_partial (u, 0)) },
     { toLinearMap := Φ.toLinearMap.comp ((LinearMap.inr K U V).restrictScalars K)
       map_partial' := fun v ↦ by
         have hsm : ((0 : U), (Polynomial.X : K[X]) • v) = (Polynomial.X : K[X]) • (0, v) := by simp
         exact (congrArg Φ hsm).trans (Φ.map_partial (0, v)) })
  invFun p :=
    { toLinearMap :=
        p.1.toLinearMap.comp ((LinearMap.fst K U V).restrictScalars K) +
          p.2.toLinearMap.comp ((LinearMap.snd K U V).restrictScalars K)
      map_partial' := fun x ↦ by
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
          LinearMap.fst_apply, LinearMap.snd_apply, Prod.smul_fst, Prod.smul_snd,
          ConformalLinearMap.toLinearMap_apply, ConformalLinearMap.map_partial, map_add] }
  left_inv Φ := ConformalLinearMap.ext fun ⟨u, v⟩ ↦ by
    change Φ (u, 0) + Φ (0, v) = Φ (u, v)
    rw [← Φ.map_add, Prod.mk_add_mk, add_zero, zero_add]
  right_inv p := by
    ext : 1 <;> refine ConformalLinearMap.ext fun u ↦ ?_
    · change p.1 (u, (0 : V)).1 + p.2 (u, (0 : V)).2 = p.1 u
      simp
    · change p.1 ((0 : U), u).1 + p.2 ((0 : U), u).2 = p.2 u
      simp
  map_add' _ _ := by ext : 1 <;> exact ConformalLinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := by ext : 1 <;> exact ConformalLinearMap.ext fun _ ↦ rfl

/-- Under `conformalDualProdEquiv`, the polarity map `toDualHom (tStarCanonicalForm K A)` sends
`(a, f)` to `(f, doubleDualEval K A a)`. -/
theorem conformalDualProdEquiv_toDualHom_tStarCanonicalForm (x : A × ConformalDual K A) :
    conformalDualProdEquiv K A (ConformalDual K A) ((tStarCanonicalForm K A).toDualHom x) =
      (x.2, doubleDualEval K A x.1) := by
  ext : 1
  · refine ConformalLinearMap.ext fun a ↦ ?_
    change (tStarCanonicalForm K A).toDualHom x (a, 0) = x.2 a
    simp only [ConformalBilinearForm.toDualHom_apply, ConformalBilinearForm.toPolyBilin_apply,
      tStarCanonicalForm_apply, LinearEquiv.symm_apply_apply, ConformalLinearMap.zero_apply,
      Polynomial.zero_comp, map_zero, add_zero]
  · refine ConformalLinearMap.ext fun g ↦ ?_
    change (tStarCanonicalForm K A).toDualHom x (0, g) = doubleDualEval K A x.1 g
    simp only [ConformalBilinearForm.toDualHom_apply, ConformalBilinearForm.toPolyBilin_apply,
      tStarCanonicalForm_apply, ConformalLinearMap.map_zero, map_zero, zero_add,
      LinearEquiv.symm_apply_apply, trivPolyEquiv_symm_comp_neg_X, doubleDualEval_apply]

/-- Non-degeneracy half of Lemma 6.5: when $A$ is a finitely generated free $K[\partial]$-module,
`tStarCanonicalForm K A` is non-degenerate via the double-dual isomorphism `doubleDualEquiv`. -/
theorem tStarCanonicalForm_isNonDegenerate [Module.Free K[X] A] [Module.Finite K[X] A] :
    (tStarCanonicalForm K A).IsNonDegenerate := by
  let eProd := conformalDualProdEquiv K A (ConformalDual K A)
  let eSwap : (A × ConformalDual K A) ≃ₗ[K[X]]
      (ConformalDual K A × ConformalDual K (ConformalDual K A)) :=
    (LinearEquiv.prodComm K[X] A (ConformalDual K A)).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl K[X] (ConformalDual K A)) (doubleDualEquiv K A))
  have hcomp : (eProd : _ → _) ∘ (tStarCanonicalForm K A).toDualHom = eSwap := by
    funext ⟨a, f⟩
    simpa [eProd, eSwap, doubleDualEquiv_apply] using
      conformalDualProdEquiv_toDualHom_tStarCanonicalForm K A (a, f)
  exact (eProd.bijective.of_comp_iff' (tStarCanonicalForm K A).toDualHom).mp
    (by rw [hcomp]; exact eSwap.bijective)

/-- Canonical conformal bilinear form on $T^*_\omega A$ induced by `tStarCanonicalForm K A`. -/
@[expose]
def tStarExtensionCanonicalForm [LeftSymmetricConformalAlgebra K A] [Module.Finite K[X] A]
    (ω : LeftSymmTwoCochain K A (ConformalDual K A))
    (hω : IsModuleTwoCocycle (coadjointLeftMod K A) ω) :
    ConformalBilinearForm K (TStarExtension K A ω hω) where
  toBilin :=
    { toFun := fun x ↦
        { toFun := fun y ↦ tStarCanonicalForm K A x.val y.val
          map_add' := fun _ _ ↦ (tStarCanonicalForm K A).map_add_right _ _ _
          map_smul' := fun _ _ ↦ (tStarCanonicalForm K A).map_smul_right _ _ _ }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ (tStarCanonicalForm K A).map_add_left _ _ _
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ (tStarCanonicalForm K A).map_smul_left _ _ _ }
  map_partial_left' x y := (tStarCanonicalForm K A).map_partial_left' x.val y.val
  map_partial_right' x y := (tStarCanonicalForm K A).map_partial_right' x.val y.val

@[simp]
theorem tStarExtensionCanonicalForm_apply [LeftSymmetricConformalAlgebra K A] [Module.Finite K[X] A]
    (ω : LeftSymmTwoCochain K A (ConformalDual K A))
    (hω : IsModuleTwoCocycle (coadjointLeftMod K A) ω)
    (x y : TStarExtension K A ω hω) :
    tStarExtensionCanonicalForm K A ω hω x y = tStarCanonicalForm K A x.val y.val := by rfl

/-- The canonical bilinear form `tStarExtensionCanonicalForm` on $T^*_\omega A$ is symmetric
(Lemma 6.5). -/
theorem tStarExtensionCanonicalForm_isSymmetric [LeftSymmetricConformalAlgebra K A]
    [Module.Finite K[X] A] (ω : LeftSymmTwoCochain K A (ConformalDual K A))
    (hω : IsModuleTwoCocycle (coadjointLeftMod K A) ω) :
    (tStarExtensionCanonicalForm K A ω hω).IsSymmetric :=
  fun x y ↦ tStarCanonicalForm_isSymmetric K A x.val y.val

/-- Invariance half of Lemma 6.5 for `tStarExtensionCanonicalForm` on $T^*_\omega A$. -/
theorem tStarExtensionCanonicalForm_isInvariant_iff [LeftSymmetricConformalAlgebra K A]
    [Module.Finite K[X] A] (ω : LeftSymmTwoCochain K A (ConformalDual K A))
    (hω : IsModuleTwoCocycle (coadjointLeftMod K A) ω) :
    (tStarExtensionCanonicalForm K A ω hω).IsInvariant ↔ IsInvariantTwoCochain ω := by
  rw [← tStarCanonicalForm_isInvariant_iff ω hω]
  let B := tStarCanonicalForm K A
  let Bext := tStarExtensionCanonicalForm K A ω hω
  let e := TStarExtension.equiv ω hω
  let eSymmK := e.symm.toLinearMap.restrictScalars K
  let idT : TrivialPartial K →ₗ[K[X]] TrivialPartial K := LinearMap.id
  have hterm : ∀ (p q : MvPolynomial (Fin 2) K[X])
      (F : TStarExtension K A ω hω →ₗ[K] PolynomialModule K (TrivialPartial K))
      (F0 : (A × ConformalDual K A) →ₗ[K] PolynomialModule K (TrivialPartial K))
      (hF : ∀ a : A × ConformalDual K A, F0 a = F (eSymmK a))
      (u v : TStarExtension K A ω hω),
      evalMapAt K (TrivialPartial K) (Fin 2) p F
          (evalOnePolyAt K (TStarExtension K A ω hω) (Fin 2) q
            ((instLeftSymmAlgTStarExtension K A ω hω).lprod u v)) =
        evalMapAt K (TrivialPartial K) (Fin 2) p F0
          (evalOnePolyAt K (A × ConformalDual K A) (Fin 2) q
            (tStarExtensionLprod K A ω u.val v.val)) := by
    intro p q F F0 hF u v
    rw [instLeftSymmAlgTStarExtension_lprod K A ω hω, ← evalOnePolyAt_map]
    have h1 := evalMapAt_lTensor K eSymmK idT p F0 F
      (fun a ↦ by simpa [idT, polyMod_map_id] using hF a)
      (evalOnePolyAt K (A × ConformalDual K A) (Fin 2) q (tStarExtensionLprod K A ω u.val v.val))
    simp only [idT, LinearMap.restrictScalars_id, LinearMap.lTensor_id,
      LinearMap.id_apply] at h1
    exact h1.symm
  constructor
  · intro hinv x y z
    have h := hinv ⟨x⟩ ⟨y⟩ ⟨z⟩
    change _ - _ = _ - _ at h
    rw [hterm _ _ _ (B.toPolyBilin.flip z) (fun _ ↦ rfl),
      hterm _ _ _ (B.toPolyBilin x) (fun _ ↦ rfl),
      hterm _ _ _ (B.toPolyBilin.flip z) (fun _ ↦ rfl),
      hterm _ _ _ (B.toPolyBilin y) (fun _ ↦ rfl)] at h
    exact h
  · intro hinv x y z
    rw [hterm _ _ _ (B.toPolyBilin.flip z.val) (fun _ ↦ rfl),
      hterm _ _ _ (B.toPolyBilin x.val) (fun _ ↦ rfl),
      hterm _ _ _ (B.toPolyBilin.flip z.val) (fun _ ↦ rfl),
      hterm _ _ _ (B.toPolyBilin y.val) (fun _ ↦ rfl)]
    exact hinv x.val y.val z.val

/-- Non-degeneracy half of Lemma 6.5 for `tStarExtensionCanonicalForm` on $T^*_\omega A$. -/
theorem tStarExtensionCanonicalForm_isNonDegenerate [LeftSymmetricConformalAlgebra K A]
    [Module.Free K[X] A] [Module.Finite K[X] A]
    (ω : LeftSymmTwoCochain K A (ConformalDual K A))
    (hω : IsModuleTwoCocycle (coadjointLeftMod K A) ω) :
    (tStarExtensionCanonicalForm K A ω hω).IsNonDegenerate := by
  let e := TStarExtension.equiv ω hω
  let eDual : ConformalDual K (TStarExtension K A ω hω) ≃
      ConformalDual K (A × ConformalDual K A) :=
    { toFun := fun Φ ↦
        { toLinearMap := Φ.toLinearMap.comp (e.symm.toLinearMap.restrictScalars K)
          map_partial' := fun p ↦ by
            have hX : e.symm ((Polynomial.X : K[X]) • p) = (Polynomial.X : K[X]) • e.symm p :=
              e.symm.map_smul _ _
            exact (congrArg Φ hX).trans (Φ.map_partial (e.symm p)) }
      invFun := fun Ψ ↦
        { toLinearMap := Ψ.toLinearMap.comp (e.toLinearMap.restrictScalars K)
          map_partial' := fun x ↦ by
            have hX : e ((Polynomial.X : K[X]) • x) = (Polynomial.X : K[X]) • e x := e.map_smul _ _
            exact (congrArg Ψ hX).trans (Ψ.map_partial (e x)) }
      left_inv := fun _ ↦ ConformalLinearMap.ext fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ ConformalLinearMap.ext fun _ ↦ rfl }
  have hcomp : (eDual : _ → _) ∘ (tStarExtensionCanonicalForm K A ω hω).toDualHom =
      (tStarCanonicalForm K A).toDualHom ∘ e := by
    funext x
    exact ConformalLinearMap.ext fun y ↦ rfl
  exact (eDual.bijective.of_comp_iff' _).mp
    (hcomp ▸ (tStarCanonicalForm_isNonDegenerate K A).comp e.bijective)

/-- Lemma 6.5 (`main.tex:717-720`): for a finitely generated free $K[\partial]$-module $A$ and an
invariant $2$-cocycle $\omega \in C^2(A, A^{*c}_L)$, the $T^*$-extension $T^*_\omega A$ equipped
with `tStarExtensionCanonicalForm K A ω hω` is a quadratic left-symmetric conformal algebra. -/
theorem tStarExtension_isQuadratic [LeftSymmetricConformalAlgebra K A]
    [Module.Free K[X] A] [Module.Finite K[X] A]
    (ω : LeftSymmTwoCochain K A (ConformalDual K A))
    (hω : IsModuleTwoCocycle (coadjointLeftMod K A) ω)
    (hinv : IsInvariantTwoCochain ω) :
    IsQuadraticLeftSymmAlg K (TStarExtension K A ω hω)
      (tStarExtensionCanonicalForm K A ω hω) :=
  ⟨tStarExtensionCanonicalForm_isSymmetric K A ω hω,
    (tStarExtensionCanonicalForm_isInvariant_iff K A ω hω).mpr hinv,
    tStarExtensionCanonicalForm_isNonDegenerate K A ω hω⟩

/-- Lemma 6.5 (`main.tex:717-720`, biconditional): for a finitely generated free
$K[\partial]$-module $A$ and a $2$-cocycle $\omega \in C^2(A, A^{*c}_L)$, the $T^*$-extension
$(T^*_\omega A, B)$ with canonical form `tStarExtensionCanonicalForm K A ω hω` is a quadratic
left-symmetric conformal algebra if and only if $\omega$ is invariant. -/
theorem tStarExtension_isQuadratic_iff [LeftSymmetricConformalAlgebra K A]
    [Module.Free K[X] A] [Module.Finite K[X] A]
    (ω : LeftSymmTwoCochain K A (ConformalDual K A))
    (hω : IsModuleTwoCocycle (coadjointLeftMod K A) ω) :
    IsQuadraticLeftSymmAlg K (TStarExtension K A ω hω)
        (tStarExtensionCanonicalForm K A ω hω) ↔
      IsInvariantTwoCochain ω :=
  ⟨fun hq ↦ (tStarExtensionCanonicalForm_isInvariant_iff K A ω hω).mp hq.2.1,
    tStarExtension_isQuadratic K A ω hω⟩

/-- Without $K[\partial]$-torsion-freeness, the canonical bilinear form on $A \oplus A^{*c}$ need
not be non-degenerate: for `A = TrivialPartial ℚ`, `(TrivialPartial ℚ)^{*c} = 0`, so `(1, 0) ≠ 0`
lies in the kernel of `toDualHom (tStarCanonicalForm ℚ (TrivialPartial ℚ))`. -/
theorem not_tStarCanonicalForm_isNonDegenerate_trivialPartial :
    ¬ (tStarCanonicalForm ℚ (TrivialPartial ℚ)).IsNonDegenerate := by
  intro hnd
  have : Subsingleton (ConformalDual ℚ (TrivialPartial ℚ)) :=
    conformalDual_trivialPartial_subsingleton
  let x : TrivialPartial ℚ × ConformalDual ℚ (TrivialPartial ℚ) :=
    (Module.AEval.of ℚ ℚ (0 : ℚ) 1, 0)
  have hx0 : x ≠ 0 := fun h0 ↦ one_ne_zero ((Module.AEval.of ℚ ℚ (0 : ℚ)).injective
    ((congrArg Prod.fst h0).trans (map_zero _).symm))
  exact hx0 (hnd.1 (ConformalLinearMap.ext fun y ↦ by simp [x, Subsingleton.elim y.2 0]))

/-- Non-vacuous intended-domain instantiation of Lemma 6.5: for any `c : ℚ`, the trivial-cocycle
$T^*$-extension of the free rank-one left-symmetric conformal algebra `RankOneLeftSymm ℚ`
(`rankOneLeftSymmAlg ℚ c`) is a quadratic left-symmetric conformal algebra. -/
theorem rankOneLeftSymm_tStarExtension_isQuadratic (c : ℚ) :
    let alg : LeftSymmetricConformalAlgebra ℚ (RankOneLeftSymm ℚ) := rankOneLeftSymmAlg ℚ c
    let ω₀ : LeftSymmTwoCochain ℚ (RankOneLeftSymm ℚ)
        (ConformalDual ℚ (RankOneLeftSymm ℚ)) := 0
    have hω₀ : @IsModuleTwoCocycle ℚ (RankOneLeftSymm ℚ) _ _ _ _ _ alg _ _ _ _ _
        (@coadjointLeftMod ℚ (RankOneLeftSymm ℚ) _ _ _ _ _ alg _) ω₀ :=
      @isLeftSymmModuleTwoCocycle_zero ℚ (RankOneLeftSymm ℚ) _ _ _ _ _ alg _ _ _ _ _
        (@coadjointLeftMod ℚ (RankOneLeftSymm ℚ) _ _ _ _ _ alg _)
    @IsQuadraticLeftSymmAlg ℚ
      (@TStarExtension ℚ (RankOneLeftSymm ℚ) _ _ _ _ _ alg _ ω₀ hω₀) _ _ _ _ _
      (@instLeftSymmAlgTStarExtension ℚ (RankOneLeftSymm ℚ) _ _ _ _ _ alg _ ω₀ hω₀)
      (@tStarExtensionCanonicalForm ℚ (RankOneLeftSymm ℚ) _ _ _ _ _ alg _ ω₀ hω₀) := by
  let alg : LeftSymmetricConformalAlgebra ℚ (RankOneLeftSymm ℚ) := rankOneLeftSymmAlg ℚ c
  let ω₀ : LeftSymmTwoCochain ℚ (RankOneLeftSymm ℚ)
      (ConformalDual ℚ (RankOneLeftSymm ℚ)) := 0
  exact @tStarExtension_isQuadratic ℚ (RankOneLeftSymm ℚ) _ _ _ _ _ alg _ _ ω₀
    (@isLeftSymmModuleTwoCocycle_zero ℚ (RankOneLeftSymm ℚ) _ _ _ _ _ alg _ _ _ _ _
      (@coadjointLeftMod ℚ (RankOneLeftSymm ℚ) _ _ _ _ _ alg _))
    (fun _ _ _ ↦ by simp [ω₀])

end CanonicalFormAndLemma65

end Papers.arxiv_2210_00466
