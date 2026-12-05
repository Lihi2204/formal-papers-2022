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

public import Papers.arxiv_2210_00466.ConformalPoly
public import Papers.arxiv_2210_00466.Basic
public import Papers.arxiv_2210_00466.ConformalAlgebra
public import Papers.arxiv_2210_00466.Modules
public import Papers.arxiv_2210_00466.ConformalModules
public import Papers.arxiv_2210_00466.LinearDeformations
public import Papers.arxiv_2210_00466.LieCohomology
public import Mathlib.Algebra.MvPolynomial.Equiv
public import TauCeti.Algebra.MvPolynomial.Equiv

/-!
# Cochain Spaces and the Cochain Map $\Phi$ for Left-Symmetric Conformal Algebras

This module formalizes the cochain spaces $C^n(A, M)$ and the cochain map $\Phi$ from
Section 3.2 of Zhao and Hou (*The cohomology of left-symmetric conformal algebra and its
applications*, `arXiv:2210.00466`) under standard Lean axioms:

1. **Conformal $n$-cochains $C^n(A, M) = \mathrm{CHom}(A^{\otimes(n-1)} \otimes A, M)$**:
   `LeftSymmCochain` (parameterized by `m : ℕ` for `n = m + 1 ≥ 1`), skew-symmetric in the first
   `m` inputs, with low-degree identifications `leftSymmCochainOneEquiv` and
   `leftSymmCochainTwoEquiv`.
2. **Spectral coordinate equivalences**: `sumCoordAlgEquiv` and `mvPolySplitLastEquiv`, splitting
   the last spectral coordinate $\lambda_{m+1}$ into the polynomial coefficients of
   $\mathrm{CHom}(A, M)$.
3. **Natural cochain map $\Phi$ (`\label{diagram}`)**: `cochainPhiFun`, `cochainPhi`, and
   `cochainPhi_apply`, mapping
   $C^{m+1}_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M)) \to C^{m+2}(A, M)$.

## Main declarations

- `Papers.«arxiv-2210.00466».LeftSymmCochain`,
  `Papers.«arxiv-2210.00466».leftSymmCochainOneEquiv`,
  `Papers.«arxiv-2210.00466».leftSymmCochainTwoEquiv`
- `Papers.«arxiv-2210.00466».sumCoordAlgEquiv`,
  `Papers.«arxiv-2210.00466».mvPolySplitLastEquiv`
- `Papers.«arxiv-2210.00466».cochainPhiFun`,
  `Papers.«arxiv-2210.00466».cochainPhi`,
  `Papers.«arxiv-2210.00466».cochainPhi_apply`
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section LeftSymmCochainSpace

/-- A left-symmetric conformal $(m + 1)$-cochain $\eta \in C^{m+1}(A, M) =
\mathrm{CHom}(A^{\otimes m} \otimes A, M)$ (`main.tex:350`), $K$-multilinear in `m + 1`
arguments, skew-symmetric in the first `m` arguments, satisfying conformal antilinearity in the
first `m` slots and conformal right-equivariance in the last slot. -/
structure LeftSymmCochain (K A M : Type*) [CommRing K]
    [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    (m : ℕ) where
  /-- Underlying $K$-multilinear map $A^{m+1} \to M[\lambda_0, \dots, \lambda_{m-1}]$. -/
  toMultilinearMap :
    MultilinearMap (RingHom.id K) (fun _ : Fin (m + 1) ↦ A) (MvPolynomial (Fin m) K ⊗[K] M)
  /-- Conformal antilinearity in the first $m$ arguments. -/
  map_partial_castSucc' (i : Fin m) (a : Fin (m + 1) → A) :
    toMultilinearMap (Function.update a i.castSucc ((Polynomial.X : K[X]) • a i.castSucc)) =
      polyEndHom K M (Fin m) (-MvPolynomial.X i) (toMultilinearMap a)
  /-- Conformal right-equivariance in the last argument. -/
  map_partial_last' (a : Fin (m + 1) → A) :
    toMultilinearMap (Function.update a (Fin.last m) ((Polynomial.X : K[X]) • a (Fin.last m))) =
      polyEndHom K M (Fin m) (MvPolynomial.C Polynomial.X + ∑ i : Fin m, MvPolynomial.X i)
        (toMultilinearMap a)
  /-- Skew-symmetry under transpositions of the first $m$ arguments. -/
  map_swap_castSucc' (i j : Fin m) (hij : i ≠ j) (a : Fin (m + 1) → A) :
    toMultilinearMap (a ∘ Equiv.swap i.castSucc j.castSucc) =
      -polySubst K M (cochainPermSubst K m (Equiv.swap i.castSucc j.castSucc)) (toMultilinearMap a)

namespace LeftSymmCochain

variable {K A M : Type*} [CommRing K]
  [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
  {m : ℕ}

instance instFunLike :
    FunLike (LeftSymmCochain K A M m) (Fin (m + 1) → A) (MvPolynomial (Fin m) K ⊗[K] M) where
  coe η := η.toMultilinearMap
  coe_injective η₁ η₂ h := by
    cases η₁; cases η₂; congr 1; exact MultilinearMap.ext (congrFun h)

@[ext]
theorem ext {η₁ η₂ : LeftSymmCochain K A M m} (h : ∀ a, η₁ a = η₂ a) : η₁ = η₂ :=
  DFunLike.ext η₁ η₂ h

@[simp]
theorem coe_mk (f : MultilinearMap (RingHom.id K) (fun _ : Fin (m + 1) ↦ A)
      (MvPolynomial (Fin m) K ⊗[K] M))
    (h1 h2 h3) (a : Fin (m + 1) → A) :
    (⟨f, h1, h2, h3⟩ : LeftSymmCochain K A M m) a = f a := rfl

theorem toMultilinearMap_apply (η : LeftSymmCochain K A M m) (a : Fin (m + 1) → A) :
    η.toMultilinearMap a = η a := rfl

@[simp]
theorem map_update_add (η : LeftSymmCochain K A M m) (a : Fin (m + 1) → A)
    (r : Fin (m + 1)) (x y : A) :
    η (Function.update a r (x + y)) = η (Function.update a r x) + η (Function.update a r y) :=
  η.toMultilinearMap.map_update_add a r x y

@[simp]
theorem map_update_smul (η : LeftSymmCochain K A M m) (a : Fin (m + 1) → A)
    (r : Fin (m + 1)) (c : K) (x : A) :
    η (Function.update a r (c • x)) = c • η (Function.update a r x) :=
  η.toMultilinearMap.map_update_smul a r c x

@[simp]
theorem map_update_zero (η : LeftSymmCochain K A M m) (a : Fin (m + 1) → A)
    (r : Fin (m + 1)) :
    η (Function.update a r 0) = 0 :=
  η.toMultilinearMap.map_update_zero a r

theorem map_partial_castSucc (η : LeftSymmCochain K A M m) (i : Fin m)
    (a : Fin (m + 1) → A) :
    η (Function.update a i.castSucc ((Polynomial.X : K[X]) • a i.castSucc)) =
      polyEndHom K M (Fin m) (-MvPolynomial.X i) (η a) :=
  η.map_partial_castSucc' i a

theorem map_partial_last (η : LeftSymmCochain K A M m) (a : Fin (m + 1) → A) :
    η (Function.update a (Fin.last m) ((Polynomial.X : K[X]) • a (Fin.last m))) =
      polyEndHom K M (Fin m) (MvPolynomial.C Polynomial.X + ∑ i : Fin m, MvPolynomial.X i)
        (η a) :=
  η.map_partial_last' a

theorem map_swap_castSucc (η : LeftSymmCochain K A M m) (i j : Fin m) (hij : i ≠ j)
    (a : Fin (m + 1) → A) :
    η (a ∘ Equiv.swap i.castSucc j.castSucc) =
      -polySubst K M (cochainPermSubst K m (Equiv.swap i.castSucc j.castSucc)) (η a) :=
  η.map_swap_castSucc' i j hij a

/-- Unified conformal sesquilinearity in all `m + 1` slots:
$\eta(\mathrm{update}\,a\,r\,(\partial a_r)) = -\lambda_r\,\eta(a)$. -/
theorem map_partial (η : LeftSymmCochain K A M m) (r : Fin (m + 1))
    (a : Fin (m + 1) → A) :
    η (Function.update a r ((Polynomial.X : K[X]) • a r)) =
      polyEndHom K M (Fin m) (-cochainSpectralCoord K m r) (η a) := by
  refine Fin.lastCases ?_ ?_ r
  · rw [map_partial_last, cochainSpectralCoord_last]
    congr 2; abel
  · intro i
    rw [map_partial_castSucc, cochainSpectralCoord_castSucc]

private lemma polyEndHom_C_apply {σ : Type*} (c : K)
    (v : MvPolynomial σ K ⊗[K] M) :
    polyEndHom K M σ (MvPolynomial.C (Polynomial.C c)) v = c • v := by
  have hc : (MvPolynomial.C (Polynomial.C c) : MvPolynomial σ K[X]) =
      algebraMap K (MvPolynomial σ K[X]) c := by
    rw [IsScalarTower.algebraMap_apply K K[X] (MvPolynomial σ K[X]),
      Polynomial.C_eq_algebraMap, MvPolynomial.algebraMap_eq]
  rw [hc, AlgHom.commutes, Module.algebraMap_end_apply]

theorem map_poly_smul (η : LeftSymmCochain K A M m) (r : Fin (m + 1))
    (p : K[X]) (a : Fin (m + 1) → A) :
    η (Function.update a r (p • a r)) =
      polyEndHom K M (Fin m) (Polynomial.aeval (-cochainSpectralCoord K m r) p) (η a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_smul, map_update_add, hp, hq, Polynomial.aeval_add, map_add, LinearMap.add_apply]
  | monomial k c =>
    have hpow : ∀ (j : ℕ) (b : Fin (m + 1) → A),
        η (Function.update b r (((Polynomial.X : K[X]) ^ j) • b r)) =
          polyEndHom K M (Fin m) ((-cochainSpectralCoord K m r) ^ j) (η b) := by
      intro j b
      induction j with
      | zero => simp
      | succ j ih =>
        have hupd : Function.update b r (((Polynomial.X : K[X]) ^ (j + 1)) • b r) =
            Function.update (Function.update b r (((Polynomial.X : K[X]) ^ j) • b r)) r
              ((Polynomial.X : K[X]) •
                (Function.update b r (((Polynomial.X : K[X]) ^ j) • b r) r)) := by
          rw [Function.update_self, Function.update_idem, ← mul_smul, ← pow_succ']
        rw [hupd, map_partial, ih, pow_succ', map_mul, mul_apply_eq_comp]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap, mul_smul,
      IsScalarTower.algebraMap_smul, map_update_smul, hpow,
      map_mul (Polynomial.aeval (-cochainSpectralCoord K m r)), AlgHom.commutes,
      map_pow (Polynomial.aeval (-cochainSpectralCoord K m r)), Polynomial.aeval_X,
      map_mul (polyEndHom K M (Fin m)), mul_apply_eq_comp, AlgHom.commutes,
      Module.algebraMap_end_apply]

instance instZero : Zero (LeftSymmCochain K A M m) where
  zero :=
    { toMultilinearMap := 0
      map_partial_castSucc' := fun _ _ ↦ by simp
      map_partial_last' := fun _ ↦ by simp
      map_swap_castSucc' := fun _ _ _ _ ↦ by simp }

@[simp]
theorem zero_apply (a : Fin (m + 1) → A) : (0 : LeftSymmCochain K A M m) a = 0 := rfl

instance instAdd : Add (LeftSymmCochain K A M m) where
  add η₁ η₂ :=
    { toMultilinearMap := η₁.toMultilinearMap + η₂.toMultilinearMap
      map_partial_castSucc' := fun i a ↦ by
        simp only [add_apply, toMultilinearMap_apply, map_add, η₁.map_partial_castSucc,
          η₂.map_partial_castSucc]
      map_partial_last' := fun a ↦ by
        simp only [add_apply, toMultilinearMap_apply, map_add, η₁.map_partial_last,
          η₂.map_partial_last]
      map_swap_castSucc' := fun i j hij a ↦ by
        simp only [add_apply, toMultilinearMap_apply, map_add, η₁.map_swap_castSucc i j hij,
          η₂.map_swap_castSucc i j hij, neg_add] }

@[simp]
theorem add_apply (η₁ η₂ : LeftSymmCochain K A M m) (a : Fin (m + 1) → A) :
    (η₁ + η₂) a = η₁ a + η₂ a := rfl

instance instNeg : Neg (LeftSymmCochain K A M m) where
  neg η :=
    { toMultilinearMap := -η.toMultilinearMap
      map_partial_castSucc' := fun i a ↦ by
        simp only [neg_apply, toMultilinearMap_apply, map_neg, η.map_partial_castSucc]
      map_partial_last' := fun a ↦ by
        simp only [neg_apply, toMultilinearMap_apply, map_neg, η.map_partial_last]
      map_swap_castSucc' := fun i j hij a ↦ by
        simp only [neg_apply, toMultilinearMap_apply, map_neg, η.map_swap_castSucc i j hij] }

@[simp]
theorem neg_apply (η : LeftSymmCochain K A M m) (a : Fin (m + 1) → A) :
    (-η) a = -η a := rfl

instance instSub : Sub (LeftSymmCochain K A M m) where
  sub η₁ η₂ :=
    { toMultilinearMap := η₁.toMultilinearMap - η₂.toMultilinearMap
      map_partial_castSucc' := fun i a ↦ by
        simp only [sub_apply, toMultilinearMap_apply, map_sub, η₁.map_partial_castSucc,
          η₂.map_partial_castSucc]
      map_partial_last' := fun a ↦ by
        simp only [sub_apply, toMultilinearMap_apply, map_sub, η₁.map_partial_last,
          η₂.map_partial_last]
      map_swap_castSucc' := fun i j hij a ↦ by
        simp only [sub_apply, toMultilinearMap_apply, map_sub, η₁.map_swap_castSucc i j hij,
          η₂.map_swap_castSucc i j hij, neg_sub]
        abel }

@[simp]
theorem sub_apply (η₁ η₂ : LeftSymmCochain K A M m) (a : Fin (m + 1) → A) :
    (η₁ - η₂) a = η₁ a - η₂ a := rfl

instance instSMulNat : SMul ℕ (LeftSymmCochain K A M m) where
  smul n η :=
    { toMultilinearMap := n • η.toMultilinearMap
      map_partial_castSucc' := fun i a ↦ by
        change n • η (Function.update a i.castSucc ((Polynomial.X : K[X]) • a i.castSucc)) =
          polyEndHom K M (Fin m) (-MvPolynomial.X i) (n • η a)
        rw [η.map_partial_castSucc, map_nsmul]
      map_partial_last' := fun a ↦ by
        change n • η (Function.update a (Fin.last m) ((Polynomial.X : K[X]) • a (Fin.last m))) =
          polyEndHom K M (Fin m) (MvPolynomial.C Polynomial.X + ∑ i : Fin m, MvPolynomial.X i)
            (n • η a)
        rw [η.map_partial_last, map_nsmul]
      map_swap_castSucc' := fun i j hij a ↦ by
        change n • η (a ∘ Equiv.swap i.castSucc j.castSucc) =
          -polySubst K M (cochainPermSubst K m (Equiv.swap i.castSucc j.castSucc)) (n • η a)
        rw [η.map_swap_castSucc i j hij, map_nsmul, smul_neg] }

instance instSMulInt : SMul ℤ (LeftSymmCochain K A M m) where
  smul z η :=
    { toMultilinearMap := z • η.toMultilinearMap
      map_partial_castSucc' := fun i a ↦ by
        change z • η (Function.update a i.castSucc ((Polynomial.X : K[X]) • a i.castSucc)) =
          polyEndHom K M (Fin m) (-MvPolynomial.X i) (z • η a)
        rw [η.map_partial_castSucc, map_zsmul]
      map_partial_last' := fun a ↦ by
        change z • η (Function.update a (Fin.last m) ((Polynomial.X : K[X]) • a (Fin.last m))) =
          polyEndHom K M (Fin m) (MvPolynomial.C Polynomial.X + ∑ i : Fin m, MvPolynomial.X i)
            (z • η a)
        rw [η.map_partial_last, map_zsmul]
      map_swap_castSucc' := fun i j hij a ↦ by
        change z • η (a ∘ Equiv.swap i.castSucc j.castSucc) =
          -polySubst K M (cochainPermSubst K m (Equiv.swap i.castSucc j.castSucc)) (z • η a)
        rw [η.map_swap_castSucc i j hij, map_zsmul, smul_neg] }

instance instAddCommGroup : AddCommGroup (LeftSymmCochain K A M m) :=
  Function.Injective.addCommGroup
    (LeftSymmCochain.toMultilinearMap : LeftSymmCochain K A M m → _)
    (fun η₁ η₂ h ↦ by cases η₁; cases η₂; cases h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instSMulK : SMul K (LeftSymmCochain K A M m) where
  smul c η :=
    { toMultilinearMap := c • η.toMultilinearMap
      map_partial_castSucc' := fun i a ↦ by
        change c • η (Function.update a i.castSucc ((Polynomial.X : K[X]) • a i.castSucc)) =
          polyEndHom K M (Fin m) (-MvPolynomial.X i) (c • η a)
        rw [η.map_partial_castSucc, map_smul]
      map_partial_last' := fun a ↦ by
        change c • η (Function.update a (Fin.last m) ((Polynomial.X : K[X]) • a (Fin.last m))) =
          polyEndHom K M (Fin m) (MvPolynomial.C Polynomial.X + ∑ i : Fin m, MvPolynomial.X i)
            (c • η a)
        rw [η.map_partial_last, map_smul]
      map_swap_castSucc' := fun i j hij a ↦ by
        change c • η (a ∘ Equiv.swap i.castSucc j.castSucc) =
          -polySubst K M (cochainPermSubst K m (Equiv.swap i.castSucc j.castSucc)) (c • η a)
        rw [η.map_swap_castSucc i j hij, map_smul, smul_neg] }

@[simp]
theorem smul_apply (c : K) (η : LeftSymmCochain K A M m) (a : Fin (m + 1) → A) :
    (c • η) a = c • η a := rfl

instance instModuleK : Module K (LeftSymmCochain K A M m) where
  one_smul _ := ext fun _ ↦ one_smul K _
  mul_smul c d η := ext fun a ↦ by
    simp only [smul_apply]
    exact mul_smul c d (η a)
  smul_zero c := ext fun a ↦ by
    simp only [smul_apply, zero_apply]
    exact smul_zero c
  smul_add c η₁ η₂ := ext fun a ↦ by
    simp only [smul_apply, add_apply]
    exact smul_add c (η₁ a) (η₂ a)
  add_smul c d η := ext fun a ↦ by
    simp only [smul_apply, add_apply, add_smul]
  zero_smul _ := ext fun _ ↦ zero_smul K _

private lemma polyEndHom_comm (p q : MvPolynomial (Fin m) K[X])
    (v : MvPolynomial (Fin m) K ⊗[K] M) :
    polyEndHom K M (Fin m) p (polyEndHom K M (Fin m) q v) =
      polyEndHom K M (Fin m) q (polyEndHom K M (Fin m) p v) := by
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm]

instance instSMulPoly : SMul K[X] (LeftSymmCochain K A M m) where
  smul p η :=
    { toMultilinearMap := (polyEndHom K M (Fin m) (MvPolynomial.C p)).compMultilinearMap
        η.toMultilinearMap
      map_partial_castSucc' := fun i a ↦ by
        simp only [LinearMap.compMultilinearMap_apply, toMultilinearMap_apply,
          η.map_partial_castSucc, polyEndHom_comm]
      map_partial_last' := fun a ↦ by
        simp only [LinearMap.compMultilinearMap_apply, toMultilinearMap_apply, η.map_partial_last,
          polyEndHom_comm]
      map_swap_castSucc' := fun i j hij a ↦ by
        simp only [LinearMap.compMultilinearMap_apply, toMultilinearMap_apply,
          η.map_swap_castSucc' i j hij, map_neg, polySubst_polyEndHom, polySubstAlg_C] }

@[simp]
theorem poly_smul_apply (p : K[X]) (η : LeftSymmCochain K A M m) (a : Fin (m + 1) → A) :
    (p • η) a = polyEndHom K M (Fin m) (MvPolynomial.C p) (η a) := rfl

instance instModulePoly : Module K[X] (LeftSymmCochain K A M m) where
  one_smul _ := ext fun _ ↦ by simp [poly_smul_apply]
  mul_smul _ _ _ := ext fun _ ↦ by simp [poly_smul_apply, map_mul, mul_apply_eq_comp]
  smul_zero p := ext fun a ↦ by simp [poly_smul_apply]
  smul_add p η₁ η₂ := ext fun a ↦ by simp [poly_smul_apply, map_add]
  add_smul p q η := ext fun a ↦ by simp [poly_smul_apply, map_add]
  zero_smul η := ext fun a ↦ by simp [poly_smul_apply]

instance instIsScalarTower : IsScalarTower K K[X] (LeftSymmCochain K A M m) where
  smul_assoc c p η := ext fun a ↦ by
    simp only [smul_apply, poly_smul_apply, Algebra.smul_def, algebraMap_eq, map_mul,
      mul_apply_eq_comp, polyEndHom_C_apply]

end LeftSymmCochain

end LeftSymmCochainSpace

section LowDegreeCochains

variable (K A M : Type*) [CommRing K]
  [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]

private lemma aeval_C_X_eq_C_zero (p : K[X]) :
    Polynomial.aeval (MvPolynomial.C Polynomial.X : MvPolynomial (Fin 0) K[X]) p =
      MvPolynomial.C p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.C_eq_algebraMap, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K K[X] (MvPolynomial (Fin 0) K[X]),
      MvPolynomial.algebraMap_eq, ← map_pow, ← map_mul, ← Polynomial.C_eq_algebraMap]

/-- Degree-$1$ left-symmetric conformal cochains $C^1(A, M) = \mathrm{CHom}(A, M)$ are
canonically $K[\partial]$-isomorphic to $K[\partial]$-linear maps `A →ₗ[K[X]] M`. -/
def leftSymmCochainOneEquiv : LeftSymmCochain K A M 0 ≃ₗ[K[X]] (A →ₗ[K[X]] M) where
  toFun η :=
    { toFun := fun a ↦ mvPolyZeroEquiv K M (η ![a])
      map_add' := fun a b ↦ by
        have hupd : (![a + b] : Fin 1 → A) = Function.update ![a] 0 (a + b) := by
          ext i; fin_cases i; rfl
        have ha : Function.update (![a] : Fin 1 → A) 0 a = ![a] := by
          ext i; fin_cases i; rfl
        have hb : Function.update (![a] : Fin 1 → A) 0 b = ![b] := by
          ext i; fin_cases i; rfl
        rw [hupd, η.map_update_add, ha, hb, map_add]
      map_smul' := fun p a ↦ by
        simp only [RingHom.id_apply]
        have hupd : (![p • a] : Fin 1 → A) =
            Function.update ![a] (Fin.last 0) (p • (![a] (Fin.last 0))) := by
          ext i; fin_cases i; rfl
        rw [hupd, η.map_poly_smul (Fin.last 0) p ![a]]
        have hc : Polynomial.aeval (-cochainSpectralCoord K 0 (Fin.last 0)) p =
            MvPolynomial.C p := by
          rw [cochainSpectralCoord_last]
          have h0 : -(-MvPolynomial.C Polynomial.X - ∑ i : Fin 0, MvPolynomial.X i) =
              (MvPolynomial.C Polynomial.X : MvPolynomial (Fin 0) K[X]) := by simp
          rw [h0, aeval_C_X_eq_C_zero]
        rw [hc, mvPolyZeroEquiv_polyEndHom_C] }
  invFun g :=
    { toMultilinearMap :=
        { toFun := fun a ↦ 1 ⊗ₜ[K] g (a 0)
          map_update_add' := fun a r x y ↦ by
            fin_cases r; simp [map_add, tmul_add]
          map_update_smul' := fun a r c x ↦ by
            fin_cases r
            have hg : g (c • x) = c • g x := by
              rw [← IsScalarTower.algebraMap_smul K[X] c x, g.map_smul,
                IsScalarTower.algebraMap_smul]
            simp [hg] }
      map_partial_castSucc' := fun i ↦ Fin.elim0 i
      map_partial_last' := fun a ↦ by
        dsimp only [MultilinearMap.coe_mk]
        have h0_eq : (0 : Fin (0 + 1)) = Fin.last 0 := rfl
        rw [h0_eq, Function.update_self, g.map_smul]
        have h0 : (MvPolynomial.C Polynomial.X : MvPolynomial (Fin 0) K[X]) +
            ∑ i : Fin 0, MvPolynomial.X i = MvPolynomial.C Polynomial.X := by simp
        rw [h0, polyEndHom_C_tmul]
      map_swap_castSucc' := fun i ↦ Fin.elim0 i }
  left_inv η := LeftSymmCochain.ext fun a ↦ by
    have ha : (![a 0] : Fin 1 → A) = a := by ext i; fin_cases i; rfl
    change 1 ⊗ₜ[K] mvPolyZeroEquiv K M (η ![a 0]) = η a
    rw [ha, ← mvPolyZeroEquiv_symm_apply, LinearEquiv.symm_apply_apply]
  right_inv g := LinearMap.ext fun a ↦ by simp
  map_add' η₁ η₂ := LinearMap.ext fun a ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [LeftSymmCochain.add_apply, map_add]
  map_smul' p η := LinearMap.ext fun a ↦ by
    simp [LeftSymmCochain.poly_smul_apply, mvPolyZeroEquiv_polyEndHom_C]

@[simp]
theorem leftSymmCochainOneEquiv_apply (η : LeftSymmCochain K A M 0) (a : A) :
    leftSymmCochainOneEquiv K A M η a = mvPolyZeroEquiv K M (η ![a]) := by
  simp [leftSymmCochainOneEquiv]

@[simp]
theorem leftSymmCochainOneEquiv_symm_apply (g : A →ₗ[K[X]] M) (a : Fin 1 → A) :
    (leftSymmCochainOneEquiv K A M).symm g a = 1 ⊗ₜ[K] g (a 0) := by
  simp [leftSymmCochainOneEquiv]

private def mvPolyOneToPolyMod : (MvPolynomial (Fin 1) K ⊗[K] M) →ₗ[K] PolynomialModule K M :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun (q : MvPolynomial (Fin 1) K) (m : M) ↦
      (MvPolynomial.uniqueAlgEquiv K (Fin 1) q) • PolynomialModule.single K 0 m)
    (fun q₁ q₂ m ↦ by simp [add_smul])
    (fun r q m ↦ by simp [smul_assoc])
    (fun q m₁ m₂ ↦ by simp [PolynomialModule.single_add, smul_add])
    (fun r q m ↦ by rw [PolynomialModule.single_smul, smul_comm])

private lemma mvPolyOneToPolyMod_evalOnePolyAt (P : PolynomialModule K M) :
    mvPolyOneToPolyMod K M (evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0) P) = P := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single k m =>
    rw [evalOnePolyAt_single]
    have hmap : MvPolynomial.map (algebraMap K K[X])
        ((MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ k) =
        (MvPolynomial.X 0 : MvPolynomial (Fin 1) K[X]) ^ k := by simp
    rw [← hmap, polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul, mul_one]
    simp only [mvPolyOneToPolyMod, TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_pow]
    have hx : MvPolynomial.uniqueAlgEquiv K (Fin 1) (MvPolynomial.X 0) = (Polynomial.X : K[X]) := by
      simp [MvPolynomial.uniqueAlgEquiv_apply]
    rw [hx, ← Polynomial.monomial_one_right_eq_X_pow, PolynomialModule.monomial_smul_single,
      one_smul, add_zero]

private lemma evalOnePolyAt_mvPolyOneToPolyMod (v : MvPolynomial (Fin 1) K ⊗[K] M) :
    evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0) (mvPolyOneToPolyMod K M v) = v := by
  induction v using TensorProduct.inductionOn with
  | tmul q m =>
    induction q using MvPolynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
    | monomial e c =>
      have he : MvPolynomial.monomial e c =
          c • (MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ (e 0) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_one, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
      rw [he, ← TensorProduct.smul_tmul', map_smul, map_smul]
      congr 1
      have h1 : ((MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ (e 0)) ⊗ₜ[K] m =
          evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0) (PolynomialModule.single K (e 0) m) := by
        rw [evalOnePolyAt_single]
        have hmap : MvPolynomial.map (algebraMap K K[X])
            ((MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ (e 0)) =
            (MvPolynomial.X 0 : MvPolynomial (Fin 1) K[X]) ^ (e 0) := by simp
        rw [← hmap, polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul, mul_one]
      rw [h1, mvPolyOneToPolyMod_evalOnePolyAt]
  | add x y hx hy => simp only [map_add, hx, hy]

private def mvPolyOneEquiv : PolynomialModule K M ≃ₗ[K] (MvPolynomial (Fin 1) K ⊗[K] M) :=
  LinearEquiv.ofLinearMap
    (evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0))
    (mvPolyOneToPolyMod K M)
    (LinearMap.ext (evalOnePolyAt_mvPolyOneToPolyMod K M))
    (LinearMap.ext (mvPolyOneToPolyMod_evalOnePolyAt K M))

/-- Degree-$2$ left-symmetric conformal cochains $C^2(A, M) = \mathrm{CHom}(A \otimes A, M)$ are
canonically $K$-isomorphic to `LeftSymmTwoCochain K A M`. -/
def leftSymmCochainTwoEquiv : LeftSymmCochain K A M 1 ≃ₗ[K] LeftSymmTwoCochain K A M where
  toFun η :=
    { toBilin := LinearMap.mk₂ K
        (fun a b ↦ (mvPolyOneEquiv K M).symm (η ![a, b]))
        (fun a₁ a₂ b ↦ by
          have hupd : (![a₁ + a₂, b] : Fin 2 → A) = Function.update ![a₁, b] 0 (a₁ + a₂) := by
            ext i; fin_cases i <;> rfl
          have ha₁ : Function.update (![a₁, b] : Fin 2 → A) 0 a₁ = ![a₁, b] := by
            ext i; fin_cases i <;> rfl
          have ha₂ : Function.update (![a₁, b] : Fin 2 → A) 0 a₂ = ![a₂, b] := by
            ext i; fin_cases i <;> rfl
          rw [hupd, η.map_update_add, ha₁, ha₂, map_add])
        (fun c a b ↦ by
          have hupd : (![c • a, b] : Fin 2 → A) = Function.update ![a, b] 0 (c • a) := by
            ext i; fin_cases i <;> rfl
          have ha : Function.update (![a, b] : Fin 2 → A) 0 a = ![a, b] := by
            ext i; fin_cases i <;> rfl
          rw [hupd, η.map_update_smul, ha, map_smul])
        (fun a b₁ b₂ ↦ by
          have hupd : (![a, b₁ + b₂] : Fin 2 → A) = Function.update ![a, b₁] 1 (b₁ + b₂) := by
            ext i; fin_cases i <;> rfl
          have hb₁ : Function.update (![a, b₁] : Fin 2 → A) 1 b₁ = ![a, b₁] := by
            ext i; fin_cases i <;> rfl
          have hb₂ : Function.update (![a, b₁] : Fin 2 → A) 1 b₂ = ![a, b₂] := by
            ext i; fin_cases i <;> rfl
          rw [hupd, η.map_update_add, hb₁, hb₂, map_add])
        (fun c a b ↦ by
          have hupd : (![a, c • b] : Fin 2 → A) = Function.update ![a, b] 1 (c • b) := by
            ext i; fin_cases i <;> rfl
          have hb : Function.update (![a, b] : Fin 2 → A) 1 b = ![a, b] := by
            ext i; fin_cases i <;> rfl
          rw [hupd, η.map_update_smul, hb, map_smul])
      map_partial_left' := fun a b ↦ by
        apply (mvPolyOneEquiv K M).injective
        simp only [LinearMap.mk₂_apply, LinearEquiv.apply_symm_apply, map_neg]
        change η (![(Polynomial.X : K[X]) • a, b]) =
          -evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0)
            ((Polynomial.X : K[X]) • (mvPolyOneEquiv K M).symm (η ![a, b]))
        have hupd : (![(Polynomial.X : K[X]) • a, b] : Fin 2 → A) =
            Function.update ![a, b] (0 : Fin 1).castSucc
              ((Polynomial.X : K[X]) • (![a, b] : Fin 2 → A) (0 : Fin 1).castSucc) := by
          ext i; fin_cases i <;> rfl
        rw [hupd, η.map_partial_castSucc, evalOnePolyAt_X_smul]
        change polyEndHom K M (Fin 1) (-MvPolynomial.X 0) (η ![a, b]) =
          -polyEndHom K M (Fin 1) (MvPolynomial.X 0)
            ((mvPolyOneEquiv K M) ((mvPolyOneEquiv K M).symm (η ![a, b])))
        rw [LinearEquiv.apply_symm_apply, map_neg, LinearMap.neg_apply]
      map_partial_right' := fun a b ↦ by
        apply (mvPolyOneEquiv K M).injective
        simp only [LinearMap.mk₂_apply, LinearEquiv.apply_symm_apply]
        change η (![a, (Polynomial.X : K[X]) • b]) =
          evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0)
            (shiftMul K M ((mvPolyOneEquiv K M).symm (η ![a, b])))
        have hupd : (![a, (Polynomial.X : K[X]) • b] : Fin 2 → A) =
            Function.update ![a, b] (Fin.last 1)
              ((Polynomial.X : K[X]) • (![a, b] : Fin 2 → A) (Fin.last 1)) := by
          ext i; fin_cases i <;> rfl
        rw [hupd, η.map_partial_last, evalOnePolyAt_shiftMul]
        change polyEndHom K M (Fin 1)
            (MvPolynomial.C Polynomial.X + ∑ i : Fin 1, MvPolynomial.X i) (η ![a, b]) =
          polyEndHom K M (Fin 1) (MvPolynomial.C Polynomial.X + MvPolynomial.X 0)
            ((mvPolyOneEquiv K M) ((mvPolyOneEquiv K M).symm (η ![a, b])))
        rw [LinearEquiv.apply_symm_apply, Fin.sum_univ_one] }
  invFun ω :=
    { toMultilinearMap :=
        { toFun := fun a ↦ mvPolyOneEquiv K M (ω (a 0) (a 1))
          map_update_add' := fun a r x y ↦ by
            fin_cases r <;> simp
          map_update_smul' := fun a r c x ↦ by
            fin_cases r <;> simp }
      map_partial_castSucc' := fun i a ↦ by
        fin_cases i
        dsimp only [MultilinearMap.coe_mk]
        change evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0)
            (ω ((Polynomial.X : K[X]) • a 0) (a 1)) =
          polyEndHom K M (Fin 1) (-MvPolynomial.X 0)
            (evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0) (ω (a 0) (a 1)))
        rw [ω.map_partial_left, map_neg, evalOnePolyAt_X_smul, map_neg, LinearMap.neg_apply]
      map_partial_last' := fun a ↦ by
        have hne : (0 : Fin 2) ≠ Fin.last 1 := by decide
        have heq : (1 : Fin 2) = Fin.last 1 := rfl
        simp only [MultilinearMap.coe_mk, heq, Function.update_self, Function.update_of_ne hne]
        change evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0)
            (ω (a 0) ((Polynomial.X : K[X]) • a 1)) =
          polyEndHom K M (Fin 1)
            (MvPolynomial.C Polynomial.X + ∑ i : Fin 1, MvPolynomial.X i)
            (evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0) (ω (a 0) (a 1)))
        rw [ω.map_partial_right, evalOnePolyAt_shiftMul, Fin.sum_univ_one]
      map_swap_castSucc' := fun i j hij _ ↦ by
        exfalso; apply hij; fin_cases i; fin_cases j; rfl }
  left_inv η := LeftSymmCochain.ext fun a ↦ by
    have ha : (![a 0, a 1] : Fin 2 → A) = a := by ext i; fin_cases i <;> rfl
    change mvPolyOneEquiv K M ((mvPolyOneEquiv K M).symm (η ![a 0, a 1])) = η a
    rw [LinearEquiv.apply_symm_apply, ha]
  right_inv ω := LeftSymmTwoCochain.ext fun a b ↦ by
    change (mvPolyOneEquiv K M).symm (mvPolyOneEquiv K M (ω a b)) = ω a b
    rw [LinearEquiv.symm_apply_apply]
  map_add' η₁ η₂ := LeftSymmTwoCochain.ext fun a b ↦ by
    change (mvPolyOneEquiv K M).symm (η₁ ![a, b] + η₂ ![a, b]) =
      (mvPolyOneEquiv K M).symm (η₁ ![a, b]) + (mvPolyOneEquiv K M).symm (η₂ ![a, b])
    rw [map_add]
  map_smul' c η := LeftSymmTwoCochain.ext fun a b ↦ by
    change (mvPolyOneEquiv K M).symm ((c • η) ![a, b]) =
      c • (mvPolyOneEquiv K M).symm (η ![a, b])
    rw [LeftSymmCochain.smul_apply, map_smul]

@[simp]
theorem leftSymmCochainTwoEquiv_symm_apply (ω : LeftSymmTwoCochain K A M) (a : Fin 2 → A) :
    (leftSymmCochainTwoEquiv K A M).symm ω a =
      evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0) (ω (a 0) (a 1)) := by
  rfl

theorem evalOnePolyAt_leftSymmCochainTwoEquiv (η : LeftSymmCochain K A M 1) (a b : A) :
    evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0) (leftSymmCochainTwoEquiv K A M η a b) =
      η ![a, b] := by
  change (mvPolyOneEquiv K M) ((mvPolyOneEquiv K M).symm (η ![a, b])) = η ![a, b]
  exact (mvPolyOneEquiv K M).apply_symm_apply _

end LowDegreeCochains

section SpectralEquivs

section SumCoord

variable (K : Type*) [CommRing K]

/-- Unimodular change of spectral variables on `MvPolynomial (Fin (m + 1)) K` sending
$(\lambda_0, \dots, \lambda_{m-1}, \lambda_m) \mapsto (\lambda_0, \dots, \lambda_{m-1},
\lambda_0 + \dots + \lambda_m)$ with inverse $\lambda_m \mapsto \mu - \lambda_0 - \dots -
\lambda_{m-1}$. -/
def sumCoordAlgEquiv (m : ℕ) :
    MvPolynomial (Fin (m + 1)) K ≃ₐ[K] MvPolynomial (Fin (m + 1)) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval
      (Fin.lastCases (∑ i : Fin (m + 1), MvPolynomial.X i) (fun i ↦ MvPolynomial.X i.castSucc)))
    (MvPolynomial.aeval
      (Fin.lastCases
        (MvPolynomial.X (Fin.last m) - ∑ i : Fin m, MvPolynomial.X i.castSucc)
        (fun i ↦ MvPolynomial.X i.castSucc)))
    (by
      apply MvPolynomial.algHom_ext
      intro r
      refine Fin.lastCases ?_ ?_ r
      · simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          Fin.lastCases_last, map_sub, map_sum, Fin.sum_univ_castSucc,
          Fin.lastCases_castSucc, AlgHom.id_apply]
        abel
      · intro i
        simp)
    (by
      apply MvPolynomial.algHom_ext
      intro r
      refine Fin.lastCases ?_ ?_ r
      · rw [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X, Fin.lastCases_last,
          map_sum, Fin.sum_univ_castSucc]
        simp only [MvPolynomial.aeval_X, Fin.lastCases_castSucc, Fin.lastCases_last,
          AlgHom.id_apply]
        abel
      · intro i
        simp)

@[simp]
theorem sumCoordAlgEquiv_castSucc (m : ℕ) (i : Fin m) :
    sumCoordAlgEquiv K m (MvPolynomial.X i.castSucc) = MvPolynomial.X i.castSucc := by
  simp [sumCoordAlgEquiv]

@[simp]
theorem sumCoordAlgEquiv_last (m : ℕ) :
    sumCoordAlgEquiv K m (MvPolynomial.X (Fin.last m)) =
      ∑ r : Fin (m + 1), MvPolynomial.X r := by
  simp [sumCoordAlgEquiv]

@[simp]
theorem sumCoordAlgEquiv_symm_castSucc (m : ℕ) (i : Fin m) :
    (sumCoordAlgEquiv K m).symm (MvPolynomial.X i.castSucc) = MvPolynomial.X i.castSucc := by
  simp [sumCoordAlgEquiv]

@[simp]
theorem sumCoordAlgEquiv_symm_last (m : ℕ) :
    (sumCoordAlgEquiv K m).symm (MvPolynomial.X (Fin.last m)) =
      MvPolynomial.X (Fin.last m) - ∑ i : Fin m, MvPolynomial.X i.castSucc := by
  simp [sumCoordAlgEquiv]

end SumCoord

section SplitLast

variable (K M : Type*) [CommRing K] [AddCommGroup M] [Module K M]

private def mvPolySplitLastTo (m : ℕ) :
    (MvPolynomial (Fin (m + 1)) K ⊗[K] M) →ₗ[K]
      (MvPolynomial (Fin m) K ⊗[K] PolynomialModule K M) :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun (q : MvPolynomial (Fin (m + 1)) K) (v : M) ↦
      (MvPolynomial.finSuccEquiv' K (Fin.last m) q).sum fun d c ↦
        c ⊗ₜ[K] PolynomialModule.single K d v)
    (fun q₁ q₂ v ↦ by
      rw [map_add,
        Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_tmul])])
    (fun r q v ↦ by
      rw [map_smul, Polynomial.sum_smul_index' _ _ _ (fun _ ↦ by simp)]
      rw [Polynomial.sum_def, Polynomial.sum_def, Finset.smul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by rw [TensorProduct.smul_tmul'])
    (fun q v₁ v₂ ↦ by
      rw [Polynomial.sum_def, Polynomial.sum_def, Polynomial.sum_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ ↦ by rw [PolynomialModule.single_add, tmul_add])
    (fun r q v ↦ by
      rw [Polynomial.sum_def, Polynomial.sum_def, Finset.smul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by rw [PolynomialModule.single_smul, tmul_smul])

private def mvPolySplitLastInv (m : ℕ) :
    (MvPolynomial (Fin m) K ⊗[K] PolynomialModule K M) →ₗ[K]
      (MvPolynomial (Fin (m + 1)) K ⊗[K] M) :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun (c : MvPolynomial (Fin m) K) (P : PolynomialModule K M) ↦
      P.coeff.sum fun d v ↦
        (MvPolynomial.rename Fin.castSucc c *
          (MvPolynomial.X (Fin.last m)) ^ d) ⊗ₜ[K] v)
    (fun c₁ c₂ P ↦ by
      simp only [map_add, add_mul, add_tmul, Finsupp.sum_add])
    (fun r c P ↦ by
      simp only [map_smul, smul_mul_assoc, TensorProduct.smul_tmul', Finsupp.smul_sum])
    (fun c P₁ P₂ ↦ by
      rw [PolynomialModule.coeff_add,
        Finsupp.sum_add_index (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp [tmul_add])])
    (fun r c P ↦ by
      change (r • P.coeff).sum
          (fun d v ↦
            (MvPolynomial.rename Fin.castSucc c * MvPolynomial.X (Fin.last m) ^ d) ⊗ₜ[K] v) =
        r • P.coeff.sum
          (fun d v ↦
            (MvPolynomial.rename Fin.castSucc c * MvPolynomial.X (Fin.last m) ^ d) ⊗ₜ[K] v)
      refine (Finsupp.sum_smul_index' (fun _ ↦ by simp)).trans ?_
      rw [Finsupp.smul_sum]
      congr 1; ext d v
      rw [tmul_smul])

private lemma mvPolySplitLast_left_inv (m : ℕ) (w : MvPolynomial (Fin (m + 1)) K ⊗[K] M) :
    mvPolySplitLastInv K M m (mvPolySplitLastTo K M m w) = w := by
  induction w using TensorProduct.inductionOn with
  | tmul q v =>
    rw [mvPolySplitLastTo, TensorProduct.lift.tmul, LinearMap.mk₂_apply, Polynomial.sum_def,
      map_sum]
    simp only [mvPolySplitLastInv, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      PolynomialModule.coeff_single]
    have hsum : ∑ x ∈ (MvPolynomial.finSuccEquiv' K (Fin.last m) q).support,
        (Finsupp.single x v).sum (fun d v₁ ↦
          (MvPolynomial.rename Fin.castSucc
            ((MvPolynomial.finSuccEquiv' K (Fin.last m) q).coeff x) *
            (MvPolynomial.X (Fin.last m)) ^ d) ⊗ₜ[K] v₁) =
        ∑ x ∈ (MvPolynomial.finSuccEquiv' K (Fin.last m) q).support,
          (MvPolynomial.rename Fin.castSucc
            ((MvPolynomial.finSuccEquiv' K (Fin.last m) q).coeff x) *
            (MvPolynomial.X (Fin.last m)) ^ x) ⊗ₜ[K] v :=
      Finset.sum_congr rfl fun _ _ ↦ Finsupp.sum_single_index (by simp)
    have hq : ∑ d ∈ (MvPolynomial.finSuccEquiv' K (Fin.last m) q).support,
        MvPolynomial.rename Fin.castSucc
            ((MvPolynomial.finSuccEquiv' K (Fin.last m) q).coeff d) *
          (MvPolynomial.X (Fin.last m)) ^ d = q := by
      apply (MvPolynomial.finSuccEquiv' K (Fin.last m)).injective
      rw [map_sum]
      conv_rhs => rw [(MvPolynomial.finSuccEquiv' K (Fin.last m) q).as_sum_support_C_mul_X_pow]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp [← Fin.succAbove_last]
    rw [hsum, ← TensorProduct.sum_tmul, hq]
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma mvPolySplitLast_right_inv (m : ℕ)
    (w : MvPolynomial (Fin m) K ⊗[K] PolynomialModule K M) :
    mvPolySplitLastTo K M m (mvPolySplitLastInv K M m w) = w := by
  induction w using TensorProduct.inductionOn with
  | tmul c P =>
    induction P using PolynomialModule.induction_linear with
    | zero => simp
    | add P₁ P₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
    | single d v =>
      rw [mvPolySplitLastInv, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        PolynomialModule.coeff_single, Finsupp.sum_single_index (by simp),
        mvPolySplitLastTo, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      have hp : MvPolynomial.finSuccEquiv' K (Fin.last m)
          (MvPolynomial.rename Fin.castSucc c * (MvPolynomial.X (Fin.last m)) ^ d) =
          Polynomial.monomial d c := by
        simp [← Fin.succAbove_last, Polynomial.C_mul_X_pow_eq_monomial]
      rw [hp, Polynomial.sum_monomial_index _ _ (by simp)]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Canonical $K$-linear equivalence splitting off the last spectral coordinate $\lambda_m$ from
`MvPolynomial (Fin (m + 1)) K ⊗[K] M` into `MvPolynomial (Fin m) K ⊗[K] PolynomialModule K M`. -/
def mvPolySplitLastEquiv (m : ℕ) :
    (MvPolynomial (Fin (m + 1)) K ⊗[K] M) ≃ₗ[K]
      (MvPolynomial (Fin m) K ⊗[K] PolynomialModule K M) :=
  LinearEquiv.ofLinearMap (mvPolySplitLastTo K M m) (mvPolySplitLastInv K M m)
    (LinearMap.ext (mvPolySplitLast_right_inv K M m))
    (LinearMap.ext (mvPolySplitLast_left_inv K M m))

@[simp]
theorem mvPolySplitLastEquiv_tmul (m : ℕ) (q : MvPolynomial (Fin (m + 1)) K) (v : M) :
    mvPolySplitLastEquiv K M m (q ⊗ₜ[K] v) =
      (MvPolynomial.finSuccEquiv' K (Fin.last m) q).sum fun d c ↦
        c ⊗ₜ[K] PolynomialModule.single K d v := by
  simp [mvPolySplitLastEquiv, mvPolySplitLastTo]

@[simp]
theorem mvPolySplitLastEquiv_symm_tmul (m : ℕ) (c : MvPolynomial (Fin m) K)
    (P : PolynomialModule K M) :
    (mvPolySplitLastEquiv K M m).symm (c ⊗ₜ[K] P) =
      P.coeff.sum fun d v ↦
        (MvPolynomial.rename Fin.castSucc c * (MvPolynomial.X (Fin.last m)) ^ d) ⊗ₜ[K] v := by
  simp [mvPolySplitLastEquiv, mvPolySplitLastInv]

end SplitLast

end SpectralEquivs

section CochainPhi

variable (K A M : Type*) [CommRing K]
  [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]

/-- Spectral embedding `Fin m → MvPolynomial (Fin (m + 1)) K[X]` sending `j ↦ X j.castSucc`. -/
private def phiCoordSubst (m : ℕ) (j : Fin m) : MvPolynomial (Fin (m + 1)) K[X] :=
  MvPolynomial.X j.castSucc

private lemma polySubstAlg_phiCoordSubst_X (m : ℕ) (j : Fin m) :
    polySubstAlg K (phiCoordSubst K m) (MvPolynomial.X j) = MvPolynomial.X j.castSucc := by
  simp [phiCoordSubst]

private lemma polySubstAlg_phiCoordSubst_last (m : ℕ) :
    polySubstAlg K (phiCoordSubst K m) (cochainSpectralCoord K m (Fin.last m)) =
      -MvPolynomial.C Polynomial.X - ∑ j : Fin m, MvPolynomial.X j.castSucc := by
  rw [cochainSpectralCoord_last]
  simp [phiCoordSubst]

/-- Raw evaluation formula for the natural cochain map $\Phi$ (`main.tex:368-369`):
$\Phi(\gamma)_{\lambda_0, \dots, \lambda_m}(a_0, \dots, a_m, a_{m+1}) =
(\gamma_{\lambda_0, \dots, \lambda_{m-1}}(a_0, \dots, a_m))_{\lambda_0 + \dots + \lambda_m}
(a_{m+1})$.
-/
def cochainPhiFun (m : ℕ)
    (γ : LieConformalCochain K (SubAdjacentLie A) (ConformalLinearMap K A M) m)
    (a : Fin (m + 2) → A) : MvPolynomial (Fin (m + 1)) K ⊗[K] M :=
  evalMapAt K M (Fin (m + 1)) (∑ i : Fin (m + 1), MvPolynomial.X i)
    (chomEvalAt K M (a (Fin.last (m + 1))))
    (polySubst K (ConformalLinearMap K A M) (phiCoordSubst K m)
      (γ (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm (a r.castSucc))))

theorem cochainPhiFun_def (m : ℕ)
    (γ : LieConformalCochain K (SubAdjacentLie A) (ConformalLinearMap K A M) m)
    (a : Fin (m + 2) → A) :
    cochainPhiFun K A M m γ a =
      evalMapAt K M (Fin (m + 1)) (∑ i : Fin (m + 1), MvPolynomial.X i)
        (chomEvalAt K M (a (Fin.last (m + 1))))
        (polySubst K (ConformalLinearMap K A M)
          (fun j : Fin m ↦ (MvPolynomial.X j.castSucc : MvPolynomial (Fin (m + 1)) K[X]))
          (γ (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm (a r.castSucc)))) := by
  rfl

private lemma cochainPhiFun_partial_castSucc (m : ℕ)
    (γ : LieConformalCochain K (SubAdjacentLie A) (ConformalLinearMap K A M) m)
    (i : Fin (m + 1)) (a : Fin (m + 2) → A) :
    cochainPhiFun K A M m γ
        (Function.update a i.castSucc ((Polynomial.X : K[X]) • a i.castSucc)) =
      polyEndHom K M (Fin (m + 1)) (-MvPolynomial.X i) (cochainPhiFun K A M m γ a) := by
  have hlast : Function.update a i.castSucc ((Polynomial.X : K[X]) • a i.castSucc)
      (Fin.last (m + 1)) = a (Fin.last (m + 1)) :=
    Function.update_of_ne (Fin.castSucc_lt_last i).ne.symm _ _
  have hinit : (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm
      (Function.update a i.castSucc ((Polynomial.X : K[X]) • a i.castSucc) r.castSucc)) =
      Function.update (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm (a r.castSucc)) i
        ((Polynomial.X : K[X]) • (SubAdjacentLie.equiv K A).symm (a i.castSucc)) := by
    ext r
    by_cases hri : r = i
    · subst hri; simp [Function.update_self]
    · simp [Function.update_of_ne hri, Function.update_of_ne (Fin.castSucc_inj.ne.mpr hri)]
  have hanti : ∀ f : ConformalLinearMap K A M,
      chomEvalAt K M (a (Fin.last (m + 1))) ((Polynomial.X : K[X]) • f) =
        -((Polynomial.X : K[X]) • chomEvalAt K M (a (Fin.last (m + 1))) f) :=
    fun f ↦ f.partial_smul_apply (a (Fin.last (m + 1)))
  dsimp only [cochainPhiFun]
  rw [hlast, hinit, γ.map_partial i, polySubst_polyEndHom,
    evalMapAt_polyEndHom_of_anticonformal K _ _ hanti]
  congr 2
  refine Fin.lastCases ?_ ?_ i
  · rw [map_neg, polySubstAlg_phiCoordSubst_last, Fin.sum_univ_castSucc]
    simp only [map_sub, map_neg, map_sum, substPartial_C_X, substPartial_X]
    abel
  · intro j
    rw [cochainSpectralCoord_castSucc, map_neg, polySubstAlg_phiCoordSubst_X, map_neg,
      substPartial_X]

private lemma cochainPhiFun_partial_last (m : ℕ)
    (γ : LieConformalCochain K (SubAdjacentLie A) (ConformalLinearMap K A M) m)
    (a : Fin (m + 2) → A) :
    cochainPhiFun K A M m γ
        (Function.update a (Fin.last (m + 1))
          ((Polynomial.X : K[X]) • a (Fin.last (m + 1)))) =
      polyEndHom K M (Fin (m + 1))
        (MvPolynomial.C Polynomial.X + ∑ i : Fin (m + 1), MvPolynomial.X i)
        (cochainPhiFun K A M m γ a) := by
  have hinit : (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm
      (Function.update a (Fin.last (m + 1))
        ((Polynomial.X : K[X]) • a (Fin.last (m + 1))) r.castSucc)) =
      fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm (a r.castSucc) := by
    ext r; rw [Function.update_of_ne (Fin.castSucc_lt_last r).ne]
  dsimp only [cochainPhiFun]
  rw [Function.update_self, hinit]
  have hch : chomEvalAt K M ((Polynomial.X : K[X]) • a (Fin.last (m + 1))) =
      (shiftMul K M).comp (chomEvalAt K M (a (Fin.last (m + 1)))) :=
    LinearMap.ext fun f ↦ f.map_partial (a (Fin.last (m + 1)))
  rw [hch]
  refine tensor_linear_eq (K := K)
    (evalMapAt K M (Fin (m + 1)) (∑ i : Fin (m + 1), MvPolynomial.X i)
      ((shiftMul K M).comp (chomEvalAt K M (a (Fin.last (m + 1))))))
    ((polyEndHom K M (Fin (m + 1))
      (MvPolynomial.C Polynomial.X + ∑ i : Fin (m + 1), MvPolynomial.X i)).comp
      (evalMapAt K M (Fin (m + 1)) (∑ i : Fin (m + 1), MvPolynomial.X i)
        (chomEvalAt K M (a (Fin.last (m + 1))))))
    (fun q f ↦ ?_) _
  simp only [evalMapAt_tmul, LinearMap.comp_apply, evalOnePolyAt_shiftMul,
    ← polyEndHom_map_algebraMap K M (Fin (m + 1)) q]
  rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp]

private lemma cochainPhiFun_swap_castSucc (m : ℕ)
    (γ : LieConformalCochain K (SubAdjacentLie A) (ConformalLinearMap K A M) m)
    (i j : Fin (m + 1)) (hij : i ≠ j) (a : Fin (m + 2) → A) :
    cochainPhiFun K A M m γ (a ∘ Equiv.swap i.castSucc j.castSucc) =
      -polySubst K M (cochainPermSubst K (m + 1) (Equiv.swap i.castSucc j.castSucc))
        (cochainPhiFun K A M m γ a) := by
  have hlast : (a ∘ Equiv.swap i.castSucc j.castSucc) (Fin.last (m + 1)) =
      a (Fin.last (m + 1)) := by
    simp [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last i).ne.symm
      (Fin.castSucc_lt_last j).ne.symm]
  have hinit : (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm
      ((a ∘ Equiv.swap i.castSucc j.castSucc) r.castSucc)) =
      (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm (a r.castSucc)) ∘
        Equiv.swap i j := by
    ext r
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all [Fin.castSucc_inj]
  have hanti : ∀ f : ConformalLinearMap K A M,
      chomEvalAt K M (a (Fin.last (m + 1))) ((Polynomial.X : K[X]) • f) =
        -((Polynomial.X : K[X]) • chomEvalAt K M (a (Fin.last (m + 1))) f) :=
    fun f ↦ f.partial_smul_apply (a (Fin.last (m + 1)))
  dsimp only [cochainPhiFun]
  rw [hlast, hinit, γ.map_swap i j hij, map_neg, map_neg, polySubst_comp]
  congr 1
  generalize γ (fun r : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm (a r.castSucc)) = w
  induction w using TensorProduct.inductionOn with
  | tmul q f =>
    rw [polySubst_tmul, polySubst_tmul,
      evalMapAt_polyEndHom_of_anticonformal K _ _ hanti,
      evalMapAt_polyEndHom_of_anticonformal K _ _ hanti,
      evalMapAt_one_tmul, polySubst_polyEndHom, polySubst_evalOnePolyAt]
    congr 2
    · induction q using MvPolynomial.induction_on with
      | C c => simp [Polynomial.C_eq_algebraMap]
      | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | mul_X q k hq =>
        simp only [map_mul, MvPolynomial.aeval_X, hq]
        congr 1
        have hrhs : phiCoordSubst K m k = MvPolynomial.X k.castSucc := rfl
        rw [hrhs, substPartial_X, polySubstAlg_X, cochainPermSubst_apply, cochainPermSubst_apply]
        have hsw : Equiv.swap i.castSucc j.castSucc k.castSucc.castSucc =
            (Equiv.swap i j k.castSucc).castSucc := by
          simp only [Equiv.swap_apply_def]
          split_ifs <;> simp_all [Fin.castSucc_inj]
        rw [hsw]
        refine Fin.lastCases ?_ ?_ (Equiv.swap i j k.castSucc)
        · rw [polySubstAlg_phiCoordSubst_last, cochainSpectralCoord_castSucc]
          simp only [map_sub, map_neg, map_sum, substPartial_C_X, substPartial_X,
            Fin.sum_univ_castSucc]
          abel
        · intro u
          rw [cochainSpectralCoord_castSucc, polySubstAlg_phiCoordSubst_X, substPartial_X,
            cochainSpectralCoord_castSucc]
    · congr 1
      simp only [map_sum, polySubstAlg_X, cochainPermSubst_apply]
      have h1 := Equiv.sum_comp (Equiv.swap i.castSucc j.castSucc)
        (cochainSpectralCoord K (m + 1))
      conv_lhs at h1 => rw [Fin.sum_univ_castSucc]
      conv_rhs at h1 => rw [Fin.sum_univ_castSucc]
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last i).ne.symm
        (Fin.castSucc_lt_last j).ne.symm] at h1
      simpa [cochainSpectralCoord_castSucc] using (add_right_cancel h1).symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The natural $K$-linear map $\Phi_m : C^{m+1}_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M)) \to
C^{m+2}(A, M)$ (`main.tex:363-370`). -/
def cochainPhi (m : ℕ) :
    LieConformalCochain K (SubAdjacentLie A) (ConformalLinearMap K A M) m →ₗ[K]
      LeftSymmCochain K A M (m + 1) where
  toFun γ :=
    { toMultilinearMap :=
        { toFun := cochainPhiFun K A M m γ
          map_update_add' := fun a r x y ↦ by
            refine Fin.lastCases ?_ ?_ r
            · have hinit : (fun k : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm
                  (Function.update a (Fin.last (m + 1)) (x + y) k.castSucc)) =
                  fun k : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm (a k.castSucc) := by
                ext k; rw [Function.update_of_ne (Fin.castSucc_lt_last k).ne]
              have hinitx : (fun k : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm
                  (Function.update a (Fin.last (m + 1)) x k.castSucc)) =
                  fun k : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm (a k.castSucc) := by
                ext k; rw [Function.update_of_ne (Fin.castSucc_lt_last k).ne]
              have hinity : (fun k : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm
                  (Function.update a (Fin.last (m + 1)) y k.castSucc)) =
                  fun k : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm (a k.castSucc) := by
                ext k; rw [Function.update_of_ne (Fin.castSucc_lt_last k).ne]
              have hch : chomEvalAt K M (x + y) = chomEvalAt K M x + chomEvalAt K M y :=
                LinearMap.ext fun f ↦ f.map_add x y
              simp only [cochainPhiFun, Function.update_self, hinit, hinitx, hinity, hch,
                evalMapAt_add_left]
            · intro i
              have hlast : ∀ z, Function.update a i.castSucc z (Fin.last (m + 1)) =
                  a (Fin.last (m + 1)) := fun z ↦
                Function.update_of_ne (Fin.castSucc_lt_last i).ne.symm _ _
              have hinit : ∀ z, (fun k : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm
                  (Function.update a i.castSucc z k.castSucc)) =
                  Function.update
                    (fun k : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm (a k.castSucc))
                    i ((SubAdjacentLie.equiv K A).symm z) := fun z ↦ by
                ext k
                by_cases hki : k = i
                · subst hki; simp
                · simp [hki, Fin.castSucc_inj.ne.mpr hki]
              simp only [cochainPhiFun, hlast, hinit, map_add, γ.map_update_add]
          map_update_smul' := fun a r c x ↦ by
            refine Fin.lastCases ?_ ?_ r
            · have hinit : ∀ z, (fun k : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm
                  (Function.update a (Fin.last (m + 1)) z k.castSucc)) =
                  fun k : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm (a k.castSucc) := fun z ↦ by
                ext k; rw [Function.update_of_ne (Fin.castSucc_lt_last k).ne]
              have hch : chomEvalAt K M (c • x) = c • chomEvalAt K M x :=
                LinearMap.ext fun f ↦ f.map_smul c x
              simp only [cochainPhiFun, Function.update_self, hinit, hch, evalMapAt_smul_left,
                RingHom.id_apply]
            · intro i
              have hlast : ∀ z, Function.update a i.castSucc z (Fin.last (m + 1)) =
                  a (Fin.last (m + 1)) := fun z ↦
                Function.update_of_ne (Fin.castSucc_lt_last i).ne.symm _ _
              have hinit : ∀ z, (fun k : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm
                  (Function.update a i.castSucc z k.castSucc)) =
                  Function.update
                    (fun k : Fin (m + 1) ↦ (SubAdjacentLie.equiv K A).symm (a k.castSucc))
                    i ((SubAdjacentLie.equiv K A).symm z) := fun z ↦ by
                ext k
                by_cases hki : k = i
                · subst hki; simp
                · simp [hki, Fin.castSucc_inj.ne.mpr hki]
              have hsmul : (SubAdjacentLie.equiv K A).symm (c • x) =
                  c • (SubAdjacentLie.equiv K A).symm x := rfl
              simp only [cochainPhiFun, hlast, hinit, hsmul, γ.map_update_smul, map_smul,
                RingHom.id_apply] }
      map_partial_castSucc' := fun i a ↦ cochainPhiFun_partial_castSucc K A M m γ i a
      map_partial_last' := fun a ↦ cochainPhiFun_partial_last K A M m γ a
      map_swap_castSucc' := fun i j hij a ↦
        cochainPhiFun_swap_castSucc K A M m γ i j hij a }
  map_add' γ₁ γ₂ := LeftSymmCochain.ext fun a ↦ by
    simp [cochainPhiFun, LieConformalCochain.add_apply, map_add]
  map_smul' c γ := LeftSymmCochain.ext fun a ↦ by
    simp [cochainPhiFun, LieConformalCochain.smul_apply, map_smul]

@[simp]
theorem cochainPhi_apply (m : ℕ)
    (γ : LieConformalCochain K (SubAdjacentLie A) (ConformalLinearMap K A M) m)
    (a : Fin (m + 2) → A) :
    cochainPhi K A M m γ a = cochainPhiFun K A M m γ a := by
  rfl

end CochainPhi

end Papers.arxiv_2210_00466
