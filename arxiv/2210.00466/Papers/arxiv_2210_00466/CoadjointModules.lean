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

public import Papers.arxiv_2210_00466.ConformalModules

/-!
# Adjoint, Coadjoint, and Semidirect Product Conformal Modules

This module formalizes Propositions 3.9 and 3.10 from Section 3.1 of Zhao and Hou (*The cohomology
of left-symmetric conformal algebra and its applications*, `arXiv:2210.00466`), under standard
Lean axioms:

1. **Adjoint and coadjoint modules** (Proposition 3.9):
   `LeftSymmetricConformalAlgebra.adjointModule`, `coadjointLeftMap`, `coadjointRightMap`,
   `coadjointModule` $(A^{*c}, L^*_A - R^*_A, -R^*_A)$, and `coadjointLeftModule`
   $(A^{*c}, L^*_A, 0)$.
2. **Semidirect product** (Proposition 3.10): `semidirectLprod`, `semidirectLeftSymmAlg`, and
   `semidirectLeftSymmAlg_iff` for $A \ltimes_{l, r} M$.

## Main declarations

- `Papers.«arxiv-2210.00466».LeftSymmetricConformalAlgebra.adjointModule`,
  `Papers.«arxiv-2210.00466».coadjointLeftMap`, `Papers.«arxiv-2210.00466».coadjointRightMap`,
  `Papers.«arxiv-2210.00466».coadjointModule`, `Papers.«arxiv-2210.00466».coadjointLeftModule`
- `Papers.«arxiv-2210.00466».semidirectLprod`, `Papers.«arxiv-2210.00466».semidirectLeftSymmAlg`,
  `Papers.«arxiv-2210.00466».semidirectLeftSymmAlg_iff`
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section AdjointAndCoadjoint

variable (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A] [Module K[X] A]
  [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A]

/-- Adjoint left multiplication map $L_A : A \to \mathrm{Cend}(A)$, $L_A(a)_\lambda b = a_\lambda b$
(`main.tex:303`). -/
def LeftSymmetricConformalAlgebra.adjointLeftMap : A →ₗ[K[X]] Cend K A :=
  partialLinearOfX
    { toFun := fun a ↦
        { toLinearMap := LeftSymmetricConformalAlgebra.lprod a
          map_partial' := LeftSymmetricConformalAlgebra.lprod_partial_right a }
      map_add' := fun _ _ ↦ ConformalLinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ ConformalLinearMap.ext fun _ ↦ by simp }
    (fun _ ↦ ConformalLinearMap.ext fun _ ↦ by
      simp [LeftSymmetricConformalAlgebra.lprod_partial_left])

/-- Adjoint right multiplication map $R_A : A \to \mathrm{Cend}(A)$,
$R_A(a)_\lambda b = b_{-\partial-\lambda} a$ (`main.tex:303`). -/
def LeftSymmetricConformalAlgebra.adjointRightMap : A →ₗ[K[X]] Cend K A :=
  partialLinearOfX
    { toFun := fun a ↦
        { toLinearMap :=
            (substNegShift K A).comp ((LeftSymmetricConformalAlgebra.lprod (K := K)).flip a)
          map_partial' := fun _ ↦ by
            simp only [LinearMap.comp_apply, LinearMap.flip_apply,
              LeftSymmetricConformalAlgebra.lprod_partial_left, map_neg, substNegShift_X_smul,
              neg_neg] }
      map_add' := fun a₁ a₂ ↦ ConformalLinearMap.ext fun b ↦ by
        change substNegShift K A (LeftSymmetricConformalAlgebra.lprod b (a₁ + a₂)) =
          substNegShift K A (LeftSymmetricConformalAlgebra.lprod b a₁) +
            substNegShift K A (LeftSymmetricConformalAlgebra.lprod b a₂)
        simp only [map_add]
      map_smul' := fun r a ↦ ConformalLinearMap.ext fun b ↦ by
        change substNegShift K A (LeftSymmetricConformalAlgebra.lprod b (r • a)) =
          r • substNegShift K A (LeftSymmetricConformalAlgebra.lprod b a)
        simp only [map_smul] }
    (fun a ↦ ConformalLinearMap.ext fun b ↦ by
      rw [ConformalLinearMap.partial_smul_apply]
      change substNegShift K A
          (LeftSymmetricConformalAlgebra.lprod b ((Polynomial.X : K[X]) • a)) =
        -((Polynomial.X : K[X]) •
          substNegShift K A (LeftSymmetricConformalAlgebra.lprod b a))
      simp only [LeftSymmetricConformalAlgebra.lprod_partial_right, substNegShift_shiftMul])

/-- Every left-symmetric conformal algebra $A$ is a conformal module over itself via the adjoint
module $(A, L_A, R_A)$ (`main.tex:303`). -/
instance LeftSymmetricConformalAlgebra.adjointModule : LeftSymmetricConformalModule K A A where
  lsmul := LeftSymmetricConformalAlgebra.lprod
  rsmul := LeftSymmetricConformalAlgebra.lprod
  lsmul_partial_left := LeftSymmetricConformalAlgebra.lprod_partial_left
  lsmul_partial_right := LeftSymmetricConformalAlgebra.lprod_partial_right
  lsmul_assoc_symm := LeftSymmetricConformalAlgebra.lprod_assoc_symm
  rsmul_partial_left := LeftSymmetricConformalAlgebra.lprod_partial_left
  rsmul_partial_right := LeftSymmetricConformalAlgebra.lprod_partial_right
  mixed_assoc_symm a b v := LeftSymmetricConformalAlgebra.lprod_assoc_symm a v b

private def coadjointDualSpec (F : A →ₗ[K] A →ₗ[K] PolynomialModule K A)
    (a : A) (f : ConformalDual K A) :
    A →ₗ[K] (MvPolynomial (Fin 2) K ⊗[K] TrivialPartial K) where
  toFun b := -evalMapAt K (TrivialPartial K) (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0)
    f.toLinearMap (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (F a b))
  map_add' _ _ := by simp only [map_add, neg_add]
  map_smul' _ _ := by simp only [RingHom.id_apply, map_smul, smul_neg]

private def coadjointDualMapOf (F : A →ₗ[K] A →ₗ[K] PolynomialModule K A)
    (hFa_X : ∀ a b, F ((Polynomial.X : K[X]) • a) b = -((Polynomial.X : K[X]) • F a b))
    (hFb_X : ∀ a b, F a ((Polynomial.X : K[X]) • b) = shiftMul K A (F a b))
    [Module.Finite K[X] A] : A →ₗ[K[X]] Cend K (ConformalDual K A) :=
  ofMvTwoConformalAction K (coadjointDualSpec K A F)
    (fun a f b ↦ by
      dsimp only [coadjointDualSpec, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hFb_X, evalOnePolyAt_shiftMul,
        evalMapAt_polyEndHom_of_conformal K _ _ f.map_partial, map_neg]
      congr 2; simp only [map_add, map_sub, substPartial_C_X, substPartial_X]; abel)
    (fun a f₁ f₂ b ↦ by
      dsimp only [coadjointDualSpec, LinearMap.coe_mk, AddHom.coe_mk]
      have hf : (f₁ + f₂).toLinearMap = f₁.toLinearMap + f₂.toLinearMap :=
        LinearMap.ext fun _ ↦ rfl
      rw [hf, evalMapAt_add_left]; abel)
    (fun a r f b ↦ by
      dsimp only [coadjointDualSpec, LinearMap.coe_mk, AddHom.coe_mk]
      have hf : (r • f).toLinearMap = r • f.toLinearMap := LinearMap.ext fun _ ↦ rfl
      rw [hf, evalMapAt_smul_left, smul_neg])
    (fun a f b ↦ by
      dsimp only [coadjointDualSpec, LinearMap.coe_mk, AddHom.coe_mk]
      have hf : ((Polynomial.X : K[X]) • f).toLinearMap =
          -(lambdaMul K (TrivialPartial K)).comp f.toLinearMap :=
        LinearMap.ext fun u ↦ f.partial_smul_apply u
      have hlam :
          evalMapAt K (TrivialPartial K) (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0)
              ((lambdaMul K (TrivialPartial K)).comp f.toLinearMap)
              (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (F a b)) =
            polyEndHom K (TrivialPartial K) (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0)
              (evalMapAt K (TrivialPartial K) (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0)
                f.toLinearMap (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (F a b))) := by
        refine tensor_linear_eq (K := K)
          (evalMapAt K (TrivialPartial K) (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0)
            ((lambdaMul K (TrivialPartial K)).comp f.toLinearMap))
          ((polyEndHom K (TrivialPartial K) (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0)).comp
            (evalMapAt K (TrivialPartial K) (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0)
              f.toLinearMap)) (fun q u ↦ ?_) _
        simp only [evalMapAt_tmul, LinearMap.comp_apply, lambdaMul_apply, evalOnePolyAt_X_smul]
        rw [← polyEndHom_map_algebraMap K (TrivialPartial K) (Fin 2) q,
          ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp,
          polyEndHom_map_algebraMap]
      rw [hf, evalMapAt_neg_left, hlam, neg_neg, map_neg, ← LinearMap.neg_apply, ← map_neg]
      congr 2; ring)
    (fun a₁ a₂ f b ↦ by
      dsimp only [coadjointDualSpec, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [map_add, LinearMap.add_apply]; abel)
    (fun r a f b ↦ by
      dsimp only [coadjointDualSpec, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [map_smul, LinearMap.smul_apply, smul_neg])
    (fun a f b ↦ by
      dsimp only [coadjointDualSpec, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hFa_X, map_neg, evalOnePolyAt_X_smul, map_neg,
        evalMapAt_polyEndHom_of_conformal K _ _ f.map_partial]
      simp only [substPartial_X, map_neg, LinearMap.neg_apply, neg_neg])

omit [LeftSymmetricConformalAlgebra K A] in
private lemma coadjointDualMapOf_eval (F : A →ₗ[K] A →ₗ[K] PolynomialModule K A)
    (hFa_X : ∀ a b, F ((Polynomial.X : K[X]) • a) b = -((Polynomial.X : K[X]) • F a b))
    (hFb_X : ∀ a b, F a ((Polynomial.X : K[X]) • b) = shiftMul K A (F a b))
    [Module.Finite K[X] A] {σ : Type*} (p q : MvPolynomial σ K[X])
    (hq : ∀ ξ : MvPolynomial σ K[X], substPartial K ξ q = q)
    (a : A) (f : ConformalDual K A) (b : A) :
    evalMapAt K (TrivialPartial K) σ p (chomEvalAt K (TrivialPartial K) b)
        (evalOnePolyAt K (ConformalDual K A) σ q
          (coadjointDualMapOf K A F hFa_X hFb_X a f)) =
      -evalMapAt K (TrivialPartial K) σ (p - q) f.toLinearMap
        (evalOnePolyAt K A σ q (F a b)) := by
  rw [coadjointDualMapOf, evalMapAt_ofMvTwoConformalAction]
  · dsimp only [coadjointDualSpec, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_neg, polySubst_evalMapAt_evalOnePolyAt_conformal_eq K _
      (MvPolynomial.X 1 - MvPolynomial.X 0) (MvPolynomial.X 0) (p - q) q f.toLinearMap
      f.map_partial (by simp) (by simp [hq])]
  · exact hq (-p)

/-- Dual map $L^*_A : A \to \mathrm{Cend}(A^{*c})$ defined by
$(L^*_A(a)_\lambda f)_{\lambda+\mu} b = -f_\mu(a_\lambda b)$ (Proposition 3.9). -/
def coadjointLeftMap [Module.Finite K[X] A] : A →ₗ[K[X]] Cend K (ConformalDual K A) :=
  coadjointDualMapOf K A LeftSymmetricConformalAlgebra.lprod
    LeftSymmetricConformalAlgebra.lprod_partial_left
    LeftSymmetricConformalAlgebra.lprod_partial_right

/-- Evaluation formula $(L^*_A(a)_\lambda f)_{\lambda+\mu} b = -f_\mu(a_\lambda b)$
(Proposition 3.9). -/
theorem coadjointLeftMap_eval [Module.Finite K[X] A] {σ : Type*}
    (p q : MvPolynomial σ K[X])
    (hq : ∀ ξ : MvPolynomial σ K[X], substPartial K ξ q = q)
    (a : A) (f : ConformalDual K A) (b : A) :
    evalMapAt K (TrivialPartial K) σ p (chomEvalAt K (TrivialPartial K) b)
        (evalOnePolyAt K (ConformalDual K A) σ q (coadjointLeftMap K A a f)) =
      -evalMapAt K (TrivialPartial K) σ (p - q) f.toLinearMap
        (evalOnePolyAt K A σ q (LeftSymmetricConformalAlgebra.lprod a b)) :=
  coadjointDualMapOf_eval K A _ _ _ p q hq a f b

private def flippedNegShiftLprod : A →ₗ[K] A →ₗ[K] PolynomialModule K A where
  toFun a := (substNegShift K A).comp ((LeftSymmetricConformalAlgebra.lprod (K := K)).flip a)
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp

/-- Dual map $R^*_A : A \to \mathrm{Cend}(A^{*c})$ defined by
$(R^*_A(a)_\lambda f)_{\lambda+\mu} b = -f_\mu(b_{-\partial-\lambda} a)$ (Proposition 3.9). -/
def coadjointRightMap [Module.Finite K[X] A] : A →ₗ[K[X]] Cend K (ConformalDual K A) :=
  coadjointDualMapOf K A (flippedNegShiftLprod K A)
    (fun _ _ ↦ by
      simp only [flippedNegShiftLprod, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        LinearMap.flip_apply, LeftSymmetricConformalAlgebra.lprod_partial_right,
        substNegShift_shiftMul])
    (fun _ _ ↦ by
      simp only [flippedNegShiftLprod, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        LinearMap.flip_apply, LeftSymmetricConformalAlgebra.lprod_partial_left, map_neg,
        substNegShift_X_smul, neg_neg])

/-- Evaluation formula $(R^*_A(a)_\lambda f)_{\lambda+\mu} b = -f_\mu(b_{-\partial-\lambda} a)$
(Proposition 3.9). -/
theorem coadjointRightMap_eval [Module.Finite K[X] A] {σ : Type*}
    (p q : MvPolynomial σ K[X])
    (hq : ∀ ξ : MvPolynomial σ K[X], substPartial K ξ q = q)
    (a : A) (f : ConformalDual K A) (b : A) :
    evalMapAt K (TrivialPartial K) σ p (chomEvalAt K (TrivialPartial K) b)
        (evalOnePolyAt K (ConformalDual K A) σ q (coadjointRightMap K A a f)) =
      -evalMapAt K (TrivialPartial K) σ (p - q) f.toLinearMap
        (evalOnePolyAt K A σ q
          (substNegShift K A (LeftSymmetricConformalAlgebra.lprod b a))) :=
  coadjointDualMapOf_eval K A _ _ _ p q hq a f b

private lemma coadj_subAdjBracket_expand {σ : Type*}
    (p : MvPolynomial σ K[X]) (x : A)
    (P Q : PolynomialModule K A) (q : MvPolynomial σ K[X]) :
    evalMapAt K A σ p (SubAdjacentLie.subAdjBracket K A x)
        (evalOnePolyAt K A σ q (P - substNegShift K A Q)) =
      evalMapAt K A σ p (LeftSymmetricConformalAlgebra.lprod x)
          (evalOnePolyAt K A σ q P) -
        evalMapAt K A σ p (LeftSymmetricConformalAlgebra.lprod x)
          (evalOnePolyAt K A σ (-MvPolynomial.C Polynomial.X - q) Q) -
        evalMapAt K A σ (-MvPolynomial.C Polynomial.X - p)
          ((LeftSymmetricConformalAlgebra.lprod (K := K)).flip x)
          (evalOnePolyAt K A σ q P) +
        evalMapAt K A σ (-MvPolynomial.C Polynomial.X - p)
          ((LeftSymmetricConformalAlgebra.lprod (K := K)).flip x)
          (evalOnePolyAt K A σ (-MvPolynomial.C Polynomial.X - q) Q) := by
  have hsub : SubAdjacentLie.subAdjBracket K A x =
      LeftSymmetricConformalAlgebra.lprod x -
        (substNegShift K A).comp ((LeftSymmetricConformalAlgebra.lprod (K := K)).flip x) := by
    ext y k; simp
  rw [hsub, evalMapAt_sub_left, evalMapAt_substNegShift]
  simp only [map_sub, evalOnePolyAt_substNegShift]; abel

private lemma coadj_subAdjBracket_flip_expand {σ : Type*}
    (p : MvPolynomial σ K[X]) (z : A)
    (P Q : PolynomialModule K A) (q : MvPolynomial σ K[X]) :
    evalMapAt K A σ p ((SubAdjacentLie.subAdjBracket K A).flip z)
        (evalOnePolyAt K A σ q (P - substNegShift K A Q)) =
      evalMapAt K A σ p ((LeftSymmetricConformalAlgebra.lprod (K := K)).flip z)
          (evalOnePolyAt K A σ q P) -
        evalMapAt K A σ p ((LeftSymmetricConformalAlgebra.lprod (K := K)).flip z)
          (evalOnePolyAt K A σ (-MvPolynomial.C Polynomial.X - q) Q) -
        evalMapAt K A σ (-MvPolynomial.C Polynomial.X - p)
          (LeftSymmetricConformalAlgebra.lprod z) (evalOnePolyAt K A σ q P) +
        evalMapAt K A σ (-MvPolynomial.C Polynomial.X - p)
          (LeftSymmetricConformalAlgebra.lprod z)
          (evalOnePolyAt K A σ (-MvPolynomial.C Polynomial.X - q) Q) := by
  have hsub : (SubAdjacentLie.subAdjBracket K A).flip z =
      (LeftSymmetricConformalAlgebra.lprod (K := K)).flip z -
        (substNegShift K A).comp (LeftSymmetricConformalAlgebra.lprod z) := by
    ext y k; simp
  rw [hsub, evalMapAt_sub_left, evalMapAt_substNegShift]
  simp only [map_sub, evalOnePolyAt_substNegShift]; abel

private lemma embedTwoToThree_evalMapAt_evalOnePolyAt {N P : Type*}
    [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
    [AddCommGroup P] [Module K P] [Module K[X] P] [IsScalarTower K K[X] P]
    (p q : MvPolynomial (Fin 2) K[X]) (F : P →ₗ[K] PolynomialModule K N)
    (u : PolynomialModule K P) :
    embedTwoToThree K (evalMapAt K N (Fin 2) p F (evalOnePolyAt K P (Fin 2) q u)) =
      evalMapAt K N (Fin 3)
          (polySubstAlg K (fun i : Fin 2 ↦ MvPolynomial.X i.castSucc) p) F
        (evalOnePolyAt K P (Fin 3)
          (polySubstAlg K (fun i : Fin 2 ↦ MvPolynomial.X i.castSucc) q) u) := by
  have heq : embedTwoToThree K (evalMapAt K N (Fin 2) p F (evalOnePolyAt K P (Fin 2) q u)) =
      polySubst K N (fun i : Fin 2 ↦
        MvPolynomial.map (algebraMap K K[X]) (MvPolynomial.X i.castSucc))
        (evalMapAt K N (Fin 2) p F (evalOnePolyAt K P (Fin 2) q u)) := by
    rw [embedTwoToThree_def]; simp
  rw [heq, polySubst_evalMapAt, polySubst_evalOnePolyAt]; simp

omit [LeftSymmetricConformalAlgebra K A] in
private lemma evalMapAt_chomEvalAt_evalOnePolyAt_substPartial {σ : Type*}
    (p q : MvPolynomial σ K[X])
    (hp : ∀ ξ : MvPolynomial σ K[X], substPartial K ξ p = p)
    (b : A) (P : PolynomialModule K (ConformalDual K A)) :
    evalMapAt K (TrivialPartial K) σ p (chomEvalAt K (TrivialPartial K) b)
        (evalOnePolyAt K (ConformalDual K A) σ q P) =
      evalMapAt K (TrivialPartial K) σ p (chomEvalAt K (TrivialPartial K) b)
        (evalOnePolyAt K (ConformalDual K A) σ (substPartial K (-p) q) P) := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add g₁ g₂ hg₁ hg₂ => simp only [map_add, hg₁, hg₂]
  | single k g =>
    rw [evalMapAt_evalOnePolyAt_single_of_anticonformal K p q _ (fun h ↦ h.partial_smul_apply b),
      evalMapAt_evalOnePolyAt_single_of_anticonformal K p (substPartial K (-p) q) _
        (fun h ↦ h.partial_smul_apply b)]
    congr 3
    refine eq_comm.mp ?_
    induction q using MvPolynomial.induction_on with
    | C f =>
      simp only [substPartial_C]
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | monomial d c =>
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap, map_mul,
          AlgHom.commutes, map_pow, Polynomial.aeval_X, map_neg, hp (-p)]
    | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | mul_X q s h => rw [map_mul, map_mul, substPartial_X, substPartial_X, h]

private def coadjPairEval (p_rem : MvPolynomial (Fin 3) K[X])
    (W : MvPolynomial (Fin 3) K ⊗[K] A)
    (V : MvPolynomial (Fin 3) K ⊗[K] ConformalDual K A) :
    MvPolynomial (Fin 3) K ⊗[K] TrivialPartial K :=
  (TensorProduct.lift <| LinearMap.mk₂ K
    (fun (r₁ : MvPolynomial (Fin 3) K) (u : A) ↦
      r₁ • evalMapAt K (TrivialPartial K) (Fin 3) p_rem
        (chomEvalAt K (TrivialPartial K) u) V)
    (fun _ _ _ ↦ by rw [add_smul])
    (fun s r₁ u ↦ by rw [Algebra.smul_def, mul_smul, IsScalarTower.algebraMap_smul])
    (fun r₁ u₁ u₂ ↦ by
      have h : chomEvalAt K (TrivialPartial K) (u₁ + u₂) =
          chomEvalAt K (TrivialPartial K) u₁ + chomEvalAt K (TrivialPartial K) u₂ :=
        LinearMap.ext fun _ ↦ by simp
      rw [h, evalMapAt_add_left, smul_add])
    (fun s r₁ u ↦ by
      have h : chomEvalAt K (TrivialPartial K) (s • u) =
          s • chomEvalAt K (TrivialPartial K) u := LinearMap.ext fun _ ↦ by simp
      rw [h, evalMapAt_smul_left, smul_comm])) W

omit [LeftSymmetricConformalAlgebra K A] in
private lemma coadjPairEval_tmul (p_rem : MvPolynomial (Fin 3) K[X])
    (r₁ : MvPolynomial (Fin 3) K) (u : A)
    (V : MvPolynomial (Fin 3) K ⊗[K] ConformalDual K A) :
    coadjPairEval K A p_rem (r₁ ⊗ₜ[K] u) V =
      r₁ • evalMapAt K (TrivialPartial K) (Fin 3) p_rem
        (chomEvalAt K (TrivialPartial K) u) V := rfl

omit [LeftSymmetricConformalAlgebra K A] in
private lemma coadjPairEval_add_left (p_rem : MvPolynomial (Fin 3) K[X])
    (W₁ W₂ : MvPolynomial (Fin 3) K ⊗[K] A)
    (V : MvPolynomial (Fin 3) K ⊗[K] ConformalDual K A) :
    coadjPairEval K A p_rem (W₁ + W₂) V =
      coadjPairEval K A p_rem W₁ V + coadjPairEval K A p_rem W₂ V :=
  map_add _ W₁ W₂

omit [LeftSymmetricConformalAlgebra K A] in
private lemma coadjPairEval_add_right (p_rem : MvPolynomial (Fin 3) K[X])
    (W : MvPolynomial (Fin 3) K ⊗[K] A)
    (V₁ V₂ : MvPolynomial (Fin 3) K ⊗[K] ConformalDual K A) :
    coadjPairEval K A p_rem W (V₁ + V₂) =
      coadjPairEval K A p_rem W V₁ + coadjPairEval K A p_rem W V₂ := by
  induction W using TensorProduct.inductionOn with
  | tmul r₁ u => simp only [coadjPairEval_tmul, map_add, smul_add]
  | add w₁ w₂ hw₁ hw₂ => simp only [coadjPairEval_add_left, hw₁, hw₂]; abel

omit [LeftSymmetricConformalAlgebra K A] in
private lemma evalMapAt_mvSmul {σ M₁ N₁ : Type*}
    [AddCommGroup M₁] [Module K M₁] [Module K[X] M₁] [IsScalarTower K K[X] M₁]
    [AddCommGroup N₁] [Module K N₁]
    (p : MvPolynomial σ K[X]) (F : N₁ →ₗ[K] PolynomialModule K M₁)
    (r : MvPolynomial σ K) (w : MvPolynomial σ K ⊗[K] N₁) :
    evalMapAt K M₁ σ p F (r • w) = r • evalMapAt K M₁ σ p F w := by
  induction w using TensorProduct.inductionOn with
  | tmul q n => simp only [TensorProduct.smul_tmul', smul_eq_mul, evalMapAt_tmul, mul_smul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

omit [LeftSymmetricConformalAlgebra K A] in
private lemma coadjPairEval_tmul_right (p_rem : MvPolynomial (Fin 3) K[X])
    (W : MvPolynomial (Fin 3) K ⊗[K] A) (r₂ : MvPolynomial (Fin 3) K) (g : ConformalDual K A) :
    coadjPairEval K A p_rem W (r₂ ⊗ₜ[K] g) =
      r₂ • evalMapAt K (TrivialPartial K) (Fin 3) p_rem g.toLinearMap W := by
  induction W using TensorProduct.inductionOn with
  | tmul r₁ u =>
    simp only [coadjPairEval_tmul, evalMapAt_tmul, chomEvalAt_apply]
    rw [smul_comm r₂ r₁]; rfl
  | add w₁ w₂ hw₁ hw₂ => simp only [coadjPairEval_add_left, map_add, smul_add, hw₁, hw₂]

omit [LeftSymmetricConformalAlgebra K A] in
private lemma coadj_step1 (a c : A) (p_outer p p_rem : MvPolynomial (Fin 3) K[X])
    (M₁ : A →ₗ[K[X]] Cend K (ConformalDual K A))
    (W : MvPolynomial (Fin 3) K ⊗[K] A)
    (V : MvPolynomial (Fin 3) K ⊗[K] ConformalDual K A)
    (hg : ∀ (g : ConformalDual K A),
      evalMapAt K (TrivialPartial K) (Fin 3) p_outer (chomEvalAt K (TrivialPartial K) c)
          (evalOnePolyAt K (ConformalDual K A) (Fin 3) p (M₁ a g)) =
        -evalMapAt K (TrivialPartial K) (Fin 3) p_rem g.toLinearMap W) :
    evalMapAt K (TrivialPartial K) (Fin 3) p_outer (chomEvalAt K (TrivialPartial K) c)
        (evalMapAt K (ConformalDual K A) (Fin 3) p (lsmulOfMaps M₁ a) V) =
      -coadjPairEval K A p_rem W V := by
  induction V using TensorProduct.inductionOn with
  | tmul r₂ g =>
    rw [evalMapAt_tmul, evalMapAt_mvSmul, lsmulOfMaps_apply, hg g, smul_neg,
      coadjPairEval_tmul_right]
  | add v₁ v₂ hv₁ hv₂ => simp only [map_add, hv₁, hv₂, coadjPairEval_add_right, neg_add]

private lemma coadj_step2_L [Module.Finite K[X] A] (b : A) (f : ConformalDual K A)
    (p_rem q : MvPolynomial (Fin 3) K[X])
    (hq : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ q = q)
    (W : MvPolynomial (Fin 3) K ⊗[K] A) :
    -coadjPairEval K A p_rem W
        (evalOnePolyAt K (ConformalDual K A) (Fin 3) q (coadjointLeftMap K A b f)) =
      evalMapAt K (TrivialPartial K) (Fin 3) (p_rem - q) f.toLinearMap
        (evalMapAt K A (Fin 3) q (LeftSymmetricConformalAlgebra.lprod b) W) := by
  induction W using TensorProduct.inductionOn with
  | tmul r₁ u =>
    simp only [coadjPairEval_tmul, evalMapAt_tmul, coadjointLeftMap_eval K A p_rem q hq b f u,
      smul_neg, neg_neg, evalMapAt_mvSmul]
  | add w₁ w₂ hw₁ hw₂ => simp only [coadjPairEval_add_left, map_add, neg_add, hw₁, hw₂]

private lemma coadj_step2_R [Module.Finite K[X] A] (b : A) (f : ConformalDual K A)
    (p_rem q : MvPolynomial (Fin 3) K[X])
    (hq : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ q = q)
    (W : MvPolynomial (Fin 3) K ⊗[K] A) :
    -coadjPairEval K A p_rem W
        (evalOnePolyAt K (ConformalDual K A) (Fin 3) q (coadjointRightMap K A b f)) =
      evalMapAt K (TrivialPartial K) (Fin 3) (p_rem - q) f.toLinearMap
        (evalMapAt K A (Fin 3) (-MvPolynomial.C Polynomial.X - q)
          ((LeftSymmetricConformalAlgebra.lprod (K := K)).flip b) W) := by
  induction W using TensorProduct.inductionOn with
  | tmul r₁ u =>
    simp only [coadjPairEval_tmul, evalMapAt_tmul, coadjointRightMap_eval K A p_rem q hq b f u,
      evalOnePolyAt_substNegShift, smul_neg, neg_neg, evalMapAt_mvSmul]
    rfl
  | add w₁ w₂ hw₁ hw₂ => simp only [coadjPairEval_add_left, map_add, neg_add, hw₁, hw₂]

private lemma coadj_flip_L [Module.Finite K[X] A] (f : ConformalDual K A) (c : A)
    (q : MvPolynomial (Fin 3) K[X])
    (hq : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ q = q)
    (P : PolynomialModule K A) :
    let x0 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 1
    let x2 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 2
    evalMapAt K (TrivialPartial K) (Fin 3) (x0 + x1 + x2) (chomEvalAt K (TrivialPartial K) c)
        (evalMapAt K (ConformalDual K A) (Fin 3) (x0 + x1)
          ((lsmulOfMaps (coadjointLeftMap K A)).flip f) (evalOnePolyAt K A (Fin 3) q P)) =
      -evalMapAt K (TrivialPartial K) (Fin 3) x2 f.toLinearMap
        (evalMapAt K A (Fin 3) (x0 + x1)
          ((LeftSymmetricConformalAlgebra.lprod (K := K)).flip c)
          (evalOnePolyAt K A (Fin 3) q P)) := by
  dsimp only
  let x0 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 1
  let x2 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 2
  have hanti : ∀ u, (lsmulOfMaps (coadjointLeftMap K A)).flip f ((Polynomial.X : K[X]) • u) =
      -((Polynomial.X : K[X]) • (lsmulOfMaps (coadjointLeftMap K A)).flip f u) := fun u ↦ by
    simp [LinearMap.flip_apply]
  have hlp_anti : ∀ u, (LeftSymmetricConformalAlgebra.lprod (K := K)).flip c
      ((Polynomial.X : K[X]) • u) =
      -((Polynomial.X : K[X]) • (LeftSymmetricConformalAlgebra.lprod (K := K)).flip c u) :=
    fun u ↦ LeftSymmetricConformalAlgebra.lprod_partial_left u c
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add _ _ hu hv => simp only [map_add, hu, hv, neg_add]
  | single k u =>
    rw [evalMapAt_evalOnePolyAt_single_of_anticonformal K (x0 + x1) q _ hanti, hq,
      evalMapAt_polyEndHom_of_anticonformal K _ _ (fun g ↦ g.partial_smul_apply c), map_pow, hq,
      evalMapAt_evalOnePolyAt_single_of_anticonformal K (x0 + x1) q _ hlp_anti, hq,
      evalMapAt_polyEndHom_of_conformal K _ _ f.map_partial]
    simp only [map_pow, hq]
    rw [← (polyEndHom K (TrivialPartial K) (Fin 3) q ^ k).map_neg]
    congr 1
    simp only [LinearMap.flip_apply, lsmulOfMaps_apply]
    rw [coadjointLeftMap_eval K A (x0 + x1 + x2) (x0 + x1)
      (fun _ ↦ by simp [x0, x1]) u f c]
    have hsub : x0 + x1 + x2 - (x0 + x1) = x2 := by dsimp only [x0, x1, x2]; ring
    rw [hsub]

private lemma coadj_flip_R [Module.Finite K[X] A] (f : ConformalDual K A) (c : A)
    (q : MvPolynomial (Fin 3) K[X])
    (hq : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ q = q)
    (P : PolynomialModule K A) :
    let x0 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 1
    let x2 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 2
    let dX : MvPolynomial (Fin 3) K[X] := MvPolynomial.C Polynomial.X
    evalMapAt K (TrivialPartial K) (Fin 3) (x0 + x1 + x2) (chomEvalAt K (TrivialPartial K) c)
        (evalMapAt K (ConformalDual K A) (Fin 3) (x0 + x1)
          ((lsmulOfMaps (coadjointRightMap K A)).flip f) (evalOnePolyAt K A (Fin 3) q P)) =
      -evalMapAt K (TrivialPartial K) (Fin 3) x2 f.toLinearMap
        (evalMapAt K A (Fin 3) (-dX - x0 - x1) (LeftSymmetricConformalAlgebra.lprod c)
          (evalOnePolyAt K A (Fin 3) q P)) := by
  dsimp only
  let x0 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 1
  let x2 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 2
  let dX : MvPolynomial (Fin 3) K[X] := MvPolynomial.C Polynomial.X
  have hanti : ∀ u, (lsmulOfMaps (coadjointRightMap K A)).flip f ((Polynomial.X : K[X]) • u) =
      -((Polynomial.X : K[X]) • (lsmulOfMaps (coadjointRightMap K A)).flip f u) := fun u ↦ by
    simp [LinearMap.flip_apply]
  have hlp_conf : ∀ u, LeftSymmetricConformalAlgebra.lprod c ((Polynomial.X : K[X]) • u) =
      shiftMul K A (LeftSymmetricConformalAlgebra.lprod c u) :=
    fun u ↦ LeftSymmetricConformalAlgebra.lprod_partial_right c u
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add _ _ hu hv => simp only [map_add, hu, hv, neg_add]
  | single k u =>
    rw [evalMapAt_evalOnePolyAt_single_of_anticonformal K (x0 + x1) q _ hanti, hq,
      evalMapAt_polyEndHom_of_anticonformal K _ _ (fun g ↦ g.partial_smul_apply c), map_pow, hq,
      evalMapAt_evalOnePolyAt_single_of_conformal K (-dX - x0 - x1) q _ hlp_conf, hq,
      evalMapAt_polyEndHom_of_conformal K _ _ f.map_partial]
    simp only [map_pow, hq]
    rw [← (polyEndHom K (TrivialPartial K) (Fin 3) q ^ k).map_neg]
    congr 1
    simp only [LinearMap.flip_apply, lsmulOfMaps_apply]
    rw [coadjointRightMap_eval K A (x0 + x1 + x2) (x0 + x1)
      (fun _ ↦ by simp [x0, x1]) u f c, evalOnePolyAt_substNegShift]
    have hsub : x0 + x1 + x2 - (x0 + x1) = x2 := by dsimp only [x0, x1, x2]; ring
    have hnorm : -dX - (x0 + x1) = -dX - x0 - x1 := by ring
    rw [hsub, hnorm]

private lemma coadj_nest_LL [Module.Finite K[X] A] (a b : A) (f : ConformalDual K A) (c : A)
    (p q : MvPolynomial (Fin 3) K[X])
    (hp : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ p = p)
    (hq : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ q = q)
    (hpq : p + q = MvPolynomial.X 0 + MvPolynomial.X 1) :
    evalMapAt K (TrivialPartial K) (Fin 3)
        (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) (chomEvalAt K (TrivialPartial K) c)
        (evalMapAt K (ConformalDual K A) (Fin 3) p (lsmulOfMaps (coadjointLeftMap K A) a)
          (evalOnePolyAt K (ConformalDual K A) (Fin 3) q (coadjointLeftMap K A b f))) =
      evalMapAt K (TrivialPartial K) (Fin 3) (MvPolynomial.X 2) f.toLinearMap
        (evalMapAt K A (Fin 3) q (LeftSymmetricConformalAlgebra.lprod b)
          (evalOnePolyAt K A (Fin 3) p (LeftSymmetricConformalAlgebra.lprod a c))) := by
  let x0 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 1
  let x2 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 2
  rw [coadj_step1 K A a c (x0 + x1 + x2) p (x0 + x1 + x2 - p) (coadjointLeftMap K A)
      (evalOnePolyAt K A (Fin 3) p (LeftSymmetricConformalAlgebra.lprod a c)) _
      (fun g ↦ coadjointLeftMap_eval K A (x0 + x1 + x2) p hp a g c),
    coadj_step2_L K A b f (x0 + x1 + x2 - p) q hq,
    show x0 + x1 + x2 - p - q = x2 by dsimp only [x0, x1, x2] at hpq ⊢; rw [← hpq]; ring]

private lemma coadj_nest_LR [Module.Finite K[X] A] (a b : A) (f : ConformalDual K A) (c : A)
    (p q : MvPolynomial (Fin 3) K[X])
    (hp : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ p = p)
    (hq : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ q = q)
    (hpq : p + q = MvPolynomial.X 0 + MvPolynomial.X 1) :
    evalMapAt K (TrivialPartial K) (Fin 3)
        (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) (chomEvalAt K (TrivialPartial K) c)
        (evalMapAt K (ConformalDual K A) (Fin 3) p (lsmulOfMaps (coadjointLeftMap K A) a)
          (evalOnePolyAt K (ConformalDual K A) (Fin 3) q (coadjointRightMap K A b f))) =
      evalMapAt K (TrivialPartial K) (Fin 3) (MvPolynomial.X 2) f.toLinearMap
        (evalMapAt K A (Fin 3) (-MvPolynomial.C Polynomial.X - q)
          ((LeftSymmetricConformalAlgebra.lprod (K := K)).flip b)
          (evalOnePolyAt K A (Fin 3) p (LeftSymmetricConformalAlgebra.lprod a c))) := by
  let x0 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 1
  let x2 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 2
  rw [coadj_step1 K A a c (x0 + x1 + x2) p (x0 + x1 + x2 - p) (coadjointLeftMap K A)
      (evalOnePolyAt K A (Fin 3) p (LeftSymmetricConformalAlgebra.lprod a c)) _
      (fun g ↦ coadjointLeftMap_eval K A (x0 + x1 + x2) p hp a g c),
    coadj_step2_R K A b f (x0 + x1 + x2 - p) q hq,
    show x0 + x1 + x2 - p - q = x2 by dsimp only [x0, x1, x2] at hpq ⊢; rw [← hpq]; ring]

private lemma coadj_nest_RL [Module.Finite K[X] A] (a b : A) (f : ConformalDual K A) (c : A)
    (p q : MvPolynomial (Fin 3) K[X])
    (hp : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ p = p)
    (hq : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ q = q)
    (hpq : p + q = MvPolynomial.X 0 + MvPolynomial.X 1) :
    evalMapAt K (TrivialPartial K) (Fin 3)
        (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) (chomEvalAt K (TrivialPartial K) c)
        (evalMapAt K (ConformalDual K A) (Fin 3) p (lsmulOfMaps (coadjointRightMap K A) a)
          (evalOnePolyAt K (ConformalDual K A) (Fin 3) q (coadjointLeftMap K A b f))) =
      evalMapAt K (TrivialPartial K) (Fin 3) (MvPolynomial.X 2) f.toLinearMap
        (evalMapAt K A (Fin 3) q (LeftSymmetricConformalAlgebra.lprod b)
          (evalOnePolyAt K A (Fin 3) (-MvPolynomial.C Polynomial.X - p)
            (LeftSymmetricConformalAlgebra.lprod c a))) := by
  let x0 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 1
  let x2 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 2
  rw [coadj_step1 K A a c (x0 + x1 + x2) p (x0 + x1 + x2 - p) (coadjointRightMap K A)
      (evalOnePolyAt K A (Fin 3) p (substNegShift K A (LeftSymmetricConformalAlgebra.lprod c a))) _
      (fun g ↦ coadjointRightMap_eval K A (x0 + x1 + x2) p hp a g c),
    coadj_step2_L K A b f (x0 + x1 + x2 - p) q hq, evalOnePolyAt_substNegShift,
    show x0 + x1 + x2 - p - q = x2 by dsimp only [x0, x1, x2] at hpq ⊢; rw [← hpq]; ring]

private lemma coadj_nest_RR [Module.Finite K[X] A] (a b : A) (f : ConformalDual K A) (c : A)
    (p q : MvPolynomial (Fin 3) K[X])
    (hp : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ p = p)
    (hq : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ q = q)
    (hpq : p + q = MvPolynomial.X 0 + MvPolynomial.X 1) :
    evalMapAt K (TrivialPartial K) (Fin 3)
        (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) (chomEvalAt K (TrivialPartial K) c)
        (evalMapAt K (ConformalDual K A) (Fin 3) p (lsmulOfMaps (coadjointRightMap K A) a)
          (evalOnePolyAt K (ConformalDual K A) (Fin 3) q (coadjointRightMap K A b f))) =
      evalMapAt K (TrivialPartial K) (Fin 3) (MvPolynomial.X 2) f.toLinearMap
        (evalMapAt K A (Fin 3) (-MvPolynomial.C Polynomial.X - q)
          ((LeftSymmetricConformalAlgebra.lprod (K := K)).flip b)
          (evalOnePolyAt K A (Fin 3) (-MvPolynomial.C Polynomial.X - p)
            (LeftSymmetricConformalAlgebra.lprod c a))) := by
  let x0 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 1
  let x2 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 2
  rw [coadj_step1 K A a c (x0 + x1 + x2) p (x0 + x1 + x2 - p) (coadjointRightMap K A)
      (evalOnePolyAt K A (Fin 3) p (substNegShift K A (LeftSymmetricConformalAlgebra.lprod c a))) _
      (fun g ↦ coadjointRightMap_eval K A (x0 + x1 + x2) p hp a g c),
    coadj_step2_R K A b f (x0 + x1 + x2 - p) q hq, evalOnePolyAt_substNegShift,
    show x0 + x1 + x2 - p - q = x2 by dsimp only [x0, x1, x2] at hpq ⊢; rw [← hpq]; ring]

private lemma coadj_R_outer_step [Module.Finite K[X] A] (b c : A)
    (V : MvPolynomial (Fin 3) K ⊗[K] ConformalDual K A) :
    let x0 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 1
    let x2 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 2
    let dX : MvPolynomial (Fin 3) K[X] := MvPolynomial.C Polynomial.X
    evalMapAt K (TrivialPartial K) (Fin 3) (x0 + x1 + x2) (chomEvalAt K (TrivialPartial K) c)
        (evalMapAt K (ConformalDual K A) (Fin 3) (-dX - x0 - x1)
          (coadjointRightMap K A b).toLinearMap V) =
      -coadjPairEval K A (x0 + x1)
        (evalOnePolyAt K A (Fin 3) (-dX - x2) (LeftSymmetricConformalAlgebra.lprod c b)) V := by
  dsimp only
  let x0 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 1
  let x2 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 2
  let dX : MvPolynomial (Fin 3) K[X] := MvPolynomial.C Polynomial.X
  induction V using TensorProduct.inductionOn with
  | tmul r g =>
    rw [evalMapAt_tmul, evalMapAt_mvSmul, ConformalLinearMap.toLinearMap_apply,
      evalMapAt_chomEvalAt_evalOnePolyAt_substPartial K A (x0 + x1 + x2) (-dX - x0 - x1)
        (fun _ ↦ by simp [x0, x1, x2]) c (coadjointRightMap K A b g),
      show substPartial K (-(x0 + x1 + x2)) (-dX - x0 - x1) = x2 by
        dsimp only [dX, x0, x1, x2]; simp only [map_sub, map_neg, substPartial_C_X,
          substPartial_X]; ring,
      coadjointRightMap_eval K A (x0 + x1 + x2) x2 (fun _ ↦ by simp [x2]) b g c,
      show x0 + x1 + x2 - x2 = x0 + x1 by dsimp only [x0, x1, x2]; ring,
      evalOnePolyAt_substNegShift, smul_neg]
    congr 1
    induction (evalOnePolyAt K A (Fin 3) (-dX - x2)
        (LeftSymmetricConformalAlgebra.lprod c b)) using TensorProduct.inductionOn with
    | tmul r₁ u =>
      simp only [coadjPairEval_tmul, evalMapAt_tmul, chomEvalAt_apply]
      rw [smul_comm r r₁]
      rfl
    | add w₁ w₂ hw₁ hw₂ => simp only [map_add, smul_add, coadjPairEval_add_left, hw₁, hw₂]
  | add v₁ v₂ hv₁ hv₂ => simp only [map_add, hv₁, hv₂, coadjPairEval_add_right, neg_add]

omit [LeftSymmetricConformalAlgebra K A] in
private lemma coadj_pairEval_substNeg
    (W : MvPolynomial (Fin 3) K ⊗[K] A) (P : PolynomialModule K (ConformalDual K A)) :
    let x1 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 1
    let x2 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 2
    let dX : MvPolynomial (Fin 3) K[X] := MvPolynomial.C Polynomial.X
    coadjPairEval K A (x1 + x2) W (evalOnePolyAt K (ConformalDual K A) (Fin 3) (-dX - x1) P) =
      coadjPairEval K A (x1 + x2) W (evalOnePolyAt K (ConformalDual K A) (Fin 3) x2 P) := by
  dsimp only
  let x1 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 1
  let x2 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 2
  let dX : MvPolynomial (Fin 3) K[X] := MvPolynomial.C Polynomial.X
  induction W using TensorProduct.inductionOn with
  | tmul r₁ u =>
    simp only [coadjPairEval_tmul]
    rw [evalMapAt_chomEvalAt_evalOnePolyAt_substPartial K A (x1 + x2) (-dX - x1)
      (fun _ ↦ by simp [x1, x2]) u P,
      show substPartial K (-(x1 + x2)) (-dX - x1) = x2 by
        dsimp only [dX, x1, x2]; simp only [map_sub, map_neg, substPartial_C_X,
          substPartial_X]; ring]
  | add w₁ w₂ hw₁ hw₂ => simp only [coadjPairEval_add_left, hw₁, hw₂]

private lemma coadj_L_assoc [Module.Finite K[X] A] (a b : A) (f : ConformalDual K A) :
    evalMapAt K (ConformalDual K A) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
        ((lsmulOfMaps (coadjointLeftMap K A)).flip f)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0)
          (LeftSymmetricConformalAlgebra.lprod a b)) -
      evalMapAt K (ConformalDual K A) (Fin 2) (MvPolynomial.X 0)
        (lsmulOfMaps (coadjointLeftMap K A) a)
        (evalOnePolyAt K (ConformalDual K A) (Fin 2) (MvPolynomial.X 1)
          (coadjointLeftMap K A b f)) =
    evalMapAt K (ConformalDual K A) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
        ((lsmulOfMaps (coadjointLeftMap K A)).flip f)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1)
          (LeftSymmetricConformalAlgebra.lprod b a)) -
      evalMapAt K (ConformalDual K A) (Fin 2) (MvPolynomial.X 1)
        (lsmulOfMaps (coadjointLeftMap K A) b)
        (evalOnePolyAt K (ConformalDual K A) (Fin 2) (MvPolynomial.X 0)
          (coadjointLeftMap K A a f)) := by
  let x0 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 1
  let x2 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 2
  refine eq_of_evalMapAt_chomEvalAt_add_three_eq K (TrivialPartial K) _ _ fun c ↦ ?_
  simp only [map_sub, embedTwoToThree_evalMapAt_evalOnePolyAt, map_add, polySubstAlg_X,
    Fin.castSucc_zero, Fin.castSucc_one]
  rw [coadj_flip_L K A f c x0 (fun _ ↦ by simp [x0]),
    coadj_nest_LL K A a b f c x0 x1 (fun _ ↦ by simp [x0]) (fun _ ↦ by simp [x1]) rfl,
    coadj_flip_L K A f c x1 (fun _ ↦ by simp [x1]),
    coadj_nest_LL K A b a f c x1 x0 (fun _ ↦ by simp [x1]) (fun _ ↦ by simp [x0])
      (add_comm x1 x0)]
  let g01 : Fin 2 → MvPolynomial (Fin 3) K[X] := fun i ↦ if i = 0 then x0 else x1
  have hass := congrArg (fun w ↦ evalMapAt K (TrivialPartial K) (Fin 3) x2 f.toLinearMap
    (polySubst K A g01 w)) (LeftSymmetricConformalAlgebra.lprod_assoc_symm (K := K) a b c)
  have hlp_anti : ∀ (u v : A),
      (LeftSymmetricConformalAlgebra.lprod (K := K)).flip u ((Polynomial.X : K[X]) • v) =
        -((Polynomial.X : K[X]) • (LeftSymmetricConformalAlgebra.lprod (K := K)).flip u v) :=
    fun u v ↦ LeftSymmetricConformalAlgebra.lprod_partial_left v u
  have hlp_conf : ∀ (u v : A),
      LeftSymmetricConformalAlgebra.lprod u ((Polynomial.X : K[X]) • v) =
        shiftMul K A (LeftSymmetricConformalAlgebra.lprod u v) :=
    fun u v ↦ LeftSymmetricConformalAlgebra.lprod_partial_right u v
  simp only [map_sub,
    polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K g01 (MvPolynomial.X 0 + MvPolynomial.X 1)
      (MvPolynomial.X 0) (x0 + x1) x0 (LeftSymmetricConformalAlgebra.lprod.flip c) (hlp_anti c)
      (by simp [g01, x0, x1]) (by simp [g01, substPartial_X, x0]),
    polySubst_evalMapAt_evalOnePolyAt_conformal_eq K g01 (MvPolynomial.X 0) (MvPolynomial.X 1)
      x0 x1 (LeftSymmetricConformalAlgebra.lprod a) (hlp_conf a)
      (by simp [g01, x0]) (by simp [g01, substPartial_X, x1]),
    polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K g01 (MvPolynomial.X 0 + MvPolynomial.X 1)
      (MvPolynomial.X 1) (x0 + x1) x1 (LeftSymmetricConformalAlgebra.lprod.flip c) (hlp_anti c)
      (by simp [g01, x0, x1]) (by simp [g01, substPartial_X, x1]),
    polySubst_evalMapAt_evalOnePolyAt_conformal_eq K g01 (MvPolynomial.X 1) (MvPolynomial.X 0)
      x1 x0 (LeftSymmetricConformalAlgebra.lprod b) (hlp_conf b)
      (by simp [g01, x1]) (by simp [g01, substPartial_X, x0])] at hass
  dsimp only [x0, x1, x2] at hass ⊢
  apply sub_eq_zero.mp; rw [← sub_eq_zero.mpr hass.symm]; abel

private lemma coadj_LR_assoc [Module.Finite K[X] A] (a b : A) (f : ConformalDual K A) :
    let L := coadjointLeftMap K A
    let R := coadjointRightMap K A
    evalMapAt K (ConformalDual K A) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
        ((lsmulOfMaps (L - R)).flip f)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0)
          (LeftSymmetricConformalAlgebra.lprod a b)) -
      evalMapAt K (ConformalDual K A) (Fin 2) (MvPolynomial.X 0) (lsmulOfMaps (L - R) a)
        (evalOnePolyAt K (ConformalDual K A) (Fin 2) (MvPolynomial.X 1) ((L - R) b f)) =
    evalMapAt K (ConformalDual K A) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
        ((lsmulOfMaps (L - R)).flip f)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1)
          (LeftSymmetricConformalAlgebra.lprod b a)) -
      evalMapAt K (ConformalDual K A) (Fin 2) (MvPolynomial.X 1) (lsmulOfMaps (L - R) b)
        (evalOnePolyAt K (ConformalDual K A) (Fin 2) (MvPolynomial.X 0) ((L - R) a f)) := by
  dsimp only
  let lp := LeftSymmetricConformalAlgebra.lprod (K := K) (A := A)
  let x0 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 1
  let dX : MvPolynomial (Fin 3) K[X] := MvPolynomial.C Polynomial.X
  refine eq_of_evalMapAt_chomEvalAt_add_three_eq K (TrivialPartial K) _ _ fun c ↦ ?_
  have hfl : (lsmulOfMaps (coadjointLeftMap K A - coadjointRightMap K A)).flip f =
      (lsmulOfMaps (coadjointLeftMap K A)).flip f -
        (lsmulOfMaps (coadjointRightMap K A)).flip f := LinearMap.ext fun _ ↦ rfl
  have hsub_map : ∀ u : A,
      lsmulOfMaps (coadjointLeftMap K A - coadjointRightMap K A) u =
        lsmulOfMaps (coadjointLeftMap K A) u - lsmulOfMaps (coadjointRightMap K A) u :=
    fun _ ↦ LinearMap.ext fun _ ↦ rfl
  have hsub_val : ∀ u : A,
      (coadjointLeftMap K A - coadjointRightMap K A) u f =
        coadjointLeftMap K A u f - coadjointRightMap K A u f := fun _ ↦ rfl
  simp only [hfl, hsub_map, hsub_val, map_sub, embedTwoToThree_evalMapAt_evalOnePolyAt, map_add,
    polySubstAlg_X, Fin.castSucc_zero, Fin.castSucc_one, evalMapAt_sub_left]
  have hx0 : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ x0 = x0 := fun _ ↦ by simp [x0]
  have hx1 : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ x1 = x1 := fun _ ↦ by simp [x1]
  rw [coadj_flip_L K A f c x0 hx0, coadj_flip_R K A f c x0 hx0,
    coadj_nest_LL K A a b f c x0 x1 hx0 hx1 rfl, coadj_nest_LR K A a b f c x0 x1 hx0 hx1 rfl,
    coadj_nest_RL K A a b f c x0 x1 hx0 hx1 rfl, coadj_nest_RR K A a b f c x0 x1 hx0 hx1 rfl,
    coadj_flip_L K A f c x1 hx1, coadj_flip_R K A f c x1 hx1,
    coadj_nest_LL K A b a f c x1 x0 hx1 hx0 (add_comm x1 x0),
    coadj_nest_LR K A b a f c x1 x0 hx1 hx0 (add_comm x1 x0),
    coadj_nest_RL K A b a f c x1 x0 hx1 hx0 (add_comm x1 x0),
    coadj_nest_RR K A b a f c x1 x0 hx1 hx0 (add_comm x1 x0)]
  have hjac := congrArg (fun w ↦ evalMapAt K (TrivialPartial K) (Fin 3) (MvPolynomial.X 2)
    f.toLinearMap (embedTwoToThree K w)) (SubAdjacentLie.subAdjBracket_jacobi K A a b c)
  simp only [SubAdjacentLie.subAdjBracket_apply, map_add,
    embedTwoToThree_evalMapAt_evalOnePolyAt, polySubstAlg_X, Fin.castSucc_zero,
    Fin.castSucc_one] at hjac
  have hex1 := coadj_subAdjBracket_expand K A x0 a (lp b c) (lp c b) x1
  have hex2 := coadj_subAdjBracket_flip_expand K A (x0 + x1) c (lp a b) (lp b a) x0
  have hex3 := coadj_subAdjBracket_expand K A x1 b (lp a c) (lp c a) x0
  dsimp only [lp, x0, x1] at hex1 hex2 hex3 hjac
  rw [hex1, hex2, hex3] at hjac
  simp only [map_add, map_sub] at hjac
  have hB1 : ∀ P : PolynomialModule K A,
      evalMapAt K A (Fin 3) (x0 + x1) ((LeftSymmetricConformalAlgebra.lprod (K := K)).flip c)
          (evalOnePolyAt K A (Fin 3) (-dX - x0) P) =
        evalMapAt K A (Fin 3) (x0 + x1) ((LeftSymmetricConformalAlgebra.lprod (K := K)).flip c)
          (evalOnePolyAt K A (Fin 3) x1 P) := by
    intro P; induction P using PolynomialModule.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single k u =>
      rw [evalMapAt_evalOnePolyAt_single_of_anticonformal K (x0 + x1) (-dX - x0) _
            (fun v ↦ LeftSymmetricConformalAlgebra.lprod_partial_left v c),
          evalMapAt_evalOnePolyAt_single_of_anticonformal K (x0 + x1) x1 _
            (fun v ↦ LeftSymmetricConformalAlgebra.lprod_partial_left v c)]
      congr 2; dsimp only [dX, x0, x1]
      simp only [map_sub, map_neg, substPartial_C_X, substPartial_X]; ring
  have hB2 : ∀ P : PolynomialModule K A,
      evalMapAt K A (Fin 3) (-dX - x0 - x1) (LeftSymmetricConformalAlgebra.lprod c)
          (evalOnePolyAt K A (Fin 3) (-dX - x0) P) =
        evalMapAt K A (Fin 3) (-dX - x0 - x1) (LeftSymmetricConformalAlgebra.lprod c)
          (evalOnePolyAt K A (Fin 3) x1 P) := by
    intro P; induction P using PolynomialModule.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single k u =>
      rw [evalMapAt_evalOnePolyAt_single_of_conformal K (-dX - x0 - x1) (-dX - x0) _
            (fun v ↦ LeftSymmetricConformalAlgebra.lprod_partial_right c v),
          evalMapAt_evalOnePolyAt_single_of_conformal K (-dX - x0 - x1) x1 _
            (fun v ↦ LeftSymmetricConformalAlgebra.lprod_partial_right c v)]
      congr 2; dsimp only [dX, x0, x1]
      simp only [map_sub, map_neg, substPartial_C_X, substPartial_X]; ring
  have hnorm : -dX - (x0 + x1) = -dX - x0 - x1 := by ring
  dsimp only [x0, x1, dX] at hnorm hB1 hB2 hjac ⊢
  rw [hnorm, hB1, hB2] at hjac
  have hab : ∀ t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 :
      MvPolynomial (Fin 3) K ⊗[K] TrivialPartial K,
      (-t1 - -t2 - (t3 - t4 - (t5 - t6))) - (-t7 - -t8 - (t9 - t10 - (t11 - t12))) =
        (t9 - t10 - t11 + t12) - ((t1 - t7 - t2 + t8) + (t3 - t4 - t5 + t6)) := by
    intros; abel
  apply sub_eq_zero.mp
  exact (hab _ _ _ _ _ _ _ _ _ _ _ _).trans (sub_eq_zero.mpr hjac)

private lemma coadj_R_assoc [Module.Finite K[X] A] (a b : A) (f : ConformalDual K A) :
    let L := coadjointLeftMap K A
    let R := coadjointRightMap K A
    evalMapAt K (ConformalDual K A) (Fin 2)
        (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1)
        ((-R b).toLinearMap)
        (evalOnePolyAt K (ConformalDual K A) (Fin 2) (MvPolynomial.X 0) ((L - R) a f)) -
      evalMapAt K (ConformalDual K A) (Fin 2) (MvPolynomial.X 0) ((L - R) a).toLinearMap
        (evalOnePolyAt K (ConformalDual K A) (Fin 2) (MvPolynomial.X 1)
          (substNegShift K (ConformalDual K A) ((-R b) f))) =
    evalMapAt K (ConformalDual K A) (Fin 2)
        (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1)
        ((-R b).toLinearMap)
        (evalOnePolyAt K (ConformalDual K A) (Fin 2) (MvPolynomial.X 1)
          (substNegShift K (ConformalDual K A) ((-R a) f))) -
      evalMapAt K (ConformalDual K A) (Fin 2) (-MvPolynomial.C Polynomial.X - MvPolynomial.X 1)
        (rEvalOfMap (-R) f)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0)
          (LeftSymmetricConformalAlgebra.lprod a b)) := by
  dsimp only
  let L := coadjointLeftMap K A
  let R := coadjointRightMap K A
  let lp := LeftSymmetricConformalAlgebra.lprod (K := K) (A := A)
  let x0 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 1
  let x2 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 2
  let dX : MvPolynomial (Fin 3) K[X] := MvPolynomial.C Polynomial.X
  have hlp_anti : ∀ (c u : A),
      lp.flip c ((Polynomial.X : K[X]) • u) = -((Polynomial.X : K[X]) • lp.flip c u) :=
    fun c u ↦ LeftSymmetricConformalAlgebra.lprod_partial_left u c
  have hlp_conf : ∀ (u v : A), lp u ((Polynomial.X : K[X]) • v) = shiftMul K A (lp u v) :=
    fun u v ↦ LeftSymmetricConformalAlgebra.lprod_partial_right u v
  refine eq_of_evalMapAt_chomEvalAt_add_three_eq K (TrivialPartial K) _ _ fun c ↦ ?_
  have hnegR_val : ∀ u : A, (-coadjointRightMap K A u) f = -R u f := fun _ ↦ rfl
  have hnegR_map : ∀ u : A,
      (-coadjointRightMap K A u).toLinearMap = -(R u).toLinearMap :=
    fun _ ↦ LinearMap.ext fun _ ↦ rfl
  have hsub_val : ∀ u : A,
      (coadjointLeftMap K A - coadjointRightMap K A) u f = L u f - R u f := fun _ ↦ rfl
  have hsub_map : ∀ u : A,
      ((coadjointLeftMap K A - coadjointRightMap K A) u).toLinearMap =
        (L u).toLinearMap - (R u).toLinearMap :=
    fun _ ↦ LinearMap.ext fun _ ↦ rfl
  have hR_ev_map : rEvalOfMap (-coadjointRightMap K A) f = -rEvalOfMap R f :=
    LinearMap.ext fun _ ↦ rfl
  have hR_cancel :
      evalMapAt K (ConformalDual K A) (Fin 3) (-dX - x0 - x1) (R b).toLinearMap
          (evalOnePolyAt K (ConformalDual K A) (Fin 3) x1
            (substNegShift K (ConformalDual K A) (R a f))) =
        evalMapAt K (ConformalDual K A) (Fin 3) (-dX - x0 - x1) (R b).toLinearMap
          (evalOnePolyAt K (ConformalDual K A) (Fin 3) x0 (R a f)) := by
    rw [evalOnePolyAt_substNegShift]
    induction (R a f) using PolynomialModule.induction_linear with
    | zero => simp
    | add _ _ hu hv => simp only [map_add, hu, hv]
    | single k g =>
      rw [evalMapAt_evalOnePolyAt_single_of_conformal K (-dX - x0 - x1) (-dX - x1) _
            (fun g' ↦ (R b).map_partial g'),
          evalMapAt_evalOnePolyAt_single_of_conformal K (-dX - x0 - x1) x0 _
            (fun g' ↦ (R b).map_partial g')]
      congr 2; dsimp only [dX, x0, x1]
      simp only [map_sub, map_neg, substPartial_C_X, substPartial_X]; ring
  have hTerm1_L :
      evalMapAt K (TrivialPartial K) (Fin 3) (x0 + x1 + x2) (chomEvalAt K (TrivialPartial K) c)
          (evalMapAt K (ConformalDual K A) (Fin 3) (-dX - x0 - x1) (R b).toLinearMap
            (evalOnePolyAt K (ConformalDual K A) (Fin 3) x0 (L a f))) =
        evalMapAt K (TrivialPartial K) (Fin 3) x1 f.toLinearMap
          (evalMapAt K A (Fin 3) x0 (lp a) (evalOnePolyAt K A (Fin 3) (-dX - x2) (lp c b))) := by
    rw [coadj_R_outer_step K A b c, coadj_step2_L K A a f (x0 + x1) x0 (fun _ ↦ by simp [x0]),
      show x0 + x1 - x0 = x1 by dsimp only [x0, x1]; ring]
  have hTerm2_L :
      evalMapAt K (TrivialPartial K) (Fin 3) (x0 + x1 + x2) (chomEvalAt K (TrivialPartial K) c)
          (evalMapAt K (ConformalDual K A) (Fin 3) x0 (L a).toLinearMap
            (evalOnePolyAt K (ConformalDual K A) (Fin 3) x1
              (substNegShift K (ConformalDual K A) (R b f)))) =
        evalMapAt K (TrivialPartial K) (Fin 3) x1 f.toLinearMap
          (evalMapAt K A (Fin 3) (-dX - x2) (lp.flip b)
            (evalOnePolyAt K A (Fin 3) x0 (lp a c))) := by
    rw [evalOnePolyAt_substNegShift]
    change evalMapAt K (TrivialPartial K) (Fin 3) (x0 + x1 + x2)
        (chomEvalAt K (TrivialPartial K) c)
        (evalMapAt K (ConformalDual K A) (Fin 3) x0 (lsmulOfMaps L a) _) = _
    rw [coadj_step1 K A a c (x0 + x1 + x2) x0 (x1 + x2) L (evalOnePolyAt K A (Fin 3) x0 (lp a c)) _
        (fun g ↦ by
          rw [coadjointLeftMap_eval K A (x0 + x1 + x2) x0 (fun _ ↦ by simp [x0]) a g c,
            show x0 + x1 + x2 - x0 = x1 + x2 by dsimp only [x0, x1, x2]; ring]),
      coadj_pairEval_substNeg, coadj_step2_R K A b f (x1 + x2) x2 (fun _ ↦ by simp [x2]),
      show x1 + x2 - x2 = x1 by dsimp only [x1, x2]; ring]
  have hTerm2_R :
      evalMapAt K (TrivialPartial K) (Fin 3) (x0 + x1 + x2) (chomEvalAt K (TrivialPartial K) c)
          (evalMapAt K (ConformalDual K A) (Fin 3) x0 (R a).toLinearMap
            (evalOnePolyAt K (ConformalDual K A) (Fin 3) x1
              (substNegShift K (ConformalDual K A) (R b f)))) =
        evalMapAt K (TrivialPartial K) (Fin 3) x1 f.toLinearMap
          (evalMapAt K A (Fin 3) (-dX - x2) (lp.flip b)
            (evalOnePolyAt K A (Fin 3) (-dX - x0) (lp c a))) := by
    rw [evalOnePolyAt_substNegShift]
    change evalMapAt K (TrivialPartial K) (Fin 3) (x0 + x1 + x2)
        (chomEvalAt K (TrivialPartial K) c)
        (evalMapAt K (ConformalDual K A) (Fin 3) x0 (lsmulOfMaps R a) _) = _
    rw [coadj_step1 K A a c (x0 + x1 + x2) x0 (x1 + x2) R
        (evalOnePolyAt K A (Fin 3) x0 (substNegShift K A (lp c a))) _
        (fun g ↦ by
          rw [coadjointRightMap_eval K A (x0 + x1 + x2) x0 (fun _ ↦ by simp [x0]) a g c,
            show x0 + x1 + x2 - x0 = x1 + x2 by dsimp only [x0, x1, x2]; ring]),
      evalOnePolyAt_substNegShift, coadj_pairEval_substNeg,
      coadj_step2_R K A b f (x1 + x2) x2 (fun _ ↦ by simp [x2]),
      show x1 + x2 - x2 = x1 by dsimp only [x1, x2]; ring]
  have hTerm4 :
      evalMapAt K (TrivialPartial K) (Fin 3) (x0 + x1 + x2) (chomEvalAt K (TrivialPartial K) c)
          (evalMapAt K (ConformalDual K A) (Fin 3) (-dX - x1) (rEvalOfMap R f)
            (evalOnePolyAt K A (Fin 3) x0 (lp a b))) =
        -evalMapAt K (TrivialPartial K) (Fin 3) x1 f.toLinearMap
          (evalMapAt K A (Fin 3) (-dX - x0 - x2) (lp c)
            (evalOnePolyAt K A (Fin 3) x0 (lp a b))) := by
    induction (evalOnePolyAt K A (Fin 3) x0 (lp a b)) using TensorProduct.inductionOn with
    | tmul r u =>
      simp only [evalMapAt_tmul, rEvalOfMap_apply]
      rw [evalMapAt_mvSmul,
        evalMapAt_chomEvalAt_evalOnePolyAt_substPartial K A (x0 + x1 + x2) (-dX - x1)
          (fun _ ↦ by simp [x0, x1, x2]) c (R u f),
        show substPartial K (-(x0 + x1 + x2)) (-dX - x1) = x0 + x2 by
          dsimp only [dX, x0, x1, x2]; simp only [map_sub, map_neg, substPartial_C_X,
            substPartial_X]; ring,
        coadjointRightMap_eval K A (x0 + x1 + x2) (x0 + x2) (fun _ ↦ by simp [x0, x2]) u f c,
        show x0 + x1 + x2 - (x0 + x2) = x1 by dsimp only [x0, x1, x2]; ring,
        evalOnePolyAt_substNegShift, smul_neg, ← evalMapAt_mvSmul]
      rw [show -dX - (x0 + x2) = -dX - x0 - x2 by dsimp only [dX, x0, x2]; ring]
    | add w₁ w₂ hw₁ hw₂ => simp only [map_add, hw₁, hw₂, neg_add]
  simp only [map_sub, embedTwoToThree_evalMapAt_evalOnePolyAt, polySubstAlg_C, polySubstAlg_X,
    Fin.castSucc_zero, Fin.castSucc_one, map_neg, hnegR_val, hnegR_map, hsub_val,
    hsub_map, hR_ev_map]
  simp only [evalMapAt_sub_left, evalMapAt_neg_left, map_sub, map_neg]
  dsimp only [dX, x0, x1, x2, lp] at hR_cancel hTerm1_L hTerm2_L hTerm2_R hTerm4 ⊢
  rw [hR_cancel, hTerm1_L, hTerm2_L, hTerm2_R, hTerm4]
  let g1 : Fin 2 → MvPolynomial (Fin 3) K[X] := fun i ↦ if i = 0 then x0 else -dX - x0 - x2
  have hass1 := congrArg (fun w ↦ evalMapAt K (TrivialPartial K) (Fin 3) x1 f.toLinearMap
    (polySubst K A g1 w)) (LeftSymmetricConformalAlgebra.lprod_assoc_symm (K := K) a c b)
  simp only [map_sub] at hass1
  rw [polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K g1
        (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 0)
        (-dX - x2) x0 (LeftSymmetricConformalAlgebra.lprod.flip b) (hlp_anti b)
        (by dsimp only [x0, x1, x2, dX]; simp [g1]; ring) (by simp [g1, x0]),
    polySubst_evalMapAt_evalOnePolyAt_conformal_eq K g1 (MvPolynomial.X 0) (MvPolynomial.X 1)
        x0 (-dX - x2) (LeftSymmetricConformalAlgebra.lprod a) (hlp_conf a)
        (by simp [g1]) (by dsimp only [x0, x1, x2, dX]; simp [g1]; ring),
    polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K g1
        (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 1)
        (-dX - x2) (-dX - x0) (LeftSymmetricConformalAlgebra.lprod.flip b) (hlp_anti b)
        (by dsimp only [x0, x1, x2, dX]; simp [g1]; ring)
        (by dsimp only [x0, x1, x2, dX]; simp [g1]; ring),
    polySubst_evalMapAt_evalOnePolyAt_conformal_eq K g1 (MvPolynomial.X 1) (MvPolynomial.X 0)
        (-dX - x0 - x2) x0 (LeftSymmetricConformalAlgebra.lprod c)
        (hlp_conf c) (by simp [g1, x0, x2, dX]) (by simp [g1, x0])] at hass1
  dsimp only [dX, x0, x1, x2] at hass1
  apply sub_eq_zero.mp; rw [← sub_eq_zero.mpr hass1]; abel

/-- Proposition 3.9: `(coadjointLeftMap K A - coadjointRightMap K A, -coadjointRightMap K A)`
satisfies `\eqref{exp2.9-1}`–`\eqref{exp2.9-2}`, and `(coadjointLeftMap K A, 0)` also satisfies
`\eqref{exp2.9-1}`–`\eqref{exp2.9-2}`. -/
theorem coadjointMaps_isLeftSymmModuleMaps [Module.Finite K[X] A] :
    IsLeftSymmModuleMaps (coadjointLeftMap K A - coadjointRightMap K A) (-coadjointRightMap K A) ∧
      IsLeftSymmModuleMaps (coadjointLeftMap K A) 0 := by
  have hr0 : ∀ f : ConformalDual K A,
      rEvalOfMap (0 : A →ₗ[K[X]] Cend K (ConformalDual K A)) f = 0 :=
    fun _ ↦ LinearMap.ext fun _ ↦ rfl
  have hto0 : (0 : Cend K (ConformalDual K A)).toLinearMap = 0 := LinearMap.ext fun x ↦ by
    rw [ConformalLinearMap.toLinearMap_apply, ConformalLinearMap.zero_apply, LinearMap.zero_apply]
  exact ⟨⟨coadj_LR_assoc K A, coadj_R_assoc K A⟩,
    ⟨coadj_L_assoc K A, fun _ _ _ ↦ by simp [hr0, hto0, evalMapAt_zero_left]⟩⟩

/-- Proposition 3.9: the coadjoint module $(A^{*c}, L^*_A - R^*_A, -R^*_A)$ over a finite
left-symmetric conformal algebra $A$. -/
@[instance_reducible]
def coadjointModule [Module.Finite K[X] A] :
    LeftSymmetricConformalModule K A (ConformalDual K A) :=
  LeftSymmetricConformalModule.ofMaps
    (coadjointLeftMap K A - coadjointRightMap K A) (-coadjointRightMap K A)
    (coadjointMaps_isLeftSymmModuleMaps K A).1

/-- Proposition 3.9 (special case $A^{*c}_L$): $(A^{*c}, L^*_A, 0)$ is a conformal module
over $A$. -/
@[instance_reducible]
def coadjointLeftModule [Module.Finite K[X] A] :
    LeftSymmetricConformalModule K A (ConformalDual K A) :=
  LeftSymmetricConformalModule.ofMaps (coadjointLeftMap K A) 0
    (coadjointMaps_isLeftSymmModuleMaps K A).2

end AdjointAndCoadjoint

section SemidirectProduct

variable {K A M : Type*} [CommRing K]
  [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
  [LeftSymmetricConformalAlgebra K A]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]

/-- The $\lambda$-product on the semidirect sum $A \times M$ (Proposition 3.10):
$(a + u)_\lambda (b + v) = a_\lambda b + l(a)_\lambda v + r(b)_{-\partial-\lambda} u$. -/
@[expose] def semidirectLprod (l r : A →ₗ[K[X]] Cend K M) :
    (A × M) →ₗ[K] (A × M) →ₗ[K] PolynomialModule K (A × M) where
  toFun x :=
    { toFun := fun y ↦
        PolynomialModule.map K ((LinearMap.inl K[X] A M).restrictScalars K)
            (LeftSymmetricConformalAlgebra.lprod x.1 y.1) +
          PolynomialModule.map K ((LinearMap.inr K[X] A M).restrictScalars K)
            (l x.1 y.2 + substNegShift K M (r y.1 x.2))
      map_add' := fun _ _ ↦ by
        simp only [Prod.snd_add, Prod.fst_add, map_add, ConformalLinearMap.map_add,
          ConformalLinearMap.add_apply]
        abel
      map_smul' := fun s y ↦ by
        have hr : r (s • y.1) = s • r y.1 := (r.restrictScalars K).map_smul s y.1
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, hr, map_add, map_smul,
          ConformalLinearMap.map_smul, ConformalLinearMap.smul_apply, smul_add] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [Prod.fst_add, Prod.snd_add, map_add, ConformalLinearMap.map_add, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.add_apply, ConformalLinearMap.add_apply]
    abel
  map_smul' s x := LinearMap.ext fun _ ↦ by
    have hl : l (s • x.1) = s • l x.1 := (l.restrictScalars K).map_smul s x.1
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, hl, map_add, map_smul,
      ConformalLinearMap.map_smul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      ConformalLinearMap.smul_apply, smul_add]

@[simp]
theorem semidirectLprod_apply (l r : A →ₗ[K[X]] Cend K M) (x y : A × M) :
    semidirectLprod l r x y =
      PolynomialModule.map K ((LinearMap.inl K[X] A M).restrictScalars K)
          (LeftSymmetricConformalAlgebra.lprod x.1 y.1) +
        PolynomialModule.map K ((LinearMap.inr K[X] A M).restrictScalars K)
          (l x.1 y.2 + substNegShift K M (r y.1 x.2)) := rfl

private lemma partialPolyMap_prod_map {N₁ N₂ : Type*} [AddCommGroup N₁] [Module K N₁]
    [Module K[X] N₁] [IsScalarTower K K[X] N₁] [AddCommGroup N₂] [Module K N₂]
    [Module K[X] N₂] [IsScalarTower K K[X] N₂]
    (h : N₁ →ₗ[K[X]] N₂) (P : PolynomialModule K N₁) :
    shiftMul K N₂ (PolynomialModule.map K (h.restrictScalars K) P) =
      PolynomialModule.map K (h.restrictScalars K) (shiftMul K N₁ P) := by
  rw [shiftMul_apply, shiftMul_apply, map_add, PolynomialModule.map_smul,
    Algebra.algebraMap_self, Polynomial.map_id]
  congr 1
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | single k n => simp [partialPolyMap_single, h.map_smul]

private lemma polyMod_map_id {N : Type*} [AddCommGroup N] [Module K N] (P : PolynomialModule K N) :
    PolynomialModule.map K LinearMap.id P = P := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | single k n => simp

private lemma polyMod_map_zero_lin {N₁ N₂ : Type*} [AddCommGroup N₁] [Module K N₁]
    [AddCommGroup N₂] [Module K N₂] (P : PolynomialModule K N₁) :
    PolynomialModule.map K (0 : N₁ →ₗ[K] N₂) P = 0 := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, hx, hy, add_zero]
  | single k n => simp

private lemma polyMod_map_comp {N₁ N₂ N₃ : Type*} [AddCommGroup N₁] [Module K N₁]
    [AddCommGroup N₂] [Module K N₂] [AddCommGroup N₃] [Module K N₃]
    (g : N₂ →ₗ[K] N₃) (f : N₁ →ₗ[K] N₂) (P : PolynomialModule K N₁) :
    PolynomialModule.map K (g.comp f) P =
      PolynomialModule.map K g (PolynomialModule.map K f P) := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | single k n => simp

private lemma lTensor_comp_apply {R N₁ N₂ N₃ : Type*} [CommSemiring R] [Algebra K R]
    [AddCommMonoid N₁] [Module K N₁] [AddCommMonoid N₂] [Module K N₂]
    [AddCommMonoid N₃] [Module K N₃] (g : N₂ →ₗ[K] N₃) (f : N₁ →ₗ[K] N₂) (v : R ⊗[K] N₁) :
    LinearMap.lTensor R g (LinearMap.lTensor R f v) = LinearMap.lTensor R (g.comp f) v := by
  induction v using TensorProduct.inductionOn with
  | tmul r n => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma lTensor_zero_apply {R N₁ N₂ : Type*} [CommSemiring R] [Algebra K R]
    [AddCommMonoid N₁] [Module K N₁] [AddCommMonoid N₂] [Module K N₂] (v : R ⊗[K] N₁) :
    LinearMap.lTensor R (0 : N₁ →ₗ[K] N₂) v = 0 := by
  induction v using TensorProduct.inductionOn with
  | tmul r n => simp
  | add _ _ hx hy => simp only [map_add, hx, hy, add_zero]

private lemma evalMapAt_comp {σ N₁ N₂ M₁ : Type*}
    [AddCommGroup N₁] [Module K N₁] [AddCommGroup N₂] [Module K N₂]
    [AddCommGroup M₁] [Module K M₁] [Module K[X] M₁] [IsScalarTower K K[X] M₁]
    (p : MvPolynomial σ K[X]) (F : N₂ →ₗ[K] PolynomialModule K M₁) (h : N₁ →ₗ[K] N₂)
    (v : MvPolynomial σ K ⊗[K] N₁) :
    evalMapAt K M₁ σ p (F.comp h) v =
      evalMapAt K M₁ σ p F (LinearMap.lTensor (MvPolynomial σ K) h v) := by
  induction v using TensorProduct.inductionOn with
  | tmul q n => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma prodKX_fst_inl (U V : Type*) [AddCommGroup U] [Module K U] [Module K[X] U]
    [IsScalarTower K K[X] U] [AddCommGroup V] [Module K V] [Module K[X] V]
    [IsScalarTower K K[X] V] :
    ((LinearMap.fst K[X] U V).restrictScalars K).comp
      ((LinearMap.inl K[X] U V).restrictScalars K) = LinearMap.id := rfl

private lemma prodKX_fst_inr (U V : Type*) [AddCommGroup U] [Module K U] [Module K[X] U]
    [IsScalarTower K K[X] U] [AddCommGroup V] [Module K V] [Module K[X] V]
    [IsScalarTower K K[X] V] :
    ((LinearMap.fst K[X] U V).restrictScalars K).comp
      ((LinearMap.inr K[X] U V).restrictScalars K) = 0 := rfl

private lemma prodKX_snd_inl (U V : Type*) [AddCommGroup U] [Module K U] [Module K[X] U]
    [IsScalarTower K K[X] U] [AddCommGroup V] [Module K V] [Module K[X] V]
    [IsScalarTower K K[X] V] :
    ((LinearMap.snd K[X] U V).restrictScalars K).comp
      ((LinearMap.inl K[X] U V).restrictScalars K) = 0 := rfl

private lemma prodKX_snd_inr (U V : Type*) [AddCommGroup U] [Module K U] [Module K[X] U]
    [IsScalarTower K K[X] U] [AddCommGroup V] [Module K V] [Module K[X] V]
    [IsScalarTower K K[X] V] :
    ((LinearMap.snd K[X] U V).restrictScalars K).comp
      ((LinearMap.inr K[X] U V).restrictScalars K) = LinearMap.id := rfl

private lemma semidirect_assoc_components (l r : A →ₗ[K[X]] Cend K M) (x y z : A × M) :
    let lp := semidirectLprod l r
    let x0 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 1
    let dX : MvPolynomial (Fin 2) K[X] := MvPolynomial.C Polynomial.X
    let lhs := evalMapAt K (A × M) (Fin 2) (x0 + x1) (lp.flip z)
        (evalOnePolyAt K (A × M) (Fin 2) x0 (lp x y)) -
      evalMapAt K (A × M) (Fin 2) x0 (lp x)
        (evalOnePolyAt K (A × M) (Fin 2) x1 (lp y z))
    let rhs := evalMapAt K (A × M) (Fin 2) (x0 + x1) (lp.flip z)
        (evalOnePolyAt K (A × M) (Fin 2) x1 (lp y x)) -
      evalMapAt K (A × M) (Fin 2) x1 (lp y)
        (evalOnePolyAt K (A × M) (Fin 2) x0 (lp x z))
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
          (evalOnePolyAt K M (Fin 2) x1 (l y.1 z.2))) -
      (evalMapAt K M (Fin 2) (x0 + x1) ((lsmulOfMaps l).flip z.2)
          (evalOnePolyAt K A (Fin 2) x1 (LeftSymmetricConformalAlgebra.lprod y.1 x.1)) -
        evalMapAt K M (Fin 2) x1 (lsmulOfMaps l y.1)
          (evalOnePolyAt K M (Fin 2) x0 (l x.1 z.2)))) +
      ((evalMapAt K M (Fin 2) (-dX - x0 - x1) (r z.1).toLinearMap
          (evalOnePolyAt K M (Fin 2) x0 (l x.1 y.2)) -
        evalMapAt K M (Fin 2) x0 (l x.1).toLinearMap
          (evalOnePolyAt K M (Fin 2) x1 (substNegShift K M (r z.1 y.2)))) -
      (evalMapAt K M (Fin 2) (-dX - x0 - x1) (r z.1).toLinearMap
          (evalOnePolyAt K M (Fin 2) x1 (substNegShift K M (r x.1 y.2))) -
        evalMapAt K M (Fin 2) (-dX - x1) (rEvalOfMap r y.2)
          (evalOnePolyAt K A (Fin 2) x0 (LeftSymmetricConformalAlgebra.lprod x.1 z.1)))) -
      ((evalMapAt K M (Fin 2) (-dX - x0 - x1) (r z.1).toLinearMap
          (evalOnePolyAt K M (Fin 2) x1 (l y.1 x.2)) -
        evalMapAt K M (Fin 2) x1 (l y.1).toLinearMap
          (evalOnePolyAt K M (Fin 2) x0 (substNegShift K M (r z.1 x.2)))) -
      (evalMapAt K M (Fin 2) (-dX - x0 - x1) (r z.1).toLinearMap
          (evalOnePolyAt K M (Fin 2) x0 (substNegShift K M (r y.1 x.2))) -
        evalMapAt K M (Fin 2) (-dX - x0) (rEvalOfMap r x.2)
          (evalOnePolyAt K A (Fin 2) x1 (LeftSymmetricConformalAlgebra.lprod y.1 z.1)))) := by
  dsimp only
  let x0 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 1
  let dX : MvPolynomial (Fin 2) K[X] := MvPolynomial.C Polynomial.X
  have hnorm : -dX - (x0 + x1) = (-dX - x0 - x1 : MvPolynomial (Fin 2) K[X]) := by ring
  let fstKX := LinearMap.fst K[X] A M
  let sndKX := LinearMap.snd K[X] A M
  let fstK := fstKX.restrictScalars K
  let sndK := sndKX.restrictScalars K
  have hfst_gen : ∀ (p q : MvPolynomial (Fin 2) K[X])
      (F : (A × M) →ₗ[K] PolynomialModule K (A × M))
      (FA : A →ₗ[K] PolynomialModule K A) (u v : A × M),
      (∀ t : A × M, PolynomialModule.map K fstK (F t) = FA t.1) →
      LinearMap.lTensor (MvPolynomial (Fin 2) K) fstK
        (evalMapAt K (A × M) (Fin 2) p F
          (evalOnePolyAt K (A × M) (Fin 2) q (semidirectLprod l r u v))) =
      evalMapAt K A (Fin 2) p FA
        (evalOnePolyAt K A (Fin 2) q (LeftSymmetricConformalAlgebra.lprod u.1 v.1)) := by
    intro p q F FA u v hF
    rw [evalMapAt_lTensor K fstK fstKX p F FA hF]
    simp only [semidirectLprod_apply, map_add, ← evalOnePolyAt_map, lTensor_comp_apply]
    simp only [fstK, fstKX, prodKX_fst_inl, prodKX_fst_inr, LinearMap.lTensor_id,
      LinearMap.id_apply, lTensor_zero_apply, map_zero, add_zero]
  have hsnd_split : ∀ (p q : MvPolynomial (Fin 2) K[X]) (u v : A × M)
      (F : (A × M) →ₗ[K] PolynomialModule K (A × M))
      (FA : A →ₗ[K] PolynomialModule K M) (FM : M →ₗ[K] PolynomialModule K M),
      (∀ t : A × M, PolynomialModule.map K sndK (F t) = FA t.1 + FM t.2) →
      LinearMap.lTensor (MvPolynomial (Fin 2) K) sndK
        (evalMapAt K (A × M) (Fin 2) p F
          (evalOnePolyAt K (A × M) (Fin 2) q (semidirectLprod l r u v))) =
      evalMapAt K M (Fin 2) p FA
          (evalOnePolyAt K A (Fin 2) q (LeftSymmetricConformalAlgebra.lprod u.1 v.1)) +
        evalMapAt K M (Fin 2) p FM
          (evalOnePolyAt K M (Fin 2) q (l u.1 v.2 + substNegShift K M (r v.1 u.2))) := by
    intro p q u v F FA FM hF
    rw [evalMapAt_lTensor K (LinearMap.id : (A × M) →ₗ[K] (A × M)) sndKX p F
      (FA.comp fstK + FM.comp sndK) (fun t ↦ hF t)]
    simp only [LinearMap.lTensor_id, LinearMap.id_apply, semidirectLprod_apply, map_add,
      ← evalOnePolyAt_map, evalMapAt_add_left, evalMapAt_comp, lTensor_comp_apply]
    simp only [fstK, sndK, fstKX, sndKX, prodKX_fst_inl, prodKX_fst_inr, prodKX_snd_inl,
      prodKX_snd_inr, LinearMap.lTensor_id, LinearMap.id_apply, lTensor_zero_apply,
      map_zero, add_zero, zero_add]
  have hsnd_out : ∀ (p q : MvPolynomial (Fin 2) K[X]) (u v w : A × M),
      LinearMap.lTensor (MvPolynomial (Fin 2) K) sndK
        (evalMapAt K (A × M) (Fin 2) p ((semidirectLprod l r).flip w)
          (evalOnePolyAt K (A × M) (Fin 2) q (semidirectLprod l r u v))) =
      evalMapAt K M (Fin 2) p ((lsmulOfMaps l).flip w.2)
          (evalOnePolyAt K A (Fin 2) q (LeftSymmetricConformalAlgebra.lprod u.1 v.1)) +
        evalMapAt K M (Fin 2) (-dX - p) (r w.1).toLinearMap
          (evalOnePolyAt K M (Fin 2) q (l u.1 v.2)) +
        evalMapAt K M (Fin 2) (-dX - p) (r w.1).toLinearMap
          (evalOnePolyAt K M (Fin 2) q (substNegShift K M (r v.1 u.2))) := by
    intro p q u v w
    rw [hsnd_split p q u v _ ((lsmulOfMaps l).flip w.2)
      ((substNegShift K M).comp (r w.1).toLinearMap) (fun t ↦ by
        simp only [sndK, sndKX, LinearMap.flip_apply, semidirectLprod_apply, map_add,
          ← polyMod_map_comp, prodKX_snd_inl, prodKX_snd_inr, polyMod_map_zero_lin, polyMod_map_id,
          zero_add, LinearMap.comp_apply, ConformalLinearMap.toLinearMap_apply,
          lsmulOfMaps_apply])]
    simp only [map_add, evalMapAt_substNegShift]
    abel
  have hsnd_in : ∀ (p q : MvPolynomial (Fin 2) K[X]) (u v w : A × M),
      LinearMap.lTensor (MvPolynomial (Fin 2) K) sndK
        (evalMapAt K (A × M) (Fin 2) p (semidirectLprod l r u)
          (evalOnePolyAt K (A × M) (Fin 2) q (semidirectLprod l r v w))) =
      evalMapAt K M (Fin 2) p (lsmulOfMaps l u.1)
          (evalOnePolyAt K M (Fin 2) q (l v.1 w.2)) +
        evalMapAt K M (Fin 2) p (lsmulOfMaps l u.1)
          (evalOnePolyAt K M (Fin 2) q (substNegShift K M (r w.1 v.2))) +
        evalMapAt K M (Fin 2) (-dX - p) (rEvalOfMap r u.2)
          (evalOnePolyAt K A (Fin 2) q (LeftSymmetricConformalAlgebra.lprod v.1 w.1)) := by
    intro p q u v w
    rw [hsnd_split p q v w _ ((substNegShift K M).comp (rEvalOfMap r u.2)) (lsmulOfMaps l u.1)
      (fun t ↦ by
        simp only [sndK, sndKX, semidirectLprod_apply, map_add, ← polyMod_map_comp,
          prodKX_snd_inl, prodKX_snd_inr, polyMod_map_zero_lin, polyMod_map_id, zero_add,
          LinearMap.comp_apply, lsmulOfMaps_apply, rEvalOfMap_apply]
        abel)]
    simp only [map_add, evalMapAt_substNegShift]
    abel
  have hfst_fl : ∀ (t w : A × M),
      PolynomialModule.map K fstK ((semidirectLprod l r).flip w t) =
      LeftSymmetricConformalAlgebra.lprod.flip w.1 t.1 := fun _ _ ↦ by
    simp only [fstK, fstKX, LinearMap.flip_apply, semidirectLprod_apply, map_add,
      ← polyMod_map_comp, prodKX_fst_inl, prodKX_fst_inr, polyMod_map_id, polyMod_map_zero_lin,
      add_zero]
  have hfst_ap : ∀ (u t : A × M),
      PolynomialModule.map K fstK (semidirectLprod l r u t) =
      LeftSymmetricConformalAlgebra.lprod u.1 t.1 := fun _ _ ↦ by
    simp only [fstK, fstKX, semidirectLprod_apply, map_add, ← polyMod_map_comp,
      prodKX_fst_inl, prodKX_fst_inr, polyMod_map_id, polyMod_map_zero_lin, add_zero]
  constructor
  · rw [map_sub, map_sub, map_sub, hfst_gen (x0 + x1) x0 _ _ x y (hfst_fl · z),
      hfst_gen x0 x1 _ _ y z (hfst_ap x), hfst_gen (x0 + x1) x1 _ _ y x (hfst_fl · z),
      hfst_gen x1 x0 _ _ x z (hfst_ap y)]
  · rw [map_sub, map_sub, map_sub, hsnd_out, hsnd_in, hsnd_out, hsnd_in, hnorm]
    have hab : ∀ a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2 : MvPolynomial (Fin 2) K ⊗[K] M,
        ((a1 + b1 + c1) - (d1 + e1 + f1)) - ((a2 + b2 + c2) - (d2 + e2 + f2)) =
        ((a1 - d1) - (a2 - d2)) + ((b1 - e1) - (c2 - f2)) - ((b2 - e2) - (c1 - f1)) := by
      intros; abel
    exact hab _ _ _ _ _ _ _ _ _ _ _ _

/-- Proposition 3.10 (forward): when `(M, l, r)` satisfies `IsLeftSymmModuleMaps l r`, the
semidirect sum $A \ltimes_{l, r} M$ (`A × M` with `semidirectLprod l r`) is a left-symmetric
conformal algebra. -/
@[instance_reducible]
def semidirectLeftSymmAlg (l r : A →ₗ[K[X]] Cend K M)
    (h : IsLeftSymmModuleMaps l r) : LeftSymmetricConformalAlgebra K (A × M) where
  lprod := semidirectLprod l r
  lprod_partial_left x y := by
    simp only [semidirectLprod_apply, Prod.smul_fst, Prod.smul_snd,
      LeftSymmetricConformalAlgebra.lprod_partial_left, l.map_smul,
      ConformalLinearMap.partial_smul_apply, (r y.1).map_partial, substNegShift_shiftMul]
    rw [map_neg, map_add, map_neg, map_neg, PolynomialModule.map_smul,
      PolynomialModule.map_smul, PolynomialModule.map_smul, Algebra.algebraMap_self,
      Polynomial.map_id, map_add, smul_add, smul_add]
    abel
  lprod_partial_right x y := by
    simp only [semidirectLprod_apply, Prod.smul_fst, Prod.smul_snd,
      LeftSymmetricConformalAlgebra.lprod_partial_right, (l x.1).map_partial, r.map_smul,
      ConformalLinearMap.partial_smul_apply, map_neg, substNegShift_X_smul, neg_neg, map_add,
      partialPolyMap_prod_map]
  lprod_assoc_symm x y z := by
    have hcomp := semidirect_assoc_components l r x y z
    dsimp only at hcomp
    have h2_swap :
        evalMapAt K M (Fin 2) (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1)
            (r z.1).toLinearMap (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1) (l y.1 x.2)) -
          evalMapAt K M (Fin 2) (MvPolynomial.X 1) (l y.1).toLinearMap
            (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 0) (substNegShift K M (r z.1 x.2))) =
        evalMapAt K M (Fin 2) (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1)
            (r z.1).toLinearMap
            (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 0) (substNegShift K M (r y.1 x.2))) -
          evalMapAt K M (Fin 2) (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0)
            (rEvalOfMap r x.2)
            (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1)
              (LeftSymmetricConformalAlgebra.lprod y.1 z.1)) := by
      let g : Fin 2 → MvPolynomial (Fin 2) K[X] :=
        fun i ↦ if i = 0 then MvPolynomial.X 1 else MvPolynomial.X 0
      have hs := congrArg (polySubst K M g) (h.2 y.1 z.1 x.2)
      have hr_anti : ∀ u : A,
          rEvalOfMap r x.2 ((Polynomial.X : K[X]) • u) =
            -((Polynomial.X : K[X]) • rEvalOfMap r x.2 u) := fun u ↦ by
        simp only [rEvalOfMap_apply, r.map_smul, ConformalLinearMap.partial_smul_apply]
      have hx0 : polySubstAlg K g (MvPolynomial.X 0) = MvPolynomial.X 1 := by simp [g]
      have hx1 : polySubstAlg K g (MvPolynomial.X 1) = MvPolynomial.X 0 := by simp [g]
      have hd : polySubstAlg K g
          (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1) =
          -MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1 := by
        simp only [map_sub, map_neg, polySubstAlg_C, hx0, hx1]; ring
      have hd1 : polySubstAlg K g (-MvPolynomial.C Polynomial.X - MvPolynomial.X 1) =
          -MvPolynomial.C Polynomial.X - MvPolynomial.X 0 := by
        simp only [map_sub, map_neg, polySubstAlg_C, hx1]
      have h1 :
          polySubstAlg K g (substPartial K (MvPolynomial.C Polynomial.X +
            (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1))
            (MvPolynomial.X 0)) =
            substPartial K (MvPolynomial.C Polynomial.X +
              (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1))
              (MvPolynomial.X 1) := by simp [hx0]
      have h2 :
          polySubstAlg K g (substPartial K (MvPolynomial.C Polynomial.X + MvPolynomial.X 0)
            (MvPolynomial.X 1)) =
            substPartial K (MvPolynomial.C Polynomial.X + MvPolynomial.X 1)
              (MvPolynomial.X 0) := by simp [hx1]
      have h3 :
          polySubstAlg K g (substPartial K (MvPolynomial.C Polynomial.X +
            (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1))
            (MvPolynomial.X 1)) =
            substPartial K (MvPolynomial.C Polynomial.X +
              (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1))
              (MvPolynomial.X 0) := by simp [hx1]
      have h4 :
          polySubstAlg K g (substPartial K (-(-MvPolynomial.C Polynomial.X - MvPolynomial.X 1))
            (MvPolynomial.X 0)) =
            substPartial K (-(-MvPolynomial.C Polynomial.X - MvPolynomial.X 0))
              (MvPolynomial.X 1) := by simp [hx0]
      simp only [map_sub,
        polySubst_evalMapAt_evalOnePolyAt_conformal_eq K g
          (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1) (MvPolynomial.X 0)
          (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1) (MvPolynomial.X 1)
          (r z.1).toLinearMap (r z.1).map_partial hd h1,
        polySubst_evalMapAt_evalOnePolyAt_conformal_eq K g
          (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 1) (MvPolynomial.X 0)
          (l y.1).toLinearMap (l y.1).map_partial hx0 h2,
        polySubst_evalMapAt_evalOnePolyAt_conformal_eq K g
          (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1) (MvPolynomial.X 1)
          (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1) (MvPolynomial.X 0)
          (r z.1).toLinearMap (r z.1).map_partial hd h3,
        polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K g
          (-MvPolynomial.C Polynomial.X - MvPolynomial.X 1) (MvPolynomial.X 0)
          (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0) (MvPolynomial.X 1)
          (rEvalOfMap r x.2) hr_anti hd1 h4] at hs
      exact hs
    apply sub_eq_zero.mp
    let W := (evalMapAt K (A × M) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
        ((semidirectLprod l r).flip z)
        (evalOnePolyAt K (A × M) (Fin 2) (MvPolynomial.X 0) (semidirectLprod l r x y)) -
      evalMapAt K (A × M) (Fin 2) (MvPolynomial.X 0) (semidirectLprod l r x)
        (evalOnePolyAt K (A × M) (Fin 2) (MvPolynomial.X 1) (semidirectLprod l r y z))) -
      (evalMapAt K (A × M) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
        ((semidirectLprod l r).flip z)
        (evalOnePolyAt K (A × M) (Fin 2) (MvPolynomial.X 1) (semidirectLprod l r y x)) -
      evalMapAt K (A × M) (Fin 2) (MvPolynomial.X 1) (semidirectLprod l r y)
        (evalOnePolyAt K (A × M) (Fin 2) (MvPolynomial.X 0) (semidirectLprod l r x z)))
    change W = 0
    have hfst : LinearMap.lTensor (MvPolynomial (Fin 2) K)
        ((LinearMap.fst K[X] A M).restrictScalars K) W = 0 := by
      rw [hcomp.1, sub_eq_zero.mpr (LeftSymmetricConformalAlgebra.lprod_assoc_symm x.1 y.1 z.1)]
    have hsnd : LinearMap.lTensor (MvPolynomial (Fin 2) K)
        ((LinearMap.snd K[X] A M).restrictScalars K) W = 0 := by
      rw [hcomp.2, sub_eq_zero.mpr (h.1 x.1 y.1 z.2), sub_eq_zero.mpr (h.2 x.1 z.1 y.2),
        sub_eq_zero.mpr h2_swap, sub_zero, add_zero]
    have hdecomp : ∀ w : MvPolynomial (Fin 2) K ⊗[K] (A × M),
        w = LinearMap.lTensor (MvPolynomial (Fin 2) K) ((LinearMap.inl K[X] A M).restrictScalars K)
              (LinearMap.lTensor (MvPolynomial (Fin 2) K)
                ((LinearMap.fst K[X] A M).restrictScalars K) w) +
            LinearMap.lTensor (MvPolynomial (Fin 2) K) ((LinearMap.inr K[X] A M).restrictScalars K)
              (LinearMap.lTensor (MvPolynomial (Fin 2) K)
                ((LinearMap.snd K[X] A M).restrictScalars K) w) := by
      intro w; induction w using TensorProduct.inductionOn with
      | tmul q t =>
        cases t with
        | mk u v =>
          simp only [LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply, LinearMap.fst_apply,
            LinearMap.snd_apply, LinearMap.inl_apply, LinearMap.inr_apply, ← TensorProduct.tmul_add,
            Prod.mk_add_mk, add_zero, zero_add]
      | add a b ha hb =>
        rw [map_add, map_add, map_add, map_add]
        (conv_lhs => rw [ha, hb])
        abel
    rw [hdecomp W, hfst, hsnd, map_zero, map_zero, add_zero]

@[simp]
theorem semidirectLeftSymmAlg_lprod (l r : A →ₗ[K[X]] Cend K M)
    (h : IsLeftSymmModuleMaps l r) :
    (semidirectLeftSymmAlg l r h).lprod = semidirectLprod l r := by rfl

/-- Proposition 3.10: `(M, l, r)` is a conformal $A$-module if and only if $A \ltimes_{l, r} M$
(`A × M` endowed with `semidirectLprod l r`) is a left-symmetric conformal algebra. -/
theorem semidirectLeftSymmAlg_iff (l r : A →ₗ[K[X]] Cend K M) :
    IsLeftSymmModuleMaps l r ↔
      ∃ (inst : LeftSymmetricConformalAlgebra K (A × M)),
        inst.lprod = semidirectLprod l r := by
  constructor
  · intro h; exact ⟨semidirectLeftSymmAlg l r h, semidirectLeftSymmAlg_lprod l r h⟩
  · rintro ⟨inst, hlp⟩
    have hto0 : (0 : Cend K M).toLinearMap = 0 := LinearMap.ext fun x ↦ by
      rw [ConformalLinearMap.toLinearMap_apply, ConformalLinearMap.zero_apply,
        LinearMap.zero_apply]
    have hre0 : rEvalOfMap r 0 = 0 := LinearMap.ext fun x ↦ by
      rw [rEvalOfMap_apply, ConformalLinearMap.map_zero, LinearMap.zero_apply]
    have hfl0 : (lsmulOfMaps l).flip 0 = 0 := LinearMap.ext fun x ↦ by
      simp only [LinearMap.flip_apply, lsmulOfMaps_apply, ConformalLinearMap.map_zero,
        LinearMap.zero_apply]
    have hl0 : lsmulOfMaps l 0 = 0 := LinearMap.ext fun x ↦ by
      rw [lsmulOfMaps_apply, _root_.map_zero, ConformalLinearMap.zero_apply, LinearMap.zero_apply]
    refine ⟨fun a b v ↦ ?_, fun a b v ↦ ?_⟩
    · have ha := congrArg (LinearMap.lTensor (MvPolynomial (Fin 2) K)
        ((LinearMap.snd K[X] A M).restrictScalars K)) (inst.lprod_assoc_symm (a, 0) (b, 0) (0, v))
      rw [hlp, ← sub_eq_zero, ← map_sub] at ha
      have hcomp := (semidirect_assoc_components l r (a, 0) (b, 0) (0, v)).2
      dsimp only at hcomp; rw [ha] at hcomp
      simp only [hre0, hto0, ConformalLinearMap.map_zero, _root_.map_zero, sub_self, sub_zero,
        add_zero] at hcomp
      exact sub_eq_zero.mp hcomp.symm
    · have ha := congrArg (LinearMap.lTensor (MvPolynomial (Fin 2) K)
        ((LinearMap.snd K[X] A M).restrictScalars K)) (inst.lprod_assoc_symm (a, 0) (0, v) (b, 0))
      rw [hlp, ← sub_eq_zero, ← map_sub] at ha
      have hcomp := (semidirect_assoc_components l r (a, 0) (0, v) (b, 0)).2
      dsimp only at hcomp; rw [ha] at hcomp
      simp only [hre0, hfl0, hl0, hto0, ConformalLinearMap.map_zero, _root_.map_zero,
        evalMapAt_zero_left, sub_self, sub_zero, zero_add] at hcomp
      exact sub_eq_zero.mp hcomp.symm

end SemidirectProduct

end Papers.arxiv_2210_00466
