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
# Sub-Adjacent Lie Conformal Module Structure on CHom(A, M)

This module formalizes Lemma 3.11 (`\label{sub}`) from Section 3.1 of Zhao and Hou (*The
cohomology of left-symmetric conformal algebra and its applications*, `arXiv:2210.00466`), under
standard Lean axioms:

- **Sub-adjacent Lie conformal module structure on $\mathrm{CHom}(A, M)$** (Lemma 3.11):
  `chomSubAdjLsmul` and `ConformalLinearMap.instSubAdjLieConformalModule`.

## Main declarations

- `Papers.«arxiv-2210.00466».chomSubAdjLsmul`,
  `Papers.«arxiv-2210.00466».ConformalLinearMap.instSubAdjLieConformalModule`
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section ChomSubAdjModule

variable (K A M : Type*) [CommRing K]
  [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
  [LeftSymmetricConformalAlgebra K A]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
  [LeftSymmetricConformalModule K A M]

private lemma rsmul_flip_partial (b : A) (v : M) :
    (LeftSymmetricConformalModule.rsmul (K := K) (A := A) (M := M)).flip b
        ((Polynomial.X : K[X]) • v) =
      -((Polynomial.X : K[X]) •
        (LeftSymmetricConformalModule.rsmul (K := K) (A := A) (M := M)).flip b v) := by
  simp only [LinearMap.flip_apply, LeftSymmetricConformalModule.rsmul_partial_left]

private lemma lprod_flip_partial (c u : A) :
    (LeftSymmetricConformalAlgebra.lprod (K := K) (A := A)).flip c
        ((Polynomial.X : K[X]) • u) =
      -((Polynomial.X : K[X]) •
        (LeftSymmetricConformalAlgebra.lprod (K := K) (A := A)).flip c u) := by
  simp only [LinearMap.flip_apply, LeftSymmetricConformalAlgebra.lprod_partial_left]

private def chomActionSpec (a : A) (f : ConformalLinearMap K A M) :
    A →ₗ[K] (MvPolynomial (Fin 2) K ⊗[K] M) where
  toFun b :=
    evalMapAt K M (Fin 2) (MvPolynomial.X 0) (LeftSymmetricConformalModule.lsmul a)
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0) (f b)) +
      evalMapAt K M (Fin 2) (MvPolynomial.X 1) (LeftSymmetricConformalModule.rsmul.flip b)
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0) (f a)) -
      evalMapAt K M (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0) f.toLinearMap
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (LeftSymmetricConformalAlgebra.lprod a b))
  map_add' b₁ b₂ := by
    have hfl :
        (LeftSymmetricConformalModule.rsmul (K := K) (A := A) (M := M)).flip (b₁ + b₂) =
          (LeftSymmetricConformalModule.rsmul (K := K) (A := A) (M := M)).flip b₁ +
            (LeftSymmetricConformalModule.rsmul (K := K) (A := A) (M := M)).flip b₂ :=
      LinearMap.ext fun _ ↦ by simp
    simp only [ConformalLinearMap.map_add, _root_.map_add, hfl, evalMapAt_add_left]; abel
  map_smul' r b := by
    have hfl :
        (LeftSymmetricConformalModule.rsmul (K := K) (A := A) (M := M)).flip (r • b) =
          r • (LeftSymmetricConformalModule.rsmul (K := K) (A := A) (M := M)).flip b :=
      LinearMap.ext fun _ ↦ by simp
    simp only [RingHom.id_apply, ConformalLinearMap.map_smul, _root_.map_smul, hfl,
      evalMapAt_smul_left, smul_add, smul_sub]

private lemma chomActionSpec_partial (a : A) (f : ConformalLinearMap K A M) (b : A) :
    chomActionSpec K A M a f ((Polynomial.X : K[X]) • b) =
      polyEndHom K M (Fin 2) (MvPolynomial.C Polynomial.X + MvPolynomial.X 1)
        (chomActionSpec K A M a f b) := by
  dsimp only [chomActionSpec, LinearMap.coe_mk, AddHom.coe_mk]
  have hfl : (LeftSymmetricConformalModule.rsmul (K := K)).flip ((Polynomial.X : K[X]) • b) =
      (shiftMul K M).comp ((LeftSymmetricConformalModule.rsmul (K := K)).flip b) :=
    LinearMap.ext fun v ↦ LeftSymmetricConformalModule.rsmul_partial_right v b
  have h2 :
      evalMapAt K M (Fin 2) (MvPolynomial.X 1)
          ((shiftMul K M).comp ((LeftSymmetricConformalModule.rsmul (K := K)).flip b))
          (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0) (f a)) =
        polyEndHom K M (Fin 2) (MvPolynomial.C Polynomial.X + MvPolynomial.X 1)
          (evalMapAt K M (Fin 2) (MvPolynomial.X 1)
            ((LeftSymmetricConformalModule.rsmul (K := K)).flip b)
            (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0) (f a))) := by
    refine tensor_linear_eq (K := K)
      (evalMapAt K M (Fin 2) (MvPolynomial.X 1)
        ((shiftMul K M).comp ((LeftSymmetricConformalModule.rsmul (K := K)).flip b)))
      ((polyEndHom K M (Fin 2) (MvPolynomial.C Polynomial.X + MvPolynomial.X 1)).comp
        (evalMapAt K M (Fin 2) (MvPolynomial.X 1)
          ((LeftSymmetricConformalModule.rsmul (K := K)).flip b)))
      (fun q v ↦ ?_) _
    simp only [evalMapAt_tmul, LinearMap.comp_apply, evalOnePolyAt_shiftMul,
      ← polyEndHom_map_algebraMap K M (Fin 2) q]
    rw [← mul_apply_eq_comp, ← _root_.map_mul, mul_comm, _root_.map_mul, mul_apply_eq_comp]
  rw [f.map_partial, evalOnePolyAt_shiftMul,
    evalMapAt_polyEndHom_of_conformal K _ _ (LeftSymmetricConformalModule.lsmul_partial_right a),
    hfl, h2, LeftSymmetricConformalAlgebra.lprod_partial_right, evalOnePolyAt_shiftMul,
    evalMapAt_polyEndHom_of_conformal K _ _ f.map_partial]
  simp only [_root_.map_add, _root_.map_sub, substPartial_C_X, substPartial_X,
    LinearMap.add_apply, LinearMap.sub_apply]
  abel

private lemma chomActionSpec_X_f (a : A) (f : ConformalLinearMap K A M) (b : A) :
    chomActionSpec K A M a ((Polynomial.X : K[X]) • f) b =
      polyEndHom K M (Fin 2) (MvPolynomial.X 0 - MvPolynomial.X 1)
        (chomActionSpec K A M a f b) := by
  dsimp only [chomActionSpec, LinearMap.coe_mk, AddHom.coe_mk]
  have hf : ((Polynomial.X : K[X]) • f).toLinearMap =
      -(lambdaMul K M).comp f.toLinearMap := LinearMap.ext fun u ↦ f.partial_smul_apply u
  have hlam3 :
      evalMapAt K M (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0)
          ((lambdaMul K M).comp f.toLinearMap)
          (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (LeftSymmetricConformalAlgebra.lprod a b)) =
        polyEndHom K M (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0)
          (evalMapAt K M (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0) f.toLinearMap
            (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0)
              (LeftSymmetricConformalAlgebra.lprod a b))) := by
    refine tensor_linear_eq (K := K)
      (evalMapAt K M (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0)
        ((lambdaMul K M).comp f.toLinearMap))
      ((polyEndHom K M (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0)).comp
        (evalMapAt K M (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0) f.toLinearMap))
      (fun q v ↦ ?_) _
    simp only [evalMapAt_tmul, LinearMap.comp_apply, lambdaMul_apply, evalOnePolyAt_X_smul,
      ← polyEndHom_map_algebraMap K M (Fin 2) q]
    rw [← mul_apply_eq_comp, ← _root_.map_mul, mul_comm, _root_.map_mul, mul_apply_eq_comp]
  have hrhs2 :
      evalMapAt K M (Fin 2) (MvPolynomial.X 1)
          ((LeftSymmetricConformalModule.rsmul (K := K)).flip b)
          (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0)
            (((Polynomial.X : K[X]) • f) a)) =
        -(polyEndHom K M (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0)
          (evalMapAt K M (Fin 2) (MvPolynomial.X 1)
            ((LeftSymmetricConformalModule.rsmul (K := K)).flip b)
            (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0) (f a)))) := by
    rw [ConformalLinearMap.partial_smul_apply, _root_.map_neg, evalOnePolyAt_X_smul,
      _root_.map_neg,
      evalMapAt_polyEndHom_of_anticonformal K (MvPolynomial.X 1)
        ((LeftSymmetricConformalModule.rsmul (K := K)).flip b)
        (rsmul_flip_partial K A M _)]
    congr 2; simp only [_root_.map_sub, substPartial_X]
  rw [hrhs2, ConformalLinearMap.partial_smul_apply, _root_.map_neg, evalOnePolyAt_X_smul,
    _root_.map_neg,
    evalMapAt_polyEndHom_of_conformal K (MvPolynomial.X 0)
      (LeftSymmetricConformalModule.lsmul a)
      (LeftSymmetricConformalModule.lsmul_partial_right a),
    hf, evalMapAt_neg_left, hlam3]
  simp only [_root_.map_sub, _root_.map_add, substPartial_X, LinearMap.sub_apply]
  abel

private lemma chomActionSpec_X_a (a : A) (f : ConformalLinearMap K A M) (b : A) :
    chomActionSpec K A M ((Polynomial.X : K[X]) • a) f b =
      polyEndHom K M (Fin 2) (-MvPolynomial.X 0) (chomActionSpec K A M a f b) := by
  dsimp only [chomActionSpec, LinearMap.coe_mk, AddHom.coe_mk]
  have hl : LeftSymmetricConformalModule.lsmul ((Polynomial.X : K[X]) • a) =
      -(lambdaMul K M).comp (LeftSymmetricConformalModule.lsmul a) :=
    LinearMap.ext fun v ↦ LeftSymmetricConformalModule.lsmul_partial_left a v
  have hlam1 :
      evalMapAt K M (Fin 2) (MvPolynomial.X 0)
          ((lambdaMul K M).comp (LeftSymmetricConformalModule.lsmul a))
          (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0) (f b)) =
        polyEndHom K M (Fin 2) (MvPolynomial.X 0)
          (evalMapAt K M (Fin 2) (MvPolynomial.X 0) (LeftSymmetricConformalModule.lsmul a)
            (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0) (f b))) := by
    refine tensor_linear_eq (K := K)
      (evalMapAt K M (Fin 2) (MvPolynomial.X 0)
        ((lambdaMul K M).comp (LeftSymmetricConformalModule.lsmul a)))
      ((polyEndHom K M (Fin 2) (MvPolynomial.X 0)).comp
        (evalMapAt K M (Fin 2) (MvPolynomial.X 0) (LeftSymmetricConformalModule.lsmul a)))
      (fun q v ↦ ?_) _
    simp only [evalMapAt_tmul, LinearMap.comp_apply, lambdaMul_apply, evalOnePolyAt_X_smul,
      ← polyEndHom_map_algebraMap K M (Fin 2) q]
    rw [← mul_apply_eq_comp, ← _root_.map_mul, mul_comm, _root_.map_mul, mul_apply_eq_comp]
  have hrhs2 :
      evalMapAt K M (Fin 2) (MvPolynomial.X 1)
          ((LeftSymmetricConformalModule.rsmul (K := K)).flip b)
          (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0)
            (f ((Polynomial.X : K[X]) • a))) =
        polyEndHom K M (Fin 2) (-MvPolynomial.X 0)
          (evalMapAt K M (Fin 2) (MvPolynomial.X 1)
            ((LeftSymmetricConformalModule.rsmul (K := K)).flip b)
            (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0) (f a))) := by
    rw [f.map_partial, evalOnePolyAt_shiftMul,
      evalMapAt_polyEndHom_of_anticonformal K (MvPolynomial.X 1)
        ((LeftSymmetricConformalModule.rsmul (K := K)).flip b)
        (rsmul_flip_partial K A M _)]
    congr 2; simp only [_root_.map_add, _root_.map_sub, substPartial_C_X, substPartial_X]; ring
  rw [hl, evalMapAt_neg_left, hlam1, hrhs2,
    LeftSymmetricConformalAlgebra.lprod_partial_left,
    _root_.map_neg (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0)),
    evalOnePolyAt_X_smul,
    _root_.map_neg (evalMapAt K M (Fin 2) (MvPolynomial.X 1 - MvPolynomial.X 0) f.toLinearMap),
    evalMapAt_polyEndHom_of_conformal K (MvPolynomial.X 1 - MvPolynomial.X 0) f.toLinearMap
      f.map_partial,
    substPartial_X, _root_.map_sub, _root_.map_add, _root_.map_neg (polyEndHom K M (Fin 2))]
  dsimp only [LinearMap.neg_apply]

private def chomSubAdjActionAux [Module.Finite K[X] A] :
    A →ₗ[K[X]] Cend K (ConformalLinearMap K A M) :=
  ofMvTwoConformalAction K (chomActionSpec K A M) (chomActionSpec_partial K A M)
    (fun a f₁ f₂ b ↦ by
      dsimp only [chomActionSpec, LinearMap.coe_mk, AddHom.coe_mk]
      have hf : (f₁ + f₂).toLinearMap = f₁.toLinearMap + f₂.toLinearMap :=
        LinearMap.ext fun _ ↦ rfl
      simp only [ConformalLinearMap.add_apply, _root_.map_add]; rw [hf, evalMapAt_add_left]; abel)
    (fun a r f b ↦ by
      dsimp only [chomActionSpec, LinearMap.coe_mk, AddHom.coe_mk]
      have hf : (r • f).toLinearMap = r • f.toLinearMap := LinearMap.ext fun _ ↦ rfl
      simp only [ConformalLinearMap.smul_apply, _root_.map_smul]
      rw [hf, evalMapAt_smul_left, smul_sub, smul_add])
    (chomActionSpec_X_f K A M)
    (fun a₁ a₂ f b ↦ by
      dsimp only [chomActionSpec, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [ConformalLinearMap.map_add, _root_.map_add, LinearMap.add_apply,
        evalMapAt_add_left]
      abel)
    (fun r a f b ↦ by
      dsimp only [chomActionSpec, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [ConformalLinearMap.map_smul, _root_.map_smul, LinearMap.smul_apply,
        evalMapAt_smul_left, smul_sub, smul_add])
    (chomActionSpec_X_a K A M)

/-- The $\lambda$-action $a_\lambda f \in \mathrm{CHom}(A, M)[\lambda]$ of $g(A)$ on
$\mathrm{CHom}(A, M)$ (Lemma 3.11, `\label{sub}`). -/
def chomSubAdjLsmul [Module.Finite K[X] A] :
    SubAdjacentLie A →ₗ[K] ConformalLinearMap K A M →ₗ[K]
      PolynomialModule K (ConformalLinearMap K A M) where
  toFun x := (chomSubAdjActionAux K A M x.val).toLinearMap
  map_add' x y := by
    have hxy : (x + y).val = x.val + y.val := rfl
    rw [hxy, _root_.map_add]; rfl
  map_smul' r x := by
    have hrx : (r • x).val = r • x.val := rfl
    rw [RingHom.id_apply, hrx, LinearMap.map_smul_of_tower]; rfl

/-- Evaluation formula $(a_\lambda f)_{\lambda+\mu}(b) = a_\lambda(f_\mu(b)) +
f_\mu(a)_{\lambda+\mu} b - f_\mu(a_\lambda b)$ (Lemma 3.11, `\label{sub}`). -/
theorem chomSubAdjLsmul_eval [Module.Finite K[X] A] {σ : Type*}
    (p q : MvPolynomial σ K[X])
    (hp : ∀ ξ : MvPolynomial σ K[X], substPartial K ξ p = p)
    (hq : ∀ ξ : MvPolynomial σ K[X], substPartial K ξ q = q)
    (x : SubAdjacentLie A) (f : ConformalLinearMap K A M) (b : A) :
    evalMapAt K M σ p (chomEvalAt K M b)
        (evalOnePolyAt K (ConformalLinearMap K A M) σ q (chomSubAdjLsmul K A M x f)) =
      evalMapAt K M σ q (LeftSymmetricConformalModule.lsmul x.val)
          (evalOnePolyAt K M σ (p - q) (f b)) +
        evalMapAt K M σ p (LeftSymmetricConformalModule.rsmul.flip b)
          (evalOnePolyAt K M σ (p - q) (f x.val)) -
        evalMapAt K M σ (p - q) f.toLinearMap
          (evalOnePolyAt K A σ q (LeftSymmetricConformalAlgebra.lprod x.val b)) := by
  change evalMapAt K M σ p (chomEvalAt K M b)
    (evalOnePolyAt K (ConformalLinearMap K A M) σ q
      (chomSubAdjActionAux K A M x.val f)) = _
  dsimp only [chomSubAdjActionAux]
  rw [evalMapAt_ofMvTwoConformalAction _ _ _ _ _ _ _ _ _ p q (hq (-p)) x.val f b]
  dsimp only [chomActionSpec, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [_root_.map_sub, _root_.map_add]
  have h1 := polySubst_evalMapAt_evalOnePolyAt_conformal_eq K
    (fun i : Fin 2 ↦ if i = 0 then q else p) (MvPolynomial.X 0)
    (MvPolynomial.X 1 - MvPolynomial.X 0) q (p - q)
    (LeftSymmetricConformalModule.lsmul x.val)
    (LeftSymmetricConformalModule.lsmul_partial_right x.val)
    (by simp) (by simp [hp, hq]) (f b)
  have h2 := polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K
    (fun i : Fin 2 ↦ if i = 0 then q else p) (MvPolynomial.X 1)
    (MvPolynomial.X 1 - MvPolynomial.X 0) p (p - q)
    (LeftSymmetricConformalModule.rsmul.flip b)
    (rsmul_flip_partial K A M _)
    (by simp) (by simp [hp, hq]) (f x.val)
  have h3 := polySubst_evalMapAt_evalOnePolyAt_conformal_eq K
    (fun i : Fin 2 ↦ if i = 0 then q else p) (MvPolynomial.X 1 - MvPolynomial.X 0)
    (MvPolynomial.X 0) (p - q) q f.toLinearMap f.map_partial
    (by simp) (by simp [hq]) (LeftSymmetricConformalAlgebra.lprod x.val b)
  rw [h1, h2, h3]

omit [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalModule K A M] in
/-- Anticonformal `chomEvalAt` shifts $\partial \mapsto -p$ in a spectral parameter `q`. -/
theorem evalMapAt_chomEvalAt_evalOnePolyAt_substPartial {σ : Type*}
    (p q : MvPolynomial σ K[X])
    (hp : ∀ ξ : MvPolynomial σ K[X], substPartial K ξ p = p)
    (b : A) (P : PolynomialModule K (ConformalLinearMap K A M)) :
    evalMapAt K M σ p (chomEvalAt K M b) (evalOnePolyAt K (ConformalLinearMap K A M) σ q P) =
      evalMapAt K M σ p (chomEvalAt K M b)
        (evalOnePolyAt K (ConformalLinearMap K A M) σ (substPartial K (-p) q) P) := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add g₁ g₂ hg₁ hg₂ => simp only [_root_.map_add, hg₁, hg₂]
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
      | add f₁ f₂ h₁ h₂ => rw [_root_.map_add, _root_.map_add, h₁, h₂]
      | monomial d c =>
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap, _root_.map_mul,
          AlgHom.commutes, _root_.map_pow, Polynomial.aeval_X, _root_.map_neg, hp (-p)]
    | add q₁ q₂ h₁ h₂ => rw [_root_.map_add, _root_.map_add, h₁, h₂]
    | mul_X q s h => rw [_root_.map_mul, _root_.map_mul, substPartial_X, substPartial_X, h]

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

private lemma evalOnePolyAt_X2_single (j : ℕ) (m₀ : M) :
    evalOnePolyAt K M (Fin 3) (MvPolynomial.X 2) (PolynomialModule.single K j m₀) =
      ((MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ j) • (1 ⊗ₜ[K] m₀) := by
  rw [evalOnePolyAt_single]
  have hx : ((MvPolynomial.X 2 : MvPolynomial (Fin 3) K[X]) ^ j) =
      MvPolynomial.map (algebraMap K K[X]) ((MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ j) := by
    simp
  rw [hx, polyEndHom_map_algebraMap]

private def chomSubAdjRsPolyAt (r : MvPolynomial (Fin 3) K[X])
    (P : PolynomialModule K M) (Q : MvPolynomial (Fin 3) K ⊗[K] A) :
    MvPolynomial (Fin 3) K ⊗[K] M :=
  P.coeff.sum fun j m₀ ↦
    ((MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ j) •
      evalMapAt K M (Fin 3) r (LeftSymmetricConformalModule.rsmul m₀) Q

private lemma chomSubAdjRsPolyAt_zero (r : MvPolynomial (Fin 3) K[X])
    (Q : MvPolynomial (Fin 3) K ⊗[K] A) :
    chomSubAdjRsPolyAt K A M r 0 Q = 0 := by
  dsimp only [chomSubAdjRsPolyAt]
  rw [PolynomialModule.coeff_zero, Finsupp.sum_zero_index]

private lemma chomSubAdjRsPolyAt_add (r : MvPolynomial (Fin 3) K[X])
    (P₁ P₂ : PolynomialModule K M) (Q : MvPolynomial (Fin 3) K ⊗[K] A) :
    chomSubAdjRsPolyAt K A M r (P₁ + P₂) Q =
      chomSubAdjRsPolyAt K A M r P₁ Q + chomSubAdjRsPolyAt K A M r P₂ Q := by
  dsimp only [chomSubAdjRsPolyAt]
  rw [PolynomialModule.coeff_add]
  exact Finsupp.sum_add_index (fun _ _ ↦ by simp [evalMapAt_zero_left])
    (fun _ _ _ _ ↦ by simp [evalMapAt_add_left, smul_add])

private lemma chomSubAdjRsPolyAt_zero_right (r : MvPolynomial (Fin 3) K[X])
    (P : PolynomialModule K M) :
    chomSubAdjRsPolyAt K A M r P 0 = 0 := by
  dsimp only [chomSubAdjRsPolyAt]
  rw [Finsupp.sum]
  exact Finset.sum_eq_zero fun _ _ ↦ by simp

private lemma chomSubAdjRsPolyAt_add_right (r : MvPolynomial (Fin 3) K[X])
    (P : PolynomialModule K M) (Q₁ Q₂ : MvPolynomial (Fin 3) K ⊗[K] A) :
    chomSubAdjRsPolyAt K A M r P (Q₁ + Q₂) =
      chomSubAdjRsPolyAt K A M r P Q₁ + chomSubAdjRsPolyAt K A M r P Q₂ := by
  dsimp only [chomSubAdjRsPolyAt]
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [_root_.map_add, smul_add]

omit [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalModule K A M] in
private def chomSubAdjPolyEval (q r : MvPolynomial (Fin 3) K[X])
    (P : PolynomialModule K (ConformalLinearMap K A M))
    (Q : MvPolynomial (Fin 3) K ⊗[K] A) : MvPolynomial (Fin 3) K ⊗[K] M :=
  P.coeff.sum fun k g ↦
    polyEndHom K M (Fin 3) (q ^ k) (evalMapAt K M (Fin 3) r g.toLinearMap Q)

omit [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalModule K A M] in
private lemma chomSubAdjPolyEval_zero (q r : MvPolynomial (Fin 3) K[X])
    (Q : MvPolynomial (Fin 3) K ⊗[K] A) :
    chomSubAdjPolyEval K A M q r 0 Q = 0 := by
  dsimp only [chomSubAdjPolyEval]
  rw [PolynomialModule.coeff_zero, Finsupp.sum_zero_index]

omit [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalModule K A M] in
private lemma chomSubAdjPolyEval_add (q r : MvPolynomial (Fin 3) K[X])
    (P₁ P₂ : PolynomialModule K (ConformalLinearMap K A M))
    (Q : MvPolynomial (Fin 3) K ⊗[K] A) :
    chomSubAdjPolyEval K A M q r (P₁ + P₂) Q =
      chomSubAdjPolyEval K A M q r P₁ Q + chomSubAdjPolyEval K A M q r P₂ Q := by
  dsimp only [chomSubAdjPolyEval]
  rw [PolynomialModule.coeff_add]
  have h0 : (0 : ConformalLinearMap K A M).toLinearMap = 0 := rfl
  have hadd : ∀ g₁ g₂ : ConformalLinearMap K A M,
      (g₁ + g₂).toLinearMap = g₁.toLinearMap + g₂.toLinearMap := fun _ _ ↦ rfl
  exact Finsupp.sum_add_index
    (fun _ _ ↦ by simp [h0, evalMapAt_zero_left])
    (fun _ _ _ _ ↦ by simp [hadd, evalMapAt_add_left])

omit [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalModule K A M] in
private lemma chomSubAdjPolyEval_single (q r : MvPolynomial (Fin 3) K[X])
    (k : ℕ) (g : ConformalLinearMap K A M) (Q : MvPolynomial (Fin 3) K ⊗[K] A) :
    chomSubAdjPolyEval K A M q r (PolynomialModule.single K k g) Q =
      polyEndHom K M (Fin 3) (q ^ k) (evalMapAt K M (Fin 3) r g.toLinearMap Q) := by
  dsimp only [chomSubAdjPolyEval]
  have h0 : (0 : ConformalLinearMap K A M).toLinearMap = 0 := rfl
  rw [PolynomialModule.coeff_single,
    Finsupp.sum_single_index (by simp [h0, evalMapAt_zero_left])]

omit [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalModule K A M] in
private lemma chomSubAdjPolyEval_zero_right (q r : MvPolynomial (Fin 3) K[X])
    (P : PolynomialModule K (ConformalLinearMap K A M)) :
    chomSubAdjPolyEval K A M q r P 0 = 0 := by
  dsimp only [chomSubAdjPolyEval]
  rw [Finsupp.sum]
  exact Finset.sum_eq_zero fun _ _ ↦ by simp

omit [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalModule K A M] in
private lemma chomSubAdjPolyEval_add_right (q r : MvPolynomial (Fin 3) K[X])
    (P : PolynomialModule K (ConformalLinearMap K A M))
    (Q₁ Q₂ : MvPolynomial (Fin 3) K ⊗[K] A) :
    chomSubAdjPolyEval K A M q r P (Q₁ + Q₂) =
      chomSubAdjPolyEval K A M q r P Q₁ + chomSubAdjPolyEval K A M q r P Q₂ := by
  dsimp only [chomSubAdjPolyEval]
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [_root_.map_add, _root_.map_add]

omit [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalModule K A M] in
private lemma chomSubAdjPolyEval_one_tmul (q r : MvPolynomial (Fin 3) K[X])
    (hq : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ q = q)
    (P : PolynomialModule K (ConformalLinearMap K A M)) (w : A) :
    chomSubAdjPolyEval K A M q r P (1 ⊗ₜ[K] w) =
      evalMapAt K M (Fin 3) r (chomEvalAt K M w)
        (evalOnePolyAt K (ConformalLinearMap K A M) (Fin 3) q P) := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp [chomSubAdjPolyEval_zero]
  | add P₁ P₂ h₁ h₂ => simp only [_root_.map_add, chomSubAdjPolyEval_add, h₁, h₂]
  | single k g =>
    rw [chomSubAdjPolyEval_single, evalMapAt_one_tmul, evalOnePolyAt_single,
      evalMapAt_polyEndHom_of_anticonformal K _ _ (fun h ↦ h.partial_smul_apply w),
      _root_.map_pow (substPartial K _), hq, evalMapAt_one_tmul, chomEvalAt_apply,
      ConformalLinearMap.toLinearMap_apply]

omit [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalModule K A M] in
private lemma chomSubAdjPolyEval_polyEndHom (q r p : MvPolynomial (Fin 3) K[X])
    (hp : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ p = p)
    (m : ℕ) (P : PolynomialModule K (ConformalLinearMap K A M))
    (Q : MvPolynomial (Fin 3) K ⊗[K] A) :
    chomSubAdjPolyEval K A M q r P (polyEndHom K A (Fin 3) (p ^ m) Q) =
      polyEndHom K M (Fin 3) (p ^ m) (chomSubAdjPolyEval K A M q r P Q) := by
  dsimp only [chomSubAdjPolyEval]
  rw [Finsupp.sum, Finsupp.sum, _root_.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [evalMapAt_polyEndHom_of_conformal K r _ (P.coeff k).map_partial,
    _root_.map_pow (substPartial K _), hp, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    ← _root_.map_mul, ← _root_.map_mul, mul_comm]

private lemma chomSubAdjRsPolyAt_single (r : MvPolynomial (Fin 3) K[X])
    (j : ℕ) (m₀ : M) (Q : MvPolynomial (Fin 3) K ⊗[K] A) :
    chomSubAdjRsPolyAt K A M r (PolynomialModule.single K j m₀) Q =
      ((MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ j) •
        evalMapAt K M (Fin 3) r (LeftSymmetricConformalModule.rsmul m₀) Q := by
  dsimp only [chomSubAdjRsPolyAt]
  rw [PolynomialModule.coeff_single, Finsupp.sum_single_index (by simp [evalMapAt_zero_left])]

private lemma chomSubAdjRsPolyAt_one_tmul (r : MvPolynomial (Fin 3) K[X])
    (P : PolynomialModule K M) (d : A) :
    evalMapAt K M (Fin 3) r (LeftSymmetricConformalModule.rsmul.flip d)
        (evalOnePolyAt K M (Fin 3) (MvPolynomial.X 2) P) =
      chomSubAdjRsPolyAt K A M r P (1 ⊗ₜ[K] d) := by
  induction P using PolynomialModule.induction_linear with
  | zero => rw [_root_.map_zero, _root_.map_zero, chomSubAdjRsPolyAt_zero]
  | add P₁ P₂ h₁ h₂ =>
    rw [_root_.map_add, _root_.map_add, h₁, h₂, chomSubAdjRsPolyAt_add]
  | single j m₀ =>
    rw [evalOnePolyAt_X2_single, evalMapAt_smul, evalMapAt_one_tmul, LinearMap.flip_apply,
      ← evalMapAt_one_tmul K M (Fin 3) r (LeftSymmetricConformalModule.rsmul m₀) d,
      chomSubAdjRsPolyAt_single]

private lemma chomSubAdjRsPolyAt_polyEndHom (r p : MvPolynomial (Fin 3) K[X])
    (hp : substPartial K (MvPolynomial.C Polynomial.X + r) p = p)
    (m : ℕ) (P : PolynomialModule K M) (Q : MvPolynomial (Fin 3) K ⊗[K] A) :
    chomSubAdjRsPolyAt K A M r P (polyEndHom K A (Fin 3) (p ^ m) Q) =
      polyEndHom K M (Fin 3) (p ^ m) (chomSubAdjRsPolyAt K A M r P Q) := by
  dsimp only [chomSubAdjRsPolyAt]
  rw [Finsupp.sum, Finsupp.sum, _root_.map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [evalMapAt_polyEndHom_of_conformal K r _
    (LeftSymmetricConformalModule.rsmul_partial_right _), _root_.map_pow (substPartial K _), hp,
    ← polyEndHom_map_algebraMap K M (Fin 3) ((MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ j),
    ← polyEndHom_map_algebraMap K M (Fin 3) ((MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ j),
    ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← _root_.map_mul, ← _root_.map_mul, mul_comm]

private lemma chomSubAdj_mixed_helper (u c : A) (p q : MvPolynomial (Fin 3) K[X])
    (hp_free : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ p = p)
    (hq_free : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ q = q)
    (P : PolynomialModule K M) :
    evalMapAt K M (Fin 3) p (LeftSymmetricConformalModule.lsmul u)
        (evalMapAt K M (Fin 3) (q + MvPolynomial.X 2)
          (LeftSymmetricConformalModule.rsmul.flip c)
          (evalOnePolyAt K M (Fin 3) (MvPolynomial.X 2) P)) -
      evalMapAt K M (Fin 3) (p + q + MvPolynomial.X 2)
        (LeftSymmetricConformalModule.rsmul.flip c)
        (evalMapAt K M (Fin 3) p (LeftSymmetricConformalModule.lsmul u)
          (evalOnePolyAt K M (Fin 3) (MvPolynomial.X 2) P)) =
      chomSubAdjRsPolyAt K A M (q + MvPolynomial.X 2) P
          (evalOnePolyAt K A (Fin 3) p (LeftSymmetricConformalAlgebra.lprod u c)) -
        evalMapAt K M (Fin 3) (p + q + MvPolynomial.X 2)
          (LeftSymmetricConformalModule.rsmul.flip c)
          (evalMapAt K M (Fin 3) (q + MvPolynomial.X 2)
            (LeftSymmetricConformalModule.rsmul.flip u)
            (evalOnePolyAt K M (Fin 3) (MvPolynomial.X 2) P)) := by
  induction P using PolynomialModule.induction_linear with
  | zero =>
    simp [chomSubAdjRsPolyAt_zero]
  | add P₁ P₂ h₁ h₂ =>
    simp only [_root_.map_add, chomSubAdjRsPolyAt_add]
    rw [← sub_add_sub_comm, h₁, h₂]; abel
  | single j m₀ =>
    rw [evalOnePolyAt_X2_single]
    simp only [evalMapAt_smul, chomSubAdjRsPolyAt_single, ← smul_sub]
    congr 1
    have hp : polySubstAlg K ![p, q + MvPolynomial.X 2] (MvPolynomial.X 0) = p := by
      simp [polySubstAlg_X]
    have hq : polySubstAlg K ![p, q + MvPolynomial.X 2] (MvPolynomial.X 1) =
        q + MvPolynomial.X 2 := by
      simp [polySubstAlg_X]
    have hpq : polySubstAlg K ![p, q + MvPolynomial.X 2] (MvPolynomial.X 0 + MvPolynomial.X 1) =
        p + q + MvPolynomial.X 2 := by
      simp [polySubstAlg_X, add_assoc]
    have hm := congrArg (polySubst K M ![p, q + MvPolynomial.X 2])
      (LeftSymmetricConformalModule.mixed_assoc_symm (K := K) u c m₀)
    simp only [_root_.map_sub,
      polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K ![p, q + MvPolynomial.X 2]
        (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 0) (p + q + MvPolynomial.X 2) p
        (LeftSymmetricConformalModule.rsmul.flip c)
        (rsmul_flip_partial K A M _) hpq
        (by simp [substPartial_X, polySubstAlg_X, hp_free]),
      polySubst_evalMapAt_evalOnePolyAt_conformal_eq K ![p, q + MvPolynomial.X 2]
        (MvPolynomial.X 0) (MvPolynomial.X 1) p (q + MvPolynomial.X 2)
        (LeftSymmetricConformalModule.lsmul u)
        (LeftSymmetricConformalModule.lsmul_partial_right u) hp
        (by simp [substPartial_X, polySubstAlg_X, hq_free]),
      polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K ![p, q + MvPolynomial.X 2]
        (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 1)
        (p + q + MvPolynomial.X 2) (q + MvPolynomial.X 2)
        (LeftSymmetricConformalModule.rsmul.flip c)
        (rsmul_flip_partial K A M _) hpq
        (by simp [substPartial_X, polySubstAlg_X, hq_free]),
      polySubst_evalMapAt_evalOnePolyAt_conformal_eq K ![p, q + MvPolynomial.X 2]
        (MvPolynomial.X 1) (MvPolynomial.X 0) (q + MvPolynomial.X 2) p
        (LeftSymmetricConformalModule.rsmul m₀)
        (LeftSymmetricConformalModule.rsmul_partial_right m₀) hq
        (by simp [substPartial_X, polySubstAlg_X, hp_free])] at hm
    have hm' :
        evalMapAt K M (Fin 3) (p + q + MvPolynomial.X 2) (LeftSymmetricConformalModule.rsmul.flip c)
            (evalMapAt K M (Fin 3) p (LeftSymmetricConformalModule.lsmul u) (1 ⊗ₜ[K] m₀)) -
          evalMapAt K M (Fin 3) p (LeftSymmetricConformalModule.lsmul u)
            (evalMapAt K M (Fin 3) (q + MvPolynomial.X 2)
              (LeftSymmetricConformalModule.rsmul.flip c) (1 ⊗ₜ[K] m₀)) =
          evalMapAt K M (Fin 3) (p + q + MvPolynomial.X 2)
              (LeftSymmetricConformalModule.rsmul.flip c)
              (evalMapAt K M (Fin 3) (q + MvPolynomial.X 2)
                (LeftSymmetricConformalModule.rsmul.flip u) (1 ⊗ₜ[K] m₀)) -
            evalMapAt K M (Fin 3) (q + MvPolynomial.X 2) (LeftSymmetricConformalModule.rsmul m₀)
              (evalOnePolyAt K A (Fin 3) p (LeftSymmetricConformalAlgebra.lprod u c)) := by
      simpa only [evalMapAt_one_tmul, LinearMap.flip_apply] using hm
    rw [← neg_inj, neg_sub, hm', neg_sub]

/-- Lemma 3.11 (`\label{sub}`): pointwise evaluation identity for the sub-adjacent action on
$\mathrm{CHom}(A, M)$. -/
private lemma chomSubAdj_inner_pt [Module.Finite K[X] A]
    (f : ConformalLinearMap K A M) (v w : A) (q : MvPolynomial (Fin 3) K[X])
    (hq : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ q = q) :
    evalMapAt K M (Fin 3) (q + MvPolynomial.X 2) (chomEvalAt K M w)
        (evalOnePolyAt K (ConformalLinearMap K A M) (Fin 3) q (chomSubAdjLsmul K A M ⟨v⟩ f)) =
      evalMapAt K M (Fin 3) q (LeftSymmetricConformalModule.lsmul v)
          (evalOnePolyAt K M (Fin 3) (MvPolynomial.X 2) (f w)) +
        evalMapAt K M (Fin 3) (q + MvPolynomial.X 2)
          (LeftSymmetricConformalModule.rsmul.flip w)
          (evalOnePolyAt K M (Fin 3) (MvPolynomial.X 2) (f v)) -
        evalMapAt K M (Fin 3) (MvPolynomial.X 2) f.toLinearMap
          (evalOnePolyAt K A (Fin 3) q (LeftSymmetricConformalAlgebra.lprod v w)) := by
  rw [chomSubAdjLsmul_eval K A M (q + MvPolynomial.X 2) q
      (fun ξ ↦ by simp [hq]) hq ⟨v⟩ f w,
    show q + MvPolynomial.X 2 - q = MvPolynomial.X 2 by ring]

private lemma chomSubAdj_lhs_step [Module.Finite K[X] A]
    (f : ConformalLinearMap K A M) (u v c : A) (p q : MvPolynomial (Fin 3) K[X])
    (hp_free : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ p = p)
    (hq_free : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ q = q)
    (hpq : p + q = MvPolynomial.X 0 + MvPolynomial.X 1) :
    evalMapAt K M (Fin 3) (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)
        (chomEvalAt K M c)
        (evalMapAt K (ConformalLinearMap K A M) (Fin 3) p (chomSubAdjLsmul K A M ⟨u⟩)
          (evalOnePolyAt K (ConformalLinearMap K A M) (Fin 3) q
            (chomSubAdjLsmul K A M ⟨v⟩ f))) =
      evalMapAt K M (Fin 3) p (LeftSymmetricConformalModule.lsmul u)
          (evalMapAt K M (Fin 3) q (LeftSymmetricConformalModule.lsmul v)
            (evalOnePolyAt K M (Fin 3) (MvPolynomial.X 2) (f c))) +
        evalMapAt K M (Fin 3) p (LeftSymmetricConformalModule.lsmul u)
          (evalMapAt K M (Fin 3) (q + MvPolynomial.X 2)
            (LeftSymmetricConformalModule.rsmul.flip c)
            (evalOnePolyAt K M (Fin 3) (MvPolynomial.X 2) (f v))) -
        evalMapAt K M (Fin 3) p (LeftSymmetricConformalModule.lsmul u)
          (evalMapAt K M (Fin 3) (MvPolynomial.X 2) f.toLinearMap
            (evalOnePolyAt K A (Fin 3) q (LeftSymmetricConformalAlgebra.lprod v c))) +
        evalMapAt K M (Fin 3) (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)
          (LeftSymmetricConformalModule.rsmul.flip c)
          (evalMapAt K M (Fin 3) q (LeftSymmetricConformalModule.lsmul v)
            (evalOnePolyAt K M (Fin 3) (MvPolynomial.X 2) (f u))) +
        evalMapAt K M (Fin 3) (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)
          (LeftSymmetricConformalModule.rsmul.flip c)
          (evalMapAt K M (Fin 3) (q + MvPolynomial.X 2)
            (LeftSymmetricConformalModule.rsmul.flip u)
            (evalOnePolyAt K M (Fin 3) (MvPolynomial.X 2) (f v))) -
        evalMapAt K M (Fin 3) (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)
          (LeftSymmetricConformalModule.rsmul.flip c)
          (evalMapAt K M (Fin 3) (MvPolynomial.X 2) f.toLinearMap
            (evalOnePolyAt K A (Fin 3) q (LeftSymmetricConformalAlgebra.lprod v u))) -
        evalMapAt K M (Fin 3) q (LeftSymmetricConformalModule.lsmul v)
          (evalMapAt K M (Fin 3) (MvPolynomial.X 2) f.toLinearMap
            (evalOnePolyAt K A (Fin 3) p (LeftSymmetricConformalAlgebra.lprod u c))) -
        chomSubAdjRsPolyAt K A M (q + MvPolynomial.X 2) (f v)
          (evalOnePolyAt K A (Fin 3) p (LeftSymmetricConformalAlgebra.lprod u c)) +
        evalMapAt K M (Fin 3) (MvPolynomial.X 2) f.toLinearMap
          (evalMapAt K A (Fin 3) q (LeftSymmetricConformalAlgebra.lprod v)
            (evalOnePolyAt K A (Fin 3) p (LeftSymmetricConformalAlgebra.lprod u c))) := by
  let lp := LeftSymmetricConformalAlgebra.lprod (K := K) (A := A)
  let ls := LeftSymmetricConformalModule.lsmul (K := K) (A := A) (M := M)
  let rs := LeftSymmetricConformalModule.rsmul (K := K) (A := A) (M := M)
  let x0 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 1
  let x2 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 2
  have hchom_anti : ∀ g : ConformalLinearMap K A M,
      chomEvalAt K M c ((Polynomial.X : K[X]) • g) =
        -((Polynomial.X : K[X]) • chomEvalAt K M c g) := fun g ↦ g.partial_smul_apply c
  have hsub : x0 + x1 + x2 - p = q + x2 := by rw [← hpq]; ring
  let P := chomSubAdjLsmul K A M ⟨v⟩ f
  have hmid :
      evalMapAt K M (Fin 3) (x0 + x1 + x2) (chomEvalAt K M c)
          (evalMapAt K (ConformalLinearMap K A M) (Fin 3) p (chomSubAdjLsmul K A M ⟨u⟩)
            (evalOnePolyAt K (ConformalLinearMap K A M) (Fin 3) q P)) =
        evalMapAt K M (Fin 3) p (ls u)
            (evalMapAt K M (Fin 3) (q + x2) (chomEvalAt K M c)
              (evalOnePolyAt K (ConformalLinearMap K A M) (Fin 3) q P)) +
          evalMapAt K M (Fin 3) (x0 + x1 + x2) (rs.flip c)
            (evalMapAt K M (Fin 3) (q + x2) (chomEvalAt K M u)
              (evalOnePolyAt K (ConformalLinearMap K A M) (Fin 3) q P)) -
          chomSubAdjPolyEval K A M q (q + x2) P (evalOnePolyAt K A (Fin 3) p (lp u c)) := by
    induction P using PolynomialModule.induction_linear with
    | zero =>
      simp only [_root_.map_zero, sub_zero, add_zero, chomSubAdjPolyEval_zero]
    | add g₁ g₂ hg₁ hg₂ =>
      simp only [_root_.map_add, chomSubAdjPolyEval_add, hg₁, hg₂]; abel
    | single k g =>
      rw [evalMapAt_evalOnePolyAt_single_of_conformal K p q
            (chomSubAdjLsmul K A M ⟨u⟩) (fun w ↦ (chomSubAdjActionAux K A M u).map_partial w),
        hq_free, evalMapAt_polyEndHom_of_anticonformal K _ _ hchom_anti,
        _root_.map_pow (substPartial K _), hq_free,
        chomSubAdjLsmul_eval K A M (x0 + x1 + x2) p (fun ξ ↦ by simp [x0, x1, x2]) hp_free
          ⟨u⟩ g c, hsub, evalOnePolyAt_single,
        evalMapAt_polyEndHom_of_anticonformal K _ _ hchom_anti,
        _root_.map_pow (substPartial K _), hq_free,
        evalMapAt_polyEndHom_of_anticonformal K _ _
          (fun h : ConformalLinearMap K A M ↦ h.partial_smul_apply u),
        _root_.map_pow (substPartial K _), hq_free,
        evalMapAt_one_tmul, evalMapAt_one_tmul, chomEvalAt_apply, chomEvalAt_apply,
        chomSubAdjPolyEval_single]
      have hcomm1 :
          polyEndHom K M (Fin 3) (q ^ k)
              (evalMapAt K M (Fin 3) p (ls u) (evalOnePolyAt K M (Fin 3) (q + x2) (g c))) =
            evalMapAt K M (Fin 3) p (ls u)
              (polyEndHom K M (Fin 3) (q ^ k) (evalOnePolyAt K M (Fin 3) (q + x2) (g c))) := by
        rw [evalMapAt_polyEndHom_of_conformal K _ _
          (LeftSymmetricConformalModule.lsmul_partial_right u), _root_.map_pow (substPartial K _),
          hq_free]
      have hcomm2 :
          polyEndHom K M (Fin 3) (q ^ k)
              (evalMapAt K M (Fin 3) (x0 + x1 + x2) (rs.flip c)
                (evalOnePolyAt K M (Fin 3) (q + x2) (g u))) =
            evalMapAt K M (Fin 3) (x0 + x1 + x2) (rs.flip c)
              (polyEndHom K M (Fin 3) (q ^ k) (evalOnePolyAt K M (Fin 3) (q + x2) (g u))) := by
        rw [evalMapAt_polyEndHom_of_anticonformal K _ _
          (rsmul_flip_partial K A M _),
          _root_.map_pow (substPartial K _), hq_free]
      rw [_root_.map_sub, _root_.map_add, hcomm1, hcomm2]
  have hthird :
      chomSubAdjPolyEval K A M q (q + x2) P (evalOnePolyAt K A (Fin 3) p (lp u c)) =
        evalMapAt K M (Fin 3) q (ls v)
            (evalMapAt K M (Fin 3) x2 f.toLinearMap (evalOnePolyAt K A (Fin 3) p (lp u c))) +
          chomSubAdjRsPolyAt K A M (q + x2) (f v)
            (evalOnePolyAt K A (Fin 3) p (lp u c)) -
          evalMapAt K M (Fin 3) x2 f.toLinearMap
            (evalMapAt K A (Fin 3) q (lp v)
              (evalOnePolyAt K A (Fin 3) p (lp u c))) := by
    induction (lp u c) using PolynomialModule.induction_linear with
    | zero =>
      simp only [_root_.map_zero, sub_zero, add_zero, chomSubAdjPolyEval_zero_right,
        chomSubAdjRsPolyAt_zero_right]
    | add w₁ w₂ hw₁ hw₂ =>
      simp only [_root_.map_add, chomSubAdjPolyEval_add_right, chomSubAdjRsPolyAt_add_right,
        hw₁, hw₂]; abel
    | single m d =>
      rw [evalOnePolyAt_single, chomSubAdjPolyEval_polyEndHom K A M q (q + x2) p hp_free,
        chomSubAdjPolyEval_one_tmul K A M q (q + x2) hq_free,
        chomSubAdj_inner_pt K A M f v d q hq_free, _root_.map_sub, _root_.map_add]
      have hc1 :
          polyEndHom K M (Fin 3) (p ^ m)
              (evalMapAt K M (Fin 3) q (ls v) (evalOnePolyAt K M (Fin 3) x2 (f d))) =
            evalMapAt K M (Fin 3) q (ls v)
              (evalMapAt K M (Fin 3) x2 f.toLinearMap
                (polyEndHom K A (Fin 3) (p ^ m) (1 ⊗ₜ[K] d))) := by
        rw [← ConformalLinearMap.toLinearMap_apply f d,
          ← evalMapAt_one_tmul K M (Fin 3) x2 f.toLinearMap d,
          evalMapAt_polyEndHom_of_conformal K _ _ f.map_partial,
          _root_.map_pow (substPartial K _), hp_free,
          evalMapAt_polyEndHom_of_conformal K _ _
            (LeftSymmetricConformalModule.lsmul_partial_right v),
          _root_.map_pow (substPartial K _), hp_free]
      have hc2 :
          polyEndHom K M (Fin 3) (p ^ m)
              (evalMapAt K M (Fin 3) (q + x2) (rs.flip d)
                (evalOnePolyAt K M (Fin 3) x2 (f v))) =
            chomSubAdjRsPolyAt K A M (q + x2) (f v)
              (polyEndHom K A (Fin 3) (p ^ m) (1 ⊗ₜ[K] d)) := by
        rw [chomSubAdjRsPolyAt_one_tmul,
          chomSubAdjRsPolyAt_polyEndHom K A M (q + x2) p (hp_free _) m]
      have hc3 :
          polyEndHom K M (Fin 3) (p ^ m)
              (evalMapAt K M (Fin 3) x2 f.toLinearMap
                (evalOnePolyAt K A (Fin 3) q (lp v d))) =
            evalMapAt K M (Fin 3) x2 f.toLinearMap
              (evalMapAt K A (Fin 3) q (lp v)
                (polyEndHom K A (Fin 3) (p ^ m) (1 ⊗ₜ[K] d))) := by
        rw [← evalMapAt_one_tmul K A (Fin 3) q (lp v) d,
          evalMapAt_polyEndHom_of_conformal K _ _
            (LeftSymmetricConformalAlgebra.lprod_partial_right v),
          _root_.map_pow (substPartial K _), hp_free,
          evalMapAt_polyEndHom_of_conformal K _ _ f.map_partial,
          _root_.map_pow (substPartial K _), hp_free]
      rw [hc1, hc2, hc3]
  rw [hmid, chomSubAdj_inner_pt K A M f v c q hq_free,
    chomSubAdj_inner_pt K A M f v u q hq_free, hthird]
  simp only [_root_.map_add, _root_.map_sub]
  dsimp only [lp, ls, rs, x0, x1, x2]
  abel

/-- $\mathrm{CHom}(A, M)$ as a $g(A)$-module (Lemma 3.11 of `arXiv:2210.00466`,
`main.tex:321-348`). -/
instance ConformalLinearMap.instSubAdjLieConformalModule [Module.Finite K[X] A] :
    LieConformalModule K (SubAdjacentLie A) (ConformalLinearMap K A M) where
  lsmul := chomSubAdjLsmul K A M
  lsmul_partial_left x f := by
    have hx : ((Polynomial.X : K[X]) • x).val = (Polynomial.X : K[X]) • x.val := rfl
    change (chomSubAdjActionAux K A M ((Polynomial.X : K[X]) • x.val)).toLinearMap f =
      -((Polynomial.X : K[X]) • (chomSubAdjActionAux K A M x.val).toLinearMap f)
    rw [LinearMap.map_smul]
    exact (chomSubAdjActionAux K A M x.val).partial_smul_apply f
  lsmul_partial_right x f := by exact (chomSubAdjActionAux K A M x.val).map_partial f
  lsmul_bracket x y f := by
    let a := x.val
    let b := y.val
    let lp := LeftSymmetricConformalAlgebra.lprod (K := K) (A := A)
    let ls := LeftSymmetricConformalModule.lsmul (K := K) (A := A) (M := M)
    let rs := LeftSymmetricConformalModule.rsmul (K := K) (A := A) (M := M)
    let x0 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 1
    let x2 : MvPolynomial (Fin 3) K[X] := MvPolynomial.X 2
    let dX : MvPolynomial (Fin 3) K[X] := MvPolynomial.C Polynomial.X
    refine eq_of_evalMapAt_chomEvalAt_add_three_eq K M _ _ fun c ↦ ?_
    have hchom_anti : ∀ g : ConformalLinearMap K A M,
        chomEvalAt K M c ((Polynomial.X : K[X]) • g) =
          -((Polynomial.X : K[X]) • chomEvalAt K M c g) := fun g ↦ g.partial_smul_apply c
    let lsEvalAtX2 (P : PolynomialModule K M) (Q : MvPolynomial (Fin 3) K ⊗[K] A) :
        MvPolynomial (Fin 3) K ⊗[K] M :=
      P.coeff.sum fun j m₀ ↦
        ((MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ j) •
          evalMapAt K M (Fin 3) (x0 + x1) (ls.flip m₀) Q
    have hlsEvalAtX2_add : ∀ (P : PolynomialModule K M) (Q₁ Q₂ : MvPolynomial (Fin 3) K ⊗[K] A),
        lsEvalAtX2 P (Q₁ + Q₂) = lsEvalAtX2 P Q₁ + lsEvalAtX2 P Q₂ := by
      intro P Q₁ Q₂
      dsimp only [lsEvalAtX2]
      rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [_root_.map_add, smul_add]
    have hlsEvalAtX2_one_tmul : ∀ (P : PolynomialModule K M) (d : A),
        lsEvalAtX2 P (1 ⊗ₜ[K] d) =
          evalMapAt K M (Fin 3) (x0 + x1) (ls d) (evalOnePolyAt K M (Fin 3) x2 P) := by
      intro P d
      induction P using PolynomialModule.induction_linear with
      | zero =>
        dsimp only [lsEvalAtX2]
        rw [PolynomialModule.coeff_zero, Finsupp.sum_zero_index,
          _root_.map_zero (evalOnePolyAt K M (Fin 3) x2),
          _root_.map_zero (evalMapAt K M (Fin 3) (x0 + x1) (ls d))]
      | add P₁ P₂ h₁ h₂ =>
        dsimp only [lsEvalAtX2] at h₁ h₂ ⊢
        rw [PolynomialModule.coeff_add,
          Finsupp.sum_add_index (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp),
          h₁, h₂, _root_.map_add (evalOnePolyAt K M (Fin 3) x2),
          _root_.map_add (evalMapAt K M (Fin 3) (x0 + x1) (ls d))]
      | single j m₀ =>
        dsimp only [lsEvalAtX2]
        rw [PolynomialModule.coeff_single, Finsupp.sum_single_index (by simp),
          evalOnePolyAt_X2_single, evalMapAt_smul, evalMapAt_one_tmul,
          ← evalMapAt_one_tmul K M (Fin 3) (x0 + x1) (ls.flip m₀) d]
        rfl
    have hlsEvalAtX2_polyEndHom : ∀ (P : PolynomialModule K M) (r : MvPolynomial (Fin 3) K[X])
        (k : ℕ) (Q : MvPolynomial (Fin 3) K ⊗[K] A),
        substPartial K (-(x0 + x1)) r = r →
        lsEvalAtX2 P (polyEndHom K A (Fin 3) (r ^ k) Q) =
          polyEndHom K M (Fin 3) (r ^ k) (lsEvalAtX2 P Q) := by
      intro P r k Q hr
      dsimp only [lsEvalAtX2]
      rw [Finsupp.sum, Finsupp.sum, _root_.map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [evalMapAt_polyEndHom_of_anticonformal K _ _
          (fun w ↦ LeftSymmetricConformalModule.lsmul_partial_left w (P.coeff j)),
        _root_.map_pow (substPartial K _), hr,
        ← polyEndHom_map_algebraMap K M (Fin 3) ((MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ j),
        ← polyEndHom_map_algebraMap K M (Fin 3) ((MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ j),
        ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← _root_.map_mul, ← _root_.map_mul, mul_comm]
    let e : A →ₗ[K[X]] SubAdjacentLie A := (SubAdjacentLie.equiv K A).symm.toLinearMap
    have hrhs_Q : ∀ Q : PolynomialModule K A,
        evalMapAt K M (Fin 3) (x0 + x1 + x2) (chomEvalAt K M c)
            (evalMapAt K (ConformalLinearMap K A M) (Fin 3) (x0 + x1)
              ((chomSubAdjLsmul K A M).flip f)
              (evalOnePolyAt K (SubAdjacentLie A) (Fin 3) x0
                (PolynomialModule.map K (e.restrictScalars K) Q))) =
          lsEvalAtX2 (f c) (evalOnePolyAt K A (Fin 3) x0 Q) +
            evalMapAt K M (Fin 3) (x0 + x1 + x2) (rs.flip c)
              (evalMapAt K M (Fin 3) x2 f.toLinearMap (evalOnePolyAt K A (Fin 3) x0 Q)) -
            evalMapAt K M (Fin 3) x2 f.toLinearMap
              (evalMapAt K A (Fin 3) (x0 + x1) (lp.flip c) (evalOnePolyAt K A (Fin 3) x0 Q)) := by
      intro Q
      have hflip_anti : ∀ u : SubAdjacentLie A,
          (chomSubAdjLsmul K A M).flip f ((Polynomial.X : K[X]) • u) =
            -((Polynomial.X : K[X]) • (chomSubAdjLsmul K A M).flip f u) := by
        intro u
        have hu : ((Polynomial.X : K[X]) • u).val = (Polynomial.X : K[X]) • u.val := rfl
        simp only [LinearMap.flip_apply, chomSubAdjLsmul, LinearMap.coe_mk, AddHom.coe_mk,
          hu, LinearMap.map_smul_of_tower]
        exact ((chomSubAdjActionAux K A M) u.val).partial_smul_apply f
      induction Q using PolynomialModule.induction_linear with
      | zero =>
        have h0 : lsEvalAtX2 (f c) 0 = 0 := by
          dsimp only [lsEvalAtX2]
          rw [Finsupp.sum]
          exact Finset.sum_eq_zero fun _ _ ↦ by simp
        simp only [_root_.map_zero, sub_zero, add_zero, h0]
      | add u v hu hv =>
        simp only [_root_.map_add, hu, hv, hlsEvalAtX2_add]; abel
      | single k d =>
        rw [PolynomialModule.map_single,
          evalMapAt_evalOnePolyAt_single_of_anticonformal K (x0 + x1) x0 _ hflip_anti,
          show substPartial K (-(x0 + x1)) x0 = x0 by
            dsimp only [x0, x1]; simp only [substPartial_X],
          evalMapAt_polyEndHom_of_anticonformal K _ _ hchom_anti,
          _root_.map_pow (substPartial K _),
          show substPartial K (-(x0 + x1 + x2)) x0 = x0 by
            dsimp only [x0, x1, x2]; simp only [substPartial_X],
          LinearMap.flip_apply]
        change polyEndHom K M (Fin 3) (x0 ^ k)
          (evalMapAt K M (Fin 3) (x0 + x1 + x2) (chomEvalAt K M c)
            (evalOnePolyAt K (ConformalLinearMap K A M) (Fin 3) (x0 + x1)
              (chomSubAdjLsmul K A M ⟨d⟩ f))) = _
        rw [chomSubAdjLsmul_eval K A M (x0 + x1 + x2) (x0 + x1)
            (fun ξ ↦ by dsimp only [x0, x1, x2]; simp)
            (fun ξ ↦ by dsimp only [x0, x1]; simp) ⟨d⟩ f c,
          show x0 + x1 + x2 - (x0 + x1) = x2 by dsimp only [x0, x1, x2]; ring,
          _root_.map_sub, _root_.map_add, evalOnePolyAt_single]
        have hr1 :
            polyEndHom K M (Fin 3) (x0 ^ k)
                (evalMapAt K M (Fin 3) (x0 + x1) (ls d) (evalOnePolyAt K M (Fin 3) x2 (f c))) =
              lsEvalAtX2 (f c) (polyEndHom K A (Fin 3) (x0 ^ k) (1 ⊗ₜ[K] d)) := by
          rw [← hlsEvalAtX2_one_tmul, hlsEvalAtX2_polyEndHom (f c) x0 k _ (by
            dsimp only [x0]; simp)]
        have hx0 : ∀ ξ : MvPolynomial (Fin 3) K[X], substPartial K ξ x0 = x0 :=
          fun ξ ↦ substPartial_X K ξ 0
        have hr2 :
            polyEndHom K M (Fin 3) (x0 ^ k)
                (evalMapAt K M (Fin 3) (x0 + x1 + x2) (rs.flip c)
                  (evalOnePolyAt K M (Fin 3) x2 (f d))) =
              evalMapAt K M (Fin 3) (x0 + x1 + x2) (rs.flip c)
                (evalMapAt K M (Fin 3) x2 f.toLinearMap
                  (polyEndHom K A (Fin 3) (x0 ^ k) (1 ⊗ₜ[K] d))) := by
          rw [← ConformalLinearMap.toLinearMap_apply f d,
            ← evalMapAt_one_tmul K M (Fin 3) x2 f.toLinearMap d,
            evalMapAt_polyEndHom_of_conformal K _ _ f.map_partial,
            _root_.map_pow (substPartial K _), hx0,
            evalMapAt_polyEndHom_of_anticonformal K _ _
              (rsmul_flip_partial K A M _),
            _root_.map_pow (substPartial K _), hx0]
        have hr3 :
            polyEndHom K M (Fin 3) (x0 ^ k)
                (evalMapAt K M (Fin 3) x2 f.toLinearMap
                  (evalOnePolyAt K A (Fin 3) (x0 + x1) (lp d c))) =
              evalMapAt K M (Fin 3) x2 f.toLinearMap
                (evalMapAt K A (Fin 3) (x0 + x1) (lp.flip c)
                  (polyEndHom K A (Fin 3) (x0 ^ k) (1 ⊗ₜ[K] d))) := by
          rw [← LinearMap.flip_apply lp d c,
            ← evalMapAt_one_tmul K A (Fin 3) (x0 + x1) (lp.flip c) d,
            evalMapAt_polyEndHom_of_anticonformal K _ _
              (lprod_flip_partial K A _),
            _root_.map_pow (substPartial K _), hx0,
            evalMapAt_polyEndHom_of_conformal K _ _ f.map_partial,
            _root_.map_pow (substPartial K _), hx0]
        rw [hr1, hr2, hr3]
    have hrhs_br :
        evalMapAt K M (Fin 3) (x0 + x1 + x2) (chomEvalAt K M c)
            (embedTwoToThree K
              (evalMapAt K (ConformalLinearMap K A M) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
                ((chomSubAdjLsmul K A M).flip f)
                (evalOnePolyAt K (SubAdjacentLie A) (Fin 2) (MvPolynomial.X 0)
                  (LieConformalAlgebra.bracket x y)))) =
          evalMapAt K M (Fin 3) (x0 + x1 + x2) (chomEvalAt K M c)
            (evalMapAt K (ConformalLinearMap K A M) (Fin 3) (x0 + x1)
              ((chomSubAdjLsmul K A M).flip f)
              (evalOnePolyAt K (SubAdjacentLie A) (Fin 3) x0
                (PolynomialModule.map K (e.restrictScalars K)
                  (lp a b - substNegShift K A (lp b a))))) := by
      simp only [embedTwoToThree_evalMapAt_evalOnePolyAt, _root_.map_add, polySubstAlg_X,
        Fin.castSucc_zero, Fin.castSucc_one]; rfl
    have ha_val : x = ⟨a⟩ := rfl
    have hb_val : y = ⟨b⟩ := rfl
    rw [hrhs_br, hrhs_Q]
    simp only [_root_.map_sub, evalOnePolyAt_substNegShift, embedTwoToThree_evalMapAt_evalOnePolyAt,
      polySubstAlg_X, Fin.castSucc_zero, Fin.castSucc_one]
    rw [ha_val, hb_val,
      chomSubAdj_lhs_step K A M f a b c x0 x1
        (fun ξ ↦ by dsimp only [x0]; simp) (fun ξ ↦ by dsimp only [x1]; simp) rfl,
      chomSubAdj_lhs_step K A M f b a c x1 x0
        (fun ξ ↦ by dsimp only [x1]; simp) (fun ξ ↦ by dsimp only [x0]; simp) (add_comm x1 x0)]
    have hflip_ls :
        lsEvalAtX2 (f c) (evalOnePolyAt K A (Fin 3) (-dX - x0) (lp b a)) =
          lsEvalAtX2 (f c) (evalOnePolyAt K A (Fin 3) x1 (lp b a)) := by
      dsimp only [lsEvalAtX2]
      rw [Finsupp.sum, Finsupp.sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      have hid := polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K MvPolynomial.X
        (x0 + x1) (-dX - x0) (x0 + x1) x1 (ls.flip ((f c).coeff j))
        (fun w ↦ LeftSymmetricConformalModule.lsmul_partial_left w ((f c).coeff j))
        (by dsimp only [x0, x1]; simp)
        (by
          dsimp only [x0, x1, dX]
          simp only [_root_.map_add, _root_.map_sub, _root_.map_neg, substPartial_C_X,
            substPartial_X, polySubstAlg_X]; ring)
        (lp b a)
      simpa only [polySubst_X] using hid
    have hflip_rs :
        evalMapAt K M (Fin 3) (x0 + x1 + x2) (rs.flip c)
            (evalMapAt K M (Fin 3) x2 f.toLinearMap
              (evalOnePolyAt K A (Fin 3) (-dX - x0) (lp b a))) =
          evalMapAt K M (Fin 3) (x0 + x1 + x2) (rs.flip c)
            (evalMapAt K M (Fin 3) x2 f.toLinearMap (evalOnePolyAt K A (Fin 3) x1 (lp b a))) := by
      induction (lp b a) using PolynomialModule.induction_linear with
      | zero => simp
      | add u v hu hv => simp only [_root_.map_add, hu, hv]
      | single k d =>
        rw [evalOnePolyAt_single, evalOnePolyAt_single,
          evalMapAt_polyEndHom_of_conformal K _ _ f.map_partial,
          evalMapAt_polyEndHom_of_conformal K _ _ f.map_partial,
          evalMapAt_polyEndHom_of_anticonformal K _ _
            (rsmul_flip_partial K A M _),
          evalMapAt_polyEndHom_of_anticonformal K _ _
            (rsmul_flip_partial K A M _)]
        congr 2
        dsimp only [dX, x0, x1, x2]
        simp only [_root_.map_pow, _root_.map_add, _root_.map_sub, _root_.map_neg,
          substPartial_C_X, substPartial_X]
        congr 1; ring
    have hflip_lp :
        evalMapAt K A (Fin 3) (x0 + x1) (lp.flip c)
            (evalOnePolyAt K A (Fin 3) (-dX - x0) (lp b a)) =
          evalMapAt K A (Fin 3) (x0 + x1) (lp.flip c)
            (evalOnePolyAt K A (Fin 3) x1 (lp b a)) := by
      have hid := polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K MvPolynomial.X
        (x0 + x1) (-dX - x0) (x0 + x1) x1 (lp.flip c)
        (lprod_flip_partial K A _)
        (by dsimp only [x0, x1]; simp)
        (by
          dsimp only [x0, x1, dX]
          simp only [_root_.map_add, _root_.map_sub, _root_.map_neg, substPartial_C_X,
            substPartial_X, polySubstAlg_X]; ring)
        (lp b a)
      simpa only [polySubst_X] using hid
    have hlsEvalAtX2_sub : ∀ (P : PolynomialModule K M) (Q₁ Q₂ : MvPolynomial (Fin 3) K ⊗[K] A),
        lsEvalAtX2 P (Q₁ - Q₂) = lsEvalAtX2 P Q₁ - lsEvalAtX2 P Q₂ := by
      intro P Q₁ Q₂
      dsimp only [lsEvalAtX2]
      rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [_root_.map_sub (evalMapAt K M (Fin 3) (x0 + x1) (ls.flip _)), smul_sub]
    dsimp only [dX] at hflip_ls hflip_rs hflip_lp
    rw [hlsEvalAtX2_sub, hflip_ls, hflip_rs, hflip_lp]
    have hass_alg := congrArg
      (fun v ↦ evalMapAt K M (Fin 3) x2 f.toLinearMap (embedTwoToThree K v))
      (LeftSymmetricConformalAlgebra.lprod_assoc_symm (K := K) a b c)
    simp only [_root_.map_sub, embedTwoToThree_evalMapAt_evalOnePolyAt, _root_.map_add,
      polySubstAlg_X, Fin.castSucc_zero, Fin.castSucc_one] at hass_alg
    have hass_mod :
        evalMapAt K M (Fin 3) x0 (ls a)
            (evalMapAt K M (Fin 3) x1 (ls b) (evalOnePolyAt K M (Fin 3) x2 (f c))) -
          evalMapAt K M (Fin 3) x1 (ls b)
            (evalMapAt K M (Fin 3) x0 (ls a) (evalOnePolyAt K M (Fin 3) x2 (f c))) =
          lsEvalAtX2 (f c) (evalOnePolyAt K A (Fin 3) x0 (lp a b)) -
            lsEvalAtX2 (f c) (evalOnePolyAt K A (Fin 3) x1 (lp b a)) := by
      induction (f c) using PolynomialModule.induction_linear with
      | zero =>
        have h0 : ∀ Q, lsEvalAtX2 0 Q = 0 := fun Q ↦ by
          dsimp only [lsEvalAtX2]; rw [PolynomialModule.coeff_zero, Finsupp.sum_zero_index]
        simp [h0]
      | add P₁ P₂ h₁ h₂ =>
        have hadd : ∀ Q, lsEvalAtX2 (P₁ + P₂) Q = lsEvalAtX2 P₁ Q + lsEvalAtX2 P₂ Q := fun Q ↦ by
          dsimp only [lsEvalAtX2]
          rw [PolynomialModule.coeff_add,
            Finsupp.sum_add_index (fun _ _ ↦ by simp [evalMapAt_zero_left])
              (fun _ _ _ _ ↦ by simp [evalMapAt_add_left, smul_add])]
        simp only [_root_.map_add, hadd]
        rw [← sub_add_sub_comm, h₁, h₂]; abel
      | single j m₀ =>
        have hs : ∀ Q, lsEvalAtX2 (PolynomialModule.single K j m₀) Q =
            ((MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ j) •
              evalMapAt K M (Fin 3) (x0 + x1) (ls.flip m₀) Q := fun Q ↦ by
          dsimp only [lsEvalAtX2]
          rw [PolynomialModule.coeff_single,
            Finsupp.sum_single_index (by simp [evalMapAt_zero_left])]
        rw [hs, hs, evalOnePolyAt_X2_single, evalMapAt_smul, evalMapAt_smul, evalMapAt_smul,
          evalMapAt_smul, ← smul_sub, ← smul_sub]
        congr 1
        have hm := congrArg (embedTwoToThree K)
          (LeftSymmetricConformalModule.lsmul_assoc_symm (K := K) a b m₀)
        simp only [_root_.map_sub, embedTwoToThree_evalMapAt_evalOnePolyAt, _root_.map_add,
          polySubstAlg_X, Fin.castSucc_zero, Fin.castSucc_one] at hm
        rw [evalMapAt_one_tmul, evalMapAt_one_tmul]
        dsimp only [lp, ls, x0, x1]
        rw [← sub_eq_zero, ← sub_eq_zero.mpr hm.symm]
        abel
    have hmix_ac := chomSubAdj_mixed_helper K A M a c x0 x1
      (fun ξ ↦ by dsimp only [x0]; simp) (fun ξ ↦ by dsimp only [x1]; simp) (f b)
    have hmix_bc :
        evalMapAt K M (Fin 3) x1 (ls b)
            (evalMapAt K M (Fin 3) (x0 + x2) (rs.flip c) (evalOnePolyAt K M (Fin 3) x2 (f a))) -
          evalMapAt K M (Fin 3) (x0 + x1 + x2) (rs.flip c)
            (evalMapAt K M (Fin 3) x1 (ls b) (evalOnePolyAt K M (Fin 3) x2 (f a))) =
          chomSubAdjRsPolyAt K A M (x0 + x2) (f a)
              (evalOnePolyAt K A (Fin 3) x1 (lp b c)) -
            evalMapAt K M (Fin 3) (x0 + x1 + x2) (rs.flip c)
              (evalMapAt K M (Fin 3) (x0 + x2) (rs.flip b)
                (evalOnePolyAt K M (Fin 3) x2 (f a))) := by
      have h := chomSubAdj_mixed_helper K A M b c x1 x0
        (fun ξ ↦ by dsimp only [x1]; simp) (fun ξ ↦ by dsimp only [x0]; simp) (f a)
      rwa [show x1 + x0 + x2 = x0 + x1 + x2 by dsimp only [x0, x1, x2]; ring] at h
    have hass_alg' :
        evalMapAt K M (Fin 3) x2 f.toLinearMap
            (evalMapAt K A (Fin 3) (x0 + x1) (lp.flip c) (evalOnePolyAt K A (Fin 3) x0 (lp a b))) -
          evalMapAt K M (Fin 3) x2 f.toLinearMap
            (evalMapAt K A (Fin 3) x0 (lp a) (evalOnePolyAt K A (Fin 3) x1 (lp b c))) =
          evalMapAt K M (Fin 3) x2 f.toLinearMap
            (evalMapAt K A (Fin 3) (x0 + x1) (lp.flip c) (evalOnePolyAt K A (Fin 3) x1 (lp b a))) -
          evalMapAt K M (Fin 3) x2 f.toLinearMap
            (evalMapAt K A (Fin 3) x1 (lp b) (evalOnePolyAt K A (Fin 3) x0 (lp a c))) :=
      hass_alg
    have h0_alg := sub_eq_zero.mpr hass_alg'
    have h0_mod := sub_eq_zero.mpr hass_mod
    have h0_ac := sub_eq_zero.mpr hmix_ac
    have h0_bc := sub_eq_zero.mpr hmix_bc
    dsimp only [lp, ls, rs, x0, x1, x2] at h0_alg h0_mod h0_ac h0_bc ⊢
    have hsum0 :=
      congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h0_alg h0_mod) h0_ac) h0_bc
    simp only [add_zero, sub_zero] at hsum0
    rw [← sub_eq_zero, ← hsum0]
    abel

end ChomSubAdjModule

end Papers.arxiv_2210_00466
