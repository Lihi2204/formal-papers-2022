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

public import Papers.arxiv_2210_00466.LeftSymmComplex
public import Papers.arxiv_2210_00466.TStarExtensionEquiv

/-!
# Left-Symmetric Conformal Cohomology Complex ($\delta^2 = 0$) and Cohomology Isomorphism

This module completes Section 3.2 of Zhao and Hou (*The cohomology of left-symmetric conformal
algebra and its applications*, `arXiv:2210.00466`, `main.tex:430-447`) under standard Lean axioms:

1. **Degree-$2$ cocycle identification and $\delta^2 = 0$ (Theorem 3.13)**:
   `leftSymmCoboundary_one_eq_zero_iff`, `isLeftSymmModuleTwoCocycle_leftSymmModuleCoboundaryOne`,
   `leftSymmCoboundary_comp_zero`, `leftSymmCoboundary_comp_leftSymmCoboundary`, and
   `leftSymmCoboundary_comp_succ`.
2. **Cohomology spaces $H^*(A, M)$ and Section 4–6 bridges**:
   `LeftSymmCocycle`, `LeftSymmCohomologyOne`, `LeftSymmCoboundarySubmodule`, `LeftSymmCohomology`,
   `mem_leftSymmCocycle_zero_iff_isModuleOneCocycle`, and `leftSymmSecondCohomologyEquiv`.
3. **Cohomology isomorphism with the sub-adjacent Lie conformal algebra (Proposition 3.14)**:
   - Unconditionally for finitely generated $A$ in degrees $n = m + 3 \ge 3$:
     `lieCohomologyEquivLeftSymmCohomology`.
   - Under `[Module.Free K[X] A]` in degrees $n = 1, 2$ via `phiZeroEquiv` and
     `cochainPhi_lieCoboundaryZero`:
     `lieCohomologyZeroEquivLeftSymmCohomologyOne` and `lieCohomologyOneEquivLeftSymmCohomologyTwo`.
   - Non-vacuous intended-domain instantiation on `RankOneLeftSymm ℚ`:
     `rankOneLeftSymm_cohomology_iso`.

## Main declarations

- `Papers.«arxiv-2210.00466».leftSymmCoboundary_one_eq_zero_iff`,
  `Papers.«arxiv-2210.00466».leftSymmCoboundary_comp_succ`
- `Papers.«arxiv-2210.00466».LeftSymmCocycle`,
  `Papers.«arxiv-2210.00466».LeftSymmCohomologyOne`,
  `Papers.«arxiv-2210.00466».LeftSymmCohomology`,
  `Papers.«arxiv-2210.00466».leftSymmSecondCohomologyEquiv`
- `Papers.«arxiv-2210.00466».lieCohomologyEquivLeftSymmCohomology`,
  `Papers.«arxiv-2210.00466».lieCohomologyZeroEquivLeftSymmCohomologyOne`,
  `Papers.«arxiv-2210.00466».lieCohomologyOneEquivLeftSymmCohomologyTwo`,
  `Papers.«arxiv-2210.00466».rankOneLeftSymm_cohomology_iso`
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section ComplexTheorem313

variable {K A M : Type*} [CommRing K]
  [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
  [LeftSymmetricConformalAlgebra K A]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
  [LeftSymmetricConformalModule K A M]

private lemma extendMvPoly_comp_evalOnePolyAt {σ N : Type*} [AddCommGroup N] [Module K N]
    (q : MvPolynomial σ K[X]) (G : N →ₗ[K] PolynomialModule K M)
    (w : MvPolynomial σ K ⊗[K] N) :
    extendMvPoly K ((evalOnePolyAt K M σ q).comp G) w = evalMapAt K M σ q G w := by
  induction w using TensorProduct.inductionOn with
  | tmul r n => simp [extendMvPoly_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma evalMapAt_evalOnePolyAt_substPartial_of_anti {σ N : Type*}
    [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
    (p q : MvPolynomial σ K[X]) (hp : ∀ ξ : MvPolynomial σ K[X], substPartial K ξ p = p)
    (G : N →ₗ[K] PolynomialModule K M)
    (hG : ∀ n, G ((Polynomial.X : K[X]) • n) = -((Polynomial.X : K[X]) • G n))
    (P : PolynomialModule K N) :
    evalMapAt K M σ p G (evalOnePolyAt K N σ q P) =
      evalMapAt K M σ p G (evalOnePolyAt K N σ (substPartial K (-p) q) P) := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single k n =>
    rw [evalMapAt_evalOnePolyAt_single_of_anticonformal K p q G hG,
      evalMapAt_evalOnePolyAt_single_of_anticonformal K p (substPartial K (-p) q) G hG]
    congr 3
    refine eq_comm.mp ?_
    induction q using MvPolynomial.induction_on with
    | C f =>
      simp only [substPartial_C]
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ => rw [_root_.map_add, _root_.map_add, h₁, h₂]
      | monomial d c =>
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap,
          _root_.map_mul, AlgHom.commutes, _root_.map_pow, Polynomial.aeval_X, _root_.map_neg,
          hp (-p)]
    | add q₁ q₂ h₁ h₂ => rw [_root_.map_add, _root_.map_add, h₁, h₂]
    | mul_X q s h => rw [_root_.map_mul, _root_.map_mul, substPartial_X, substPartial_X, h]

private lemma evalMapAt_comp_left_evalOnePolyAt {σ N : Type*}
    [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
    (h : N →ₗ[K[X]] M) (p q : MvPolynomial σ K[X]) (F : M →ₗ[K] PolynomialModule K M)
    (P : PolynomialModule K N) :
    evalMapAt K M σ p (F.comp (h.restrictScalars K)) (evalOnePolyAt K N σ q P) =
      evalMapAt K M σ p F
        (evalOnePolyAt K M σ q (PolynomialModule.map K (h.restrictScalars K) P)) := by
  have h1 := evalMapAt_lTensor K (h.restrictScalars K) (LinearMap.id : M →ₗ[K[X]] M) p
    (F.comp (h.restrictScalars K)) F (fun x ↦ by
      change PolynomialModule.map K LinearMap.id (F (h x)) = F (h x)
      exact polyMod_map_id (F (h x))) (evalOnePolyAt K N σ q P)
  simp only [LinearMap.restrictScalars_id, LinearMap.lTensor_id, LinearMap.id_apply,
    evalOnePolyAt_map] at h1
  exact h1

private lemma lTensor_evalMapAt_linear {σ N : Type*}
    [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
    (h : N →ₗ[K[X]] M) (p : MvPolynomial σ K[X]) (F : N →ₗ[K] PolynomialModule K N)
    (v : MvPolynomial σ K ⊗[K] N) :
    LinearMap.lTensor (MvPolynomial σ K) (h.restrictScalars K) (evalMapAt K N σ p F v) =
      evalMapAt K M σ p ((PolynomialModule.map K (h.restrictScalars K)).comp F) v := by
  have h1 := evalMapAt_lTensor K (LinearMap.id : N →ₗ[K] N) h p F
    ((PolynomialModule.map K (h.restrictScalars K)).comp F) (fun _ ↦ rfl) v
  simpa only [LinearMap.lTensor_id, LinearMap.id_apply] using h1

private lemma extendMvPoly_lTensor {σ N₁ N₂ M' : Type*} [AddCommGroup N₁] [Module K N₁]
    [AddCommGroup N₂] [Module K N₂] [AddCommGroup M'] [Module K M']
    (F : N₂ →ₗ[K] (MvPolynomial σ K ⊗[K] M')) (h : N₁ →ₗ[K] N₂)
    (w : MvPolynomial σ K ⊗[K] N₁) :
    extendMvPoly K F (LinearMap.lTensor (MvPolynomial σ K) h w) =
      extendMvPoly K (F.comp h) w := by
  induction w using TensorProduct.inductionOn with
  | tmul q n => simp
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma leftSymmCoboundary_one_apply [Module.Finite K[X] A]
    (η : LeftSymmCochain K A M 1) (x y z : A) :
    let ω := leftSymmCochainTwoEquiv K A M η
    leftSymmCoboundary K A M 1 η ![x, y, z] =
      (evalMapAt K M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (ω.toBilin.flip z)
          (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1)
            (LeftSymmetricConformalAlgebra.lprod y x)) +
        evalMapAt K M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
          (LeftSymmetricConformalModule.rsmul.flip z)
          (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1) (ω y x)) -
        evalMapAt K M (Fin 2) (MvPolynomial.X 1) (ω y)
          (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0)
            (LeftSymmetricConformalAlgebra.lprod x z)) -
        evalMapAt K M (Fin 2) (MvPolynomial.X 1) (LeftSymmetricConformalModule.lsmul y)
          (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 0) (ω x z))) -
      (evalMapAt K M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (ω.toBilin.flip z)
          (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0)
            (LeftSymmetricConformalAlgebra.lprod x y)) +
        evalMapAt K M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
          (LeftSymmetricConformalModule.rsmul.flip z)
          (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 0) (ω x y)) -
        evalMapAt K M (Fin 2) (MvPolynomial.X 0) (ω x)
          (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1)
            (LeftSymmetricConformalAlgebra.lprod y z)) -
        evalMapAt K M (Fin 2) (MvPolynomial.X 0) (LeftSymmetricConformalModule.lsmul x)
          (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1) (ω y z))) := by
  intro ω
  let γ := (cochainPhiEquiv K A M 0).symm η
  let g := lieCochainOneEquiv K (SubAdjacentLie A) (ConformalLinearMap K A M) γ
  have hγ : cochainPhi K A M 0 γ = η := cochainPhi_cochainPhiEquiv_symm K A M 0 η
  have hγ_val : ∀ r : Fin 1 → SubAdjacentLie A, γ r = 1 ⊗ₜ[K] g (r 0) := fun r ↦ by
    have h := congrFun (congrArg DFunLike.coe
      ((lieCochainOneEquiv K (SubAdjacentLie A) (ConformalLinearMap K A M)).symm_apply_apply γ)) r
    rw [lieCochainOneEquiv_symm_apply] at h
    exact h.symm
  have hg_eq : ∀ u v : A, g ((SubAdjacentLie.equiv K A).symm u) v = ω u v := by
    intro u v
    have heval := congrFun (congrArg DFunLike.coe hγ) ![u, v]
    rw [cochainPhi_apply, cochainPhiFun_def] at heval
    have hsum1 : (∑ i : Fin 1, (MvPolynomial.X i : MvPolynomial (Fin 1) K[X])) = MvPolynomial.X 0 :=
      Fin.sum_univ_one _
    have harg0 : (fun r : Fin 1 ↦ (SubAdjacentLie.equiv K A).symm (![u, v] r.castSucc)) =
        ![(SubAdjacentLie.equiv K A).symm u] := by
      ext r; fin_cases r; rfl
    have hlast1 : (![u, v] (Fin.last (0 + 1))) = v := rfl
    rw [hsum1, harg0, hγ_val, Matrix.cons_val_zero, polySubst_one_tmul, evalMapAt_one_tmul,
      hlast1, chomEvalAt_apply, ← evalOnePolyAt_leftSymmCochainTwoEquiv K A M η u v] at heval
    exact evalOnePolyAt_X_injective K M (Fin 1) 0 heval
  have hg_lin : ∀ u : A, (g ((SubAdjacentLie.equiv K A).symm u)).toLinearMap = ω u := fun u ↦
    LinearMap.ext fun v ↦ hg_eq u v
  let x0 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 1
  let dX : MvPolynomial (Fin 2) K[X] := MvPolynomial.C Polynomial.X
  let dX1 : MvPolynomial (Fin 1) K[X] := MvPolynomial.C Polynomial.X
  let f : Fin 1 → MvPolynomial (Fin 2) K[X] := fun j ↦ MvPolynomial.X j.castSucc
  let u : Fin 2 → SubAdjacentLie A :=
    fun r ↦ (SubAdjacentLie.equiv K A).symm (![x, y, z] r.castSucc)
  have hu0 : u 0 = (SubAdjacentLie.equiv K A).symm x := rfl
  have hu1 : u 1 = (SubAdjacentLie.equiv K A).symm y := rfl
  have hx01_free : ∀ ξ : MvPolynomial (Fin 2) K[X], substPartial K ξ (x0 + x1) = x0 + x1 :=
    fun ξ ↦ by dsimp only [x0, x1]; simp only [map_add, substPartial_X]
  have hx0_free : ∀ ξ : MvPolynomial (Fin 2) K[X], substPartial K ξ x0 = x0 :=
    fun ξ ↦ by dsimp only [x0]; simp only [substPartial_X]
  have hx1_free : ∀ ξ : MvPolynomial (Fin 2) K[X], substPartial K ξ x1 = x1 :=
    fun ξ ↦ by dsimp only [x1]; simp only [substPartial_X]
  have hf_X0 : polySubstAlg K f (MvPolynomial.X 0) = x0 := by simp [f, x0]
  have hf_neg : polySubstAlg K f (-dX1 - MvPolynomial.X 0) = -dX - x0 := by
    simp [f, x0, dX, dX1]
  have hc0 : cochainSpectralCoord K 1 (0 : Fin 2) = MvPolynomial.X 0 :=
    cochainSpectralCoord_castSucc K 1 0
  have hc1 : cochainSpectralCoord K 1 (1 : Fin 2) = -dX1 - MvPolynomial.X 0 := by
    change cochainSpectralCoord K 1 (Fin.last 1) = _
    rw [cochainSpectralCoord_last, Fin.sum_univ_one]
  have hlhs : leftSymmCoboundary K A M 1 η ![x, y, z] =
      evalMapAt K M (Fin 2) (x0 + x1) (chomEvalAt K M z)
        (polySubst K (ConformalLinearMap K A M) f
          (lieFaceTerm K (SubAdjacentLie A) (ConformalLinearMap K A M) 0 γ u 0)) +
      evalMapAt K M (Fin 2) (x0 + x1) (chomEvalAt K M z)
        (polySubst K (ConformalLinearMap K A M) f
          (lieFaceTerm K (SubAdjacentLie A) (ConformalLinearMap K A M) 0 γ u 1)) +
      evalMapAt K M (Fin 2) (x0 + x1) (chomEvalAt K M z)
        (polySubst K (ConformalLinearMap K A M) f
          (lieBracketTerm K (SubAdjacentLie A) (ConformalLinearMap K A M) 0 γ u 0 1
            (by decide))) := by
    conv_lhs => rw [← hγ, leftSymmCoboundary_cochainPhi, cochainPhi_apply, cochainPhiFun_def]
    rw [show (∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) K[X])) = x0 + x1 from
        Fin.sum_univ_two _,
      show (![x, y, z] (Fin.last 2)) = z from rfl,
      lieCoboundary_apply, lieCoboundaryFun_def, Fin.sum_univ_two, sum_fin2_lt]
    simp only [map_add]
    rfl
  have hpiece1 :
      evalMapAt K M (Fin 2) (x0 + x1) (chomEvalAt K M z)
          (polySubst K (ConformalLinearMap K A M) f
            (lieFaceTerm K (SubAdjacentLie A) (ConformalLinearMap K A M) 0 γ u 0)) =
        evalMapAt K M (Fin 2) x0 (LeftSymmetricConformalModule.lsmul x)
            (evalOnePolyAt K M (Fin 2) x1 (ω y z)) +
          evalMapAt K M (Fin 2) (x0 + x1) (LeftSymmetricConformalModule.rsmul.flip z)
            (evalOnePolyAt K M (Fin 2) x1 (ω y x)) -
          evalMapAt K M (Fin 2) x1 (ω y)
            (evalOnePolyAt K A (Fin 2) x0 (LeftSymmetricConformalAlgebra.lprod x z)) := by
    rw [lieFaceTerm_def, Fin.val_zero, pow_zero, one_smul, hc0, hγ_val, polySubst_one_tmul,
      evalMapAt_one_tmul, polySubst_evalOnePolyAt, hf_X0,
      show (u ∘ (0 : Fin 2).succAbove) 0 = u 1 from rfl]
    change evalMapAt K M (Fin 2) (x0 + x1) (chomEvalAt K M z)
        (evalOnePolyAt K (ConformalLinearMap K A M) (Fin 2) x0
          (chomSubAdjLsmul K A M (u 0) (g (u 1)))) = _
    rw [chomSubAdjLsmul_eval K A M (x0 + x1) x0 hx01_free hx0_free (u 0) (g (u 1)) z,
      hu0, hu1, hg_eq, hg_eq, hg_lin, show x0 + x1 - x0 = x1 by dsimp only [x0, x1]; ring]
    rfl
  have hpiece2 :
      evalMapAt K M (Fin 2) (x0 + x1) (chomEvalAt K M z)
          (polySubst K (ConformalLinearMap K A M) f
            (lieFaceTerm K (SubAdjacentLie A) (ConformalLinearMap K A M) 0 γ u 1)) =
        -(evalMapAt K M (Fin 2) x1 (LeftSymmetricConformalModule.lsmul y)
            (evalOnePolyAt K M (Fin 2) x0 (ω x z)) +
          evalMapAt K M (Fin 2) (x0 + x1) (LeftSymmetricConformalModule.rsmul.flip z)
            (evalOnePolyAt K M (Fin 2) x0 (ω x y)) -
          evalMapAt K M (Fin 2) x0 (ω x)
            (evalOnePolyAt K A (Fin 2) x1 (LeftSymmetricConformalAlgebra.lprod y z))) := by
    rw [lieFaceTerm_def, Fin.val_one, pow_one, neg_smul, one_smul, hc1, hγ_val,
      polySubst_one_tmul, evalMapAt_one_tmul, map_neg, polySubst_evalOnePolyAt, hf_neg, map_neg,
      show (u ∘ (1 : Fin 2).succAbove) 0 = u 0 from rfl]
    change -evalMapAt K M (Fin 2) (x0 + x1) (chomEvalAt K M z)
        (evalOnePolyAt K (ConformalLinearMap K A M) (Fin 2) (-dX - x0)
          (chomSubAdjLsmul K A M (u 1) (g (u 0)))) = _
    rw [evalMapAt_chomEvalAt_evalOnePolyAt_substPartial K A M (x0 + x1) (-dX - x0) hx01_free z,
      show substPartial K (-(x0 + x1)) (-dX - x0) = x1 by
        dsimp only [x0, x1, dX]
        simp only [map_sub, map_neg, substPartial_C_X, substPartial_X]; ring,
      chomSubAdjLsmul_eval K A M (x0 + x1) x1 hx01_free hx1_free (u 1) (g (u 0)) z,
      hu0, hu1, hg_eq, hg_eq, hg_lin, show x0 + x1 - x1 = x0 by dsimp only [x0, x1]; ring]
    rfl
  have hpiece3 :
      evalMapAt K M (Fin 2) (x0 + x1) (chomEvalAt K M z)
          (polySubst K (ConformalLinearMap K A M) f
            (lieBracketTerm K (SubAdjacentLie A) (ConformalLinearMap K A M) 0 γ u 0 1
              (by decide))) =
        evalMapAt K M (Fin 2) (x0 + x1) (ω.toBilin.flip z)
            (evalOnePolyAt K A (Fin 2) x1 (LeftSymmetricConformalAlgebra.lprod y x)) -
          evalMapAt K M (Fin 2) (x0 + x1) (ω.toBilin.flip z)
            (evalOnePolyAt K A (Fin 2) x0 (LeftSymmetricConformalAlgebra.lprod x y)) := by
    let G : A →ₗ[K] ConformalLinearMap K A M :=
      (g.restrictScalars K).comp ((SubAdjacentLie.equiv K A).symm.toLinearMap.restrictScalars K)
    have hbr_eq : LieConformalAlgebra.bracket (u 0) (u 1) =
        PolynomialModule.map K ((SubAdjacentLie.equiv K A).symm.toLinearMap.restrictScalars K)
          (LeftSymmetricConformalAlgebra.lprod x y -
            substNegShift K A (LeftSymmetricConformalAlgebra.lprod y x)) := by
      change PolynomialModule.map K
          ((SubAdjacentLie.equiv K A).symm.toLinearMap.restrictScalars K)
          (SubAdjacentLie.subAdjBracket K A (u 0).val (u 1).val) = _
      rw [SubAdjacentLie.subAdjBracket_apply]; rfl
    have htail :
        (lieBracketTailMap K (SubAdjacentLie A) (ConformalLinearMap K A M) 0 γ u 0 1
            (by decide)).comp
          ((SubAdjacentLie.equiv K A).symm.toLinearMap.restrictScalars K) =
          (LinearMap.lTensor (MvPolynomial (Fin 1) K) G).comp
            (TensorProduct.mk K (MvPolynomial (Fin 1) K) A 1) := by
      ext w
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, lieBracketTailMap_apply,
        hγ_val, Fin.cons_zero, polySubst_one_tmul, TensorProduct.mk_apply,
        LinearMap.lTensor_tmul, G]
    have hlt_ext : ∀ w : MvPolynomial (Fin 1) K ⊗[K] A,
        extendMvPoly K
            ((lieBracketTailMap K (SubAdjacentLie A) (ConformalLinearMap K A M) 0 γ u 0 1
              (by decide)).comp
              ((SubAdjacentLie.equiv K A).symm.toLinearMap.restrictScalars K)) w =
          LinearMap.lTensor (MvPolynomial (Fin 1) K) G w := fun w ↦ by
      rw [htail]
      induction w using TensorProduct.inductionOn with
      | tmul q a =>
        simp [extendMvPoly_tmul, smul_tmul', smul_eq_mul, G]
      | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    have hlT_eval : ∀ (P : PolynomialModule K A),
        evalMapAt K M (Fin 2) (x0 + x1) (chomEvalAt K M z)
            (polySubst K (ConformalLinearMap K A M) f
              (LinearMap.lTensor (MvPolynomial (Fin 1) K) G
                (evalOnePolyAt K A (Fin 1) (MvPolynomial.X 0) P))) =
          evalMapAt K M (Fin 2) (x0 + x1) (ω.toBilin.flip z)
            (evalOnePolyAt K A (Fin 2) x0 P) := fun P ↦ by
      induction P using PolynomialModule.induction_linear with
      | zero => simp
      | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | single k a =>
        have hx1k : (MvPolynomial.X 0 : MvPolynomial (Fin 1) K[X]) ^ k =
            MvPolynomial.map (algebraMap K K[X])
              ((MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ k) := by simp
        have hx2k : x0 ^ k =
            MvPolynomial.map (algebraMap K K[X])
              ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ k) := by
          dsimp only [x0]; simp
        have hsubk : MvPolynomial.aeval f ((MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ k) =
            MvPolynomial.map (algebraMap K K[X])
              ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ k) := by
          simp only [map_pow, MvPolynomial.aeval_X, f, Fin.castSucc_zero,
            MvPolynomial.map_X, Polynomial.algebraMap_eq]
        rw [evalOnePolyAt_single, hx1k, polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul,
          mul_one, LinearMap.lTensor_tmul, polySubst_tmul, hsubk, polyEndHom_map_algebraMap,
          smul_tmul', smul_eq_mul, mul_one, evalMapAt_tmul, evalOnePolyAt_single, hx2k,
          polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul, mul_one, evalMapAt_tmul,
          chomEvalAt_apply]
        dsimp only [G]
        congr 2
        exact hg_eq a z
    have hpow1 : (-1 : ℤ) ^ ((0 : Fin 2).val + (1 : Fin 2).val) = -1 := by decide
    rw [lieBracketTerm_def, hpow1, neg_smul, one_smul, hc0, hbr_eq,
      ← evalOnePolyAt_map, extendMvPoly_lTensor, hlt_ext, map_sub, map_sub,
      map_neg, map_neg, map_sub, map_sub, hlT_eval, hlT_eval, evalOnePolyAt_substNegShift]
    have hanti_fl : ∀ a : A, ω.toBilin.flip z ((Polynomial.X : K[X]) • a) =
        -((Polynomial.X : K[X]) • ω.toBilin.flip z a) := fun a ↦ by
      simp only [LinearMap.flip_apply, LeftSymmTwoCochain.toBilin_apply,
        LeftSymmTwoCochain.map_partial_left]
    rw [evalMapAt_evalOnePolyAt_substPartial_of_anti (x0 + x1) (-dX - x0) hx01_free
        (ω.toBilin.flip z) hanti_fl,
      show substPartial K (-(x0 + x1)) (-dX - x0) = x1 by
        dsimp only [x0, x1, dX]
        simp only [map_sub, map_neg, substPartial_C_X, substPartial_X]; ring]
    abel
  rw [hlhs, hpiece1, hpiece2, hpiece3]
  dsimp only [x0, x1]
  abel

/-- On any finitely generated $K[\partial]$-module $A$, $\delta_2(\eta) = 0$ if and only if
the corresponding conformal $2$-cochain in `LeftSymmTwoCochain K A M` satisfies the module
$2$-cocycle identity `IsLeftSymmModuleTwoCocycle`. -/
theorem leftSymmCoboundary_one_eq_zero_iff [Module.Finite K[X] A]
    (η : LeftSymmCochain K A M 1) :
    leftSymmCoboundary K A M 1 η = 0 ↔
      IsLeftSymmModuleTwoCocycle (leftSymmCochainTwoEquiv K A M η) := by
  let ω := leftSymmCochainTwoEquiv K A M η
  constructor
  · intro h0 a b c
    have hfun := congrFun (congrArg DFunLike.coe h0) ![a, b, c]
    rw [LeftSymmCochain.zero_apply, leftSymmCoboundary_one_apply η a b c, sub_eq_zero] at hfun
    exact hfun.symm
  · intro hcoc
    apply LeftSymmCochain.ext
    intro a
    have ha : a = ![a 0, a 1, a 2] := by ext i; fin_cases i <;> rfl
    rw [ha, LeftSymmCochain.zero_apply, leftSymmCoboundary_one_apply η (a 0) (a 1) (a 2),
      sub_eq_zero]
    exact (hcoc (a 0) (a 1) (a 2)).symm

/-- Every module $1$-coboundary $\delta g$ (`leftSymmModuleCoboundaryOne g`) is a module
$2$-cocycle (`IsLeftSymmModuleTwoCocycle`). -/
theorem isLeftSymmModuleTwoCocycle_leftSymmModuleCoboundaryOne (g : A →ₗ[K[X]] M) :
    IsLeftSymmModuleTwoCocycle (leftSymmModuleCoboundaryOne g) := by
  intro a b c
  let ω := leftSymmModuleCoboundaryOne g
  let lp := LeftSymmetricConformalAlgebra.lprod (K := K) (A := A)
  let ls := LeftSymmetricConformalModule.lsmul (K := K) (A := A) (M := M)
  let rs := LeftSymmetricConformalModule.rsmul (K := K) (A := A) (M := M)
  let mg : PolynomialModule K A →ₗ[K] PolynomialModule K M :=
    PolynomialModule.map K (g.restrictScalars K)
  let x0 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 1
  have hω_row : ∀ u : A,
      ω u = (ls u).comp (g.restrictScalars K) + rs (g u) - mg.comp (lp u) := by
    intro u; ext v; simp [ω, ls, rs, mg, lp]
  have hω_flip :
      ω.toBilin.flip c = ls.flip (g c) + (rs.flip c).comp (g.restrictScalars K) -
        mg.comp (lp.flip c) := by
    ext u; simp [ω, ls, rs, mg, lp, add_comm]
  have hlhs_exp :
      evalMapAt K M (Fin 2) (x0 + x1) (ω.toBilin.flip c) (evalOnePolyAt K A (Fin 2) x0 (lp a b)) +
        evalMapAt K M (Fin 2) (x0 + x1) (rs.flip c) (evalOnePolyAt K M (Fin 2) x0 (ω a b)) -
        evalMapAt K M (Fin 2) x0 (ω a) (evalOnePolyAt K A (Fin 2) x1 (lp b c)) -
        evalMapAt K M (Fin 2) x0 (ls a) (evalOnePolyAt K M (Fin 2) x1 (ω b c)) =
      evalMapAt K M (Fin 2) (x0 + x1) (ls.flip (g c)) (evalOnePolyAt K A (Fin 2) x0 (lp a b)) -
        evalMapAt K M (Fin 2) x0 (ls a) (evalOnePolyAt K M (Fin 2) x1 (ls b (g c))) +
      (evalMapAt K M (Fin 2) (x0 + x1) (rs.flip c) (evalOnePolyAt K M (Fin 2) x0 (ls a (g b))) -
        evalMapAt K M (Fin 2) x0 (ls a) (evalOnePolyAt K M (Fin 2) x1 (rs (g b) c))) +
      (evalMapAt K M (Fin 2) (x0 + x1) (rs.flip c) (evalOnePolyAt K M (Fin 2) x0 (rs (g a) b)) -
        evalMapAt K M (Fin 2) x0 (rs (g a)) (evalOnePolyAt K A (Fin 2) x1 (lp b c))) -
      LinearMap.lTensor (MvPolynomial (Fin 2) K) (g.restrictScalars K)
        (evalMapAt K A (Fin 2) (x0 + x1) (lp.flip c) (evalOnePolyAt K A (Fin 2) x0 (lp a b)) -
          evalMapAt K A (Fin 2) x0 (lp a) (evalOnePolyAt K A (Fin 2) x1 (lp b c))) := by
    rw [hω_flip, hω_row a]
    simp only [evalMapAt_sub_left, evalMapAt_add_left, evalMapAt_comp_left_evalOnePolyAt,
      lTensor_evalMapAt_linear, map_sub]
    have h4 : ω b c = ls b (g c) + rs (g b) c - mg (lp b c) :=
      leftSymmModuleCoboundaryOne_apply g b c
    rw [h4]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.coe_restrictScalars, map_sub, map_add]
    abel
  have hrhs_exp :
      evalMapAt K M (Fin 2) (x0 + x1) (ω.toBilin.flip c) (evalOnePolyAt K A (Fin 2) x1 (lp b a)) +
        evalMapAt K M (Fin 2) (x0 + x1) (rs.flip c) (evalOnePolyAt K M (Fin 2) x1 (ω b a)) -
        evalMapAt K M (Fin 2) x1 (ω b) (evalOnePolyAt K A (Fin 2) x0 (lp a c)) -
        evalMapAt K M (Fin 2) x1 (ls b) (evalOnePolyAt K M (Fin 2) x0 (ω a c)) =
      evalMapAt K M (Fin 2) (x0 + x1) (ls.flip (g c)) (evalOnePolyAt K A (Fin 2) x1 (lp b a)) -
        evalMapAt K M (Fin 2) x1 (ls b) (evalOnePolyAt K M (Fin 2) x0 (ls a (g c))) +
      (evalMapAt K M (Fin 2) (x0 + x1) (rs.flip c) (evalOnePolyAt K M (Fin 2) x1 (ls b (g a))) -
        evalMapAt K M (Fin 2) x1 (ls b) (evalOnePolyAt K M (Fin 2) x0 (rs (g a) c))) +
      (evalMapAt K M (Fin 2) (x0 + x1) (rs.flip c) (evalOnePolyAt K M (Fin 2) x1 (rs (g b) a)) -
        evalMapAt K M (Fin 2) x1 (rs (g b)) (evalOnePolyAt K A (Fin 2) x0 (lp a c))) -
      LinearMap.lTensor (MvPolynomial (Fin 2) K) (g.restrictScalars K)
        (evalMapAt K A (Fin 2) (x0 + x1) (lp.flip c) (evalOnePolyAt K A (Fin 2) x1 (lp b a)) -
          evalMapAt K A (Fin 2) x1 (lp b) (evalOnePolyAt K A (Fin 2) x0 (lp a c))) := by
    rw [hω_flip, hω_row b]
    simp only [evalMapAt_sub_left, evalMapAt_add_left, evalMapAt_comp_left_evalOnePolyAt,
      lTensor_evalMapAt_linear, map_sub]
    have h4 : ω a c = ls a (g c) + rs (g a) c - mg (lp a c) :=
      leftSymmModuleCoboundaryOne_apply g a c
    rw [h4]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.coe_restrictScalars, map_sub, map_add]
    abel
  have h_alg := congrArg (LinearMap.lTensor (MvPolynomial (Fin 2) K) (g.restrictScalars K))
    (LeftSymmetricConformalAlgebra.lprod_assoc_symm (K := K) a b c)
  have h_ls := LeftSymmetricConformalModule.lsmul_assoc_symm (K := K) a b (g c)
  have h_mix1 := LeftSymmetricConformalModule.mixed_assoc_symm (K := K) a c (g b)
  have h_mix2 :
      evalMapAt K M (Fin 2) (x0 + x1) (rs.flip c) (evalOnePolyAt K M (Fin 2) x1 (ls b (g a))) -
        evalMapAt K M (Fin 2) x1 (ls b) (evalOnePolyAt K M (Fin 2) x0 (rs (g a) c)) =
      evalMapAt K M (Fin 2) (x0 + x1) (rs.flip c) (evalOnePolyAt K M (Fin 2) x0 (rs (g a) b)) -
        evalMapAt K M (Fin 2) x0 (rs (g a)) (evalOnePolyAt K A (Fin 2) x1 (lp b c)) := by
    let sw : Fin 2 → MvPolynomial (Fin 2) K[X] := ![x1, x0]
    have hs := congrArg (polySubst K M sw)
      (LeftSymmetricConformalModule.mixed_assoc_symm (K := K) b c (g a))
    have hx0 : polySubstAlg K sw x0 = x1 := by simp [sw, x0, x1]
    have hx1 : polySubstAlg K sw x1 = x0 := by simp [sw, x0, x1]
    have hsum : polySubstAlg K sw (x0 + x1) = x0 + x1 := by
      simp [map_add, hx0, hx1, add_comm]
    have hrfl : ∀ u : M, rs.flip c ((Polynomial.X : K[X]) • u) =
        -((Polynomial.X : K[X]) • rs.flip c u) := fun u ↦ by
      simp [rs, LeftSymmetricConformalModule.rsmul_partial_left]
    have h1 := polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K sw
      (x0 + x1) x0 (x0 + x1) x1 (rs.flip c) hrfl hsum (by simp [sw, x0, x1]) (ls b (g a))
    have h2 := polySubst_evalMapAt_evalOnePolyAt_conformal_eq K sw
      x0 x1 x1 x0 (ls b) (LeftSymmetricConformalModule.lsmul_partial_right b) hx0
      (by simp [sw, x0, x1]) (rs (g a) c)
    have h3 := polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K sw
      (x0 + x1) x1 (x0 + x1) x0 (rs.flip c) hrfl hsum (by simp [sw, x0, x1]) (rs (g a) b)
    have h4 := polySubst_evalMapAt_evalOnePolyAt_conformal_eq K sw
      x1 x0 x0 x1 (rs (g a)) (LeftSymmetricConformalModule.rsmul_partial_right (g a)) hx1
      (by simp [sw, x0, x1]) (lp b c)
    rw [map_sub, map_sub] at hs
    change polySubst K M sw (evalMapAt K M (Fin 2) (x0 + x1) (rs.flip c)
          (evalOnePolyAt K M (Fin 2) x0 (ls b (g a)))) -
        polySubst K M sw (evalMapAt K M (Fin 2) x0 (ls b)
          (evalOnePolyAt K M (Fin 2) x1 (rs (g a) c))) =
      polySubst K M sw (evalMapAt K M (Fin 2) (x0 + x1) (rs.flip c)
          (evalOnePolyAt K M (Fin 2) x1 (rs (g a) b))) -
        polySubst K M sw (evalMapAt K M (Fin 2) x1 (rs (g a))
          (evalOnePolyAt K A (Fin 2) x0 (lp b c))) at hs
    rwa [h1, h2, h3, h4] at hs
  dsimp only [x0, x1, lp, ls, rs, ω] at hlhs_exp hrhs_exp h_mix2
  rw [hlhs_exp, hrhs_exp, h_alg, h_ls, h_mix1, h_mix2]
  abel

/-- **Theorem 3.13** (`main.tex:430-435`, degree $1$): $\delta_2 \circ \delta_1 = 0$. -/
theorem leftSymmCoboundary_comp_zero [Module.Finite K[X] A] :
    (leftSymmCoboundary K A M 1).comp (leftSymmCoboundary K A M 0) = 0 := by
  apply LinearMap.ext
  intro η
  rw [LinearMap.comp_apply, LinearMap.zero_apply, leftSymmCoboundary_one_eq_zero_iff,
    leftSymmCoboundary_zero, LinearEquiv.apply_symm_apply]
  exact isLeftSymmModuleTwoCocycle_leftSymmModuleCoboundaryOne
    (leftSymmCochainOneEquiv K A M η)

/-- **Theorem 3.13** (`main.tex:430-435`, degrees $\ge 2$):
$\delta_{m+3} \circ \delta_{m+2} = 0$ via Lemma 3.12 and Lemma 2.4 ($d^2 = 0$). -/
theorem leftSymmCoboundary_comp_leftSymmCoboundary [Module.Finite K[X] A] (m : ℕ) :
    (leftSymmCoboundary K A M (m + 2)).comp (leftSymmCoboundary K A M (m + 1)) = 0 := by
  apply LinearMap.ext
  intro η
  let γ := (cochainPhiEquiv K A M m).symm η
  have hη : cochainPhi K A M m γ = η := cochainPhi_cochainPhiEquiv_symm K A M m η
  rw [LinearMap.comp_apply, LinearMap.zero_apply, ← hη, leftSymmCoboundary_cochainPhi,
    leftSymmCoboundary_cochainPhi]
  have hd2 := congrFun (congrArg DFunLike.coe
    (lieCoboundary_comp_lieCoboundary K (SubAdjacentLie A) (ConformalLinearMap K A M) m)) γ
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at hd2
  have hlin : lieCoboundaryLinearMap K (SubAdjacentLie A) (ConformalLinearMap K A M) m γ =
      lieCoboundary K (SubAdjacentLie A) (ConformalLinearMap K A M) m γ :=
    LieConformalCochain.ext (lieCoboundaryLinearMap_apply _ _ _ m γ)
  have hd2' : lieCoboundary K (SubAdjacentLie A) (ConformalLinearMap K A M) (m + 1)
      (lieCoboundary K (SubAdjacentLie A) (ConformalLinearMap K A M) m γ) = 0 := by
    apply LieConformalCochain.ext
    intro a
    have h0 := congrFun (congrArg DFunLike.coe hd2) a
    rw [lieCoboundaryLinearMap_apply, hlin] at h0
    exact h0
  rw [hd2', map_zero]

/-- **Theorem 3.13** (`main.tex:430-435`, all degrees $n = m + 1 \ge 1$):
$\delta_{n+1} \circ \delta_n = 0$. -/
theorem leftSymmCoboundary_comp_succ [Module.Finite K[X] A] (m : ℕ) :
    (leftSymmCoboundary K A M (m + 1)).comp (leftSymmCoboundary K A M m) = 0 := by
  cases m with
  | zero => exact leftSymmCoboundary_comp_zero
  | succ m' => exact leftSymmCoboundary_comp_leftSymmCoboundary m'

end ComplexTheorem313

section CohomologySpaces

variable (K A M : Type*) [CommRing K]
  [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
  [LeftSymmetricConformalAlgebra K A]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
  [LeftSymmetricConformalModule K A M]

/-- The $K$-submodule $Z^{m+1}(A, M) = \ker(\delta_{m+1}) \subseteq C^{m+1}(A, M)$ of
left-symmetric conformal $(m+1)$-cocycles (`main.tex:437`). -/
def LeftSymmCocycle [Module.Finite K[X] A] (m : ℕ) : Submodule K (LeftSymmCochain K A M m) :=
  LinearMap.ker (leftSymmCoboundary K A M m)

@[simp]
theorem mem_leftSymmCocycle_iff [Module.Finite K[X] A] (m : ℕ) (η : LeftSymmCochain K A M m) :
    η ∈ LeftSymmCocycle K A M m ↔ leftSymmCoboundary K A M m η = 0 :=
  Iff.rfl

/-- The first cohomology space $H^1(A, M) = Z^1(A, M)$ (`main.tex:437`). -/
abbrev LeftSymmCohomologyOne [Module.Finite K[X] A] := LeftSymmCocycle K A M 0

/-- The $K$-submodule $B^{m+2}(A, M) = \mathrm{im}(\delta_{m+1}) \subseteq C^{m+2}(A, M)$ of
left-symmetric conformal $(m+2)$-coboundaries (`main.tex:437`). -/
def LeftSymmCoboundarySubmodule [Module.Finite K[X] A] (m : ℕ) :
    Submodule K (LeftSymmCochain K A M (m + 1)) :=
  LinearMap.range (leftSymmCoboundary K A M m)

@[simp]
theorem mem_leftSymmCoboundarySubmodule_iff [Module.Finite K[X] A] (m : ℕ)
    (η : LeftSymmCochain K A M (m + 1)) :
    η ∈ LeftSymmCoboundarySubmodule K A M m ↔
      ∃ η₀ : LeftSymmCochain K A M m, leftSymmCoboundary K A M m η₀ = η :=
  Iff.rfl

theorem leftSymmCoboundarySubmodule_le_cocycle [Module.Finite K[X] A] (m : ℕ) :
    LeftSymmCoboundarySubmodule K A M m ≤ LeftSymmCocycle K A M (m + 1) := by
  rintro _ ⟨η₀, rfl⟩
  rw [mem_leftSymmCocycle_iff]
  have h := congrFun (congrArg DFunLike.coe
    (leftSymmCoboundary_comp_succ (K := K) (A := A) (M := M) m)) η₀
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h

/-- The $(m + 2)$-nd cohomology space $H^{m+2}(A, M) = Z^{m+2}(A, M) / B^{m+2}(A, M)$
(`main.tex:437`). -/
abbrev LeftSymmCohomology [Module.Finite K[X] A] (m : ℕ) :=
  (LeftSymmCocycle K A M (m + 1)) ⧸
    (LeftSymmCoboundarySubmodule K A M m).comap (LeftSymmCocycle K A M (m + 1)).subtype

variable {K A M}

/-- Degree-$1$ left-symmetric conformal cocycles correspond to $1$-cocycles
`IsLeftSymmModuleOneCocycle` from Section 6. -/
theorem mem_leftSymmCocycle_zero_iff_isModuleOneCocycle [Module.Finite K[X] A]
    (η : LeftSymmCochain K A M 0) :
    η ∈ LeftSymmCocycle K A M 0 ↔ IsLeftSymmModuleOneCocycle (leftSymmCochainOneEquiv K A M η) := by
  rw [mem_leftSymmCocycle_iff, leftSymmCoboundary_zero, LinearEquiv.map_eq_zero_iff,
    isLeftSymmModuleOneCocycle_iff]
  constructor
  · intro h0 a b
    have hab := congrArg (fun ω : LeftSymmTwoCochain K A M ↦ ω a b) h0
    simpa only [leftSymmModuleCoboundaryOne_apply, LeftSymmTwoCochain.zero_apply] using hab
  · intro hcoc
    refine LeftSymmTwoCochain.ext fun a b ↦ ?_
    rw [leftSymmModuleCoboundaryOne_apply, LeftSymmTwoCochain.zero_apply]
    exact hcoc a b

/-- On any finitely generated left-symmetric conformal algebra $A$, the general degree-$2$
cohomology space `LeftSymmCohomology K A A 0` with adjoint coefficients is canonically isomorphic
to `LeftSymmSecondCohomology K A` from Section 4. -/
def leftSymmSecondCohomologyEquiv [Module.Finite K[X] A] :
    LeftSymmCohomology K A A 0 ≃ₗ[K] LeftSymmSecondCohomology K A := by
  let e := leftSymmCochainTwoEquiv K A A
  have hZeq : (LeftSymmCocycle K A A 1).map (e : LeftSymmCochain K A A 1 →ₗ[K] _) =
      LeftSymmTwoCocycle K A := by
    ext ω
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨η, hη, rfl⟩
      rw [mem_leftSymmCocycle_iff, leftSymmCoboundary_one_eq_zero_iff] at hη
      exact (isLeftSymmModuleTwoCocycle_adjoint_iff (e η)).mp hη
    · intro hω
      refine ⟨e.symm ω, ?_, e.apply_symm_apply ω⟩
      rw [mem_leftSymmCocycle_iff, leftSymmCoboundary_one_eq_zero_iff, e.apply_symm_apply]
      exact (isLeftSymmModuleTwoCocycle_adjoint_iff ω).mpr hω
  let eZ : LeftSymmCocycle K A A 1 ≃ₗ[K] LeftSymmTwoCocycle K A :=
    (e.submoduleMap (LeftSymmCocycle K A A 1)).trans (LinearEquiv.ofEq _ _ hZeq)
  have hBeq : ((LeftSymmCoboundarySubmodule K A A 0).comap
        (LeftSymmCocycle K A A 1).subtype).map (eZ : _ →ₗ[K] _) =
      LeftSymmTwoCoboundarySubmodule K A := by
    ext ⟨ω, hω⟩
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨⟨η, hη⟩, ⟨η₀, hη₀⟩, hsub⟩
      have he : e η = ω := congrArg Subtype.val hsub
      have hη_eq : leftSymmCoboundary K A A 0 η₀ = η := hη₀
      refine ⟨leftSymmCochainOneEquiv K A A η₀, ?_⟩
      change ω = leftSymmCoboundaryOne (leftSymmCochainOneEquiv K A A η₀)
      rw [← he, ← hη_eq, leftSymmCoboundary_zero]
      change e (e.symm (leftSymmModuleCoboundaryOne (leftSymmCochainOneEquiv K A A η₀))) =
        leftSymmCoboundaryOne (leftSymmCochainOneEquiv K A A η₀)
      rw [e.apply_symm_apply]
      exact LeftSymmTwoCochain.ext fun a b ↦ by
        simp only [leftSymmModuleCoboundaryOne_apply, leftSymmCoboundaryOne_apply, sub_left_inj]
        dsimp only [LeftSymmetricConformalModule.lsmul, LeftSymmetricConformalModule.rsmul]
        abel
    · rintro ⟨N, hN⟩
      let η₀ := (leftSymmCochainOneEquiv K A A).symm N
      let η := leftSymmCoboundary K A A 0 η₀
      have hη_mem : η ∈ LeftSymmCocycle K A A 1 :=
        leftSymmCoboundarySubmodule_le_cocycle K A A 0 ⟨η₀, rfl⟩
      have hN' : ω = leftSymmCoboundaryOne N := hN
      refine ⟨⟨η, hη_mem⟩, ⟨η₀, rfl⟩, Subtype.ext ?_⟩
      change e η = ω
      rw [hN']
      dsimp only [η]
      rw [leftSymmCoboundary_zero]
      change e (e.symm (leftSymmModuleCoboundaryOne (leftSymmCochainOneEquiv K A A η₀))) = _
      rw [e.apply_symm_apply]
      simp only [η₀, LinearEquiv.apply_symm_apply]
      exact LeftSymmTwoCochain.ext fun a b ↦ by
        simp only [leftSymmModuleCoboundaryOne_apply, leftSymmCoboundaryOne_apply, sub_left_inj]
        dsimp only [LeftSymmetricConformalModule.lsmul, LeftSymmetricConformalModule.rsmul]
        abel
  exact Submodule.Quotient.equiv _ _ eZ hBeq

end CohomologySpaces

section CohomologyIsoProp314

variable (K A M : Type*) [CommRing K]
  [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
  [LeftSymmetricConformalAlgebra K A]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
  [LeftSymmetricConformalModule K A M]

/-- **Proposition 3.14** (`main.tex:438-447`, degrees $n = m + 3 \ge 3$):
$H^{m+2}_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M)) \simeq H^{m+3}(A, M)$ for any finitely
generated left-symmetric conformal algebra $A$ and any conformal $A$-module $M$. -/
def lieCohomologyEquivLeftSymmCohomology [Module.Finite K[X] A] (m : ℕ) :
    LieConformalCohomology K (SubAdjacentLie A) (ConformalLinearMap K A M) m ≃ₗ[K]
      LeftSymmCohomology K A M (m + 1) := by
  let e := cochainPhiEquiv K A M (m + 1)
  have hZeq : (LieConformalCocycle K (SubAdjacentLie A) (ConformalLinearMap K A M) (m + 1)).map
      (e : _ →ₗ[K] _) = LeftSymmCocycle K A M (m + 2) := by
    ext η
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      rw [mem_lieConformalCocycle_iff] at hγ
      dsimp only [e]
      rw [mem_leftSymmCocycle_iff, LinearEquiv.coe_coe, cochainPhiEquiv_apply,
        leftSymmCoboundary_cochainPhi, hγ, map_zero]
    · intro hη
      refine ⟨e.symm η, ?_, e.apply_symm_apply η⟩
      rw [mem_lieConformalCocycle_iff]
      apply cochainPhi_injective K A M (m + 2)
      rw [← leftSymmCoboundary_cochainPhi, ← cochainPhiEquiv_apply, e.apply_symm_apply,
        (mem_leftSymmCocycle_iff K A M (m + 2) η).mp hη, map_zero]
  let eZ : LieConformalCocycle K (SubAdjacentLie A) (ConformalLinearMap K A M) (m + 1) ≃ₗ[K]
      LeftSymmCocycle K A M (m + 2) :=
    (e.submoduleMap _).trans (LinearEquiv.ofEq _ _ hZeq)
  have hBeq : ((LieConformalCoboundary K (SubAdjacentLie A) (ConformalLinearMap K A M) m).comap
        (LieConformalCocycle K (SubAdjacentLie A) (ConformalLinearMap K A M) (m + 1)).subtype).map
        (eZ : _ →ₗ[K] _) =
      (LeftSymmCoboundarySubmodule K A M (m + 1)).comap
        (LeftSymmCocycle K A M (m + 2)).subtype := by
    ext ⟨η, hη⟩
    rw [Submodule.mem_map, Submodule.mem_comap]
    constructor
    · rintro ⟨⟨γ, hγ⟩, hmem, hsub⟩
      rw [Submodule.mem_comap, mem_lieConformalCoboundary_iff] at hmem
      rcases hmem with ⟨γ₀, hγ₀⟩
      have heγ : e γ = η := congrArg Subtype.val hsub
      have hγ₀' : lieCoboundaryLinearMap K (SubAdjacentLie A) (ConformalLinearMap K A M) m γ₀ =
          γ := hγ₀
      have hγ₀'' :
          lieCoboundary K (SubAdjacentLie A) (ConformalLinearMap K A M) m γ₀ = γ := by
        apply LieConformalCochain.ext
        intro a
        have h0 := congrFun (congrArg DFunLike.coe hγ₀') a
        simpa only [lieCoboundaryLinearMap_apply] using h0
      refine ⟨cochainPhi K A M m γ₀, ?_⟩
      change leftSymmCoboundary K A M (m + 1) (cochainPhi K A M m γ₀) = η
      rw [leftSymmCoboundary_cochainPhi, hγ₀'', ← heγ]
      dsimp only [e]
      rw [cochainPhiEquiv_apply]
    · rintro ⟨η₀, hη₀⟩
      let γ := e.symm η
      let γ₀ := (cochainPhiEquiv K A M m).symm η₀
      have hη₀' : leftSymmCoboundary K A M (m + 1) η₀ = η := hη₀
      have hbd : lieCoboundaryLinearMap K (SubAdjacentLie A) (ConformalLinearMap K A M) m γ₀ =
          γ := by
        apply LieConformalCochain.ext
        intro a
        rw [lieCoboundaryLinearMap_apply]
        congr 1
        apply cochainPhi_injective K A M (m + 1)
        rw [← leftSymmCoboundary_cochainPhi, cochainPhi_cochainPhiEquiv_symm, hη₀',
          ← cochainPhiEquiv_apply, e.apply_symm_apply]
      have hγ_mem : γ ∈
          LieConformalCocycle K (SubAdjacentLie A) (ConformalLinearMap K A M) (m + 1) := by
        rw [mem_lieConformalCocycle_iff]
        apply cochainPhi_injective K A M (m + 2)
        rw [← leftSymmCoboundary_cochainPhi, ← cochainPhiEquiv_apply, e.apply_symm_apply,
          (mem_leftSymmCocycle_iff K A M (m + 2) η).mp hη, map_zero]
      refine ⟨⟨γ, hγ_mem⟩, ?_, Subtype.ext (e.apply_symm_apply η)⟩
      rw [Submodule.mem_comap, mem_lieConformalCoboundary_iff]
      exact ⟨γ₀, hbd⟩
  exact Submodule.Quotient.equiv _ _ eZ hBeq

end CohomologyIsoProp314

section ShiftDiv

variable (K M : Type*) [CommRing K] [AddCommGroup M] [Module K M]

private def predSingle (k : ℕ) (m : M) : PolynomialModule K M :=
  match k with
  | 0 => 0
  | k' + 1 => PolynomialModule.single K k' m

@[simp]
private lemma predSingle_zero (m : M) : predSingle K M 0 m = 0 := rfl

@[simp]
private lemma predSingle_succ (k : ℕ) (m : M) :
    predSingle K M (k + 1) m = PolynomialModule.single K k m := rfl

private lemma predSingle_zero_right (k : ℕ) : predSingle K M k 0 = 0 := by
  cases k <;> simp

private lemma predSingle_add (k : ℕ) (m₁ m₂ : M) :
    predSingle K M k (m₁ + m₂) = predSingle K M k m₁ + predSingle K M k m₂ := by
  cases k <;> simp [PolynomialModule.single_add]

private lemma predSingle_smul (k : ℕ) (r : K) (m : M) :
    predSingle K M k (r • m) = r • predSingle K M k m := by
  cases k <;> simp [PolynomialModule.single_smul]

private def shiftDiv : PolynomialModule K M →ₗ[K] PolynomialModule K M where
  toFun P := P.coeff.sum fun k m ↦ predSingle K M k m
  map_add' P Q := by
    rw [PolynomialModule.coeff_add]
    exact Finsupp.sum_add_index' (fun k ↦ predSingle_zero_right K M k)
      (fun k _ _ ↦ predSingle_add K M k _ _)
  map_smul' r P := by
    simp only [RingHom.id_apply]
    change (r • P.coeff).sum (fun k m ↦ predSingle K M k m) =
      r • P.coeff.sum (fun k m ↦ predSingle K M k m)
    refine (Finsupp.sum_smul_index' (fun k ↦ predSingle_zero_right K M k)).trans ?_
    rw [Finsupp.smul_sum]
    exact Finsupp.sum_congr fun k _ ↦ predSingle_smul K M k r _

@[simp]
private lemma shiftDiv_single_zero (m : M) :
    shiftDiv K M (PolynomialModule.single K 0 m) = 0 := by
  simp [shiftDiv, predSingle_zero_right]

@[simp]
private lemma shiftDiv_single_succ (k : ℕ) (m : M) :
    shiftDiv K M (PolynomialModule.single K (k + 1) m) = PolynomialModule.single K k m := by
  simp [shiftDiv]

private lemma single_zero_add_X_smul_shiftDiv (P : PolynomialModule K M) :
    PolynomialModule.single K 0 (P.coeff 0) + (Polynomial.X : K[X]) • shiftDiv K M P = P := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [PolynomialModule.coeff_add, Finsupp.add_apply, PolynomialModule.single_add, map_add,
      smul_add]
    calc (PolynomialModule.single K 0 (x.coeff 0) + PolynomialModule.single K 0 (y.coeff 0)) +
          ((Polynomial.X : K[X]) • shiftDiv K M x + (Polynomial.X : K[X]) • shiftDiv K M y)
        = (PolynomialModule.single K 0 (x.coeff 0) + (Polynomial.X : K[X]) • shiftDiv K M x) +
            (PolynomialModule.single K 0 (y.coeff 0) + (Polynomial.X : K[X]) • shiftDiv K M y) :=
            by abel
      _ = x + y := by rw [hx, hy]
  | single k m =>
    cases k with
    | zero => simp
    | succ k' =>
      simp [PolynomialModule.coeff_single, ← Polynomial.monomial_one_one_eq_X,
        PolynomialModule.monomial_smul_single, add_comm]

end ShiftDiv

section LowDegreeIsoProp314

variable (K A M : Type*) [CommRing K]
  [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
  [LeftSymmetricConformalAlgebra K A]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
  [LeftSymmetricConformalModule K A M]

private def extendFreeBasisPoly [Module.Free K[X] A]
    (Q : Module.Free.ChooseBasisIndex K[X] A → PolynomialModule K M) :
    ConformalLinearMap K A M where
  toLinearMap :=
    { toFun := fun a ↦
        ((Module.Free.chooseBasis K[X] A).repr a).sum fun i p ↦
          Polynomial.aeval (shiftMul K M) p (Q i)
      map_add' := fun a b ↦ by
        rw [LinearEquiv.map_add]
        exact Finsupp.sum_add_index' (fun _ ↦ by simp)
          (fun _ _ _ ↦ by simp [Polynomial.aeval_add])
      map_smul' := fun r a ↦ by
        simp only [RingHom.id_apply]
        have hsmul : (Module.Free.chooseBasis K[X] A).repr (r • a) =
            (Polynomial.C r) • (Module.Free.chooseBasis K[X] A).repr a := by
          rw [← IsScalarTower.algebraMap_smul K[X] r a, LinearEquiv.map_smul,
            Polynomial.algebraMap_eq]
        rw [hsmul, Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
        refine Finsupp.sum_congr fun i _ ↦ ?_
        simp only [Polynomial.C_eq_algebraMap, map_mul, AlgHom.commutes, mul_apply_eq_comp,
          Module.algebraMap_end_apply, smul_eq_mul] }
  map_partial' := fun a ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hX : (Module.Free.chooseBasis K[X] A).repr ((Polynomial.X : K[X]) • a) =
        (Polynomial.X : K[X]) • (Module.Free.chooseBasis K[X] A).repr a :=
      LinearEquiv.map_smul _ _ _
    rw [hX, Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_eq_mul, map_mul, Polynomial.aeval_X, mul_apply_eq_comp]

omit [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalModule K A M] in
private lemma extendFreeBasisPoly_basis [Module.Free K[X] A]
    (Q : Module.Free.ChooseBasisIndex K[X] A → PolynomialModule K M)
    (i : Module.Free.ChooseBasisIndex K[X] A) :
    extendFreeBasisPoly K A M Q (Module.Free.chooseBasis K[X] A i) = Q i := by
  dsimp only [extendFreeBasisPoly, ConformalLinearMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [(Module.Free.chooseBasis K[X] A).repr_self, Finsupp.sum_single_index (by simp), map_one,
    one_apply_eq_self]

omit [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalModule K A M] in
private lemma conformalLinearMap_eq_of_basis [Module.Free K[X] A]
    (f₁ f₂ : ConformalLinearMap K A M)
    (h : ∀ i, f₁ (Module.Free.chooseBasis K[X] A i) = f₂ (Module.Free.chooseBasis K[X] A i)) :
    f₁ = f₂ := by
  refine ConformalLinearMap.ext fun a ↦ ?_
  have ha : ((Module.Free.chooseBasis K[X] A).repr a).sum
      (fun i p ↦ p • Module.Free.chooseBasis K[X] A i) = a := by
    simpa [Finsupp.linearCombination_apply] using
      (Module.Free.chooseBasis K[X] A).linearCombination_repr a
  rw [← ha, Finsupp.sum, ← f₁.toLinearMap_apply, ← f₂.toLinearMap_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [f₁.toLinearMap_apply, f₂.toLinearMap_apply, f₁.map_poly_smul, f₂.map_poly_smul, h i]

omit [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalModule K A M] in
theorem ker_zeroEval_eq_range_partial [Module.Free K[X] A] :
    LinearMap.ker (ConformalLinearMap.zeroEval : ConformalLinearMap K A M →ₗ[K] (A →ₗ[K[X]] M)) =
      LinearMap.range (partialEnd K (ConformalLinearMap K A M)) := by
  ext f
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hf0
    let b := Module.Free.chooseBasis K[X] A
    let g := extendFreeBasisPoly K A M (fun i ↦ -shiftDiv K M (f (b i)))
    refine ⟨g, conformalLinearMap_eq_of_basis K A M _ f fun i ↦ ?_⟩
    rw [partialEnd_apply, ConformalLinearMap.partial_smul_apply, extendFreeBasisPoly_basis,
      smul_neg, neg_neg]
    have hc0 : (f (b i)).coeff 0 = 0 := by
      have := congrFun (congrArg DFunLike.coe hf0) (b i)
      simpa only [ConformalLinearMap.zeroEval_apply, LinearMap.zero_apply] using this
    have hid := single_zero_add_X_smul_shiftDiv K M (f (b i))
    rwa [hc0, PolynomialModule.single_zero, zero_add] at hid
  · rintro ⟨g, rfl⟩
    ext a
    simp only [ConformalLinearMap.zeroEval_apply, partialEnd_apply,
      ConformalLinearMap.partial_smul_apply, LinearMap.zero_apply]
    change (-((Polynomial.X : K[X]) • g a)).coeff 0 = 0
    have hneg : (-((Polynomial.X : K[X]) • g a)).coeff 0 =
        -(((Polynomial.X : K[X]) • g a).coeff 0) := rfl
    have hX : ((Polynomial.X : K[X]) • g a).coeff 0 = 0 := by
      rw [← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_apply]
      simp
    rw [hneg, hX, neg_zero]

omit [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalModule K A M] in
private lemma zeroEval_surjective [Module.Free K[X] A] :
    Function.Surjective
      (ConformalLinearMap.zeroEval : ConformalLinearMap K A M →ₗ[K] (A →ₗ[K[X]] M)) :=
  fun g ↦ ⟨ConformalLinearMap.liftOfFree g, ConformalLinearMap.zeroEval_liftOfFree g⟩

/-- On any free $K[\partial]$-module $A$, the zero-parameter evaluation `zeroEval` identifies
$C^0_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M)) =
\mathrm{CHom}(A, M) / \partial\,\mathrm{CHom}(A, M)$ with
$C^1(A, M) \simeq \mathrm{Hom}_{K[\partial]}(A, M)$. -/
def phiZeroEquiv [Module.Free K[X] A] :
    LieConformalZeroCochain K (ConformalLinearMap K A M) ≃ₗ[K] LeftSymmCochain K A M 0 :=
  ((Submodule.quotEquivOfEq _ _ (ker_zeroEval_eq_range_partial K A M).symm).trans
    (LinearMap.quotKerEquivOfSurjective ConformalLinearMap.zeroEval
      (zeroEval_surjective K A M))).trans
    ((leftSymmCochainOneEquiv K A M).symm.restrictScalars K)

omit [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalModule K A M] in
@[simp]
theorem phiZeroEquiv_mk [Module.Free K[X] A] (f : ConformalLinearMap K A M) :
    phiZeroEquiv K A M (Submodule.Quotient.mk f) =
      (leftSymmCochainOneEquiv K A M).symm (ConformalLinearMap.zeroEval f) := by
  change (leftSymmCochainOneEquiv K A M).symm
      ((ConformalLinearMap.zeroEval.quotKerEquivOfSurjective (zeroEval_surjective K A M))
        ((Submodule.quotEquivOfEq _ _ (ker_zeroEval_eq_range_partial K A M).symm)
          (Submodule.Quotient.mk f))) =
    (leftSymmCochainOneEquiv K A M).symm (ConformalLinearMap.zeroEval f)
  rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

omit [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalModule K A M] in
private lemma chomEvalAt_neg_partialEnd_pow (b : A) (k : ℕ) (h : ConformalLinearMap K A M) :
    chomEvalAt K M b ((((-partialEnd K (ConformalLinearMap K A M)) ^ k) h)) =
      (Polynomial.X : K[X]) ^ k • h b := by
  induction k generalizing h with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, LinearMap.neg_apply, partialEnd_apply,
      ConformalLinearMap.neg_apply, ConformalLinearMap.partial_smul_apply, neg_neg,
      smul_smul, ← pow_succ]

omit [LeftSymmetricConformalAlgebra K A] [LeftSymmetricConformalModule K A M] in
private lemma evalOnePolyAt_chomEvalAt_evalPolyEnd_neg_partial (b : A)
    (P : PolynomialModule K (ConformalLinearMap K A M)) :
    evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0)
        (chomEvalAt K M b (evalPolyEnd (-partialEnd K (ConformalLinearMap K A M)) LinearMap.id P)) =
      evalMapAt K M (Fin 1) (MvPolynomial.X 0) (chomEvalAt K M b)
        (evalOnePolyAt K (ConformalLinearMap K A M) (Fin 1) (MvPolynomial.X 0) P) := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single k h =>
    have hpow : ∀ n : ℕ,
        evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0) ((Polynomial.X : K[X]) ^ n • h b) =
          polyEndHom K M (Fin 1) ((MvPolynomial.X 0) ^ n)
            (evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0) (h b)) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ', mul_smul, evalOnePolyAt_X_smul, ihn, pow_succ', map_mul, mul_apply_eq_comp]
    rw [evalPolyEnd_single, LinearMap.id_apply, chomEvalAt_neg_partialEnd_pow, hpow,
      evalMapAt_evalOnePolyAt_single_of_anticonformal K (MvPolynomial.X 0) (MvPolynomial.X 0)
        (chomEvalAt K M b) (fun u ↦ u.partial_smul_apply b),
      substPartial_X, chomEvalAt_apply]

private lemma evalOnePolyAt_zero_eq {N : Type*} [AddCommGroup N] [Module K N]
    [Module K[X] N] [IsScalarTower K K[X] N] (Q : PolynomialModule K N) :
    evalOnePolyAt K N (Fin 1) 0 Q = (1 : MvPolynomial (Fin 1) K) ⊗ₜ[K] Q.coeff 0 := by
  induction Q using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, PolynomialModule.coeff_add, Finsupp.add_apply, tmul_add, hx, hy]
  | single k n =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [evalOnePolyAt_single, zero_pow (Nat.succ_ne_zero k'), map_zero, LinearMap.zero_apply]
      simp [PolynomialModule.coeff_single]

/-- Up to the degree-$0$ BKV sign convention on $d_0$,
`cochainPhi 0 ∘ d_0 = - δ_1 ∘ phiZeroEquiv`. -/
theorem cochainPhi_lieCoboundaryZero [Module.Free K[X] A] [Module.Finite K[X] A]
    (q : LieConformalZeroCochain K (ConformalLinearMap K A M)) :
    cochainPhi K A M 0 (lieCoboundaryZero K (SubAdjacentLie A) (ConformalLinearMap K A M) q) =
      -leftSymmCoboundary K A M 0 (phiZeroEquiv K A M q) := by
  refine Quotient.inductionOn q fun f ↦ ?_
  apply LeftSymmCochain.ext
  intro v
  let a := v 0
  let b := v 1
  let g₀ := ConformalLinearMap.zeroEval f
  rw [show (⟦f⟧ : LieConformalZeroCochain K (ConformalLinearMap K A M)) =
      Submodule.Quotient.mk f from rfl, LeftSymmCochain.neg_apply, leftSymmCoboundary_zero,
    phiZeroEquiv_mk, LinearEquiv.apply_symm_apply, leftSymmCochainTwoEquiv_symm_apply,
    leftSymmModuleCoboundaryOne_apply, cochainPhi_apply, cochainPhiFun_def]
  have hsum1 : (∑ i : Fin 1, (MvPolynomial.X i : MvPolynomial (Fin 1) K[X])) = MvPolynomial.X 0 :=
    Fin.sum_univ_one _
  have hlast : v (Fin.last 1) = b := rfl
  have hv0 : (SubAdjacentLie.equiv K A).symm (v (Fin.castSucc 0)) =
      (SubAdjacentLie.equiv K A).symm a := rfl
  rw [hsum1, hlast, lieCoboundaryZero_mk, polySubst_tmul, map_one, map_one, one_apply_eq_self,
    evalMapAt_one_tmul, map_neg, map_neg, evalOnePolyAt_chomEvalAt_evalPolyEnd_neg_partial]
  have hxp_free : ∀ ξ : MvPolynomial (Fin 1) K[X],
      substPartial K ξ (MvPolynomial.X 0) = MvPolynomial.X 0 := fun ξ ↦ by simp
  have hlsmul_eq : (LieConformalModule.lsmul (K := K) (R := SubAdjacentLie A)
      (M := ConformalLinearMap K A M)) = chomSubAdjLsmul K A M := rfl
  rw [hlsmul_eq, hv0,
    chomSubAdjLsmul_eval K A M (MvPolynomial.X 0) (MvPolynomial.X 0) hxp_free hxp_free _ f b,
    sub_self, evalOnePolyAt_zero_eq, evalOnePolyAt_zero_eq, evalMapAt_one_tmul,
    evalMapAt_one_tmul]
  have h1 : (f b).coeff 0 = g₀ b := rfl
  have h2 : (f a).coeff 0 = g₀ a := rfl
  have ha_val : ((SubAdjacentLie.equiv K A).symm a).val = a := rfl
  have h3 : evalMapAt K M (Fin 1) 0 f.toLinearMap
        (evalOnePolyAt K A (Fin 1) (MvPolynomial.X 0)
          (LeftSymmetricConformalAlgebra.lprod a b)) =
      evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0)
        (PolynomialModule.map K (g₀.restrictScalars K)
          (LeftSymmetricConformalAlgebra.lprod a b)) := by
    generalize LeftSymmetricConformalAlgebra.lprod (K := K) a b = R
    induction R using PolynomialModule.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single k u =>
      have hk : evalOnePolyAt K A (Fin 1) (MvPolynomial.X 0) (PolynomialModule.single K k u) =
          ((MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ k) ⊗ₜ[K] u := by
        rw [evalOnePolyAt_single, show (MvPolynomial.X 0 : MvPolynomial (Fin 1) K[X]) ^ k =
          MvPolynomial.map (algebraMap K K[X]) ((MvPolynomial.X 0) ^ k) from by simp,
          polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul, mul_one]
      have hkM : evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0)
            (PolynomialModule.single K k (g₀ u)) =
          ((MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ k) ⊗ₜ[K] g₀ u := by
        rw [evalOnePolyAt_single, show (MvPolynomial.X 0 : MvPolynomial (Fin 1) K[X]) ^ k =
          MvPolynomial.map (algebraMap K K[X]) ((MvPolynomial.X 0) ^ k) from by simp,
          polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul, mul_one]
      rw [hk, evalMapAt_tmul, evalOnePolyAt_zero_eq, smul_tmul', smul_eq_mul, mul_one,
        PolynomialModule.map_single, LinearMap.coe_restrictScalars, hkM]
      rfl
  rw [ha_val, h1, h2, h3, ← map_add, ← map_sub]
  rfl

/-- **Proposition 3.14** (`main.tex:438-447`, degree $n = 1$ under `[Module.Free K[X] A]`):
$H^0_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M)) \simeq H^1(A, M)$. -/
def lieCohomologyZeroEquivLeftSymmCohomologyOne [Module.Free K[X] A] [Module.Finite K[X] A] :
    LieConformalCohomologyZero K (SubAdjacentLie A) (ConformalLinearMap K A M) ≃ₗ[K]
      LeftSymmCohomologyOne K A M := by
  let e₀ := phiZeroEquiv K A M
  have hZeq : (LieConformalCocycleZero K (SubAdjacentLie A) (ConformalLinearMap K A M)).map
      (e₀ : _ →ₗ[K] _) = LeftSymmCohomologyOne K A M := by
    ext η
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [mem_leftSymmCocycle_iff]
      have h0 : cochainPhi K A M 0
          (lieCoboundaryZero K (SubAdjacentLie A) (ConformalLinearMap K A M) q) = 0 := by
        rw [(mem_lieConformalCocycleZero_iff _ _ _ q).mp hq, map_zero]
      rw [cochainPhi_lieCoboundaryZero, neg_eq_zero] at h0
      exact h0
    · intro hη
      refine ⟨e₀.symm η, ?_, e₀.apply_symm_apply η⟩
      rw [mem_lieConformalCocycleZero_iff]
      apply cochainPhi_injective K A M 0
      rw [cochainPhi_lieCoboundaryZero, e₀.apply_symm_apply,
        (mem_leftSymmCocycle_iff K A M 0 η).mp hη, neg_zero, map_zero]
  exact (e₀.submoduleMap _).trans (LinearEquiv.ofEq _ _ hZeq)

/-- **Proposition 3.14** (`main.tex:438-447`, degree $n = 2$ under `[Module.Free K[X] A]`):
$H^1_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M)) \simeq H^2(A, M)$. -/
def lieCohomologyOneEquivLeftSymmCohomologyTwo [Module.Free K[X] A] [Module.Finite K[X] A] :
    LieConformalCohomologyOne K (SubAdjacentLie A) (ConformalLinearMap K A M) ≃ₗ[K]
      LeftSymmCohomology K A M 0 := by
  let e₁ := cochainPhiEquiv K A M 0
  have hZeq : (LieConformalCocycle K (SubAdjacentLie A) (ConformalLinearMap K A M) 0).map
      (e₁ : _ →ₗ[K] _) = LeftSymmCocycle K A M 1 := by
    ext η
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      rw [mem_lieConformalCocycle_iff] at hγ
      dsimp only [e₁]
      rw [mem_leftSymmCocycle_iff, LinearEquiv.coe_coe, cochainPhiEquiv_apply,
        leftSymmCoboundary_cochainPhi, hγ, map_zero]
    · intro hη
      refine ⟨e₁.symm η, ?_, e₁.apply_symm_apply η⟩
      rw [mem_lieConformalCocycle_iff]
      apply cochainPhi_injective K A M 1
      rw [← leftSymmCoboundary_cochainPhi, ← cochainPhiEquiv_apply, e₁.apply_symm_apply,
        (mem_leftSymmCocycle_iff K A M 1 η).mp hη, map_zero]
  let eZ : LieConformalCocycle K (SubAdjacentLie A) (ConformalLinearMap K A M) 0 ≃ₗ[K]
      LeftSymmCocycle K A M 1 :=
    (e₁.submoduleMap _).trans (LinearEquiv.ofEq _ _ hZeq)
  have hBeq : ((LieConformalCoboundaryOne K (SubAdjacentLie A) (ConformalLinearMap K A M)).comap
        (LieConformalCocycle K (SubAdjacentLie A) (ConformalLinearMap K A M) 0).subtype).map
        (eZ : _ →ₗ[K] _) =
      (LeftSymmCoboundarySubmodule K A M 0).comap (LeftSymmCocycle K A M 1).subtype := by
    ext ⟨η, hη⟩
    rw [Submodule.mem_map, Submodule.mem_comap]
    constructor
    · rintro ⟨⟨γ, hγ⟩, hmem, hsub⟩
      rw [Submodule.mem_comap, mem_lieConformalCoboundaryOne_iff] at hmem
      rcases hmem with ⟨q, hq⟩
      have heγ : cochainPhiEquiv K A M 0 γ = η := congrArg Subtype.val hsub
      have hq' : lieCoboundaryZero K (SubAdjacentLie A) (ConformalLinearMap K A M) q = γ := hq
      refine ⟨-phiZeroEquiv K A M q, ?_⟩
      change leftSymmCoboundary K A M 0 (-phiZeroEquiv K A M q) = η
      rw [map_neg, ← cochainPhi_lieCoboundaryZero, hq', ← cochainPhiEquiv_apply, heγ]
    · rintro ⟨η₀, hη₀⟩
      let q := -(phiZeroEquiv K A M).symm η₀
      let γ := e₁.symm η
      have hη₀' : leftSymmCoboundary K A M 0 η₀ = η := hη₀
      have hq_eq : lieCoboundaryZero K (SubAdjacentLie A) (ConformalLinearMap K A M) q = γ := by
        apply cochainPhi_injective K A M 0
        rw [cochainPhi_lieCoboundaryZero]
        dsimp only [q]
        rw [map_neg, (phiZeroEquiv K A M).apply_symm_apply, map_neg, neg_neg, hη₀',
          cochainPhi_cochainPhiEquiv_symm]
      have hγ_mem : γ ∈
          LieConformalCocycle K (SubAdjacentLie A) (ConformalLinearMap K A M) 0 := by
        rw [mem_lieConformalCocycle_iff]
        apply cochainPhi_injective K A M 1
        rw [← leftSymmCoboundary_cochainPhi, ← cochainPhiEquiv_apply, e₁.apply_symm_apply,
          (mem_leftSymmCocycle_iff K A M 1 η).mp hη, map_zero]
      refine ⟨⟨γ, hγ_mem⟩, ?_, Subtype.ext (e₁.apply_symm_apply η)⟩
      rw [Submodule.mem_comap, mem_lieConformalCoboundaryOne_iff]
      exact ⟨q, hq_eq⟩
  exact Submodule.Quotient.equiv _ _ eZ hBeq

/-- Non-vacuous intended-domain instantiation of Proposition 3.14 on the rank-one free
left-symmetric conformal algebra `RankOneLeftSymm ℚ` (`rankOneLeftSymmAlg ℚ c`) with
adjoint module `LeftSymmetricConformalAlgebra.adjointModule ℚ (RankOneLeftSymm ℚ)`:
all three cohomology isomorphisms ($n = 1$, $n = 2$, and $n = m + 3 \ge 3$) are inhabited. -/
theorem rankOneLeftSymm_cohomology_iso (c : ℚ) (m : ℕ) :
    let _ : LeftSymmetricConformalAlgebra ℚ (RankOneLeftSymm ℚ) := rankOneLeftSymmAlg ℚ c
    Nonempty
        (LieConformalCohomologyZero ℚ (SubAdjacentLie (RankOneLeftSymm ℚ))
            (ConformalLinearMap ℚ (RankOneLeftSymm ℚ) (RankOneLeftSymm ℚ)) ≃ₗ[ℚ]
          LeftSymmCohomologyOne ℚ (RankOneLeftSymm ℚ) (RankOneLeftSymm ℚ)) ∧
      Nonempty
        (LieConformalCohomologyOne ℚ (SubAdjacentLie (RankOneLeftSymm ℚ))
            (ConformalLinearMap ℚ (RankOneLeftSymm ℚ) (RankOneLeftSymm ℚ)) ≃ₗ[ℚ]
          LeftSymmCohomology ℚ (RankOneLeftSymm ℚ) (RankOneLeftSymm ℚ) 0) ∧
      Nonempty
        (LieConformalCohomology ℚ (SubAdjacentLie (RankOneLeftSymm ℚ))
            (ConformalLinearMap ℚ (RankOneLeftSymm ℚ) (RankOneLeftSymm ℚ)) m ≃ₗ[ℚ]
          LeftSymmCohomology ℚ (RankOneLeftSymm ℚ) (RankOneLeftSymm ℚ) (m + 1)) := by
  let _ : LeftSymmetricConformalAlgebra ℚ (RankOneLeftSymm ℚ) := rankOneLeftSymmAlg ℚ c
  exact ⟨⟨lieCohomologyZeroEquivLeftSymmCohomologyOne ℚ (RankOneLeftSymm ℚ) (RankOneLeftSymm ℚ)⟩,
    ⟨lieCohomologyOneEquivLeftSymmCohomologyTwo ℚ (RankOneLeftSymm ℚ) (RankOneLeftSymm ℚ)⟩,
    ⟨lieCohomologyEquivLeftSymmCohomology ℚ (RankOneLeftSymm ℚ) (RankOneLeftSymm ℚ) m⟩⟩

end LowDegreeIsoProp314

end Papers.arxiv_2210_00466
