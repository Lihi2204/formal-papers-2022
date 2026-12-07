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
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Conformal Linear Maps, Conformal Duals, and Spectral Helpers

This module develops conformal linear maps, conformal duals, and nested spectral substitution
helpers building on `ConformalPoly`, supporting Sections 2–6 of Zhao and Hou
(*The cohomology of left-symmetric conformal algebra and its applications*, `arXiv:2210.00466`):

1. **Conformal linear maps (`\mathrm{CHom}(M_1, M_2)`, `\mathrm{Cend}(M)`)**:
   `ConformalLinearMap`, `Cend`, the $K[\partial]$-module structure `(∂ f)_λ a = -λ f_λ a`,
   zero-parameter evaluation `zeroEval`, lifting `liftOfFree` on free $K[\partial]$-modules, and
   `ofConformalPolyCoeff` on finitely generated $K[\partial]$-modules.
2. **Conformal duals (`U^{*c}`)**: `ConformalDual`, `trivPolyEquiv`, `conformalDualEquivPolyHom`,
   torsion vanishing `conformalDual_apply_eq_zero_of_torsion`, finite-rank free dual basis
   `conformalDualBasisFunEquiv`, and the canonical double-dual isomorphism `doubleDualEquiv`.
3. **Nested spectral evaluation helpers**: `substPartial`, `evalMapAt_polyEndHom_of_anticonformal`,
   `evalMapAt_polyEndHom_of_conformal`, `evalMapAt_substNegShift`, `evalMapAt_lTensor`,
   and `polySubst_evalMapAt_evalOnePolyAt_*_eq`.

## Main declarations

- `Papers.arxiv_2210_00466.ConformalLinearMap`, `Papers.arxiv_2210_00466.Cend`,
  `Papers.arxiv_2210_00466.ConformalLinearMap.zeroEval`,
  `Papers.arxiv_2210_00466.ConformalLinearMap.liftOfFree`,
  `Papers.arxiv_2210_00466.ConformalLinearMap.ofConformalPolyCoeff`
- `Papers.arxiv_2210_00466.ConformalDual`, `Papers.arxiv_2210_00466.trivPolyEquiv`,
  `Papers.arxiv_2210_00466.conformalDual_apply_eq_zero_of_torsion`,
  `Papers.arxiv_2210_00466.doubleDualEval`, `Papers.arxiv_2210_00466.doubleDualEquiv`
- `Papers.arxiv_2210_00466.substPartial`,
  `Papers.arxiv_2210_00466.evalMapAt_polyEndHom_of_anticonformal`,
  `Papers.arxiv_2210_00466.evalMapAt_polyEndHom_of_conformal`,
  `Papers.arxiv_2210_00466.evalMapAt_substNegShift`,
  `Papers.arxiv_2210_00466.evalMapAt_lTensor`
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section ConformalLinearMap

/-- A conformal $K$-linear map $f_\lambda : M_1 \to M_2[\lambda]$ satisfying
$f_\lambda(\partial a) = (\partial + \lambda) f_\lambda(a)$. -/
structure ConformalLinearMap (K M₁ M₂ : Type*) [CommRing K]
    [AddCommGroup M₁] [Module K M₁] [Module K[X] M₁] [IsScalarTower K K[X] M₁]
    [AddCommGroup M₂] [Module K M₂] [Module K[X] M₂] [IsScalarTower K K[X] M₂] where
  /-- Underlying $K$-linear map into $M_2[\lambda]$. -/
  toLinearMap : M₁ →ₗ[K] PolynomialModule K M₂
  /-- Conformal equivariance $f_\lambda(\partial a) = (\partial + \lambda) f_\lambda a$. -/
  map_partial' (a : M₁) : toLinearMap ((Polynomial.X : K[X]) • a) = shiftMul K M₂ (toLinearMap a)

/-- The space $\mathrm{Cend}(M) = \mathrm{CHom}(M, M)$ of conformal endomorphisms of $M$. -/
abbrev Cend (K M : Type*) [CommRing K]
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M] :=
  ConformalLinearMap K M M

namespace ConformalLinearMap

variable {K M₁ M₂ M₃ : Type*} [CommRing K]
  [AddCommGroup M₁] [Module K M₁] [Module K[X] M₁] [IsScalarTower K K[X] M₁]
  [AddCommGroup M₂] [Module K M₂] [Module K[X] M₂] [IsScalarTower K K[X] M₂]
  [AddCommGroup M₃] [Module K M₃] [Module K[X] M₃] [IsScalarTower K K[X] M₃]

instance instFunLike : FunLike (ConformalLinearMap K M₁ M₂) M₁ (PolynomialModule K M₂) where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr 1; exact LinearMap.ext (congrFun h)

@[ext]
theorem ext {f g : ConformalLinearMap K M₁ M₂} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

theorem toLinearMap_apply (f : ConformalLinearMap K M₁ M₂) (a : M₁) :
    f.toLinearMap a = f a := rfl

@[simp]
theorem coe_mk (f : M₁ →ₗ[K] PolynomialModule K M₂)
    (h : ∀ a : M₁, f ((Polynomial.X : K[X]) • a) = shiftMul K M₂ (f a)) (a : M₁) :
    (⟨f, h⟩ : ConformalLinearMap K M₁ M₂) a = f a := rfl

private lemma polyMod_coeff_smul {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    (r : S) (P : PolynomialModule S M) (k : ℕ) : (r • P).coeff k = r • P.coeff k := rfl

@[simp]
theorem map_zero (f : ConformalLinearMap K M₁ M₂) : f 0 = 0 := f.toLinearMap.map_zero

@[simp]
theorem map_add (f : ConformalLinearMap K M₁ M₂) (a b : M₁) : f (a + b) = f a + f b :=
  f.toLinearMap.map_add a b

@[simp]
theorem map_sub (f : ConformalLinearMap K M₁ M₂) (a b : M₁) : f (a - b) = f a - f b :=
  f.toLinearMap.map_sub a b

@[simp]
theorem map_neg (f : ConformalLinearMap K M₁ M₂) (a : M₁) : f (-a) = -f a :=
  f.toLinearMap.map_neg a

@[simp]
theorem map_smul (f : ConformalLinearMap K M₁ M₂) (r : K) (a : M₁) : f (r • a) = r • f a :=
  f.toLinearMap.map_smul r a

@[simp]
theorem map_partial (f : ConformalLinearMap K M₁ M₂) (a : M₁) :
    f ((Polynomial.X : K[X]) • a) = shiftMul K M₂ (f a) :=
  f.map_partial' a

theorem map_poly_smul (f : ConformalLinearMap K M₁ M₂) (p : K[X]) (a : M₁) :
    f (p • a) = Polynomial.aeval (shiftMul K M₂) p (f a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [add_smul, map_add, hp, hq, Polynomial.aeval_add, LinearMap.add_apply]
  | monomial n r =>
    have hpow : ∀ (k : ℕ) (x : M₁),
        f ((Polynomial.X : K[X]) ^ k • x) = (shiftMul K M₂ ^ k) (f x) := by
      intro k x
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_smul, map_partial, ih, pow_succ', mul_apply_eq_comp]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap, mul_smul,
      IsScalarTower.algebraMap_smul, map_smul, hpow, map_mul, mul_apply_eq_comp,
      AlgHom.commutes, Module.algebraMap_end_apply, map_pow, Polynomial.aeval_X]

instance instZero : Zero (ConformalLinearMap K M₁ M₂) where
  zero := ⟨0, fun _ ↦ by simp⟩

@[simp]
theorem zero_apply (a : M₁) : (0 : ConformalLinearMap K M₁ M₂) a = 0 := rfl

instance instAdd : Add (ConformalLinearMap K M₁ M₂) where
  add f g :=
    ⟨{ toFun := fun a ↦ f a + g a
       map_add' := fun a b ↦ by simp only [map_add]; abel
       map_smul' := fun r a ↦ by simp only [RingHom.id_apply, map_smul, smul_add] },
     fun a ↦ by
       dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
       rw [map_partial, map_partial, (shiftMul K M₂).map_add]⟩

@[simp]
theorem add_apply (f g : ConformalLinearMap K M₁ M₂) (a : M₁) : (f + g) a = f a + g a := rfl

instance instNeg : Neg (ConformalLinearMap K M₁ M₂) where
  neg f :=
    ⟨{ toFun := fun a ↦ -f a
       map_add' := fun a b ↦ by simp only [map_add, neg_add_rev]; abel
       map_smul' := fun r a ↦ by simp only [RingHom.id_apply, map_smul, smul_neg] },
     fun a ↦ by
       dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
       rw [map_partial, (shiftMul K M₂).map_neg]⟩

@[simp]
theorem neg_apply (f : ConformalLinearMap K M₁ M₂) (a : M₁) : (-f) a = -f a := rfl

instance instSub : Sub (ConformalLinearMap K M₁ M₂) where
  sub f g :=
    ⟨{ toFun := fun a ↦ f a - g a
       map_add' := fun a b ↦ by simp only [map_add]; abel
       map_smul' := fun r a ↦ by simp only [RingHom.id_apply, map_smul, smul_sub] },
     fun a ↦ by
       dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
       rw [map_partial, map_partial, (shiftMul K M₂).map_sub]⟩

@[simp]
theorem sub_apply (f g : ConformalLinearMap K M₁ M₂) (a : M₁) : (f - g) a = f a - g a := rfl

instance instSMulNat : SMul ℕ (ConformalLinearMap K M₁ M₂) where
  smul n f :=
    ⟨{ toFun := fun a ↦ n • f a
       map_add' := fun a b ↦ by simp only [map_add, smul_add]
       map_smul' := fun r a ↦ by simp only [RingHom.id_apply, map_smul]; rw [smul_comm] },
     fun a ↦ by dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; simp only [map_partial, map_nsmul]⟩

instance instSMulInt : SMul ℤ (ConformalLinearMap K M₁ M₂) where
  smul z f :=
    ⟨{ toFun := fun a ↦ z • f a
       map_add' := fun a b ↦ by simp only [map_add, smul_add]
       map_smul' := fun r a ↦ by simp only [RingHom.id_apply, map_smul]; rw [smul_comm] },
     fun a ↦ by dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; simp only [map_partial, map_zsmul]⟩

instance instAddCommGroup : AddCommGroup (ConformalLinearMap K M₁ M₂) :=
  Function.Injective.addCommGroup
    (ConformalLinearMap.toLinearMap : ConformalLinearMap K M₁ M₂ → _)
    (fun f g h ↦ by cases f; cases g; cases h; rfl)
    rfl
    (fun _ _ ↦ LinearMap.ext fun _ ↦ rfl)
    (fun _ ↦ LinearMap.ext fun _ ↦ rfl)
    (fun _ _ ↦ LinearMap.ext fun _ ↦ rfl)
    (fun _ _ ↦ LinearMap.ext fun _ ↦ rfl)
    (fun _ _ ↦ LinearMap.ext fun _ ↦ rfl)

instance instModuleK : Module K (ConformalLinearMap K M₁ M₂) where
  smul r f :=
    ⟨{ toFun := fun a ↦ r • f a
       map_add' := fun a b ↦ by simp only [map_add, smul_add]
       map_smul' := fun s a ↦ by simp only [RingHom.id_apply, map_smul]; rw [smul_comm] },
     fun a ↦ by
       dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
       rw [map_partial, (shiftMul K M₂).map_smul]⟩
  one_smul f := ConformalLinearMap.ext fun a ↦ one_smul K (f a)
  mul_smul r s f := ConformalLinearMap.ext fun a ↦ mul_smul r s (f a)
  smul_zero r := ConformalLinearMap.ext fun a ↦ smul_zero r
  smul_add r f g := ConformalLinearMap.ext fun a ↦ smul_add r (f a) (g a)
  add_smul r s f := ConformalLinearMap.ext fun a ↦ add_smul r s (f a)
  zero_smul f := ConformalLinearMap.ext fun a ↦ zero_smul K (f a)

@[simp]
theorem smul_apply (r : K) (f : ConformalLinearMap K M₁ M₂) (a : M₁) :
    (r • f) a = r • f a := rfl

instance instSMulPoly : SMul K[X] (ConformalLinearMap K M₁ M₂) where
  smul p f :=
    { toLinearMap :=
        { toFun := fun a ↦ p.comp (-Polynomial.X) • f a
          map_add' := fun a b ↦ by simp [smul_add]
          map_smul' := fun r a ↦ by
            simp only [RingHom.id_apply, f.map_smul]
            rw [smul_comm] }
      map_partial' := fun a ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [f.map_partial, shiftMul_smul] }

@[simp]
theorem poly_smul_apply (p : K[X]) (f : ConformalLinearMap K M₁ M₂) (a : M₁) :
    (p • f) a = p.comp (-Polynomial.X) • f a := rfl

theorem partial_smul_apply (f : ConformalLinearMap K M₁ M₂) (a : M₁) :
    ((Polynomial.X : K[X]) • f) a = -((Polynomial.X : K[X]) • f a) := by
  simp

instance instModulePoly : Module K[X] (ConformalLinearMap K M₁ M₂) where
  one_smul f := ConformalLinearMap.ext fun a ↦ by simp
  mul_smul p q f := ConformalLinearMap.ext fun a ↦ by simp [Polynomial.mul_comp, mul_smul]
  smul_zero p := ConformalLinearMap.ext fun a ↦ by simp
  smul_add p f g := ConformalLinearMap.ext fun a ↦ by simp [smul_add]
  add_smul p q f := ConformalLinearMap.ext fun a ↦ by simp [Polynomial.add_comp, add_smul]
  zero_smul f := ConformalLinearMap.ext fun a ↦ by simp

instance instIsScalarTower : IsScalarTower K K[X] (ConformalLinearMap K M₁ M₂) where
  smul_assoc r p f := ConformalLinearMap.ext fun a ↦ by
    simp only [poly_smul_apply, smul_apply]
    rw [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp,
      ← Polynomial.smul_eq_C_mul, smul_assoc]

/-- Zero-parameter evaluation `f ↦ f₀` sending `f ∈ CHom(M₁, M₂)` to a $K[\partial]$-linear map
`M₁ →ₗ[K[X]] M₂`. -/
@[expose] def zeroEval : ConformalLinearMap K M₁ M₂ →ₗ[K] (M₁ →ₗ[K[X]] M₂) where
  toFun f :=
    { toFun := fun a ↦ (f a).coeff 0
      map_add' := fun a b ↦ by simp
      map_smul' := fun p a ↦ by
        simp only [RingHom.id_apply]
        rw [f.map_poly_smul]
        induction p using Polynomial.induction_on' with
        | add p q hp hq =>
          rw [Polynomial.aeval_add, LinearMap.add_apply, PolynomialModule.coeff_add,
            Finsupp.add_apply, hp, hq, add_smul]
        | monomial n r =>
          have hshift : ∀ (k : ℕ) (P : PolynomialModule K M₂),
              ((shiftMul K M₂ ^ k) P).coeff 0 = (Polynomial.X : K[X]) ^ k • P.coeff 0 := by
            intro k P
            have hX : ∀ Q : PolynomialModule K M₂, ((Polynomial.X : K[X]) • Q).coeff 0 = 0 := by
              intro Q
              rw [← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_apply]
              simp
            have hpart : ∀ Q : PolynomialModule K M₂,
                (partialPolyMap K M₂ Q).coeff 0 = (Polynomial.X : K[X]) • Q.coeff 0 := by
              intro Q
              rw [partialPolyMap_def]
              induction Q using PolynomialModule.induction_linear with
              | zero => simp
              | add u v hu hv =>
                rw [LinearMap.map_add, PolynomialModule.coeff_add, Finsupp.add_apply, hu, hv,
                  PolynomialModule.coeff_add, Finsupp.add_apply, smul_add]
              | single m v =>
                simp only [PolynomialModule.map_single, partialEnd_apply,
                  PolynomialModule.coeff_single, Finsupp.single_apply]
                split_ifs <;> simp
            induction k with
            | zero => simp
            | succ k ih =>
              rw [pow_succ', mul_apply_eq_comp, shiftMul_apply, PolynomialModule.coeff_add,
                Finsupp.add_apply, hpart, hX, add_zero, ih, ← mul_smul, pow_succ']
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, mul_apply_eq_comp, map_pow,
            Polynomial.aeval_X, Polynomial.C_eq_algebraMap, AlgHom.commutes,
            Module.algebraMap_end_apply, polyMod_coeff_smul, hshift, mul_smul,
            IsScalarTower.algebraMap_smul] }
  map_add' f g := LinearMap.ext fun a ↦ by simp
  map_smul' r f := LinearMap.ext fun a ↦ by simp [polyMod_coeff_smul]

@[simp]
theorem zeroEval_apply (f : ConformalLinearMap K M₁ M₂) (a : M₁) :
    zeroEval f a = (f a).coeff 0 := rfl

/-- On a free $K[\partial]$-module $M_1$, every $K[\partial]$-linear map $g : M_1 \to M_2$ lifts to
a conformal linear map whose zero-parameter evaluation is $g$. -/
@[expose]
def liftOfFree [Module.Free K[X] M₁] (g : M₁ →ₗ[K[X]] M₂) : ConformalLinearMap K M₁ M₂ where
  toLinearMap :=
    { toFun := fun a ↦
        (Module.Free.chooseBasis K[X] M₁).repr a |>.sum fun i p ↦
          Polynomial.aeval (shiftMul K M₂) p
            (PolynomialModule.single K 0 (g (Module.Free.chooseBasis K[X] M₁ i)))
      map_add' := fun a b ↦ by
        rw [LinearEquiv.map_add]
        exact Finsupp.sum_add_index' (fun _ ↦ by simp)
          (fun _ _ _ ↦ by simp [Polynomial.aeval_add])
      map_smul' := fun r a ↦ by
        simp only [RingHom.id_apply]
        have hsmul : (Module.Free.chooseBasis K[X] M₁).repr (r • a) =
            (Polynomial.C r) • (Module.Free.chooseBasis K[X] M₁).repr a := by
          rw [← IsScalarTower.algebraMap_smul K[X] r a, LinearEquiv.map_smul,
            Polynomial.algebraMap_eq]
        rw [hsmul, Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
        refine Finsupp.sum_congr fun i _ ↦ ?_
        simp only [Polynomial.C_eq_algebraMap, map_mul, AlgHom.commutes, mul_apply_eq_comp,
          Module.algebraMap_end_apply, smul_eq_mul] }
  map_partial' := fun a ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hX : (Module.Free.chooseBasis K[X] M₁).repr ((Polynomial.X : K[X]) • a) =
        (Polynomial.X : K[X]) • (Module.Free.chooseBasis K[X] M₁).repr a :=
      LinearEquiv.map_smul _ _ _
    rw [hX, Finsupp.sum_smul_index' (fun _ ↦ by simp)]
    rw [Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_eq_mul, map_mul, Polynomial.aeval_X, mul_apply_eq_comp]

@[simp]
theorem zeroEval_liftOfFree [Module.Free K[X] M₁] (g : M₁ →ₗ[K[X]] M₂) :
    zeroEval (liftOfFree g) = g := by
  refine LinearMap.ext fun a ↦ ?_
  have ha : ((Module.Free.chooseBasis K[X] M₁).repr a).sum
      (fun i p ↦ p • Module.Free.chooseBasis K[X] M₁ i) = a := by
    simpa [Finsupp.linearCombination_apply] using
      (Module.Free.chooseBasis K[X] M₁).linearCombination_repr a
  have heval0 : ∀ (p : K[X]) (m : M₂),
      (Polynomial.aeval (shiftMul K M₂) p (PolynomialModule.single K 0 m)).coeff 0 = p • m := by
    intro p m
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.aeval_add, LinearMap.add_apply, PolynomialModule.coeff_add, Finsupp.add_apply,
        hp, hq, add_smul]
    | monomial n r =>
      have hshift : ∀ (k : ℕ) (P : PolynomialModule K M₂),
          ((shiftMul K M₂ ^ k) P).coeff 0 = (Polynomial.X : K[X]) ^ k • P.coeff 0 := by
        intro k P
        have hX : ∀ Q : PolynomialModule K M₂, ((Polynomial.X : K[X]) • Q).coeff 0 = 0 := by
          intro Q
          rw [← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_apply]
          simp
        have hpart : ∀ Q : PolynomialModule K M₂,
            (partialPolyMap K M₂ Q).coeff 0 = (Polynomial.X : K[X]) • Q.coeff 0 := by
          intro Q
          rw [partialPolyMap_def]
          induction Q using PolynomialModule.induction_linear with
          | zero => simp
          | add u v hu hv =>
            rw [LinearMap.map_add, PolynomialModule.coeff_add, Finsupp.add_apply, hu, hv,
              PolynomialModule.coeff_add, Finsupp.add_apply, smul_add]
          | single m' v' =>
            simp only [PolynomialModule.map_single, partialEnd_apply,
              PolynomialModule.coeff_single, Finsupp.single_apply]
            split_ifs <;> simp
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp, shiftMul_apply, PolynomialModule.coeff_add,
            Finsupp.add_apply, hpart, hX, add_zero, ih, ← mul_smul, pow_succ']
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, mul_apply_eq_comp, map_pow,
        Polynomial.aeval_X, Polynomial.C_eq_algebraMap, AlgHom.commutes,
        Module.algebraMap_end_apply, polyMod_coeff_smul, hshift, PolynomialModule.coeff_single,
        Finsupp.single_eq_same, mul_smul, IsScalarTower.algebraMap_smul]
  rw [zeroEval_apply]
  dsimp only [liftOfFree, coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  conv_rhs => rw [← ha, map_finsuppSum g]
  rw [Finsupp.sum, Finsupp.sum, PolynomialModule.coeff_sum, Finsupp.coe_finsetSum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [heval0, g.map_smul]

/-- Given a $K$-linear map `G : M₁ →ₗ[K] PolynomialModule K (PolynomialModule K M₂)` satisfying
`G (X • a) = PolynomialModule.map K (shiftMul K M₂) (G a)` on a finitely generated
$K[\partial]$-module `M₁`, extract the finite conformal polynomial
`PolynomialModule K (CHom(M₁, M₂))` whose `k`-th coefficient is `a ↦ (G a).coeff k`. -/
def ofConformalPolyCoeff [Module.Finite K[X] M₁]
    (G : M₁ →ₗ[K] PolynomialModule K (PolynomialModule K M₂))
    (hG : ∀ a : M₁, G ((Polynomial.X : K[X]) • a) = PolynomialModule.map K (shiftMul K M₂) (G a)) :
    PolynomialModule K (ConformalLinearMap K M₁ M₂) :=
  let hfin := Module.Finite.exists_fin (R := K[X]) (M := M₁)
  let n := hfin.choose
  let s : Fin n → M₁ := hfin.choose_spec.choose
  let hs : Submodule.span K[X] (Set.range s) = ⊤ := hfin.choose_spec.choose_spec
  let N : ℕ := ((Finset.univ : Finset (Fin n)).biUnion fun i ↦ (G (s i)).coeff.support).sup id + 1
  have hcoeff_map : ∀ (f : PolynomialModule K M₂ →ₗ[K] PolynomialModule K M₂)
      (P : PolynomialModule K (PolynomialModule K M₂)) (k : ℕ),
      (PolynomialModule.map K f P).coeff k = f (P.coeff k) := by
    intro f P k
    induction P using PolynomialModule.induction_linear with
    | zero => simp
    | add u v hu hv =>
      rw [(PolynomialModule.map K f).map_add, PolynomialModule.coeff_add, Finsupp.add_apply, hu,
        hv, PolynomialModule.coeff_add, Finsupp.add_apply, f.map_add]
    | single m p =>
      simp only [PolynomialModule.map_single, PolynomialModule.coeff_single, Finsupp.single_apply]
      split_ifs <;> simp
  have hpoly : ∀ (p : K[X]) (a : M₁) (k : ℕ),
      (G (p • a)).coeff k = Polynomial.aeval (shiftMul K M₂) p ((G a).coeff k) := by
    intro p a k
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [add_smul, G.map_add, PolynomialModule.coeff_add, Finsupp.add_apply, hp, hq,
        Polynomial.aeval_add, LinearMap.add_apply]
    | monomial m r =>
      have hpow : ∀ (j : ℕ) (x : M₁),
          (G ((Polynomial.X : K[X]) ^ j • x)).coeff k = (shiftMul K M₂ ^ j) ((G x).coeff k) := by
        intro j x
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', mul_smul, hG, hcoeff_map, ih, pow_succ', mul_apply_eq_comp]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap, mul_smul,
        IsScalarTower.algebraMap_smul, G.map_smul, polyMod_coeff_smul, hpow, map_mul,
        mul_apply_eq_comp, AlgHom.commutes, Module.algebraMap_end_apply, map_pow,
        Polynomial.aeval_X]
  have hvanish : ∀ (a : M₁) (k : ℕ), N ≤ k → (G a).coeff k = 0 := by
    intro a k hk
    have ha : a ∈ Submodule.span K[X] (Set.range s) := hs.symm ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      by_contra hne
      have hmem : k ∈ (Finset.univ : Finset (Fin n)).biUnion fun j ↦ (G (s j)).coeff.support :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hne⟩
      have hle : k ≤ ((Finset.univ : Finset (Fin n)).biUnion
          fun j ↦ (G (s j)).coeff.support).sup id := Finset.le_sup (f := id) hmem
      omega
    | zero => simp
    | add x y _ _ hx hy =>
      rw [G.map_add, PolynomialModule.coeff_add, Finsupp.add_apply, hx, hy, add_zero]
    | smul p x _ hx => simp [hpoly, hx]
  let mkCoeff (k : ℕ) : ConformalLinearMap K M₁ M₂ :=
    { toLinearMap :=
        { toFun := fun a ↦ (G a).coeff k
          map_add' := fun a b ↦ by rw [G.map_add, PolynomialModule.coeff_add, Finsupp.add_apply]
          map_smul' := fun r a ↦ by
            simp only [RingHom.id_apply, G.map_smul, polyMod_coeff_smul] }
      map_partial' := fun a ↦ by
        change (G ((Polynomial.X : K[X]) • a)).coeff k = shiftMul K M₂ ((G a).coeff k)
        rw [hG, hcoeff_map] }
  PolynomialModule.ofCoeff K <| Finsupp.onFinset (Finset.range N) mkCoeff fun k hk ↦ by
    by_contra hklt
    rw [Finset.mem_range, not_lt] at hklt
    apply hk
    refine ConformalLinearMap.ext fun a ↦ ?_
    exact hvanish a k hklt

@[simp]
theorem ofConformalPolyCoeff_coeff [Module.Finite K[X] M₁]
    (G : M₁ →ₗ[K] PolynomialModule K (PolynomialModule K M₂))
    (hG : ∀ a : M₁, G ((Polynomial.X : K[X]) • a) = PolynomialModule.map K (shiftMul K M₂) (G a))
    (k : ℕ) (a : M₁) :
    ((ofConformalPolyCoeff G hG).coeff k) a = (G a).coeff k := by
  dsimp only [ofConformalPolyCoeff]
  rw [PolynomialModule.coeff_ofCoeff, Finsupp.onFinset_apply]
  rfl

end ConformalLinearMap

end ConformalLinearMap

section ConformalDual

variable (K U : Type*) [CommRing K] [AddCommGroup U] [Module K U] [Module K[X] U]
  [IsScalarTower K K[X] U]

/-- The conformal dual $U^{*c} = \mathrm{CHom}(U, K)$ of a $K[\partial]$-module $U$, where $K$
carries the trivial $K[\partial]$-module structure `TrivialPartial K`. -/
abbrev ConformalDual := ConformalLinearMap K U (TrivialPartial K)

private lemma equivPolynomialSelf_single (k : ℕ) (r : K) :
    PolynomialModule.equivPolynomialSelf (PolynomialModule.single K k r) =
      Polynomial.monomial k r := rfl

private lemma equivPolynomialSelf_symm_monomial (k : ℕ) (r : K) :
    PolynomialModule.equivPolynomialSelf.symm (Polynomial.monomial k r) =
      PolynomialModule.single K k r := rfl

/-- Canonical $K[\partial]$-linear equivalence between `PolynomialModule K (TrivialPartial K)`
and `K[X]` (where `X` acts by multiplication). -/
@[expose] def trivPolyEquiv : PolynomialModule K (TrivialPartial K) ≃ₗ[K[X]] K[X] where
  toFun P := PolynomialModule.equivPolynomialSelf
    (PolynomialModule.map K (Module.AEval.of K K (0 : K)).symm.toLinearMap P)
  invFun q := PolynomialModule.map K (Module.AEval.of K K (0 : K)).toLinearMap
    (PolynomialModule.equivPolynomialSelf.symm q)
  left_inv P := by
    induction P using PolynomialModule.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single k x =>
      dsimp only
      rw [PolynomialModule.map_single, LinearEquiv.coe_toLinearMap, equivPolynomialSelf_single,
        equivPolynomialSelf_symm_monomial, PolynomialModule.map_single,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  right_inv q := by
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial k r =>
      dsimp only
      rw [equivPolynomialSelf_symm_monomial, PolynomialModule.map_single,
        LinearEquiv.coe_toLinearMap, PolynomialModule.map_single, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply, equivPolynomialSelf_single]
  map_add' x y := by simp
  map_smul' p P := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [PolynomialModule.map_smul, Algebra.algebraMap_self, Polynomial.map_id,
      LinearEquiv.map_smul, smul_eq_mul]

@[simp]
theorem trivPolyEquiv_single (k : ℕ) (x : TrivialPartial K) :
    trivPolyEquiv K (PolynomialModule.single K k x) =
      Polynomial.monomial k ((Module.AEval.of K K (0 : K)).symm x) := by
  simp [trivPolyEquiv]

theorem shiftMul_trivialPartial_eq (P : PolynomialModule K (TrivialPartial K)) :
    shiftMul K (TrivialPartial K) P = (Polynomial.X : K[X]) • P := by
  have hpart : partialPolyMap K (TrivialPartial K) P = 0 := by
    induction P using PolynomialModule.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
    | single k x => simp [trivialPartial_X_smul]
  rw [shiftMul_apply, hpart, zero_add]

theorem conformalDual_map_poly_smul (f : ConformalDual K U) (p : K[X]) (u : U) :
    f (p • u) = p • f u := by
  rw [f.map_poly_smul]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, add_smul]
  | monomial n r =>
    have hpow : ∀ (k : ℕ) (P : PolynomialModule K (TrivialPartial K)),
        (shiftMul K (TrivialPartial K) ^ k) P = (Polynomial.X : K[X]) ^ k • P := by
      intro k P
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, shiftMul_trivialPartial_eq, ← mul_smul, pow_succ']
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, mul_apply_eq_comp, map_pow,
      Polynomial.aeval_X, Polynomial.C_eq_algebraMap, AlgHom.commutes,
      Module.algebraMap_end_apply, hpow, mul_smul, IsScalarTower.algebraMap_smul]

/-- Canonical $K$-linear equivalence `ConformalDual K U ≃ₗ[K] (U →ₗ[K[X]] K[X])`. -/
@[expose] def conformalDualEquivPolyHom : ConformalDual K U ≃ₗ[K] (U →ₗ[K[X]] K[X]) where
  toFun f :=
    { toFun := fun u ↦ trivPolyEquiv K (f u)
      map_add' := fun a b ↦ by simp
      map_smul' := fun p a ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, conformalDual_map_poly_smul,
          LinearEquiv.map_smul] }
  invFun g :=
    { toLinearMap :=
        { toFun := fun u ↦ (trivPolyEquiv K).symm (g u)
          map_add' := fun a b ↦ by simp
          map_smul' := fun r a ↦ by
            simp only [RingHom.id_apply]
            have hsmul : g (r • a) = r • g a := by
              rw [← IsScalarTower.algebraMap_smul K[X] r a, g.map_smul,
                IsScalarTower.algebraMap_smul]
            rw [hsmul, ← IsScalarTower.algebraMap_smul K[X] r (g a), LinearEquiv.map_smul,
              IsScalarTower.algebraMap_smul] }
      map_partial' := fun a ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, shiftMul_trivialPartial_eq, g.map_smul,
          LinearEquiv.map_smul] }
  left_inv f := ConformalLinearMap.ext fun u ↦ by simp
  right_inv g := LinearMap.ext fun u ↦ by simp
  map_add' f g := LinearMap.ext fun u ↦ by simp
  map_smul' r f := LinearMap.ext fun u ↦ by
    simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      ConformalLinearMap.smul_apply]
    rw [← IsScalarTower.algebraMap_smul K[X] r (f u), LinearEquiv.map_smul,
      IsScalarTower.algebraMap_smul]

@[simp]
theorem conformalDualEquivPolyHom_apply (f : ConformalDual K U) (u : U) :
    conformalDualEquivPolyHom K U f u = trivPolyEquiv K (f u) := rfl

@[simp]
theorem conformalDualEquivPolyHom_symm_apply (g : U →ₗ[K[X]] K[X]) (u : U) :
    (conformalDualEquivPolyHom K U).symm g u = (trivPolyEquiv K).symm (g u) := rfl

variable {K U}

/-- Every conformal linear functional `f : ConformalDual K U` vanishes on $K[\partial]$-torsion
elements when $K$ is an integral domain. -/
theorem conformalDual_apply_eq_zero_of_torsion [IsDomain K] (f : ConformalDual K U)
    {p : K[X]} (hp : p ≠ 0) {u : U} (hu : p • u = 0) : f u = 0 := by
  have heq : p * (conformalDualEquivPolyHom K U f u) = 0 := by
    have := (conformalDualEquivPolyHom K U f).map_smul p u
    rw [hu, map_zero, smul_eq_mul] at this
    exact this.symm
  rcases mul_eq_zero.mp heq with rfl | h0
  · exact (hp rfl).elim
  · rw [conformalDualEquivPolyHom_apply] at h0
    exact (trivPolyEquiv K).injective (by simpa using h0)

/-- Every conformal dual of `TrivialPartial K` is trivial (`Subsingleton`) over an integral
domain $K$. -/
theorem conformalDual_trivialPartial_subsingleton [IsDomain K] :
    Subsingleton (ConformalDual K (TrivialPartial K)) := by
  refine ⟨fun f g ↦ ConformalLinearMap.ext fun x ↦ ?_⟩
  rw [conformalDual_apply_eq_zero_of_torsion f Polynomial.X_ne_zero (trivialPartial_X_smul K x),
    conformalDual_apply_eq_zero_of_torsion g Polynomial.X_ne_zero (trivialPartial_X_smul K x)]

variable (K U)

/-- On a free $K[\partial]$-module $U$, `ConformalDual K U` is $K[\partial]$-linearly isomorphic
to `Module.Free.ChooseBasisIndex K[X] U → K[X]` via evaluation at $-\lambda$. -/
def conformalDualBasisFunEquiv [Module.Free K[X] U] [Module.Finite K[X] U] :
    ConformalDual K U ≃ₗ[K[X]] (Module.Free.ChooseBasisIndex K[X] U → K[X]) where
  toFun f i := (trivPolyEquiv K (f (Module.Free.chooseBasis K[X] U i))).comp (-Polynomial.X)
  invFun c := (conformalDualEquivPolyHom K U).symm
    ((Module.Free.chooseBasis K[X] U).constr K[X] (fun i ↦ (c i).comp (-Polynomial.X)))
  left_inv f := by
    apply (conformalDualEquivPolyHom K U).injective
    apply (Module.Free.chooseBasis K[X] U).ext
    intro i
    simp [Polynomial.comp_neg_X_comp_neg_X]
  right_inv c := by
    funext i
    simp [Polynomial.comp_neg_X_comp_neg_X]
  map_add' f g := by funext i; simp [Polynomial.add_comp]
  map_smul' p f := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ConformalLinearMap.poly_smul_apply]
    rw [LinearEquiv.map_smul, smul_eq_mul, Polynomial.mul_comp,
      Polynomial.comp_neg_X_comp_neg_X]

instance instModuleFreeConformalDual [Module.Free K[X] U] [Module.Finite K[X] U] :
    Module.Free K[X] (ConformalDual K U) :=
  Module.Free.of_equiv (conformalDualBasisFunEquiv K U).symm

instance instModuleFiniteConformalDual [Module.Free K[X] U] [Module.Finite K[X] U] :
    Module.Finite K[X] (ConformalDual K U) :=
  Module.Finite.equiv (conformalDualBasisFunEquiv K U).symm

/-- Canonical $K[\partial]$-linear double-dual evaluation $U \to (U^{*c})^{*c}$ given by
`doubleDualEval K U u f = substNegShift (f u)`, i.e. $u_\lambda(f) = f_{-\lambda}(u)$. -/
@[expose] def doubleDualEval : U →ₗ[K[X]] ConformalDual K (ConformalDual K U) where
  toFun u :=
    { toLinearMap :=
        { toFun := fun f ↦ substNegShift K (TrivialPartial K) (f u)
          map_add' := fun f g ↦ by simp
          map_smul' := fun r f ↦ by simp }
      map_partial' := fun f ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, ConformalLinearMap.partial_smul_apply,
          map_neg]
        have hX : substNegShift K (TrivialPartial K) ((Polynomial.X : K[X]) • f u) =
            -shiftMul K (TrivialPartial K) (substNegShift K (TrivialPartial K) (f u)) :=
          substNegShift_X_smul K (TrivialPartial K) (f u)
        rw [hX, neg_neg] }
  map_add' u v := ConformalLinearMap.ext fun f ↦ by simp
  map_smul' p u := ConformalLinearMap.ext fun f ↦ by
    simp only [RingHom.id_apply, ConformalLinearMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      ConformalLinearMap.poly_smul_apply, conformalDual_map_poly_smul]
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [add_smul, Polynomial.add_comp, map_add] at hp hq ⊢
      rw [hp, hq]
    | monomial n r =>
      have hpow : ∀ (k : ℕ) (P : PolynomialModule K (TrivialPartial K)),
          substNegShift K (TrivialPartial K) ((Polynomial.X : K[X]) ^ k • P) =
            (-Polynomial.X : K[X]) ^ k • substNegShift K (TrivialPartial K) P := by
        intro k P
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_smul, substNegShift_X_smul, ih, shiftMul_trivialPartial_eq,
            pow_succ', mul_smul, neg_smul]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, mul_smul, mul_smul,
        Polynomial.C_eq_algebraMap, IsScalarTower.algebraMap_smul, map_smul, hpow,
        IsScalarTower.algebraMap_smul]

@[simp]
theorem doubleDualEval_apply (u : U) (f : ConformalDual K U) :
    doubleDualEval K U u f = substNegShift K (TrivialPartial K) (f u) := rfl

/-- On a finitely generated free $K[\partial]$-module $U$, `doubleDualEval K U` is bijective. -/
theorem doubleDualEval_bijective [Module.Free K[X] U] [Module.Finite K[X] U] :
    Function.Bijective (doubleDualEval K U) := by
  let b := Module.Free.chooseBasis K[X] U
  let eU : U ≃ₗ[K[X]] (Module.Free.ChooseBasisIndex K[X] U → K[X]) := b.equivFun
  let eD : ConformalDual K U ≃ₗ[K[X]] (Module.Free.ChooseBasisIndex K[X] U → K[X]) :=
    conformalDualBasisFunEquiv K U
  let bD := (Pi.basisFun K[X] (Module.Free.ChooseBasisIndex K[X] U)).map eD.symm
  have htriv_subst : ∀ P : PolynomialModule K (TrivialPartial K),
      trivPolyEquiv K (substNegShift K (TrivialPartial K) P) =
        (trivPolyEquiv K P).comp (-Polynomial.X) := by
    intro P
    induction P using PolynomialModule.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, Polynomial.add_comp]
    | single k x =>
      induction k with
      | zero => simp [Polynomial.C_comp]
      | succ k ih =>
        have hX : PolynomialModule.single K (k + 1) x =
            (Polynomial.X : K[X]) • PolynomialModule.single K k x := by
          rw [← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_single,
            one_smul, add_comm]
        rw [hX, substNegShift_X_smul, shiftMul_trivialPartial_eq, map_neg, LinearEquiv.map_smul,
          LinearEquiv.map_smul, smul_eq_mul, smul_eq_mul, ih, Polynomial.mul_comp,
          Polynomial.X_comp, neg_mul]
  have hcoord : ∀ (u : U) (i : Module.Free.ChooseBasisIndex K[X] U),
      (trivPolyEquiv K (doubleDualEval K U u (bD i))).comp (-Polynomial.X) = eU u i := by
    intro u i
    rw [doubleDualEval_apply, htriv_subst, Polynomial.comp_neg_X_comp_neg_X]
    have hbi : ∀ j, bD i (b j) = if j = i then PolynomialModule.single K 0
        (Module.AEval.of K K (0 : K) 1) else 0 := by
      intro j
      have hev : (trivPolyEquiv K (bD i (b j))).comp (-Polynomial.X) =
          Pi.basisFun K[X] (Module.Free.ChooseBasisIndex K[X] U) i j := by
        change eD (bD i) j = Pi.basisFun K[X] _ i j
        have hbD : eD (bD i) = Pi.basisFun K[X] _ i := by
          simp [bD]
        rw [hbD]
      have hev' := congrArg (fun p : K[X] ↦ p.comp (-Polynomial.X)) hev
      rw [Polynomial.comp_neg_X_comp_neg_X, Pi.basisFun_apply] at hev'
      apply (trivPolyEquiv K).injective
      rw [hev']
      split_ifs with hj
      · subst hj; simp [Polynomial.one_comp]
      · simp [Polynomial.zero_comp, hj]
    have hu : u = ∑ j, b.repr u j • b j := (b.sum_repr u).symm
    conv_lhs => rw [hu]
    rw [← ConformalLinearMap.toLinearMap_apply, map_sum]
    simp only [ConformalLinearMap.toLinearMap_apply, conformalDual_map_poly_smul, hbi]
    rw [Finset.sum_eq_single i]
    · simp [eU, b]
    · intro j _ hj; simp [hj]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  constructor
  · intro u v huv
    apply eU.injective
    funext i
    rw [← hcoord u i, ← hcoord v i, huv]
  · intro F
    let u := eU.symm (fun i ↦ (trivPolyEquiv K (F (bD i))).comp (-Polynomial.X))
    have hbasis_eq : ∀ i, doubleDualEval K U u (bD i) = F (bD i) := by
      intro i
      have hc := hcoord u i
      rw [show eU u i = (trivPolyEquiv K (F (bD i))).comp (-Polynomial.X) from
        congrFun (eU.apply_symm_apply _) i] at hc
      have hc' := congrArg (fun p : K[X] ↦ p.comp (-Polynomial.X)) hc
      simp only [Polynomial.comp_neg_X_comp_neg_X] at hc'
      exact (trivPolyEquiv K).injective hc'
    refine ⟨u, ConformalLinearMap.ext fun f ↦ ?_⟩
    have hf : f = ∑ i, eD f i • bD i := by
      have h1 : eD f = ∑ i, eD f i • Pi.basisFun K[X] _ i := by
        funext j; simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]
      apply eD.injective
      rw [map_sum]
      simpa [bD, LinearEquiv.map_smul] using h1
    rw [hf, ← ConformalLinearMap.toLinearMap_apply, map_sum,
      ← ConformalLinearMap.toLinearMap_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ConformalLinearMap.toLinearMap_apply, ConformalLinearMap.toLinearMap_apply,
      conformalDual_map_poly_smul, conformalDual_map_poly_smul, hbasis_eq i]

/-- On a finitely generated free $K[\partial]$-module $U$, the canonical double-dual map
`doubleDualEval K U : U →ₗ[K[X]] ConformalDual K (ConformalDual K U)` is a $K[\partial]$-linear
isomorphism. -/
@[expose]
def doubleDualEquiv [Module.Free K[X] U] [Module.Finite K[X] U] :
    U ≃ₗ[K[X]] ConformalDual K (ConformalDual K U) :=
  LinearEquiv.ofBijective (doubleDualEval K U) (doubleDualEval_bijective K U)

@[simp]
theorem doubleDualEquiv_apply [Module.Free K[X] U] [Module.Finite K[X] U] (u : U) :
    doubleDualEquiv K U u = doubleDualEval K U u := rfl

end ConformalDual

section PolyEvalHelpers

variable (K : Type*) [CommRing K] {σ : Type*}

/-- Substitute $\partial = \mathrm{C}\,X$ with `ξ : MvPolynomial σ K[X]` inside
`MvPolynomial σ K[X]` while leaving the spectral variables `MvPolynomial.X s` unchanged. -/
def substPartial (ξ : MvPolynomial σ K[X]) :
    MvPolynomial σ K[X] →ₐ[K] MvPolynomial σ K[X] where
  toRingHom := MvPolynomial.eval₂Hom (Polynomial.aeval ξ).toRingHom MvPolynomial.X
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply K K[X] (MvPolynomial σ K[X]), MvPolynomial.algebraMap_eq]
    dsimp
    rw [MvPolynomial.eval₂_C, AlgHom.coe_toRingHom, Polynomial.C_eq_algebraMap, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K K[X] (MvPolynomial σ K[X]), MvPolynomial.algebraMap_eq]

@[simp]
theorem substPartial_C (ξ : MvPolynomial σ K[X]) (g : K[X]) :
    substPartial K ξ (MvPolynomial.C g) = Polynomial.aeval ξ g := by
  simp [substPartial]

@[simp]
theorem substPartial_X (ξ : MvPolynomial σ K[X]) (s : σ) :
    substPartial K ξ (MvPolynomial.X s) = MvPolynomial.X s := by
  simp [substPartial]

@[simp]
theorem substPartial_map_C (ξ : MvPolynomial σ K[X]) (q : MvPolynomial σ K) :
    substPartial K ξ (MvPolynomial.map Polynomial.C q) = MvPolynomial.map Polynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [Polynomial.C_eq_algebraMap]
  | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X q s h => simp only [map_mul, MvPolynomial.map_X, substPartial_X, h]

theorem substPartial_C_X (ξ : MvPolynomial σ K[X]) :
    substPartial K ξ (MvPolynomial.C Polynomial.X) = ξ := by
  simp

theorem evalMapAt_polyEndHom_of_anticonformal {M N : Type*}
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
    (p : MvPolynomial σ K[X]) (F : N →ₗ[K] PolynomialModule K M)
    (hF : ∀ n, F ((Polynomial.X : K[X]) • n) = -((Polynomial.X : K[X]) • F n))
    (r : MvPolynomial σ K[X]) (v : MvPolynomial σ K ⊗[K] N) :
    evalMapAt K M σ p F (polyEndHom K N σ r v) =
      polyEndHom K M σ (substPartial K (-p) r) (evalMapAt K M σ p F v) := by
  induction r using MvPolynomial.induction_on generalizing v with
  | C g =>
    induction g using Polynomial.induction_on' generalizing v with
    | add g₁ g₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | monomial m c =>
      have hpow : ∀ (k : ℕ) (w : MvPolynomial σ K ⊗[K] N),
          evalMapAt K M σ p F (polyEndHom K N σ (MvPolynomial.C (Polynomial.X ^ k)) w) =
            polyEndHom K M σ ((-p) ^ k) (evalMapAt K M σ p F w) := by
        intro k w
        induction k generalizing w with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', map_mul, map_mul, mul_apply_eq_comp,
            evalMapAt_C_X_of_anticonformal K M σ p F hF, ih, pow_succ', map_mul,
            mul_apply_eq_comp]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap]
      have hsc : ∀ w : MvPolynomial σ K ⊗[K] N,
          polyEndHom K N σ (MvPolynomial.C (algebraMap K K[X] c)) w = c • w := by
        intro w
        have heq : MvPolynomial.C (algebraMap K K[X] c) =
            algebraMap K (MvPolynomial σ K[X]) c := by
          rw [IsScalarTower.algebraMap_apply K K[X] (MvPolynomial σ K[X]),
            MvPolynomial.algebraMap_eq]
        rw [heq, AlgHom.commutes, Module.algebraMap_end_apply]
      have hscM : ∀ w : MvPolynomial σ K ⊗[K] M,
          polyEndHom K M σ (Polynomial.aeval (-p) (algebraMap K K[X] c)) w = c • w := by
        intro w
        rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply]
      rw [map_mul, map_mul, mul_apply_eq_comp, hsc, (evalMapAt K M σ p F).map_smul, hpow,
        ← hscM, map_mul, substPartial_C, substPartial_C,
        map_pow (Polynomial.aeval (-p)), Polynomial.aeval_X, map_mul, mul_apply_eq_comp]
  | add r₁ r₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | mul_X r s h =>
    have hX : ∀ w : MvPolynomial σ K ⊗[K] N,
        evalMapAt K M σ p F (polyEndHom K N σ (MvPolynomial.X s) w) =
          polyEndHom K M σ (MvPolynomial.X s) (evalMapAt K M σ p F w) := by
      intro w
      have h1 : (MvPolynomial.X s : MvPolynomial σ K[X]) =
          MvPolynomial.map Polynomial.C (MvPolynomial.X s) := by simp
      rw [h1, polyEndHom_map_C, evalMapAt_smul, polyEndHom_map_C]
    simp only [map_mul, mul_apply_eq_comp, substPartial_X, h, hX]

theorem evalMapAt_polyEndHom_of_conformal {M N : Type*}
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
    (p : MvPolynomial σ K[X]) (F : N →ₗ[K] PolynomialModule K M)
    (hF : ∀ n, F ((Polynomial.X : K[X]) • n) = shiftMul K M (F n))
    (r : MvPolynomial σ K[X]) (v : MvPolynomial σ K ⊗[K] N) :
    evalMapAt K M σ p F (polyEndHom K N σ r v) =
      polyEndHom K M σ (substPartial K (MvPolynomial.C Polynomial.X + p) r)
        (evalMapAt K M σ p F v) := by
  induction r using MvPolynomial.induction_on generalizing v with
  | C g =>
    induction g using Polynomial.induction_on' generalizing v with
    | add g₁ g₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | monomial m c =>
      have hpow : ∀ (k : ℕ) (w : MvPolynomial σ K ⊗[K] N),
          evalMapAt K M σ p F (polyEndHom K N σ (MvPolynomial.C (Polynomial.X ^ k)) w) =
            polyEndHom K M σ ((MvPolynomial.C Polynomial.X + p) ^ k) (evalMapAt K M σ p F w) := by
        intro k w
        induction k generalizing w with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', map_mul, map_mul, mul_apply_eq_comp,
            evalMapAt_C_X_of_conformal K M σ p F hF, ih, pow_succ', map_mul,
            mul_apply_eq_comp]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap]
      have hsc : ∀ w : MvPolynomial σ K ⊗[K] N,
          polyEndHom K N σ (MvPolynomial.C (algebraMap K K[X] c)) w = c • w := by
        intro w
        have heq : MvPolynomial.C (algebraMap K K[X] c) =
            algebraMap K (MvPolynomial σ K[X]) c := by
          rw [IsScalarTower.algebraMap_apply K K[X] (MvPolynomial σ K[X]),
            MvPolynomial.algebraMap_eq]
        rw [heq, AlgHom.commutes, Module.algebraMap_end_apply]
      have hscM : ∀ w : MvPolynomial σ K ⊗[K] M,
          polyEndHom K M σ
            (Polynomial.aeval (MvPolynomial.C Polynomial.X + p) (algebraMap K K[X] c)) w =
            c • w := by
        intro w
        rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply]
      rw [map_mul, map_mul, mul_apply_eq_comp, hsc, (evalMapAt K M σ p F).map_smul, hpow,
        ← hscM, map_mul, substPartial_C, substPartial_C,
        map_pow (Polynomial.aeval (MvPolynomial.C Polynomial.X + p)), Polynomial.aeval_X,
        map_mul, mul_apply_eq_comp]
  | add r₁ r₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | mul_X r s h =>
    have hX : ∀ w : MvPolynomial σ K ⊗[K] N,
        evalMapAt K M σ p F (polyEndHom K N σ (MvPolynomial.X s) w) =
          polyEndHom K M σ (MvPolynomial.X s) (evalMapAt K M σ p F w) := by
      intro w
      have h1 : (MvPolynomial.X s : MvPolynomial σ K[X]) =
          MvPolynomial.map Polynomial.C (MvPolynomial.X s) := by simp
      rw [h1, polyEndHom_map_C, evalMapAt_smul, polyEndHom_map_C]
    simp only [map_mul, mul_apply_eq_comp, substPartial_X, h, hX]

theorem evalMapAt_substNegShift {M N : Type*}
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    [AddCommGroup N] [Module K N]
    (p : MvPolynomial σ K[X]) (F : N →ₗ[K] PolynomialModule K M)
    (v : MvPolynomial σ K ⊗[K] N) :
    evalMapAt K M σ p ((substNegShift K M).comp F) v =
      evalMapAt K M σ (-MvPolynomial.C Polynomial.X - p) F v := by
  induction v using TensorProduct.inductionOn with
  | tmul q n =>
    simp only [evalMapAt_tmul, LinearMap.comp_apply, evalOnePolyAt_substNegShift]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem evalMapAt_evalOnePolyAt_single_of_anticonformal {M₂ M₃ : Type*}
    [AddCommGroup M₂] [Module K M₂] [Module K[X] M₂] [IsScalarTower K K[X] M₂]
    [AddCommGroup M₃] [Module K M₃] [Module K[X] M₃] [IsScalarTower K K[X] M₃]
    (p q : MvPolynomial σ K[X]) (G : M₂ →ₗ[K] PolynomialModule K M₃)
    (hG : ∀ m, G ((Polynomial.X : K[X]) • m) = -((Polynomial.X : K[X]) • G m))
    (k : ℕ) (m : M₂) :
    evalMapAt K M₃ σ p G (evalOnePolyAt K M₂ σ q (PolynomialModule.single K k m)) =
      polyEndHom K M₃ σ (substPartial K (-p) q ^ k) (evalOnePolyAt K M₃ σ p (G m)) := by
  rw [evalOnePolyAt_single, evalMapAt_polyEndHom_of_anticonformal K p G hG, map_pow,
    evalMapAt_one_tmul]

theorem evalMapAt_evalOnePolyAt_single_of_conformal {M₂ M₃ : Type*}
    [AddCommGroup M₂] [Module K M₂] [Module K[X] M₂] [IsScalarTower K K[X] M₂]
    [AddCommGroup M₃] [Module K M₃] [Module K[X] M₃] [IsScalarTower K K[X] M₃]
    (p q : MvPolynomial σ K[X]) (G : M₂ →ₗ[K] PolynomialModule K M₃)
    (hG : ∀ m, G ((Polynomial.X : K[X]) • m) = shiftMul K M₃ (G m))
    (k : ℕ) (m : M₂) :
    evalMapAt K M₃ σ p G (evalOnePolyAt K M₂ σ q (PolynomialModule.single K k m)) =
      polyEndHom K M₃ σ (substPartial K (MvPolynomial.C Polynomial.X + p) q ^ k)
        (evalOnePolyAt K M₃ σ p (G m)) := by
  rw [evalOnePolyAt_single, evalMapAt_polyEndHom_of_conformal K p G hG, map_pow,
    evalMapAt_one_tmul]

theorem evalMapAt_lTensor {M₁ M₂ N₁ N₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [Module K[X] M₁] [IsScalarTower K K[X] M₁]
    [AddCommGroup M₂] [Module K M₂] [Module K[X] M₂] [IsScalarTower K K[X] M₂]
    [AddCommGroup N₁] [Module K N₁]
    [AddCommGroup N₂] [Module K N₂]
    (hN : N₁ →ₗ[K] N₂) (hM : M₁ →ₗ[K[X]] M₂)
    (p : MvPolynomial σ K[X]) (F₁ : N₁ →ₗ[K] PolynomialModule K M₁)
    (F₂ : N₂ →ₗ[K] PolynomialModule K M₂)
    (hF : ∀ n, PolynomialModule.map K (hM.restrictScalars K) (F₁ n) = F₂ (hN n))
    (v : MvPolynomial σ K ⊗[K] N₁) :
    LinearMap.lTensor (MvPolynomial σ K) (hM.restrictScalars K) (evalMapAt K M₁ σ p F₁ v) =
      evalMapAt K M₂ σ p F₂ (LinearMap.lTensor (MvPolynomial σ K) hN v) := by
  induction v using TensorProduct.inductionOn with
  | tmul q n =>
    simp only [evalMapAt_tmul, LinearMap.lTensor_tmul]
    have hsm : ∀ (w : MvPolynomial σ K ⊗[K] M₁),
        LinearMap.lTensor (MvPolynomial σ K) (hM.restrictScalars K) (q • w) =
          q • LinearMap.lTensor (MvPolynomial σ K) (hM.restrictScalars K) w := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul r m =>
        simp only [smul_tmul', smul_eq_mul, LinearMap.lTensor_tmul]
      | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
    rw [hsm, evalOnePolyAt_map, hF]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem evalMapAt_sub_left {M N : Type*}
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    [AddCommGroup N] [Module K N]
    (p : MvPolynomial σ K[X]) (F₁ F₂ : N →ₗ[K] PolynomialModule K M)
    (v : MvPolynomial σ K ⊗[K] N) :
    evalMapAt K M σ p (F₁ - F₂) v = evalMapAt K M σ p F₁ v - evalMapAt K M σ p F₂ v := by
  induction v using TensorProduct.inductionOn with
  | tmul q n =>
    simp only [evalMapAt_tmul, LinearMap.sub_apply, map_sub, smul_sub]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel

theorem evalMapAt_neg_left {M N : Type*}
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    [AddCommGroup N] [Module K N]
    (p : MvPolynomial σ K[X]) (F : N →ₗ[K] PolynomialModule K M)
    (v : MvPolynomial σ K ⊗[K] N) :
    evalMapAt K M σ p (-F) v = -evalMapAt K M σ p F v := by
  induction v using TensorProduct.inductionOn with
  | tmul q n => simp only [evalMapAt_tmul, LinearMap.neg_apply, map_neg, smul_neg]
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]

theorem evalMapAt_zero_left {M N : Type*}
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    [AddCommGroup N] [Module K N]
    (p : MvPolynomial σ K[X]) (v : MvPolynomial σ K ⊗[K] N) :
    evalMapAt K M σ p (0 : N →ₗ[K] PolynomialModule K M) v = 0 := by
  induction v using TensorProduct.inductionOn with
  | tmul q n => simp only [evalMapAt_tmul, LinearMap.zero_apply, map_zero, smul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

theorem evalMapAt_add_left {M N : Type*}
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    [AddCommGroup N] [Module K N]
    (p : MvPolynomial σ K[X]) (F₁ F₂ : N →ₗ[K] PolynomialModule K M)
    (v : MvPolynomial σ K ⊗[K] N) :
    evalMapAt K M σ p (F₁ + F₂) v = evalMapAt K M σ p F₁ v + evalMapAt K M σ p F₂ v := by
  induction v using TensorProduct.inductionOn with
  | tmul q n => simp only [evalMapAt_tmul, LinearMap.add_apply, map_add, smul_add]
  | add x y hx hy => simp only [map_add, hx, hy]; abel

theorem evalMapAt_smul_left {M N : Type*}
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    [AddCommGroup N] [Module K N]
    (p : MvPolynomial σ K[X]) (r : K) (F : N →ₗ[K] PolynomialModule K M)
    (v : MvPolynomial σ K ⊗[K] N) :
    evalMapAt K M σ p (r • F) v = r • evalMapAt K M σ p F v := by
  induction v using TensorProduct.inductionOn with
  | tmul q n =>
    simp only [evalMapAt_tmul, LinearMap.smul_apply, map_smul, smul_comm _ r]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]


theorem polySubst_evalMapAt_evalOnePolyAt_conformal_eq {M N : Type*}
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
    {τ : Type*} (g : σ → MvPolynomial τ K[X])
    (p₀ q₀ : MvPolynomial σ K[X]) (p q : MvPolynomial τ K[X])
    (F : N →ₗ[K] PolynomialModule K M)
    (hF : ∀ n, F ((Polynomial.X : K[X]) • n) = shiftMul K M (F n))
    (hp : polySubstAlg K g p₀ = p)
    (hq : polySubstAlg K g (substPartial K (MvPolynomial.C Polynomial.X + p₀) q₀) =
      substPartial K (MvPolynomial.C Polynomial.X + p) q)
    (P : PolynomialModule K N) :
    polySubst K M g (evalMapAt K M σ p₀ F (evalOnePolyAt K N σ q₀ P)) =
      evalMapAt K M τ p F (evalOnePolyAt K N τ q P) := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single k n =>
    rw [evalMapAt_evalOnePolyAt_single_of_conformal K p₀ q₀ F hF, polySubst_polyEndHom, map_pow,
      polySubst_evalOnePolyAt, hp, hq, evalMapAt_evalOnePolyAt_single_of_conformal K p q F hF]

theorem polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq {M N : Type*}
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
    {τ : Type*} (g : σ → MvPolynomial τ K[X])
    (p₀ q₀ : MvPolynomial σ K[X]) (p q : MvPolynomial τ K[X])
    (G : N →ₗ[K] PolynomialModule K M)
    (hG : ∀ n, G ((Polynomial.X : K[X]) • n) = -((Polynomial.X : K[X]) • G n))
    (hp : polySubstAlg K g p₀ = p)
    (hq : polySubstAlg K g (substPartial K (-p₀) q₀) = substPartial K (-p) q)
    (P : PolynomialModule K N) :
    polySubst K M g (evalMapAt K M σ p₀ G (evalOnePolyAt K N σ q₀ P)) =
      evalMapAt K M τ p G (evalOnePolyAt K N τ q P) := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single k n =>
    rw [evalMapAt_evalOnePolyAt_single_of_anticonformal K p₀ q₀ G hG, polySubst_polyEndHom,
      map_pow, polySubst_evalOnePolyAt, hp, hq,
      evalMapAt_evalOnePolyAt_single_of_anticonformal K p q G hG]

end PolyEvalHelpers

section ProdAndTrivPolyHelpers

theorem trivPolyEquiv_smul (K : Type*) [CommRing K] (r : K)
    (P : PolynomialModule K (TrivialPartial K)) :
    trivPolyEquiv K (r • P) = r • trivPolyEquiv K P :=
  (trivPolyEquiv K).toLinearMap.map_smul_of_tower r P

theorem trivPolyEquiv_symm_smul (K : Type*) [CommRing K] (r : K) (p : K[X]) :
    (trivPolyEquiv K).symm (r • p) = r • (trivPolyEquiv K).symm p :=
  (trivPolyEquiv K).symm.toLinearMap.map_smul_of_tower r p

end ProdAndTrivPolyHelpers

end Papers.arxiv_2210_00466
