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

public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Polynomial Calculus over $K[\partial]$-Modules

This module develops the one-variable and multivariate spectral-parameter polynomial calculus over
a commutative ring $K$ for $K[\partial]$-modules (modeled canonically as `K[X]`-modules via
`[Module K[X] M] [IsScalarTower K K[X] M]` where `Polynomial.X` acts as $\partial$):

1. **The translation operator $\partial$ and trivial $K[\partial]$-modules**: `partialEnd` and
   `TrivialPartial K` (`Module.AEval K K (0 : K)`).
2. **One-variable conformal shifts and involution on `PolynomialModule K M`**: `partialPolyMap`,
   `lambdaMul`, `shiftMul` (multiplication by $\partial + \lambda$), and `substNegShift` (the
   involution $P(\lambda) \mapsto P(-\partial - \lambda)$).
3. **Multivariate spectral polynomial modules `MvPolynomial σ K ⊗[K] M`**: the commuting algebra
   action `polyEndHom : MvPolynomial σ K[X] →ₐ[K] Module.End K (MvPolynomial σ K ⊗[K] M)`,
   spectral variable substitution `polySubst`, and evaluation `evalOnePolyAt`, `evalPolyAt`,
   `evalMapAt` sending a spectral parameter $\xi$ to any polynomial expression in $\lambda_i$ and
   $\partial$.

## Main declarations

- `Papers.arxiv_2210_00466.partialEnd`, `Papers.arxiv_2210_00466.TrivialPartial`
- `Papers.arxiv_2210_00466.partialPolyMap`, `Papers.arxiv_2210_00466.lambdaMul`,
  `Papers.arxiv_2210_00466.shiftMul`, `Papers.arxiv_2210_00466.substNegShift`,
  `Papers.arxiv_2210_00466.substNegShift_substNegShift`
- `Papers.arxiv_2210_00466.polyEndHom`, `Papers.arxiv_2210_00466.polySubst`,
  `Papers.arxiv_2210_00466.evalOnePolyAt`, `Papers.arxiv_2210_00466.evalPolyAt`,
  `Papers.arxiv_2210_00466.evalMapAt`, `Papers.arxiv_2210_00466.evalOnePolyAt_X_injective`
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section PartialModule

variable (K M : Type*) [CommRing K] [AddCommGroup M] [Module K M]
  [Module K[X] M] [IsScalarTower K K[X] M]

/-- The $K$-linear translation operator $\partial = X \cdot -$ on a $K[\partial]$-module $M$. -/
@[expose] def partialEnd : Module.End K M where
  toFun m := (Polynomial.X : K[X]) • m
  map_add' _ _ := smul_add _ _ _
  map_smul' r m := by simp only [RingHom.id_apply]; exact smul_comm (Polynomial.X : K[X]) r m

lemma partialEnd_def :
    partialEnd K M =
      { toFun := fun m ↦ (Polynomial.X : K[X]) • m
        map_add' := fun _ _ ↦ smul_add _ _ _
        map_smul' := fun r m ↦ smul_comm (Polynomial.X : K[X]) r m } := rfl

@[simp, grind =]
theorem partialEnd_apply (m : M) : partialEnd K M m = (Polynomial.X : K[X]) • m := rfl

end PartialModule

section TrivialPartial

variable (K : Type*) [CommRing K]

/-- The trivial $K[\partial]$-module on $K$, where $\partial$ acts as $0$. -/
abbrev TrivialPartial := Module.AEval K K (0 : K)

theorem trivialPartial_X_smul (x : TrivialPartial K) : (Polynomial.X : K[X]) • x = 0 := by
  apply (Module.AEval.of K K (0 : K)).symm.injective
  rw [Module.AEval.of_symm_X_smul, zero_smul, map_zero]

end TrivialPartial

section EvalEnd

/-- Evaluate a polynomial module element `∑ k, λ^k m_k` under an endomorphism `F` and coefficient
map `g`, sending `∑ k, λ^k m_k` to `∑ k, F^k (g m_k)`. -/
@[expose]
def evalPolyEnd {K M M' : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup M'] [Module K M'] (F : Module.End K M') (g : M →ₗ[K] M') :
    PolynomialModule K M →ₗ[K] M' where
  toFun P := P.coeff.sum fun k m ↦ (F ^ k) (g m)
  map_add' P Q := by
    simp only [PolynomialModule.coeff_add]
    exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add])
  map_smul' r P := by
    simp only [RingHom.id_apply]
    change (r • P.coeff).sum (fun k m ↦ (F ^ k) (g m)) =
      r • P.coeff.sum (fun k m ↦ (F ^ k) (g m))
    refine (Finsupp.sum_smul_index' (fun _ ↦ by simp)).trans ?_
    rw [Finsupp.smul_sum]
    congr 1; ext k m
    simp [map_smul]

@[simp]
theorem evalPolyEnd_single {K M M' : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup M'] [Module K M'] (F : Module.End K M') (g : M →ₗ[K] M') (k : ℕ) (m : M) :
    evalPolyEnd F g (PolynomialModule.single K k m) = (F ^ k) (g m) := by
  simp only [evalPolyEnd, LinearMap.coe_mk, AddHom.coe_mk, PolynomialModule.coeff_single]
  exact Finsupp.sum_single_index (by simp)

end EvalEnd

section OneVarPoly

section LambdaMul

variable (K M : Type*) [CommRing K] [AddCommGroup M] [Module K M]

/-- Multiplication by the spectral variable $\lambda$ on `PolynomialModule K M`. -/
@[expose] def lambdaMul : Module.End K (PolynomialModule K M) where
  toFun P := (Polynomial.X : K[X]) • P
  map_add' := smul_add _
  map_smul' r P := by simp only [RingHom.id_apply]; exact smul_comm (Polynomial.X : K[X]) r P

lemma lambdaMul_def (P : PolynomialModule K M) :
    lambdaMul K M P = (Polynomial.X : K[X]) • P := rfl

@[simp]
theorem lambdaMul_apply (P : PolynomialModule K M) :
    lambdaMul K M P = (Polynomial.X : K[X]) • P := rfl

end LambdaMul

variable (K M : Type*) [CommRing K] [AddCommGroup M] [Module K M]
  [Module K[X] M] [IsScalarTower K K[X] M]

/-- Coefficientwise application of $\partial_M$ on `PolynomialModule K M` ($M[\lambda]$). -/
@[expose] def partialPolyMap : Module.End K (PolynomialModule K M) :=
  PolynomialModule.map K (partialEnd K M)

lemma partialPolyMap_def :
    partialPolyMap K M = PolynomialModule.map K (partialEnd K M) := rfl

@[simp]
theorem partialPolyMap_single (k : ℕ) (m : M) :
    partialPolyMap K M (PolynomialModule.single K k m) =
      PolynomialModule.single K k ((Polynomial.X : K[X]) • m) := by
  rw [partialPolyMap_def, PolynomialModule.map_single, partialEnd_apply]

@[simp]
theorem partialPolyMap_smul (p : K[X]) (P : PolynomialModule K M) :
    partialPolyMap K M (p • P) = p • partialPolyMap K M P := by
  rw [partialPolyMap_def, PolynomialModule.map_smul, Algebra.algebraMap_self, Polynomial.map_id]

/-- The $K$-linear operator $\partial_M + \lambda$ on
$M[\lambda] = \mathrm{PolynomialModule}\,K\,M$. -/
@[expose] def shiftMul : Module.End K (PolynomialModule K M) :=
  partialPolyMap K M + lambdaMul K M

lemma shiftMul_def : shiftMul K M = partialPolyMap K M + lambdaMul K M := rfl

@[simp]
theorem shiftMul_apply (P : PolynomialModule K M) :
    shiftMul K M P = partialPolyMap K M P + (Polynomial.X : K[X]) • P := rfl

theorem shiftMul_smul (p : K[X]) (P : PolynomialModule K M) :
    shiftMul K M (p • P) = p • shiftMul K M P := by
  simp only [shiftMul_apply, partialPolyMap_smul, smul_add, smul_comm p (Polynomial.X : K[X])]

theorem shiftMul_comm_partialPolyMap (P : PolynomialModule K M) :
    shiftMul K M (partialPolyMap K M P) = partialPolyMap K M (shiftMul K M P) := by
  simp only [shiftMul_apply, map_add, partialPolyMap_smul]

/-- Substitution $\lambda \mapsto -\partial_M - \lambda$ on $M[\lambda]$. -/
@[expose]
def substNegShift : PolynomialModule K M →ₗ[K] PolynomialModule K M :=
  evalPolyEnd (-shiftMul K M) (PolynomialModule.lsingle K 0)

@[simp]
theorem substNegShift_single (k : ℕ) (m : M) :
    substNegShift K M (PolynomialModule.single K k m) =
      ((-shiftMul K M) ^ k) (PolynomialModule.single K 0 m) :=
  evalPolyEnd_single (-shiftMul K M) (PolynomialModule.lsingle K 0) k m

theorem substNegShift_single_zero (m : M) :
    substNegShift K M (PolynomialModule.single K 0 m) = PolynomialModule.single K 0 m := by
  simp

theorem substNegShift_partialPolyMap (P : PolynomialModule K M) :
    substNegShift K M (partialPolyMap K M P) = partialPolyMap K M (substNegShift K M P) := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single k m =>
    simp only [partialPolyMap_single, substNegShift_single]
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        ((-shiftMul K M) ^ (k + 1)) (PolynomialModule.single K 0 ((Polynomial.X : K[X]) • m))
          = (-shiftMul K M)
              (((-shiftMul K M) ^ k)
                (PolynomialModule.single K 0 ((Polynomial.X : K[X]) • m))) := by
            rw [pow_succ', mul_apply_eq_comp]
        _ = (-shiftMul K M)
              (partialPolyMap K M (((-shiftMul K M) ^ k) (PolynomialModule.single K 0 m))) := by
            rw [ih]
        _ = partialPolyMap K M
              ((-shiftMul K M) (((-shiftMul K M) ^ k) (PolynomialModule.single K 0 m))) := by
            rw [LinearMap.neg_apply, shiftMul_comm_partialPolyMap, ← map_neg, ← LinearMap.neg_apply]
        _ = partialPolyMap K M
              (((-shiftMul K M) ^ (k + 1)) (PolynomialModule.single K 0 m)) := by
            rw [pow_succ', mul_apply_eq_comp]

theorem substNegShift_X_smul (P : PolynomialModule K M) :
    substNegShift K M ((Polynomial.X : K[X]) • P) = -shiftMul K M (substNegShift K M P) := by
  induction P using PolynomialModule.induction_linear with
  | zero => rw [smul_zero, map_zero, map_zero, neg_zero]
  | add p q hp hq => simp only [smul_add, map_add, hp, hq, neg_add]
  | single k m =>
    have hX : (Polynomial.X : K[X]) • PolynomialModule.single K k m =
        PolynomialModule.single K (k + 1) m := by
      rw [← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_single, one_smul,
        add_comm]
    rw [hX, substNegShift_single, substNegShift_single, pow_succ', mul_apply_eq_comp,
      LinearMap.neg_apply]

theorem substNegShift_shiftMul (P : PolynomialModule K M) :
    substNegShift K M (shiftMul K M P) = -((Polynomial.X : K[X]) • substNegShift K M P) := by
  rw [shiftMul_apply, map_add, substNegShift_partialPolyMap, substNegShift_X_smul,
    shiftMul_apply]
  abel

theorem substNegShift_neg_shiftMul (P : PolynomialModule K M) :
    substNegShift K M (-shiftMul K M P) = (Polynomial.X : K[X]) • substNegShift K M P := by
  rw [map_neg, substNegShift_shiftMul, neg_neg]

@[simp]
theorem substNegShift_substNegShift (P : PolynomialModule K M) :
    substNegShift K M (substNegShift K M P) = P := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single k m =>
    rw [substNegShift_single]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, LinearMap.neg_apply, substNegShift_neg_shiftMul, ih,
        ← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_single, one_smul,
        add_comm]

theorem substNegShift_comp_map {N : Type*} [AddCommGroup N] [Module K N]
    [Module K[X] N] [IsScalarTower K K[X] N] (f : M →ₗ[K[X]] N) (P : PolynomialModule K M) :
    PolynomialModule.map K (f.restrictScalars K) (substNegShift K M P) =
      substNegShift K N (PolynomialModule.map K (f.restrictScalars K) P) := by
  have hmap_shift : ∀ Q : PolynomialModule K M,
      PolynomialModule.map K (f.restrictScalars K) (shiftMul K M Q) =
        shiftMul K N (PolynomialModule.map K (f.restrictScalars K) Q) := by
    intro Q
    rw [shiftMul_apply, map_add, shiftMul_apply, PolynomialModule.map_smul,
      Algebra.algebraMap_self, Polynomial.map_id]
    congr 1
    induction Q using PolynomialModule.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single k m =>
      simp only [partialPolyMap_single, PolynomialModule.map_single, LinearMap.coe_restrictScalars,
        f.map_smul]
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single k m =>
    simp only [substNegShift_single, PolynomialModule.map_single, LinearMap.coe_restrictScalars]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, LinearMap.neg_apply, map_neg, hmap_shift, ih,
        pow_succ', mul_apply_eq_comp, LinearMap.neg_apply]

end OneVarPoly

section MultiVarPoly

section PolyAction

variable (K M : Type*) [CommRing K] [AddCommGroup M] [Module K M]
  [Module K[X] M] [IsScalarTower K K[X] M] (σ : Type*)

/-- Left multiplication action of `MvPolynomial σ K` on `MvPolynomial σ K ⊗[K] M` as a
$K$-algebra homomorphism into `Module.End K`. -/
@[expose] def leftAction : MvPolynomial σ K →ₐ[K] Module.End K (MvPolynomial σ K ⊗[K] M) where
  toFun q :=
    { toFun := fun v ↦ q • v
      map_add' := fun _ _ ↦ smul_add _ _ _
      map_smul' := fun r v ↦ by simp only [RingHom.id_apply]; rw [smul_comm] }
  map_one' := by ext v; simp
  map_mul' q₁ q₂ := by ext v; simp [mul_smul]
  map_zero' := by ext v; simp
  map_add' q₁ q₂ := by ext v; simp [add_smul]
  commutes' r := by
    refine LinearMap.ext fun v ↦ TensorProduct.inductionOn v (fun q m ↦ ?_) (fun x y hx hy ↦ ?_)
    · change (MvPolynomial.C r : MvPolynomial σ K) • (q ⊗ₜ[K] m) = r • (q ⊗ₜ[K] m)
      rw [← MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_smul]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.algebraMap_end_apply] at hx hy ⊢
      rw [smul_add, smul_add, hx, hy]

omit [Module K[X] M] [IsScalarTower K K[X] M] in
@[simp]
theorem leftAction_apply (q : MvPolynomial σ K) (v : MvPolynomial σ K ⊗[K] M) :
    leftAction K M σ q v = q • v := rfl

/-- Right tensor action of `K[X]` (i.e. $K[\partial]$) on `MvPolynomial σ K ⊗[K] M` as a
$K$-algebra homomorphism into `Module.End K`. -/
@[expose] def partialAction : K[X] →ₐ[K] Module.End K (MvPolynomial σ K ⊗[K] M) where
  toFun g := LinearMap.lTensor (MvPolynomial σ K) (Algebra.lsmul K K[X] M g)
  map_one' := by ext q m; simp
  map_mul' g₁ g₂ := by
    refine LinearMap.ext fun v ↦ TensorProduct.inductionOn v (fun q m ↦ ?_) (fun x y hx hy ↦ ?_)
    · simp
    · simp only [map_add, hx, hy, mul_apply_eq_comp]
  map_zero' := by ext q m; simp
  map_add' g₁ g₂ := by
    refine LinearMap.ext fun v ↦ TensorProduct.inductionOn v (fun q m ↦ ?_) (fun x y hx hy ↦ ?_)
    · simp
    · simp only [map_add, LinearMap.add_apply] at hx hy ⊢; rw [hx, hy]
  commutes' r := by
    refine LinearMap.ext fun v ↦ TensorProduct.inductionOn v (fun q m ↦ ?_) (fun x y hx hy ↦ ?_)
    · simp only [Module.algebraMap_end_apply, LinearMap.lTensor_tmul, LinearMap.coe_restrictScalars,
        Algebra.lsmul_apply, IsScalarTower.algebraMap_smul, smul_tmul', smul_tmul]
    · simp only [map_add, hx, hy, Module.algebraMap_end_apply]

@[simp]
theorem partialAction_tmul (g : K[X]) (q : MvPolynomial σ K) (m : M) :
    partialAction K M σ g (q ⊗ₜ[K] m) = q ⊗ₜ[K] (g • m) := rfl

theorem partialAction_commute (g : K[X]) (q : MvPolynomial σ K) :
    Commute (partialAction K M σ g) (leftAction K M σ q) := by
  refine LinearMap.ext fun v ↦ TensorProduct.inductionOn v (fun r m ↦ ?_) (fun x y hx hy ↦ ?_)
  · simp only [mul_apply_eq_comp, leftAction_apply, smul_tmul', partialAction_tmul]
  · simp only [mul_apply_eq_comp, map_add] at hx hy ⊢; rw [hx, hy]

/-- Canonical $K$-algebra homomorphism from $K[\partial][\lambda_i]_{i \in \sigma}$ into
$\mathrm{End}_K(K[\lambda_i]_{i \in \sigma} \otimes_K M)$, where $\partial = \mathrm{C}\,X$ acts on
$M$ and $\lambda_i = \mathrm{X}\,i$ multiplies the polynomial tensor factor. -/
@[expose] def polyEndHom :
    MvPolynomial σ K[X] →ₐ[K] Module.End K (MvPolynomial σ K ⊗[K] M) :=
  (Algebra.TensorProduct.lift (partialAction K M σ) (leftAction K M σ)
    (partialAction_commute K M σ)).comp
    ((MvPolynomial.algebraTensorAlgEquiv (σ := σ) K K[X]).symm.toAlgHom.restrictScalars K)

lemma polyEndHom_def :
    polyEndHom K M σ =
      (Algebra.TensorProduct.lift (partialAction K M σ) (leftAction K M σ)
        (partialAction_commute K M σ)).comp
        ((MvPolynomial.algebraTensorAlgEquiv (σ := σ) K K[X]).symm.toAlgHom.restrictScalars K) :=
  rfl

@[simp]
theorem polyEndHom_C_tmul (g : K[X]) (q : MvPolynomial σ K) (m : M) :
    polyEndHom K M σ (MvPolynomial.C g) (q ⊗ₜ[K] m) = q ⊗ₜ[K] (g • m) := by
  have hsymm : (MvPolynomial.algebraTensorAlgEquiv (σ := σ) K K[X]).symm (MvPolynomial.C g) =
      g ⊗ₜ[K] 1 := by
    apply (MvPolynomial.algebraTensorAlgEquiv K K[X]).injective
    simp [Algebra.smul_def]
  rw [polyEndHom_def, AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.toAlgHom_apply,
    hsymm, Algebra.TensorProduct.lift_tmul, map_one, mul_apply_eq_comp, one_apply_eq_self,
    partialAction_tmul]

@[simp]
theorem polyEndHom_X_tmul (s : σ) (q : MvPolynomial σ K) (m : M) :
    polyEndHom K M σ (MvPolynomial.X s) (q ⊗ₜ[K] m) = (MvPolynomial.X s * q) ⊗ₜ[K] m := by
  rw [polyEndHom_def, AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.toAlgHom_apply,
    MvPolynomial.algebraTensorAlgEquiv_symm_X, Algebra.TensorProduct.lift_tmul, map_one,
    mul_apply_eq_comp, one_apply_eq_self, leftAction_apply, smul_tmul', smul_eq_mul]

@[simp]
theorem polyEndHom_map_C (r : MvPolynomial σ K) (v : MvPolynomial σ K ⊗[K] M) :
    polyEndHom K M σ (MvPolynomial.map Polynomial.C r) v = r • v := by
  induction v using TensorProduct.inductionOn with
  | tmul q m =>
    have hsymm :
        (MvPolynomial.algebraTensorAlgEquiv (σ := σ) K K[X]).symm
          (MvPolynomial.map (algebraMap K K[X]) r) = 1 ⊗ₜ[K] r :=
      MvPolynomial.algebraTensorAlgEquiv_symm_map K K[X] r
    rw [← Polynomial.algebraMap_eq]
    rw [polyEndHom_def, AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.toAlgHom_apply,
      hsymm, Algebra.TensorProduct.lift_tmul, map_one, mul_apply_eq_comp, leftAction_apply,
      one_apply_eq_self]
  | add x y hx hy =>
    rw [map_add, smul_add, hx, hy]

theorem polyEndHom_map_algebraMap (r : MvPolynomial σ K) (v : MvPolynomial σ K ⊗[K] M) :
    polyEndHom K M σ (MvPolynomial.map (algebraMap K K[X]) r) v = r • v := by
  rw [Polynomial.algebraMap_eq, polyEndHom_map_C]

theorem polyEndHom_C_X_eq_lTensor (v : MvPolynomial σ K ⊗[K] M) :
    polyEndHom K M σ (MvPolynomial.C Polynomial.X) v =
      LinearMap.lTensor (MvPolynomial σ K) (partialEnd K M) v := by
  induction v using TensorProduct.inductionOn with
  | tmul q m => simp only [polyEndHom_C_tmul, LinearMap.lTensor_tmul, partialEnd_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem polyEndHom_lTensor {N : Type*} [AddCommGroup N] [Module K N]
    [Module K[X] N] [IsScalarTower K K[X] N] (f : M →ₗ[K[X]] N)
    (p : MvPolynomial σ K[X]) (v : MvPolynomial σ K ⊗[K] M) :
    LinearMap.lTensor (MvPolynomial σ K) (f.restrictScalars K) (polyEndHom K M σ p v) =
      polyEndHom K N σ p (LinearMap.lTensor (MvPolynomial σ K) (f.restrictScalars K) v) := by
  induction p using MvPolynomial.induction_on generalizing v with
  | C g =>
    induction v using TensorProduct.inductionOn with
    | tmul q m => simp [f.map_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, LinearMap.add_apply, hp₁, hp₂]
  | mul_X p s hp =>
    simp only [map_mul, mul_apply_eq_comp, hp]
    congr 1
    induction v using TensorProduct.inductionOn with
    | tmul q m => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end PolyAction

section PolySubst

variable (K M : Type*) [CommRing K] [AddCommGroup M] [Module K M]
  [Module K[X] M] [IsScalarTower K K[X] M] {σ τ : Type*}

/-- Lift an evaluation map `f : σ → MvPolynomial τ K[X]` to a $K$-algebra homomorphism
`MvPolynomial σ K[X] →ₐ[K] MvPolynomial τ K[X]` fixing $K[\partial]$. -/
def polySubstAlg (f : σ → MvPolynomial τ K[X]) :
    MvPolynomial σ K[X] →ₐ[K] MvPolynomial τ K[X] where
  toRingHom := MvPolynomial.eval₂Hom MvPolynomial.C f
  commutes' r := by
    change MvPolynomial.eval₂Hom MvPolynomial.C f (MvPolynomial.C (Polynomial.C r)) =
      MvPolynomial.C (Polynomial.C r)
    simp

@[simp]
theorem polySubstAlg_C (f : σ → MvPolynomial τ K[X]) (g : K[X]) :
    polySubstAlg K f (MvPolynomial.C g) = MvPolynomial.C g := by
  simp [polySubstAlg]

@[simp]
theorem polySubstAlg_X (f : σ → MvPolynomial τ K[X]) (s : σ) :
    polySubstAlg K f (MvPolynomial.X s) = f s := by
  simp [polySubstAlg]

/-- Multivariate spectral substitution `MvPolynomial σ K ⊗[K] M →ₗ[K] MvPolynomial τ K ⊗[K] M`
sending each variable $\lambda_s$ to `f s : MvPolynomial τ K[X]`. -/
@[expose] def polySubst (f : σ → MvPolynomial τ K[X]) :
    (MvPolynomial σ K ⊗[K] M) →ₗ[K] (MvPolynomial τ K ⊗[K] M) :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun q m ↦ polyEndHom K M τ (MvPolynomial.aeval f q) (1 ⊗ₜ[K] m))
    (fun q₁ q₂ m ↦ by simp)
    (fun r q m ↦ by simp)
    (fun q m₁ m₂ ↦ by simp [tmul_add])
    (fun r q m ↦ by simp [tmul_smul])

@[simp]
theorem polySubst_tmul (f : σ → MvPolynomial τ K[X]) (q : MvPolynomial σ K) (m : M) :
    polySubst K M f (q ⊗ₜ[K] m) = polyEndHom K M τ (MvPolynomial.aeval f q) (1 ⊗ₜ[K] m) := rfl

theorem polySubst_one_tmul (f : σ → MvPolynomial τ K[X]) (m : M) :
    polySubst K M f (1 ⊗ₜ[K] m) = 1 ⊗ₜ[K] m := by
  simp only [polySubst_tmul, map_one, one_apply_eq_self]

theorem polySubst_polyEndHom (f : σ → MvPolynomial τ K[X]) (p : MvPolynomial σ K[X])
    (v : MvPolynomial σ K ⊗[K] M) :
    polySubst K M f (polyEndHom K M σ p v) =
      polyEndHom K M τ (polySubstAlg K f p) (polySubst K M f v) := by
  induction p using MvPolynomial.induction_on generalizing v with
  | C g =>
    induction v using TensorProduct.inductionOn with
    | tmul q m =>
      simp only [polyEndHom_C_tmul, polySubst_tmul, polySubstAlg_C]
      calc
        polyEndHom K M τ (MvPolynomial.aeval f q) (1 ⊗ₜ[K] (g • m))
          = polyEndHom K M τ (MvPolynomial.aeval f q)
              (polyEndHom K M τ (MvPolynomial.C g) (1 ⊗ₜ[K] m)) := by simp
        _ = polyEndHom K M τ (MvPolynomial.C g)
              (polyEndHom K M τ (MvPolynomial.aeval f q) (1 ⊗ₜ[K] m)) := by
              rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, LinearMap.add_apply, hp₁, hp₂]
  | mul_X p s hp =>
    simp only [map_mul, mul_apply_eq_comp, hp, polySubstAlg_X]
    congr 1
    induction v using TensorProduct.inductionOn with
    | tmul q m =>
      simp only [polyEndHom_X_tmul, polySubst_tmul, map_mul, mul_apply_eq_comp,
        MvPolynomial.aeval_X]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem polySubst_comp {υ : Type*} (g : τ → MvPolynomial υ K[X])
    (f : σ → MvPolynomial τ K[X]) (v : MvPolynomial σ K ⊗[K] M) :
    polySubst K M g (polySubst K M f v) =
      polySubst K M (fun s ↦ polySubstAlg K g (f s)) v := by
  induction v using TensorProduct.inductionOn with
  | tmul q m =>
    simp only [polySubst_tmul]
    rw [polySubst_polyEndHom, polySubst_one_tmul]
    congr 2
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add q₁ q₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X q s h => simp [h]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

@[simp]
theorem polySubst_X (v : MvPolynomial σ K ⊗[K] M) :
    polySubst K M MvPolynomial.X v = v := by
  induction v using TensorProduct.inductionOn with
  | tmul q m =>
    simp only [polySubst_tmul]
    have haeval : MvPolynomial.aeval (MvPolynomial.X : σ → MvPolynomial σ K[X]) q =
        MvPolynomial.map (algebraMap K K[X]) q := by
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add q₁ q₂ h₁ h₂ => simp [h₁, h₂]
      | mul_X q s h => simp [h]
    rw [haeval, polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => rw [map_add, hx, hy]

theorem polySubst_lTensor {N : Type*} [AddCommGroup N] [Module K N]
    [Module K[X] N] [IsScalarTower K K[X] N] (h : M →ₗ[K[X]] N)
    (f : σ → MvPolynomial τ K[X]) (v : MvPolynomial σ K ⊗[K] M) :
    LinearMap.lTensor (MvPolynomial τ K) (h.restrictScalars K) (polySubst K M f v) =
      polySubst K N f (LinearMap.lTensor (MvPolynomial σ K) (h.restrictScalars K) v) := by
  induction v using TensorProduct.inductionOn with
  | tmul q m =>
    simp only [LinearMap.lTensor_tmul, LinearMap.coe_restrictScalars, polySubst_tmul]
    rw [polyEndHom_lTensor]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end PolySubst

section EvalOneVar

variable (K M : Type*) [CommRing K] [AddCommGroup M] [Module K M]
  [Module K[X] M] [IsScalarTower K K[X] M] (σ : Type*)

/-- Evaluate a one-variable polynomial `P : PolynomialModule K M` at spectral parameter
`p : MvPolynomial σ K[X]`. -/
@[expose]
def evalOnePolyAt (p : MvPolynomial σ K[X]) :
    PolynomialModule K M →ₗ[K] (MvPolynomial σ K ⊗[K] M) :=
  evalPolyEnd (polyEndHom K M σ p) (TensorProduct.mk K (MvPolynomial σ K) M 1)

@[simp]
theorem evalOnePolyAt_single (p : MvPolynomial σ K[X]) (k : ℕ) (m : M) :
    evalOnePolyAt K M σ p (PolynomialModule.single K k m) =
      polyEndHom K M σ (p ^ k) (1 ⊗ₜ[K] m) := by
  rw [evalOnePolyAt, evalPolyEnd_single, map_pow]
  rfl

theorem evalOnePolyAt_single_zero (p : MvPolynomial σ K[X]) (m : M) :
    evalOnePolyAt K M σ p (PolynomialModule.single K 0 m) = 1 ⊗ₜ[K] m := by
  simp only [evalOnePolyAt_single, pow_zero, map_one, one_apply_eq_self]

theorem evalOnePolyAt_partialPolyMap (p : MvPolynomial σ K[X]) (P : PolynomialModule K M) :
    evalOnePolyAt K M σ p (partialPolyMap K M P) =
      polyEndHom K M σ (MvPolynomial.C Polynomial.X) (evalOnePolyAt K M σ p P) := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single k m =>
    simp only [partialPolyMap_single, evalOnePolyAt_single]
    rw [← polyEndHom_C_tmul K M σ Polynomial.X 1 m, ← mul_apply_eq_comp,
      ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm]

theorem evalOnePolyAt_X_smul (p : MvPolynomial σ K[X]) (P : PolynomialModule K M) :
    evalOnePolyAt K M σ p ((Polynomial.X : K[X]) • P) =
      polyEndHom K M σ p (evalOnePolyAt K M σ p P) := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | single k m =>
    rw [← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_single, one_smul,
      add_comm, evalOnePolyAt_single, evalOnePolyAt_single, pow_succ', map_mul,
      mul_apply_eq_comp]

theorem evalOnePolyAt_shiftMul (p : MvPolynomial σ K[X]) (P : PolynomialModule K M) :
    evalOnePolyAt K M σ p (shiftMul K M P) =
      polyEndHom K M σ (MvPolynomial.C Polynomial.X + p) (evalOnePolyAt K M σ p P) := by
  rw [shiftMul_apply, map_add, evalOnePolyAt_partialPolyMap, evalOnePolyAt_X_smul, map_add,
    LinearMap.add_apply]

theorem evalOnePolyAt_substNegShift (p : MvPolynomial σ K[X]) (P : PolynomialModule K M) :
    evalOnePolyAt K M σ p (substNegShift K M P) =
      evalOnePolyAt K M σ (-MvPolynomial.C Polynomial.X - p) P := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single k m =>
    simp only [substNegShift_single, evalOnePolyAt_single]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', neg_mul, LinearMap.neg_apply, mul_apply_eq_comp, map_neg,
        evalOnePolyAt_shiftMul, ih, pow_succ', map_mul, mul_apply_eq_comp,
        ← LinearMap.neg_apply, ← map_neg (polyEndHom K M σ)]
      congr 2
      ring

theorem evalOnePolyAt_map {N : Type*} [AddCommGroup N] [Module K N]
    [Module K[X] N] [IsScalarTower K K[X] N] (f : M →ₗ[K[X]] N)
    (p : MvPolynomial σ K[X]) (P : PolynomialModule K M) :
    LinearMap.lTensor (MvPolynomial σ K) (f.restrictScalars K) (evalOnePolyAt K M σ p P) =
      evalOnePolyAt K N σ p (PolynomialModule.map K (f.restrictScalars K) P) := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single k m =>
    simp only [evalOnePolyAt_single, PolynomialModule.map_single, LinearMap.coe_restrictScalars]
    rw [polyEndHom_lTensor]
    rfl

theorem polySubst_evalOnePolyAt {τ : Type*} (f : σ → MvPolynomial τ K[X])
    (p : MvPolynomial σ K[X]) (P : PolynomialModule K M) :
    polySubst K M f (evalOnePolyAt K M σ p P) =
      evalOnePolyAt K M τ (polySubstAlg K f p) P := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single k m =>
    simp only [evalOnePolyAt_single]
    rw [polySubst_polyEndHom, polySubst_one_tmul, map_pow]

theorem evalOnePolyAt_X_injective (s : σ) :
    Function.Injective (evalOnePolyAt K M σ (MvPolynomial.X s)) := by
  classical
  let proj : MvPolynomial σ K ⊗[K] M →ₗ[K] PolynomialModule K M :=
    TensorProduct.lift <| LinearMap.mk₂ K
      (fun (q : MvPolynomial σ K) (m : M) ↦
        MvPolynomial.aeval (fun t ↦ if t = s then (Polynomial.X : K[X]) else 0) q •
          PolynomialModule.single K 0 m)
      (fun q₁ q₂ m ↦ by rw [map_add, add_smul])
      (fun r q m ↦ by rw [map_smul, smul_assoc])
      (fun q m₁ m₂ ↦ by rw [PolynomialModule.single_add, smul_add])
      (fun r q m ↦ by rw [PolynomialModule.single_smul, smul_comm])
  have hleft : ∀ P, proj (evalOnePolyAt K M σ (MvPolynomial.X s) P) = P := by
    intro P
    induction P using PolynomialModule.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single k m =>
      have hpow : polyEndHom K M σ ((MvPolynomial.X s) ^ k) (1 ⊗ₜ[K] m) =
          (MvPolynomial.X s ^ k) ⊗ₜ[K] m := by
        have hmap : MvPolynomial.map (algebraMap K K[X]) (MvPolynomial.X s ^ k) =
            (MvPolynomial.X s : MvPolynomial σ K[X]) ^ k := by simp
        rw [← hmap, polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul, mul_one]
      rw [evalOnePolyAt_single, hpow]
      dsimp only [proj]
      rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_pow, MvPolynomial.aeval_X]
      simp only [↓reduceIte, ← Polynomial.monomial_one_right_eq_X_pow,
        PolynomialModule.monomial_smul_single, add_zero, one_smul]
  exact Function.LeftInverse.injective hleft

/-- Evaluate a polynomial family in `MvPolynomial σ K ⊗[K] PolynomialModule K M` at spectral
parameter `p : MvPolynomial σ K[X]`, preserving `MvPolynomial σ K`-scalars. -/
@[expose]
def evalPolyAt (p : MvPolynomial σ K[X]) :
    (MvPolynomial σ K ⊗[K] PolynomialModule K M) →ₗ[K] (MvPolynomial σ K ⊗[K] M) :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun (q : MvPolynomial σ K) (P : PolynomialModule K M) ↦ q • evalOnePolyAt K M σ p P)
    (fun q₁ q₂ P ↦ by rw [add_smul])
    (fun r q P ↦ by
      rw [Algebra.smul_def, mul_smul, IsScalarTower.algebraMap_smul])
    (fun q P₁ P₂ ↦ by rw [map_add, smul_add])
    (fun r q P ↦ by rw [map_smul, smul_comm])

@[simp]
theorem evalPolyAt_tmul (p : MvPolynomial σ K[X]) (q : MvPolynomial σ K)
    (P : PolynomialModule K M) :
    evalPolyAt K M σ p (q ⊗ₜ[K] P) = q • evalOnePolyAt K M σ p P := by
  simp [evalPolyAt]

theorem evalPolyAt_one_tmul (p : MvPolynomial σ K[X]) (P : PolynomialModule K M) :
    evalPolyAt K M σ p (1 ⊗ₜ[K] P) = evalOnePolyAt K M σ p P := by
  rw [evalPolyAt_tmul, one_smul]

theorem evalPolyAt_smul (p : MvPolynomial σ K[X]) (r : MvPolynomial σ K)
    (v : MvPolynomial σ K ⊗[K] PolynomialModule K M) :
    evalPolyAt K M σ p (r • v) = r • evalPolyAt K M σ p v := by
  induction v using TensorProduct.inductionOn with
  | tmul q P => rw [smul_tmul', smul_eq_mul, evalPolyAt_tmul, evalPolyAt_tmul, mul_smul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

theorem evalPolyAt_partialPolyMap (p : MvPolynomial σ K[X])
    (v : MvPolynomial σ K ⊗[K] PolynomialModule K M) :
    evalPolyAt K M σ p (LinearMap.lTensor (MvPolynomial σ K) (partialPolyMap K M) v) =
      polyEndHom K M σ (MvPolynomial.C Polynomial.X) (evalPolyAt K M σ p v) := by
  induction v using TensorProduct.inductionOn with
  | tmul q P =>
    simp only [LinearMap.lTensor_tmul, evalPolyAt_tmul, evalOnePolyAt_partialPolyMap,
      ← polyEndHom_map_algebraMap K M σ q]
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem evalPolyAt_X_smul (p : MvPolynomial σ K[X])
    (v : MvPolynomial σ K ⊗[K] PolynomialModule K M) :
    evalPolyAt K M σ p (LinearMap.lTensor (MvPolynomial σ K) (lambdaMul K M) v) =
      polyEndHom K M σ p (evalPolyAt K M σ p v) := by
  induction v using TensorProduct.inductionOn with
  | tmul q P =>
    simp only [LinearMap.lTensor_tmul, lambdaMul_apply, evalPolyAt_tmul, evalOnePolyAt_X_smul,
      ← polyEndHom_map_algebraMap K M σ q]
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem evalPolyAt_shiftMul (p : MvPolynomial σ K[X])
    (v : MvPolynomial σ K ⊗[K] PolynomialModule K M) :
    evalPolyAt K M σ p (LinearMap.lTensor (MvPolynomial σ K) (shiftMul K M) v) =
      polyEndHom K M σ (MvPolynomial.C Polynomial.X + p) (evalPolyAt K M σ p v) := by
  rw [shiftMul_def, LinearMap.lTensor_add, LinearMap.add_apply, map_add,
    evalPolyAt_partialPolyMap, evalPolyAt_X_smul, map_add, LinearMap.add_apply]

theorem evalPolyAt_substNegShift (p : MvPolynomial σ K[X])
    (v : MvPolynomial σ K ⊗[K] PolynomialModule K M) :
    evalPolyAt K M σ p (LinearMap.lTensor (MvPolynomial σ K) (substNegShift K M) v) =
      evalPolyAt K M σ (-MvPolynomial.C Polynomial.X - p) v := by
  induction v using TensorProduct.inductionOn with
  | tmul q P => simp [evalOnePolyAt_substNegShift]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Evaluate a one-parameter linear map `F : N →ₗ[K] PolynomialModule K M` on a multivariate
element `v : MvPolynomial σ K ⊗[K] N` at spectral parameter `p : MvPolynomial σ K[X]`. -/
@[expose]
def evalMapAt {N : Type*} [AddCommGroup N] [Module K N]
    (p : MvPolynomial σ K[X]) (F : N →ₗ[K] PolynomialModule K M) :
    (MvPolynomial σ K ⊗[K] N) →ₗ[K] (MvPolynomial σ K ⊗[K] M) :=
  (evalPolyAt K M σ p).comp (LinearMap.lTensor (MvPolynomial σ K) F)

@[simp]
theorem evalMapAt_tmul {N : Type*} [AddCommGroup N] [Module K N]
    (p : MvPolynomial σ K[X]) (F : N →ₗ[K] PolynomialModule K M)
    (q : MvPolynomial σ K) (n : N) :
    evalMapAt K M σ p F (q ⊗ₜ[K] n) = q • evalOnePolyAt K M σ p (F n) := by
  simp [evalMapAt]

theorem evalMapAt_one_tmul {N : Type*} [AddCommGroup N] [Module K N]
    (p : MvPolynomial σ K[X]) (F : N →ₗ[K] PolynomialModule K M) (n : N) :
    evalMapAt K M σ p F (1 ⊗ₜ[K] n) = evalOnePolyAt K M σ p (F n) := by
  rw [evalMapAt_tmul, one_smul]

theorem evalMapAt_smul {N : Type*} [AddCommGroup N] [Module K N]
    (p : MvPolynomial σ K[X]) (F : N →ₗ[K] PolynomialModule K M)
    (r : MvPolynomial σ K) (v : MvPolynomial σ K ⊗[K] N) :
    evalMapAt K M σ p F (r • v) = r • evalMapAt K M σ p F v := by
  induction v using TensorProduct.inductionOn with
  | tmul q n => rw [smul_tmul', smul_eq_mul, evalMapAt_tmul, evalMapAt_tmul, mul_smul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

theorem evalMapAt_C_X_of_conformal {N : Type*} [AddCommGroup N] [Module K N]
    [Module K[X] N] [IsScalarTower K K[X] N]
    (p : MvPolynomial σ K[X]) (F : N →ₗ[K] PolynomialModule K M)
    (hF : ∀ n, F ((Polynomial.X : K[X]) • n) = shiftMul K M (F n))
    (v : MvPolynomial σ K ⊗[K] N) :
    evalMapAt K M σ p F (polyEndHom K N σ (MvPolynomial.C Polynomial.X) v) =
      polyEndHom K M σ (MvPolynomial.C Polynomial.X + p) (evalMapAt K M σ p F v) := by
  have hcomp : F.comp (partialEnd K N) = (shiftMul K M).comp F :=
    LinearMap.ext fun n ↦ by simpa using hF n
  calc
    evalMapAt K M σ p F (polyEndHom K N σ (MvPolynomial.C Polynomial.X) v)
      = evalPolyAt K M σ p
          (LinearMap.lTensor (MvPolynomial σ K) (F.comp (partialEnd K N)) v) := by
          rw [polyEndHom_C_X_eq_lTensor, evalMapAt, LinearMap.comp_apply, LinearMap.lTensor_comp]
          rfl
    _ = evalPolyAt K M σ p
          (LinearMap.lTensor (MvPolynomial σ K) (shiftMul K M)
            (LinearMap.lTensor (MvPolynomial σ K) F v)) := by
          rw [hcomp, LinearMap.lTensor_comp]; rfl
    _ = polyEndHom K M σ (MvPolynomial.C Polynomial.X + p) (evalMapAt K M σ p F v) :=
          evalPolyAt_shiftMul K M σ p _

theorem evalMapAt_C_X_of_anticonformal {N : Type*} [AddCommGroup N] [Module K N]
    [Module K[X] N] [IsScalarTower K K[X] N]
    (p : MvPolynomial σ K[X]) (F : N →ₗ[K] PolynomialModule K M)
    (hF : ∀ n, F ((Polynomial.X : K[X]) • n) = -((Polynomial.X : K[X]) • F n))
    (v : MvPolynomial σ K ⊗[K] N) :
    evalMapAt K M σ p F (polyEndHom K N σ (MvPolynomial.C Polynomial.X) v) =
      polyEndHom K M σ (-p) (evalMapAt K M σ p F v) := by
  have hcomp : F.comp (partialEnd K N) = -(lambdaMul K M).comp F :=
    LinearMap.ext fun n ↦ by simpa using hF n
  calc
    evalMapAt K M σ p F (polyEndHom K N σ (MvPolynomial.C Polynomial.X) v)
      = evalPolyAt K M σ p
          (LinearMap.lTensor (MvPolynomial σ K) (F.comp (partialEnd K N)) v) := by
          rw [polyEndHom_C_X_eq_lTensor, evalMapAt, LinearMap.comp_apply, LinearMap.lTensor_comp]
          rfl
    _ = -(evalPolyAt K M σ p
          (LinearMap.lTensor (MvPolynomial σ K) (lambdaMul K M)
            (LinearMap.lTensor (MvPolynomial σ K) F v))) := by
          rw [hcomp, LinearMap.lTensor_neg, LinearMap.lTensor_comp]
          simp
    _ = polyEndHom K M σ (-p) (evalMapAt K M σ p F v) := by
          rw [evalPolyAt_X_smul, map_neg, LinearMap.neg_apply]
          rfl

theorem polySubst_evalMapAt {N τ : Type*} [AddCommGroup N] [Module K N]
    [Module K[X] N] [IsScalarTower K K[X] N]
    (f : σ → MvPolynomial τ K) (p : MvPolynomial σ K[X])
    (F : N →ₗ[K] PolynomialModule K M) (v : MvPolynomial σ K ⊗[K] N) :
    polySubst K M (fun s ↦ MvPolynomial.map (algebraMap K K[X]) (f s))
        (evalMapAt K M σ p F v) =
      evalMapAt K M τ (polySubstAlg K (fun s ↦ MvPolynomial.map (algebraMap K K[X]) (f s)) p)
        F (polySubst K N (fun s ↦ MvPolynomial.map (algebraMap K K[X]) (f s)) v) := by
  let f' : σ → MvPolynomial τ K[X] := fun s ↦ MvPolynomial.map (algebraMap K K[X]) (f s)
  have hqalg : ∀ q : MvPolynomial σ K,
      polySubstAlg K f' (MvPolynomial.map (algebraMap K K[X]) q) =
        MvPolynomial.map (algebraMap K K[X]) (MvPolynomial.aeval f q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]
    | mul_X q s h =>
      rw [map_mul, map_mul, MvPolynomial.map_X, h, polySubstAlg_X, map_mul, MvPolynomial.aeval_X,
        map_mul]
  have hmapN : ∀ (q : MvPolynomial σ K) (n : N),
      polyEndHom K N τ (MvPolynomial.aeval f' q) (1 ⊗ₜ[K] n) =
        (MvPolynomial.aeval f q) ⊗ₜ[K] n := by
    intro q n
    have hae : MvPolynomial.aeval f' q =
        MvPolynomial.map (algebraMap K K[X]) (MvPolynomial.aeval f q) := by
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
      | mul_X q s h =>
        rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, h, map_mul]
    rw [hae, polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul, mul_one]
  induction v using TensorProduct.inductionOn with
  | tmul q n =>
    simp only [evalMapAt_tmul]
    have hqN : polySubst K N f' (q ⊗ₜ[K] n) = (MvPolynomial.aeval f q) ⊗ₜ[K] n := by
      simp only [polySubst_tmul]
      exact hmapN q n
    rw [hqN, evalMapAt_tmul, ← polyEndHom_map_algebraMap K M σ q,
      polySubst_polyEndHom, hqalg, polyEndHom_map_algebraMap, polySubst_evalOnePolyAt]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end EvalOneVar

end MultiVarPoly

end Papers.arxiv_2210_00466
