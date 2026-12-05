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

public import Papers.arxiv_2210_00466.Modules

/-!
# Conformal Modules over Left-Symmetric Conformal Algebras

This module formalizes the foundational part of Section 3.1 of Zhao and Hou (*The cohomology of
left-symmetric conformal algebra and its applications*, `arXiv:2210.00466`), under standard Lean
axioms:

1. **Conformal modules** (Definition 3.6, `\eqref{exp2.9-1}`–`\eqref{exp2.9-2}`):
   `LeftSymmetricConformalModule`, `IsLeftSymmModuleMaps`, `leftSymmetricConformalModule_iff_maps`.
2. **Canonical examples** (Examples 3.7 & 3.8): `LeftPreLieModule`, current conformal modules
   `CurrentLeftSymm.instLeftSymmetricConformalModule`, and the rank-one module `rankOneMod`.
3. **Conformal homomorphism evaluation and action bridges**: `evalMapAt_polyMod_single`,
   `ofMvTwoConformalAction`, and `evalMapAt_ofMvTwoConformalAction`.

## Main declarations

- `Papers.«arxiv-2210.00466».LeftSymmetricConformalModule`,
  `Papers.«arxiv-2210.00466».IsLeftSymmModuleMaps`,
  `Papers.«arxiv-2210.00466».leftSymmetricConformalModule_iff_maps`
- `Papers.«arxiv-2210.00466».LeftPreLieModule`,
  `Papers.«arxiv-2210.00466».CurrentLeftSymm.instLeftSymmetricConformalModule`,
  `Papers.«arxiv-2210.00466».rankOneMod`
- `Papers.«arxiv-2210.00466».ofMvTwoConformalAction`,
  `Papers.«arxiv-2210.00466».evalMapAt_ofMvTwoConformalAction`
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

/-- Two $K$-linear maps out of `PolynomialModule K N` agree if they agree on singletons. -/
lemma polyMod_linear_eq {K N P : Type*} [CommRing K] [AddCommGroup N] [Module K N]
    [AddCommGroup P] [Module K P] (F G : PolynomialModule K N →ₗ[K] P)
    (h : ∀ (k : ℕ) (n : N), F (PolynomialModule.single K k n) = G (PolynomialModule.single K k n))
    (Q : PolynomialModule K N) : F Q = G Q := by
  induction Q using PolynomialModule.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single k n => exact h k n

/-- Two $K$-linear maps out of `R ⊗[K] N` agree if they agree on pure tensors. -/
lemma tensor_linear_eq {K R N P : Type*} [CommRing K] [CommSemiring R] [Algebra K R]
    [AddCommMonoid N] [Module K N] [AddCommMonoid P] [Module K P]
    (F G : (R ⊗[K] N) →ₗ[K] P)
    (h : ∀ (r : R) (n : N), F (r ⊗ₜ[K] n) = G (r ⊗ₜ[K] n))
    (v : R ⊗[K] N) : F v = G v := by
  induction v using TensorProduct.inductionOn with
  | tmul r n => exact h r n
  | add x y hx hy => simp only [map_add, hx, hy]

section ConformalModuleDef

/-- Upgrade any $K$-linear map `F : A →ₗ[K] N` between $K[\partial]$-modules satisfying
`F (X • a) = X • F a` to a $K[\partial]$-linear map `A →ₗ[K[X]] N`. -/
@[expose]
def partialLinearOfX {K A N : Type*} [CommRing K]
    [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
    [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
    (F : A →ₗ[K] N) (hX : ∀ a : A, F ((Polynomial.X : K[X]) • a) = (Polynomial.X : K[X]) • F a) :
    A →ₗ[K[X]] N where
  toFun := F
  map_add' := F.map_add
  map_smul' p a := by
    simp only [RingHom.id_apply]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [add_smul, F.map_add, hp, hq]
    | monomial n c =>
      have hpow : ∀ (k : ℕ) (x : A),
          F ((Polynomial.X : K[X]) ^ k • x) = (Polynomial.X : K[X]) ^ k • F x := by
        intro k x; induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', mul_smul, hX, ih, ← mul_smul]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap, mul_smul,
        IsScalarTower.algebraMap_smul, F.map_smul, hpow, mul_smul, IsScalarTower.algebraMap_smul]

@[simp]
theorem partialLinearOfX_apply {K A N : Type*} [CommRing K]
    [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
    [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
    (F : A →ₗ[K] N) (hX : ∀ a : A, F ((Polynomial.X : K[X]) • a) = (Polynomial.X : K[X]) • F a)
    (a : A) :
    partialLinearOfX F hX a = F a := rfl

/-- A conformal module $M$ over a left-symmetric conformal algebra $A$ (Definition 3.6): a
$K[\partial]$-module equipped with left and right $K$-bilinear $\lambda$-actions
$a_\lambda v \in M[\lambda]$ and $v_\lambda a \in M[\lambda]$ satisfying conformal sesquilinearity
and left-symmetric associator identities. -/
class LeftSymmetricConformalModule (K A M : Type*) [CommRing K]
    [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
    [LeftSymmetricConformalAlgebra K A]
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M] where
  /-- Left $\lambda$-action $a_\lambda v \in M[\lambda]$. -/
  lsmul : A →ₗ[K] M →ₗ[K] PolynomialModule K M
  /-- Right $\lambda$-action $v_\lambda a \in M[\lambda]$. -/
  rsmul : M →ₗ[K] A →ₗ[K] PolynomialModule K M
  /-- Left sesquilinearity $(\partial a)_\lambda v = -\lambda a_\lambda v$. -/
  lsmul_partial_left (a : A) (v : M) :
    lsmul ((Polynomial.X : K[X]) • a) v = -((Polynomial.X : K[X]) • lsmul a v)
  /-- Right sesquilinearity $a_\lambda (\partial v) = (\partial + \lambda) a_\lambda v$. -/
  lsmul_partial_right (a : A) (v : M) :
    lsmul a ((Polynomial.X : K[X]) • v) = shiftMul K M (lsmul a v)
  /-- Left-associator symmetry
  $(a_\lambda b)_{\lambda+\mu} v - a_\lambda (b_\mu v) =
  (b_\mu a)_{\lambda+\mu} v - b_\mu (a_\lambda v)$. -/
  lsmul_assoc_symm (a b : A) (v : M) :
    evalMapAt K M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (lsmul.flip v)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0)
          (LeftSymmetricConformalAlgebra.lprod a b)) -
      evalMapAt K M (Fin 2) (MvPolynomial.X 0) (lsmul a)
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1) (lsmul b v)) =
      evalMapAt K M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (lsmul.flip v)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1)
          (LeftSymmetricConformalAlgebra.lprod b a)) -
      evalMapAt K M (Fin 2) (MvPolynomial.X 1) (lsmul b)
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 0) (lsmul a v))
  /-- Left sesquilinearity $(\partial v)_\lambda a = -\lambda v_\lambda a$. -/
  rsmul_partial_left (v : M) (a : A) :
    rsmul ((Polynomial.X : K[X]) • v) a = -((Polynomial.X : K[X]) • rsmul v a)
  /-- Right sesquilinearity $v_\lambda (\partial a) = (\partial + \lambda) v_\lambda a$. -/
  rsmul_partial_right (v : M) (a : A) :
    rsmul v ((Polynomial.X : K[X]) • a) = shiftMul K M (rsmul v a)
  /-- Mixed associator symmetry
  $(a_\lambda v)_{\lambda+\mu} b - a_\lambda (v_\mu b) =
  (v_\mu a)_{\lambda+\mu} b - v_\mu (a_\lambda b)$. -/
  mixed_assoc_symm (a b : A) (v : M) :
    evalMapAt K M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (rsmul.flip b)
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 0) (lsmul a v)) -
      evalMapAt K M (Fin 2) (MvPolynomial.X 0) (lsmul a)
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1) (rsmul v b)) =
      evalMapAt K M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (rsmul.flip b)
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1) (rsmul v a)) -
      evalMapAt K M (Fin 2) (MvPolynomial.X 1) (rsmul v)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0)
          (LeftSymmetricConformalAlgebra.lprod a b))

section ModuleMaps

variable {K A M : Type*} [CommRing K]
  [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
  [LeftSymmetricConformalAlgebra K A]
  [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]

/-- Left $\lambda$-action $a_\lambda v = l(a)_\lambda v$ induced by $l : A \to_{K[\partial]}
\mathrm{Cend}(M)$. -/
@[expose]
def lsmulOfMaps (l : A →ₗ[K[X]] Cend K M) : A →ₗ[K] M →ₗ[K] PolynomialModule K M where
  toFun a := (l a).toLinearMap
  map_add' a₁ a₂ := LinearMap.ext fun v ↦ by
    simp only [map_add, ConformalLinearMap.toLinearMap_apply, ConformalLinearMap.add_apply,
      LinearMap.add_apply]
  map_smul' c a := LinearMap.ext fun v ↦ by
    simp only [RingHom.id_apply, ConformalLinearMap.toLinearMap_apply, LinearMap.smul_apply]
    rw [← IsScalarTower.algebraMap_smul K[X] c a, l.map_smul, IsScalarTower.algebraMap_smul,
      ConformalLinearMap.smul_apply]

omit [LeftSymmetricConformalAlgebra K A] in
@[simp]
theorem lsmulOfMaps_apply (l : A →ₗ[K[X]] Cend K M) (a : A) (v : M) :
    lsmulOfMaps l a v = l a v := rfl

/-- Auxiliary evaluation $a \mapsto r(a)_\lambda v$ before applying $-\partial-\lambda$. -/
@[expose]
def rEvalOfMap (r : A →ₗ[K[X]] Cend K M) (v : M) : A →ₗ[K] PolynomialModule K M where
  toFun a := r a v
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

omit [LeftSymmetricConformalAlgebra K A] in
@[simp]
theorem rEvalOfMap_apply (r : A →ₗ[K[X]] Cend K M) (v : M) (a : A) :
    rEvalOfMap r v a = r a v := rfl

/-- Right $\lambda$-action $v_\lambda a = r(a)_{-\partial-\lambda} v$ induced by
$r : A \to_{K[\partial]} \mathrm{Cend}(M)$. -/
@[expose]
def rsmulOfMaps (r : A →ₗ[K[X]] Cend K M) : M →ₗ[K] A →ₗ[K] PolynomialModule K M where
  toFun v := (substNegShift K M).comp (rEvalOfMap r v)
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp

omit [LeftSymmetricConformalAlgebra K A] in
@[simp]
theorem rsmulOfMaps_apply (r : A →ₗ[K[X]] Cend K M) (v : M) (a : A) :
    rsmulOfMaps r v a = substNegShift K M (r a v) := rfl

/-- Compatibility conditions `\eqref{exp2.9-1}` and `\eqref{exp2.9-2}` for two $K[\partial]$-linear
maps $l, r : A \to \mathrm{Cend}(M)$ to define a conformal $A$-module $(M, l, r)$ via
$a_\lambda v = l(a)_\lambda v$ and $v_\lambda a = r(a)_{-\partial-\lambda} v$. -/
@[expose]
def IsLeftSymmModuleMaps (l r : A →ₗ[K[X]] Cend K M) : Prop :=
  (∀ (a b : A) (v : M),
    evalMapAt K M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) ((lsmulOfMaps l).flip v)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0)
          (LeftSymmetricConformalAlgebra.lprod a b)) -
      evalMapAt K M (Fin 2) (MvPolynomial.X 0) (lsmulOfMaps l a)
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1) (l b v)) =
      evalMapAt K M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) ((lsmulOfMaps l).flip v)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1)
          (LeftSymmetricConformalAlgebra.lprod b a)) -
      evalMapAt K M (Fin 2) (MvPolynomial.X 1) (lsmulOfMaps l b)
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 0) (l a v))) ∧
  (∀ (a b : A) (v : M),
    evalMapAt K M (Fin 2) (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1)
        (r b).toLinearMap (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 0) (l a v)) -
      evalMapAt K M (Fin 2) (MvPolynomial.X 0) (l a).toLinearMap
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1) (substNegShift K M (r b v))) =
      evalMapAt K M (Fin 2) (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1)
        (r b).toLinearMap
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1) (substNegShift K M (r a v))) -
      evalMapAt K M (Fin 2) (-MvPolynomial.C Polynomial.X - MvPolynomial.X 1)
        (rEvalOfMap r v)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0)
          (LeftSymmetricConformalAlgebra.lprod a b)))

private lemma mixed_assoc_eq_exp292 (l r : A →ₗ[K[X]] Cend K M) (a b : A) (v : M) :
    (evalMapAt K M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) ((rsmulOfMaps r).flip b)
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 0) (lsmulOfMaps l a v)) -
      evalMapAt K M (Fin 2) (MvPolynomial.X 0) (lsmulOfMaps l a)
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1) (rsmulOfMaps r v b)) =
      evalMapAt K M (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) ((rsmulOfMaps r).flip b)
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1) (rsmulOfMaps r v a)) -
      evalMapAt K M (Fin 2) (MvPolynomial.X 1) (rsmulOfMaps r v)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0)
          (LeftSymmetricConformalAlgebra.lprod a b))) ↔
    (evalMapAt K M (Fin 2) (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1)
        (r b).toLinearMap (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 0) (l a v)) -
      evalMapAt K M (Fin 2) (MvPolynomial.X 0) (l a).toLinearMap
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1) (substNegShift K M (r b v))) =
      evalMapAt K M (Fin 2) (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1)
        (r b).toLinearMap
        (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1) (substNegShift K M (r a v))) -
      evalMapAt K M (Fin 2) (-MvPolynomial.C Polynomial.X - MvPolynomial.X 1)
        (rEvalOfMap r v)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0)
          (LeftSymmetricConformalAlgebra.lprod a b))) := by
  have hnorm : -MvPolynomial.C Polynomial.X - (MvPolynomial.X 0 + MvPolynomial.X 1) =
      (-MvPolynomial.C Polynomial.X - MvPolynomial.X 0 - MvPolynomial.X 1 :
        MvPolynomial (Fin 2) K[X]) := by ring
  have hfl : (rsmulOfMaps r).flip b = (substNegShift K M).comp (r b).toLinearMap := rfl
  have hrv : rsmulOfMaps r v = (substNegShift K M).comp (rEvalOfMap r v) := rfl
  rw [hfl, hrv, evalMapAt_substNegShift, evalMapAt_substNegShift, evalMapAt_substNegShift, hnorm]
  rfl

/-- Construct a `LeftSymmetricConformalModule` from `(l, r)` satisfying `IsLeftSymmModuleMaps`. -/
@[instance_reducible]
def LeftSymmetricConformalModule.ofMaps (l r : A →ₗ[K[X]] Cend K M)
    (h : IsLeftSymmModuleMaps l r) : LeftSymmetricConformalModule K A M where
  lsmul := lsmulOfMaps l
  rsmul := rsmulOfMaps r
  lsmul_partial_left a v := by
    simp only [lsmulOfMaps_apply, l.map_smul, ConformalLinearMap.partial_smul_apply]
  lsmul_partial_right a v := (l a).map_partial v
  lsmul_assoc_symm a b v := h.1 a b v
  rsmul_partial_left v a := by
    simp only [rsmulOfMaps_apply, (r a).map_partial, substNegShift_shiftMul]
  rsmul_partial_right v a := by
    simp only [rsmulOfMaps_apply, r.map_smul, ConformalLinearMap.partial_smul_apply, map_neg,
      substNegShift_X_smul, neg_neg]
  mixed_assoc_symm a b v := (mixed_assoc_eq_exp292 l r a b v).mpr (h.2 a b v)

@[simp]
theorem LeftSymmetricConformalModule.ofMaps_lsmul (l r : A →ₗ[K[X]] Cend K M)
    (h : IsLeftSymmModuleMaps l r) :
    (LeftSymmetricConformalModule.ofMaps l r h).lsmul = lsmulOfMaps l := by rfl

@[simp]
theorem LeftSymmetricConformalModule.ofMaps_rsmul (l r : A →ₗ[K[X]] Cend K M)
    (h : IsLeftSymmModuleMaps l r) :
    (LeftSymmetricConformalModule.ofMaps l r h).rsmul = rsmulOfMaps r := by rfl

/-- Extract the $K[\partial]$-linear map $l : A \to \mathrm{Cend}(M)$ from a
`LeftSymmetricConformalModule`. -/
def leftMapOfModule [LeftSymmetricConformalModule K A M] : A →ₗ[K[X]] Cend K M :=
  partialLinearOfX
    { toFun := fun a ↦
        { toLinearMap := LeftSymmetricConformalModule.lsmul a
          map_partial' := LeftSymmetricConformalModule.lsmul_partial_right a }
      map_add' := fun _ _ ↦ ConformalLinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ ConformalLinearMap.ext fun _ ↦ by simp }
    (fun _ ↦ ConformalLinearMap.ext fun _ ↦ by
      simp [LeftSymmetricConformalModule.lsmul_partial_left])

/-- Extract the $K[\partial]$-linear map $r : A \to \mathrm{Cend}(M)$ defined by
$r(a)_\lambda v = v_{-\partial-\lambda} a$ from a `LeftSymmetricConformalModule`. -/
def rightMapOfModule [LeftSymmetricConformalModule K A M] : A →ₗ[K[X]] Cend K M :=
  partialLinearOfX
    { toFun := fun a ↦
        { toLinearMap :=
            (substNegShift K M).comp ((LeftSymmetricConformalModule.rsmul (K := K)).flip a)
          map_partial' := fun v ↦ by
            change substNegShift K M
              (LeftSymmetricConformalModule.rsmul ((Polynomial.X : K[X]) • v) a) =
              shiftMul K M (substNegShift K M (LeftSymmetricConformalModule.rsmul v a))
            rw [LeftSymmetricConformalModule.rsmul_partial_left, map_neg, substNegShift_X_smul,
              neg_neg] }
      map_add' := fun a₁ a₂ ↦ ConformalLinearMap.ext fun b ↦ by
        change (substNegShift K M) (LeftSymmetricConformalModule.rsmul (K := K) b (a₁ + a₂)) =
          (substNegShift K M) (LeftSymmetricConformalModule.rsmul (K := K) b a₁) +
            (substNegShift K M) (LeftSymmetricConformalModule.rsmul (K := K) b a₂)
        rw [map_add, map_add]
      map_smul' := fun r a ↦ ConformalLinearMap.ext fun b ↦ by
        change (substNegShift K M) (LeftSymmetricConformalModule.rsmul (K := K) b (r • a)) =
          r • (substNegShift K M) (LeftSymmetricConformalModule.rsmul (K := K) b a)
        rw [map_smul, map_smul] }
    (fun a ↦ ConformalLinearMap.ext fun b ↦ by
      rw [ConformalLinearMap.partial_smul_apply]
      change (substNegShift K M)
          (LeftSymmetricConformalModule.rsmul (K := K) b ((Polynomial.X : K[X]) • a)) =
        -((Polynomial.X : K[X]) •
          (substNegShift K M) (LeftSymmetricConformalModule.rsmul (K := K) b a))
      rw [LeftSymmetricConformalModule.rsmul_partial_right, substNegShift_shiftMul])

/-- Characterization of conformal modules over a left-symmetric conformal algebra
(`\eqref{exp2.9-1}` and `\eqref{exp2.9-2}`): a `LeftSymmetricConformalModule K A M` structure
with actions `(lsmul, rsmul)` is equivalent to two $K[\partial]$-linear maps
`l, r : A →ₗ[K[X]] Cend K M` satisfying `IsLeftSymmModuleMaps l r`. -/
theorem leftSymmetricConformalModule_iff_maps
    (l : A →ₗ[K[X]] Cend K M) (r : A →ₗ[K[X]] Cend K M) :
    IsLeftSymmModuleMaps l r ↔
      ∃ (inst : LeftSymmetricConformalModule K A M),
        inst.lsmul = lsmulOfMaps l ∧ inst.rsmul = rsmulOfMaps r := by
  constructor
  · intro h; exact ⟨LeftSymmetricConformalModule.ofMaps l r h, rfl, rfl⟩
  · rintro ⟨inst, hl, hr⟩
    refine ⟨fun a b v ↦ ?_, fun a b v ↦ ?_⟩
    · have ha := inst.lsmul_assoc_symm a b v; rw [hl] at ha; exact ha
    · have hm := inst.mixed_assoc_symm a b v; rw [hl, hr] at hm
      exact (mixed_assoc_eq_exp292 l r a b v).mp hm

end ModuleMaps

end ConformalModuleDef

section ExamplesModule

/-- A bimodule $M_0$ over a left-symmetric (left pre-Lie) algebra $A_0$ (Example 3.8). -/
class LeftPreLieModule (K A₀ M₀ : Type*) [CommRing K] [LeftPreLieRing A₀]
    [LeftPreLieAlgebra K A₀] [AddCommGroup M₀] [Module K M₀] where
  /-- Left action $a \cdot v$. -/
  lact : A₀ →ₗ[K] M₀ →ₗ[K] M₀
  /-- Right action $v \cdot a$. -/
  ract : M₀ →ₗ[K] A₀ →ₗ[K] M₀
  /-- Left associator symmetry $(a \cdot b) \cdot v - a \cdot (b \cdot v) =
  (b \cdot a) \cdot v - b \cdot (a \cdot v)$. -/
  lact_assoc_symm (a b : A₀) (v : M₀) :
    lact (a * b) v - lact a (lact b v) = lact (b * a) v - lact b (lact a v)
  /-- Mixed associator symmetry $(a \cdot v) \cdot b - a \cdot (v \cdot b) =
  (v \cdot a) \cdot b - v \cdot (a \cdot b)$. -/
  mixed_assoc_symm (a b : A₀) (v : M₀) :
    ract (lact a v) b - lact a (ract v b) = ract (ract v a) b - ract v (a * b)

/-- Every left-symmetric algebra $A_0$ is a bimodule over itself via left and right
multiplication. -/
@[instance_reducible]
def LeftPreLieAlgebra.toLeftPreLieModule (K A₀ : Type*) [CommRing K] [LeftPreLieRing A₀]
    [LeftPreLieAlgebra K A₀] : LeftPreLieModule K A₀ A₀ where
  lact := LinearMap.mul K A₀
  ract := LinearMap.mul K A₀
  lact_assoc_symm a b c := LeftPreLieRing.assoc_symm a b c
  mixed_assoc_symm a b c := LeftPreLieRing.assoc_symm a c b

/-- Bilinear current $\lambda$-action extending $(p \otimes u)_\lambda (q \otimes v)$ from a
$K$-bilinear pairing `act : U →ₗ[K] V →ₗ[K] W`. -/
@[expose]
def currentBilinAction {K U V W : Type*} [CommRing K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (act : U →ₗ[K] V →ₗ[K] W) :
    (K[X] ⊗[K] U) →ₗ[K] (K[X] ⊗[K] V) →ₗ[K] PolynomialModule K (K[X] ⊗[K] W) :=
  let inner (p : K[X]) (u : U) : (K[X] ⊗[K] V) →ₗ[K] PolynomialModule K (K[X] ⊗[K] W) :=
    TensorProduct.lift <| LinearMap.mk₂ K
      (fun (q : K[X]) (v : V) ↦
        (p.comp (-Polynomial.X)) •
          Polynomial.aeval (shiftMul K (K[X] ⊗[K] W)) q
            (PolynomialModule.single K 0 (1 ⊗ₜ[K] act u v)))
      (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, smul_add])
      (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_comm])
      (fun _ _ _ ↦ by rw [map_add, tmul_add, PolynomialModule.single_add, map_add, smul_add])
      (fun _ _ _ ↦ by rw [map_smul, tmul_smul, PolynomialModule.single_smul, map_smul, smul_comm])
  TensorProduct.lift <| LinearMap.mk₂ K inner
    (fun p₁ p₂ u ↦ LinearMap.ext fun y ↦ tensor_linear_eq (K := K)
      (inner (p₁ + p₂) u) (inner p₁ u + inner p₂ u)
      (fun _ _ ↦ by simp [inner, Polynomial.add_comp, add_smul]) y)
    (fun r p u ↦ LinearMap.ext fun y ↦ tensor_linear_eq (K := K)
      (inner (r • p) u) (r • inner p u)
      (fun _ _ ↦ by
        dsimp only [inner]
        simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
        rw [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp,
          ← Polynomial.smul_eq_C_mul, smul_assoc]) y)
    (fun p u₁ u₂ ↦ LinearMap.ext fun y ↦ tensor_linear_eq (K := K)
      (inner p (u₁ + u₂)) (inner p u₁ + inner p u₂)
      (fun _ _ ↦ by simp [inner, tmul_add, PolynomialModule.single_add, smul_add]) y)
    (fun r p u ↦ LinearMap.ext fun y ↦ tensor_linear_eq (K := K)
      (inner p (r • u)) (r • inner p u)
      (fun _ _ ↦ by
        dsimp only [inner]
        simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          map_smul, tmul_smul, PolynomialModule.single_smul]
        rw [smul_comm]) y)

@[simp]
theorem currentBilinAction_tmul {K U V W : Type*} [CommRing K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (act : U →ₗ[K] V →ₗ[K] W) (p q : K[X]) (u : U) (v : V) :
    currentBilinAction act (p ⊗ₜ[K] u) (q ⊗ₜ[K] v) =
      (p.comp (-Polynomial.X)) •
        Polynomial.aeval (shiftMul K (K[X] ⊗[K] W)) q
          (PolynomialModule.single K 0 (1 ⊗ₜ[K] act u v)) := rfl

/-- Left $\lambda$-action on `CurrentLeftSymm K M₀ = K[X] ⊗[K] M₀` extending
$(1 \otimes a)_\lambda (1 \otimes v) = 1 \otimes (a \cdot v)$ (Example 3.8). -/
@[expose]
def currentModuleLsmul (K A₀ M₀ : Type*) [CommRing K] [LeftPreLieRing A₀]
    [LeftPreLieAlgebra K A₀] [AddCommGroup M₀] [Module K M₀] [LeftPreLieModule K A₀ M₀] :
    CurrentLeftSymm K A₀ →ₗ[K] CurrentLeftSymm K M₀ →ₗ[K]
      PolynomialModule K (CurrentLeftSymm K M₀) :=
  currentBilinAction (LeftPreLieModule.lact (K := K) (A₀ := A₀) (M₀ := M₀))

@[simp]
theorem currentModuleLsmul_tmul (K A₀ M₀ : Type*) [CommRing K] [LeftPreLieRing A₀]
    [LeftPreLieAlgebra K A₀] [AddCommGroup M₀] [Module K M₀] [LeftPreLieModule K A₀ M₀]
    (p q : K[X]) (a : A₀) (v : M₀) :
    currentModuleLsmul K A₀ M₀ (p ⊗ₜ[K] a) (q ⊗ₜ[K] v) =
      (p.comp (-Polynomial.X)) •
        Polynomial.aeval (shiftMul K (CurrentLeftSymm K M₀)) q
          (PolynomialModule.single K 0
            (1 ⊗ₜ[K] (LeftPreLieModule.lact (K := K) a v))) := by
  rw [currentModuleLsmul, currentBilinAction_tmul]

/-- Right $\lambda$-action on `CurrentLeftSymm K M₀ = K[X] ⊗[K] M₀` extending
$(1 \otimes v)_\lambda (1 \otimes a) = 1 \otimes (v \cdot a)$ (Example 3.8). -/
@[expose]
def currentModuleRsmul (K A₀ M₀ : Type*) [CommRing K] [LeftPreLieRing A₀]
    [LeftPreLieAlgebra K A₀] [AddCommGroup M₀] [Module K M₀] [LeftPreLieModule K A₀ M₀] :
    CurrentLeftSymm K M₀ →ₗ[K] CurrentLeftSymm K A₀ →ₗ[K]
      PolynomialModule K (CurrentLeftSymm K M₀) :=
  currentBilinAction (LeftPreLieModule.ract (K := K) (A₀ := A₀) (M₀ := M₀))

@[simp]
theorem currentModuleRsmul_tmul (K A₀ M₀ : Type*) [CommRing K] [LeftPreLieRing A₀]
    [LeftPreLieAlgebra K A₀] [AddCommGroup M₀] [Module K M₀] [LeftPreLieModule K A₀ M₀]
    (q p : K[X]) (v : M₀) (a : A₀) :
    currentModuleRsmul K A₀ M₀ (q ⊗ₜ[K] v) (p ⊗ₜ[K] a) =
      (q.comp (-Polynomial.X)) •
        Polynomial.aeval (shiftMul K (CurrentLeftSymm K M₀)) p
          (PolynomialModule.single K 0
            (1 ⊗ₜ[K] (LeftPreLieModule.ract (K := K) v a))) := by
  rw [currentModuleRsmul, currentBilinAction_tmul]

private lemma evalOnePolyAt_currentBilin {σ : Type*} (K U V W : Type*) [CommRing K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (act : U →ₗ[K] V →ₗ[K] W) (ξ : MvPolynomial σ K[X]) (p q : K[X]) (u : U) (v : V) :
    evalOnePolyAt K (K[X] ⊗[K] W) σ ξ
        (currentBilinAction act (p ⊗ₜ[K] u) (q ⊗ₜ[K] v)) =
      polyEndHom K (K[X] ⊗[K] W) σ
        (Polynomial.aeval (-ξ) p * Polynomial.aeval (MvPolynomial.C Polynomial.X + ξ) q)
        (1 ⊗ₜ[K] (1 ⊗ₜ[K] act u v)) := by
  rw [currentBilinAction_tmul, evalOnePolyAt_poly_smul, evalOnePolyAt_aeval_shiftMul,
    evalOnePolyAt_single_zero, Polynomial.aeval_comp, Polynomial.aeval_neg, Polynomial.aeval_X,
    ← mul_apply_eq_comp, ← map_mul]

/-- Left $\partial$-sesquilinearity of `currentBilinAction`. -/
lemma currentBilin_partial_left {K U V W : Type*} [CommRing K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (act : U →ₗ[K] V →ₗ[K] W) (x : K[X] ⊗[K] U) (y : K[X] ⊗[K] V) :
    currentBilinAction act ((Polynomial.X : K[X]) • x) y =
      -((Polynomial.X : K[X]) • currentBilinAction act x y) := by
  induction x using TensorProduct.inductionOn with
  | tmul p u =>
    refine tensor_linear_eq (K := K) (currentBilinAction act ((Polynomial.X : K[X]) • (p ⊗ₜ[K] u)))
      (-(lambdaMul K (K[X] ⊗[K] W)).comp (currentBilinAction act (p ⊗ₜ[K] u))) (fun q v ↦ ?_) y
    rw [TensorProduct.smul_tmul', smul_eq_mul, LinearMap.neg_apply, LinearMap.comp_apply,
      lambdaMul_apply, currentBilinAction_tmul, currentBilinAction_tmul, Polynomial.mul_comp,
      Polynomial.X_comp, neg_mul, neg_smul, mul_smul]
  | add _ _ h₁ h₂ =>
    rw [smul_add, map_add, LinearMap.add_apply, h₁, h₂, map_add, LinearMap.add_apply, smul_add,
      neg_add]

/-- Right $\partial$-sesquilinearity of `currentBilinAction`. -/
lemma currentBilin_partial_right {K U V W : Type*} [CommRing K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (act : U →ₗ[K] V →ₗ[K] W) (x : K[X] ⊗[K] U) (y : K[X] ⊗[K] V) :
    currentBilinAction act x ((Polynomial.X : K[X]) • y) =
      shiftMul K (K[X] ⊗[K] W) (currentBilinAction act x y) := by
  induction x using TensorProduct.inductionOn with
  | tmul p u =>
    refine tensor_linear_eq (K := K)
      ((currentBilinAction act (p ⊗ₜ[K] u)).comp
        ((Algebra.lsmul K K[X] (K[X] ⊗[K] V) (Polynomial.X : K[X])).restrictScalars K))
      ((shiftMul K (K[X] ⊗[K] W)).comp (currentBilinAction act (p ⊗ₜ[K] u)))
      (fun q v ↦ ?_) y
    simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, Algebra.lsmul_apply,
      TensorProduct.smul_tmul', smul_eq_mul, currentBilinAction_tmul, map_mul, Polynomial.aeval_X,
      mul_apply_eq_comp, shiftMul_smul]
  | add _ _ h₁ h₂ => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, h₁, h₂, map_add]

private lemma substPartial_aeval_mod {σ : Type*} (K : Type*) [CommRing K]
    (ξ η : MvPolynomial σ K[X]) (p : K[X]) :
    substPartial K ξ (Polynomial.aeval η p) = Polynomial.aeval (substPartial K ξ η) p := by
  induction p using Polynomial.induction_on' with
  | add _ _ hf hg => simp [hf, hg]
  | monomial _ _ => simp [Polynomial.C_eq_algebraMap]

private def mkAssocBilin {K M₁ M₂ N₁ N₂ : Type*} [CommRing K]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [AddCommGroup N₁] [Module K N₁] [Module K[X] N₁] [IsScalarTower K K[X] N₁]
    [AddCommGroup N₂] [Module K N₂] [Module K[X] N₂] [IsScalarTower K K[X] N₂]
    (F₁ : M₁ →ₗ[K] M₂ →ₗ[K] PolynomialModule K N₁)
    (F₂ : N₁ →ₗ[K] PolynomialModule K N₂)
    (p q : MvPolynomial (Fin 2) K[X]) :
    M₁ →ₗ[K] M₂ →ₗ[K] (MvPolynomial (Fin 2) K ⊗[K] N₂) where
  toFun x :=
    { toFun := fun y ↦ evalMapAt K N₂ (Fin 2) p F₂ (evalOnePolyAt K N₁ (Fin 2) q (F₁ x y))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp

private def mkAssocOuterTrilinear {K M₁ M₂ M₃ N₁ N₂ : Type*} [CommRing K]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [AddCommGroup M₃] [Module K M₃] [AddCommGroup N₁] [Module K N₁]
    [Module K[X] N₁] [IsScalarTower K K[X] N₁]
    [AddCommGroup N₂] [Module K N₂] [Module K[X] N₂] [IsScalarTower K K[X] N₂]
    (F₁ : M₁ →ₗ[K] M₂ →ₗ[K] PolynomialModule K N₁)
    (F₂ : N₁ →ₗ[K] M₃ →ₗ[K] PolynomialModule K N₂)
    (p q : MvPolynomial (Fin 2) K[X]) :
    M₁ →ₗ[K] M₂ →ₗ[K] M₃ →ₗ[K] (MvPolynomial (Fin 2) K ⊗[K] N₂) where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun z ↦ mkAssocBilin F₁ (F₂.flip z) p q x y
          map_add' := fun z₁ z₂ ↦ by
            have hfl : F₂.flip (z₁ + z₂) = F₂.flip z₁ + F₂.flip z₂ := LinearMap.ext fun _ ↦ by simp
            dsimp only [mkAssocBilin, LinearMap.coe_mk, AddHom.coe_mk]; rw [hfl, evalMapAt_add_left]
          map_smul' := fun c z ↦ by
            have hfl : F₂.flip (c • z) = c • F₂.flip z := LinearMap.ext fun _ ↦ by simp
            simp only [RingHom.id_apply, mkAssocBilin, LinearMap.coe_mk, AddHom.coe_mk, hfl,
              evalMapAt_smul_left] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [mkAssocBilin]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [mkAssocBilin] }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [mkAssocBilin]
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [mkAssocBilin]

private def mkAssocInnerTrilinear {K M₁ M₂ M₃ N₁ N₂ : Type*} [CommRing K]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [AddCommGroup M₃] [Module K M₃] [AddCommGroup N₁] [Module K N₁]
    [Module K[X] N₁] [IsScalarTower K K[X] N₁]
    [AddCommGroup N₂] [Module K N₂] [Module K[X] N₂] [IsScalarTower K K[X] N₂]
    (F₁ : M₁ →ₗ[K] N₁ →ₗ[K] PolynomialModule K N₂)
    (F₂ : M₂ →ₗ[K] M₃ →ₗ[K] PolynomialModule K N₁)
    (p q : MvPolynomial (Fin 2) K[X]) :
    M₁ →ₗ[K] M₂ →ₗ[K] M₃ →ₗ[K] (MvPolynomial (Fin 2) K ⊗[K] N₂) where
  toFun x := mkAssocBilin F₂ (F₁ x) p q
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp [mkAssocBilin, evalMapAt_add_left]
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp [mkAssocBilin, evalMapAt_smul_left]

private lemma trilinear_tensor_eq_mod {K S M₁ M₂ M₃ N : Type*} [CommRing K] [CommRing S]
    [Algebra K S] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [AddCommGroup M₃] [Module K M₃] [AddCommGroup N] [Module K N]
    (F G : (S ⊗[K] M₁) →ₗ[K] (S ⊗[K] M₂) →ₗ[K] (S ⊗[K] M₃) →ₗ[K] N)
    (h : ∀ (p : S) (a : M₁) (q : S) (b : M₂) (r : S) (c : M₃),
      F (p ⊗ₜ[K] a) (q ⊗ₜ[K] b) (r ⊗ₜ[K] c) = G (p ⊗ₜ[K] a) (q ⊗ₜ[K] b) (r ⊗ₜ[K] c))
    (x : S ⊗[K] M₁) (y : S ⊗[K] M₂) (z : S ⊗[K] M₃) :
    F x y z = G x y z := by
  refine tensor_linear_eq (K := K)
    { toFun := fun x' ↦ F x' y z, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    { toFun := fun x' ↦ G x' y z, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    (fun p a ↦ tensor_linear_eq (K := K)
      { toFun := fun y' ↦ F (p ⊗ₜ[K] a) y' z, map_add' := fun _ _ ↦ by simp,
        map_smul' := fun _ _ ↦ by simp }
      { toFun := fun y' ↦ G (p ⊗ₜ[K] a) y' z, map_add' := fun _ _ ↦ by simp,
        map_smul' := fun _ _ ↦ by simp }
      (fun q b ↦ tensor_linear_eq (K := K) (F (p ⊗ₜ[K] a) (q ⊗ₜ[K] b)) (G (p ⊗ₜ[K] a) (q ⊗ₜ[K] b))
        (h p a q b) z) y) x

private lemma eval_currentBilin_outer_anti {K U₁ U₂ V₁ V₂ W : Type*} [CommRing K]
    [AddCommGroup U₁] [Module K U₁] [AddCommGroup U₂] [Module K U₂]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup W] [Module K W]
    (act₁ : U₁ →ₗ[K] U₂ →ₗ[K] V₁) (act₂ : V₁ →ₗ[K] W →ₗ[K] V₂)
    (ξ₁ ξ₂ : MvPolynomial (Fin 2) K[X]) (p q r : K[X]) (u₁ : U₁) (u₂ : U₂) (w : W) :
    evalMapAt K (K[X] ⊗[K] V₂) (Fin 2) ξ₁ ((currentBilinAction act₂).flip (r ⊗ₜ[K] w))
        (evalOnePolyAt K (K[X] ⊗[K] V₁) (Fin 2) ξ₂
          (currentBilinAction act₁ (p ⊗ₜ[K] u₁) (q ⊗ₜ[K] u₂))) =
      polyEndHom K (K[X] ⊗[K] V₂) (Fin 2)
        (Polynomial.aeval (substPartial K (-ξ₁) (-ξ₂)) p *
          Polynomial.aeval (substPartial K (-ξ₁) (MvPolynomial.C Polynomial.X + ξ₂)) q *
          Polynomial.aeval (MvPolynomial.C Polynomial.X + ξ₁) r)
        (1 ⊗ₜ[K] (1 ⊗ₜ[K] act₂ (act₁ u₁ u₂) w)) := by
  have hanti : ∀ z : K[X] ⊗[K] V₁,
      (currentBilinAction act₂).flip (r ⊗ₜ[K] w) ((Polynomial.X : K[X]) • z) =
        -((Polynomial.X : K[X]) • (currentBilinAction act₂).flip (r ⊗ₜ[K] w) z) :=
    fun z ↦ currentBilin_partial_left act₂ z (r ⊗ₜ[K] w)
  rw [evalOnePolyAt_currentBilin, evalMapAt_polyEndHom_of_anticonformal K _ _ hanti,
    evalMapAt_one_tmul]
  change polyEndHom _ _ _ _
    (evalOnePolyAt _ _ _ _ (currentBilinAction act₂ (1 ⊗ₜ[K] _) (r ⊗ₜ[K] w))) = _
  rw [evalOnePolyAt_currentBilin, ← mul_apply_eq_comp, ← map_mul]
  congr 2
  simp only [map_mul, substPartial_aeval_mod, Polynomial.aeval_one, one_mul, mul_assoc]

private lemma eval_currentBilin_outer_conf {K U V₁ V₂ W₁ W₂ : Type*} [CommRing K]
    [AddCommGroup U] [Module K U] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    (act₁ : U →ₗ[K] W₁ →ₗ[K] W₂) (act₂ : V₁ →ₗ[K] V₂ →ₗ[K] W₁)
    (ξ₁ ξ₂ : MvPolynomial (Fin 2) K[X]) (p q r : K[X]) (u : U) (v₁ : V₁) (v₂ : V₂) :
    evalMapAt K (K[X] ⊗[K] W₂) (Fin 2) ξ₁ (currentBilinAction act₁ (p ⊗ₜ[K] u))
        (evalOnePolyAt K (K[X] ⊗[K] W₁) (Fin 2) ξ₂
          (currentBilinAction act₂ (q ⊗ₜ[K] v₁) (r ⊗ₜ[K] v₂))) =
      polyEndHom K (K[X] ⊗[K] W₂) (Fin 2)
        (Polynomial.aeval (-ξ₁) p *
          Polynomial.aeval (substPartial K (MvPolynomial.C Polynomial.X + ξ₁) (-ξ₂)) q *
          Polynomial.aeval (substPartial K (MvPolynomial.C Polynomial.X + ξ₁)
            (MvPolynomial.C Polynomial.X + ξ₂)) r)
        (1 ⊗ₜ[K] (1 ⊗ₜ[K] act₁ u (act₂ v₁ v₂))) := by
  have hconf : ∀ z : K[X] ⊗[K] W₁,
      currentBilinAction act₁ (p ⊗ₜ[K] u) ((Polynomial.X : K[X]) • z) =
        shiftMul _ _ (currentBilinAction act₁ (p ⊗ₜ[K] u) z) :=
    fun z ↦ currentBilin_partial_right act₁ (p ⊗ₜ[K] u) z
  rw [evalOnePolyAt_currentBilin, evalMapAt_polyEndHom_of_conformal K _ _ hconf,
    evalMapAt_one_tmul, evalOnePolyAt_currentBilin, ← mul_apply_eq_comp, ← map_mul]
  congr 2
  simp only [map_mul, substPartial_aeval_mod, Polynomial.aeval_one, mul_one]
  ring

private lemma currentBilin_assoc_poly {K : Type*} [CommRing K] (p q r : K[X]) :
    let x0 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 1
    let dX : MvPolynomial (Fin 2) K[X] := MvPolynomial.C Polynomial.X
    let P := Polynomial.aeval (-x0) p * Polynomial.aeval (-x1) q *
      Polynomial.aeval (dX + x0 + x1) r
    Polynomial.aeval (substPartial K (-(x0 + x1)) (-x0)) p *
        Polynomial.aeval (substPartial K (-(x0 + x1)) (dX + x0)) q *
        Polynomial.aeval (dX + (x0 + x1)) r = P ∧
      Polynomial.aeval (-x0) p *
        Polynomial.aeval (substPartial K (dX + x0) (-x1)) q *
        Polynomial.aeval (substPartial K (dX + x0) (dX + x1)) r = P ∧
      Polynomial.aeval (substPartial K (-(x0 + x1)) (-x1)) q *
        Polynomial.aeval (substPartial K (-(x0 + x1)) (dX + x1)) p *
        Polynomial.aeval (dX + (x0 + x1)) r = P ∧
      Polynomial.aeval (-x1) q *
        Polynomial.aeval (substPartial K (dX + x1) (-x0)) p *
        Polynomial.aeval (substPartial K (dX + x1) (dX + x0)) r = P := by
  dsimp only
  simp only [map_add, map_neg, substPartial_C_X, substPartial_X, add_assoc, true_and]
  refine ⟨by ring, by ring, by ring⟩

private lemma currentLprod_eq_bilin {K A₀ : Type*} [CommRing K] [LeftPreLieRing A₀]
    [LeftPreLieAlgebra K A₀] (p q : K[X]) (a b : A₀) :
    currentLprod K A₀ (p ⊗ₜ[K] a) (q ⊗ₜ[K] b) =
      currentBilinAction (LinearMap.mul K A₀) (p ⊗ₜ[K] a) (q ⊗ₜ[K] b) := by
  rw [currentLprod_tmul, currentBilinAction_tmul, LinearMap.mul_apply']

/-- Example 3.8: the current module $K[X] \otimes_K M_0$ over $\mathrm{Cur}\,A_0$ associated to
any bimodule $M_0$ over a left-symmetric algebra $A_0$. -/
instance CurrentLeftSymm.instLeftSymmetricConformalModule (K A₀ M₀ : Type*) [CommRing K]
    [LeftPreLieRing A₀] [LeftPreLieAlgebra K A₀] [AddCommGroup M₀] [Module K M₀]
    [LeftPreLieModule K A₀ M₀] :
    LeftSymmetricConformalModule K (CurrentLeftSymm K A₀) (CurrentLeftSymm K M₀) where
  lsmul := currentModuleLsmul K A₀ M₀
  rsmul := currentModuleRsmul K A₀ M₀
  lsmul_partial_left := currentBilin_partial_left (LeftPreLieModule.lact (K := K))
  lsmul_partial_right := currentBilin_partial_right (LeftPreLieModule.lact (K := K))
  lsmul_assoc_symm x y w := by
    let lhsF := mkAssocOuterTrilinear (currentLprod K A₀) (currentModuleLsmul K A₀ M₀)
        (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 0) -
      mkAssocInnerTrilinear (currentModuleLsmul K A₀ M₀) (currentModuleLsmul K A₀ M₀)
        (MvPolynomial.X 0) (MvPolynomial.X 1)
    let rhsF0 := mkAssocOuterTrilinear (currentLprod K A₀) (currentModuleLsmul K A₀ M₀)
        (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 1) -
      mkAssocInnerTrilinear (currentModuleLsmul K A₀ M₀) (currentModuleLsmul K A₀ M₀)
        (MvPolynomial.X 1) (MvPolynomial.X 0)
    refine trilinear_tensor_eq_mod lhsF rhsF0.flip (fun p a q b r v ↦ ?_) x y w
    simp only [lhsF, rhsF0, mkAssocOuterTrilinear, mkAssocInnerTrilinear, mkAssocBilin,
      currentModuleLsmul, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.flip_apply]
    rw [currentLprod_eq_bilin, currentLprod_eq_bilin,
      eval_currentBilin_outer_anti (V₁ := A₀) (V₂ := M₀),
      eval_currentBilin_outer_conf (W₁ := M₀) (W₂ := M₀),
      eval_currentBilin_outer_anti (V₁ := A₀) (V₂ := M₀),
      eval_currentBilin_outer_conf (W₁ := M₀) (W₂ := M₀)]
    rcases currentBilin_assoc_poly p q r with ⟨hp1, hp2, hp3, hp4⟩
    rw [hp1, hp2, hp3, hp4, ← map_sub, ← map_sub, ← tmul_sub, ← tmul_sub, ← tmul_sub, ← tmul_sub]
    congr 3
    exact LeftPreLieModule.lact_assoc_symm a b v
  rsmul_partial_left := currentBilin_partial_left (LeftPreLieModule.ract (K := K))
  rsmul_partial_right := currentBilin_partial_right (LeftPreLieModule.ract (K := K))
  mixed_assoc_symm x y w := by
    let lhsF := mkAssocOuterTrilinear (currentModuleLsmul K A₀ M₀)
        (currentModuleRsmul K A₀ M₀) (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 0) -
      mkAssocInnerTrilinear (currentModuleLsmul K A₀ M₀)
        (currentModuleRsmul K A₀ M₀) (MvPolynomial.X 0) (MvPolynomial.X 1)
    let rhsF0 := mkAssocOuterTrilinear (currentModuleRsmul K A₀ M₀)
        (currentModuleRsmul K A₀ M₀) (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 1) -
      mkAssocInnerTrilinear (currentModuleRsmul K A₀ M₀) (currentLprod K A₀)
        (MvPolynomial.X 1) (MvPolynomial.X 0)
    refine trilinear_tensor_eq_mod lhsF rhsF0.flip (fun p a r v q b ↦ ?_) x w y
    simp only [lhsF, rhsF0, mkAssocOuterTrilinear, mkAssocInnerTrilinear, mkAssocBilin,
      currentModuleLsmul, currentModuleRsmul, LinearMap.sub_apply,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.flip_apply]
    rw [currentLprod_eq_bilin, eval_currentBilin_outer_anti (V₁ := M₀) (V₂ := M₀),
      eval_currentBilin_outer_conf (W₁ := M₀) (W₂ := M₀),
      eval_currentBilin_outer_anti (V₁ := M₀) (V₂ := M₀),
      eval_currentBilin_outer_conf (W₁ := A₀) (W₂ := M₀)]
    rcases currentBilin_assoc_poly p r q with ⟨hp1, hp2, hp3, hp4⟩
    rw [hp1, hp2, hp3, hp4, ← map_sub, ← map_sub, ← tmul_sub, ← tmul_sub, ← tmul_sub, ← tmul_sub,
      LinearMap.mul_apply', LeftPreLieModule.mixed_assoc_symm]

/-- Generator action $a_\lambda L = (\partial + c_1 \lambda + c_2) L$ in Example 3.7. -/
@[expose]
def rankOneModGenProd (K : Type*) [CommRing K] (c₁ c₂ : K) :
    PolynomialModule K (RankOneLeftSymm K) :=
  PolynomialModule.single K 0 (Polynomial.X + Polynomial.C c₂) +
    PolynomialModule.single K 1 (Polynomial.C c₁)

/-- Sesquilinear extension of $a_\lambda L = (\partial + c_1 \lambda + c_2) L$ on
`RankOneLeftSymm K` (Example 3.7). -/
@[expose]
def rankOneModLsmul (K : Type*) [CommRing K] (c₁ c₂ : K) :
    RankOneLeftSymm K →ₗ[K] RankOneLeftSymm K →ₗ[K] PolynomialModule K (RankOneLeftSymm K) :=
  LinearMap.mk₂ K
    (fun p q ↦ (p.comp (-Polynomial.X)) •
      Polynomial.aeval (shiftMul K (RankOneLeftSymm K)) q (rankOneModGenProd K c₁ c₂))
    (fun _ _ _ ↦ by rw [Polynomial.add_comp, add_smul])
    (fun _ _ _ ↦ by
      rw [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp,
        ← Polynomial.smul_eq_C_mul, smul_assoc])
    (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, smul_add])
    (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_comm])

@[simp]
theorem rankOneModLsmul_apply (K : Type*) [CommRing K] (c₁ c₂ : K)
    (p q : RankOneLeftSymm K) :
    rankOneModLsmul K c₁ c₂ p q =
      (p.comp (-Polynomial.X)) •
        Polynomial.aeval (shiftMul K (RankOneLeftSymm K)) q (rankOneModGenProd K c₁ c₂) := rfl

private lemma substPartial_C_C {K : Type*} [CommRing K] (ξ : MvPolynomial (Fin 2) K[X]) (a : K) :
    substPartial K ξ (MvPolynomial.C (Polynomial.C a)) = MvPolynomial.C (Polynomial.C a) := by
  simp [substPartial_C, Polynomial.C_eq_algebraMap,
    IsScalarTower.algebraMap_apply K K[X] (MvPolynomial (Fin 2) K[X])]

private lemma evalOnePolyAt_rankOneModLsmul {σ : Type*} (K : Type*) [CommRing K] (c₁ c₂ : K)
    (ξ : MvPolynomial σ K[X]) (p q : RankOneLeftSymm K) :
    evalOnePolyAt K (RankOneLeftSymm K) σ ξ (rankOneModLsmul K c₁ c₂ p q) =
      polyEndHom K (RankOneLeftSymm K) σ
        (Polynomial.aeval (-ξ) p * Polynomial.aeval (MvPolynomial.C Polynomial.X + ξ) q *
          (MvPolynomial.C Polynomial.X + MvPolynomial.C (Polynomial.C c₁) * ξ +
            MvPolynomial.C (Polynomial.C c₂)))
        (1 ⊗ₜ[K] (1 : RankOneLeftSymm K)) := by
  have hgen :
      evalOnePolyAt K (RankOneLeftSymm K) σ ξ (rankOneModGenProd K c₁ c₂) =
        polyEndHom K (RankOneLeftSymm K) σ
          (MvPolynomial.C Polynomial.X + MvPolynomial.C (Polynomial.C c₁) * ξ +
            MvPolynomial.C (Polynomial.C c₂))
          (1 ⊗ₜ[K] (1 : RankOneLeftSymm K)) := by
    simp only [rankOneModGenProd, map_add, evalOnePolyAt_single, pow_zero, pow_one, map_one,
      one_apply_eq_self, polyEndHom_C_tmul, smul_eq_mul, mul_one, LinearMap.add_apply]
    have hc1 : (1 ⊗ₜ[K] (Polynomial.C c₁ : RankOneLeftSymm K)) =
        polyEndHom K (RankOneLeftSymm K) σ (MvPolynomial.C (Polynomial.C c₁))
          (1 ⊗ₜ[K] (1 : RankOneLeftSymm K)) := by
      rw [polyEndHom_C_tmul, smul_eq_mul, mul_one]
    rw [tmul_add, hc1, ← mul_apply_eq_comp, ← map_mul, mul_comm]; abel
  rw [rankOneModLsmul_apply, evalOnePolyAt_poly_smul, evalOnePolyAt_aeval_shiftMul, hgen,
    Polynomial.aeval_comp, Polynomial.aeval_neg, Polynomial.aeval_X, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, ← map_mul, ← map_mul]

private lemma evalOnePolyAt_rankOneLprod {σ : Type*} (K : Type*) [CommRing K] (c : K)
    (ξ : MvPolynomial σ K[X]) (u v : RankOneLeftSymm K) :
    evalOnePolyAt K (RankOneLeftSymm K) σ ξ (rankOneLprod K c u v) =
      polyEndHom K (RankOneLeftSymm K) σ
        (Polynomial.aeval (-ξ) u * Polynomial.aeval (MvPolynomial.C Polynomial.X + ξ) v *
          (MvPolynomial.C Polynomial.X + ξ + MvPolynomial.C (Polynomial.C c)))
        (1 ⊗ₜ[K] (1 : RankOneLeftSymm K)) := by
  have hgen : evalOnePolyAt K (RankOneLeftSymm K) σ ξ (rankOneGenProd K c) =
      polyEndHom K (RankOneLeftSymm K) σ
        (MvPolynomial.C Polynomial.X + ξ + MvPolynomial.C (Polynomial.C c))
        (1 ⊗ₜ[K] (1 : RankOneLeftSymm K)) := by
    rw [rankOneGenProd_def]
    simp only [map_add, evalOnePolyAt_single, pow_zero, pow_one, map_one,
      one_apply_eq_self, polyEndHom_C_tmul, smul_eq_mul, mul_one, LinearMap.add_apply]
    rw [tmul_add]; abel
  rw [rankOneLprod_apply, evalOnePolyAt_poly_smul, evalOnePolyAt_aeval_shiftMul, hgen,
    Polynomial.aeval_comp, Polynomial.aeval_neg, Polynomial.aeval_X, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, ← map_mul, ← map_mul]

private lemma rankOne_lsmul_assoc_symm (K : Type*) [CommRing K] (c c₁ c₂ : K)
    (p q r : RankOneLeftSymm K) :
    let _ : LeftSymmetricConformalAlgebra K (RankOneLeftSymm K) := rankOneLeftSymmAlg K c
    evalMapAt K (RankOneLeftSymm K) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
          ((rankOneModLsmul K c₁ c₂).flip r)
          (evalOnePolyAt K (RankOneLeftSymm K) (Fin 2) (MvPolynomial.X 0)
            (LeftSymmetricConformalAlgebra.lprod p q)) -
        evalMapAt K (RankOneLeftSymm K) (Fin 2) (MvPolynomial.X 0) (rankOneModLsmul K c₁ c₂ p)
          (evalOnePolyAt K (RankOneLeftSymm K) (Fin 2) (MvPolynomial.X 1)
            (rankOneModLsmul K c₁ c₂ q r)) =
      evalMapAt K (RankOneLeftSymm K) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
          ((rankOneModLsmul K c₁ c₂).flip r)
          (evalOnePolyAt K (RankOneLeftSymm K) (Fin 2) (MvPolynomial.X 1)
            (LeftSymmetricConformalAlgebra.lprod q p)) -
        evalMapAt K (RankOneLeftSymm K) (Fin 2) (MvPolynomial.X 1) (rankOneModLsmul K c₁ c₂ q)
          (evalOnePolyAt K (RankOneLeftSymm K) (Fin 2) (MvPolynomial.X 0)
            (rankOneModLsmul K c₁ c₂ p r)) := by
  let _ : LeftSymmetricConformalAlgebra K (RankOneLeftSymm K) := rankOneLeftSymmAlg K c
  apply sub_eq_zero.mp
  have hanti : ∀ s : RankOneLeftSymm K,
      (rankOneModLsmul K c₁ c₂).flip r ((Polynomial.X : K[X]) • s) =
        -((Polynomial.X : K[X]) • (rankOneModLsmul K c₁ c₂).flip r s) := fun s ↦ by
    simp only [LinearMap.flip_apply, rankOneModLsmul_apply, smul_eq_mul, Polynomial.mul_comp,
      Polynomial.X_comp, neg_mul, neg_smul, mul_smul]
  have hconf : ∀ t s : RankOneLeftSymm K,
      rankOneModLsmul K c₁ c₂ t ((Polynomial.X : K[X]) • s) =
        shiftMul _ _ (rankOneModLsmul K c₁ c₂ t s) := fun t s ↦ by
    simp only [rankOneModLsmul_apply, smul_eq_mul, map_mul, Polynomial.aeval_X,
      mul_apply_eq_comp, shiftMul_smul]
  have hev_anti : ∀ (ξ₁ ξ₂ : MvPolynomial (Fin 2) K[X]) (u v : RankOneLeftSymm K),
      evalMapAt K (RankOneLeftSymm K) (Fin 2) ξ₁ ((rankOneModLsmul K c₁ c₂).flip r)
          (evalOnePolyAt K (RankOneLeftSymm K) (Fin 2) ξ₂
            (LeftSymmetricConformalAlgebra.lprod u v)) =
        polyEndHom K (RankOneLeftSymm K) (Fin 2)
          (Polynomial.aeval (substPartial K (-ξ₁) (-ξ₂)) u *
            Polynomial.aeval (substPartial K (-ξ₁) (MvPolynomial.C Polynomial.X + ξ₂)) v *
            Polynomial.aeval (MvPolynomial.C Polynomial.X + ξ₁) r *
            (substPartial K (-ξ₁) (MvPolynomial.C Polynomial.X + ξ₂) +
              MvPolynomial.C (Polynomial.C c)) *
            (MvPolynomial.C Polynomial.X + MvPolynomial.C (Polynomial.C c₁) * ξ₁ +
              MvPolynomial.C (Polynomial.C c₂)))
          (1 ⊗ₜ[K] (1 : RankOneLeftSymm K)) := by
    intro ξ₁ ξ₂ u v
    have hlp : LeftSymmetricConformalAlgebra.lprod (K := K) u v = rankOneLprod K c u v := rfl
    rw [hlp, evalOnePolyAt_rankOneLprod, evalMapAt_polyEndHom_of_anticonformal K _ _ hanti,
      evalMapAt_one_tmul]
    change polyEndHom _ _ _ _ (evalOnePolyAt _ _ _ _ (rankOneModLsmul K c₁ c₂ 1 r)) = _
    rw [evalOnePolyAt_rankOneModLsmul, ← mul_apply_eq_comp, ← map_mul]
    congr 2
    simp only [map_mul, map_add, substPartial_aeval_mod, substPartial_C_C,
      Polynomial.aeval_one, one_mul]
    ring
  have hev_conf : ∀ (ξ₁ ξ₂ : MvPolynomial (Fin 2) K[X]) (u v : RankOneLeftSymm K),
      evalMapAt K (RankOneLeftSymm K) (Fin 2) ξ₁ (rankOneModLsmul K c₁ c₂ u)
          (evalOnePolyAt K (RankOneLeftSymm K) (Fin 2) ξ₂ (rankOneModLsmul K c₁ c₂ v r)) =
        polyEndHom K (RankOneLeftSymm K) (Fin 2)
          (Polynomial.aeval (-ξ₁) u *
            Polynomial.aeval (substPartial K (MvPolynomial.C Polynomial.X + ξ₁) (-ξ₂)) v *
            Polynomial.aeval (substPartial K (MvPolynomial.C Polynomial.X + ξ₁)
              (MvPolynomial.C Polynomial.X + ξ₂)) r *
            (substPartial K (MvPolynomial.C Polynomial.X + ξ₁) (MvPolynomial.C Polynomial.X +
              MvPolynomial.C (Polynomial.C c₁) * ξ₂ + MvPolynomial.C (Polynomial.C c₂))) *
            (MvPolynomial.C Polynomial.X + MvPolynomial.C (Polynomial.C c₁) * ξ₁ +
              MvPolynomial.C (Polynomial.C c₂)))
          (1 ⊗ₜ[K] (1 : RankOneLeftSymm K)) := by
    intro ξ₁ ξ₂ u v
    rw [evalOnePolyAt_rankOneModLsmul, evalMapAt_polyEndHom_of_conformal K _ _ (hconf u),
      evalMapAt_one_tmul, evalOnePolyAt_rankOneModLsmul, ← mul_apply_eq_comp, ← map_mul]
    congr 2
    simp only [map_mul, map_add, substPartial_aeval_mod, substPartial_C_C,
      Polynomial.aeval_one, mul_one]
    ring
  rw [hev_anti, hev_conf, hev_anti, hev_conf, ← LinearMap.sub_apply, ← LinearMap.sub_apply,
    ← LinearMap.sub_apply, ← map_sub, ← map_sub, ← map_sub]
  let x0 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 1
  let dX : MvPolynomial (Fin 2) K[X] := MvPolynomial.C Polynomial.X
  let kc : MvPolynomial (Fin 2) K[X] := MvPolynomial.C (Polynomial.C c)
  let kc₁ : MvPolynomial (Fin 2) K[X] := MvPolynomial.C (Polynomial.C c₁)
  let kc₂ : MvPolynomial (Fin 2) K[X] := MvPolynomial.C (Polynomial.C c₂)
  have hs0 : substPartial K (-(x0 + x1)) (-x0) = -x0 ∧
      substPartial K (-(x0 + x1)) (dX + x0) = -x1 ∧
      substPartial K (-(x0 + x1)) (-x1) = -x1 ∧
      substPartial K (-(x0 + x1)) (dX + x1) = -x0 ∧
      substPartial K (dX + x0) (-x1) = -x1 ∧
      substPartial K (dX + x0) (dX + x1) = dX + x0 + x1 ∧
      substPartial K (dX + x0) (dX + kc₁ * x1 + kc₂) = dX + x0 + kc₁ * x1 + kc₂ ∧
      substPartial K (dX + x1) (-x0) = -x0 ∧
      substPartial K (dX + x1) (dX + x0) = dX + x0 + x1 ∧
      substPartial K (dX + x1) (dX + kc₁ * x0 + kc₂) = dX + x1 + kc₁ * x0 + kc₂ := by
    dsimp only [x0, x1, dX, kc₁, kc₂]
    simp only [map_add, map_neg, map_mul, substPartial_C_X, substPartial_X, substPartial_C_C,
      true_and, and_true]
    exact ⟨by ring, by ring, by ring⟩
  rcases hs0 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  change (polyEndHom K (RankOneLeftSymm K) (Fin 2) _) _ = 0
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ← add_assoc dX x0 x1]
  have hzero :
      Polynomial.aeval (-x0) p * Polynomial.aeval (-x1) q * Polynomial.aeval (dX + x0 + x1) r *
            (-x1 + kc) * (dX + kc₁ * (x0 + x1) + kc₂) -
          Polynomial.aeval (-x0) p * Polynomial.aeval (-x1) q * Polynomial.aeval (dX + x0 + x1) r *
            (dX + x0 + kc₁ * x1 + kc₂) * (dX + kc₁ * x0 + kc₂) -
        (Polynomial.aeval (-x1) q * Polynomial.aeval (-x0) p * Polynomial.aeval (dX + x0 + x1) r *
            (-x0 + kc) * (dX + kc₁ * (x0 + x1) + kc₂) -
          Polynomial.aeval (-x1) q * Polynomial.aeval (-x0) p * Polynomial.aeval (dX + x0 + x1) r *
            (dX + x1 + kc₁ * x0 + kc₂) * (dX + kc₁ * x1 + kc₂)) = 0 := by ring
  rw [hzero, map_zero, LinearMap.zero_apply]

/-- Example 3.7: for all $c, c_1, c_2 \in K$, the rank-one module $M = K[\partial]L$ over
`rankOneLeftSymmAlg K c` with $a_\lambda L = (\partial + c_1 \lambda + c_2) L$ and
$L_\lambda a = 0$ is a left-symmetric conformal module. -/
@[instance_reducible]
def rankOneMod (K : Type*) [CommRing K] (c c₁ c₂ : K) :
    let _ : LeftSymmetricConformalAlgebra K (RankOneLeftSymm K) := rankOneLeftSymmAlg K c
    LeftSymmetricConformalModule K (RankOneLeftSymm K) (RankOneLeftSymm K) :=
  let _ : LeftSymmetricConformalAlgebra K (RankOneLeftSymm K) := rankOneLeftSymmAlg K c
  { lsmul := rankOneModLsmul K c₁ c₂
    rsmul := 0
    lsmul_partial_left p q := by
      simp only [rankOneModLsmul_apply, smul_eq_mul, Polynomial.mul_comp, Polynomial.X_comp,
        neg_mul, neg_smul, mul_smul]
    lsmul_partial_right p q := by
      simp only [rankOneModLsmul_apply, smul_eq_mul, map_mul, Polynomial.aeval_X,
        mul_apply_eq_comp, shiftMul_smul]
    lsmul_assoc_symm := rankOne_lsmul_assoc_symm K c c₁ c₂
    rsmul_partial_left _ _ := by simp
    rsmul_partial_right _ _ := by simp
    mixed_assoc_symm _ b _ := by
      have hfl : (0 : RankOneLeftSymm K →ₗ[K] RankOneLeftSymm K →ₗ[K]
          PolynomialModule K (RankOneLeftSymm K)).flip b = 0 := LinearMap.ext fun _ ↦ rfl
      simp only [hfl, evalMapAt_zero_left, LinearMap.zero_apply, map_zero, sub_self] }

end ExamplesModule

section ChomInjection

variable (K M : Type*) [CommRing K] [AddCommGroup M] [Module K M]

private def mvCoeff3 (α : Fin 3 →₀ ℕ) : (MvPolynomial (Fin 3) K ⊗[K] M) →ₗ[K] M :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun (q : MvPolynomial (Fin 3) K) (m : M) ↦ (q.coeff α) • m)
    (fun q₁ q₂ m ↦ by change (q₁.coeff α + q₂.coeff α) • m = _; rw [add_smul])
    (fun r q m ↦ by change (r * q.coeff α) • m = _; rw [mul_smul])
    (fun _ _ _ ↦ by rw [smul_add])
    (fun _ _ _ ↦ by rw [smul_comm])

@[simp]
private lemma mvCoeff3_tmul (α : Fin 3 →₀ ℕ) (q : MvPolynomial (Fin 3) K) (m : M) :
    mvCoeff3 K M α (q ⊗ₜ[K] m) = (q.coeff α) • m := rfl

private lemma mvCoeff3_polyEndHom_X [Module K[X] M] [IsScalarTower K K[X] M]
    (s : Fin 3) (α : Fin 3 →₀ ℕ) (v : MvPolynomial (Fin 3) K ⊗[K] M) :
    mvCoeff3 K M α (polyEndHom K M (Fin 3) (MvPolynomial.X s) v) =
      if α s = 0 then 0 else mvCoeff3 K M (α - Finsupp.single s 1) v := by
  induction v using TensorProduct.inductionOn with
  | tmul q m =>
    simp only [polyEndHom_X_tmul, mvCoeff3_tmul]
    split_ifs with hα
    · have h0 : (MvPolynomial.X s * q).coeff α = 0 := by
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rcases Finset.mem_antidiagonal.mp hx with ⟨rfl⟩
        by_cases h1 : x.1 = Finsupp.single s 1
        · rw [h1] at hα; simp at hα
        · simp [MvPolynomial.coeff_X, Ne.symm h1]
      rw [h0, zero_smul]
    · have hsub : α = Finsupp.single s 1 + (α - Finsupp.single s 1) := by
        ext i; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with h <;> subst_vars <;> omega
      conv_lhs => rw [hsub, MvPolynomial.coeff_X_mul]
  | add x y hx hy => simp only [map_add, hx, hy]; split_ifs <;> simp

private lemma mapDomain_castSucc_two (e : Fin 2 →₀ ℕ) : (e.mapDomain Fin.castSucc) 2 = 0 := by
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi

private lemma mvCoeff3_shiftPow_step [Module K[X] M] [IsScalarTower K K[X] M]
    (k : ℕ) (β : Fin 3 →₀ ℕ) (v : MvPolynomial (Fin 3) K ⊗[K] M) :
    mvCoeff3 K M β
        (polyEndHom K M (Fin 3)
          ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ (k + 1)) v) =
      (if β 0 = 0 then 0 else mvCoeff3 K M (β - Finsupp.single 0 1)
        (polyEndHom K M (Fin 3) ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ k) v)) +
      (if β 1 = 0 then 0 else mvCoeff3 K M (β - Finsupp.single 1 1)
        (polyEndHom K M (Fin 3) ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ k) v)) +
      (if β 2 = 0 then 0 else mvCoeff3 K M (β - Finsupp.single 2 1)
        (polyEndHom K M (Fin 3)
          ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ k) v)) := by
  have hmul :
      (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 : MvPolynomial (Fin 3) K[X]) ^
          (k + 1) =
        MvPolynomial.X 0 * (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ k +
          MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ k +
          MvPolynomial.X 2 * (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ k := by
    rw [pow_succ']; ring
  rw [hmul, map_add, map_add, map_mul, map_mul, map_mul, LinearMap.add_apply, LinearMap.add_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, map_add, map_add,
    mvCoeff3_polyEndHom_X, mvCoeff3_polyEndHom_X, mvCoeff3_polyEndHom_X]

private lemma mvCoeff3_shiftPow_vanish [Module K[X] M] [IsScalarTower K K[X] M]
    (e : Fin 2 →₀ ℕ) (k : ℕ) (m : M) (β : Fin 3 →₀ ℕ) (hβ : k < β 2) :
    mvCoeff3 K M β
        (polyEndHom K M (Fin 3)
          ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ k)
          (MvPolynomial.monomial (e.mapDomain Fin.castSucc) 1 ⊗ₜ[K] m)) = 0 := by
  induction k generalizing β with
  | zero =>
    have hne : e.mapDomain Fin.castSucc ≠ β := fun h ↦ by
      have h2 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h
      rw [mapDomain_castSucc_two] at h2; omega
    simp [hne]
  | succ k ih =>
    set Wk := polyEndHom K M (Fin 3)
      ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ k)
      (MvPolynomial.monomial (e.mapDomain Fin.castSucc) 1 ⊗ₜ[K] m)
    rw [mvCoeff3_shiftPow_step]
    have h0 : ∀ s : Fin 3,
        (if β s = 0 then 0 else mvCoeff3 K M (β - Finsupp.single s 1) Wk) = 0 := by
      intro s; split_ifs with hbs
      · rfl
      · refine ih (β - Finsupp.single s 1) ?_; fin_cases s <;> simp at hbs ⊢ <;> omega
    rw [h0 0, h0 1, h0 2, add_zero, add_zero]

private lemma mvCoeff3_shiftPow_top [Module K[X] M] [IsScalarTower K K[X] M]
    (e e₀ : Fin 2 →₀ ℕ) (k : ℕ) (m : M) :
    mvCoeff3 K M (e₀.mapDomain Fin.castSucc + Finsupp.single 2 k)
        (polyEndHom K M (Fin 3)
          ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ k)
          (MvPolynomial.monomial (e.mapDomain Fin.castSucc) 1 ⊗ₜ[K] m)) =
      if e = e₀ then m else 0 := by
  induction k generalizing e₀ with
  | zero =>
    simp only [pow_zero, map_one, one_apply_eq_self, Finsupp.single_zero, add_zero,
      mvCoeff3_tmul, MvPolynomial.coeff_monomial]
    by_cases he : e = e₀
    · subst he; simp
    · have hne : e.mapDomain Fin.castSucc ≠ e₀.mapDomain Fin.castSucc := fun h ↦
        he (Finsupp.mapDomain_injective (@Fin.castSucc_injective 2) h)
      simp [he, hne]
  | succ k ih =>
    let β := e₀.mapDomain Fin.castSucc + Finsupp.single (2 : Fin 3) (k + 1)
    have hβ2 : β 2 = k + 1 := by simp [β, mapDomain_castSucc_two]
    have hsub2 : β - Finsupp.single 2 1 = e₀.mapDomain Fin.castSucc + Finsupp.single 2 k := by
      ext i; fin_cases i
      · simp [β]
      · simp [β]
      · simp [β]
    set Wk := polyEndHom K M (Fin 3)
      ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ k)
      (MvPolynomial.monomial (e.mapDomain Fin.castSucc) 1 ⊗ₜ[K] m)
    change mvCoeff3 K M β _ = _
    rw [mvCoeff3_shiftPow_step]
    have h0 : ∀ s : Fin 3, s ≠ 2 →
        (if β s = 0 then 0 else mvCoeff3 K M (β - Finsupp.single s 1) Wk) = 0 := by
      intro s hs; split_ifs with hbs
      · rfl
      · refine mvCoeff3_shiftPow_vanish K M e k m (β - Finsupp.single s 1) ?_
        fin_cases s <;> simp at hs hbs ⊢ <;> omega
    have h2 : (if β 2 = 0 then 0 else mvCoeff3 K M (β - Finsupp.single 2 1) Wk) =
        if e = e₀ then m else 0 := by
      rw [ite_eq_right_iff.mpr (fun h0' ↦ ((by omega : β 2 ≠ 0) h0').elim), hsub2]; exact ih e₀
    rw [h0 0 (by decide), h0 1 (by decide), h2, zero_add, zero_add]

private lemma tensor_mv_decomp {N : Type*} [AddCommGroup N] [Module K N]
    (W : MvPolynomial (Fin 2) K ⊗[K] N) :
    ∃ (S : Finset (Fin 2 →₀ ℕ)) (f : (Fin 2 →₀ ℕ) → N),
      W = ∑ e ∈ S, MvPolynomial.monomial e (1 : K) ⊗ₜ[K] f e := by
  induction W using TensorProduct.inductionOn with
  | tmul q n =>
    refine ⟨q.support, fun e ↦ q.coeff e • n, ?_⟩
    conv_lhs => rw [q.as_sum, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun e _ ↦ by
      rw [← mul_one (q.coeff e), ← smul_eq_mul, ← MvPolynomial.smul_monomial,
        TensorProduct.smul_tmul]
  | add x y hx hy =>
    classical
    rcases hx with ⟨S₁, f₁, rfl⟩; rcases hy with ⟨S₂, f₂, rfl⟩
    refine ⟨S₁ ∪ S₂, fun e ↦ (if e ∈ S₁ then f₁ e else 0) + (if e ∈ S₂ then f₂ e else 0), ?_⟩
    have hsub : ∀ (A B : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → N),
        ∑ e ∈ A, MvPolynomial.monomial e (1 : K) ⊗ₜ[K] g e =
          ∑ e ∈ A ∪ B, MvPolynomial.monomial e (1 : K) ⊗ₜ[K] (if e ∈ A then g e else 0) := by
      intro A B g
      rw [← Finset.sum_subset Finset.subset_union_left (fun e _ he ↦ by simp [he])]
      exact Finset.sum_congr rfl fun e he ↦ by simp [he]
    have h2 : ∑ e ∈ S₂, MvPolynomial.monomial e (1 : K) ⊗ₜ[K] f₂ e =
        ∑ e ∈ S₁ ∪ S₂, MvPolynomial.monomial e (1 : K) ⊗ₜ[K] (if e ∈ S₂ then f₂ e else 0) := by
      rw [Finset.union_comm]; exact hsub S₂ S₁ f₂
    rw [hsub S₁ S₂ f₁, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (tmul_add _ _ _).symm

/-- Embed `MvPolynomial (Fin 2) K ⊗[K] N` into `MvPolynomial (Fin 3) K ⊗[K] N` along
`Fin.castSucc : Fin 2 → Fin 3` (`X 0 ↦ X 0`, `X 1 ↦ X 1`). -/
def embedTwoToThree {N : Type*} [AddCommGroup N] [Module K N]
    [Module K[X] N] [IsScalarTower K K[X] N] :
    (MvPolynomial (Fin 2) K ⊗[K] N) →ₗ[K] (MvPolynomial (Fin 3) K ⊗[K] N) :=
  polySubst K N (fun i : Fin 2 ↦ MvPolynomial.X i.castSucc)

theorem embedTwoToThree_def {N : Type*} [AddCommGroup N] [Module K N]
    [Module K[X] N] [IsScalarTower K K[X] N] :
    embedTwoToThree K (N := N) =
      polySubst K N (fun i : Fin 2 ↦ MvPolynomial.X i.castSucc) := by
  unfold embedTwoToThree; rfl

@[simp]
theorem embedTwoToThree_monomial_tmul {N : Type*} [AddCommGroup N] [Module K N]
    [Module K[X] N] [IsScalarTower K K[X] N] (e : Fin 2 →₀ ℕ) (n : N) :
    embedTwoToThree K (MvPolynomial.monomial e (1 : K) ⊗ₜ[K] n) =
      MvPolynomial.monomial (e.mapDomain Fin.castSucc) (1 : K) ⊗ₜ[K] n := by
  rw [embedTwoToThree, polySubst_tmul]
  have hae : MvPolynomial.aeval
      (fun i : Fin 2 ↦ (MvPolynomial.X i.castSucc : MvPolynomial (Fin 3) K[X]))
      (MvPolynomial.monomial e (1 : K)) =
      MvPolynomial.map (algebraMap K K[X])
        (MvPolynomial.monomial (e.mapDomain Fin.castSucc) (1 : K)) := by
    have he2 : e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
      ext i; fin_cases i <;> simp
    have hm2 : (MvPolynomial.monomial e (1 : K) : MvPolynomial (Fin 2) K) =
        MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 := by
      conv_lhs => rw [he2]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul]
    have hm3 : (MvPolynomial.monomial (e.mapDomain Fin.castSucc) (1 : K) : MvPolynomial (Fin 3) K) =
        MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 := by
      have he3 : e.mapDomain Fin.castSucc = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
        conv_lhs => rw [he2]
        simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]; rfl
      conv_lhs => rw [he3]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hm2, hm3]; simp
  rw [hae, polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul, mul_one]

/-- Joint injectivity of three-parameter evaluation at $\lambda + \mu + \gamma$ across all $b \in A$
on `MvPolynomial (Fin 2) K ⊗[K] ConformalLinearMap K A M`. -/
theorem eq_zero_of_evalMapAt_chomEvalAt_add_three_eq_zero [Module K[X] M] [IsScalarTower K K[X] M]
    {A : Type*} [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
    (W : MvPolynomial (Fin 2) K ⊗[K] ConformalLinearMap K A M)
    (h : ∀ b : A,
      evalMapAt K M (Fin 3) (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)
        (chomEvalAt K M b) (embedTwoToThree K W) = 0) :
    W = 0 := by
  classical
  by_contra hW
  rcases tensor_mv_decomp K W with ⟨S, f, rfl⟩
  let S₀ := S.filter fun e ↦ f e ≠ 0
  have hS₀ : S₀.Nonempty := by
    by_contra hemp; apply hW; refine Finset.sum_eq_zero fun e he ↦ ?_
    have hfe : f e = 0 := by_contra fun hne ↦ hemp ⟨e, Finset.mem_filter.mpr ⟨he, hne⟩⟩
    simp [hfe]
  rcases hS₀ with ⟨e_init, he_init⟩
  have hfe_init : f e_init ≠ 0 := (Finset.mem_filter.mp he_init).2
  have hb_ex : ∃ b : A, f e_init b ≠ 0 := by
    by_contra hall; push Not at hall; exact hfe_init (ConformalLinearMap.ext hall)
  rcases hb_ex with ⟨b, hfb_init⟩
  let S_b := S₀.filter fun e ↦ f e b ≠ 0
  let P : Finset ((Fin 2 →₀ ℕ) × ℕ) :=
    S_b.biUnion fun e ↦ (f e b).coeff.support.image fun k ↦ (e, k)
  have hP : P.Nonempty := by
    have hfb_c : (f e_init b).coeff ≠ 0 := fun h0 ↦
      hfb_init (PolynomialModule.ext (by rw [h0]; rfl))
    rcases Finsupp.support_nonempty_iff.mpr hfb_c with ⟨k₁, hk₁⟩
    exact ⟨(e_init, k₁), Finset.mem_biUnion.mpr
      ⟨e_init, Finset.mem_filter.mpr ⟨he_init, hfb_init⟩, Finset.mem_image.mpr ⟨k₁, hk₁, rfl⟩⟩⟩
  rcases Finset.exists_max_image P (fun p ↦ p.2) hP with ⟨⟨e₀, k₀⟩, hp₀, hmaxK⟩
  rcases Finset.mem_biUnion.mp hp₀ with ⟨e', he'S, hk'img⟩
  rcases Finset.mem_image.mp hk'img with ⟨k', hk'supp, hpair⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  have he₀_S : e' ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp he'S).1).1
  have hk₀_ne : (f e' b).coeff k' ≠ 0 := Finsupp.mem_support_iff.mp hk'supp
  let β := e'.mapDomain Fin.castSucc + Finsupp.single (2 : Fin 3) k'
  have hβ2 : β 2 = k' := by simp [β, mapDomain_castSucc_two]
  have hproj := congrArg (mvCoeff3 K M β) (h b)
  rw [map_zero, map_sum, map_sum, map_sum] at hproj
  have hterm : ∀ e ∈ S,
      mvCoeff3 K M β
        (evalMapAt K M (Fin 3) (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)
          (chomEvalAt K M b) (embedTwoToThree K (MvPolynomial.monomial e (1 : K) ⊗ₜ[K] f e))) =
      if e = e' then (f e' b).coeff k' else 0 := by
    intro e he
    rw [embedTwoToThree_monomial_tmul, evalMapAt_tmul, chomEvalAt_apply]
    by_cases hfe : f e = 0
    · have hene : e ≠ e' := fun h ↦ hk₀_ne (by subst h; simp [hfe])
      simp [hfe, hene]
    · by_cases hfb : f e b = 0
      · have hene : e ≠ e' := fun h ↦ hk₀_ne (by subst h; simp [hfb])
        simp [hfb, hene]
      · have heSb : e ∈ S_b := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he, hfe⟩, hfb⟩
        have hP_sum : f e b = ∑ k ∈ (f e b).coeff.support,
            PolynomialModule.single K k ((f e b).coeff k) := by
          ext j; rw [PolynomialModule.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
          by_cases hj : j ∈ (f e b).coeff.support
          · rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [PolynomialModule.coeff_single,
              hij.symm]) (fun hnj ↦ (hnj hj).elim)]; simp
          · rw [Finset.sum_eq_zero (fun i hi ↦ by
              simp [PolynomialModule.coeff_single, show i ≠ j from fun h ↦ hj (h ▸ hi)]),
              Finsupp.notMem_support_iff.mp hj]
        conv_lhs => rw [hP_sum]
        simp only [map_sum, Finset.smul_sum, evalOnePolyAt_single]
        rw [Finset.sum_congr rfl (fun k _ ↦ by
          rw [← polyEndHom_map_algebraMap K M (Fin 3)
                (MvPolynomial.monomial (e.mapDomain Fin.castSucc) (1 : K)),
            ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp,
            polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul, mul_one])]
        by_cases hee₀ : e = e'
        · rw [hee₀, ite_eq_left_iff.mpr (fun h0 ↦ (h0 rfl).elim), Finset.sum_eq_single k']
          · simpa [β] using mvCoeff3_shiftPow_top K M e' e' k' ((f e' b).coeff k')
          · intro k hk hkne
            have hleK : k ≤ k' := hmaxK (e', k)
              (Finset.mem_biUnion.mpr ⟨e', hee₀ ▸ heSb, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩)
            exact mvCoeff3_shiftPow_vanish K M e' k ((f e' b).coeff k) β (by rw [hβ2]; omega)
          · intro hk; exact (hk hk'supp).elim
        · rw [ite_eq_right_iff.mpr (fun h0 ↦ (hee₀ h0).elim)]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hleK : k ≤ k' := hmaxK (e, k)
            (Finset.mem_biUnion.mpr ⟨e, heSb, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩)
          by_cases hkeq : k = k'
          · subst hkeq
            simpa [β, hee₀] using mvCoeff3_shiftPow_top K M e e' k ((f e b).coeff k)
          · exact mvCoeff3_shiftPow_vanish K M e k ((f e b).coeff k) β (by rw [hβ2]; omega)
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun h0 ↦ (h0 he₀_S).elim)] at hproj
  exact hk₀_ne hproj

/-- Equality criterion in `MvPolynomial (Fin 2) K ⊗[K] ConformalLinearMap K A M` by evaluating
at $\lambda + \mu + \gamma$ on every $b \in A$. -/
theorem eq_of_evalMapAt_chomEvalAt_add_three_eq [Module K[X] M] [IsScalarTower K K[X] M]
    {A : Type*} [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
    (U V : MvPolynomial (Fin 2) K ⊗[K] ConformalLinearMap K A M)
    (h : ∀ b : A,
      evalMapAt K M (Fin 3) (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)
        (chomEvalAt K M b) (embedTwoToThree K U) =
      evalMapAt K M (Fin 3) (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)
        (chomEvalAt K M b) (embedTwoToThree K V)) :
    U = V := by
  apply sub_eq_zero.mp
  refine eq_zero_of_evalMapAt_chomEvalAt_add_three_eq_zero K M (U - V) fun b ↦ ?_
  rw [map_sub, map_sub, h b, sub_self]

/-- View a conformal-homomorphism polynomial `P : PolynomialModule K (ConformalLinearMap K A M)`
as a $K$-linear map `A →ₗ[K] PolynomialModule K M` via
`P a = ∑ k, (lambdaMul K M ^ k) (P.coeff k a)`. -/
def polyModChomToLinear [Module K[X] M] [IsScalarTower K K[X] M]
    {A : Type*} [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A] :
    PolynomialModule K (ConformalLinearMap K A M) →ₗ[K] A →ₗ[K] PolynomialModule K M where
  toFun P :=
    { toFun := fun a ↦ P.coeff.sum fun k g ↦ (lambdaMul K M ^ k) (g a)
      map_add' := fun a₁ a₂ ↦ by
        rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [ConformalLinearMap.map_add, map_add]
      map_smul' := fun r a ↦ by
        rw [Finsupp.sum, Finsupp.sum, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [ConformalLinearMap.map_smul, map_smul] }
  map_add' P₁ P₂ := LinearMap.ext fun a ↦ by
    change (P₁ + P₂).coeff.sum (fun k g ↦ (lambdaMul K M ^ k) (g a)) = _
    rw [PolynomialModule.coeff_add]
    exact Finsupp.sum_add_index (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
  map_smul' r P := LinearMap.ext fun a ↦ by
    change (r • P).coeff.sum (fun k g ↦ (lambdaMul K M ^ k) (g a)) =
      r • P.coeff.sum (fun k g ↦ (lambdaMul K M ^ k) (g a))
    have hc : (r • P).coeff = r • P.coeff := rfl
    rw [hc, Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [ConformalLinearMap.smul_apply]

@[simp]
theorem polyModChomToLinear_single [Module K[X] M] [IsScalarTower K K[X] M]
    {A : Type*} [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
    (k : ℕ) (g : ConformalLinearMap K A M) (a : A) :
    polyModChomToLinear K M (PolynomialModule.single K k g) a = (lambdaMul K M ^ k) (g a) := by
  change (PolynomialModule.single K k g).coeff.sum (fun j h ↦ (lambdaMul K M ^ j) (h a)) = _
  rw [PolynomialModule.coeff_single, Finsupp.sum_single_index (by simp)]

/-- Coerce a polynomial family in `CHom(A, M)[λ]` to a `K`-linear map `A →ₗ[K] M[λ]`. -/
scoped instance instCoePolyModChomLinear [Module K[X] M] [IsScalarTower K K[X] M]
    {A : Type*} [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A] :
    CoeOut (PolynomialModule K (ConformalLinearMap K A M)) (A →ₗ[K] PolynomialModule K M) where
  coe := polyModChomToLinear K M

/-- Evaluation of a monomial `PolynomialModule.single K k g` under `evalMapAt`. -/
lemma evalMapAt_polyMod_single [Module K[X] M] [IsScalarTower K K[X] M]
    {A : Type*} [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A] {σ : Type*}
    (p : MvPolynomial σ K[X]) (k : ℕ) (g : ConformalLinearMap K A M)
    (v : MvPolynomial σ K ⊗[K] A) :
    evalMapAt K M σ p (PolynomialModule.single K k g) v =
      polyEndHom K M σ (p ^ k) (evalMapAt K M σ p g.toLinearMap v) := by
  change evalMapAt K M σ p (polyModChomToLinear K M (PolynomialModule.single K k g)) v = _
  refine tensor_linear_eq (K := K)
    (evalMapAt K M σ p (polyModChomToLinear K M (PolynomialModule.single K k g)))
    ((polyEndHom K M σ (p ^ k)).comp (evalMapAt K M σ p g.toLinearMap)) (fun r u ↦ ?_) v
  simp only [evalMapAt_tmul, polyModChomToLinear_single, LinearMap.comp_apply,
    ConformalLinearMap.toLinearMap_apply]
  have hpow : ∀ n : ℕ, evalOnePolyAt K M σ p ((lambdaMul K M ^ n) (g u)) =
      polyEndHom K M σ (p ^ n) (evalOnePolyAt K M σ p (g u)) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hmul : (lambdaMul K M ^ (n + 1)) (g u) =
          (Polynomial.X : K[X]) • ((lambdaMul K M ^ n) (g u)) := by
        rw [pow_succ', mul_apply_eq_comp]; rfl
      rw [hmul, evalOnePolyAt_X_smul, ih, pow_succ', map_mul, mul_apply_eq_comp]
  rw [hpow, ← polyEndHom_map_algebraMap K M σ r, ← mul_apply_eq_comp, ← map_mul, mul_comm,
    map_mul, mul_apply_eq_comp, polyEndHom_map_algebraMap]

private lemma embed_eval_ofMvTwoConformal {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [Module K[X] M₁] [IsScalarTower K K[X] M₁]
    [Module.Finite K[X] M₁] [AddCommGroup M₂] [Module K M₂] [Module K[X] M₂]
    [IsScalarTower K K[X] M₂] (H : M₁ →ₗ[K] (MvPolynomial (Fin 2) K ⊗[K] M₂))
    (hH : ∀ u, H ((Polynomial.X : K[X]) • u) =
      polyEndHom K M₂ (Fin 2) (MvPolynomial.C Polynomial.X + MvPolynomial.X 1) (H u)) (b : M₁) :
    evalMapAt K M₂ (Fin 3) (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)
        (chomEvalAt K M₂ b)
        (embedTwoToThree K (evalOnePolyAt K (ConformalLinearMap K M₁ M₂) (Fin 2)
          (MvPolynomial.X 0) (ofMvTwoConformal K M₂ H hH))) =
      polySubst K M₂ (fun i : Fin 2 ↦
        if i = 0 then MvPolynomial.X 0
        else MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) (H b) := by
  rw [embedTwoToThree, polySubst_evalOnePolyAt, polySubstAlg_X, Fin.castSucc_zero,
    evalMapAt_ofMvTwoConformal K M₂ H hH _ (MvPolynomial.X 0) (by simp) b]

private lemma ofMvTwoConformal_eq_linearComb {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [Module K[X] M₁] [IsScalarTower K K[X] M₁]
    [Module.Finite K[X] M₁] [AddCommGroup M₂] [Module K M₂] [Module K[X] M₂]
    [IsScalarTower K K[X] M₂] (G G₁ G₂ : M₁ →ₗ[K] (MvPolynomial (Fin 2) K ⊗[K] M₂))
    (hG : ∀ b, G ((Polynomial.X : K[X]) • b) =
      polyEndHom K M₂ (Fin 2) (MvPolynomial.C Polynomial.X + MvPolynomial.X 1) (G b))
    (h₁ : ∀ b, G₁ ((Polynomial.X : K[X]) • b) =
      polyEndHom K M₂ (Fin 2) (MvPolynomial.C Polynomial.X + MvPolynomial.X 1) (G₁ b))
    (h₂ : ∀ b, G₂ ((Polynomial.X : K[X]) • b) =
      polyEndHom K M₂ (Fin 2) (MvPolynomial.C Polynomial.X + MvPolynomial.X 1) (G₂ b))
    (c₁ c₂ : K) (hcomb : ∀ b, G b = c₁ • G₁ b + c₂ • G₂ b) :
    ofMvTwoConformal K M₂ G hG =
      c₁ • ofMvTwoConformal K M₂ G₁ h₁ + c₂ • ofMvTwoConformal K M₂ G₂ h₂ := by
  apply evalOnePolyAt_X_injective K (ConformalLinearMap K M₁ M₂) (Fin 2) 0
  refine eq_of_evalMapAt_chomEvalAt_add_three_eq K M₂ _ _ fun b ↦ ?_
  simp only [map_add, map_smul, embed_eval_ofMvTwoConformal, hcomb b]

private def ofMvTwoConformalAction_toKLinear {A N M₁ M₂ : Type*}
    [AddCommGroup A] [Module K A] [AddCommGroup N] [Module K N]
    [AddCommGroup M₁] [Module K M₁] [Module K[X] M₁] [IsScalarTower K K[X] M₁]
    [Module.Finite K[X] M₁] [AddCommGroup M₂] [Module K M₂] [Module K[X] M₂]
    [IsScalarTower K K[X] M₂] (G : A → N → M₁ →ₗ[K] (MvPolynomial (Fin 2) K ⊗[K] M₂))
    (hGb : ∀ a n b, G a n ((Polynomial.X : K[X]) • b) =
      polyEndHom K M₂ (Fin 2) (MvPolynomial.C Polynomial.X + MvPolynomial.X 1) (G a n b))
    (hGn_add : ∀ a n₁ n₂ b, G a (n₁ + n₂) b = G a n₁ b + G a n₂ b)
    (hGn_smul : ∀ a (r : K) n b, G a (r • n) b = r • G a n b)
    (hGa_add : ∀ a₁ a₂ n b, G (a₁ + a₂) n b = G a₁ n b + G a₂ n b)
    (hGa_smul : ∀ (r : K) a n b, G (r • a) n b = r • G a n b) :
    A →ₗ[K] (N →ₗ[K] PolynomialModule K (ConformalLinearMap K M₁ M₂)) where
  toFun a :=
    { toFun := fun n ↦ ofMvTwoConformal K M₂ (G a n) (hGb a n)
      map_add' := fun n₁ n₂ ↦ by
        simpa only [one_smul] using ofMvTwoConformal_eq_linearComb K
          (G a (n₁ + n₂)) (G a n₁) (G a n₂) (hGb a (n₁ + n₂)) (hGb a n₁) (hGb a n₂)
          1 1 (fun b ↦ by simp [hGn_add])
      map_smul' := fun r n ↦ by
        simpa only [RingHom.id_apply, zero_smul, add_zero] using ofMvTwoConformal_eq_linearComb K
          (G a (r • n)) (G a n) (G a n) (hGb a (r • n)) (hGb a n) (hGb a n)
          r 0 (fun b ↦ by simp [hGn_smul]) }
  map_add' a₁ a₂ := LinearMap.ext fun n ↦ by
    simpa only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, one_smul] using
      ofMvTwoConformal_eq_linearComb K (G (a₁ + a₂) n) (G a₁ n) (G a₂ n) (hGb (a₁ + a₂) n)
        (hGb a₁ n) (hGb a₂ n) 1 1 (fun b ↦ by simp [hGa_add])
  map_smul' r a := LinearMap.ext fun n ↦ by
    simpa only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      zero_smul, add_zero] using ofMvTwoConformal_eq_linearComb K (G (r • a) n) (G a n)
        (G a n) (hGb (r • a) n) (hGb a n) (hGb a n) r 0 (fun b ↦ by simp [hGa_smul])

private lemma evalMapAt_chomEvalAt_polyEndHom_X {σ : Type*} {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [Module K[X] M₁] [IsScalarTower K K[X] M₁]
    [AddCommGroup M₂] [Module K M₂] [Module K[X] M₂] [IsScalarTower K K[X] M₂]
    (p : MvPolynomial σ K[X]) (s : σ) (b : M₁)
    (V : MvPolynomial σ K ⊗[K] ConformalLinearMap K M₁ M₂) :
    evalMapAt K M₂ σ p (chomEvalAt K M₂ b)
        (polyEndHom K (ConformalLinearMap K M₁ M₂) σ (MvPolynomial.X s) V) =
      polyEndHom K M₂ σ (MvPolynomial.X s)
        (evalMapAt K M₂ σ p (chomEvalAt K M₂ b) V) := by
  induction V using TensorProduct.inductionOn with
  | tmul q g =>
    simp only [polyEndHom_X_tmul, evalMapAt_tmul, ← polyEndHom_map_algebraMap K M₂ σ,
      map_mul, MvPolynomial.map_X, mul_apply_eq_comp]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Construct a $K[\partial]$-linear conformal action
`A →ₗ[K[X]] ConformalLinearMap K N (ConformalLinearMap K M₁ M₂)` from a two-variable conformal
polynomial specification `G`. -/
def ofMvTwoConformalAction {A N M₁ M₂ : Type*}
    [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
    [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
    [AddCommGroup M₁] [Module K M₁] [Module K[X] M₁] [IsScalarTower K K[X] M₁]
    [Module.Finite K[X] M₁] [AddCommGroup M₂] [Module K M₂] [Module K[X] M₂]
    [IsScalarTower K K[X] M₂] (G : A → N → M₁ →ₗ[K] (MvPolynomial (Fin 2) K ⊗[K] M₂))
    (hGb : ∀ a n b, G a n ((Polynomial.X : K[X]) • b) =
      polyEndHom K M₂ (Fin 2) (MvPolynomial.C Polynomial.X + MvPolynomial.X 1) (G a n b))
    (hGn_add : ∀ a n₁ n₂ b, G a (n₁ + n₂) b = G a n₁ b + G a n₂ b)
    (hGn_smul : ∀ a (r : K) n b, G a (r • n) b = r • G a n b)
    (hGn_X : ∀ a n b, G a ((Polynomial.X : K[X]) • n) b =
      polyEndHom K M₂ (Fin 2) (MvPolynomial.X 0 - MvPolynomial.X 1) (G a n b))
    (hGa_add : ∀ a₁ a₂ n b, G (a₁ + a₂) n b = G a₁ n b + G a₂ n b)
    (hGa_smul : ∀ (r : K) a n b, G (r • a) n b = r • G a n b)
    (hGa_X : ∀ a n b, G ((Polynomial.X : K[X]) • a) n b =
      polyEndHom K M₂ (Fin 2) (-MvPolynomial.X 0) (G a n b)) :
    A →ₗ[K[X]] ConformalLinearMap K N (ConformalLinearMap K M₁ M₂) :=
  partialLinearOfX
    { toFun := fun a ↦
        { toLinearMap :=
            ofMvTwoConformalAction_toKLinear K G hGb hGn_add hGn_smul hGa_add hGa_smul a
          map_partial' := fun n ↦ by
            apply evalOnePolyAt_X_injective K (ConformalLinearMap K M₁ M₂) (Fin 2) 0
            refine eq_of_evalMapAt_chomEvalAt_add_three_eq K M₂ _ _ fun b ↦ ?_
            dsimp only [ofMvTwoConformalAction_toKLinear, LinearMap.coe_mk, AddHom.coe_mk]
            rw [evalOnePolyAt_shiftMul, embedTwoToThree, polySubst_polyEndHom, map_add,
              polySubstAlg_C, polySubstAlg_X, map_add, LinearMap.add_apply, map_add,
              evalMapAt_C_X_of_anticonformal K M₂ (Fin 3)
                (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)
                (chomEvalAt K M₂ b) (fun g ↦ g.partial_smul_apply b),
              evalMapAt_chomEvalAt_polyEndHom_X, ← embedTwoToThree, embed_eval_ofMvTwoConformal,
              embed_eval_ofMvTwoConformal, hGn_X a n b, polySubst_polyEndHom,
              ← LinearMap.add_apply, ← map_add]
            congr 1
            simp only [map_sub, polySubstAlg_X, Fin.isValue, ↓reduceIte, one_ne_zero,
              Fin.castSucc_zero]
            rw [← map_sub]
            congr 1
            ring }
      map_add' := fun a₁ a₂ ↦ ConformalLinearMap.ext fun n ↦ DFunLike.congr_fun
        ((ofMvTwoConformalAction_toKLinear K G hGb hGn_add hGn_smul hGa_add hGa_smul).map_add
          a₁ a₂) n
      map_smul' := fun r a ↦ ConformalLinearMap.ext fun n ↦ DFunLike.congr_fun
        ((ofMvTwoConformalAction_toKLinear K G hGb hGn_add hGn_smul hGa_add hGa_smul).map_smul
          r a) n }
    (fun a ↦ ConformalLinearMap.ext fun n ↦ by
      simp only [ConformalLinearMap.partial_smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
        ConformalLinearMap.coe_mk]
      apply evalOnePolyAt_X_injective K (ConformalLinearMap K M₁ M₂) (Fin 2) 0
      refine eq_of_evalMapAt_chomEvalAt_add_three_eq K M₂ _ _ fun b ↦ ?_
      dsimp only [ofMvTwoConformalAction_toKLinear, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_neg, evalOnePolyAt_X_smul, map_neg, map_neg, embedTwoToThree, polySubst_polyEndHom,
        polySubstAlg_X, evalMapAt_chomEvalAt_polyEndHom_X, ← embedTwoToThree,
        embed_eval_ofMvTwoConformal, embed_eval_ofMvTwoConformal, hGa_X a n b,
        polySubst_polyEndHom]
      simp only [map_neg, polySubstAlg_X, Fin.isValue, ↓reduceIte, Fin.castSucc_zero,
        LinearMap.neg_apply])

/-- Evaluation formula for `ofMvTwoConformalAction` composed with `chomEvalAt`. -/
lemma evalMapAt_ofMvTwoConformalAction {A N M₁ M₂ : Type*}
    [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
    [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
    [AddCommGroup M₁] [Module K M₁] [Module K[X] M₁] [IsScalarTower K K[X] M₁]
    [Module.Finite K[X] M₁] [AddCommGroup M₂] [Module K M₂] [Module K[X] M₂]
    [IsScalarTower K K[X] M₂] (G : A → N → M₁ →ₗ[K] (MvPolynomial (Fin 2) K ⊗[K] M₂))
    (hGb : ∀ a n b, G a n ((Polynomial.X : K[X]) • b) =
      polyEndHom K M₂ (Fin 2) (MvPolynomial.C Polynomial.X + MvPolynomial.X 1) (G a n b))
    (hGn_add : ∀ a n₁ n₂ b, G a (n₁ + n₂) b = G a n₁ b + G a n₂ b)
    (hGn_smul : ∀ a (r : K) n b, G a (r • n) b = r • G a n b)
    (hGn_X : ∀ a n b, G a ((Polynomial.X : K[X]) • n) b =
      polyEndHom K M₂ (Fin 2) (MvPolynomial.X 0 - MvPolynomial.X 1) (G a n b))
    (hGa_add : ∀ a₁ a₂ n b, G (a₁ + a₂) n b = G a₁ n b + G a₂ n b)
    (hGa_smul : ∀ (r : K) a n b, G (r • a) n b = r • G a n b)
    (hGa_X : ∀ a n b, G ((Polynomial.X : K[X]) • a) n b =
      polyEndHom K M₂ (Fin 2) (-MvPolynomial.X 0) (G a n b))
    {σ : Type*} (p q : MvPolynomial σ K[X]) (hq : substPartial K (-p) q = q)
    (a : A) (n : N) (b : M₁) :
    evalMapAt K M₂ σ p (chomEvalAt K M₂ b)
        (evalOnePolyAt K (ConformalLinearMap K M₁ M₂) σ q
          (ofMvTwoConformalAction K G hGb hGn_add hGn_smul hGn_X hGa_add hGa_smul hGa_X a n)) =
      polySubst K M₂ (fun i : Fin 2 ↦ if i = 0 then q else p) (G a n b) :=
  evalMapAt_ofMvTwoConformal K M₂ (G a n) (hGb a n) p q hq b

end ChomInjection

end Papers.arxiv_2210_00466
