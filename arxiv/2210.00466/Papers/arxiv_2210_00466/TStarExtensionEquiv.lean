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

public import Papers.arxiv_2210_00466.TStarExtension

/-!
# Equivalence and Isometric Equivalence of $T^*$-Extensions

This module completes Section 6 of Zhao and Hou (*The cohomology of left-symmetric conformal
algebra and its applications*, `arXiv:2210.00466`), under standard Lean axioms:

- **Equivalence and isometric equivalence of $T^*$-extensions** (Theorem 6.6 (`main.tex:745-753`)):
  `AreEquivalentTStarExtensions`, `AreIsometricallyEquivalentTStarExtensions`,
  `symmPairingOfMap`, `inducedConformalBilin`, `IsLeftSymmModuleOneCocycle`, `IsModuleOneCocycle`,
  `coadjointLeftMap_coboundary_eq_zero_iff_oneCocycle`,
  `symmPairingOfMap_isInvariant_of_coboundary`,
  `inducedConformalBilin_isInvariant_of_coboundary`, `tStarExtension_equiv_iff`, and
  `tStarExtension_isometricallyEquiv_iff`.

## Main declarations

- `Papers.arxiv_2210_00466.AreEquivalentTStarExtensions`,
  `Papers.arxiv_2210_00466.AreIsometricallyEquivalentTStarExtensions`
- `Papers.arxiv_2210_00466.inducedConformalBilin`,
  `Papers.arxiv_2210_00466.tStarExtension_equiv_iff`,
  `Papers.arxiv_2210_00466.tStarExtension_isometricallyEquiv_iff`
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section EquivalenceTheorem66

variable (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
  [Module K[X] A] [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A]

/-- Two $T^*$-extensions $T^*_{\omega^1} A$ and $T^*_{\omega^2} A$ are equivalent if there exists
a left-symmetric conformal algebra isomorphism $\Phi : T^*_{\omega^1} A \to T^*_{\omega^2} A$
restricting to the identity on the ideal $A^{*c}$ and inducing the identity on the quotient
$(T^*_{\omega^1} A)/A^{*c} \cong A \cong (T^*_{\omega^2} A)/A^{*c}$ (`main.tex:742`). -/
@[expose] def AreEquivalentTStarExtensions [Module.Finite K[X] A]
    (ω₁ ω₂ : LeftSymmTwoCochain K A (ConformalDual K A))
    (hω₁ : IsModuleTwoCocycle (coadjointLeftMod K A) ω₁)
    (hω₂ : IsModuleTwoCocycle (coadjointLeftMod K A) ω₂) : Prop :=
  ∃ Φ : LeftSymmetricConformalEquiv K
      (TStarExtension K A ω₁ hω₁) (TStarExtension K A ω₂ hω₂),
    (∀ f : ConformalDual K A, Φ ⟨(0, f)⟩ = ⟨(0, f)⟩) ∧
    (∀ a : A, (Φ ⟨(a, 0)⟩).val.1 = a)

/-- Two $T^*$-extensions $T^*_{\omega^1} A$ and $T^*_{\omega^2} A$ are isometrically equivalent
if they are equivalent via a left-symmetric conformal algebra isomorphism $\Phi$ that also
preserves `tStarExtensionCanonicalForm` (`main.tex:743`). -/
@[expose] def AreIsometricallyEquivalentTStarExtensions [Module.Finite K[X] A]
    (ω₁ ω₂ : LeftSymmTwoCochain K A (ConformalDual K A))
    (hω₁ : IsModuleTwoCocycle (coadjointLeftMod K A) ω₁)
    (hω₂ : IsModuleTwoCocycle (coadjointLeftMod K A) ω₂) : Prop :=
  ∃ Φ : LeftSymmetricConformalEquiv K
      (TStarExtension K A ω₁ hω₁) (TStarExtension K A ω₂ hω₂),
    (∀ f : ConformalDual K A, Φ ⟨(0, f)⟩ = ⟨(0, f)⟩) ∧
    (∀ a : A, (Φ ⟨(a, 0)⟩).val.1 = a) ∧
    (∀ x y : TStarExtension K A ω₁ hω₁,
      tStarExtensionCanonicalForm K A ω₂ hω₂ (Φ x) (Φ y) =
        tStarExtensionCanonicalForm K A ω₁ hω₁ x y)

/-- Symmetrized conformal pairing $\tilde{\beta}_\lambda(a, b) = \theta(a)_\lambda b +
\theta(b)_{-\lambda} a$ associated to $\theta \in C^1(A, A^{*c})$. -/
@[expose] def symmPairingOfMap (θ : A →ₗ[K[X]] ConformalDual K A) : ConformalBilinearForm K A where
  toBilin :=
    { toFun := fun a ↦
        { toFun := fun b ↦
            trivPolyEquiv K (θ a b) + (trivPolyEquiv K (θ b a)).comp (-Polynomial.X)
          map_add' := fun _ _ ↦ by
            simp only [ConformalLinearMap.map_add, ConformalLinearMap.add_apply, map_add,
              Polynomial.add_comp]; abel
          map_smul' := fun r b ↦ by
            simp only [RingHom.id_apply, ConformalLinearMap.map_smul, trivPolyEquiv_smul]
            rw [θ.map_smul_of_tower r b, ConformalLinearMap.smul_apply, trivPolyEquiv_smul,
              poly_smul_comp, smul_add] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, ConformalLinearMap.add_apply,
          ConformalLinearMap.map_add, Polynomial.add_comp, LinearMap.add_apply]; abel
      map_smul' := fun r a ↦ LinearMap.ext fun b ↦ by
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
        rw [θ.map_smul_of_tower r a, ConformalLinearMap.smul_apply, trivPolyEquiv_smul,
          ConformalLinearMap.map_smul, trivPolyEquiv_smul, poly_smul_comp, smul_add] }
  map_partial_left' a b := by
    change trivPolyEquiv K ((θ ((Polynomial.X : K[X]) • a)) b) +
        (trivPolyEquiv K ((θ b) ((Polynomial.X : K[X]) • a))).comp (-Polynomial.X) =
      -((Polynomial.X : K[X]) •
        (trivPolyEquiv K (θ a b) + (trivPolyEquiv K (θ b a)).comp (-Polynomial.X)))
    rw [θ.map_smul, ConformalLinearMap.partial_smul_apply, map_neg, LinearEquiv.map_smul,
      smul_eq_mul, conformalDual_map_poly_smul, LinearEquiv.map_smul, smul_eq_mul,
      Polynomial.mul_comp, Polynomial.X_comp, smul_eq_mul, neg_mul]
    ring
  map_partial_right' a b := by
    change trivPolyEquiv K ((θ a) ((Polynomial.X : K[X]) • b)) +
        (trivPolyEquiv K ((θ ((Polynomial.X : K[X]) • b)) a)).comp (-Polynomial.X) =
      (Polynomial.X : K[X]) •
        (trivPolyEquiv K (θ a b) + (trivPolyEquiv K (θ b a)).comp (-Polynomial.X))
    rw [conformalDual_map_poly_smul, LinearEquiv.map_smul, smul_eq_mul, θ.map_smul,
      ConformalLinearMap.partial_smul_apply, map_neg, LinearEquiv.map_smul, smul_eq_mul,
      Polynomial.neg_comp, Polynomial.mul_comp, Polynomial.X_comp, smul_eq_mul]
    ring

omit [LeftSymmetricConformalAlgebra K A] in
@[simp]
theorem symmPairingOfMap_apply (θ : A →ₗ[K[X]] ConformalDual K A) (a b : A) :
    symmPairingOfMap K A θ a b =
      trivPolyEquiv K (θ a b) + (trivPolyEquiv K (θ b a)).comp (-Polynomial.X) := rfl

omit [LeftSymmetricConformalAlgebra K A] in
theorem symmPairingOfMap_isSymmetric (θ : A →ₗ[K[X]] ConformalDual K A) :
    (symmPairingOfMap K A θ).IsSymmetric := by
  intro a b
  simp only [symmPairingOfMap_apply, Polynomial.add_comp, Polynomial.comp_neg_X_comp_neg_X]
  abel

/-- The symmetric conformal bilinear form $\beta_\lambda(a, b) =
\frac{1}{2}(\theta(a)_\lambda b + \theta(b)_{-\lambda} a)$ induced by
$\theta \in C^1(A, A^{*c})$ (Theorem 6.6(i), `main.tex:750`). -/
@[expose] def inducedConformalBilin [Invertible (2 : K)] (θ : A →ₗ[K[X]] ConformalDual K A) :
    ConformalBilinearForm K A :=
  (⅟(2 : K)) • symmPairingOfMap K A θ

omit [LeftSymmetricConformalAlgebra K A] in
@[simp]
theorem inducedConformalBilin_apply [Invertible (2 : K)]
    (θ : A →ₗ[K[X]] ConformalDual K A) (a b : A) :
    inducedConformalBilin K A θ a b =
      (⅟(2 : K)) • (trivPolyEquiv K (θ a b) + (trivPolyEquiv K (θ b a)).comp (-Polynomial.X)) := rfl

omit [LeftSymmetricConformalAlgebra K A] in
theorem inducedConformalBilin_isSymmetric [Invertible (2 : K)]
    (θ : A →ₗ[K[X]] ConformalDual K A) :
    (inducedConformalBilin K A θ).IsSymmetric := by
  intro a b
  simp only [inducedConformalBilin_apply, poly_smul_comp]
  congr 1; exact symmPairingOfMap_isSymmetric K A θ a b

variable {K A}

/-- Condition for a $K[\partial]$-linear map $\theta : A \to_{K[\partial]} M$ to be a
$1$-cocycle of $A$ with coefficients in a conformal $A$-module $M$ (Theorem 6.6(i)). -/
def IsLeftSymmModuleOneCocycle {M : Type*} [AddCommGroup M] [Module K M]
    [Module K[X] M] [IsScalarTower K K[X] M] [LeftSymmetricConformalModule K A M]
    (θ : A →ₗ[K[X]] M) : Prop :=
  ∀ a b : A,
    LeftSymmetricConformalModule.lsmul a (θ b) +
      LeftSymmetricConformalModule.rsmul (θ a) b -
      PolynomialModule.map K (θ.restrictScalars K)
        (LeftSymmetricConformalAlgebra.lprod a b) = 0

/-- Explicit-module shorthand for `IsLeftSymmModuleOneCocycle`. -/
abbrev IsModuleOneCocycle {M : Type*} [AddCommGroup M] [Module K M]
    [Module K[X] M] [IsScalarTower K K[X] M]
    (inst : LeftSymmetricConformalModule K A M) (θ : A →ₗ[K[X]] M) : Prop :=
  @IsLeftSymmModuleOneCocycle K A _ _ _ _ _ _ M _ _ _ _ inst θ

theorem isLeftSymmModuleOneCocycle_iff {M : Type*} [AddCommGroup M] [Module K M]
    [Module K[X] M] [IsScalarTower K K[X] M] [LeftSymmetricConformalModule K A M]
    (θ : A →ₗ[K[X]] M) :
    IsLeftSymmModuleOneCocycle θ ↔
      ∀ a b : A,
        LeftSymmetricConformalModule.lsmul a (θ b) +
          LeftSymmetricConformalModule.rsmul (θ a) b -
          PolynomialModule.map K (θ.restrictScalars K)
            (LeftSymmetricConformalAlgebra.lprod a b) = 0 :=
  Iff.rfl

/-- For $\omega^1_\lambda(a, b) - \omega^2_\lambda(a, b) = L^*_A(a)_\lambda \theta(b) -
\theta(a_\lambda b)$, we have $\omega^1 = \omega^2$ if and only if $\theta$ is a $1$-cocycle
with coefficients in $A^{*c}_L = (A^{*c}, L^*_A, 0)$ (Theorem 6.6(i)). -/
theorem coadjointLeftMap_coboundary_eq_zero_iff_oneCocycle [Module.Finite K[X] A]
    (ω₁ ω₂ : LeftSymmTwoCochain K A (ConformalDual K A))
    (θ : A →ₗ[K[X]] ConformalDual K A)
    (hθ : ∀ a b : A,
      ω₁ a b - ω₂ a b =
        coadjointLeftMap K A a (θ b) -
          PolynomialModule.map K (θ.restrictScalars K)
            (LeftSymmetricConformalAlgebra.lprod a b)) :
    ω₁ = ω₂ ↔ IsModuleOneCocycle (coadjointLeftMod K A) θ := by
  constructor
  · intro hω a b
    have h0 : coadjointLeftMap K A a (θ b) -
        PolynomialModule.map K (θ.restrictScalars K)
          (LeftSymmetricConformalAlgebra.lprod a b) = 0 := by rw [← hθ a b, hω, sub_self]
    rw [LeftSymmetricConformalModule.ofMaps_lsmul, LeftSymmetricConformalModule.ofMaps_rsmul]
    simp only [lsmulOfMaps_apply, rsmulOfMaps_apply, LinearMap.zero_apply,
      ConformalLinearMap.zero_apply, map_zero, add_zero]
    exact h0
  · intro hcoc
    refine LeftSymmTwoCochain.ext fun a b ↦ sub_eq_zero.mp ?_
    rw [hθ a b]
    have h0 := hcoc a b
    rw [LeftSymmetricConformalModule.ofMaps_lsmul,
      LeftSymmetricConformalModule.ofMaps_rsmul] at h0
    simp only [lsmulOfMaps_apply, rsmulOfMaps_apply, LinearMap.zero_apply,
      ConformalLinearMap.zero_apply, map_zero, add_zero] at h0
    exact h0

/-- When $\omega^1, \omega^2$ are invariant $2$-cocycles and
$\omega^1_\lambda(a, b) - \omega^2_\lambda(a, b) = L^*_A(a)_\lambda \theta(b) -
\theta(a_\lambda b)$, the symmetrized conformal bilinear form `symmPairingOfMap K A θ` is
invariant (Theorem 6.6(i), `main.tex:768-782`). -/
theorem symmPairingOfMap_isInvariant_of_coboundary [Module.Finite K[X] A]
    (ω₁ ω₂ : LeftSymmTwoCochain K A (ConformalDual K A))
    (hinv₁ : IsInvariantTwoCochain ω₁) (hinv₂ : IsInvariantTwoCochain ω₂)
    (θ : A →ₗ[K[X]] ConformalDual K A)
    (hθ : ∀ a b : A,
      ω₁ a b - ω₂ a b =
        coadjointLeftMap K A a (θ b) -
          PolynomialModule.map K (θ.restrictScalars K)
            (LeftSymmetricConformalAlgebra.lprod a b)) :
    (symmPairingOfMap K A θ).IsInvariant := by
  intro a b c
  let lp := LeftSymmetricConformalAlgebra.lprod (K := K) (A := A)
  let x0 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 2) K[X] := MvPolynomial.X 1
  let dX : MvPolynomial (Fin 2) K[X] := MvPolynomial.C Polynomial.X
  let idT : TrivialPartial K →ₗ[K[X]] TrivialPartial K := LinearMap.id
  have hβpoly : ∀ u v : A,
      (symmPairingOfMap K A θ).toPolyBilin u v =
        θ u v + substNegShift K (TrivialPartial K) (θ v u) := fun u v ↦ by
    simp only [ConformalBilinearForm.toPolyBilin_apply, symmPairingOfMap_apply, map_add,
      LinearEquiv.symm_apply_apply, trivPolyEquiv_symm_comp_neg_X]
  have hev_out : ∀ (p q : MvPolynomial (Fin 2) K[X]) (u v w : A),
      evalMapAt K (TrivialPartial K) (Fin 2) p ((symmPairingOfMap K A θ).toPolyBilin.flip w)
          (evalOnePolyAt K A (Fin 2) q (lp u v)) =
        evalMapAt K (TrivialPartial K) (Fin 2) p (chomEvalAt K (TrivialPartial K) w)
            (evalOnePolyAt K (ConformalDual K A) (Fin 2) q
              (PolynomialModule.map K (θ.restrictScalars K) (lp u v))) +
          evalMapAt K (TrivialPartial K) (Fin 2) (-dX - p) (θ w).toLinearMap
            (evalOnePolyAt K A (Fin 2) q (lp u v)) := by
    intro p q u v w
    have hfl : (symmPairingOfMap K A θ).toPolyBilin.flip w =
        (chomEvalAt K (TrivialPartial K) w).comp (θ.restrictScalars K) +
          (substNegShift K (TrivialPartial K)).comp (θ w).toLinearMap :=
      LinearMap.ext fun _ ↦ by
        simp [hβpoly, ConformalLinearMap.toLinearMap_apply]
    rw [hfl, evalMapAt_add_left, evalMapAt_substNegShift, ← evalOnePolyAt_map]
    congr 1
    have h1 := evalMapAt_lTensor K (θ.restrictScalars K) idT p
      ((chomEvalAt K (TrivialPartial K) w).comp (θ.restrictScalars K))
      (chomEvalAt K (TrivialPartial K) w) (fun _ ↦ by simp [idT, polyMod_map_id])
      (evalOnePolyAt K A (Fin 2) q (lp u v))
    simp only [idT, LinearMap.restrictScalars_id, LinearMap.lTensor_id, LinearMap.id_apply] at h1
    exact h1
  have hev_in : ∀ (p q : MvPolynomial (Fin 2) K[X]) (u v w : A),
      evalMapAt K (TrivialPartial K) (Fin 2) p ((symmPairingOfMap K A θ).toPolyBilin u)
          (evalOnePolyAt K A (Fin 2) q (lp v w)) =
        evalMapAt K (TrivialPartial K) (Fin 2) p (θ u).toLinearMap
            (evalOnePolyAt K A (Fin 2) q (lp v w)) +
          evalMapAt K (TrivialPartial K) (Fin 2) (-dX - p) (chomEvalAt K (TrivialPartial K) u)
            (evalOnePolyAt K (ConformalDual K A) (Fin 2) q
              (PolynomialModule.map K (θ.restrictScalars K) (lp v w))) := by
    intro p q u v w
    have hl : (symmPairingOfMap K A θ).toPolyBilin u =
        (θ u).toLinearMap +
          (substNegShift K (TrivialPartial K)).comp
            ((chomEvalAt K (TrivialPartial K) u).comp (θ.restrictScalars K)) :=
      LinearMap.ext fun _ ↦ by
        simp [hβpoly, ConformalLinearMap.toLinearMap_apply]
    rw [hl, evalMapAt_add_left, evalMapAt_substNegShift, ← evalOnePolyAt_map]
    congr 1
    have h1 := evalMapAt_lTensor K (θ.restrictScalars K) idT (-dX - p)
      ((chomEvalAt K (TrivialPartial K) u).comp (θ.restrictScalars K))
      (chomEvalAt K (TrivialPartial K) u) (fun _ ↦ by simp [idT, polyMod_map_id])
      (evalOnePolyAt K A (Fin 2) q (lp v w))
    simp only [idT, LinearMap.restrictScalars_id, LinearMap.lTensor_id, LinearMap.id_apply,
      dX] at h1
    exact h1
  have hcob_eval : ∀ (p q : MvPolynomial (Fin 2) K[X])
      (hq : ∀ ξ : MvPolynomial (Fin 2) K[X], substPartial K ξ q = q) (u v w : A),
      evalMapAt K (TrivialPartial K) (Fin 2) p (chomEvalAt K (TrivialPartial K) w)
          (evalOnePolyAt K (ConformalDual K A) (Fin 2) q
            (PolynomialModule.map K (θ.restrictScalars K) (lp u v))) +
        evalMapAt K (TrivialPartial K) (Fin 2) (p - q) (θ v).toLinearMap
          (evalOnePolyAt K A (Fin 2) q (lp u w)) =
      evalMapAt K (TrivialPartial K) (Fin 2) p (chomEvalAt K (TrivialPartial K) w)
          (evalOnePolyAt K (ConformalDual K A) (Fin 2) q (ω₂ u v)) -
        evalMapAt K (TrivialPartial K) (Fin 2) p (chomEvalAt K (TrivialPartial K) w)
          (evalOnePolyAt K (ConformalDual K A) (Fin 2) q (ω₁ u v)) := by
    intro p q hq u v w
    have h1 := congrArg (fun P ↦ evalMapAt K (TrivialPartial K) (Fin 2) p
      (chomEvalAt K (TrivialPartial K) w) (evalOnePolyAt K (ConformalDual K A) (Fin 2) q P))
      (hθ u v)
    simp only [map_sub, coadjointLeftMap_eval K A p q hq u (θ v) w] at h1
    apply sub_eq_zero.mp; rw [← sub_eq_zero.mpr h1]; abel
  have h1 := hcob_eval (x0 + x1) x0 (fun _ ↦ by simp [x0]) a b c
  have h2 := hcob_eval (-x0) x1 (fun _ ↦ by simp [x1]) b c a
  have h3 := hcob_eval (x0 + x1) x1 (fun _ ↦ by simp [x1]) b a c
  have h4 := hcob_eval (-x1) x0 (fun _ ↦ by simp [x0]) a c b
  rw [show x0 + x1 - x0 = x1 by dsimp only [x0, x1]; ring] at h1
  rw [show x0 + x1 - x1 = x0 by dsimp only [x0, x1]; ring] at h3
  rw [show -x1 - x0 = -x0 - x1 by dsimp only [x0, x1]; ring] at h4
  have hi1 := sub_eq_zero.mpr (hinv₁ a b c)
  have hi2 := sub_eq_zero.mpr (hinv₂ a b c)
  rw [hev_out, hev_in, hev_out, hev_in,
    evalMapAt_trivialPartial_neg_dX_sub_conf (x0 + x1) x0 (θ c).toLinearMap (θ c).map_partial,
    evalMapAt_trivialPartial_neg_dX_sub_conf (x0 + x1) x1 (θ c).toLinearMap (θ c).map_partial,
    evalMapAt_trivialPartial_neg_dX_sub_anti x0 x1 _ (fun g' ↦ g'.partial_smul_apply a),
    evalMapAt_trivialPartial_neg_dX_sub_anti x1 x0 _ (fun g' ↦ g'.partial_smul_apply b),
    show -(x0 + x1) = -x0 - x1 by dsimp only [x0, x1]; ring]
  have hcomb := congrArg₂ (· - ·) hi2 hi1
  rw [sub_zero] at hcomb
  apply sub_eq_zero.mp
  rw [eq_sub_of_add_eq h1, eq_sub_of_add_eq h2, eq_sub_of_add_eq h3, eq_sub_of_add_eq h4, ← hcomb]
  abel

section
variable (K A)

/-- Corollary of `symmPairingOfMap_isInvariant_of_coboundary` when `2` is invertible in $K$:
the induced bilinear form $\beta_\lambda(a, b) = \frac{1}{2}(\theta(a)_\lambda b +
\theta(b)_{-\lambda} a)$ is invariant (Theorem 6.6(i), `main.tex:750`). -/
theorem inducedConformalBilin_isInvariant_of_coboundary [Module.Finite K[X] A]
    [Invertible (2 : K)]
    (ω₁ ω₂ : LeftSymmTwoCochain K A (ConformalDual K A))
    (hinv₁ : IsInvariantTwoCochain ω₁) (hinv₂ : IsInvariantTwoCochain ω₂)
    (θ : A →ₗ[K[X]] ConformalDual K A)
    (hθ : ∀ a b : A,
      ω₁ a b - ω₂ a b =
        coadjointLeftMap K A a (θ b) -
          PolynomialModule.map K (θ.restrictScalars K)
            (LeftSymmetricConformalAlgebra.lprod a b)) :
    (inducedConformalBilin K A θ).IsInvariant := by
  intro a b c
  have h0 := sub_eq_zero.mpr
    (symmPairingOfMap_isInvariant_of_coboundary ω₁ ω₂ hinv₁ hinv₂ θ hθ a b c)
  have hfl : (inducedConformalBilin K A θ).toPolyBilin =
      (⅟(2 : K)) • (symmPairingOfMap K A θ).toPolyBilin :=
    LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
      simp [inducedConformalBilin, ConformalBilinearForm.toPolyBilin_apply,
        trivPolyEquiv_symm_smul]
  have hflip : ((⅟(2 : K)) • (symmPairingOfMap K A θ).toPolyBilin).flip c =
      (⅟(2 : K)) • (symmPairingOfMap K A θ).toPolyBilin.flip c := LinearMap.ext fun _ ↦ rfl
  simp only [hfl, hflip, LinearMap.smul_apply, evalMapAt_smul_left]
  apply sub_eq_zero.mp; rw [← smul_sub, ← smul_sub, ← smul_sub, h0, smul_zero]

end

private def tStarExtensionEquivOfMap [Module.Finite K[X] A]
    (ω₁ ω₂ : LeftSymmTwoCochain K A (ConformalDual K A))
    (hω₁ : IsModuleTwoCocycle (coadjointLeftMod K A) ω₁)
    (hω₂ : IsModuleTwoCocycle (coadjointLeftMod K A) ω₂)
    (θ : A →ₗ[K[X]] ConformalDual K A)
    (hθ : ∀ a b : A,
      ω₁ a b - ω₂ a b =
        coadjointLeftMap K A a (θ b) -
          PolynomialModule.map K (θ.restrictScalars K)
            (LeftSymmetricConformalAlgebra.lprod a b)) :
    LeftSymmetricConformalEquiv K
      (TStarExtension K A ω₁ hω₁) (TStarExtension K A ω₂ hω₂) :=
  let Φlin : (A × ConformalDual K A) →ₗ[K[X]] (A × ConformalDual K A) :=
    { toFun := fun x ↦ (x.1, θ x.1 + x.2)
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by
        simp only [Prod.mk_add_mk, map_add, Prod.mk.injEq, true_and]; abel
      map_smul' := fun _ ⟨_, _⟩ ↦ by simp [smul_add] }
  let e1 := TStarExtension.equiv ω₁ hω₁
  let e2 := TStarExtension.equiv ω₂ hω₂
  { toLinearEquiv :=
      e1.trans
        ({ toLinearMap := Φlin
           invFun := fun x ↦ (x.1, x.2 - θ x.1)
           left_inv := fun ⟨_, _⟩ ↦ by simp [Φlin]
           right_inv := fun ⟨_, _⟩ ↦ by simp [Φlin] } :
          (A × ConformalDual K A) ≃ₗ[K[X]] (A × ConformalDual K A)) |>.trans e2.symm
    map_lprod' := fun x y ↦ by
      let inlK := (LinearMap.inl K[X] A (ConformalDual K A)).restrictScalars K
      let inrK := (LinearMap.inr K[X] A (ConformalDual K A)).restrictScalars K
      let ΦK := (e2.symm.toLinearMap.comp (Φlin.comp e1.toLinearMap)).restrictScalars K
      let e1SymmK := e1.symm.toLinearMap.restrictScalars K
      let e2SymmK := e2.symm.toLinearMap.restrictScalars K
      have hcomp_inl : (Φlin.restrictScalars K).comp inlK =
          inlK + inrK.comp (θ.restrictScalars K) := LinearMap.ext fun _ ↦ by
        simp [Φlin, inlK, inrK]
      have hcomp_inr : (Φlin.restrictScalars K).comp inrK = inrK :=
        LinearMap.ext fun _ ↦ by simp [Φlin, inrK]
      have hΦcomp : ΦK.comp e1SymmK = e2SymmK.comp (Φlin.restrictScalars K) :=
        LinearMap.ext fun z ↦ rfl
      rw [instLeftSymmAlgTStarExtension_lprod K A ω₁ hω₁,
        instLeftSymmAlgTStarExtension_lprod K A ω₂ hω₂]
      change PolynomialModule.map K ΦK
          (PolynomialModule.map K e1SymmK (tStarExtensionLprod K A ω₁ x.val y.val)) =
        PolynomialModule.map K e2SymmK
          (tStarExtensionLprod K A ω₂ (x.val.1, θ x.val.1 + x.val.2)
            (y.val.1, θ y.val.1 + y.val.2))
      rw [← polyMod_map_comp, hΦcomp, polyMod_map_comp]
      congr 1
      rw [tStarExtensionLprod_apply, tStarExtensionLprod_apply, map_add, ← polyMod_map_comp,
        ← polyMod_map_comp, hcomp_inl, hcomp_inr, polyMod_map_add_lin, polyMod_map_comp, map_add,
        ConformalLinearMap.map_add, sub_eq_iff_eq_add.mp (hθ x.val.1 y.val.1)]
      simp only [map_add, map_sub, inlK, inrK]; abel }

private lemma tStarExtensionEquiv_exists_map [Module.Finite K[X] A]
    (ω₁ ω₂ : LeftSymmTwoCochain K A (ConformalDual K A))
    (hω₁ : IsModuleTwoCocycle (coadjointLeftMod K A) ω₁)
    (hω₂ : IsModuleTwoCocycle (coadjointLeftMod K A) ω₂)
    (Φ : LeftSymmetricConformalEquiv K
      (TStarExtension K A ω₁ hω₁) (TStarExtension K A ω₂ hω₂))
    (hideal : ∀ f : ConformalDual K A, Φ ⟨(0, f)⟩ = ⟨(0, f)⟩)
    (hquot : ∀ a : A, (Φ ⟨(a, 0)⟩).val.1 = a) :
    ∃ θ : A →ₗ[K[X]] ConformalDual K A,
      (∀ x : TStarExtension K A ω₁ hω₁, Φ x = ⟨(x.val.1, θ x.val.1 + x.val.2)⟩) ∧
      (∀ a b : A,
        ω₁ a b - ω₂ a b =
          coadjointLeftMap K A a (θ b) -
            PolynomialModule.map K (θ.restrictScalars K)
              (LeftSymmetricConformalAlgebra.lprod a b)) := by
  let e1 := TStarExtension.equiv ω₁ hω₁
  let e2 := TStarExtension.equiv ω₂ hω₂
  let sndK := (LinearMap.snd K[X] A (ConformalDual K A)).restrictScalars K
  let sndK2 := sndK.comp (e2.toLinearMap.restrictScalars K)
  let ΦK := Φ.toLinearEquiv.toLinearMap.restrictScalars K
  let e1SymmK := e1.symm.toLinearMap.restrictScalars K
  let e2SymmK := e2.symm.toLinearMap.restrictScalars K
  let θ : A →ₗ[K[X]] ConformalDual K A :=
    (LinearMap.snd K[X] A (ConformalDual K A)).comp
      (e2.toLinearMap.comp
        (Φ.toLinearEquiv.toLinearMap.comp
          (e1.symm.toLinearMap.comp (LinearMap.inl K[X] A (ConformalDual K A)))))
  have hΦ : ∀ x : TStarExtension K A ω₁ hω₁, Φ x = ⟨(x.val.1, θ x.val.1 + x.val.2)⟩ := by
    rintro ⟨⟨a, f⟩⟩
    have h1 : Φ ⟨(a, 0)⟩ = ⟨(a, θ a)⟩ := by ext <;> [exact hquot a; rfl]
    have hadd : Φ (⟨(a, 0)⟩ + ⟨(0, f)⟩) = Φ ⟨(a, 0)⟩ + Φ ⟨(0, f)⟩ :=
      Φ.toLinearEquiv.map_add ⟨(a, 0)⟩ ⟨(0, f)⟩
    have hsplit : (⟨(a, f)⟩ : TStarExtension K A ω₁ hω₁) = ⟨(a, 0)⟩ + ⟨(0, f)⟩ := by
      ext <;> simp
    rw [hsplit, hadd, h1, hideal f]
    ext <;> simp
  refine ⟨θ, hΦ, fun a b ↦ ?_⟩
  have hm := congrArg (PolynomialModule.map K sndK2) (Φ.map_lprod' ⟨(a, 0)⟩ ⟨(b, 0)⟩)
  rw [instLeftSymmAlgTStarExtension_lprod K A ω₁ hω₁,
    instLeftSymmAlgTStarExtension_lprod K A ω₂ hω₂] at hm
  have hcomp_inl :
      sndK2.comp (ΦK.comp (e1SymmK.comp
        ((LinearMap.inl K[X] A (ConformalDual K A)).restrictScalars K))) =
      θ.restrictScalars K :=
    LinearMap.ext fun u ↦ by
      change (Φ ⟨(u, 0)⟩).val.2 = θ u; rw [hΦ ⟨(u, 0)⟩]; simp
  have hcomp_inr :
      sndK2.comp (ΦK.comp (e1SymmK.comp
        ((LinearMap.inr K[X] A (ConformalDual K A)).restrictScalars K))) =
      LinearMap.id :=
    LinearMap.ext fun g ↦ by
      change (Φ ⟨(0, g)⟩).val.2 = g; rw [hΦ ⟨(0, g)⟩]; simp
  have hsnd2 : sndK2.comp e2SymmK = sndK := LinearMap.ext fun _ ↦ rfl
  change PolynomialModule.map K sndK2
      (PolynomialModule.map K ΦK
        (PolynomialModule.map K e1SymmK (tStarExtensionLprod K A ω₁ (a, 0) (b, 0)))) =
    PolynomialModule.map K sndK2
      (PolynomialModule.map K e2SymmK
        (tStarExtensionLprod K A ω₂ (Φ ⟨(a, 0)⟩).val (Φ ⟨(b, 0)⟩).val)) at hm
  rw [hΦ ⟨(a, 0)⟩, hΦ ⟨(b, 0)⟩, ← polyMod_map_comp, ← polyMod_map_comp, ← polyMod_map_comp,
    hsnd2] at hm
  rw [tStarExtensionLprod_apply, tStarExtensionLprod_apply] at hm
  simp only [ConformalLinearMap.map_zero, add_zero, map_add,
    ← polyMod_map_comp, LinearMap.comp_assoc] at hm
  rw [hcomp_inl, hcomp_inr] at hm
  dsimp only [sndK] at hm
  simp only [prod_snd_inl, prod_snd_inr, polyMod_map_zero_lin, polyMod_map_id, zero_add] at hm
  rw [sub_eq_sub_iff_add_eq_add, add_comm ((ω₁ a) b), hm, add_comm]

/-- Theorem 6.6(i) (`main.tex:745-753`): two $T^*$-extensions $T^*_{\omega^1} A$ and
$T^*_{\omega^2} A$ are equivalent if and only if there exists $\theta \in C^1(A, A^{*c})$ such
that $\omega^1_\lambda(a, b) - \omega^2_\lambda(a, b) = L^*_A(a)_\lambda \theta(b) -
\theta(a_\lambda b)$ for all $a, b \in A$. -/
theorem tStarExtension_equiv_iff [Module.Finite K[X] A]
    (ω₁ ω₂ : LeftSymmTwoCochain K A (ConformalDual K A))
    (hω₁ : IsModuleTwoCocycle (coadjointLeftMod K A) ω₁)
    (hω₂ : IsModuleTwoCocycle (coadjointLeftMod K A) ω₂) :
    AreEquivalentTStarExtensions K A ω₁ ω₂ hω₁ hω₂ ↔
      ∃ θ : A →ₗ[K[X]] ConformalDual K A, ∀ a b : A,
        ω₁ a b - ω₂ a b =
          coadjointLeftMap K A a (θ b) -
            PolynomialModule.map K (θ.restrictScalars K)
              (LeftSymmetricConformalAlgebra.lprod a b) := by
  constructor
  · rintro ⟨Φ, hideal, hquot⟩
    rcases tStarExtensionEquiv_exists_map ω₁ ω₂ hω₁ hω₂ Φ hideal hquot with ⟨θ, _, hθ⟩
    exact ⟨θ, hθ⟩
  · rintro ⟨θ, hθ⟩
    refine ⟨tStarExtensionEquivOfMap ω₁ ω₂ hω₁ hω₂ θ hθ, fun f ↦ ?_, fun _ ↦ rfl⟩
    refine TStarExtension.ext (Prod.ext rfl ?_)
    change θ 0 + f = f
    simp

section
variable (K A)

/-- Theorem 6.6(ii) (`main.tex:745-753`): two $T^*$-extensions $T^*_{\omega^1} A$ and
$T^*_{\omega^2} A$ are isometrically equivalent if and only if there exists
$\theta \in C^1(A, A^{*c})$ such that $\omega^1_\lambda(a, b) - \omega^2_\lambda(a, b) =
L^*_A(a)_\lambda \theta(b) - \theta(a_\lambda b)$ and the induced bilinear form $\beta$ vanishes
(`main.tex:752`). -/
theorem tStarExtension_isometricallyEquiv_iff [Module.Finite K[X] A] [Invertible (2 : K)]
    (ω₁ ω₂ : LeftSymmTwoCochain K A (ConformalDual K A))
    (hω₁ : IsModuleTwoCocycle (coadjointLeftMod K A) ω₁)
    (hω₂ : IsModuleTwoCocycle (coadjointLeftMod K A) ω₂) :
    AreIsometricallyEquivalentTStarExtensions K A ω₁ ω₂ hω₁ hω₂ ↔
      ∃ θ : A →ₗ[K[X]] ConformalDual K A,
        (∀ a b : A,
          ω₁ a b - ω₂ a b =
            coadjointLeftMap K A a (θ b) -
              PolynomialModule.map K (θ.restrictScalars K)
                (LeftSymmetricConformalAlgebra.lprod a b)) ∧
        inducedConformalBilin K A θ = 0 := by
  have hisom_rel : ∀ (θ : A →ₗ[K[X]] ConformalDual K A) (x y : A × ConformalDual K A),
      tStarCanonicalForm K A (x.1, θ x.1 + x.2) (y.1, θ y.1 + y.2) =
        tStarCanonicalForm K A x y + (2 : K) • inducedConformalBilin K A θ x.1 y.1 := fun θ x y ↦ by
    simp only [tStarCanonicalForm_apply, ConformalLinearMap.add_apply, map_add,
      Polynomial.add_comp, inducedConformalBilin_apply, smul_invOf_smul]
    abel
  constructor
  · rintro ⟨Φ, hideal, hquot, hisom⟩
    rcases tStarExtensionEquiv_exists_map ω₁ ω₂ hω₁ hω₂ Φ hideal hquot with ⟨θ, hΦ, hθ⟩
    refine ⟨θ, hθ, ConformalBilinearForm.ext fun a b ↦ ?_⟩
    have h0 := hisom ⟨(a, 0)⟩ ⟨(b, 0)⟩
    simp only [tStarExtensionCanonicalForm_apply] at h0
    rw [hΦ ⟨(a, 0)⟩, hΦ ⟨(b, 0)⟩, hisom_rel θ (a, 0) (b, 0), add_eq_left] at h0
    simpa only [invOf_smul_smul, smul_zero, ConformalBilinearForm.zero_apply] using
      congrArg (fun p : K[X] ↦ (⅟(2 : K)) • p) h0
  · rintro ⟨θ, hθ, hβ0⟩
    refine ⟨tStarExtensionEquivOfMap ω₁ ω₂ hω₁ hω₂ θ hθ, fun f ↦ ?_, fun _ ↦ rfl, fun x y ↦ ?_⟩
    · refine TStarExtension.ext (Prod.ext rfl ?_)
      change θ 0 + f = f
      simp
    · simp only [tStarExtensionCanonicalForm_apply]
      change tStarCanonicalForm K A (x.val.1, θ x.val.1 + x.val.2)
          (y.val.1, θ y.val.1 + y.val.2) =
        tStarCanonicalForm K A x.val y.val
      rw [hisom_rel θ x.val y.val, hβ0, ConformalBilinearForm.zero_apply, smul_zero, add_zero]

end

end EquivalenceTheorem66

end Papers.arxiv_2210_00466
