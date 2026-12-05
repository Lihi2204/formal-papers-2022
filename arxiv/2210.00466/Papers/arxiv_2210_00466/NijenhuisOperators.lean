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

/-!
# Characterization of Linear Deformations and Nijenhuis Operators

This module completes the formalization of Section 4 of Zhao and Hou
(*The cohomology of left-symmetric conformal algebra and its applications*, `arXiv:2210.00466`):

1. **Characterization of linear deformations (Definition 4.1)**: `isLinearDeformation_zero` and
   `isLinearDeformation_iff` (`\eqref{defi3.1-1}`–`\eqref{defi3.1-2}`).
2. **Equivalence of linear deformations and Theorem 4.3 (Definition 4.2)**:
   `deformHomLinearMap`, `deformHomLinearMapPoly`, `AreEquivalentLinearDeformations`,
   `IsTrivialLinearDeformation`, `areEquivalentLinearDeformations_iff`
   (`\eqref{defi3.2-1}`–`\eqref{defi3.2-3}`), `equivalent_linearDeformations_sub_eq_coboundary`,
   and `equivalent_linearDeformations_cohomologyClass_eq`.
3. **Nijenhuis operators on left-symmetric conformal algebras (Definition 4.4, Theorem 4.5,
   Corollary 4.6)**: `nijenhuisBilin`, `IsNijenhuisOperator`,
   `isTrivialLinearDeformation_iff_nijenhuis`, `isLinearDeformation_of_nijenhuis`,
   `isTrivialLinearDeformation_of_nijenhuis`, `nijenhuisDeformedAlg`, and `nijenhuisHom`.
4. **Nijenhuis operators and linear deformations of Lie conformal algebras (Definitions 4.7–4.8,
   Propositions 4.9–4.10)**: `lieNijenhuisBilin`, `IsLieNijenhuisOperator`, `lieDeformBilin`,
   `IsLieLinearDeformation`, `lieDeformedAlg`, `IsLinearDeformation.toSubAdjacentLie`,
   `subAdjacentLieEnd`, and `IsNijenhuisOperator.toSubAdjacentLie`.

## Main declarations

- `Papers.«arxiv-2210.00466».isLinearDeformation_zero`,
  `Papers.«arxiv-2210.00466».isLinearDeformation_iff`
- `Papers.«arxiv-2210.00466».AreEquivalentLinearDeformations`,
  `Papers.«arxiv-2210.00466».IsTrivialLinearDeformation`,
  `Papers.«arxiv-2210.00466».areEquivalentLinearDeformations_iff`,
  `Papers.«arxiv-2210.00466».equivalent_linearDeformations_sub_eq_coboundary`,
  `Papers.«arxiv-2210.00466».equivalent_linearDeformations_cohomologyClass_eq`
- `Papers.«arxiv-2210.00466».nijenhuisBilin`, `Papers.«arxiv-2210.00466».IsNijenhuisOperator`,
  `Papers.«arxiv-2210.00466».isTrivialLinearDeformation_iff_nijenhuis`,
  `Papers.«arxiv-2210.00466».isLinearDeformation_of_nijenhuis`,
  `Papers.«arxiv-2210.00466».isTrivialLinearDeformation_of_nijenhuis`,
  `Papers.«arxiv-2210.00466».nijenhuisDeformedAlg`, `Papers.«arxiv-2210.00466».nijenhuisHom`
- `Papers.«arxiv-2210.00466».lieNijenhuisBilin`, `Papers.«arxiv-2210.00466».IsLieNijenhuisOperator`,
  `Papers.«arxiv-2210.00466».lieDeformBilin`, `Papers.«arxiv-2210.00466».IsLieLinearDeformation`,
  `Papers.«arxiv-2210.00466».lieDeformedAlg`,
  `Papers.«arxiv-2210.00466».IsLinearDeformation.toSubAdjacentLie`,
  `Papers.«arxiv-2210.00466».subAdjacentLieEnd`,
  `Papers.«arxiv-2210.00466».IsNijenhuisOperator.toSubAdjacentLie`
-/

@[expose] public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section EmbedTensor

private def embedDeformTensor (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A] :
    (MvPolynomial (Fin 2) K ⊗[K] A) →ₗ[K] (MvPolynomial (Fin 2) K[X] ⊗[K[X]] DeformSpace K A) :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun (q : MvPolynomial (Fin 2) K) (a : A) ↦
      MvPolynomial.map (algebraMap K K[X]) q ⊗ₜ[K[X]] DeformSpace.constDeform K A a)
    (fun q₁ q₂ a ↦ by rw [map_add, TensorProduct.add_tmul])
    (fun r q a ↦ by
      rw [Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap, map_mul, MvPolynomial.map_C,
        MvPolynomial.C_eq_algebraMap, ← Algebra.smul_def,
        IsScalarTower.algebraMap_smul K[X] r, TensorProduct.smul_tmul'])
    (fun q a₁ a₂ ↦ by rw [map_add, TensorProduct.tmul_add])
    (fun r q a ↦ by
      rw [map_smul, ← IsScalarTower.algebraMap_smul K[X] r, TensorProduct.tmul_smul,
        IsScalarTower.algebraMap_smul K[X] r])

end EmbedTensor

section LinearDeformationCharacterization

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
  [Module K[X] A] [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A]

section Characterization

omit [LeftSymmetricConformalAlgebra K A] in
private theorem embedDeformTensor_evalOnePolyAt (q₀ : MvPolynomial (Fin 2) K)
    (P : PolynomialModule K A) :
    embedDeformTensor K A
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.map (algebraMap K K[X]) q₀) P) =
      evalOnePolyAt K[X] (DeformSpace K A) (Fin 2)
        (MvPolynomial.map (algebraMap K K[X][X]) q₀) (liftPolyMod K A P) := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single k m =>
    have h1 : polyEndHom K A (Fin 2) ((MvPolynomial.map (algebraMap K K[X]) q₀) ^ k)
        (1 ⊗ₜ[K] m) = (q₀ ^ k) ⊗ₜ[K] m := by
      rw [← map_pow, polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul, mul_one]
    have h2 : polyEndHom K[X] (DeformSpace K A) (Fin 2)
        ((MvPolynomial.map (algebraMap K K[X][X]) q₀) ^ k)
        (1 ⊗ₜ[K[X]] DeformSpace.constDeform K A m) =
        ((MvPolynomial.map (algebraMap K K[X]) q₀) ^ k) ⊗ₜ[K[X]]
          DeformSpace.constDeform K A m := by
      have hmap : MvPolynomial.map (algebraMap K[X] K[X][X])
          ((MvPolynomial.map (algebraMap K K[X]) q₀) ^ k) =
          (MvPolynomial.map (algebraMap K K[X][X]) q₀) ^ k := by
        rw [map_pow, MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq]
      rw [← hmap, polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul, mul_one]
    simp only [evalOnePolyAt_single, liftPolyMod_single, h1, h2]
    dsimp only [embedDeformTensor]
    rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_pow]

omit [LeftSymmetricConformalAlgebra K A] in
private theorem embedDeformTensor_evalMapAt (q₀ : MvPolynomial (Fin 2) K)
    (F : A →ₗ[K] PolynomialModule K A) (v : MvPolynomial (Fin 2) K ⊗[K] A) :
    embedDeformTensor K A
        (evalMapAt K A (Fin 2) (MvPolynomial.map (algebraMap K K[X]) q₀) F v) =
      evalMapAt K[X] (DeformSpace K A) (Fin 2)
        (MvPolynomial.map (algebraMap K K[X][X]) q₀)
        (extendPolyLinear ((liftPolyMod K A).comp F)) (embedDeformTensor K A v) := by
  induction v using TensorProduct.inductionOn with
  | tmul p m =>
    have hsmul : ∀ (r : MvPolynomial (Fin 2) K) (w : MvPolynomial (Fin 2) K ⊗[K] A),
        embedDeformTensor K A (r • w) =
          MvPolynomial.map (algebraMap K K[X]) r • embedDeformTensor K A w := by
      intro r w
      induction w using TensorProduct.inductionOn with
      | tmul q a =>
        dsimp only [embedDeformTensor]
        rw [smul_tmul', smul_eq_mul, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_mul, smul_tmul', smul_eq_mul]
      | add u₁ u₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
    have hembed : embedDeformTensor K A (p ⊗ₜ[K] m) =
        MvPolynomial.map (algebraMap K K[X]) p ⊗ₜ[K[X]] DeformSpace.constDeform K A m := by
      dsimp only [embedDeformTensor]; rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    rw [evalMapAt_tmul, hsmul, embedDeformTensor_evalOnePolyAt, hembed, evalMapAt_tmul,
      extendPolyLinear_constDeform, LinearMap.comp_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [LeftSymmetricConformalAlgebra K A] in
private theorem leftSymmAssocCross_liftBilin
    (B₁ B₂ : A →ₗ[K] A →ₗ[K] PolynomialModule K A) (a b c : A) :
    leftSymmAssocCross (liftBilin B₁) (liftBilin B₂)
        (DeformSpace.constDeform K A a) (DeformSpace.constDeform K A b)
        (DeformSpace.constDeform K A c) =
      embedDeformTensor K A (leftSymmAssocCross B₁ B₂ a b c) := by
  have hflip : ∀ u : A,
      (liftBilin B₁).flip (DeformSpace.constDeform K A u) =
        extendPolyLinear ((liftPolyMod K A).comp (B₁.flip u)) := by
    intro u
    refine LinearMap.ext fun y ↦ sub_eq_zero.mp (deformSpace_eq_zero_of_constDeform
      ((liftBilin B₁).flip (DeformSpace.constDeform K A u) -
        extendPolyLinear ((liftPolyMod K A).comp (B₁.flip u))) (fun d ↦ by simp) y)
  have hleft : ∀ u : A,
      liftBilin B₁ (DeformSpace.constDeform K A u) =
        extendPolyLinear ((liftPolyMod K A).comp (B₁ u)) := by
    intro u
    refine LinearMap.ext fun y ↦ sub_eq_zero.mp (deformSpace_eq_zero_of_constDeform
      (liftBilin B₁ (DeformSpace.constDeform K A u) -
        extendPolyLinear ((liftPolyMod K A).comp (B₁ u))) (fun d ↦ by simp) y)
  have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K[X][X]) =
      MvPolynomial.map (algebraMap K K[X][X]) (MvPolynomial.X 0) := by simp
  have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) K[X][X]) =
      MvPolynomial.map (algebraMap K K[X][X]) (MvPolynomial.X 1) := by simp
  have hx01 : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) K[X][X]) =
      MvPolynomial.map (algebraMap K K[X][X]) (MvPolynomial.X 0 + MvPolynomial.X 1) := by
    simp
  rw [leftSymmAssocCross_def]
  simp only [liftBilin_constDeform, hflip, hleft]
  rw [hx01, hx0, hx1,
    ← embedDeformTensor_evalOnePolyAt (K := K) (A := A),
    ← embedDeformTensor_evalOnePolyAt (K := K) (A := A),
    ← embedDeformTensor_evalOnePolyAt (K := K) (A := A),
    ← embedDeformTensor_evalOnePolyAt (K := K) (A := A),
    ← embedDeformTensor_evalMapAt (K := K) (A := A),
    ← embedDeformTensor_evalMapAt (K := K) (A := A),
    ← embedDeformTensor_evalMapAt (K := K) (A := A),
    ← embedDeformTensor_evalMapAt (K := K) (A := A)]
  simp only [map_add, MvPolynomial.map_X]
  rw [← map_sub, ← map_sub, ← map_sub, ← leftSymmAssocCross_def]

omit [LeftSymmetricConformalAlgebra K A] in
private theorem deformAssoc_eq_zero_of_constDeform
    {F G : DeformSpace K A →ₗ[K[X]] DeformSpace K A →ₗ[K[X]]
      PolynomialModule K[X] (DeformSpace K A)}
    (h : ∀ a b c : A,
      leftSymmAssocCross F G (DeformSpace.constDeform K A a)
        (DeformSpace.constDeform K A b) (DeformSpace.constDeform K A c) = 0)
    (x y z : DeformSpace K A) : leftSymmAssocCross F G x y z = 0 := by
  let Lz (u v : DeformSpace K A) :
      DeformSpace K A →ₗ[K[X]] (MvPolynomial (Fin 2) K[X] ⊗[K[X]] DeformSpace K A) :=
    { toFun := fun w ↦ leftSymmAssocCross F G u v w
      map_add' := fun w₁ w₂ ↦ by
        have hf : F.flip (w₁ + w₂) = F.flip w₁ + F.flip w₂ := by ext t; simp
        simp only [leftSymmAssocCross_def, hf, evalMapAt_add_left, map_add]
        abel
      map_smul' := fun p w ↦ by
        have hf : F.flip (p • w) = p • F.flip w := by ext t; simp
        simp only [RingHom.id_apply, leftSymmAssocCross_def, hf, evalMapAt_smul_left,
          map_smul, smul_sub] }
  let Ly (u w : DeformSpace K A) :
      DeformSpace K A →ₗ[K[X]] (MvPolynomial (Fin 2) K[X] ⊗[K[X]] DeformSpace K A) :=
    { toFun := fun v ↦ leftSymmAssocCross F G u v w
      map_add' := fun v₁ v₂ ↦ by
        simp only [leftSymmAssocCross_def, map_add, LinearMap.add_apply, evalMapAt_add_left]
        abel
      map_smul' := fun p v ↦ by
        simp only [RingHom.id_apply, leftSymmAssocCross_def, map_smul, LinearMap.smul_apply,
          evalMapAt_smul_left, smul_sub] }
  let Lx (v w : DeformSpace K A) :
      DeformSpace K A →ₗ[K[X]] (MvPolynomial (Fin 2) K[X] ⊗[K[X]] DeformSpace K A) :=
    { toFun := fun u ↦ leftSymmAssocCross F G u v w
      map_add' := fun u₁ u₂ ↦ by
        simp only [leftSymmAssocCross_def, map_add, LinearMap.add_apply, evalMapAt_add_left]
        abel
      map_smul' := fun p u ↦ by
        simp only [RingHom.id_apply, leftSymmAssocCross_def, map_smul, LinearMap.smul_apply,
          evalMapAt_smul_left, smul_sub] }
  exact deformSpace_eq_zero_of_constDeform (Lx y z)
    (fun a ↦ deformSpace_eq_zero_of_constDeform (Ly (DeformSpace.constDeform K A a) z)
      (fun b ↦ deformSpace_eq_zero_of_constDeform
        (Lz (DeformSpace.constDeform K A a) (DeformSpace.constDeform K A b)) (h a b) z) y) x

omit [Module K[X] A] [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A] in
private theorem embedDeformTensor_quad_eq_zero_iff (v₀ v₁ v₂ : MvPolynomial (Fin 2) K ⊗[K] A) :
    embedDeformTensor K A v₀ + (Polynomial.X : K[X]) • embedDeformTensor K A v₁ +
        ((Polynomial.X : K[X]) ^ 2) • embedDeformTensor K A v₂ = 0 ↔
      v₀ = 0 ∧ v₁ = 0 ∧ v₂ = 0 := by
  let projK (d : Fin 2 →₀ ℕ) : (MvPolynomial (Fin 2) K ⊗[K] A) →ₗ[K] A :=
    (TensorProduct.lid K A).toLinearMap.comp ((MvPolynomial.lcoeff K d).rTensor A)
  let projPoly (d : Fin 2 →₀ ℕ) :
      (MvPolynomial (Fin 2) K[X] ⊗[K[X]] DeformSpace K A) →ₗ[K[X]] DeformSpace K A :=
    (TensorProduct.lid K[X] (DeformSpace K A)).toLinearMap.comp
      ((MvPolynomial.lcoeff K[X] d).rTensor (DeformSpace K A))
  have hprojK_tmul : ∀ (d : Fin 2 →₀ ℕ) (q : MvPolynomial (Fin 2) K) (a : A),
      projK d (q ⊗ₜ[K] a) = (q.coeff d) • a := fun _ _ _ ↦ rfl
  have hprojPoly_tmul : ∀ (d : Fin 2 →₀ ℕ) (q : MvPolynomial (Fin 2) K[X])
      (x : DeformSpace K A), projPoly d (q ⊗ₜ[K[X]] x) = (q.coeff d) • x := fun _ _ _ ↦ rfl
  have hcomm : ∀ (v : MvPolynomial (Fin 2) K ⊗[K] A) (d : Fin 2 →₀ ℕ),
      projPoly d (embedDeformTensor K A v) = DeformSpace.constDeform K A (projK d v) := by
    intro v d
    induction v using TensorProduct.inductionOn with
    | tmul q a =>
      dsimp only [embedDeformTensor]
      rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply, hprojPoly_tmul, hprojK_tmul,
        MvPolynomial.coeff_map, IsScalarTower.algebraMap_smul, map_smul]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hinj : ∀ v : MvPolynomial (Fin 2) K ⊗[K] A, (∀ d, projK d v = 0) → v = 0 := by
    intro v
    have hsum : ∃ (S : Finset (Fin 2 →₀ ℕ)) (f : (Fin 2 →₀ ℕ) → A),
        v = ∑ d ∈ S, MvPolynomial.monomial d 1 ⊗ₜ[K] f d := by
      induction v using TensorProduct.inductionOn with
      | tmul q a =>
        refine ⟨q.support, fun d ↦ (q.coeff d) • a, ?_⟩
        conv_lhs => rw [q.as_sum]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← mul_one (q.coeff d), ← smul_eq_mul, ← MvPolynomial.smul_monomial,
          TensorProduct.smul_tmul]
      | add x y hx hy =>
        rcases hx with ⟨Sx, fx, rfl⟩
        rcases hy with ⟨Sy, fy, rfl⟩
        refine ⟨Sx ∪ Sy, fun d ↦ (if d ∈ Sx then fx d else 0) + (if d ∈ Sy then fy d else 0), ?_⟩
        simp only [TensorProduct.tmul_add, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_subset Finset.subset_union_left]
          · refine Finset.sum_congr rfl fun d hd ↦ by simp [hd]
          · intro d _ hd; simp [hd]
        · rw [← Finset.sum_subset Finset.subset_union_right]
          · refine Finset.sum_congr rfl fun d hd ↦ by simp [hd]
          · intro d _ hd; simp [hd]
    intro hv
    rcases hsum with ⟨S, f, rfl⟩
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hfe : f e = 0 := by
      have h0 := hv e
      rw [map_sum] at h0
      rw [Finset.sum_eq_single e] at h0
      · simpa [hprojK_tmul, MvPolynomial.coeff_monomial] using h0
      · intro d _ hde
        simp [hprojK_tmul, MvPolynomial.coeff_monomial, hde]
      · intro hne; exact absurd he hne
    simp [hfe]
  constructor
  · intro h
    have hcoeff : ∀ (k : ℕ) (d : Fin 2 →₀ ℕ),
        DeformSpace.coeffDeform K A k
            (projPoly d (embedDeformTensor K A v₀ +
              (Polynomial.X : K[X]) • embedDeformTensor K A v₁ +
              ((Polynomial.X : K[X]) ^ 2) • embedDeformTensor K A v₂)) = 0 := by
      intro k d; rw [h, map_zero, map_zero]
    have hstep : ∀ (k : ℕ) (d : Fin 2 →₀ ℕ),
        DeformSpace.coeffDeform K A k
            (projPoly d (embedDeformTensor K A v₀ +
              (Polynomial.X : K[X]) • embedDeformTensor K A v₁ +
              ((Polynomial.X : K[X]) ^ 2) • embedDeformTensor K A v₂)) =
          (if k = 0 then projK d v₀ else 0) + (if k = 1 then projK d v₁ else 0) +
            (if k = 2 then projK d v₂ else 0) := by
      intro k d
      simp only [map_add, map_smul, hcomm, DeformSpace.coeffDeform_constDeform]
      have hc1 : DeformSpace.coeffDeform K A k
          ((Polynomial.X : K[X]) • DeformSpace.constDeform K A (projK d v₁)) =
          if k = 1 then projK d v₁ else 0 := by
        simpa only [pow_one] using
          DeformSpace.coeffDeform_X_pow_smul_constDeform (K := K) 1 k (projK d v₁)
      rw [hc1, DeformSpace.coeffDeform_X_pow_smul_constDeform]
    refine ⟨hinj v₀ fun d ↦ ?_, hinj v₁ fun d ↦ ?_, hinj v₂ fun d ↦ ?_⟩
    · have := (hcoeff 0 d).symm.trans (hstep 0 d); simp at this; exact this.symm
    · have := (hcoeff 1 d).symm.trans (hstep 1 d); simp at this; exact this.symm
    · have := (hcoeff 2 d).symm.trans (hstep 2 d); simp at this; exact this.symm
  · rintro ⟨rfl, rfl, rfl⟩; simp

/-- The trivial linear deformation $\omega = 0$ is always a linear deformation of $A$. -/
theorem isLinearDeformation_zero : IsLinearDeformation (0 : LeftSymmTwoCochain K A A) := by
  refine deformAssoc_eq_zero_of_constDeform fun a b c ↦ ?_
  have h0 : linearDeformBilin (0 : LeftSymmTwoCochain K A A) =
      liftBilin (LeftSymmetricConformalAlgebra.lprod (K := K) (A := A)) := by
    let zB : A →ₗ[K] A →ₗ[K] PolynomialModule K A := 0
    have hb : (0 : LeftSymmTwoCochain K A A).toBilin = zB := rfl
    have hlift0 : liftBilin zB = 0 :=
      LinearMap.ext fun x ↦ LinearMap.ext fun y ↦
        liftBilin_eq_of_constDeform (F₁ := liftBilin zB) (F₂ := 0)
          (fun _ _ ↦ by simp [zB]) x y
    rw [linearDeformBilin_def, hb, hlift0, smul_zero, add_zero]
  have hS : leftSymmAssocCross (LeftSymmetricConformalAlgebra.lprod (K := K) (A := A))
      (LeftSymmetricConformalAlgebra.lprod (K := K) (A := A)) a b c = 0 :=
    sub_eq_zero.mpr (LeftSymmetricConformalAlgebra.lprod_assoc_symm (K := K) (A := A) a b c)
  rw [h0, leftSymmAssocCross_liftBilin, hS, map_zero]

/-- Characterization of linear deformations (Definition 4.1, equations `\eqref{defi3.1-1}` and
`\eqref{defi3.1-2}`): $\omega$ generates a linear deformation of $A$ if and only if
$\omega \in Z^2(A, A)$ is a $2$-cocycle and $(A, \omega)$ is a left-symmetric conformal algebra. -/
theorem isLinearDeformation_iff (ω : LeftSymmTwoCochain K A A) :
    IsLinearDeformation ω ↔
      IsLeftSymmTwoCocycle ω ∧
        ∀ a b c : A, leftSymmAssocCross ω.toBilin ω.toBilin a b c = 0 := by
  let lp := LeftSymmetricConformalAlgebra.lprod (K := K) (A := A)
  let t : K[X] := Polynomial.X
  have hexpand : ∀ a b c : A,
      leftSymmAssocCross (linearDeformBilin ω) (linearDeformBilin ω)
          (DeformSpace.constDeform K A a) (DeformSpace.constDeform K A b)
          (DeformSpace.constDeform K A c) =
        embedDeformTensor K A (leftSymmAssocCross lp lp a b c) +
          t • embedDeformTensor K A
            (leftSymmAssocCross lp ω.toBilin a b c + leftSymmAssocCross ω.toBilin lp a b c) +
          (t ^ 2) • embedDeformTensor K A (leftSymmAssocCross ω.toBilin ω.toBilin a b c) := by
    intro a b c
    rw [linearDeformBilin_def]
    dsimp only [t]
    simp only [leftSymmAssocCross_add_left, leftSymmAssocCross_add_right,
      leftSymmAssocCross_smul_left, leftSymmAssocCross_smul_right, leftSymmAssocCross_liftBilin,
      map_add, smul_add, smul_smul, ← sq]
    abel
  have hS : ∀ a b c : A, leftSymmAssocCross lp lp a b c = 0 :=
    fun a b c ↦
      sub_eq_zero.mpr (LeftSymmetricConformalAlgebra.lprod_assoc_symm (K := K) (A := A) a b c)
  constructor
  · intro hω
    have hcoeff : ∀ a b c : A,
        leftSymmAssocCross lp lp a b c = 0 ∧
          (leftSymmAssocCross lp ω.toBilin a b c + leftSymmAssocCross ω.toBilin lp a b c = 0) ∧
          leftSymmAssocCross ω.toBilin ω.toBilin a b c = 0 := by
      intro a b c
      have h0 := hω (DeformSpace.constDeform K A a) (DeformSpace.constDeform K A b)
        (DeformSpace.constDeform K A c)
      rw [hexpand, embedDeformTensor_quad_eq_zero_iff] at h0
      exact h0
    exact ⟨fun a b c ↦ (hcoeff a b c).2.1, fun a b c ↦ (hcoeff a b c).2.2⟩
  · rintro ⟨hcoc, hassoc⟩
    have hcoc' : ∀ a b c : A,
        leftSymmAssocCross lp ω.toBilin a b c + leftSymmAssocCross ω.toBilin lp a b c = 0 := hcoc
    refine deformAssoc_eq_zero_of_constDeform fun a b c ↦ ?_
    simp only [hexpand, hS a b c, hcoc' a b c, hassoc a b c, map_zero, smul_zero, add_zero]

end Characterization

section EquivalenceAndCohomology

/-- The $K[t]$-linear map $T_t = \mathrm{id} + t N : A[t] \to_{K[t]} A[t]$ induced by
$N : A \to_{K[\partial]} A$ (Definition 4.2). -/
def deformHomLinearMap (N : A →ₗ[K[X]] A) : DeformSpace K A →ₗ[K[X]] DeformSpace K A :=
  LinearMap.id +
    (Polynomial.X : K[X]) •
      extendPolyLinear ((DeformSpace.constDeform K A).comp (N.restrictScalars K))

omit [LeftSymmetricConformalAlgebra K A] in
@[simp]
theorem deformHomLinearMap_constDeform (N : A →ₗ[K[X]] A) (a : A) :
    deformHomLinearMap N (DeformSpace.constDeform K A a) =
      DeformSpace.constDeform K A a +
        (Polynomial.X : K[X]) • DeformSpace.constDeform K A (N a) := by
  simp [deformHomLinearMap]

/-- Upgrade $T_t = \mathrm{id} + t N$ to a $K[t][\partial]$-linear map on $A[t]$. -/
def deformHomLinearMapPoly (N : A →ₗ[K[X]] A) :
    DeformSpace K A →ₗ[K[X][X]] DeformSpace K A where
  toFun := deformHomLinearMap N
  map_add' x y := (deformHomLinearMap N).map_add x y
  map_smul' P x := by
    simp only [RingHom.id_apply]
    change deformHomLinearMap N (Polynomial.aeval (DeformSpace.deformPartialEnd K A) P x) =
      Polynomial.aeval (DeformSpace.deformPartialEnd K A) P (deformHomLinearMap N x)
    have hcomm_X : ∀ u : DeformSpace K A,
        deformHomLinearMap N (DeformSpace.deformPartialEnd K A u) =
          DeformSpace.deformPartialEnd K A (deformHomLinearMap N u) := by
      let D : DeformSpace K A →ₗ[K[X]] DeformSpace K A :=
        (deformHomLinearMap N).comp (DeformSpace.deformPartialEnd K A) -
          (DeformSpace.deformPartialEnd K A).comp (deformHomLinearMap N)
      intro u
      have h0 := deformSpace_eq_zero_of_constDeform D (fun a ↦ by
        dsimp only [D, LinearMap.sub_apply, LinearMap.comp_apply]
        rw [← DeformSpace.polyPoly_X_smul, ← DeformSpace.polyPoly_X_smul,
          DeformSpace.polyPoly_X_smul_constDeform, deformHomLinearMap_constDeform,
          deformHomLinearMap_constDeform, smul_add, DeformSpace.polyPoly_X_smul_constDeform,
          smul_comm (Polynomial.X : K[X][X]) (Polynomial.X : K[X]),
          DeformSpace.polyPoly_X_smul_constDeform, N.map_smul, sub_self]) u
      dsimp only [D, LinearMap.sub_apply, LinearMap.comp_apply] at h0
      exact sub_eq_zero.mp h0
    revert x
    refine Polynomial.induction_on' P (fun Q R hQ hR x ↦ ?_) (fun n p x ↦ ?_)
    · rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hQ, hR]
    · rw [Polynomial.aeval_monomial, mul_apply_eq_comp, mul_apply_eq_comp,
        Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
      congr 1
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hcomm_X, ih]

omit [LeftSymmetricConformalAlgebra K A] in
@[simp]
theorem deformHomLinearMapPoly_apply (N : A →ₗ[K[X]] A) (x : DeformSpace K A) :
    deformHomLinearMapPoly N x = deformHomLinearMap N x := rfl

/-- Definition 4.2: Two linear deformations $\omega^1$ and $\omega^2$ of $A$ are equivalent if
there exists a $K[\partial]$-module homomorphism $N : A \to_{K[\partial]} A$ such that
$T_t = \mathrm{id} + t N$ is a left-symmetric conformal algebra homomorphism from
$(A[t], \cdot^{\omega^2})$ to $(A[t], \cdot^{\omega^1})$. -/
def AreEquivalentLinearDeformations {ω₁ ω₂ : LeftSymmTwoCochain K A A}
    (hω₁ : IsLinearDeformation ω₁) (hω₂ : IsLinearDeformation ω₂) : Prop :=
  ∃ (N : A →ₗ[K[X]] A)
    (φ : @LeftSymmetricConformalHom K[X] (DeformSpace K A) (DeformSpace K A)
      _ _ _ _ _ _ _ _ _
      (deformedLeftSymmAlg ω₂ hω₂) (deformedLeftSymmAlg ω₁ hω₁)),
    @LeftSymmetricConformalHom.toLinearMap K[X] (DeformSpace K A) (DeformSpace K A)
      _ _ _ _ _ _ _ _ _
      (deformedLeftSymmAlg ω₂ hω₂) (deformedLeftSymmAlg ω₁ hω₁) φ =
      deformHomLinearMapPoly N

/-- Definition 4.2: A linear deformation $\omega$ of $A$ is trivial if it is equivalent to the
zero linear deformation $0$. -/
def IsTrivialLinearDeformation {ω : LeftSymmTwoCochain K A A}
    (hω : IsLinearDeformation ω) : Prop :=
  AreEquivalentLinearDeformations isLinearDeformation_zero hω

omit [Module K[X] A] [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A] in
private theorem liftPolyMod_cubic_eq_zero_iff (P₀ P₁ P₂ P₃ : PolynomialModule K A) :
    liftPolyMod K A P₀ + (Polynomial.X : K[X]) • liftPolyMod K A P₁ +
        ((Polynomial.X : K[X]) ^ 2) • liftPolyMod K A P₂ +
        ((Polynomial.X : K[X]) ^ 3) • liftPolyMod K A P₃ = 0 ↔
      P₀ = 0 ∧ P₁ = 0 ∧ P₂ = 0 ∧ P₃ = 0 := by
  have hpow_coeff : ∀ (m k : ℕ) (Q : PolynomialModule K A) (d : ℕ),
      DeformSpace.coeffDeform K A k
        (((Polynomial.X : K[X]) ^ m) • (liftPolyMod K A Q).coeff d) =
        if k = m then Q.coeff d else 0 := by
    intro m k Q d
    induction Q using PolynomialModule.induction_linear with
    | zero => simp
    | add u v hu hv =>
      simp only [map_add, PolynomialModule.coeff_add, Finsupp.add_apply, smul_add, hu, hv]
      split_ifs <;> simp
    | single j a =>
      by_cases hjd : j = d
      · subst hjd
        simp only [liftPolyMod_single, PolynomialModule.coeff_single, Finsupp.single_eq_same]
        exact DeformSpace.coeffDeform_X_pow_smul_constDeform m k a
      · simp [liftPolyMod_single, PolynomialModule.coeff_single, hjd]
  constructor
  · intro h
    have heval : ∀ (k d : ℕ),
        DeformSpace.coeffDeform K A k
          (((liftPolyMod K A P₀ + (Polynomial.X : K[X]) • liftPolyMod K A P₁ +
            ((Polynomial.X : K[X]) ^ 2) • liftPolyMod K A P₂ +
            ((Polynomial.X : K[X]) ^ 3) • liftPolyMod K A P₃)).coeff d) =
          (if k = 0 then P₀.coeff d else 0) + (if k = 1 then P₁.coeff d else 0) +
            (if k = 2 then P₂.coeff d else 0) + (if k = 3 then P₃.coeff d else 0) := by
      intro k d
      have h0 := hpow_coeff 0 k P₀ d
      have h1 := hpow_coeff 1 k P₁ d
      have h2 := hpow_coeff 2 k P₂ d
      have h3 := hpow_coeff 3 k P₃ d
      rw [pow_zero, one_smul] at h0
      rw [pow_one] at h1
      have hc_smul : ∀ (p : K[X]) (R : PolynomialModule K[X] (DeformSpace K A)),
          (p • R).coeff d = p • R.coeff d := fun _ _ ↦ rfl
      simp only [PolynomialModule.coeff_add, hc_smul, Finsupp.add_apply, map_add, h0, h1, h2, h3]
    have hzero : ∀ (k d : ℕ),
        DeformSpace.coeffDeform K A k
          (((liftPolyMod K A P₀ + (Polynomial.X : K[X]) • liftPolyMod K A P₁ +
            ((Polynomial.X : K[X]) ^ 2) • liftPolyMod K A P₂ +
            ((Polynomial.X : K[X]) ^ 3) • liftPolyMod K A P₃)).coeff d) = 0 := by
      intro k d; rw [h, PolynomialModule.coeff_zero, Finsupp.zero_apply, map_zero]
    refine ⟨PolynomialModule.ext (Finsupp.ext fun (d : ℕ) ↦ ?_),
      PolynomialModule.ext (Finsupp.ext fun (d : ℕ) ↦ ?_),
      PolynomialModule.ext (Finsupp.ext fun (d : ℕ) ↦ ?_),
      PolynomialModule.ext (Finsupp.ext fun (d : ℕ) ↦ ?_)⟩
    · have := (hzero 0 d).symm.trans (heval 0 d); simp at this; exact this.symm
    · have := (hzero 1 d).symm.trans (heval 1 d); simp at this; exact this.symm
    · have := (hzero 2 d).symm.trans (heval 2 d); simp at this; exact this.symm
    · have := (hzero 3 d).symm.trans (heval 3 d); simp at this; exact this.symm
  · rintro ⟨rfl, rfl, rfl, rfl⟩; simp

/-- Characterization of equivalent linear deformations (equations `\eqref{defi3.2-1}`,
`\eqref{defi3.2-2}`, and `\eqref{defi3.2-3}`). -/
theorem areEquivalentLinearDeformations_iff {ω₁ ω₂ : LeftSymmTwoCochain K A A}
    (hω₁ : IsLinearDeformation ω₁) (hω₂ : IsLinearDeformation ω₂) :
    AreEquivalentLinearDeformations hω₁ hω₂ ↔
      ∃ N : A →ₗ[K[X]] A,
        (∀ a b : A, ω₁ (N a) (N b) = 0) ∧
        (∀ a b : A, ω₁ a (N b) + ω₁ (N a) b =
          PolynomialModule.map K (N.restrictScalars K) (ω₂ a b) -
            LeftSymmetricConformalAlgebra.lprod (N a) (N b)) ∧
        ω₂ - ω₁ = leftSymmCoboundaryOne N := by
  let lp := LeftSymmetricConformalAlgebra.lprod (K := K) (A := A)
  let t : K[X] := Polynomial.X
  have hmap_lift : ∀ (N : A →ₗ[K[X]] A) (P : PolynomialModule K A),
      PolynomialModule.map K[X] (deformHomLinearMap N) (liftPolyMod K A P) =
        liftPolyMod K A P +
          t • liftPolyMod K A (PolynomialModule.map K (N.restrictScalars K) P) := by
    intro N P
    induction P using PolynomialModule.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv, smul_add]; abel
    | single k m =>
      simp only [liftPolyMod_single, PolynomialModule.map_single,
        deformHomLinearMap_constDeform, LinearMap.coe_restrictScalars,
        PolynomialModule.single_add, PolynomialModule.single_smul, t]
  have hdiff : ∀ (N : A →ₗ[K[X]] A) (a b : A),
      linearDeformBilin ω₁ (deformHomLinearMap N (DeformSpace.constDeform K A a))
          (deformHomLinearMap N (DeformSpace.constDeform K A b)) -
        PolynomialModule.map K[X] (deformHomLinearMap N)
          (linearDeformBilin ω₂ (DeformSpace.constDeform K A a)
            (DeformSpace.constDeform K A b)) =
      liftPolyMod K A 0 +
        t • liftPolyMod K A (ω₁ a b + leftSymmCoboundaryOne N a b - ω₂ a b) +
        (t ^ 2) • liftPolyMod K A
          (ω₁ a (N b) + ω₁ (N a) b + lp (N a) (N b) -
            PolynomialModule.map K (N.restrictScalars K) (ω₂ a b)) +
        (t ^ 3) • liftPolyMod K A (ω₁ (N a) (N b)) := by
    intro N a b
    dsimp only [t]
    simp only [deformHomLinearMap_constDeform, linearDeformBilin_constDeform, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, hmap_lift, leftSymmCoboundaryOne_apply, lp,
      map_sub, smul_add, smul_sub, smul_smul, pow_two, pow_three, map_zero]
    abel
  constructor
  · rintro ⟨N, φ, hφ⟩
    have hcond : ∀ a b : A,
        ω₁ (N a) (N b) = 0 ∧
          (ω₁ a (N b) + ω₁ (N a) b + lp (N a) (N b) -
            PolynomialModule.map K (N.restrictScalars K) (ω₂ a b) = 0) ∧
          ω₁ a b + leftSymmCoboundaryOne N a b - ω₂ a b = 0 := by
      intro a b
      have hm := @LeftSymmetricConformalHom.map_lprod' K[X] (DeformSpace K A) (DeformSpace K A)
        _ _ _ _ _ _ _ _ _
        (deformedLeftSymmAlg ω₂ hω₂) (deformedLeftSymmAlg ω₁ hω₁) φ
        (DeformSpace.constDeform K A a) (DeformSpace.constDeform K A b)
      change PolynomialModule.map K[X]
          ((@LeftSymmetricConformalHom.toLinearMap K[X] (DeformSpace K A) (DeformSpace K A)
            _ _ _ _ _ _ _ _ _
            (deformedLeftSymmAlg ω₂ hω₂) (deformedLeftSymmAlg ω₁ hω₁) φ).restrictScalars K[X])
          (linearDeformBilin ω₂ (DeformSpace.constDeform K A a)
            (DeformSpace.constDeform K A b)) =
        linearDeformBilin ω₁
          (@LeftSymmetricConformalHom.toLinearMap K[X] (DeformSpace K A) (DeformSpace K A)
            _ _ _ _ _ _ _ _ _
            (deformedLeftSymmAlg ω₂ hω₂) (deformedLeftSymmAlg ω₁ hω₁) φ
            (DeformSpace.constDeform K A a))
          (@LeftSymmetricConformalHom.toLinearMap K[X] (DeformSpace K A) (DeformSpace K A)
            _ _ _ _ _ _ _ _ _
            (deformedLeftSymmAlg ω₂ hω₂) (deformedLeftSymmAlg ω₁ hω₁) φ
            (DeformSpace.constDeform K A b)) at hm
      rw [hφ] at hm
      change PolynomialModule.map K[X] (deformHomLinearMap N)
          (linearDeformBilin ω₂ (DeformSpace.constDeform K A a)
            (DeformSpace.constDeform K A b)) =
        linearDeformBilin ω₁ (deformHomLinearMap N (DeformSpace.constDeform K A a))
          (deformHomLinearMap N (DeformSpace.constDeform K A b)) at hm
      have hd := hdiff N a b
      rw [← hm, sub_self, eq_comm, liftPolyMod_cubic_eq_zero_iff] at hd
      exact ⟨hd.2.2.2, hd.2.2.1, hd.2.1⟩
    exact ⟨N, fun a b ↦ (hcond a b).1,
      fun a b ↦ sub_eq_zero.mp (by rw [← (hcond a b).2.1]; abel),
      LeftSymmTwoCochain.ext fun a b ↦ by
        rw [LeftSymmTwoCochain.sub_apply]
        have h30 := (hcond a b).2.2
        have h31 : ω₂ a b - ω₁ a b - leftSymmCoboundaryOne N a b =
            -(ω₁ a b + leftSymmCoboundaryOne N a b - ω₂ a b) := by abel
        exact sub_eq_zero.mp (by rw [h31, h30, neg_zero])⟩
  · rintro ⟨N, h1, h2, h3⟩
    let L₁ : DeformSpace K A →ₗ[K[X]] DeformSpace K A →ₗ[K[X]]
        PolynomialModule K[X] (DeformSpace K A) :=
      { toFun := fun u ↦
          { toFun := fun v ↦
              PolynomialModule.map K[X] (deformHomLinearMap N) (linearDeformBilin ω₂ u v)
            map_add' := fun v₁ v₂ ↦ by simp
            map_smul' := fun p v ↦ by simp }
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by simp
        map_smul' := fun p u ↦ LinearMap.ext fun v ↦ by simp }
    let L₂ : DeformSpace K A →ₗ[K[X]] DeformSpace K A →ₗ[K[X]]
        PolynomialModule K[X] (DeformSpace K A) :=
      { toFun := fun u ↦
          (linearDeformBilin ω₁ (deformHomLinearMap N u)).comp (deformHomLinearMap N)
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by simp
        map_smul' := fun p u ↦ LinearMap.ext fun v ↦ by simp }
    have hconst : ∀ a b : A,
        L₁ (DeformSpace.constDeform K A a) (DeformSpace.constDeform K A b) =
          L₂ (DeformSpace.constDeform K A a) (DeformSpace.constDeform K A b) := by
      intro a b
      dsimp only [L₁, L₂, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      apply eq_of_sub_eq_zero
      rw [← neg_eq_zero, neg_sub, hdiff N a b, h1 a b]
      have he2 : ω₁ a (N b) + ω₁ (N a) b + lp (N a) (N b) -
          PolynomialModule.map K (N.restrictScalars K) (ω₂ a b) = 0 := by
        rw [h2 a b]; abel
      have he3 : ω₁ a b + leftSymmCoboundaryOne N a b - ω₂ a b = 0 := by
        have h3ab := congrArg (fun f : LeftSymmTwoCochain K A A ↦ f a b) h3
        rw [LeftSymmTwoCochain.sub_apply] at h3ab
        rw [← h3ab]; abel
      simp only [he2, he3, map_zero, smul_zero, add_zero]
    refine ⟨N, @LeftSymmetricConformalHom.mk K[X] (DeformSpace K A) (DeformSpace K A)
      _ _ _ _ _ _ _ _ _
      (deformedLeftSymmAlg ω₂ hω₂) (deformedLeftSymmAlg ω₁ hω₁)
      (deformHomLinearMapPoly N) (fun x y ↦ ?_), rfl⟩
    have heq := liftBilin_eq_of_constDeform hconst x y
    dsimp only [L₁, L₂, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk] at heq
    exact heq

/-- If $\omega^1$ and $\omega^2$ are equivalent linear deformations of $A$, then
$\omega^2 - \omega^1 = \delta N$ for some $K[\partial]$-module homomorphism
$N : A \to_{K[\partial]} A$ (equation `\eqref{defi3.2-3}`). -/
theorem equivalent_linearDeformations_sub_eq_coboundary {ω₁ ω₂ : LeftSymmTwoCochain K A A}
    {hω₁ : IsLinearDeformation ω₁} {hω₂ : IsLinearDeformation ω₂}
    (heq : AreEquivalentLinearDeformations hω₁ hω₂) :
    ∃ N : A →ₗ[K[X]] A, ω₂ - ω₁ = leftSymmCoboundaryOne N := by
  obtain ⟨N, _, _, h3⟩ := (areEquivalentLinearDeformations_iff hω₁ hω₂).mp heq
  exact ⟨N, h3⟩

/-- **Theorem 4.3**: If $\omega^1$ and $\omega^2$ are equivalent linear deformations of a
left-symmetric conformal algebra $A$, then $\omega^1$ and $\omega^2$ belong to the same
cohomology class in $H^2(A, A)$. -/
theorem equivalent_linearDeformations_cohomologyClass_eq {ω₁ ω₂ : LeftSymmTwoCochain K A A}
    {hω₁ : IsLinearDeformation ω₁} {hω₂ : IsLinearDeformation ω₂}
    (heq : AreEquivalentLinearDeformations hω₁ hω₂) :
    (Submodule.Quotient.mk ⟨ω₁, show ω₁ ∈ LeftSymmTwoCocycle K A from
        ((isLinearDeformation_iff ω₁).mp hω₁).1⟩ : LeftSymmSecondCohomology K A) =
      Submodule.Quotient.mk ⟨ω₂, show ω₂ ∈ LeftSymmTwoCocycle K A from
        ((isLinearDeformation_iff ω₂).mp hω₂).1⟩ := by
  obtain ⟨N, h3⟩ := equivalent_linearDeformations_sub_eq_coboundary heq
  rw [eq_comm, Submodule.Quotient.eq]
  refine ⟨N, ?_⟩
  change ω₂ - ω₁ = leftSymmCoboundaryOne N
  exact h3

end EquivalenceAndCohomology

end LinearDeformationCharacterization

section Nijenhuis

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
  [Module K[X] A] [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A]

/-- The deformed $\lambda$-product $a \cdot^N_\lambda b = N(a)_\lambda b + a_\lambda N(b) -
N(a_\lambda b) = (\delta N)_\lambda(a, b)$ associated to $N : A \to_{K[\partial]} A$
(Definition 4.4, equation `\eqref{defi3.4-2}`). -/
def nijenhuisBilin (N : A →ₗ[K[X]] A) : LeftSymmTwoCochain K A A :=
  leftSymmCoboundaryOne N

theorem nijenhuisBilin_def (N : A →ₗ[K[X]] A) :
    nijenhuisBilin N = leftSymmCoboundaryOne N := rfl

@[simp]
theorem nijenhuisBilin_apply (N : A →ₗ[K[X]] A) (a b : A) :
    nijenhuisBilin N a b = leftSymmCoboundaryOne N a b := rfl

/-- Definition 4.4 (`\eqref{defi3.4-1}`): A $K[\partial]$-module homomorphism
$N : A \to_{K[\partial]} A$ is a Nijenhuis operator on $A$ if
$N(a)_\lambda N(b) = N(a \cdot^N_\lambda b)$ for all $a, b \in A$. -/
def IsNijenhuisOperator (N : A →ₗ[K[X]] A) : Prop :=
  ∀ a b : A,
    LeftSymmetricConformalAlgebra.lprod (N a) (N b) =
      PolynomialModule.map K (N.restrictScalars K) (nijenhuisBilin N a b)

/-- A linear deformation $\omega$ of $A$ is trivial if and only if $\omega = \delta N$ for a
Nijenhuis operator $N$ on $A$ (remark after Definition 4.4). -/
theorem isTrivialLinearDeformation_iff_nijenhuis {ω : LeftSymmTwoCochain K A A}
    (hω : IsLinearDeformation ω) :
    IsTrivialLinearDeformation hω ↔
      ∃ N : A →ₗ[K[X]] A, IsNijenhuisOperator N ∧ ω = nijenhuisBilin N := by
  unfold IsTrivialLinearDeformation
  rw [areEquivalentLinearDeformations_iff isLinearDeformation_zero hω]
  constructor
  · rintro ⟨N, _, h2, h3⟩
    have hωN : ω = nijenhuisBilin N := by simpa [nijenhuisBilin] using h3
    refine ⟨N, fun a b ↦ ?_, hωN⟩
    have h2ab := h2 a b
    simp only [LeftSymmTwoCochain.zero_apply, zero_add] at h2ab
    rw [hωN] at h2ab
    exact (sub_eq_zero.mp h2ab.symm).symm
  · rintro ⟨N, hN, rfl⟩
    refine ⟨N, fun _ _ ↦ rfl, fun a b ↦ ?_, by simp [nijenhuisBilin]⟩
    simp only [LeftSymmTwoCochain.zero_apply, zero_add, hN a b, sub_self]

/-- **Theorem 4.5** (`\label{thm3.5}`, part 1): If $N$ is a Nijenhuis operator on $A$, then
$\omega = \delta N$ ($\omega_\lambda(a, b) = a \cdot^N_\lambda b$) generates a linear deformation
of $A$. -/
theorem isLinearDeformation_of_nijenhuis (N : A →ₗ[K[X]] A) (hN : IsNijenhuisOperator N) :
    IsLinearDeformation (nijenhuisBilin N) := by
  rw [isLinearDeformation_iff]
  refine ⟨leftSymmCoboundaryOne_isCocycle N, fun a b c ↦ ?_⟩
  let lp : A →ₗ[K] A →ₗ[K] PolynomialModule K A :=
    LeftSymmetricConformalAlgebra.lprod (K := K) (A := A)
  let mN : PolynomialModule K A →ₗ[K] PolynomialModule K A :=
    PolynomialModule.map K (N.restrictScalars K)
  let ltN : (MvPolynomial (Fin 2) K ⊗[K] A) →ₗ[K] (MvPolynomial (Fin 2) K ⊗[K] A) :=
    LinearMap.lTensor (MvPolynomial (Fin 2) K) (N.restrictScalars K)
  have hS : ∀ x y z : A, leftSymmAssocCross lp lp x y z = 0 := fun x y z ↦
    sub_eq_zero.mpr (LeftSymmetricConformalAlgebra.lprod_assoc_symm (K := K) (A := A) x y z)
  have hflip : ∀ u : A, (nijenhuisBilin N).toBilin.flip u =
      lp.flip (N u) + (lp.flip u).comp (N.restrictScalars K) - mN.comp (lp.flip u) := by
    intro u; ext v; simp [lp, mN, add_comm]
  have hleft : ∀ u : A, (nijenhuisBilin N).toBilin u =
      lp (N u) + (lp u).comp (N.restrictScalars K) - mN.comp (lp u) := by
    intro u; ext v; simp [lp, mN]
  have hid :
      leftSymmAssocCross (nijenhuisBilin N).toBilin (nijenhuisBilin N).toBilin a b c =
        leftSymmAssocCross lp lp (N a) (N b) c +
          leftSymmAssocCross lp lp (N a) b (N c) +
          leftSymmAssocCross lp lp a (N b) (N c) -
          ltN (leftSymmAssocCross lp lp (N a) b c) -
          ltN (leftSymmAssocCross lp lp a (N b) c) -
          ltN (leftSymmAssocCross lp lp a b (N c)) +
          ltN (ltN (leftSymmAssocCross lp lp a b c)) := by
    have hN' : ∀ u v : A, lp (N u) (N v) = mN (lp (N u) v + lp u (N v) - mN (lp u v)) := hN
    have hN_left : ∀ u : A,
        (lp (N u)).comp (N.restrictScalars K) =
          mN.comp (lp (N u) + (lp u).comp (N.restrictScalars K) - mN.comp (lp u)) := by
      intro u; ext v; simp [lp, mN, hN u v]
    have hN_flip : ∀ u : A,
        (lp.flip (N u)).comp (N.restrictScalars K) =
          mN.comp (lp.flip (N u) + (lp.flip u).comp (N.restrictScalars K) -
            mN.comp (lp.flip u)) := by
      intro u; ext v; simp [lp, mN, hN v u, add_comm]
    let ev (p₀ q₀ : MvPolynomial (Fin 2) K[X])
        (F : A →ₗ[K] PolynomialModule K A) (P : PolynomialModule K A) :=
      evalMapAt K A (Fin 2) p₀ F (evalOnePolyAt K A (Fin 2) q₀ P)
    have hev_mN_arg : ∀ p₀ q₀ F P,
        ev p₀ q₀ F (mN P) = ev p₀ q₀ (F.comp (N.restrictScalars K)) P := by
      intro p₀ q₀ F P
      dsimp only [ev, mN]
      rw [← evalOnePolyAt_map, evalMapAt_comp_left]
    have hev_mN_comp : ∀ p₀ q₀ F P,
        ev p₀ q₀ (mN.comp F) P = ltN (ev p₀ q₀ F P) := by
      intro p₀ q₀ F P
      dsimp only [ev, mN, ltN]
      rw [lTensor_evalMapAt]
    have hev_slot : ∀ (p₀ q₀ : MvPolynomial (Fin 2) K[X])
        (F F_N : A →ₗ[K] PolynomialModule K A) (P_N P_M P_0 P_NN : PolynomialModule K A),
        F_N.comp (N.restrictScalars K) =
          mN.comp (F_N + F.comp (N.restrictScalars K) - mN.comp F) →
        P_NN = mN (P_N + P_M - mN P_0) →
        ev p₀ q₀ (F_N + F.comp (N.restrictScalars K) - mN.comp F) (P_N + P_M - mN P_0) =
          ev p₀ q₀ F P_NN + ev p₀ q₀ F_N P_N + ev p₀ q₀ F_N P_M -
            ltN (ev p₀ q₀ F_N P_0) - ltN (ev p₀ q₀ F P_N) - ltN (ev p₀ q₀ F P_M) +
            ltN (ltN (ev p₀ q₀ F P_0)) := by
      intro p₀ q₀ F F_N P_N P_M P_0 P_NN hFN hPNN
      have hev_add_left : ∀ F₁ F₂ P, ev p₀ q₀ (F₁ + F₂) P = ev p₀ q₀ F₁ P + ev p₀ q₀ F₂ P :=
        fun F₁ F₂ P ↦ evalMapAt_add_left K p₀ F₁ F₂ _
      have hev_sub_left : ∀ F₁ F₂ P, ev p₀ q₀ (F₁ - F₂) P = ev p₀ q₀ F₁ P - ev p₀ q₀ F₂ P :=
        fun F₁ F₂ P ↦ evalMapAt_sub_left K p₀ F₁ F₂ _
      have hev_add_right : ∀ G P₁ P₂, ev p₀ q₀ G (P₁ + P₂) = ev p₀ q₀ G P₁ + ev p₀ q₀ G P₂ := by
        intro G P₁ P₂; simp only [ev, map_add]
      have hev_sub_right : ∀ G P₁ P₂, ev p₀ q₀ G (P₁ - P₂) = ev p₀ q₀ G P₁ - ev p₀ q₀ G P₂ := by
        intro G P₁ P₂; simp only [ev, map_sub]
      have hT1 : ev p₀ q₀ F_N (P_N + P_M - mN P_0) =
          ev p₀ q₀ F_N P_N + ev p₀ q₀ F_N P_M - ltN (ev p₀ q₀ F_N P_0) -
            ltN (ev p₀ q₀ (F.comp (N.restrictScalars K)) P_0) +
            ltN (ltN (ev p₀ q₀ F P_0)) := by
        rw [hev_sub_right, hev_add_right, hev_mN_arg, hFN]
        simp only [LinearMap.comp_sub, LinearMap.comp_add, hev_sub_left, hev_add_left,
          hev_mN_comp]
        abel
      have hT2 : ev p₀ q₀ (F.comp (N.restrictScalars K)) (P_N + P_M - mN P_0) =
          ev p₀ q₀ F P_NN := by
        rw [← hev_mN_arg, ← hPNN]
      have hT3 : ev p₀ q₀ (mN.comp F) (P_N + P_M - mN P_0) =
          ltN (ev p₀ q₀ F P_N) + ltN (ev p₀ q₀ F P_M) -
            ltN (ev p₀ q₀ (F.comp (N.restrictScalars K)) P_0) := by
        rw [hev_sub_right, hev_add_right, hev_mN_comp, hev_mN_comp, hev_mN_comp, hev_mN_arg]
      rw [hev_sub_left, hev_add_left, hT1, hT2, hT3]
      abel
    have h1 := hev_slot (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 0)
      (lp.flip c) (lp.flip (N c)) (lp (N a) b) (lp a (N b)) (lp a b) (lp (N a) (N b))
      (hN_flip c) (hN' a b)
    have h2 := hev_slot (MvPolynomial.X 0) (MvPolynomial.X 1)
      (lp a) (lp (N a)) (lp (N b) c) (lp b (N c)) (lp b c) (lp (N b) (N c))
      (hN_left a) (hN' b c)
    have h3 := hev_slot (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 1)
      (lp.flip c) (lp.flip (N c)) (lp (N b) a) (lp b (N a)) (lp b a) (lp (N b) (N a))
      (hN_flip c) (hN' b a)
    have h4 := hev_slot (MvPolynomial.X 1) (MvPolynomial.X 0)
      (lp b) (lp (N b)) (lp (N a) c) (lp a (N c)) (lp a c) (lp (N a) (N c))
      (hN_left b) (hN' a c)
    dsimp only [ev] at h1 h2 h3 h4
    simp only [leftSymmAssocCross_def, hflip, hleft, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    rw [h1, h2, h3, h4]
    simp only [map_sub]
    abel
  simp only [hid, hS, map_zero, add_zero, sub_self]

/-- **Theorem 4.5** (`\label{thm3.5}`, part 2): The linear deformation generated by a Nijenhuis
operator $N$ on $A$ is trivial. -/
theorem isTrivialLinearDeformation_of_nijenhuis (N : A →ₗ[K[X]] A) (hN : IsNijenhuisOperator N) :
    IsTrivialLinearDeformation (isLinearDeformation_of_nijenhuis N hN) :=
  (isTrivialLinearDeformation_iff_nijenhuis _).mpr ⟨N, hN, rfl⟩

/-- **Corollary 4.6** (part 1): If $N$ is a Nijenhuis operator on a left-symmetric conformal
algebra $(A, \cdot)$, then $(A, \cdot^N)$ is a left-symmetric conformal algebra. -/
@[instance_reducible]
def nijenhuisDeformedAlg (N : A →ₗ[K[X]] A) (hN : IsNijenhuisOperator N) :
    LeftSymmetricConformalAlgebra K A :=
  (nijenhuisBilin N).toLeftSymmetricConformalAlgebra fun a b c ↦
    sub_eq_zero.mp
      (((isLinearDeformation_iff (nijenhuisBilin N)).mp (isLinearDeformation_of_nijenhuis N hN)).2
        a b c)

end Nijenhuis

section NijenhuisHom

/-- **Corollary 4.6** (part 2): If $N$ is a Nijenhuis operator on $(A, \cdot)$, then $N$ is a
homomorphism of left-symmetric conformal algebras from $(A, \cdot^N)$ to $(A, \cdot)$. -/
def nijenhuisHom {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
    [Module K[X] A] [IsScalarTower K K[X] A] [instAlg : LeftSymmetricConformalAlgebra K A]
    (N : A →ₗ[K[X]] A) (hN : IsNijenhuisOperator N) :
    @LeftSymmetricConformalHom K A A _ _ _ _ _ _ _ _ _ (nijenhuisDeformedAlg N hN) instAlg :=
  @LeftSymmetricConformalHom.mk K A A _ _ _ _ _ _ _ _ _
    (nijenhuisDeformedAlg N hN) instAlg N fun a b ↦ (hN a b).symm

end NijenhuisHom

section LieConformalDeformations

section LieDefs

variable {K R : Type*} [CommRing K] [AddCommGroup R] [Module K R]
  [Module K[X] R] [IsScalarTower K K[X] R] [LieConformalAlgebra K R]

/-- The deformed $\lambda$-bracket $[a_\lambda b]_N = [N(a)_\lambda b] + [a_\lambda N(b)] -
N([a_\lambda b])$ associated to $N : R \to_{K[\partial]} R$ on a Lie conformal algebra $R$
(Definition 4.7, equation `\eqref{defi3.7-2}`). -/
def lieNijenhuisBilin (N : R →ₗ[K[X]] R) : LieTwoCochain K R R where
  toBilin :=
    { toFun := fun a ↦
        { toFun := fun b ↦
            LieConformalAlgebra.bracket (N a) b + LieConformalAlgebra.bracket a (N b) -
              PolynomialModule.map K (N.restrictScalars K) (LieConformalAlgebra.bracket a b)
          map_add' := fun _ _ ↦ by simp only [map_add]; abel
          map_smul' := fun _ _ ↦ by
            simp only [RingHom.id_apply, N.map_smul_of_tower, map_smul, smul_add, smul_sub] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          N.map_smul_of_tower, map_smul, smul_add, smul_sub] }
  map_partial_left' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, N.map_smul,
      LieConformalAlgebra.bracket_partial_left, map_neg, PolynomialModule.map_smul,
      Algebra.algebraMap_self, Polynomial.map_id, smul_add, smul_sub, neg_sub]
    abel
  map_partial_right' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, N.map_smul,
      LieConformalAlgebra.bracket_partial_right, map_add, map_sub, polyMap_shiftMul]
  map_skew' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [LieConformalAlgebra.bracket_skew (N a) b, LieConformalAlgebra.bracket_skew a (N b),
      LieConformalAlgebra.bracket_skew a b]
    simp only [map_neg, map_add, map_sub, substNegShift_comp_map]
    abel

@[simp]
theorem lieNijenhuisBilin_apply (N : R →ₗ[K[X]] R) (a b : R) :
    lieNijenhuisBilin N a b =
      LieConformalAlgebra.bracket (N a) b + LieConformalAlgebra.bracket a (N b) -
        PolynomialModule.map K (N.restrictScalars K) (LieConformalAlgebra.bracket a b) := rfl

/-- Definition 4.7 (`\eqref{defi3.7-1}`): A $K[\partial]$-module homomorphism
$N : R \to_{K[\partial]} R$ is a Nijenhuis operator on a Lie conformal algebra $R$ if
$[N(a)_\lambda N(b)] = N([a_\lambda b]_N)$ for all $a, b \in R$. -/
def IsLieNijenhuisOperator (N : R →ₗ[K[X]] R) : Prop :=
  ∀ a b : R,
    LieConformalAlgebra.bracket (N a) (N b) =
      PolynomialModule.map K (N.restrictScalars K) (lieNijenhuisBilin N a b)

/-- The deformed $\lambda$-bracket $[a_\lambda b]^\omega = [a_\lambda b] + t \omega_\lambda(a, b)$
on $R[t]$ over $K[t]$ (Definition 4.8). -/
def lieDeformBilin (ω : LieTwoCochain K R R) :
    DeformSpace K R →ₗ[K[X]] DeformSpace K R →ₗ[K[X]]
      PolynomialModule K[X] (DeformSpace K R) :=
  liftBilin (LieConformalAlgebra.bracket (K := K) (R := R)) +
    (Polynomial.X : K[X]) • liftBilin ω.toBilin

@[simp]
theorem lieDeformBilin_constDeform (ω : LieTwoCochain K R R) (a b : R) :
    lieDeformBilin ω (DeformSpace.constDeform K R a) (DeformSpace.constDeform K R b) =
      liftPolyMod K R (LieConformalAlgebra.bracket a b) +
        (Polynomial.X : K[X]) • liftPolyMod K R (ω a b) := by
  simp [lieDeformBilin]

/-- Definition 4.8: $\omega \in C^2_{\mathrm{Lie}}(R, R)$ generates a linear deformation of the Lie
conformal algebra $R$ if $[a_\lambda b]^\omega = [a_\lambda b] + t \omega_\lambda(a, b)$ defines
a Lie conformal algebra structure on $R[t]$ over $K[t]$. -/
def IsLieLinearDeformation (ω : LieTwoCochain K R R) : Prop :=
  (∀ x y : DeformSpace K R,
    lieDeformBilin ω x y = -substNegShift K[X] (DeformSpace K R) (lieDeformBilin ω y x)) ∧
  (∀ x y z : DeformSpace K R,
    evalMapAt K[X] (DeformSpace K R) (Fin 2) (MvPolynomial.X 0) (lieDeformBilin ω x)
        (evalOnePolyAt K[X] (DeformSpace K R) (Fin 2) (MvPolynomial.X 1)
          (lieDeformBilin ω y z)) =
      evalMapAt K[X] (DeformSpace K R) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
          ((lieDeformBilin ω).flip z)
          (evalOnePolyAt K[X] (DeformSpace K R) (Fin 2) (MvPolynomial.X 0)
            (lieDeformBilin ω x y)) +
        evalMapAt K[X] (DeformSpace K R) (Fin 2) (MvPolynomial.X 1) (lieDeformBilin ω y)
          (evalOnePolyAt K[X] (DeformSpace K R) (Fin 2) (MvPolynomial.X 0)
            (lieDeformBilin ω x z)))

/-- The deformed Lie conformal algebra $(R[t], [\cdot_\lambda\cdot]^\omega)$ over $K[t]$ when
$\omega$ generates a linear deformation of $R$. -/
@[instance_reducible]
def lieDeformedAlg (ω : LieTwoCochain K R R) (hω : IsLieLinearDeformation ω) :
    LieConformalAlgebra K[X] (DeformSpace K R) where
  bracket := (lieDeformBilin ω).restrictScalars K[X]
  bracket_partial_left x y :=
    liftBilin_add_X_smul_partial_left
      (LieConformalAlgebra.bracket_partial_left (K := K)) ω.map_partial_left x y
  bracket_partial_right x y :=
    liftBilin_add_X_smul_partial_right
      (LieConformalAlgebra.bracket_partial_right (K := K)) ω.map_partial_right x y
  bracket_skew := hω.1
  bracket_jacobi := hω.2

end LieDefs

section SubAdjacentProps

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
  [Module K[X] A] [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A]

/-- **Proposition 4.9**: If $\omega \in C^2(A, A)$ generates a linear deformation of a
left-symmetric conformal algebra $A$, then $\tilde{\omega}_\lambda(a, b) = \omega_\lambda(a, b) -
\omega_{-\partial - \lambda}(b, a)$ generates a linear deformation of its sub-adjacent Lie
conformal algebra $g(A)$. -/
theorem IsLinearDeformation.toSubAdjacentLie {ω : LeftSymmTwoCochain K A A}
    (hω : IsLinearDeformation ω) :
    IsLieLinearDeformation ω.toLieTwoCochain := by
  let e : SubAdjacentLie A ≃ₗ[K[X]] A := SubAdjacentLie.equiv K A
  let toA0 : DeformSpace K (SubAdjacentLie A) →ₗ[K[X]] DeformSpace K A :=
    extendPolyLinear ((DeformSpace.constDeform K A).comp (e.toLinearMap.restrictScalars K))
  let fromA0 : DeformSpace K A →ₗ[K[X]] DeformSpace K (SubAdjacentLie A) :=
    extendPolyLinear
      ((DeformSpace.constDeform K (SubAdjacentLie A)).comp (e.symm.toLinearMap.restrictScalars K))
  let toA : DeformSpace K (SubAdjacentLie A) →ₗ[K[X][X]] DeformSpace K A :=
    mkDeformPolyLinear toA0 fun a ↦ by
      simp only [toA0, DeformSpace.polyPoly_X_smul_constDeform, extendPolyLinear_constDeform,
        LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, e.map_smul]
  let fromA : DeformSpace K A →ₗ[K[X][X]] DeformSpace K (SubAdjacentLie A) :=
    mkDeformPolyLinear fromA0 fun a ↦ by
      simp only [fromA0, DeformSpace.polyPoly_X_smul_constDeform, extendPolyLinear_constDeform,
        LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, e.symm.map_smul]
  let eDeform : DeformSpace K (SubAdjacentLie A) ≃ₗ[K[X][X]] DeformSpace K A :=
    { toFun := toA
      invFun := fromA
      left_inv := fun x ↦ sub_eq_zero.mp
        (deformSpace_eq_zero_of_constDeform (fromA0.comp toA0 - LinearMap.id)
          (fun a ↦ by simp [toA0, fromA0]) x)
      right_inv := fun y ↦ sub_eq_zero.mp
        (deformSpace_eq_zero_of_constDeform (toA0.comp fromA0 - LinearMap.id)
          (fun a ↦ by simp [toA0, fromA0]) y)
      map_add' := toA.map_add
      map_smul' := toA.map_smul }
  have heDeform_smul : ∀ (r : K[X]) (w : DeformSpace K (SubAdjacentLie A)),
      eDeform (r • w) = r • eDeform w := fun r w ↦ toA.map_smul_of_tower r w
  let hSymmK : DeformSpace K A →ₗ[K[X]] DeformSpace K (SubAdjacentLie A) :=
    eDeform.symm.toLinearMap.restrictScalars K[X]
  let brDef : DeformSpace K (SubAdjacentLie A) →ₗ[K[X]] DeformSpace K (SubAdjacentLie A) →ₗ[K[X]]
      PolynomialModule K[X] (DeformSpace K (SubAdjacentLie A)) :=
    { toFun := fun u ↦
        { toFun := fun v ↦
            PolynomialModule.map K[X] hSymmK
              (@SubAdjacentLie.subAdjBracket K[X] (DeformSpace K A) _ _ _ _ _
                (deformedLeftSymmAlg ω hω) (eDeform u) (eDeform v))
          map_add' := fun _ _ ↦ by
            rw [map_add, LinearMap.map_add, map_add]
          map_smul' := fun r v ↦ by
            rw [RingHom.id_apply, heDeform_smul r v, LinearMap.map_smul, map_smul] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [map_add, LinearMap.map_add, LinearMap.add_apply, map_add]
      map_smul' := fun r u ↦ LinearMap.ext fun _ ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
        rw [RingHom.id_apply, heDeform_smul r u, LinearMap.map_smul,
          LinearMap.smul_apply, map_smul] }
  have hsubst_lift : ∀ P : PolynomialModule K A,
      liftPolyMod K A (substNegShift K A P) =
        substNegShift K[X] (DeformSpace K A) (liftPolyMod K A P) := by
    intro P
    induction P using PolynomialModule.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single k m =>
      induction k with
      | zero =>
        have h0 : substNegShift K A (PolynomialModule.single K 0 m) =
            PolynomialModule.single K 0 m := by rw [substNegShift_single]; simp
        have h0' : substNegShift K[X] (DeformSpace K A)
            (PolynomialModule.single K[X] 0 (DeformSpace.constDeform K A m)) =
            PolynomialModule.single K[X] 0 (DeformSpace.constDeform K A m) := by
          rw [substNegShift_single]; simp
        simp only [h0, liftPolyMod_single, h0']
      | succ k ih =>
        have hs1 : PolynomialModule.single K (k + 1) m =
            (Polynomial.X : K[X]) • PolynomialModule.single K k m := by
          rw [← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_single,
            one_smul, add_comm]
        have hs2 : PolynomialModule.single K[X] (k + 1) (DeformSpace.constDeform K A m) =
            (Polynomial.X : K[X][X]) •
              PolynomialModule.single K[X] k (DeformSpace.constDeform K A m) := by
          rw [← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_single,
            one_smul, add_comm]
        rw [liftPolyMod_single]
        rw [hs1, substNegShift_X_smul, map_neg, liftPolyMod_shiftMul, ih, hs2,
          substNegShift_X_smul, liftPolyMod_single]
  have hbr_eq : lieDeformBilin ω.toLieTwoCochain = brDef := by
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦
      liftBilin_eq_of_constDeform (F₁ := lieDeformBilin ω.toLieTwoCochain) (F₂ := brDef)
        (fun a b ↦ ?_) u v
    have ha : eDeform (DeformSpace.constDeform K (SubAdjacentLie A) a) =
        DeformSpace.constDeform K A a.val := by
      change toA0 (DeformSpace.constDeform K (SubAdjacentLie A) a) = _
      simp [toA0]; rfl
    have hb : eDeform (DeformSpace.constDeform K (SubAdjacentLie A) b) =
        DeformSpace.constDeform K A b.val := by
      change toA0 (DeformSpace.constDeform K (SubAdjacentLie A) b) = _
      simp [toA0]; rfl
    have hcomp_lift : ∀ P : PolynomialModule K A,
        PolynomialModule.map K[X] hSymmK (liftPolyMod K A P) =
          liftPolyMod K (SubAdjacentLie A)
            (PolynomialModule.map K (e.symm.toLinearMap.restrictScalars K) P) := by
      intro P
      induction P using PolynomialModule.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | single k m =>
        simp only [liftPolyMod_single, PolynomialModule.map_single, LinearMap.coe_restrictScalars]
        congr 1
        change fromA0 (DeformSpace.constDeform K A m) = _
        simp [fromA0]
    dsimp only [brDef, LinearMap.coe_mk, AddHom.coe_mk]
    rw [ha, hb, lieDeformBilin_constDeform, SubAdjacentLie.subAdjBracket_apply]
    change liftPolyMod K (SubAdjacentLie A)
        (PolynomialModule.map K (e.symm.toLinearMap.restrictScalars K)
          (SubAdjacentLie.subAdjBracket K A a.val b.val)) +
      (Polynomial.X : K[X]) • liftPolyMod K (SubAdjacentLie A)
        (PolynomialModule.map K (e.symm.toLinearMap.restrictScalars K)
          (ω a.val b.val - substNegShift K A (ω b.val a.val))) =
      PolynomialModule.map K[X] hSymmK
        (linearDeformBilin ω (DeformSpace.constDeform K A a.val)
            (DeformSpace.constDeform K A b.val) -
          substNegShift K[X] (DeformSpace K A)
            (linearDeformBilin ω (DeformSpace.constDeform K A b.val)
              (DeformSpace.constDeform K A a.val)))
    have hX_map : ∀ P : PolynomialModule K[X] (DeformSpace K A),
        PolynomialModule.map K[X] hSymmK ((Polynomial.X : K[X]) • P) =
          (Polynomial.X : K[X]) • PolynomialModule.map K[X] hSymmK P :=
      fun P ↦ (PolynomialModule.map K[X] hSymmK).map_smul (Polynomial.X : K[X]) P
    rw [linearDeformBilin_constDeform, linearDeformBilin_constDeform, map_add,
      (substNegShift K[X] (DeformSpace K A)).map_smul, map_sub, map_sub,
      ← hsubst_lift, ← hsubst_lift, SubAdjacentLie.subAdjBracket_apply]
    simp only [map_add, map_sub, smul_sub, hX_map, ← hcomp_lift]
    abel
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [hbr_eq]
    dsimp only [brDef, hSymmK, LinearMap.coe_mk, AddHom.coe_mk]
    rw [@SubAdjacentLie.subAdjBracket_skew K[X] (DeformSpace K A) _ _ _ _ _
      (deformedLeftSymmAlg ω hω), map_neg, substNegShift_comp_map]
  · rw [hbr_eq]
    have hlt := congrArg (LinearMap.lTensor (MvPolynomial (Fin 2) K[X]) hSymmK)
      (@SubAdjacentLie.subAdjBracket_jacobi K[X] (DeformSpace K A) _ _ _ _ _
        (deformedLeftSymmAlg ω hω) (eDeform x) (eDeform y) (eDeform z))
    have hF1 : ∀ (u : DeformSpace K (SubAdjacentLie A)) (w : DeformSpace K A),
        PolynomialModule.map K[X] hSymmK
          (@SubAdjacentLie.subAdjBracket K[X] (DeformSpace K A) _ _ _ _ _
            (deformedLeftSymmAlg ω hω) (eDeform u) w) =
          brDef u (eDeform.symm w) := by
      intro u w; simp [brDef, hSymmK]
    have hFflip : ∀ (u : DeformSpace K (SubAdjacentLie A)) (w : DeformSpace K A),
        PolynomialModule.map K[X] hSymmK
          ((@SubAdjacentLie.subAdjBracket K[X] (DeformSpace K A) _ _ _ _ _
            (deformedLeftSymmAlg ω hω)).flip (eDeform u) w) =
          brDef.flip u (eDeform.symm w) := by
      intro u w; simp [brDef, hSymmK]
    rw [map_add] at hlt
    rw [evalMapAt_lTensor K[X] hSymmK eDeform.symm.toLinearMap _ _ _ (hF1 x) _,
        evalOnePolyAt_map K[X] (DeformSpace K A) (Fin 2) eDeform.symm.toLinearMap,
        evalMapAt_lTensor K[X] hSymmK eDeform.symm.toLinearMap _ _ _ (hFflip z) _,
        evalOnePolyAt_map K[X] (DeformSpace K A) (Fin 2) eDeform.symm.toLinearMap,
        evalMapAt_lTensor K[X] hSymmK eDeform.symm.toLinearMap _ _ _ (hF1 y) _,
        evalOnePolyAt_map K[X] (DeformSpace K A) (Fin 2) eDeform.symm.toLinearMap] at hlt
    exact hlt

/-- Transport a $K[\partial]$-linear endomorphism $N : A \to_{K[\partial]} A$ to the
sub-adjacent Lie conformal algebra $g(A)$. -/
def subAdjacentLieEnd (N : A →ₗ[K[X]] A) : SubAdjacentLie A →ₗ[K[X]] SubAdjacentLie A :=
  (SubAdjacentLie.equiv K A).symm.toLinearMap.comp
    (N.comp (SubAdjacentLie.equiv K A).toLinearMap)

omit [Module K A] [IsScalarTower K K[X] A] [LeftSymmetricConformalAlgebra K A] in
@[simp]
theorem subAdjacentLieEnd_apply_val (N : A →ₗ[K[X]] A) (a : SubAdjacentLie A) :
    (subAdjacentLieEnd N a).val = N a.val := rfl

/-- **Proposition 4.10**: If $N$ is a Nijenhuis operator on a left-symmetric conformal algebra
$A$, then $N$ is also a Nijenhuis operator on its sub-adjacent Lie conformal algebra $g(A)$. -/
theorem IsNijenhuisOperator.toSubAdjacentLie {N : A →ₗ[K[X]] A} (hN : IsNijenhuisOperator N) :
    IsLieNijenhuisOperator (subAdjacentLieEnd N) := by
  intro a b
  let eSymm : A →ₗ[K] SubAdjacentLie A :=
    (SubAdjacentLie.equiv K A).symm.toLinearMap.restrictScalars K
  let N_K : A →ₗ[K] A := N.restrictScalars K
  have hcomm : ∀ P : PolynomialModule K A,
      PolynomialModule.map K ((subAdjacentLieEnd N).restrictScalars K)
          (PolynomialModule.map K eSymm P) =
        PolynomialModule.map K eSymm (PolynomialModule.map K N_K P) := by
    intro P
    induction P using PolynomialModule.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | single k m => simp only [PolynomialModule.map_single]; rfl
  have hinner :
      SubAdjacentLie.subAdjBracket K A (N a.val) (N b.val) =
        PolynomialModule.map K N_K
          (SubAdjacentLie.subAdjBracket K A (N a.val) b.val +
            SubAdjacentLie.subAdjBracket K A a.val (N b.val) -
            PolynomialModule.map K N_K (SubAdjacentLie.subAdjBracket K A a.val b.val)) := by
    have hNaNb := hN a.val b.val
    have hNbNa := hN b.val a.val
    simp only [nijenhuisBilin_apply, leftSymmCoboundaryOne_apply] at hNaNb hNbNa
    dsimp only [N_K]
    simp only [SubAdjacentLie.subAdjBracket_apply, hNaNb, hNbNa,
      substNegShift_comp_map, map_add, map_sub]
    abel
  change PolynomialModule.map K eSymm (SubAdjacentLie.subAdjBracket K A (N a.val) (N b.val)) =
    PolynomialModule.map K ((subAdjacentLieEnd N).restrictScalars K)
      (PolynomialModule.map K eSymm (SubAdjacentLie.subAdjBracket K A (N a.val) b.val) +
        PolynomialModule.map K eSymm (SubAdjacentLie.subAdjBracket K A a.val (N b.val)) -
        PolynomialModule.map K ((subAdjacentLieEnd N).restrictScalars K)
          (PolynomialModule.map K eSymm (SubAdjacentLie.subAdjBracket K A a.val b.val)))
  simp only [hinner, map_add, map_sub, hcomm]

end SubAdjacentProps

end LieConformalDeformations

end Papers.arxiv_2210_00466
