module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "Brauer's Group
   Equivariant Neural Networks", arXiv:2212.08630 (v1), https://arxiv.org/abs/2212.08630.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Papers.arxiv_2212_08630.BrauerArgument
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Feature-Augmented Representations and Hom-Space Factorization

This module formalizes the general feature-space construction and hom-space factorization from
Section 7.1 (Eq. (38)) of Edward Pearce-Crump, *"Brauer's Group Equivariant Neural Networks"*
(`arXiv:2212.08630v1`), together with generic lifting lemmas for feature diagram homomorphisms
and matrices.

## Main declarations

* `Papers.arxiv_2212_08630.intertwiningMapCongr`: transport of `Representation.IntertwiningMap`
  along definitional or propositional representation equalities.
* `Papers.arxiv_2212_08630.featureTensorRep`, `Papers.arxiv_2212_08630.featureTensorStdBasis`,
  `Papers.arxiv_2212_08630.toFeatureTensorMatrix`,
  `Papers.arxiv_2212_08630.featureMatrixUnit`: feature-augmented tensor-power representations
  `V^{⊗ k} ⊗ ℝ^{d_k}`, product standard bases, matrix isomorphisms, and feature matrix units
  `E_{I,i,J,j}` (`E_{I,J} ⊗ₖ E_{i,j}`).
* `Papers.arxiv_2212_08630.featureUnitHom`, `Papers.arxiv_2212_08630.featureTensorHom`,
  `Papers.arxiv_2212_08630.intertwiningMapTprodTrivialEquiv`,
  `Papers.arxiv_2212_08630.intertwiningMapFeatureEquiv`,
  `Papers.arxiv_2212_08630.intertwiningMapFeatureTensorEquiv`: general hom-feature factorization
  `Hom_G(V₁ ⊗ ℝ^{d_k}, V₂ ⊗ ℝ^{d_l}) ≃ₗ[ℝ] Hom_G(V₁, V₂) ⊗ Hom(ℝ^{d_k}, ℝ^{d_l})`.
* `Papers.arxiv_2212_08630.span_featureDiagramHom_eq_of_span`,
  `Papers.arxiv_2212_08630.span_featureDiagramMatrix_eq_of_span`,
  `Papers.arxiv_2212_08630.linearIndependent_featureDiagramHom_of_linearIndependent`: generic
  spanning and linear-independence lifts from tensor-power hom spaces to feature-augmented ones.

## Source correspondence

* Section 7.1 (Eq. (38)) of `arXiv:2212.08630v1`: `featureTensorRep`,
  `featureTensorStdBasis`, `toFeatureTensorMatrix`, `featureMatrixUnit`,
  `intertwiningMapTprodTrivialEquiv`, `intertwiningMapFeatureEquiv`,
  `intertwiningMapFeatureTensorEquiv`.
-/

public section

namespace Papers.arxiv_2212_08630

open Matrix Module
open scoped TensorProduct

/-- Transport a `Representation.IntertwiningMap` along representation equalities `ρ₁ = ρ₁'` and
`ρ₂ = ρ₂'`. -/
noncomputable def intertwiningMapCongr {G V₁ V₂ : Type*} [Monoid G]
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {ρ₁ ρ₁' : Representation ℝ G V₁} {ρ₂ ρ₂' : Representation ℝ G V₂}
    (h₁ : ρ₁ = ρ₁') (h₂ : ρ₂ = ρ₂') :
    Representation.IntertwiningMap ρ₁ ρ₂ ≃ₗ[ℝ] Representation.IntertwiningMap ρ₁' ρ₂' where
  toFun f := LinearMap.intertwiningMap_of_isIntertwiningMap ρ₁' ρ₂' f.toLinearMap
    (h₁ ▸ h₂ ▸ fun g v ↦ Representation.IntertwiningMap.isIntertwining ρ₁ ρ₂ f g v)
  invFun g := LinearMap.intertwiningMap_of_isIntertwiningMap ρ₁ ρ₂ g.toLinearMap
    (h₁.symm ▸ h₂.symm ▸ fun h v ↦ Representation.IntertwiningMap.isIntertwining ρ₁' ρ₂' g h v)
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

@[simp]
theorem toLinearMap_intertwiningMapCongr {G V₁ V₂ : Type*} [Monoid G]
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {ρ₁ ρ₁' : Representation ℝ G V₁} {ρ₂ ρ₂' : Representation ℝ G V₂}
    (h₁ : ρ₁ = ρ₁') (h₂ : ρ₂ = ρ₂') (f : Representation.IntertwiningMap ρ₁ ρ₂) :
    (intertwiningMapCongr h₁ h₂ f).toLinearMap = f.toLinearMap := by rfl

@[simp]
theorem intertwiningMapCongr_symm_comp {G V₁ V₂ : Type*} [Monoid G]
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {ρ₁ ρ₁' : Representation ℝ G V₁} {ρ₂ ρ₂' : Representation ℝ G V₂}
    (h₁ : ρ₁ = ρ₁') (h₂ : ρ₂ = ρ₂') (x : Representation.IntertwiningMap ρ₁' ρ₂') :
    intertwiningMapCongr h₁ h₂ (intertwiningMapCongr h₁.symm h₂.symm x) = x := by ext; rfl

/-- Feature-augmented representation `(ρ.tensorPower k).tprod (Representation.trivial ℝ G _)` on
`(⨂[ℝ]^k V) ⊗[ℝ] (Fin d → ℝ)`, where `G` acts trivially on the `d`-dimensional feature space. -/
noncomputable def featureTensorRep {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ G V) (k d : ℕ) :
    Representation ℝ G ((⨂[ℝ]^k V) ⊗[ℝ] (Fin d → ℝ)) :=
  (ρ.tensorPower k).tprod (Representation.trivial ℝ G (Fin d → ℝ))

theorem featureTensorRep_def {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ G V) (k d : ℕ) :
    featureTensorRep ρ k d =
      (ρ.tensorPower k).tprod (Representation.trivial ℝ G (Fin d → ℝ)) := by rfl

theorem featureTensorRep_apply {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ G V) (k d : ℕ) (g : G) :
    featureTensorRep ρ k d g = TensorProduct.map (ρ.tensorPower k g) LinearMap.id := by rfl

@[simp]
theorem featureTensorRep_tmul {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ G V) (k d : ℕ) (g : G) (x : ⨂[ℝ]^k V) (y : Fin d → ℝ) :
    featureTensorRep ρ k d g (x ⊗ₜ[ℝ] y) = (ρ.tensorPower k g x) ⊗ₜ[ℝ] y := by rfl

/-- Product basis of `(⨂[ℝ]^k (ι → ℝ)) ⊗[ℝ] (Fin d → ℝ)` combining `tensorStdBasis ι k` with
`Pi.basisFun ℝ (Fin d)`. -/
noncomputable def featureTensorStdBasis (ι : Type*) [Fintype ι] (k d : ℕ) :
    Module.Basis ((Fin k → ι) × Fin d) ℝ ((⨂[ℝ]^k (ι → ℝ)) ⊗[ℝ] (Fin d → ℝ)) :=
  (tensorStdBasis ι k).tensorProduct (Pi.basisFun ℝ (Fin d))

theorem featureTensorStdBasis_def (ι : Type*) [Fintype ι] (k d : ℕ) :
    featureTensorStdBasis ι k d =
      (tensorStdBasis ι k).tensorProduct (Pi.basisFun ℝ (Fin d)) := by rfl

@[simp]
theorem featureTensorStdBasis_apply (ι : Type*) [Fintype ι] (k d : ℕ)
    (I : Fin k → ι) (j : Fin d) :
    featureTensorStdBasis ι k d (I, j) = tensorStdBasis ι k I ⊗ₜ[ℝ] Pi.single j (1 : ℝ) := by
  classical rw [featureTensorStdBasis_def, Module.Basis.tensorProduct_apply, Pi.basisFun_apply]

@[simp]
theorem featureTensorStdBasis_repr_tmul (ι : Type*) [Fintype ι] (k d : ℕ)
    (x : ⨂[ℝ]^k (ι → ℝ)) (y : Fin d → ℝ) (I : Fin k → ι) (j : Fin d) :
    (featureTensorStdBasis ι k d).repr (x ⊗ₜ[ℝ] y) (I, j) =
      (tensorStdBasis ι k).repr x I * y j := by
  rw [featureTensorStdBasis_def, Module.Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr,
    smul_eq_mul, mul_comm]

/-- Matrix representation isomorphism for linear maps between feature-augmented tensor powers. -/
noncomputable def toFeatureTensorMatrix (ι : Type*) [Fintype ι] [DecidableEq ι]
    (k l d_k d_l : ℕ) :
    (((⨂[ℝ]^k (ι → ℝ)) ⊗[ℝ] (Fin d_k → ℝ)) →ₗ[ℝ]
      ((⨂[ℝ]^l (ι → ℝ)) ⊗[ℝ] (Fin d_l → ℝ))) ≃ₗ[ℝ]
    Matrix ((Fin l → ι) × Fin d_l) ((Fin k → ι) × Fin d_k) ℝ :=
  LinearMap.toMatrix (featureTensorStdBasis ι k d_k) (featureTensorStdBasis ι l d_l)

theorem toFeatureTensorMatrix_def (ι : Type*) [Fintype ι] [DecidableEq ι] (k l d_k d_l : ℕ) :
    toFeatureTensorMatrix ι k l d_k d_l =
      LinearMap.toMatrix (featureTensorStdBasis ι k d_k) (featureTensorStdBasis ι l d_l) := by rfl

@[simp]
theorem toFeatureTensorMatrix_apply (ι : Type*) [Fintype ι] [DecidableEq ι] (k l d_k d_l : ℕ)
    (φ : ((⨂[ℝ]^k (ι → ℝ)) ⊗[ℝ] (Fin d_k → ℝ)) →ₗ[ℝ]
      ((⨂[ℝ]^l (ι → ℝ)) ⊗[ℝ] (Fin d_l → ℝ)))
    (p : (Fin l → ι) × Fin d_l) (q : (Fin k → ι) × Fin d_k) :
    toFeatureTensorMatrix ι k l d_k d_l φ p q =
      (featureTensorStdBasis ι l d_l).repr (φ (featureTensorStdBasis ι k d_k q)) p := by
  rw [toFeatureTensorMatrix_def]; exact LinearMap.toMatrix_apply _ _ φ p q

@[simp]
theorem toFeatureTensorMatrix_symm_apply (ι : Type*) [Fintype ι] [DecidableEq ι]
    (k l d_k d_l : ℕ) (M : Matrix ((Fin l → ι) × Fin d_l) ((Fin k → ι) × Fin d_k) ℝ) :
    (toFeatureTensorMatrix ι k l d_k d_l).symm M =
      Matrix.toLin (featureTensorStdBasis ι k d_k) (featureTensorStdBasis ι l d_l) M := by
  rw [toFeatureTensorMatrix_def, LinearMap.toMatrix_symm]

theorem toFeatureTensorMatrix_tensorProduct_map (ι : Type*) [Fintype ι] [DecidableEq ι]
    (k l d_k d_l : ℕ) (φ : (⨂[ℝ]^k (ι → ℝ)) →ₗ[ℝ] (⨂[ℝ]^l (ι → ℝ)))
    (ψ : (Fin d_k → ℝ) →ₗ[ℝ] (Fin d_l → ℝ)) :
    toFeatureTensorMatrix ι k l d_k d_l (TensorProduct.map φ ψ) =
      Matrix.kroneckerMap (· * ·) (toTensorMatrix ι k l φ)
        (LinearMap.toMatrix (Pi.basisFun ℝ (Fin d_k)) (Pi.basisFun ℝ (Fin d_l)) ψ) := by
  rw [toFeatureTensorMatrix_def, featureTensorStdBasis_def, featureTensorStdBasis_def,
    toTensorMatrix_def]
  exact TensorProduct.toMatrix_map (tensorStdBasis ι k) (Pi.basisFun ℝ (Fin d_k))
    (tensorStdBasis ι l) (Pi.basisFun ℝ (Fin d_l)) φ ψ

/-- Feature matrix unit `E_{I, i, J, j}` with `1` at `((I, i), (J, j))` and `0` elsewhere. -/
def featureMatrixUnit {ι : Type*} [DecidableEq ι] {k l d_k d_l : ℕ}
    (I : Fin l → ι) (i : Fin d_l) (J : Fin k → ι) (j : Fin d_k) :
    Matrix ((Fin l → ι) × Fin d_l) ((Fin k → ι) × Fin d_k) ℝ :=
  matrixUnit (I, i) (J, j)

theorem featureMatrixUnit_def {ι : Type*} [DecidableEq ι] {k l d_k d_l : ℕ}
    (I : Fin l → ι) (i : Fin d_l) (J : Fin k → ι) (j : Fin d_k) :
    featureMatrixUnit (d_k := d_k) (d_l := d_l) I i J j = matrixUnit (I, i) (J, j) := by rfl

@[simp]
theorem featureMatrixUnit_apply {ι : Type*} [DecidableEq ι] {k l d_k d_l : ℕ}
    (I I' : Fin l → ι) (i i' : Fin d_l) (J J' : Fin k → ι) (j j' : Fin d_k) :
    featureMatrixUnit I i J j (I', i') (J', j') =
      if I = I' ∧ i = i' ∧ J = J' ∧ j = j' then 1 else 0 := by
  simp only [featureMatrixUnit_def, matrixUnit_apply, Prod.mk.injEq, and_assoc]

theorem featureMatrixUnit_eq_kronecker {ι : Type*} [DecidableEq ι] {k l d_k d_l : ℕ}
    (I : Fin l → ι) (i : Fin d_l) (J : Fin k → ι) (j : Fin d_k) :
    featureMatrixUnit (d_k := d_k) (d_l := d_l) I i J j =
      Matrix.kroneckerMap (· * ·) (matrixUnit I J) (matrixUnit i j) := by
  rw [featureMatrixUnit_def, matrixUnit_def, matrixUnit_def, matrixUnit_def]
  simpa [Matrix.kronecker] using (Matrix.single_kronecker_single I J i j (1 : ℝ) (1 : ℝ)).symm

/-- Kronecker-product expansion of a matrix-unit linear combination with `matrixUnit i j`. -/
theorem kronecker_sum_matrixUnit {α β γ δ : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (c : α → β → ℝ) (i : γ) (j : δ) :
    Matrix.kroneckerMap (· * ·)
        (∑ I : α, ∑ J : β, c I J • matrixUnit I J) (matrixUnit i j) =
      ∑ I : α, ∑ J : β, c I J • matrixUnit (I, i) (J, j) := by
  ext ⟨I', i'⟩ ⟨J', j'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, matrixUnit_apply,
    Prod.mk.injEq, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_and]
  by_cases hij : i = i' ∧ j = j' <;> simp [hij]

/-- Trivial-representation intertwining map on feature spaces `(Fin d_k → ℝ) → (Fin d_l → ℝ)`
represented by `matrixUnit i j`. -/
noncomputable def featureUnitHom {G : Type*} [Monoid G] (d_k d_l : ℕ)
    (i : Fin d_l) (j : Fin d_k) :
    Representation.IntertwiningMap
      (Representation.trivial ℝ G (Fin d_k → ℝ))
      (Representation.trivial ℝ G (Fin d_l → ℝ)) where
  toLinearMap := Matrix.toLin (Pi.basisFun ℝ (Fin d_k)) (Pi.basisFun ℝ (Fin d_l)) (matrixUnit i j)
  isIntertwining' _ := by ext; simp

@[simp]
theorem featureUnitHom_apply {G : Type*} [Monoid G] (d_k d_l : ℕ)
    (i : Fin d_l) (j : Fin d_k) (w : Fin d_k → ℝ) :
    featureUnitHom (G := G) d_k d_l i j w = w j • Pi.single i (1 : ℝ) := by
  change Matrix.toLin (Pi.basisFun ℝ (Fin d_k)) (Pi.basisFun ℝ (Fin d_l)) (matrixUnit i j) w = _
  rw [Matrix.toLin_apply, Finset.sum_eq_single i]
  · simp [matrixUnit_apply, Matrix.mulVec, dotProduct, Pi.basisFun_apply]
  · intro i' _ hi'; simp [matrixUnit_apply, Matrix.mulVec, dotProduct, hi'.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp]
theorem toMatrix_featureUnitHom {G : Type*} [Monoid G] (d_k d_l : ℕ)
    (i : Fin d_l) (j : Fin d_k) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin d_k)) (Pi.basisFun ℝ (Fin d_l))
        (featureUnitHom (G := G) d_k d_l i j).toLinearMap =
      matrixUnit i j :=
  LinearMap.toMatrix_toLin _ _ _

private def featureProjLeft {V₂ : Type*} [AddCommGroup V₂] [Module ℝ V₂] {d_l : ℕ}
    (i : Fin d_l) : (V₂ ⊗[ℝ] (Fin d_l → ℝ)) →ₗ[ℝ] V₂ :=
  (TensorProduct.rid ℝ V₂).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.id : V₂ →ₗ[ℝ] V₂) (LinearMap.proj i)

@[simp]
private theorem featureProjLeft_tmul {V₂ : Type*} [AddCommGroup V₂] [Module ℝ V₂] {d_l : ℕ}
    (i : Fin d_l) (v : V₂) (u : Fin d_l → ℝ) :
    featureProjLeft i (v ⊗ₜ[ℝ] u) = u i • v := by simp [featureProjLeft]

/-- General hom-feature factorization: `Hom_G(V₁ ⊗ ℝ^{d_k}, V₂ ⊗ ℝ^{d_l})` is canonically
`ℝ`-linearly isomorphic to `Fin d_l → Fin d_k → Hom_G(V₁, V₂)` whenever `G` acts trivially on
the feature spaces. -/
noncomputable def intertwiningMapTprodTrivialEquiv {G V₁ V₂ : Type*} [Monoid G]
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    (ρ₁ : Representation ℝ G V₁) (ρ₂ : Representation ℝ G V₂) (d_k d_l : ℕ) :
    Representation.IntertwiningMap
        (ρ₁.tprod (Representation.trivial ℝ G (Fin d_k → ℝ)))
        (ρ₂.tprod (Representation.trivial ℝ G (Fin d_l → ℝ))) ≃ₗ[ℝ]
      (Fin d_l → Fin d_k → Representation.IntertwiningMap ρ₁ ρ₂) where
  toFun F i j :=
    { toLinearMap := featureProjLeft i ∘ₗ F.toLinearMap ∘ₗ
        (TensorProduct.mk ℝ V₁ (Fin d_k → ℝ)).flip (Pi.single j (1 : ℝ))
      isIntertwining' g := by
        have hnat : featureProjLeft i ∘ₗ
            ((ρ₂.tprod (Representation.trivial ℝ G (Fin d_l → ℝ))) g) =
            ρ₂ g ∘ₗ featureProjLeft i := by ext v₂ u; simp
        ext v
        have hF := congrArg (featureProjLeft i)
          (Representation.IntertwiningMap.isIntertwining _ _ F g (v ⊗ₜ[ℝ] Pi.single j 1))
        have hL := LinearMap.congr_fun hnat (F (v ⊗ₜ[ℝ] Pi.single j 1))
        simpa [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
          Representation.IntertwiningMap.toLinearMap_apply] using hF.trans hL }
  invFun M := ∑ i : Fin d_l, ∑ j : Fin d_k, (M i j).tensor (featureUnitHom d_k d_l i j)
  left_inv F := by
    refine Representation.IntertwiningMap.ext (TensorProduct.ext' fun v w ↦ ?_)
    have hw : (∑ j : Fin d_k, w j • (v ⊗ₜ[ℝ] Pi.single j (1 : ℝ))) = v ⊗ₜ[ℝ] w := by
      simp_rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum]
      congr 1; simpa [Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin d_k)).sum_repr w
    have hswap : ∀ z : V₂ ⊗[ℝ] (Fin d_l → ℝ),
        (∑ i : Fin d_l, featureProjLeft i z ⊗ₜ[ℝ] Pi.single i (1 : ℝ)) = z := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul v₂ u =>
        simp_rw [featureProjLeft_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
        congr 1; simpa [Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin d_l)).sum_repr u
      | add z₁ z₂ hz₁ hz₂ =>
        simp [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hz₁, hz₂]
    simp only [Representation.IntertwiningMap.toLinearMap_sum, LinearMap.sum_apply]
    change (∑ i : Fin d_l, ∑ j : Fin d_k,
        featureProjLeft i (F (v ⊗ₜ[ℝ] Pi.single j 1)) ⊗ₜ[ℝ]
          featureUnitHom (G := G) d_k d_l i j w) = F (v ⊗ₜ[ℝ] w)
    simp_rw [featureUnitHom_apply]
    calc
      (∑ i : Fin d_l, ∑ j : Fin d_k,
          featureProjLeft i (F (v ⊗ₜ[ℝ] Pi.single j 1)) ⊗ₜ[ℝ] (w j • Pi.single i 1))
        = ∑ i : Fin d_l, featureProjLeft i
            (F (∑ j : Fin d_k, w j • (v ⊗ₜ[ℝ] Pi.single j 1))) ⊗ₜ[ℝ] Pi.single i 1 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_sum, map_sum, TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, map_smul, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
      _ = F (v ⊗ₜ[ℝ] w) := by rw [hw, hswap]
  right_inv M := by
    ext i₀ j₀ v
    change featureProjLeft i₀
      ((∑ i : Fin d_l, ∑ j : Fin d_k, (M i j).tensor (featureUnitHom d_k d_l i j))
        (v ⊗ₜ[ℝ] Pi.single j₀ (1 : ℝ))) = M i₀ j₀ v
    simp [Representation.IntertwiningMap.sum_apply, apply_ite, Pi.single_apply, eq_comm]
  map_add' F₁ F₂ := by ext i j v; simp [map_add]
  map_smul' c F := by ext i j v; simp [map_smul]

@[simp]
theorem intertwiningMapTprodTrivialEquiv_symm_apply {G V₁ V₂ : Type*} [Monoid G]
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    (ρ₁ : Representation ℝ G V₁) (ρ₂ : Representation ℝ G V₂) (d_k d_l : ℕ)
    (M : Fin d_l → Fin d_k → Representation.IntertwiningMap ρ₁ ρ₂) :
    (intertwiningMapTprodTrivialEquiv ρ₁ ρ₂ d_k d_l).symm M =
      ∑ i : Fin d_l, ∑ j : Fin d_k, (M i j).tensor (featureUnitHom d_k d_l i j) := by rfl

/-- Embed `f : Hom_G(V^{⊗ k}, V^{⊗ l})` into the `(i, j)`-th feature block of
`Hom_G(V^{⊗ k} ⊗ ℝ^{d_k}, V^{⊗ l} ⊗ ℝ^{d_l})`. -/
noncomputable def featureTensorHom {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ G V) (k l d_k d_l : ℕ) (i : Fin d_l) (j : Fin d_k) :
    Representation.IntertwiningMap (ρ.tensorPower k) (ρ.tensorPower l) →ₗ[ℝ]
      Representation.IntertwiningMap (featureTensorRep ρ k d_k) (featureTensorRep ρ l d_l) where
  toFun f := intertwiningMapCongr (featureTensorRep_def ρ k d_k).symm
    (featureTensorRep_def ρ l d_l).symm (f.tensor (featureUnitHom d_k d_l i j))
  map_add' _ _ := by
    apply Representation.IntertwiningMap.ext; apply TensorProduct.ext'; intro _ _; simp
  map_smul' _ _ := by
    apply Representation.IntertwiningMap.ext; apply TensorProduct.ext'; intro _ _; simp

@[simp]
theorem toLinearMap_featureTensorHom {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ G V) (k l d_k d_l : ℕ) (i : Fin d_l) (j : Fin d_k)
    (f : Representation.IntertwiningMap (ρ.tensorPower k) (ρ.tensorPower l)) :
    (featureTensorHom ρ k l d_k d_l i j f).toLinearMap =
      TensorProduct.map f.toLinearMap (featureUnitHom (G := G) d_k d_l i j).toLinearMap := by rfl

/-- General hom-feature factorization specialized to `featureTensorRep ρ k d_k` and
`featureTensorRep ρ l d_l`. -/
noncomputable def intertwiningMapFeatureEquiv {G V : Type*} [Monoid G]
    [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ G V) (k l d_k d_l : ℕ) :
    Representation.IntertwiningMap (featureTensorRep ρ k d_k) (featureTensorRep ρ l d_l) ≃ₗ[ℝ]
      (Fin d_l → Fin d_k →
        Representation.IntertwiningMap (ρ.tensorPower k) (ρ.tensorPower l)) :=
  (intertwiningMapCongr (featureTensorRep_def ρ k d_k) (featureTensorRep_def ρ l d_l)).trans
    (intertwiningMapTprodTrivialEquiv (ρ.tensorPower k) (ρ.tensorPower l) d_k d_l)

@[simp]
theorem intertwiningMapFeatureEquiv_symm_apply {G V : Type*} [Monoid G]
    [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ G V) (k l d_k d_l : ℕ)
    (M : Fin d_l → Fin d_k →
      Representation.IntertwiningMap (ρ.tensorPower k) (ρ.tensorPower l)) :
    (intertwiningMapFeatureEquiv ρ k l d_k d_l).symm M =
      ∑ i : Fin d_l, ∑ j : Fin d_k, featureTensorHom ρ k l d_k d_l i j (M i j) := by
  apply Representation.IntertwiningMap.ext
  change (∑ i : Fin d_l, ∑ j : Fin d_k, (M i j).tensor (featureUnitHom d_k d_l i j)).toLinearMap =
    (∑ i : Fin d_l, ∑ j : Fin d_k, featureTensorHom ρ k l d_k d_l i j (M i j)).toLinearMap
  simp_rw [Representation.IntertwiningMap.toLinearMap_sum]; rfl

@[simp]
theorem intertwiningMapFeatureEquiv_featureTensorHom {G V : Type*} [Monoid G]
    [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ G V) (k l d_k d_l : ℕ)
    (f : Representation.IntertwiningMap (ρ.tensorPower k) (ρ.tensorPower l))
    (i : Fin d_l) (j : Fin d_k) (i' : Fin d_l) (j' : Fin d_k) :
    intertwiningMapFeatureEquiv ρ k l d_k d_l (featureTensorHom ρ k l d_k d_l i j f) i' j' =
      if i' = i ∧ j' = j then f else 0 := by
  apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v
  have hval : ((intertwiningMapFeatureEquiv ρ k l d_k d_l
      (featureTensorHom ρ k l d_k d_l i j f) i' j').toLinearMap) v =
      featureProjLeft i'
        (f v ⊗ₜ[ℝ] featureUnitHom (G := G) d_k d_l i j (Pi.single j' 1)) := rfl
  rw [hval, featureUnitHom_apply, featureProjLeft_tmul, Pi.single_apply]
  by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj, Ne.symm]

private noncomputable def featureLinBasis (d_k d_l : ℕ) :
    Module.Basis (Fin d_l × Fin d_k) ℝ ((Fin d_k → ℝ) →ₗ[ℝ] (Fin d_l → ℝ)) :=
  (matrixUnitBasis (Fin d_l) (Fin d_k)).map
    (LinearMap.toMatrix (Pi.basisFun ℝ (Fin d_k)) (Pi.basisFun ℝ (Fin d_l))).symm

private theorem featureLinBasis_apply {G : Type*} [Monoid G] (d_k d_l : ℕ)
    (i : Fin d_l) (j : Fin d_k) :
    featureLinBasis d_k d_l (i, j) = (featureUnitHom (G := G) d_k d_l i j).toLinearMap := by
  rw [featureLinBasis, Module.Basis.map_apply, matrixUnitBasis_apply, LinearMap.toMatrix_symm]; rfl

/-- Tensor-product form of the hom-feature factorization:
`Hom_G(V^{⊗ k} ⊗ ℝ^{d_k}, V^{⊗ l} ⊗ ℝ^{d_l}) ≃ₗ[ℝ]
Hom_G(V^{⊗ k}, V^{⊗ l}) ⊗ Hom(ℝ^{d_k}, ℝ^{d_l})`. -/
noncomputable def intertwiningMapFeatureTensorEquiv {G V : Type*} [Monoid G]
    [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ G V) (k l d_k d_l : ℕ) :
    Representation.IntertwiningMap (featureTensorRep ρ k d_k) (featureTensorRep ρ l d_l) ≃ₗ[ℝ]
      Representation.IntertwiningMap (ρ.tensorPower k) (ρ.tensorPower l) ⊗[ℝ]
        ((Fin d_k → ℝ) →ₗ[ℝ] (Fin d_l → ℝ)) :=
  let eTensor :=
    (TensorProduct.equivFinsuppOfBasisRight
      (M := Representation.IntertwiningMap (ρ.tensorPower k) (ρ.tensorPower l))
      (featureLinBasis d_k d_l)).trans
      ((Finsupp.linearEquivFunOnFinite ℝ _ (Fin d_l × Fin d_k)).trans
        (LinearEquiv.curry ℝ _ (Fin d_l) (Fin d_k)))
  (intertwiningMapFeatureEquiv ρ k l d_k d_l).trans eTensor.symm

@[simp]
theorem toLinearMap_intertwiningMapFeatureTensorEquiv_symm_tmul {G V : Type*} [Monoid G]
    [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ G V) (k l d_k d_l : ℕ)
    (f : Representation.IntertwiningMap (ρ.tensorPower k) (ρ.tensorPower l))
    (ψ : (Fin d_k → ℝ) →ₗ[ℝ] (Fin d_l → ℝ)) :
    ((intertwiningMapFeatureTensorEquiv ρ k l d_k d_l).symm (f ⊗ₜ[ℝ] ψ)).toLinearMap =
      TensorProduct.map f.toLinearMap ψ := by
  have hbasis : ∀ (i : Fin d_l) (j : Fin d_k),
      ((intertwiningMapFeatureTensorEquiv ρ k l d_k d_l).symm
        (f ⊗ₜ[ℝ] featureLinBasis d_k d_l (i, j))).toLinearMap =
      TensorProduct.map f.toLinearMap (featureLinBasis d_k d_l (i, j)) := fun i j ↦ by
    have hfun : ∀ i' j',
        (TensorProduct.equivFinsuppOfBasisRight (featureLinBasis d_k d_l)
          (f ⊗ₜ[ℝ] featureLinBasis d_k d_l (i, j))) (i', j') =
          if i' = i ∧ j' = j then f else 0 := fun i' j' ↦ by
      by_cases hi : i' = i <;> by_cases hj : j' = j <;>
        simp [hi, hj, Module.Basis.repr_self]
    dsimp only [intertwiningMapFeatureTensorEquiv, LinearEquiv.symm_trans_apply,
      LinearEquiv.symm_symm, LinearEquiv.trans_apply]
    change ((intertwiningMapFeatureEquiv ρ k l d_k d_l).symm
      (fun i' j' ↦ (TensorProduct.equivFinsuppOfBasisRight (featureLinBasis d_k d_l)
        (f ⊗ₜ[ℝ] featureLinBasis d_k d_l (i, j))) (i', j'))).toLinearMap = _
    simp_rw [hfun]
    rw [intertwiningMapFeatureEquiv_symm_apply, Representation.IntertwiningMap.toLinearMap_sum]
    simp only [featureLinBasis_apply (G := G)]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [hj']
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro i' _ hi'; simp [hi']
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [← (featureLinBasis d_k d_l).sum_repr ψ]
  apply TensorProduct.ext; apply LinearMap.ext; intro v; apply LinearMap.ext; intro w
  simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul,
    Representation.IntertwiningMap.toLinearMap_sum,
    Representation.IntertwiningMap.toLinearMap_smul]
  change (∑ p : Fin d_l × Fin d_k, (featureLinBasis d_k d_l).repr ψ p •
      ((intertwiningMapFeatureTensorEquiv ρ k l d_k d_l).symm
        (f ⊗ₜ[ℝ] featureLinBasis d_k d_l p)).toLinearMap) (v ⊗ₜ[ℝ] w) =
    TensorProduct.map f.toLinearMap
      (∑ p : Fin d_l × Fin d_k, (featureLinBasis d_k d_l).repr ψ p • featureLinBasis d_k d_l p)
      (v ⊗ₜ[ℝ] w)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
    TensorProduct.tmul_sum, TensorProduct.tmul_smul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hbasis p.1 p.2, TensorProduct.map_tmul]

/-- Lift a spanning family of tensor-power intertwining maps to the feature-augmented space
`Hom_G(V^{⊗ k} ⊗ ℝ^{d_k}, V^{⊗ l} ⊗ ℝ^{d_l})`. -/
theorem span_featureDiagramHom_eq_of_span {G V D : Type*} [Monoid G]
    [AddCommGroup V] [Module ℝ V] {ρ : Representation ℝ G V} {k l d_k d_l : ℕ}
    {ρk : Representation ℝ G (⨂[ℝ]^k V)} {ρl : Representation ℝ G (⨂[ℝ]^l V)}
    (hk : ρk = ρ.tensorPower k) (hl : ρl = ρ.tensorPower l)
    (homs : D → Representation.IntertwiningMap ρk ρl)
    (hspan : Submodule.span ℝ (Set.range homs) = ⊤) :
    Submodule.span ℝ (Set.range fun p : D × Fin d_l × Fin d_k ↦
      featureTensorHom ρ k l d_k d_l p.2.1 p.2.2 (intertwiningMapCongr hk hl (homs p.1))) = ⊤ := by
  rw [eq_top_iff]; intro F _
  rw [← (intertwiningMapFeatureEquiv ρ k l d_k d_l).symm_apply_apply F,
    intertwiningMapFeatureEquiv_symm_apply]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  have hmem : intertwiningMapCongr hk.symm hl.symm
      (intertwiningMapFeatureEquiv ρ k l d_k d_l F i j) ∈ Submodule.span ℝ (Set.range homs) :=
    hspan ▸ trivial
  have him : intertwiningMapFeatureEquiv ρ k l d_k d_l F i j ∈
      Submodule.span ℝ (Set.range fun d : D ↦ intertwiningMapCongr hk hl (homs d)) := by
    have he := Submodule.apply_mem_span_image_of_mem_span
      (intertwiningMapCongr hk hl).toLinearMap hmem
    rw [← Set.range_comp] at he; simpa [Function.comp_def] using he
  have hfeat := Submodule.apply_mem_span_image_of_mem_span (featureTensorHom ρ k l d_k d_l i j) him
  rw [← Set.range_comp] at hfeat
  exact Submodule.span_mono (by rintro _ ⟨d, rfl⟩; exact ⟨(d, i, j), rfl⟩) hfeat

/-- Lift a spanning family of feature intertwining maps to their matrix representations under
`toFeatureTensorMatrix`. -/
theorem span_featureDiagramMatrix_eq_of_span {G ι D : Type*} [Monoid G]
    [Fintype ι] [DecidableEq ι] {ρ : Representation ℝ G (ι → ℝ)} {k l d_k d_l : ℕ}
    (homs : D →
      Representation.IntertwiningMap (featureTensorRep ρ k d_k) (featureTensorRep ρ l d_l))
    (mats : D → Matrix ((Fin l → ι) × Fin d_l) ((Fin k → ι) × Fin d_k) ℝ)
    (hspan : Submodule.span ℝ (Set.range homs) = ⊤)
    (hmat : ∀ d, toFeatureTensorMatrix ι k l d_k d_l (homs d).toLinearMap = mats d) :
    Submodule.span ℝ (Set.range mats) =
      Submodule.map
        ((toFeatureTensorMatrix ι k l d_k d_l).toLinearMap.comp
          ((Submodule.subtype (homLinearSubmodule
            (featureTensorRep ρ k d_k) (featureTensorRep ρ l d_l))).comp
            (intertwiningMapLinearEquivHomSubmodule
              (featureTensorRep ρ k d_k) (featureTensorRep ρ l d_l)).toLinearMap))
        ⊤ := by
  let L := (toFeatureTensorMatrix ι k l d_k d_l).toLinearMap.comp
    ((Submodule.subtype (homLinearSubmodule
      (featureTensorRep ρ k d_k) (featureTensorRep ρ l d_l))).comp
      (intertwiningMapLinearEquivHomSubmodule
        (featureTensorRep ρ k d_k) (featureTensorRep ρ l d_l)).toLinearMap)
  have hrange : Set.range mats = L '' Set.range homs := by
    ext M; simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    constructor <;> rintro ⟨d, rfl⟩ <;> exact ⟨d, by simp [L, hmat d]⟩
  rw [hrange, ← Submodule.map_span, hspan]

/-- Lift `LinearIndependent ℝ homs` to the feature-augmented diagram homomorphisms
`featureTensorHom ρ k l d_k d_l i j`. -/
theorem linearIndependent_featureDiagramHom_of_linearIndependent {G V D : Type*}
    [Monoid G] [AddCommGroup V] [Module ℝ V] {ρ : Representation ℝ G V} {k l d_k d_l : ℕ}
    {ρk : Representation ℝ G (⨂[ℝ]^k V)} {ρl : Representation ℝ G (⨂[ℝ]^l V)}
    (hk : ρk = ρ.tensorPower k) (hl : ρl = ρ.tensorPower l)
    {homs : D → Representation.IntertwiningMap ρk ρl} (hli : LinearIndependent ℝ homs) :
    LinearIndependent ℝ (fun p : D × Fin d_l × Fin d_k ↦
      featureTensorHom ρ k l d_k d_l p.2.1 p.2.2 (intertwiningMapCongr hk hl (homs p.1))) := by
  classical
  rw [linearIndependent_iff']; intro s c hc ⟨d₀, i₀, j₀⟩ hd₀
  have hev : (intertwiningMapFeatureEquiv ρ k l d_k d_l
      (∑ p ∈ s, c p • featureTensorHom ρ k l d_k d_l p.2.1 p.2.2
        (intertwiningMapCongr hk hl (homs p.1)))) i₀ j₀ = 0 := by rw [hc, map_zero]; rfl
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    intertwiningMapFeatureEquiv_featureTensorHom, smul_ite, smul_zero] at hev
  let c₀ : D → ℝ := fun d ↦ if (d, i₀, j₀) ∈ s then c (d, i₀, j₀) else 0
  have hsum : ∑ d ∈ s.image Prod.fst, c₀ d • homs d = 0 := by
    apply (intertwiningMapCongr hk hl).injective
    rw [map_zero, map_sum]; simp_rw [map_smul]; rw [← hev]
    have h1 : ∑ d ∈ s.image Prod.fst, c₀ d • intertwiningMapCongr hk hl (homs d) =
        ∑ d ∈ (s.image Prod.fst).filter (fun d ↦ (d, i₀, j₀) ∈ s),
          c (d, i₀, j₀) • intertwiningMapCongr hk hl (homs d) := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun d _ ↦ by dsimp [c₀]; split_ifs <;> simp
    have h2 : (∑ p ∈ s, if i₀ = p.2.1 ∧ j₀ = p.2.2 then
          c p • intertwiningMapCongr hk hl (homs p.1) else 0) =
        ∑ p ∈ s.filter (fun p ↦ p.2.1 = i₀ ∧ p.2.2 = j₀),
          c p • intertwiningMapCongr hk hl (homs p.1) := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun p _ ↦ by simp [eq_comm]
    rw [h1, h2]
    refine Finset.sum_bij (fun d _ ↦ (d, i₀, j₀)) (fun d hd ↦ by
        rw [Finset.mem_filter]; exact ⟨(Finset.mem_filter.mp hd).2, rfl, rfl⟩)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) (fun ⟨d, i, j⟩ hm ↦ ?_) (fun _ _ ↦ rfl)
    rcases Finset.mem_filter.mp hm with ⟨hs, rfl, rfl⟩
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hs, hs⟩, rfl⟩
  simpa [c₀, hd₀] using (linearIndependent_iff'.mp hli) (s.image Prod.fst) c₀ hsum d₀
    (Finset.mem_image_of_mem _ hd₀)

end Papers.arxiv_2212_08630
