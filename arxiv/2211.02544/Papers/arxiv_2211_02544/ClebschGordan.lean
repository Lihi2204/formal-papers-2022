module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ben Geloun, Sanjaye Ramgoolam,
   "Kronecker coefficients from algebras of bi-partite ribbon graphs", arXiv:2211.02544 (v2),
   https://arxiv.org/abs/2211.02544, DOI: https://doi.org/10.1140/epjs/s11734-023-00850-4.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02544.RealSpecht
public import PaperLib.RepresentationTheory.SymmetricGroup.Kronecker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.FDRep

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Trace
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.FDRep.Basic

/-!
# Real Orthonormal Clebsch–Gordan Coefficients

This module constructs real orthonormal Clebsch–Gordan coefficients
$C^{R_1, R_2; R_3, \tau}_{i_1, i_2; i_3}$ for the symmetric group $\mathfrak{S}_n$,
matching the conventions of Section 3.2 of Ben Geloun and Ramgoolam (2022) and built on
`Papers.arxiv_2211_02544.realSpechtRep`, `Papers.arxiv_2211_02544.spechtMat`, and
`TauCeti.spechtKroneckerCoeff` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_02544.tensorRealSpechtRep`,
  `tensorRealSpechtRep_def`, `tensorRealSpechtRep_isOrthogonal`,
  `tensorRealSpechtRep_nonempty_equiv_tprod`, `finrank_intertwiningMap_realSpechtRep_tensor`:
  the tensor-product orthogonal representation $D^{R_1} \otimes D^{R_2}$ and its
  intertwiner space dimension `TauCeti.spechtKroneckerCoeff R₁ R₂ R₃`.
* `cgCoeff`, `cgCoeff_intertwines`, `cgCoeff_orthog`, `cgCoeff_complete`:
  real orthonormal Clebsch–Gordan coefficients $C^{R_1, R_2; R_3, \tau}_{i_1, i_2; i_3}$
  and their intertwining, orthogonality, and completeness identities.
-/

public section

namespace Papers.arxiv_2211_02544

open scoped InnerProductSpace Matrix TensorProduct
open TauCeti

noncomputable section

private noncomputable def intertwiningMapCongr {k G V₁ V₂ W₁ W₂ : Type*}
    [CommSemiring k] [Monoid G] [AddCommMonoid V₁] [Module k V₁]
    [AddCommMonoid V₂] [Module k V₂] [AddCommMonoid W₁] [Module k W₁]
    [AddCommMonoid W₂] [Module k W₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}
    (e₁ : ρ₁.Equiv σ₁) (e₂ : ρ₂.Equiv σ₂) :
    Representation.IntertwiningMap ρ₁ ρ₂ ≃ₗ[k] Representation.IntertwiningMap σ₁ σ₂ where
  toFun f := (e₂.toIntertwiningMap.comp f).comp e₁.symm.toIntertwiningMap
  invFun g := (e₂.symm.toIntertwiningMap.comp g).comp e₁.toIntertwiningMap
  left_inv f := by
    ext v
    simp
  right_inv g := by
    ext w
    simp
  map_add' f₁ f₂ := by
    ext w
    simp
  map_smul' c f := by
    ext w
    simp

/-! ### Real orthonormal Clebsch–Gordan coefficients -/

/-- Tensor-product orthogonal representation $D^{R_1} \otimes D^{R_2}$ on
`EuclideanSpace ℝ (Fin (spechtDim R₁) × Fin (spechtDim R₂))`. -/
noncomputable def tensorRealSpechtRep {n : ℕ} (R₁ R₂ : n.Partition) :
    Representation ℝ (Equiv.Perm (Fin n))
      (EuclideanSpace ℝ (Fin (spechtDim R₁) × Fin (spechtDim R₂))) where
  toFun σ := (Matrix.kronecker (spechtMat R₁ σ) (spechtMat R₂ σ)).toEuclideanLin
  map_one' := by
    rw [spechtMat_one, spechtMat_one, Matrix.kronecker, Matrix.one_kronecker_one,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
    rfl
  map_mul' σ τ := by
    rw [spechtMat_mul, spechtMat_mul, Matrix.kronecker, Matrix.mul_kronecker_mul,
      Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toLin_mul _
        (EuclideanSpace.basisFun (Fin (spechtDim R₁) × Fin (spechtDim R₂)) ℝ).toBasis _]
    rfl

theorem tensorRealSpechtRep_def {n : ℕ} (R₁ R₂ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    tensorRealSpechtRep R₁ R₂ σ =
      (Matrix.kronecker (spechtMat R₁ σ) (spechtMat R₂ σ)).toEuclideanLin := by rfl

theorem tensorRealSpechtRep_isOrthogonal {n : ℕ} (R₁ R₂ : n.Partition)
    (σ : Equiv.Perm (Fin n))
    (u v : EuclideanSpace ℝ (Fin (spechtDim R₁) × Fin (spechtDim R₂))) :
    ⟪tensorRealSpechtRep R₁ R₂ σ u, tensorRealSpechtRep R₁ R₂ σ v⟫_ℝ = ⟪u, v⟫_ℝ := by
  have hadj : (tensorRealSpechtRep R₁ R₂ σ).adjoint = tensorRealSpechtRep R₁ R₂ σ⁻¹ := by
    rw [tensorRealSpechtRep_def, tensorRealSpechtRep_def,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    congr 1
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [spechtMat_inv_apply]
  calc
    ⟪tensorRealSpechtRep R₁ R₂ σ u, tensorRealSpechtRep R₁ R₂ σ v⟫_ℝ
      = ⟪u, (tensorRealSpechtRep R₁ R₂ σ).adjoint (tensorRealSpechtRep R₁ R₂ σ v)⟫_ℝ := by
          rw [LinearMap.adjoint_inner_right]
    _ = ⟪u, tensorRealSpechtRep R₁ R₂ σ⁻¹ (tensorRealSpechtRep R₁ R₂ σ v)⟫_ℝ := by rw [hadj]
    _ = ⟪u, v⟫_ℝ := by
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

theorem tensorRealSpechtRep_nonempty_equiv_tprod {n : ℕ} (R₁ R₂ : n.Partition) :
    Nonempty ((tensorRealSpechtRep R₁ R₂).Equiv
      ((realSpechtRep R₁).tprod (realSpechtRep R₂))) := by
  let b₁ := (EuclideanSpace.basisFun (Fin (spechtDim R₁)) ℝ).toBasis
  let b₂ := (EuclideanSpace.basisFun (Fin (spechtDim R₂)) ℝ).toBasis
  let b₁₂ := (EuclideanSpace.basisFun (Fin (spechtDim R₁) × Fin (spechtDim R₂)) ℝ).toBasis
  let e : EuclideanSpace ℝ (Fin (spechtDim R₁) × Fin (spechtDim R₂)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (spechtDim R₁)) ⊗[ℝ] EuclideanSpace ℝ (Fin (spechtDim R₂)) :=
    b₁₂.equiv (b₁.tensorProduct b₂) (Equiv.refl _)
  refine ⟨Representation.Equiv.mk e fun σ ↦ ?_⟩
  apply b₁₂.ext
  intro ⟨i₁, i₂⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hLHS : e (tensorRealSpechtRep R₁ R₂ σ (b₁₂ (i₁, i₂))) =
      ∑ j₁ : Fin (spechtDim R₁), ∑ j₂ : Fin (spechtDim R₂),
        (spechtMat R₁ σ j₁ i₁ * spechtMat R₂ σ j₂ i₂) • (b₁ j₁ ⊗ₜ[ℝ] b₂ j₂) := by
    have hmat : tensorRealSpechtRep R₁ R₂ σ (b₁₂ (i₁, i₂)) =
        ∑ p : Fin (spechtDim R₁) × Fin (spechtDim R₂),
          (spechtMat R₁ σ p.1 i₁ * spechtMat R₂ σ p.2 i₂) • b₁₂ p := by
      rw [← Module.Basis.sum_repr b₁₂ (tensorRealSpechtRep R₁ R₂ σ (b₁₂ (i₁, i₂)))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← LinearMap.toMatrix_apply (v₁ := b₁₂) (v₂ := b₁₂), tensorRealSpechtRep_def,
        Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
      rfl
    rw [hmat, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [map_smul]
    simp [e]
  have hRHS : ((realSpechtRep R₁).tprod (realSpechtRep R₂) σ) (e (b₁₂ (i₁, i₂))) =
      ∑ j₁ : Fin (spechtDim R₁), ∑ j₂ : Fin (spechtDim R₂),
        (spechtMat R₁ σ j₁ i₁ * spechtMat R₂ σ j₂ i₂) • (b₁ j₁ ⊗ₜ[ℝ] b₂ j₂) := by
    have he : e (b₁₂ (i₁, i₂)) = b₁ i₁ ⊗ₜ[ℝ] b₂ i₂ := by simp [e]
    rw [he, Representation.tprod_apply, TensorProduct.map_tmul]
    have h1 : realSpechtRep R₁ σ (b₁ i₁) = ∑ j₁, spechtMat R₁ σ j₁ i₁ • b₁ j₁ := by
      rw [← Module.Basis.sum_repr b₁ (realSpechtRep R₁ σ (b₁ i₁))]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [← LinearMap.toMatrix_apply (v₁ := b₁) (v₂ := b₁), ← spechtMat_def]
    have h2 : realSpechtRep R₂ σ (b₂ i₂) = ∑ j₂, spechtMat R₂ σ j₂ i₂ • b₂ j₂ := by
      rw [← Module.Basis.sum_repr b₂ (realSpechtRep R₂ σ (b₂ i₂))]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [← LinearMap.toMatrix_apply (v₁ := b₂) (v₂ := b₂), ← spechtMat_def]
    rw [h1, h2, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul]
  rw [hLHS, hRHS]

theorem finrank_intertwiningMap_realSpechtRep_tensor {n : ℕ} (R₁ R₂ R₃ : n.Partition) :
    Module.finrank ℝ (Representation.IntertwiningMap
      (realSpechtRep R₃) (tensorRealSpechtRep R₁ R₂)) =
      TauCeti.spechtKroneckerCoeff R₁ R₂ R₃ := by
  obtain ⟨e₁⟩ := realSpechtRep_nonempty_equiv_baseChange R₁
  obtain ⟨e₂⟩ := realSpechtRep_nonempty_equiv_baseChange R₂
  obtain ⟨e₃⟩ := realSpechtRep_nonempty_equiv_baseChange R₃
  obtain ⟨e₁₂⟩ := tensorRealSpechtRep_nonempty_equiv_tprod R₁ R₂
  let isoTensor :=
    TauCeti.baseChangeFDRepTensorIso ℝ (TauCeti.spechtModule (R := ℚ) R₁)
      (TauCeti.spechtModule (R := ℚ) R₂)
  let eDist : (Representation.baseChange ℝ
      (Representation.tprod (TauCeti.spechtModule (R := ℚ) R₁).ρ
        (TauCeti.spechtModule (R := ℚ) R₂).ρ)).Equiv
      ((Representation.baseChange ℝ (TauCeti.spechtModule (R := ℚ) R₁).ρ).tprod
        (Representation.baseChange ℝ (TauCeti.spechtModule (R := ℚ) R₂).ρ)) :=
    FDRep.isoToEquiv isoTensor
  let eTarget := e₁₂.trans ((e₁.tprod e₂).trans eDist.symm)
  rw [(intertwiningMapCongr e₃ eTarget).finrank_eq,
    Representation.finrank_intertwiningMap_baseChange, TauCeti.spechtKroneckerCoeff_def]

private noncomputable def cgIntertwinerEmbed {n : ℕ} (R₁ R₂ R₃ : n.Partition) :
    Representation.IntertwiningMap (realSpechtRep R₃) (tensorRealSpechtRep R₁ R₂) →ₗ[ℝ]
      EuclideanSpace ℝ ((Fin (spechtDim R₁) × Fin (spechtDim R₂)) × Fin (spechtDim R₃)) where
  toFun f :=
    (Real.sqrt (spechtDim R₃ : ℝ))⁻¹ •
      WithLp.toLp 2 (fun p : (Fin (spechtDim R₁) × Fin (spechtDim R₂)) × Fin (spechtDim R₃) ↦
        LinearMap.toMatrix
          (EuclideanSpace.basisFun (Fin (spechtDim R₃)) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin (spechtDim R₁) × Fin (spechtDim R₂)) ℝ).toBasis
          f.toLinearMap p.1 p.2)
  map_add' f g := by
    ext p
    have hadd : (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := rfl
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp, hadd,
      map_add, Matrix.add_apply, mul_add]
  map_smul' c f := by
    ext p
    have hsmul : (c • f).toLinearMap = c • f.toLinearMap := rfl
    rw [RingHom.id_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, WithLp.ofLp_toLp, WithLp.ofLp_toLp, hsmul, map_smul,
      Matrix.smul_apply, smul_eq_mul, mul_left_comm]

private lemma cgIntertwinerEmbed_injective {n : ℕ} (R₁ R₂ R₃ : n.Partition) :
    Function.Injective (cgIntertwinerEmbed R₁ R₂ R₃) := by
  intro f g hfg
  have hpos : (0 : ℝ) < Real.sqrt (spechtDim R₃ : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (spechtDim_pos R₃))
  have hscale : (Real.sqrt (spechtDim R₃ : ℝ))⁻¹ ≠ 0 := inv_ne_zero hpos.ne'
  have hmat :
      LinearMap.toMatrix
        (EuclideanSpace.basisFun (Fin (spechtDim R₃)) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin (spechtDim R₁) × Fin (spechtDim R₂)) ℝ).toBasis
        f.toLinearMap =
      LinearMap.toMatrix
        (EuclideanSpace.basisFun (Fin (spechtDim R₃)) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin (spechtDim R₁) × Fin (spechtDim R₂)) ℝ).toBasis
        g.toLinearMap := by
    ext p q
    have hpq := congrArg (fun x : EuclideanSpace ℝ _ ↦ x (p, q)) hfg
    simp only [cgIntertwinerEmbed, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply,
      smul_eq_mul] at hpq
    exact mul_left_cancel₀ hscale hpq
  have hlin : f.toLinearMap = g.toLinearMap :=
    (LinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin (spechtDim R₃)) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin (spechtDim R₁) × Fin (spechtDim R₂)) ℝ).toBasis).injective
      hmat
  exact Representation.IntertwiningMap.ext hlin

private noncomputable def cgBasisVector {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (τ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃)) :
    LinearMap.range (cgIntertwinerEmbed R₁ R₂ R₃) :=
  let hdim : Module.finrank ℝ (LinearMap.range (cgIntertwinerEmbed R₁ R₂ R₃)) =
      TauCeti.spechtKroneckerCoeff R₁ R₂ R₃ := by
    rw [← (LinearEquiv.ofInjective (cgIntertwinerEmbed R₁ R₂ R₃)
      (cgIntertwinerEmbed_injective R₁ R₂ R₃)).finrank_eq]
    exact finrank_intertwiningMap_realSpechtRep_tensor R₁ R₂ R₃
  (stdOrthonormalBasis ℝ (LinearMap.range (cgIntertwinerEmbed R₁ R₂ R₃))).reindex
    (finCongr hdim) τ

private noncomputable def cgIntertwiner {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (τ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃)) :
    Representation.IntertwiningMap (realSpechtRep R₃) (tensorRealSpechtRep R₁ R₂) :=
  (LinearEquiv.ofInjective (cgIntertwinerEmbed R₁ R₂ R₃)
    (cgIntertwinerEmbed_injective R₁ R₂ R₃)).symm (cgBasisVector R₁ R₂ R₃ τ)

private lemma cgIntertwinerEmbed_cgIntertwiner {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (τ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃)) :
    cgIntertwinerEmbed R₁ R₂ R₃ (cgIntertwiner R₁ R₂ R₃ τ) =
      (cgBasisVector R₁ R₂ R₃ τ : EuclideanSpace ℝ
        ((Fin (spechtDim R₁) × Fin (spechtDim R₂)) × Fin (spechtDim R₃))) := by
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective (cgIntertwinerEmbed R₁ R₂ R₃)
      (cgIntertwinerEmbed_injective R₁ R₂ R₃)).apply_symm_apply (cgBasisVector R₁ R₂ R₃ τ))

/-- Real orthonormal Clebsch–Gordan coefficients $C^{R_1, R_2; R_3, \tau}_{i_1, i_2; i_3}$
defined as matrix entries of an orthonormal family of intertwiners
$S^{R_3} \to S^{R_1} \otimes S^{R_2}$. -/
noncomputable def cgCoeff {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (τ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃))
    (i₁ : Fin (spechtDim R₁)) (i₂ : Fin (spechtDim R₂)) (i₃ : Fin (spechtDim R₃)) : ℝ :=
  LinearMap.toMatrix
    (EuclideanSpace.basisFun (Fin (spechtDim R₃)) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin (spechtDim R₁) × Fin (spechtDim R₂)) ℝ).toBasis
    (cgIntertwiner R₁ R₂ R₃ τ).toLinearMap (i₁, i₂) i₃

/-- Intertwining property of `cgCoeff`:
$D^{R_1}(\sigma) \otimes D^{R_2}(\sigma) \cdot C = C \cdot D^{R_3}(\sigma)$. -/
theorem cgCoeff_intertwines {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (τ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃)) (σ : Equiv.Perm (Fin n))
    (i₁ : Fin (spechtDim R₁)) (i₂ : Fin (spechtDim R₂)) (j₃ : Fin (spechtDim R₃)) :
    ∑ j₁ : Fin (spechtDim R₁), ∑ j₂ : Fin (spechtDim R₂),
      spechtMat R₁ σ i₁ j₁ * spechtMat R₂ σ i₂ j₂ * cgCoeff R₁ R₂ R₃ τ j₁ j₂ j₃ =
      ∑ i₃ : Fin (spechtDim R₃),
        cgCoeff R₁ R₂ R₃ τ i₁ i₂ i₃ * spechtMat R₃ σ i₃ j₃ := by
  let b₃ := (EuclideanSpace.basisFun (Fin (spechtDim R₃)) ℝ).toBasis
  let b₁₂ := (EuclideanSpace.basisFun (Fin (spechtDim R₁) × Fin (spechtDim R₂)) ℝ).toBasis
  have hint := (cgIntertwiner R₁ R₂ R₃ τ).isIntertwining' σ
  have hmat := congrArg (LinearMap.toMatrix b₃ b₁₂) (hint.symm)
  rw [LinearMap.toMatrix_comp b₃ b₁₂ b₁₂, LinearMap.toMatrix_comp b₃ b₃ b₁₂] at hmat
  have hent := congrArg (fun M ↦ M (i₁, i₂) j₃) hmat
  have h12 : LinearMap.toMatrix b₁₂ b₁₂ (tensorRealSpechtRep R₁ R₂ σ) =
      Matrix.kronecker (spechtMat R₁ σ) (spechtMat R₂ σ) := by
    rw [tensorRealSpechtRep_def, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin]
  rw [h12, ← spechtMat_def] at hent
  simp only [Matrix.mul_apply] at hent
  rw [Fintype.sum_prod_type] at hent
  have hkr : ∀ j₁ j₂,
      (spechtMat R₁ σ).kronecker (spechtMat R₂ σ) (i₁, i₂) (j₁, j₂) =
        spechtMat R₁ σ i₁ j₁ * spechtMat R₂ σ i₂ j₂ :=
    fun j₁ j₂ ↦ rfl
  simp only [hkr] at hent
  simpa only [cgCoeff] using hent

private noncomputable def adjointIntertwiner {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (f : Representation.IntertwiningMap (realSpechtRep R₃) (tensorRealSpechtRep R₁ R₂)) :
    Representation.IntertwiningMap (tensorRealSpechtRep R₁ R₂) (realSpechtRep R₃) where
  toLinearMap := f.toLinearMap.adjoint
  isIntertwining' σ := by
    apply LinearMap.ext
    intro u
    apply ext_inner_right ℝ
    intro v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    have h1 := LinearMap.congr_fun (f.isIntertwining' σ⁻¹) v
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
    calc
      ⟪tensorRealSpechtRep R₁ R₂ σ u, f.toLinearMap v⟫_ℝ
        = ⟪tensorRealSpechtRep R₁ R₂ σ⁻¹ (tensorRealSpechtRep R₁ R₂ σ u),
            tensorRealSpechtRep R₁ R₂ σ⁻¹ (f.toLinearMap v)⟫_ℝ :=
            (tensorRealSpechtRep_isOrthogonal R₁ R₂ σ⁻¹ _ _).symm
      _ = ⟪u, f.toLinearMap (realSpechtRep R₃ σ⁻¹ v)⟫_ℝ := by
            rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self, ← h1]
      _ = ⟪f.toLinearMap.adjoint u, realSpechtRep R₃ σ⁻¹ v⟫_ℝ := by
            rw [LinearMap.adjoint_inner_left]
      _ = ⟪realSpechtRep R₃ σ (f.toLinearMap.adjoint u),
            realSpechtRep R₃ σ (realSpechtRep R₃ σ⁻¹ v)⟫_ℝ :=
            (realSpechtRep_isOrthogonal R₃ σ _ _).symm
      _ = ⟪realSpechtRep R₃ σ (f.toLinearMap.adjoint u), v⟫_ℝ := by
            rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

/-- Orthonormality of Clebsch–Gordan coefficients `cgCoeff` across `R₃, τ, i₃`. -/
theorem cgCoeff_orthog {n : ℕ} (R₁ R₂ R₃ R'₃ : n.Partition)
    (τ₁ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃))
    (τ₂ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R'₃))
    (i₃ : Fin (spechtDim R₃)) (j₃ : Fin (spechtDim R'₃)) :
    ∑ i₁ : Fin (spechtDim R₁), ∑ i₂ : Fin (spechtDim R₂),
      cgCoeff R₁ R₂ R₃ τ₁ i₁ i₂ i₃ * cgCoeff R₁ R₂ R'₃ τ₂ i₁ i₂ j₃ =
      if h : R₃ = R'₃ then
        if h ▸ τ₁ = τ₂ ∧ h ▸ i₃ = j₃ then 1 else 0
      else 0 := by
  let b₃ := (EuclideanSpace.basisFun (Fin (spechtDim R₃)) ℝ).toBasis
  let b'₃ := (EuclideanSpace.basisFun (Fin (spechtDim R'₃)) ℝ).toBasis
  let b₁₂ := (EuclideanSpace.basisFun (Fin (spechtDim R₁) × Fin (spechtDim R₂)) ℝ).toBasis
  let compInt :
      Representation.IntertwiningMap (realSpechtRep R'₃) (realSpechtRep R₃) :=
    (adjointIntertwiner R₁ R₂ R₃ (cgIntertwiner R₁ R₂ R₃ τ₁)).comp
      (cgIntertwiner R₁ R₂ R'₃ τ₂)
  have hcompMat :
      LinearMap.toMatrix b'₃ b₃ compInt.toLinearMap i₃ j₃ =
        ∑ i₁ : Fin (spechtDim R₁), ∑ i₂ : Fin (spechtDim R₂),
          cgCoeff R₁ R₂ R₃ τ₁ i₁ i₂ i₃ * cgCoeff R₁ R₂ R'₃ τ₂ i₁ i₂ j₃ := by
    have hm : compInt.toLinearMap =
        (cgIntertwiner R₁ R₂ R₃ τ₁).toLinearMap.adjoint ∘ₗ
          (cgIntertwiner R₁ R₂ R'₃ τ₂).toLinearMap := rfl
    rw [hm, LinearMap.toMatrix_comp b'₃ b₁₂ b₃,
      LinearMap.toMatrix_adjoint (EuclideanSpace.basisFun _ ℝ) (EuclideanSpace.basisFun _ ℝ)]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, cgCoeff]
    exact Fintype.sum_prod_type _
  rw [← hcompMat]
  by_cases hR : R₃ = R'₃
  · subst hR
    simp only [↓reduceDIte]
    have hid0 : Representation.IntertwiningMap.id (realSpechtRep R₃) ≠ 0 := by
      intro h0
      have h1 : (Representation.IntertwiningMap.id (realSpechtRep R₃))
          (EuclideanSpace.basisFun (Fin (spechtDim R₃)) ℝ ⟨0, spechtDim_pos R₃⟩) = 0 := by
        rw [h0]; rfl
      have hnorm : ‖EuclideanSpace.basisFun (Fin (spechtDim R₃)) ℝ ⟨0, spechtDim_pos R₃⟩‖ = 1 :=
        (EuclideanSpace.basisFun (Fin (spechtDim R₃)) ℝ).orthonormal.1 _
      rw [Representation.IntertwiningMap.id_apply] at h1
      rw [h1, norm_zero] at hnorm
      exact zero_ne_one hnorm
    obtain ⟨c, hc⟩ :=
      (finrank_eq_one_iff_of_ne_zero' _ hid0).mp (finrank_intertwiningMap_realSpechtRep_self R₃)
      compInt
    have htrace1 : LinearMap.trace ℝ _ compInt.toLinearMap = c * (spechtDim R₃ : ℝ) := by
      have hlin : (c • Representation.IntertwiningMap.id (realSpechtRep R₃)).toLinearMap =
          c • LinearMap.id := rfl
      rw [← hc, hlin, map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin, smul_eq_mul,
        mul_comm]
    have htrace2 : LinearMap.trace ℝ _ compInt.toLinearMap =
        (spechtDim R₃ : ℝ) * ⟪cgBasisVector R₁ R₂ R₃ τ₁, cgBasisVector R₁ R₂ R₃ τ₂⟫_ℝ := by
      have htr : Matrix.trace (LinearMap.toMatrix b₃ b₃ compInt.toLinearMap) =
          ∑ k : Fin (spechtDim R₃), LinearMap.toMatrix b₃ b₃ compInt.toLinearMap k k := rfl
      rw [LinearMap.trace_eq_matrix_trace ℝ (b := b₃) compInt.toLinearMap, htr]
      have hent : ∀ k : Fin (spechtDim R₃),
          LinearMap.toMatrix b₃ b₃ compInt.toLinearMap k k =
            ∑ i₁ : Fin (spechtDim R₁), ∑ i₂ : Fin (spechtDim R₂),
              cgCoeff R₁ R₂ R₃ τ₁ i₁ i₂ k * cgCoeff R₁ R₂ R₃ τ₂ i₁ i₂ k := by
        intro k
        have hm : compInt.toLinearMap =
            (cgIntertwiner R₁ R₂ R₃ τ₁).toLinearMap.adjoint ∘ₗ
              (cgIntertwiner R₁ R₂ R₃ τ₂).toLinearMap := rfl
        rw [hm, LinearMap.toMatrix_comp b₃ b₁₂ b₃,
          LinearMap.toMatrix_adjoint (EuclideanSpace.basisFun _ ℝ) (EuclideanSpace.basisFun _ ℝ)]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, cgCoeff]
        exact Fintype.sum_prod_type _
      simp_rw [hent]
      have hinner : ⟪cgBasisVector R₁ R₂ R₃ τ₁, cgBasisVector R₁ R₂ R₃ τ₂⟫_ℝ =
          (spechtDim R₃ : ℝ)⁻¹ *
            ∑ k : Fin (spechtDim R₃), ∑ i₁ : Fin (spechtDim R₁), ∑ i₂ : Fin (spechtDim R₂),
              cgCoeff R₁ R₂ R₃ τ₁ i₁ i₂ k * cgCoeff R₁ R₂ R₃ τ₂ i₁ i₂ k := by
        rw [Submodule.coe_inner, ← cgIntertwinerEmbed_cgIntertwiner,
          ← cgIntertwinerEmbed_cgIntertwiner, PiLp.inner_apply]
        simp only [cgIntertwinerEmbed, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply,
          smul_eq_mul, RCLike.inner_apply, conj_trivial]
        have hsq :
            ((Real.sqrt (spechtDim R₃ : ℝ))⁻¹ * (Real.sqrt (spechtDim R₃ : ℝ))⁻¹) =
              (spechtDim R₃ : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        simp_rw [show ∀ a b : ℝ,
            ((Real.sqrt (spechtDim R₃ : ℝ))⁻¹ * a) * ((Real.sqrt (spechtDim R₃ : ℝ))⁻¹ * b) =
              ((Real.sqrt (spechtDim R₃ : ℝ))⁻¹ * (Real.sqrt (spechtDim R₃ : ℝ))⁻¹) * (b * a)
          from fun a b ↦ by ring]
        rw [← Finset.mul_sum, hsq, Fintype.sum_prod_type, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
        rfl
      have hne0 : (spechtDim R₃ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (spechtDim_pos R₃).ne'
      rw [hinner, ← mul_assoc, mul_inv_cancel₀ hne0, one_mul]
    have hc_val : c = if τ₁ = τ₂ then 1 else 0 := by
      have hne0 : (spechtDim R₃ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (spechtDim_pos R₃).ne'
      have heq : c * (spechtDim R₃ : ℝ) =
          (spechtDim R₃ : ℝ) * ⟪cgBasisVector R₁ R₂ R₃ τ₁, cgBasisVector R₁ R₂ R₃ τ₂⟫_ℝ :=
        htrace1.symm.trans htrace2
      have hc' : c = ⟪cgBasisVector R₁ R₂ R₃ τ₁, cgBasisVector R₁ R₂ R₃ τ₂⟫_ℝ :=
        mul_right_cancel₀ hne0 (by linarith)
      rw [hc']
      have hdim : Module.finrank ℝ (LinearMap.range (cgIntertwinerEmbed R₁ R₂ R₃)) =
          TauCeti.spechtKroneckerCoeff R₁ R₂ R₃ := by
        rw [← (LinearEquiv.ofInjective (cgIntertwinerEmbed R₁ R₂ R₃)
          (cgIntertwinerEmbed_injective R₁ R₂ R₃)).finrank_eq]
        exact finrank_intertwiningMap_realSpechtRep_tensor R₁ R₂ R₃
      have hon : Orthonormal ℝ (cgBasisVector R₁ R₂ R₃) :=
        ((stdOrthonormalBasis ℝ (LinearMap.range (cgIntertwinerEmbed R₁ R₂ R₃))).reindex
          (finCongr hdim)).orthonormal
      exact (orthonormal_iff_ite.mp hon) τ₁ τ₂
    have hmat_eq : LinearMap.toMatrix b₃ b₃ compInt.toLinearMap = c • (1 : Matrix _ _ ℝ) := by
      rw [← hc]
      change LinearMap.toMatrix b₃ b₃ (c • LinearMap.id) = c • 1
      rw [map_smul, LinearMap.toMatrix_id]
    rw [hmat_eq]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hc_val]
    by_cases hτ : τ₁ = τ₂ <;> by_cases hij : i₃ = j₃ <;> simp [hτ, hij]
  · rw [dite_eq_right hR]
    have hsub : Subsingleton (Representation.IntertwiningMap (realSpechtRep R'₃)
        (realSpechtRep R₃)) := by
      have h0 : Module.finrank ℝ (Representation.IntertwiningMap (realSpechtRep R'₃)
          (realSpechtRep R₃)) = 0 :=
        finrank_intertwiningMap_realSpechtRep_eq_zero_of_ne (Ne.symm hR)
      exact Module.finrank_zero_iff.mp h0
    have hcomp0 : compInt = 0 := Subsingleton.elim _ _
    rw [hcomp0, Representation.IntertwiningMap.zero_toLinearMap, map_zero, Matrix.zero_apply]

/-- Completeness (resolution of the identity) for real orthonormal Clebsch–Gordan
coefficients on $S^{R_1} \otimes S^{R_2}$. -/
theorem cgCoeff_complete {n : ℕ} (R₁ R₂ : n.Partition)
    (i₁ j₁ : Fin (spechtDim R₁)) (i₂ j₂ : Fin (spechtDim R₂)) :
    ∑ R₃ : n.Partition, ∑ τ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃),
      ∑ i₃ : Fin (spechtDim R₃),
        cgCoeff R₁ R₂ R₃ τ i₁ i₂ i₃ * cgCoeff R₁ R₂ R₃ τ j₁ j₂ i₃ =
      if i₁ = j₁ ∧ i₂ = j₂ then 1 else 0 := by
  let ι := Σ R₃ : n.Partition, Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃) × Fin (spechtDim R₃)
  let u : ι → EuclideanSpace ℝ (Fin (spechtDim R₁) × Fin (spechtDim R₂)) :=
    fun ⟨R₃, τ, i₃⟩ ↦ WithLp.toLp 2 fun p ↦ cgCoeff R₁ R₂ R₃ τ p.1 p.2 i₃
  have hon : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    rintro ⟨R₃, τ₁, i₃⟩ ⟨R'₃, τ₂, j₃⟩
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [u, RCLike.inner_apply, conj_trivial]
    have hcomm : ∑ x : Fin (spechtDim R₁), ∑ y : Fin (spechtDim R₂),
        cgCoeff R₁ R₂ R'₃ τ₂ x y j₃ * cgCoeff R₁ R₂ R₃ τ₁ x y i₃ =
        ∑ x : Fin (spechtDim R₁), ∑ y : Fin (spechtDim R₂),
          cgCoeff R₁ R₂ R₃ τ₁ x y i₃ * cgCoeff R₁ R₂ R'₃ τ₂ x y j₃ := by
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
    change (∑ x, ∑ y, cgCoeff R₁ R₂ R'₃ τ₂ x y j₃ * cgCoeff R₁ R₂ R₃ τ₁ x y i₃) = _
    rw [hcomm, cgCoeff_orthog]
    by_cases hR : R₃ = R'₃
    · subst hR
      simp only [↓reduceDIte]
      by_cases h : τ₁ = τ₂ ∧ i₃ = j₃
      · simp [h.1, h.2]
      · have hne : (⟨R₃, (τ₁, i₃)⟩ : ι) ≠ ⟨R₃, (τ₂, j₃)⟩ := by
          intro heq
          cases heq
          exact h ⟨rfl, rfl⟩
        simp [h, hne]
    · have hne : (⟨R₃, (τ₁, i₃)⟩ : ι) ≠ ⟨R'₃, (τ₂, j₃)⟩ := by
        intro heq
        cases heq
        exact hR rfl
      simp [hR, hne]
  have hcard : Fintype.card ι =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (spechtDim R₁) × Fin (spechtDim R₂))) := by
    rw [Fintype.card_sigma, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    simp only [Fintype.card_prod, Fintype.card_fin]
    have hchar := TauCeti.spechtChar_mul_spechtChar_eq_sum_spechtKroneckerCoeff R₁ R₂ 1
    simp only [TauCeti.spechtChar_one] at hchar
    have hnat : (spechtDim R₁ : ℤ) * (spechtDim R₂ : ℤ) =
        ∑ κ : n.Partition,
          ((TauCeti.spechtKroneckerCoeff R₁ R₂ κ * spechtDim κ : ℕ) : ℤ) := by
      simpa [Nat.cast_mul] using hchar
    exact Int.ofNat.inj (by simpa [Nat.cast_sum] using hnat.symm)
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range u) := by
    rw [hon.linearIndependent.span_eq_top_of_card_eq_finrank' hcard]
  let B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin (spechtDim R₁) × Fin (spechtDim R₂))) :=
    OrthonormalBasis.mk hon hspan
  let e₁ := EuclideanSpace.basisFun (Fin (spechtDim R₁) × Fin (spechtDim R₂)) ℝ (i₁, i₂)
  let e₂ := EuclideanSpace.basisFun (Fin (spechtDim R₁) × Fin (spechtDim R₂)) ℝ (j₁, j₂)
  have hparseval := B.sum_inner_mul_inner e₁ e₂
  have hB : ∀ x : ι, B x = u x := fun x ↦ by simp [B, OrthonormalBasis.coe_mk]
  have hL : ∑ x : ι, ⟪e₁, B x⟫_ℝ * ⟪B x, e₂⟫_ℝ =
      ∑ R₃ : n.Partition, ∑ τ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃),
        ∑ i₃ : Fin (spechtDim R₃),
          cgCoeff R₁ R₂ R₃ τ i₁ i₂ i₃ * cgCoeff R₁ R₂ R₃ τ j₁ j₂ i₃ := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun R₃ _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun i₃ _ ↦ ?_
    have hcomm2 : ⟪B ⟨R₃, (τ, i₃)⟩, e₂⟫_ℝ = ⟪e₂, u ⟨R₃, (τ, i₃)⟩⟫_ℝ := by
      rw [hB, real_inner_comm]
    rw [hcomm2, hB]
    simp only [e₁, e₂, u, EuclideanSpace.basisFun_inner]
  have hR : ⟪e₁, e₂⟫_ℝ = if i₁ = j₁ ∧ i₂ = j₂ then 1 else 0 := by
    simp only [e₁, e₂, orthonormal_iff_ite.mp
      (EuclideanSpace.basisFun (Fin (spechtDim R₁) × Fin (spechtDim R₂)) ℝ).orthonormal,
      Prod.mk.injEq]
  rw [← hL, hparseval, hR]

end

end Papers.arxiv_2211_02544
