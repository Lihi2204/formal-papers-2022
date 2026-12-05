module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ben Geloun, Sanjaye Ramgoolam,
   "Kronecker coefficients from algebras of bi-partite ribbon graphs", arXiv:2211.02544 (v1),
   https://arxiv.org/abs/2211.02544, DOI: https://doi.org/10.1140/epjs/s11734-023-00850-4.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
public import TauCeti.RepresentationTheory.Symmetric.Specht.Module

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.Compact.Finite
import TauCeti.RepresentationTheory.Continuous.Transport
import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Simple.Basic
import TauCeti.RepresentationTheory.Symmetric.Specht.AbsoluteIrreducibility
import TauCeti.RepresentationTheory.Symmetric.Specht.Distinctness

/-!
# Real Orthogonal Specht Matrices

This module constructs real orthogonal Specht matrix representations $D^R(\sigma) \in O(d(R))$
for the symmetric group $\mathfrak{S}_n$, matching the conventions of Section 3.2 of
Ben Geloun and Ramgoolam (2022) and built on `TauCeti.spechtModule` and `TauCeti.spechtChar`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_02544.spechtDim`, `spechtDim_pos`:
  the Specht dimension $d(R) = \dim_{\mathbb{Q}} S^R$ and its positivity.
* `realSpechtRep`, `realSpechtRep_isOrthogonal`, `realSpechtRep_isIrreducible`,
  `character_realSpechtRep`:
  an orthogonal irreducible realization of $S^R \otimes_{\mathbb{Q}} \mathbb{R}$ on
  `EuclideanSpace ℝ (Fin (spechtDim R))`.
* `spechtMat`, `spechtMat_one`, `spechtMat_mul`, `spechtMat_inv`,
  `spechtMat_mul_transpose`, `spechtMat_transpose_mul`, `trace_spechtMat`:
  real orthogonal matrix elements $D^R_{ij}(\sigma)$.
* `complexSpechtRep`, `sum_spechtMat_mul_spechtMat`, `sum_spechtMat_mul_spechtMat_complex`:
  complexification of `realSpechtRep`, identification with `TauCeti.spechtModuleℂ`, and real
  Schur orthogonality for $D^R_{ij}(\sigma)$.
-/

public section

namespace Papers.arxiv_2211_02544

open scoped InnerProductSpace Matrix TensorProduct
open TauCeti

noncomputable section

/-! ### Dimensions and real orthogonal Specht representations -/

/-- The dimension $d(R)$ of the rational Specht module indexed by `R : n.Partition`. -/
abbrev spechtDim {n : ℕ} (R : n.Partition) : ℕ :=
  Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) R)

theorem spechtDim_pos {n : ℕ} (R : n.Partition) : 0 < spechtDim R :=
  TauCeti.finrank_spechtModule_pos R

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

private noncomputable def realSpechtBaseEquiv {n : ℕ} (R : n.Partition) :
    (ℝ ⊗[ℚ] TauCeti.spechtModule (R := ℚ) R) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (spechtDim R)) :=
  LinearEquiv.ofFinrankEq (ℝ ⊗[ℚ] TauCeti.spechtModule (R := ℚ) R)
    (EuclideanSpace ℝ (Fin (spechtDim R)))
    (by rw [Module.finrank_baseChange, finrank_euclideanSpace_fin])

private noncomputable def realSpechtContRep0 {n : ℕ} (R : n.Partition) :
    ContRepresentation ℝ (Equiv.Perm (Fin n)) (EuclideanSpace ℝ (Fin (spechtDim R))) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun σ ↦
        LinearMap.toContinuousLinearMap
          ((realSpechtBaseEquiv R).conj
            (Representation.baseChange ℝ (TauCeti.spechtModule (R := ℚ) R).ρ σ))
      map_one' := by
        apply ContinuousLinearMap.ext
        intro v
        rw [LinearMap.coe_toContinuousLinearMap', LinearEquiv.conj_apply, map_one]
        simp
      map_mul' := fun σ τ ↦ by
        apply ContinuousLinearMap.ext
        intro v
        rw [LinearMap.coe_toContinuousLinearMap', LinearEquiv.conj_apply, map_mul,
          LinearEquiv.conj_apply, LinearEquiv.conj_apply]
        simp }

private noncomputable def realSpechtUnitarizer {n : ℕ} (R : n.Partition) :
    EuclideanSpace ℝ (Fin (spechtDim R)) ≃L[ℝ] EuclideanSpace ℝ (Fin (spechtDim R)) :=
  Classical.choose
    (ContRepresentation.exists_isUnitary_congr_of_finite (realSpechtContRep0 R))

private lemma realSpechtContRep_isUnitary {n : ℕ} (R : n.Partition) :
    (ContinuousLinearEquiv.congr (realSpechtUnitarizer R) (realSpechtContRep0 R)).IsUnitary :=
  Classical.choose_spec
    (ContRepresentation.exists_isUnitary_congr_of_finite (realSpechtContRep0 R))

private noncomputable def realSpechtContRep {n : ℕ} (R : n.Partition) :
    ContRepresentation ℝ (Equiv.Perm (Fin n)) (EuclideanSpace ℝ (Fin (spechtDim R))) :=
  ContinuousLinearEquiv.congr (realSpechtUnitarizer R) (realSpechtContRep0 R)

/-- Real orthogonal Specht representation $D^R$ on `EuclideanSpace ℝ (Fin (spechtDim R))`,
obtained by base-changing `TauCeti.spechtModule (R := ℚ) R` to `ℝ` and unitarizing. -/
noncomputable def realSpechtRep {n : ℕ} (R : n.Partition) :
    Representation ℝ (Equiv.Perm (Fin n)) (EuclideanSpace ℝ (Fin (spechtDim R))) :=
  (realSpechtContRep R).toRepresentation

/-- `realSpechtRep R` preserves the Euclidean inner product on
`EuclideanSpace ℝ (Fin (spechtDim R))`. -/
theorem realSpechtRep_isOrthogonal {n : ℕ} (R : n.Partition) (σ : Equiv.Perm (Fin n))
    (u v : EuclideanSpace ℝ (Fin (spechtDim R))) :
    ⟪realSpechtRep R σ u, realSpechtRep R σ v⟫_ℝ = ⟪u, v⟫_ℝ :=
  (realSpechtContRep_isUnitary R).inner_map_map σ u v

/-- `realSpechtRep R` is equivalent to the real base change of the rational Specht module. -/
theorem realSpechtRep_nonempty_equiv_baseChange {n : ℕ} (R : n.Partition) :
    Nonempty ((realSpechtRep R).Equiv
      (Representation.baseChange ℝ (TauCeti.spechtModule (R := ℚ) R).ρ)) := by
  let e0 : (Representation.baseChange ℝ (TauCeti.spechtModule (R := ℚ) R).ρ).Equiv
      (realSpechtContRep0 R).toRepresentation :=
    Representation.Equiv.mk (realSpechtBaseEquiv R) fun σ ↦ by
      apply LinearMap.ext
      intro v
      simp [realSpechtContRep0, LinearEquiv.conj_apply]
  let e1 : (realSpechtContRep0 R).toRepresentation.Equiv (realSpechtRep R) :=
    Representation.Equiv.mk (realSpechtUnitarizer R : _ ≃ₗ[ℝ] _) fun σ ↦ by
      apply LinearMap.ext
      intro v
      simp [realSpechtRep, realSpechtContRep, ContRepresentation.toMonoidHom_apply]
  exact ⟨(e0.trans e1).symm⟩

/-- The endomorphism intertwiner algebra of `realSpechtRep R` is `1`-dimensional over `ℝ`. -/
theorem finrank_intertwiningMap_realSpechtRep_self {n : ℕ} (R : n.Partition) :
    Module.finrank ℝ
      (Representation.IntertwiningMap (realSpechtRep R) (realSpechtRep R)) = 1 := by
  obtain ⟨e⟩ := realSpechtRep_nonempty_equiv_baseChange R
  rw [(intertwiningMapCongr e e).finrank_eq, Representation.finrank_intertwiningMap_baseChange]
  rw [(TauCeti.spechtModuleIntertwiningEndAlgEquiv R).toLinearEquiv.finrank_eq,
    Module.finrank_self]

/-- `realSpechtRep R` is irreducible over `ℝ`. -/
theorem realSpechtRep_isIrreducible {n : ℕ} (R : n.Partition) :
    (realSpechtRep R).IsIrreducible :=
  Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one
    (finrank_intertwiningMap_realSpechtRep_self R)

/-- The character of `realSpechtRep R` equals the rational Specht character cast to `ℝ`. -/
theorem character_realSpechtRep {n : ℕ} (R : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (realSpechtRep R).character σ = (TauCeti.spechtChar R σ : ℝ) := by
  obtain ⟨e⟩ := realSpechtRep_nonempty_equiv_baseChange R
  have hchar := congrFun (Representation.char_iso e) σ
  have hfd : _root_.Representation.character (TauCeti.spechtModule (R := ℚ) R).ρ σ =
      (TauCeti.spechtChar R σ : ℚ) := by
    rw [FDRep.character_ρ, TauCeti.spechtChar_cast]
  rw [hchar, Representation.character_baseChange, hfd]
  exact map_intCast (algebraMap ℚ ℝ) (TauCeti.spechtChar R σ)

private lemma isIrreducible_spechtModuleℚ {n : ℕ} (R : n.Partition) :
    Representation.IsIrreducible (TauCeti.spechtModule (R := ℚ) R).ρ := by
  refine Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one ?_
  rw [(TauCeti.spechtModuleIntertwiningEndAlgEquiv R).toLinearEquiv.finrank_eq,
    Module.finrank_self]

/-- Distinct partitions give zero intertwiner space between `realSpechtRep` representations. -/
theorem finrank_intertwiningMap_realSpechtRep_eq_zero_of_ne {n : ℕ} {R R' : n.Partition}
    (h : R ≠ R') :
    Module.finrank ℝ
      (Representation.IntertwiningMap (realSpechtRep R) (realSpechtRep R')) = 0 := by
  obtain ⟨e⟩ := realSpechtRep_nonempty_equiv_baseChange R
  obtain ⟨e'⟩ := realSpechtRep_nonempty_equiv_baseChange R'
  rw [(intertwiningMapCongr e e').finrank_eq, Representation.finrank_intertwiningMap_baseChange]
  have _ : Representation.IsIrreducible (TauCeti.spechtModule (R := ℚ) R).ρ :=
    isIrreducible_spechtModuleℚ R
  have _ : Representation.IsIrreducible (TauCeti.spechtModule (R := ℚ) R').ρ :=
    isIrreducible_spechtModuleℚ R'
  have _ : IsEmpty (Representation.Equiv (TauCeti.spechtModule (R := ℚ) R).ρ
      (TauCeti.spechtModule (R := ℚ) R').ρ) := by
    refine ⟨fun φ ↦ h ?_⟩
    exact (TauCeti.spechtModule_iso_iff R R').mp
      ⟨LinearEquiv.toFDRepIso φ.toLinearEquiv fun g x ↦
        by simpa using LinearMap.congr_fun (φ.isIntertwining' g) x⟩
  exact Module.finrank_zero_of_subsingleton

/-! ### Real orthogonal Specht matrix elements $D^R_{ij}(\sigma)$ -/

/-- Matrix elements $D^R_{ij}(\sigma)$ of `realSpechtRep R` in the standard orthonormal basis
of `EuclideanSpace ℝ (Fin (spechtDim R))`. -/
noncomputable def spechtMat {n : ℕ} (R : n.Partition) (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin (spechtDim R)) (Fin (spechtDim R)) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (spechtDim R)) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin (spechtDim R)) ℝ).toBasis (realSpechtRep R σ)

theorem spechtMat_def {n : ℕ} (R : n.Partition) (σ : Equiv.Perm (Fin n)) :
    spechtMat R σ =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (spechtDim R)) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin (spechtDim R)) ℝ).toBasis (realSpechtRep R σ) := by rfl

@[simp]
theorem spechtMat_one {n : ℕ} (R : n.Partition) :
    spechtMat R (1 : Equiv.Perm (Fin n)) = 1 := by
  rw [spechtMat_def, map_one, LinearMap.toMatrix_one]

theorem spechtMat_mul {n : ℕ} (R : n.Partition) (σ τ : Equiv.Perm (Fin n)) :
    spechtMat R (σ * τ) = spechtMat R σ * spechtMat R τ := by
  rw [spechtMat_def, map_mul, LinearMap.toMatrix_mul, spechtMat_def, spechtMat_def]

private lemma spechtMat_apply_eq_inner {n : ℕ} (R : n.Partition) (σ : Equiv.Perm (Fin n))
    (i j : Fin (spechtDim R)) :
    spechtMat R σ i j =
      ⟪EuclideanSpace.basisFun (Fin (spechtDim R)) ℝ i,
        realSpechtRep R σ (EuclideanSpace.basisFun (Fin (spechtDim R)) ℝ j)⟫_ℝ := by
  rw [spechtMat_def, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]

@[simp]
theorem spechtMat_inv_apply {n : ℕ} (R : n.Partition) (σ : Equiv.Perm (Fin n))
    (i j : Fin (spechtDim R)) :
    spechtMat R σ⁻¹ i j = spechtMat R σ j i := by
  rw [spechtMat_apply_eq_inner, spechtMat_apply_eq_inner]
  have h := realSpechtRep_isOrthogonal R σ
    (EuclideanSpace.basisFun (Fin (spechtDim R)) ℝ i)
    (realSpechtRep R σ⁻¹ (EuclideanSpace.basisFun (Fin (spechtDim R)) ℝ j))
  have hcancel :
      realSpechtRep R σ (realSpechtRep R σ⁻¹ (EuclideanSpace.basisFun (Fin (spechtDim R)) ℝ j)) =
        EuclideanSpace.basisFun (Fin (spechtDim R)) ℝ j := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [hcancel, real_inner_comm] at h
  exact h.symm

theorem spechtMat_inv {n : ℕ} (R : n.Partition) (σ : Equiv.Perm (Fin n)) :
    spechtMat R σ⁻¹ = (spechtMat R σ)ᵀ := by
  ext i j
  exact spechtMat_inv_apply R σ i j

theorem spechtMat_mul_transpose {n : ℕ} (R : n.Partition) (σ : Equiv.Perm (Fin n)) :
    spechtMat R σ * (spechtMat R σ)ᵀ = 1 := by
  rw [← spechtMat_inv, ← spechtMat_mul, mul_inv_cancel, spechtMat_one]

theorem spechtMat_transpose_mul {n : ℕ} (R : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (spechtMat R σ)ᵀ * spechtMat R σ = 1 := by
  rw [← spechtMat_inv, ← spechtMat_mul, inv_mul_cancel, spechtMat_one]

theorem trace_spechtMat {n : ℕ} (R : n.Partition) (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin (spechtDim R), spechtMat R σ i i = (TauCeti.spechtChar R σ : ℝ) := by
  have htr : Matrix.trace (spechtMat R σ) = ∑ i : Fin (spechtDim R), spechtMat R σ i i := rfl
  rw [← htr, spechtMat_def,
    ← LinearMap.trace_eq_matrix_trace ℝ
      (b := (EuclideanSpace.basisFun (Fin (spechtDim R)) ℝ).toBasis) (realSpechtRep R σ)]
  exact character_realSpechtRep R σ

/-! ### Complexification and real Schur orthogonality -/

/-- Complexification of `realSpechtRep R` acting on `EuclideanSpace ℂ (Fin (spechtDim R))`
with matrices `(spechtMat R σ).map Complex.ofReal`. -/
noncomputable def complexSpechtRep {n : ℕ} (R : n.Partition) :
    Representation ℂ (Equiv.Perm (Fin n)) (EuclideanSpace ℂ (Fin (spechtDim R))) where
  toFun σ := ((spechtMat R σ).map Complex.ofReal).toEuclideanLin
  map_one' := by
    have h1 : (spechtMat R (1 : Equiv.Perm (Fin n))).map Complex.ofReal = 1 := by
      rw [spechtMat_one]
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [h1, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
    rfl
  map_mul' σ τ := by
    have hm : ((spechtMat R (σ * τ)).map Complex.ofReal) =
        ((spechtMat R σ).map Complex.ofReal) * ((spechtMat R τ).map Complex.ofReal) := by
      rw [spechtMat_mul]
      ext i j
      simp [Matrix.mul_apply]
    rw [hm, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toLin_mul _ (EuclideanSpace.basisFun (Fin (spechtDim R)) ℂ).toBasis _]
    rfl

theorem complexSpechtRep_toMatrix {n : ℕ} (R : n.Partition) (σ : Equiv.Perm (Fin n)) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (spechtDim R)) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin (spechtDim R)) ℂ).toBasis (complexSpechtRep R σ) =
      (spechtMat R σ).map Complex.ofReal := by
  have hdef : complexSpechtRep R σ = ((spechtMat R σ).map Complex.ofReal).toEuclideanLin := rfl
  rw [hdef, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

theorem complexSpechtRep_isUnitary {n : ℕ} (R : n.Partition) (σ : Equiv.Perm (Fin n))
    (u v : EuclideanSpace ℂ (Fin (spechtDim R))) :
    ⟪complexSpechtRep R σ u, complexSpechtRep R σ v⟫_ℂ = ⟪u, v⟫_ℂ := by
  have hadj : (complexSpechtRep R σ).adjoint = complexSpechtRep R σ⁻¹ := by
    have h1 : complexSpechtRep R σ = ((spechtMat R σ).map Complex.ofReal).toEuclideanLin := rfl
    have h2 : complexSpechtRep R σ⁻¹ = ((spechtMat R σ⁻¹).map Complex.ofReal).toEuclideanLin := rfl
    rw [h1, h2, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    congr 1
    ext i j
    simp [spechtMat_inv_apply]
  calc
    ⟪complexSpechtRep R σ u, complexSpechtRep R σ v⟫_ℂ
      = ⟪u, (complexSpechtRep R σ).adjoint (complexSpechtRep R σ v)⟫_ℂ := by
          rw [LinearMap.adjoint_inner_right]
    _ = ⟪u, complexSpechtRep R σ⁻¹ (complexSpechtRep R σ v)⟫_ℂ := by rw [hadj]
    _ = ⟪u, v⟫_ℂ := by
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

theorem complexSpechtRep_nonempty_equiv_baseChange {n : ℕ} (R : n.Partition) :
    Nonempty ((complexSpechtRep R).Equiv (Representation.baseChange ℂ (realSpechtRep R))) := by
  let bℝ := (EuclideanSpace.basisFun (Fin (spechtDim R)) ℝ).toBasis
  let bℂ := (EuclideanSpace.basisFun (Fin (spechtDim R)) ℂ).toBasis
  let e : (ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin (spechtDim R))) ≃ₗ[ℂ]
      EuclideanSpace ℂ (Fin (spechtDim R)) :=
    (bℝ.baseChange ℂ).equiv bℂ (Equiv.refl _)
  have he_apply (k : Fin (spechtDim R)) : e (1 ⊗ₜ[ℝ] bℝ k) = bℂ k := by
    rw [← Module.Basis.baseChange_apply]
    dsimp only [e]
    rw [Module.Basis.equiv_apply, Equiv.refl_apply]
  refine ⟨(Representation.Equiv.mk e fun σ ↦ ?_).symm⟩
  apply (bℝ.baseChange ℂ).ext
  intro j
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.baseChange_apply,
    Module.Basis.baseChange_apply, LinearMap.baseChange_tmul]
  have hrep : realSpechtRep R σ (bℝ j) = ∑ i, spechtMat R σ i j • bℝ i := by
    rw [← Module.Basis.sum_repr bℝ (realSpechtRep R σ (bℝ j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← LinearMap.toMatrix_apply (v₁ := bℝ) (v₂ := bℝ), ← spechtMat_def]
  have hLHS : e (1 ⊗ₜ[ℝ] realSpechtRep R σ (bℝ j)) =
      ∑ i, (spechtMat R σ i j : ℂ) • bℂ i := by
    rw [hrep, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ (spechtMat R σ i j) (1 ⊗ₜ[ℝ] bℝ i),
      map_smul, he_apply]
    rfl
  have hRHS : complexSpechtRep R σ (e (1 ⊗ₜ[ℝ] bℝ j)) =
      ∑ i, (spechtMat R σ i j : ℂ) • bℂ i := by
    rw [he_apply, ← Module.Basis.sum_repr bℂ (complexSpechtRep R σ (bℂ j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← LinearMap.toMatrix_apply (v₁ := bℂ) (v₂ := bℂ), complexSpechtRep_toMatrix]
    simp
  rw [hLHS, hRHS]

theorem character_complexSpechtRep {n : ℕ} (R : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (complexSpechtRep R).character σ = (TauCeti.spechtChar R σ : ℂ) := by
  obtain ⟨e⟩ := complexSpechtRep_nonempty_equiv_baseChange R
  have hchar := congrFun (Representation.char_iso e) σ
  rw [hchar, Representation.character_baseChange, character_realSpechtRep]
  simp

theorem complexSpechtRep_isIrreducible {n : ℕ} (R : n.Partition) :
    (complexSpechtRep R).IsIrreducible := by
  refine Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one ?_
  obtain ⟨e⟩ := complexSpechtRep_nonempty_equiv_baseChange R
  rw [(intertwiningMapCongr e e).finrank_eq, Representation.finrank_intertwiningMap_baseChange]
  exact finrank_intertwiningMap_realSpechtRep_self R

theorem complexSpechtRep_nonempty_iso_spechtModuleℂ {n : ℕ} (R : n.Partition) :
    Nonempty (FDRep.of (complexSpechtRep R) ≅ TauCeti.spechtModuleℂ R) := by
  have _ : (complexSpechtRep R).IsIrreducible := complexSpechtRep_isIrreducible R
  have _ : CategoryTheory.Simple (FDRep.of (complexSpechtRep R)) :=
    (FDRep.simple_iff_isIrreducible (FDRep.of (complexSpechtRep R))).mpr ‹_›
  obtain ⟨μ, hμ, -⟩ :=
    TauCeti.existsUnique_nonempty_iso_spechtModuleℂ (FDRep.of (complexSpechtRep R))
  obtain ⟨iso⟩ := hμ
  have hch : (FDRep.of (complexSpechtRep R)).character = (TauCeti.spechtModuleℂ μ).character :=
    FDRep.char_iso iso
  have hRμ : R = μ := by
    apply TauCeti.spechtModuleℂ_character_injective
    ext σ
    dsimp only
    rw [TauCeti.character_spechtModuleℂ_intCast, TauCeti.character_spechtModuleℂ_intCast]
    have hσ := congrFun hch σ
    rw [FDRep.character_of, character_complexSpechtRep,
      TauCeti.character_spechtModuleℂ_intCast] at hσ
    exact hσ
  subst hRμ
  exact ⟨iso⟩

theorem pairwise_isEmpty_equiv_complexSpechtRep (n : ℕ) :
    Pairwise fun R₁ R₂ : n.Partition ↦
      IsEmpty ((complexSpechtRep R₁).Equiv (complexSpechtRep R₂)) := by
  intro R₁ R₂ hne
  refine ⟨fun e ↦ hne ?_⟩
  obtain ⟨iso₁⟩ := complexSpechtRep_nonempty_iso_spechtModuleℂ R₁
  obtain ⟨iso₂⟩ := complexSpechtRep_nonempty_iso_spechtModuleℂ R₂
  have iso12 : FDRep.of (complexSpechtRep R₁) ≅ FDRep.of (complexSpechtRep R₂) :=
    LinearEquiv.toFDRepIso e.toLinearEquiv fun g x ↦
      by simpa using LinearMap.congr_fun (e.isIntertwining' g) x
  exact (TauCeti.spechtModuleℂ_iso_iff R₁ R₂).mp ⟨iso₁.symm ≪≫ iso12 ≪≫ iso₂⟩

private noncomputable def complexSpechtContRep {n : ℕ} (R : n.Partition) :
    ContRepresentation ℂ (Equiv.Perm (Fin n)) (EuclideanSpace ℂ (Fin (spechtDim R))) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun σ ↦ (complexSpechtRep R σ).toContinuousLinearMap
      map_one' := by
        apply ContinuousLinearMap.ext
        intro v
        simp [one_apply_eq_self]
      map_mul' := fun σ τ ↦ by
        apply ContinuousLinearMap.ext
        intro v
        simp [mul_apply_eq_comp] }

private lemma complexSpechtContRep_isUnitary {n : ℕ} (R : n.Partition) :
    (complexSpechtContRep R).IsUnitary := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  intro σ v
  exact (LinearMap.norm_map_iff_inner_map_map (complexSpechtRep R σ)).mpr
    (complexSpechtRep_isUnitary R σ) v

/-- Real Schur orthogonality for Specht matrix elements in `ℂ`. -/
theorem sum_spechtMat_mul_spechtMat_complex {n : ℕ} (R R' : n.Partition)
    (a c : Fin (spechtDim R)) (b' d : Fin (spechtDim R')) :
    ∑ σ : Equiv.Perm (Fin n), (spechtMat R σ a c : ℂ) * (spechtMat R' σ b' d : ℂ) =
      if h : R = R' then
        if h ▸ a = b' ∧ h ▸ c = d then (n.factorial : ℂ) / (spechtDim R : ℂ) else 0
      else 0 := by
  let _ : TopologicalSpace (Equiv.Perm (Fin n)) := ⊥
  have _ : DiscreteTopology (Equiv.Perm (Fin n)) := ⟨rfl⟩
  have hcard : (Nat.card (Equiv.Perm (Fin n)) : ℂ) = (n.factorial : ℂ) := by
    simp [Nat.card_eq_fintype_card, Fintype.card_perm]
  have hne0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hinner : ∀ (μ : n.Partition) (σ : Equiv.Perm (Fin n)) (p q : Fin (spechtDim μ)),
      ⟪complexSpechtContRep μ σ (EuclideanSpace.basisFun (Fin (spechtDim μ)) ℂ q),
        EuclideanSpace.basisFun (Fin (spechtDim μ)) ℂ p⟫_ℂ = (spechtMat μ σ p q : ℂ) := by
    intro μ σ p q
    have hmat : (spechtMat μ σ p q : ℂ) =
        ⟪EuclideanSpace.basisFun (Fin (spechtDim μ)) ℂ p,
          complexSpechtContRep μ σ (EuclideanSpace.basisFun (Fin (spechtDim μ)) ℂ q)⟫_ℂ := by
      have hm := congrFun (congrFun (complexSpechtRep_toMatrix μ σ) p) q
      rw [Matrix.map_apply] at hm
      rw [← hm, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      rfl
    rw [← inner_conj_symm, ← hmat]
    simp
  by_cases hR : R = R'
  · subst hR
    simp only [↓reduceDIte]
    have hs := ContRepresentation.schur_orthogonality_basis_sum
      (complexSpechtContRep R) (complexSpechtContRep_isUnitary R)
      (complexSpechtRep_isIrreducible R)
      (EuclideanSpace.basisFun (Fin (spechtDim R)) ℂ) a c b' d
    simp only [hinner, hcard, Complex.conj_ofReal] at hs
    have hmul := congrArg ((n.factorial : ℂ) * ·) hs
    rw [← mul_assoc, mul_inv_cancel₀ hne0, one_mul] at hmul
    rw [hmul]
    by_cases ha : a = b' <;> by_cases hc : c = d <;>
      simp [ha, hc, div_eq_mul_inv, mul_comm]
  · rw [dite_eq_right hR]
    have hdistinct : ∀ f : ContIntertwiningMap (complexSpechtContRep R)
        (complexSpechtContRep R'), f.toContinuousLinearMap = 0 := by
      intro f
      have _ : (complexSpechtRep R).IsIrreducible := complexSpechtRep_isIrreducible R
      have _ : (complexSpechtRep R').IsIrreducible := complexSpechtRep_isIrreducible R'
      have _ : IsEmpty ((complexSpechtRep R).Equiv (complexSpechtRep R')) :=
        pairwise_isEmpty_equiv_complexSpechtRep n hR
      let fInt : Representation.IntertwiningMap (complexSpechtRep R) (complexSpechtRep R') :=
        ⟨f.toIntertwiningMap.toLinearMap, fun g ↦ LinearMap.ext fun x ↦
          DFunLike.congr_fun (f.isIntertwining' g) x⟩
      have hf0 : fInt = 0 := Subsingleton.elim _ _
      exact ContinuousLinearMap.ext fun x ↦
        congrArg (fun T : Representation.IntertwiningMap (complexSpechtRep R)
          (complexSpechtRep R') ↦ T x) hf0
    have hs := ContRepresentation.schur_orthogonality_distinct_sum
      (complexSpechtContRep R) (complexSpechtContRep R') (complexSpechtContRep_isUnitary R')
      hdistinct
      (EuclideanSpace.basisFun (Fin (spechtDim R)) ℂ c)
      (EuclideanSpace.basisFun (Fin (spechtDim R)) ℂ a)
      (EuclideanSpace.basisFun (Fin (spechtDim R')) ℂ d)
      (EuclideanSpace.basisFun (Fin (spechtDim R')) ℂ b')
    simp only [hinner, hcard, Complex.conj_ofReal] at hs
    have hmul := congrArg ((n.factorial : ℂ) * ·) hs
    rw [← mul_assoc, mul_inv_cancel₀ hne0, one_mul, mul_zero] at hmul
    exact hmul

/-- Real Schur orthogonality for Specht matrix elements in `ℝ`. -/
theorem sum_spechtMat_mul_spechtMat {n : ℕ} (R R' : n.Partition)
    (a c : Fin (spechtDim R)) (b' d : Fin (spechtDim R')) :
    ∑ σ : Equiv.Perm (Fin n), spechtMat R σ a c * spechtMat R' σ b' d =
      if h : R = R' then
        if h ▸ a = b' ∧ h ▸ c = d then (n.factorial : ℝ) / (spechtDim R : ℝ) else 0
      else 0 := by
  apply Complex.ofReal_injective
  have hc := sum_spechtMat_mul_spechtMat_complex R R' a c b' d
  push_cast
  convert hc using 1
  split_ifs <;> simp

end

end Papers.arxiv_2211_02544
