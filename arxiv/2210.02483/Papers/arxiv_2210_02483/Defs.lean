module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Refik Mansuroglu, Hanno Sahlmann, "No
   invariant perfect qubit codes", arXiv:2210.02483 (v2), https://arxiv.org/abs/2210.02483, DOI:
   https://doi.org/10.1007/JHEP02(2023)062. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.ScottBound
public import PaperLib.RepresentationTheory.SU2.FrobeniusSchur
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.RepresentationTheory.SU2.Irreducible

import PaperLib.RepresentationTheory.SU2.ClebschGordan
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Algebra.Monoid

/-!
# Basic Definitions: SU(2)-Invariant Tensors, Bipartitions, and Perfect Tensors

This module formalizes Section 2 (`Chapters/Basic_Def.tex`) of Mansuroglu and Sahlmann
(`arXiv:2210.02483v2`), establishing the canonical `SU(2)` spin-`1/2` representation,
multipartite tensor-product actions, ordered and subset bipartitions, composition of compatible
bipartitioned tensors, leg-permutation repartitions, and perfect tensors under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2210_02483.leviCivita`: the antisymmetric `2 × 2` Levi-Civita tensor `ε` and
  its Penrose binor resolution identity `leviCivita_binor_identity`.
* `Papers.arxiv_2210_02483.stdSpinHalf`: continuous unitary irreducible spin-`1/2`
  representation of `TauCeti.SU2` on `EuclideanSpace ℂ (Fin 2)`.
* `Papers.arxiv_2210_02483.tensorAction`: tensor-product unitary representation of `SU(2)` on
  `EuclideanSpace ℂ (∀ i : ι, Fin (d i + 1))`.
* `Papers.arxiv_2210_02483.IsInvariantTensor`: `SU(2)`-invariance of a multilinear state.
* `Papers.arxiv_2210_02483.bipartitionOp`, `Papers.arxiv_2210_02483.orderedBipartitionOp`:
  linear operators induced by subset and ordered-tuple bipartitions (`Chapters/Basic_Def.tex`,
  Definition 2.2), together with composition `orderedBipartitionMatrix_mul`.
* `Papers.arxiv_2210_02483.IsPerfectTensor`,
  `Papers.arxiv_2210_02483.IsInvariantPerfectTensor`: scaled partial-isometry condition
  `I† I = λ • 1` across all bipartitions with `2 * A.card ≤ n` (`Chapters/Basic_Def.tex`,
  Definition 2.3), connected to `Matrix.subsetMarginal` and leg permutations
  `permuteTensorHet` / `permuteTensor`.

## Source correspondence

* `Chapters/Basic_Def.tex`:
  - Definition 2.1 (`SU(2)`-invariant tensor): `IsInvariantTensor`.
  - Definition 2.2 (bipartition & composition): `bipartitionMatrix`, `bipartitionOp`,
    `orderedBipartitionMatrix`, `orderedBipartitionOp`, `orderedBipartitionMatrix_mul`.
  - Definition 2.3 (perfect tensor): `IsPerfectTensor`, `IsInvariantPerfectTensor`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Finset Matrix TauCeti TauCeti.SU2
open scoped InnerProductSpace

namespace Papers.arxiv_2210_02483

/-! ### 1. Explicit spin-1/2 representation and the Levi-Civita form -/

section SpinHalf

/-- The standard `2 × 2` antisymmetric Levi-Civita matrix `ε = [[0, 1], [-1, 0]]`. -/
def leviCivita : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 1], ![-1, 0]]

/-- Definitional unfolding of `leviCivita`. -/
theorem leviCivita_def : leviCivita = Matrix.of ![![0, 1], ![-1, 0]] := by rfl

@[simp]
theorem leviCivita_apply_zero_zero : leviCivita 0 0 = 0 := by rfl

@[simp]
theorem leviCivita_apply_zero_one : leviCivita 0 1 = 1 := by rfl

@[simp]
theorem leviCivita_apply_one_zero : leviCivita 1 0 = -1 := by rfl

@[simp]
theorem leviCivita_apply_one_one : leviCivita 1 1 = 0 := by rfl

@[simp]
theorem leviCivita_transpose : leviCivitaᵀ = -leviCivita := by
  rw [leviCivita_def]; ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem leviCivita_conjTranspose : leviCivitaᴴ = -leviCivita := by
  rw [leviCivita_def]; ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem leviCivita_mul_self : leviCivita * leviCivita = -1 := by
  rw [leviCivita_def]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem leviCivita_mul_conjTranspose : leviCivita * leviCivitaᴴ = 1 := by
  simp

theorem leviCivita_conjTranspose_mul : leviCivitaᴴ * leviCivita = 1 := by
  simp

/-- Penrose binor crossing identity `ε_{a,b} ε_{c,d} = δ_{a,c} δ_{b,d} - δ_{a,d} δ_{b,c}`
(`Chapters/thetaNet.tex`, eq. (B.3)). -/
theorem leviCivita_binor_identity (a b c d : Fin 2) :
    leviCivita a b * leviCivita c d =
      (if a = c ∧ b = d then 1 else 0) - (if a = d ∧ b = c then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

/-- Every `g : SU2` preserves the bilinear form `leviCivita`: `gᵀ * leviCivita * g = leviCivita`.
-/
@[simp]
theorem su2_transpose_mul_leviCivita_mul (g : SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ * leviCivita * (g : Matrix (Fin 2) (Fin 2) ℂ) =
      leviCivita := by
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := g.2.2
  rw [Matrix.det_fin_two] at hdet
  ext i j
  rw [leviCivita_def]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  · ring
  · linear_combination hdet
  · linear_combination -hdet
  · ring

/-- Explicit continuous unitary spin-`1/2` representation of `SU(2)` on `EuclideanSpace ℂ (Fin 2)`.
-/
def stdSpinHalf : ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin 2)) :=
  ContRepresentation.ofMonoidHom
    { toFun g := LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin (g : Matrix (Fin 2) (Fin 2) ℂ))
      map_one' := by ext x i; simp [Matrix.toLpLin_one]
      map_mul' g h := by ext x i; simp [Matrix.toLpLin_mul_same] }

/-- Definitional expansion of `stdSpinHalf`. -/
theorem stdSpinHalf_def :
    stdSpinHalf = ContRepresentation.ofMonoidHom
      { toFun := fun g : SU2 ↦ LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin (g : Matrix (Fin 2) (Fin 2) ℂ))
        map_one' := by ext x i; simp [Matrix.toLpLin_one]
        map_mul' g h := by ext x i; simp [Matrix.toLpLin_mul_same] } := by rfl

@[simp, grind =]
theorem stdSpinHalf_apply (g : SU2) (x : EuclideanSpace ℂ (Fin 2)) :
    stdSpinHalf g x = Matrix.toEuclideanLin (g : Matrix (Fin 2) (Fin 2) ℂ) x := by rfl

/-- `stdSpinHalf` is continuous. -/
theorem continuous_stdSpinHalf : Continuous stdSpinHalf := by
  refine continuous_clm_apply.2 fun x ↦ ?_
  change Continuous fun g : SU2 ↦ WithLp.toLp 2 (fun i ↦ (stdSpinHalf g x).ofLp i)
  refine (EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  have heq : (fun g : SU2 ↦ (stdSpinHalf g x).ofLp i) =
      fun g : SU2 ↦ ∑ j : Fin 2, (g : Matrix (Fin 2) (Fin 2) ℂ) i j * x.ofLp j := by
    funext g; simp [stdSpinHalf_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  refine continuous_finsetSum _ fun j _ ↦ Continuous.mul ?_ continuous_const
  exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

/-- `stdSpinHalf` is unitary on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isUnitary_stdSpinHalf : ContRepresentation.IsUnitary stdSpinHalf := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  intro g
  refine (LinearMap.norm_map_iff_inner_map_map (stdSpinHalf g)).mpr fun v w ↦ ?_
  have hu : (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp g.2.1
  have hid : ((Matrix.toEuclideanLin (g : Matrix (Fin 2) (Fin 2) ℂ)).adjoint ∘ₗ
      Matrix.toEuclideanLin (g : Matrix (Fin 2) (Fin 2) ℂ)) = LinearMap.id := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← Matrix.toLpLin_mul_same,
      hu, Matrix.toLpLin_one]
  rw [stdSpinHalf_apply, stdSpinHalf_apply, ← LinearMap.adjoint_inner_right,
    ← LinearMap.comp_apply, hid, LinearMap.id_apply]

/-- `stdSpinHalf` is equivalent to `TauCeti.SU2.symPower 1`. -/
theorem nonempty_equiv_stdSpinHalf_symPower_one :
    Nonempty (stdSpinHalf.toRepresentation.Equiv (symPower 1)) := by
  let φ := (nonempty_equiv_su2IrrepModel 1).some
  have hchar : ∀ g : SU2,
      ContRepresentation.character stdSpinHalf continuous_stdSpinHalf g =
        ContRepresentation.character (su2IrrepModel 1).rep
          (su2IrrepModel 1).continuous_rep g := by
    intro g
    rw [character_su2IrrepModel, symPowerCharacter_apply, character_symPower_one_eq_trace,
      ContRepresentation.coe_character]
    have hlin : ContRepresentation.toRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin 2))
          stdSpinHalf g =
        Matrix.toEuclideanLin (g : Matrix (Fin 2) (Fin 2) ℂ) := by
      refine LinearMap.ext fun x ↦ ?_
      change stdSpinHalf g x = _
      rw [stdSpinHalf_apply]
    change LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2))
        (ContRepresentation.toRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin 2)) stdSpinHalf g) =
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)
    rw [hlin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis,
      LinearMap.toMatrix_toLin]
  obtain ⟨ψ⟩ := (nonempty_equiv_iff_character_eq stdSpinHalf continuous_stdSpinHalf
    (su2IrrepModel 1).rep (su2IrrepModel 1).continuous_rep).mpr hchar
  exact ⟨ψ.trans φ.symm⟩

/-- `stdSpinHalf` is irreducible. -/
theorem isIrreducible_stdSpinHalf : Representation.IsIrreducible stdSpinHalf.toRepresentation := by
  obtain ⟨e⟩ := nonempty_equiv_stdSpinHalf_symPower_one
  exact Representation.isIrreducible_of_linearEquiv e.symm.toLinearEquiv
    (fun g v ↦ by simpa using
      Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap g v)
    (isIrreducible_symPower 1)

end SpinHalf

/-! ### 2. Tensor-product SU(2) actions, bipartitions, and perfect tensors -/

section TensorDefinitions

/-- Extract the underlying matrix of a continuous representation on `EuclideanSpace ℂ (Fin k)`. -/
def siteMatrix {k : ℕ} (π : ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin k)))
    (g : SU2) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.toEuclideanLin.symm (π g).toLinearMap

/-- Definitional expansion of `siteMatrix`. -/
theorem siteMatrix_def {k : ℕ} (π : ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin k)))
    (g : SU2) : siteMatrix π g = Matrix.toEuclideanLin.symm (π g).toLinearMap := by rfl

@[simp]
theorem toEuclideanLin_siteMatrix {k : ℕ}
    (π : ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin k))) (g : SU2) :
    Matrix.toEuclideanLin (siteMatrix π g) = (π g).toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

@[simp]
theorem siteMatrix_stdSpinHalf (g : SU2) :
    siteMatrix stdSpinHalf g = (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_siteMatrix]
  ext x i; rfl

@[simp]
theorem siteMatrix_one {k : ℕ}
    (π : ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin k))) :
    siteMatrix π 1 = 1 := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun x ↦ ?_
  simp [Matrix.toLpLin_one]

@[simp]
theorem siteMatrix_mul {k : ℕ}
    (π : ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin k))) (g h : SU2) :
    siteMatrix π (g * h) = siteMatrix π g * siteMatrix π h := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_siteMatrix, Matrix.toLpLin_mul_same, toEuclideanLin_siteMatrix,
    toEuclideanLin_siteMatrix, map_mul]
  rfl

theorem siteMatrix_conjTranspose_mul {k : ℕ}
    {π : ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin k))}
    (hπ : ContRepresentation.IsUnitary π) (g : SU2) :
    (siteMatrix π g)ᴴ * siteMatrix π g = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    toEuclideanLin_siteMatrix, Matrix.toLpLin_one]
  refine LinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.id_apply]
  exact hπ.inner_map_map g y x

theorem siteMatrix_mul_conjTranspose {k : ℕ}
    {π : ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin k))}
    (hπ : ContRepresentation.IsUnitary π) (g : SU2) :
    siteMatrix π g * (siteMatrix π g)ᴴ = 1 := by
  have hinv' : siteMatrix π g * siteMatrix π g⁻¹ = 1 := by
    rw [← siteMatrix_mul, mul_inv_cancel, siteMatrix_one]
  calc siteMatrix π g * (siteMatrix π g)ᴴ
      = siteMatrix π g * ((siteMatrix π g)ᴴ * (siteMatrix π g * siteMatrix π g⁻¹)) := by
        rw [hinv', Matrix.mul_one]
    _ = siteMatrix π g * (((siteMatrix π g)ᴴ * siteMatrix π g) * siteMatrix π g⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = siteMatrix π g * siteMatrix π g⁻¹ := by
        rw [siteMatrix_conjTranspose_mul hπ g, Matrix.one_mul]
    _ = 1 := hinv'

/-- Tensor-product action of `SU(2)` on `EuclideanSpace ℂ (∀ i : ι, Fin (d i + 1))`. -/
def tensorAction {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (π : ∀ i : ι, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))) :
    ContRepresentation ℂ SU2 (EuclideanSpace ℂ (∀ i : ι, Fin (d i + 1))) :=
  ContRepresentation.ofMonoidHom
    { toFun g := LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin (Matrix.piKronecker fun i ↦ siteMatrix (π i) g))
      map_one' := by ext x σ; simp [Matrix.piKronecker_one, Matrix.toLpLin_one]
      map_mul' g h := by
        ext x σ
        simp only [siteMatrix_mul, ← Matrix.piKronecker_mul, Matrix.toLpLin_mul_same]
        rfl }

@[simp, grind =]
theorem tensorAction_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (π : ∀ i : ι, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))) (g : SU2)
    (x : EuclideanSpace ℂ (∀ i : ι, Fin (d i + 1))) :
    tensorAction π g x =
      Matrix.toEuclideanLin (Matrix.piKronecker fun i ↦ siteMatrix (π i) g) x := by rfl

/-- Definitional expansion of `tensorAction`. -/
theorem tensorAction_def {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (π : ∀ i : ι, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))) (g : SU2) :
    (tensorAction π g).toLinearMap =
      Matrix.toEuclideanLin (Matrix.piKronecker fun i ↦ siteMatrix (π i) g) :=
  LinearMap.ext fun x ↦ tensorAction_apply π g x

/-- Continuity of `tensorAction π` when every site representation `π i` is continuous. -/
theorem continuous_tensorAction {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    {π : ∀ i : ι, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    (hπ : ∀ i, Continuous (π i)) : Continuous (tensorAction π) := by
  refine continuous_clm_apply.2 fun x ↦ ?_
  change Continuous fun g : SU2 ↦ WithLp.toLp 2 (fun σ ↦ (tensorAction π g x).ofLp σ)
  refine (EuclideanSpace.equiv _ ℂ).symm.continuous.comp (continuous_pi fun σ ↦ ?_)
  have heq : (fun g : SU2 ↦ (tensorAction π g x).ofLp σ) =
      fun g : SU2 ↦ ∑ τ, (∏ i, siteMatrix (π i) g (σ i) (τ i)) * x.ofLp τ := by
    funext g
    simp [tensorAction_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.piKronecker_apply]
  rw [heq]
  refine continuous_finsetSum _ fun τ _ ↦ Continuous.mul ?_ continuous_const
  refine continuous_finsetProd _ fun i _ ↦ ?_
  have hmat : (fun g : SU2 ↦ siteMatrix (π i) g (σ i) (τ i)) =
      fun g : SU2 ↦ (π i g (EuclideanSpace.single (τ i) (1 : ℂ))).ofLp (σ i) := by
    funext g
    have hL := congrArg (fun L ↦ (L (EuclideanSpace.single (τ i) (1 : ℂ))).ofLp (σ i))
      (toEuclideanLin_siteMatrix (π i) g)
    rw [Matrix.toLpLin_apply] at hL
    simp only [Matrix.mulVec, dotProduct, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hL ⊢
    exact hL.symm
  rw [hmat]
  exact ((continuous_apply (σ i)).comp
    (EuclideanSpace.equiv _ ℂ).continuous).comp ((continuous_clm_apply.1 (hπ i)) _)

/-- Unitarity of `tensorAction π` when every site representation `π i` is unitary. -/
theorem isUnitary_tensorAction {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    {π : ∀ i : ι, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    (hπ : ∀ i, ContRepresentation.IsUnitary (π i)) :
    ContRepresentation.IsUnitary (tensorAction π) := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  intro g
  refine (LinearMap.norm_map_iff_inner_map_map (tensorAction π g)).mpr fun v w ↦ ?_
  have hid : (tensorAction π g).toLinearMap.adjoint ∘ₗ (tensorAction π g).toLinearMap =
      LinearMap.id := by
    rw [tensorAction_def, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← Matrix.toLpLin_mul_same, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
    have h1 : Matrix.piKronecker (fun i ↦ (siteMatrix (π i) g)ᴴ * siteMatrix (π i) g) = 1 := by
      rw [show (fun i ↦ (siteMatrix (π i) g)ᴴ * siteMatrix (π i) g) =
          fun i ↦ (1 : Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ) from
        funext fun i ↦ siteMatrix_conjTranspose_mul (hπ i) g, Matrix.piKronecker_one]
    rw [h1, Matrix.toLpLin_one]
  change inner ℂ ((tensorAction π g).toLinearMap v) ((tensorAction π g).toLinearMap w) =
    inner ℂ v w
  rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, hid, LinearMap.id_apply]

/-- An `n`-valent tensor `I` is `SU(2)`-invariant under site representations `π` if
`tensorAction π g I = I` for all `g ∈ SU(2)`. -/
def IsInvariantTensor {n : ℕ} {d : Fin n → ℕ}
    (π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1))))
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) : Prop :=
  ∀ g : SU2, tensorAction π g I = I

/-- Definitional expansion of `IsInvariantTensor`. -/
theorem isInvariantTensor_def {n : ℕ} {d : Fin n → ℕ}
    (π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1))))
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    IsInvariantTensor π I = ∀ g : SU2, tensorAction π g I = I := by rfl

@[simp, grind =]
theorem isInvariantTensor_iff {n : ℕ} {d : Fin n → ℕ}
    (π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1))))
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    IsInvariantTensor π I ↔ ∀ g : SU2, tensorAction π g I = I := Iff.rfl

theorem isInvariantTensor_zero {n : ℕ} {d : Fin n → ℕ}
    (π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))) :
    IsInvariantTensor π 0 := fun g ↦ map_zero (tensorAction π g)

theorem isInvariantTensor_add {n : ℕ} {d : Fin n → ℕ}
    {π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    {I J : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))}
    (hI : IsInvariantTensor π I) (hJ : IsInvariantTensor π J) :
    IsInvariantTensor π (I + J) := fun g ↦ by rw [map_add, hI g, hJ g]

theorem isInvariantTensor_smul {n : ℕ} {d : Fin n → ℕ}
    {π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    (c : ℂ) {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))}
    (hI : IsInvariantTensor π I) :
    IsInvariantTensor π (c • I) := fun g ↦ by rw [map_smul, hI g]

/-- Canonical splitting `(∀ i : Fin n, α i) ≃ (∀ i : A, α i) × (∀ i : {i // i ∉ A}, α i)`. -/
def bipartitionEquiv {n : ℕ} (A : Finset (Fin n)) (α : Fin n → Type*) :
    (∀ i : Fin n, α i) ≃ (∀ i : A, α i) × (∀ i : {i : Fin n // i ∉ A}, α i) :=
  Equiv.piEquivPiSubtypeProd (fun i : Fin n ↦ i ∈ A) α

@[simp]
theorem bipartitionEquiv_symm_mem {n : ℕ} (A : Finset (Fin n)) {α : Fin n → Type*}
    (a : ∀ i : A, α i) (b : ∀ i : {i : Fin n // i ∉ A}, α i) {i : Fin n} (hi : i ∈ A) :
    (bipartitionEquiv A α).symm (a, b) i = a ⟨i, hi⟩ := by
  simp [bipartitionEquiv, hi]

@[simp]
theorem bipartitionEquiv_symm_notMem {n : ℕ} (A : Finset (Fin n)) {α : Fin n → Type*}
    (a : ∀ i : A, α i) (b : ∀ i : {i : Fin n // i ∉ A}, α i) {i : Fin n} (hi : i ∉ A) :
    (bipartitionEquiv A α).symm (a, b) i = b ⟨i, hi⟩ := by
  simp [bipartitionEquiv, hi]

/-- Matricization of a tensor `I` across the bipartition `(A, Aᶜ)`. -/
def bipartitionMatrix {n : ℕ} {d : Fin n → ℕ} (A : Finset (Fin n))
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    Matrix (∀ i : {i : Fin n // i ∉ A}, Fin (d i + 1)) (∀ i : A, Fin (d i + 1)) ℂ :=
  Matrix.of fun b a ↦ I.ofLp ((bipartitionEquiv A (fun i ↦ Fin (d i + 1))).symm (a, b))

/-- Definitional expansion of `bipartitionMatrix`. -/
theorem bipartitionMatrix_def {n : ℕ} {d : Fin n → ℕ} (A : Finset (Fin n))
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    bipartitionMatrix A I =
      Matrix.of fun b a ↦ I.ofLp ((bipartitionEquiv A (fun i ↦ Fin (d i + 1))).symm (a, b)) := by
  rfl

@[simp, grind =]
theorem bipartitionMatrix_apply {n : ℕ} {d : Fin n → ℕ} (A : Finset (Fin n))
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1)))
    (b : ∀ i : {i : Fin n // i ∉ A}, Fin (d i + 1)) (a : ∀ i : A, Fin (d i + 1)) :
    bipartitionMatrix A I b a =
      I.ofLp ((bipartitionEquiv A (fun i ↦ Fin (d i + 1))).symm (a, b)) := by rfl

/-- The linear map `H_A →ₗ[ℂ] H_{Aᶜ}` induced by a bipartition `A : Finset (Fin n)`. -/
def bipartitionOp {n : ℕ} {d : Fin n → ℕ} (A : Finset (Fin n))
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    EuclideanSpace ℂ (∀ i : A, Fin (d i + 1)) →ₗ[ℂ]
      EuclideanSpace ℂ (∀ i : {i : Fin n // i ∉ A}, Fin (d i + 1)) :=
  (bipartitionMatrix A I).toEuclideanLin

/-- Definitional expansion of `bipartitionOp`. -/
theorem bipartitionOp_def {n : ℕ} {d : Fin n → ℕ} (A : Finset (Fin n))
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    bipartitionOp A I = (bipartitionMatrix A I).toEuclideanLin := by rfl

theorem bipartitionOp_injective {n : ℕ} {d : Fin n → ℕ} (A : Finset (Fin n)) :
    Function.Injective (bipartitionOp (d := d) A) := by
  intro I J hIJ
  have hM := Matrix.toEuclideanLin.injective hIJ
  ext σ
  have he := congr_fun₂ hM (bipartitionEquiv A (fun i ↦ Fin (d i + 1)) σ).2
    (bipartitionEquiv A (fun i ↦ Fin (d i + 1)) σ).1
  simpa only [bipartitionMatrix_apply, Prod.mk.eta, Equiv.symm_apply_apply] using he

@[simp]
theorem bipartitionOp_eq_zero_iff {n : ℕ} {d : Fin n → ℕ} (A : Finset (Fin n))
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    bipartitionOp A I = 0 ↔ I = 0 := by
  have h0 : bipartitionMatrix A (0 : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) = 0 := by
    ext b a; simp
  refine ⟨fun h ↦ (bipartitionOp_injective A) ?_, fun h ↦ ?_⟩ <;>
    rw [h, bipartitionOp_def, h0, map_zero]

/-- Ordered-tuple bipartition matrix associated with an index ordering
`e : Fin k ⊕ Fin m ≃ Fin n`, modeling ordered bipartitions `(A, B)` (`Chapters/Basic_Def.tex`,
Definition 2.2). -/
def orderedBipartitionMatrix {n k m : ℕ} {d : Fin n → ℕ} (e : Fin k ⊕ Fin m ≃ Fin n)
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    Matrix (∀ j : Fin m, Fin (d (e (Sum.inr j)) + 1))
      (∀ i : Fin k, Fin (d (e (Sum.inl i)) + 1)) ℂ :=
  Matrix.of fun b a ↦
    I.ofLp fun r ↦ match hs : e.symm r with
      | Sum.inl i =>
          (e.eq_symm_apply.mp hs.symm) ▸ a i
      | Sum.inr j =>
          (e.eq_symm_apply.mp hs.symm) ▸ b j

/-- Ordered-tuple bipartition operator associated with `e : Fin k ⊕ Fin m ≃ Fin n`. -/
def orderedBipartitionOp {n k m : ℕ} {d : Fin n → ℕ} (e : Fin k ⊕ Fin m ≃ Fin n)
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    EuclideanSpace ℂ (∀ i : Fin k, Fin (d (e (Sum.inl i)) + 1)) →ₗ[ℂ]
      EuclideanSpace ℂ (∀ j : Fin m, Fin (d (e (Sum.inr j)) + 1)) :=
  (orderedBipartitionMatrix e I).toEuclideanLin

/-- Composition of two compatible ordered-bipartitioned tensors contracts over the shared
intermediate tuple (`Chapters/Basic_Def.tex`, Definition 2.2, eq. (2.2)). -/
theorem orderedBipartitionMatrix_mul {n₁ n₂ k m l : ℕ} {d₁ : Fin n₁ → ℕ} {d₂ : Fin n₂ → ℕ}
    (e₁ : Fin k ⊕ Fin m ≃ Fin n₁) (e₂ : Fin m ⊕ Fin l ≃ Fin n₂)
    (hd : ∀ j : Fin m, d₁ (e₁ (Sum.inr j)) = d₂ (e₂ (Sum.inl j)))
    (I : EuclideanSpace ℂ (∀ r : Fin n₁, Fin (d₁ r + 1)))
    (J : EuclideanSpace ℂ (∀ s : Fin n₂, Fin (d₂ s + 1)))
    (c : ∀ j : Fin l, Fin (d₂ (e₂ (Sum.inr j)) + 1))
    (a : ∀ i : Fin k, Fin (d₁ (e₁ (Sum.inl i)) + 1)) :
    (orderedBipartitionMatrix e₂ J *
      (orderedBipartitionMatrix e₁ I).submatrix
        (fun (b : ∀ j : Fin m, Fin (d₂ (e₂ (Sum.inl j)) + 1)) j ↦
          Fin.cast (congrArg (· + 1) (hd j).symm) (b j)) id) c a =
      ∑ b : ∀ j : Fin m, Fin (d₂ (e₂ (Sum.inl j)) + 1),
        orderedBipartitionMatrix e₁ I
          (fun j ↦ Fin.cast (congrArg (· + 1) (hd j).symm) (b j)) a *
          orderedBipartitionMatrix e₂ J c b := by
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

/-- A tensor `I` is **perfect** if for every bipartition `(A, Aᶜ)` with `|A| ≤ |Aᶜ|`
(`2 * A.card ≤ n`), `bipartitionOp A I` is a scaled partial isometry: `(I_A)† I_A = λ • 1` for
some real scalar `λ : ℝ`. -/
def IsPerfectTensor {n : ℕ} {d : Fin n → ℕ}
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) : Prop :=
  ∀ A : Finset (Fin n), 2 * A.card ≤ n →
    ∃ l : ℝ, (bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I = (l : ℂ) • LinearMap.id

/-- Definitional expansion of `IsPerfectTensor`. -/
theorem isPerfectTensor_def {n : ℕ} {d : Fin n → ℕ}
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    IsPerfectTensor I = (∀ A : Finset (Fin n), 2 * A.card ≤ n →
      ∃ l : ℝ, (bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I = (l : ℂ) • LinearMap.id) := by
  rfl

@[simp, grind =]
theorem isPerfectTensor_iff {n : ℕ} {d : Fin n → ℕ}
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    IsPerfectTensor I ↔ ∀ A : Finset (Fin n), 2 * A.card ≤ n →
      ∃ l : ℝ, (bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I = (l : ℂ) • LinearMap.id :=
  Iff.rfl

/-- An **invariant perfect tensor** (IPT) is a tensor that is both `SU(2)`-invariant and perfect.
-/
def IsInvariantPerfectTensor {n : ℕ} {d : Fin n → ℕ}
    (π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1))))
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) : Prop :=
  IsInvariantTensor π I ∧ IsPerfectTensor I

/-- Definitional expansion of `IsInvariantPerfectTensor`. -/
theorem isInvariantPerfectTensor_def {n : ℕ} {d : Fin n → ℕ}
    (π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1))))
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    IsInvariantPerfectTensor π I = (IsInvariantTensor π I ∧ IsPerfectTensor I) := by rfl

@[simp, grind =]
theorem isInvariantPerfectTensor_iff {n : ℕ} {d : Fin n → ℕ}
    (π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1))))
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    IsInvariantPerfectTensor π I ↔ IsInvariantTensor π I ∧ IsPerfectTensor I := Iff.rfl

/-- Matrix form of `(bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I = c • id`. -/
theorem bipartitionOp_adjoint_comp_eq_smul_iff {n : ℕ} {d : Fin n → ℕ}
    (A : Finset (Fin n)) (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) (c : ℂ) :
    (bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I = c • LinearMap.id ↔
      (bipartitionMatrix A I)ᴴ * bipartitionMatrix A I = c • 1 := by
  rw [bipartitionOp_def, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← Matrix.toLpLin_mul_same]
  have h1 : (c • (LinearMap.id : EuclideanSpace ℂ (∀ i : A, Fin (d i + 1)) →ₗ[ℂ] _)) =
      Matrix.toEuclideanLin (c • (1 : Matrix (∀ i : A, Fin (d i + 1)) _ ℂ)) := by
    ext x i; simp [Matrix.toLpLin_one]
  rw [h1]
  exact Matrix.toEuclideanLin.injective.eq_iff

/-- Relation between `bipartitionMatrix` Gramians and `Matrix.subsetMarginal` of pure states:
`subsetMarginal A (rankOneDensity (star ∘ I)) = (bipartitionMatrix A I)ᴴ * bipartitionMatrix A I`.
-/
theorem subsetMarginal_rankOneDensity_conj_eq_bipartitionMatrix_gram {n : ℕ} {d : Fin n → ℕ}
    (A : Finset (Fin n)) (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    Matrix.subsetMarginal A (Matrix.rankOneDensity (fun σ ↦ star (I.ofLp σ))) =
      (bipartitionMatrix A I)ᴴ * bipartitionMatrix A I := by
  ext a₁ a₂
  simp only [Matrix.subsetMarginal_apply, Matrix.rankOneDensity_apply, star_star,
    Matrix.mul_apply, Matrix.conjTranspose_apply, bipartitionMatrix_apply, bipartitionEquiv]

/-- Norm-squared identity for a scaled partial isometry: if `(I_A)† I_A = l • 1`, then
`‖I‖ ^ 2 = l * ∏ i ∈ A, (d i + 1)`. -/
theorem norm_sq_eq_scale_mul_dim_of_bipartitionOp {n : ℕ} {d : Fin n → ℕ}
    {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))} (A : Finset (Fin n)) {l : ℝ}
    (hl : (bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I = (l : ℂ) • LinearMap.id) :
    ‖I‖ ^ 2 = l * ∏ i ∈ A, ((d i : ℝ) + 1) := by
  have hmat := (bipartitionOp_adjoint_comp_eq_smul_iff A I (l : ℂ)).mp hl
  have htr : ((bipartitionMatrix A I)ᴴ * bipartitionMatrix A I).trace =
      (l : ℂ) * ∏ i ∈ A, ((d i : ℂ) + 1) := by
    rw [hmat, Matrix.trace_smul, Matrix.trace_one, Fintype.card_pi, smul_eq_mul]
    congr 1
    rw [← A.prod_coe_sort]
    simp [Fintype.card_fin]
  have hsum : ((bipartitionMatrix A I)ᴴ * bipartitionMatrix A I).trace =
      ((‖I‖ ^ 2 : ℝ) : ℂ) := by
    rw [← subsetMarginal_rankOneDensity_conj_eq_bipartitionMatrix_gram,
      Matrix.trace_subsetMarginal, Matrix.trace_rankOneDensity, EuclideanSpace.norm_sq_eq]
    push_cast
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [star_star, RCLike.star_def, RCLike.conj_mul]; norm_cast
  have heq : ((‖I‖ ^ 2 : ℝ) : ℂ) = ((l * ∏ i ∈ A, ((d i : ℝ) + 1) : ℝ) : ℂ) := by
    rw [← hsum, htr]; push_cast; rfl
  exact_mod_cast heq

/-- For a nontrivial tensor `I ≠ 0`, any scaling factor `λ` satisfying `(I_A)† I_A = λ • 1` is
strictly positive. -/
theorem IsPerfectTensor.scale_pos {n : ℕ} {d : Fin n → ℕ}
    {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))} (hI : I ≠ 0)
    (A : Finset (Fin n)) {l : ℝ}
    (hl : (bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I = (l : ℂ) • LinearMap.id) :
    0 < l := by
  have hnorm := norm_sq_eq_scale_mul_dim_of_bipartitionOp A hl
  have hpos : 0 < ‖I‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hI)
  have hdim : 0 < ∏ i ∈ A, ((d i : ℝ) + 1) := Finset.prod_pos fun i _ ↦ by positivity
  nlinarith

private lemma fin_val_congr {n : ℕ} {d : Fin n → ℕ} (f : ∀ k : Fin n, Fin (d k + 1))
    {a b : Fin n} (h : a = b) : (f a).val = (f b).val := by
  cases h; rfl

private def piPermEquiv {n : ℕ} {d : Fin n → ℕ} (σ : Equiv.Perm (Fin n)) :
    (∀ i : Fin n, Fin (d i + 1)) ≃ (∀ j : Fin n, Fin (d (σ.symm j) + 1)) where
  toFun ρ j := ρ (σ.symm j)
  invFun τ i := Fin.cast (congrArg (fun k ↦ d k + 1) (σ.symm_apply_apply i)) (τ (σ i))
  left_inv ρ := funext fun i ↦ Fin.ext (fin_val_congr ρ (σ.symm_apply_apply i))
  right_inv τ := funext fun j ↦ Fin.ext (fin_val_congr τ (σ.apply_symm_apply j))

@[simp]
private lemma piPermEquiv_apply {n : ℕ} {d : Fin n → ℕ} (σ : Equiv.Perm (Fin n))
    (ρ : ∀ i : Fin n, Fin (d i + 1)) (j : Fin n) :
    piPermEquiv σ ρ j = ρ (σ.symm j) := rfl

@[simp]
private lemma piPermEquiv_symm_apply_val {n : ℕ} {d : Fin n → ℕ} (σ : Equiv.Perm (Fin n))
    (τ : ∀ j : Fin n, Fin (d (σ.symm j) + 1)) (i : Fin n) :
    ((piPermEquiv (d := d) σ).symm τ i).val = (τ (σ i)).val := rfl

/-- Unitary permutation of tensor legs on a heterogeneous-spin multipartite space
`EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))`, sending leg `i` to slot `σ.symm i`. -/
def permuteTensorHet {n : ℕ} {d : Fin n → ℕ} (σ : Equiv.Perm (Fin n)) :
    EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (∀ j : Fin n, Fin (d (σ.symm j) + 1)) where
  toFun I := WithLp.toLp 2 fun τ ↦ I.ofLp ((piPermEquiv σ).symm τ)
  invFun I := WithLp.toLp 2 fun ρ ↦ I.ofLp (piPermEquiv σ ρ)
  left_inv I := by ext ρ; simp
  right_inv I := by ext τ; simp
  map_add' I J := by ext τ; rfl
  map_smul' c I := by ext τ; rfl
  norm_map' I := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp (piPermEquiv σ).symm fun ρ ↦ ‖I.ofLp ρ‖ ^ 2

@[simp, grind =]
theorem permuteTensorHet_apply {n : ℕ} {d : Fin n → ℕ} (σ : Equiv.Perm (Fin n))
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1)))
    (τ : ∀ j : Fin n, Fin (d (σ.symm j) + 1)) :
    (permuteTensorHet σ I).ofLp τ =
      I.ofLp fun i ↦
        Fin.cast (congrArg (fun k ↦ d k + 1) (σ.symm_apply_apply i)) (τ (σ i)) := by rfl

@[simp]
theorem permuteTensorHet_symm_apply {n : ℕ} {d : Fin n → ℕ} (σ : Equiv.Perm (Fin n))
    (I : EuclideanSpace ℂ (∀ j : Fin n, Fin (d (σ.symm j) + 1)))
    (ρ : ∀ i : Fin n, Fin (d i + 1)) :
    ((permuteTensorHet σ).symm I).ofLp ρ = I.ofLp fun j ↦ ρ (σ.symm j) := by rfl

theorem permuteTensorHet_refl {n : ℕ} {d : Fin n → ℕ}
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    permuteTensorHet (Equiv.refl (Fin n)) I = I := by
  ext τ
  exact congrArg I.ofLp (funext fun i ↦ Fin.ext rfl)

private lemma siteMatrix_cast_apply {n : ℕ} {d : Fin n → ℕ}
    (π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1))))
    (σ : Equiv.Perm (Fin n)) (g : SU2) (j : Fin n)
    (τ ρ : ∀ k : Fin n, Fin (d (σ.symm k) + 1)) :
    siteMatrix (π (σ.symm j)) g (τ j) (ρ j) =
      siteMatrix (π (σ.symm j)) g
        ((piPermEquiv σ).symm τ (σ.symm j))
        ((piPermEquiv σ).symm ρ (σ.symm j)) :=
  congrArg₂ (siteMatrix (π (σ.symm j)) g)
    (Fin.ext (fin_val_congr τ (σ.apply_symm_apply j)).symm)
    (Fin.ext (fin_val_congr ρ (σ.apply_symm_apply j)).symm)

/-- `SU(2)`-invariance is preserved under arbitrary heterogeneous leg permutations, transporting
the site representations along `σ.symm`. -/
theorem isInvariantTensor_permuteTensorHet {n : ℕ} {d : Fin n → ℕ}
    (π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1))))
    (σ : Equiv.Perm (Fin n)) {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))}
    (hI : IsInvariantTensor π I) :
    IsInvariantTensor (fun j ↦ π (σ.symm j)) (permuteTensorHet σ I) := by
  intro g
  ext τ
  have hg := congrArg (fun v : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1)) ↦
    v.ofLp ((piPermEquiv σ).symm τ)) (hI g)
  rw [tensorAction_apply, Matrix.toLpLin_apply] at hg ⊢
  simp only [Matrix.mulVec, dotProduct, Matrix.piKronecker_apply] at hg ⊢
  rw [← Equiv.sum_comp (piPermEquiv σ).symm] at hg
  refine Eq.trans ?_ hg
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  change (∏ j : Fin n, siteMatrix (π (σ.symm j)) g (τ j) (ρ j)) *
        I.ofLp ((piPermEquiv σ).symm ρ) =
      (∏ i : Fin n, siteMatrix (π i) g ((piPermEquiv σ).symm τ i)
        ((piPermEquiv σ).symm ρ i)) * I.ofLp ((piPermEquiv σ).symm ρ)
  congr 1
  rw [← Equiv.prod_comp σ.symm (fun i ↦
    siteMatrix (π i) g ((piPermEquiv σ).symm τ i) ((piPermEquiv σ).symm ρ i))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact siteMatrix_cast_apply π σ g j τ ρ

/-- Permuting tensor legs conjugates the bipartition operator across `A` into the bipartition
operator across `A.map σ.symm.toEmbedding` up to canonical coordinate reindexing, for arbitrary
heterogeneous local dimensions `d : Fin n → ℕ`. -/
theorem bipartitionOp_permuteTensorHet_adjoint_comp_iff {n : ℕ} {d : Fin n → ℕ}
    (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) (c : ℂ) :
    (bipartitionOp (d := fun j ↦ d (σ.symm j)) A (permuteTensorHet σ I)).adjoint ∘ₗ
        bipartitionOp (d := fun j ↦ d (σ.symm j)) A (permuteTensorHet σ I) = c • LinearMap.id ↔
      (bipartitionOp (d := d) (A.map σ.symm.toEmbedding) I).adjoint ∘ₗ
          bipartitionOp (d := d) (A.map σ.symm.toEmbedding) I = c • LinearMap.id := by
  refine (bipartitionOp_adjoint_comp_eq_smul_iff
      (d := fun j ↦ d (σ.symm j)) A (permuteTensorHet σ I) c).trans
    (Iff.trans ?_ (bipartitionOp_adjoint_comp_eq_smul_iff
      (d := d) (A.map σ.symm.toEmbedding) I c).symm)
  let mapA : A ≃ A.map σ.symm.toEmbedding :=
    { toFun i := ⟨σ.symm i.1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩
      invFun j := ⟨σ j.1, by
        obtain ⟨k, hk, hkj⟩ := Finset.mem_map.mp j.2
        have hsk : σ j.1 = k := (congrArg σ hkj).symm.trans (σ.apply_symm_apply k)
        exact hsk ▸ hk⟩
      left_inv i := Subtype.ext (σ.apply_symm_apply i.1)
      right_inv j := Subtype.ext (σ.symm_apply_apply j.1) }
  let mapB : {i : Fin n // i ∉ A} ≃ {j : Fin n // j ∉ A.map σ.symm.toEmbedding} :=
    { toFun i := ⟨σ.symm i.1, fun h ↦ by
        obtain ⟨k, hk, hki⟩ := Finset.mem_map.mp h
        have hik : i.1 = k := (σ.apply_symm_apply i.1).symm.trans (by
          simpa using congrArg σ hki.symm)
        exact i.2 (hik ▸ hk)⟩
      invFun j := ⟨σ j.1, fun h ↦ j.2 (Finset.mem_map.mpr ⟨_, h, by simp⟩)⟩
      left_inv i := Subtype.ext (σ.apply_symm_apply i.1)
      right_inv j := Subtype.ext (σ.symm_apply_apply j.1) }
  let eA : (∀ i : A, Fin (d (σ.symm i.1) + 1)) ≃
      (∀ j : A.map σ.symm.toEmbedding, Fin (d j.1 + 1)) :=
    { toFun a j := Fin.cast (congrArg (fun k ↦ d k + 1) (σ.symm_apply_apply j.1)) (a (mapA.symm j))
      invFun a' i := a' (mapA i)
      left_inv a := funext fun i ↦ Fin.ext (congrArg (fun x : A ↦ (a x).val) (mapA.left_inv i))
      right_inv a' := funext fun j ↦
        Fin.ext (congrArg (fun x : A.map σ.symm.toEmbedding ↦ (a' x).val) (mapA.right_inv j)) }
  let eB : (∀ i : {i : Fin n // i ∉ A}, Fin (d (σ.symm i.1) + 1)) ≃
      (∀ j : {j : Fin n // j ∉ A.map σ.symm.toEmbedding}, Fin (d j.1 + 1)) :=
    { toFun b j := Fin.cast (congrArg (fun k ↦ d k + 1) (σ.symm_apply_apply j.1)) (b (mapB.symm j))
      invFun b' i := b' (mapB i)
      left_inv b := funext fun i ↦
        Fin.ext (congrArg (fun x : {i : Fin n // i ∉ A} ↦ (b x).val) (mapB.left_inv i))
      right_inv b' := funext fun j ↦
        Fin.ext (congrArg (fun x : {j : Fin n // j ∉ A.map σ.symm.toEmbedding} ↦ (b' x).val)
          (mapB.right_inv j)) }
  have hsub : bipartitionMatrix (d := fun j ↦ d (σ.symm j)) A (permuteTensorHet σ I) =
      (bipartitionMatrix (d := d) (A.map σ.symm.toEmbedding) I).submatrix eB eA := by
    ext b a
    rw [bipartitionMatrix_apply, Matrix.submatrix_apply, bipartitionMatrix_apply,
      permuteTensorHet_apply]
    refine congrArg I.ofLp (funext fun k ↦ Fin.ext ?_)
    rw [Fin.val_cast]
    by_cases hk : σ k ∈ A
    · have hk' : k ∈ A.map σ.symm.toEmbedding := Finset.mem_map.mpr ⟨σ k, hk, by simp⟩
      have hL := congrArg Fin.val
        (bipartitionEquiv_symm_mem A (α := fun j ↦ Fin (d (σ.symm j) + 1)) a b hk)
      have hR := congrArg Fin.val
        (bipartitionEquiv_symm_mem (A.map σ.symm.toEmbedding) (α := fun i ↦ Fin (d i + 1))
          (eA a) (eB b) hk')
      exact hL.trans hR.symm
    · have hk' : k ∉ A.map σ.symm.toEmbedding := fun h ↦ by
        obtain ⟨y, hy, hyk⟩ := Finset.mem_map.mp h
        have hy_eq : y = σ k := (σ.apply_symm_apply y).symm.trans (congrArg σ hyk)
        exact hk (hy_eq ▸ hy)
      have hL := congrArg Fin.val
        (bipartitionEquiv_symm_notMem A (α := fun j ↦ Fin (d (σ.symm j) + 1)) a b hk)
      have hR := congrArg Fin.val
        (bipartitionEquiv_symm_notMem (A.map σ.symm.toEmbedding) (α := fun i ↦ Fin (d i + 1))
          (eA a) (eB b) hk')
      exact hL.trans hR.symm
  have hgram : (bipartitionMatrix (d := fun j ↦ d (σ.symm j)) A (permuteTensorHet σ I))ᴴ *
        bipartitionMatrix (d := fun j ↦ d (σ.symm j)) A (permuteTensorHet σ I) =
      ((bipartitionMatrix (d := d) (A.map σ.symm.toEmbedding) I)ᴴ *
        bipartitionMatrix (d := d) (A.map σ.symm.toEmbedding) I).submatrix eA eA := by
    rw [hsub]
    ext a₁ a₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp eB fun b ↦
      star (bipartitionMatrix (d := d) (A.map σ.symm.toEmbedding) I b (eA a₁)) *
        bipartitionMatrix (d := d) (A.map σ.symm.toEmbedding) I b (eA a₂)
  rw [hgram]
  constructor
  · intro h
    ext a₁' a₂'
    have he := congr_fun₂ h (eA.symm a₁') (eA.symm a₂')
    simpa [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, eA.symm.injective.eq_iff]
      using he
  · intro h
    ext a₁ a₂
    have he := congr_fun₂ h (eA a₁) (eA a₂)
    simpa [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, eA.injective.eq_iff]
      using he

/-- Perfectness is preserved under arbitrary heterogeneous permutations of tensor legs. -/
theorem isPerfectTensor_permuteTensorHet_iff {n : ℕ} {d : Fin n → ℕ} (σ : Equiv.Perm (Fin n))
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    IsPerfectTensor (d := fun j ↦ d (σ.symm j)) (permuteTensorHet σ I) ↔
      IsPerfectTensor (d := d) I := by
  constructor
  · intro h A hA
    have hcard : (A.map σ.toEmbedding).card = A.card := Finset.card_map _
    obtain ⟨l, hl⟩ := h (A.map σ.toEmbedding) (by omega)
    rw [bipartitionOp_permuteTensorHet_adjoint_comp_iff] at hl
    have hmap : (A.map σ.toEmbedding).map σ.symm.toEmbedding = A := by ext i; simp
    rw [hmap] at hl
    exact ⟨l, hl⟩
  · intro h A hA
    obtain ⟨l, hl⟩ := h (A.map σ.symm.toEmbedding) (by simpa using hA)
    exact ⟨l, (bipartitionOp_permuteTensorHet_adjoint_comp_iff σ A I (l : ℂ)).mpr hl⟩

/-- Unitary permutation of tensor legs on a uniform-spin multipartite space
`EuclideanSpace ℂ (Fin n → Fin (d + 1))`. -/
def permuteTensor {n d : ℕ} (σ : Equiv.Perm (Fin n)) :
    EuclideanSpace ℂ (Fin n → Fin (d + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → Fin (d + 1)) where
  toFun I := WithLp.toLp 2 fun τ ↦ I.ofLp (τ ∘ σ)
  invFun I := WithLp.toLp 2 fun τ ↦ I.ofLp (τ ∘ σ.symm)
  left_inv I := by ext τ; simp [Function.comp_def]
  right_inv I := by ext τ; simp [Function.comp_def]
  map_add' I J := by ext τ; rfl
  map_smul' c I := by ext τ; rfl
  norm_map' I := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl (Fin (d + 1))))
      fun τ ↦ ‖I.ofLp τ‖ ^ 2

@[simp, grind =]
theorem permuteTensor_apply {n d : ℕ} (σ : Equiv.Perm (Fin n))
    (I : EuclideanSpace ℂ (Fin n → Fin (d + 1))) (τ : Fin n → Fin (d + 1)) :
    (permuteTensor σ I).ofLp τ = I.ofLp (τ ∘ σ) := by rfl

@[simp]
theorem permuteTensor_refl {n d : ℕ} (I : EuclideanSpace ℂ (Fin n → Fin (d + 1))) :
    permuteTensor (Equiv.refl (Fin n)) I = I := by ext τ; rfl

theorem permuteTensor_trans {n d : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (I : EuclideanSpace ℂ (Fin n → Fin (d + 1))) :
    permuteTensor σ₂ (permuteTensor σ₁ I) = permuteTensor (σ₁.trans σ₂) I := by
  ext τ; rfl

theorem permuteTensor_eq_permuteTensorHet {n d : ℕ} (σ : Equiv.Perm (Fin n))
    (I : EuclideanSpace ℂ (Fin n → Fin (d + 1))) :
    permuteTensor σ I = permuteTensorHet (d := fun _ ↦ d) σ I := by
  ext τ
  exact congrArg I.ofLp (funext fun i ↦ Fin.ext rfl)

theorem isInvariantTensor_permuteTensor {n d : ℕ}
    (π : ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d + 1))))
    (σ : Equiv.Perm (Fin n)) {I : EuclideanSpace ℂ (Fin n → Fin (d + 1))}
    (hI : IsInvariantTensor (fun _ : Fin n ↦ π) I) :
    IsInvariantTensor (fun _ : Fin n ↦ π) (permuteTensor σ I) := by
  rw [permuteTensor_eq_permuteTensorHet]
  exact isInvariantTensor_permuteTensorHet (fun _ ↦ π) σ hI

/-- Permuting tensor legs conjugates the bipartition operator across `A` into the bipartition
operator across `A.map σ.symm.toEmbedding` up to canonical coordinate reindexing. -/
theorem bipartitionOp_permuteTensor_adjoint_comp_iff {n d : ℕ}
    (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (I : EuclideanSpace ℂ (Fin n → Fin (d + 1))) (c : ℂ) :
    (bipartitionOp (d := fun _ ↦ d) A (permuteTensor σ I)).adjoint ∘ₗ
        bipartitionOp (d := fun _ ↦ d) A (permuteTensor σ I) = c • LinearMap.id ↔
      (bipartitionOp (d := fun _ ↦ d) (A.map σ.symm.toEmbedding) I).adjoint ∘ₗ
          bipartitionOp (d := fun _ ↦ d) (A.map σ.symm.toEmbedding) I = c • LinearMap.id := by
  rw [permuteTensor_eq_permuteTensorHet]
  exact bipartitionOp_permuteTensorHet_adjoint_comp_iff σ A I c

/-- Perfectness is preserved under arbitrary permutations of tensor legs. -/
theorem isPerfectTensor_permuteTensor_iff {n d : ℕ} (σ : Equiv.Perm (Fin n))
    (I : EuclideanSpace ℂ (Fin n → Fin (d + 1))) :
    IsPerfectTensor (permuteTensor σ I) ↔ IsPerfectTensor I := by
  rw [permuteTensor_eq_permuteTensorHet]
  exact isPerfectTensor_permuteTensorHet_iff σ I

end TensorDefinitions

end Papers.arxiv_2210_02483
