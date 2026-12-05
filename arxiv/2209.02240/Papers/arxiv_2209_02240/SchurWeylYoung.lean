/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Gao, Nengkun Yu, "Sample optimal
   tomography of quantum Markov chains", arXiv:2209.02240, https://arxiv.org/abs/2209.02240,
   DOI: https://doi.org/10.1109/TIT.2025.3584694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_02240.Prelims
public import Papers.arxiv_2209_02240.SchattenLp
public import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Decomposition
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

import Mathlib.CategoryTheory.Preadditive.Schur
import TauCeti.Combinatorics.Young.HookLength.Basic
import TauCeti.Combinatorics.Young.Kostka
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Irreducible
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.SchurWeyl
import TauCeti.RepresentationTheory.Symmetric.RowColumnSubgroup
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength

/-!
# Schur–Weyl Decomposition, Central Young Projections, and Dimension Bounds

This module develops the central Young projections `P_μ` on `(ℂ^d)^{⊗ n}` via `TauCeti`'s
Schur–Weyl decomposition (`TauCeti.schurWeylDecomposition`), establishes Schur's lemma on each
irreducible `S_n × GL_d` block, and proves the combinatorial dimension bounds for Lemma 2.2.

## Main definitions

* `Papers.arxiv_2209_02240.permTensorMatrix`: permutation operator `P_π` on `Fin n → Fin d`.
* `Papers.arxiv_2209_02240.youngCentralIdemp` and `Papers.arxiv_2209_02240.youngProj`:
  central idempotent `e_μ ∈ ℂ[S_n]` and central Young projection `P_μ` on `(ℂ^d)^{⊗ n}`.

## Main results

* `Papers.arxiv_2209_02240.youngProj_mul_youngProj`, `sum_youngProj_eq_one`,
  `trace_youngProj`, `posSemidef_youngProj`: orthogonal resolution of identity with
  `Tr(P_μ) = dim(Specht(μ)) · dim(Weyl_d(μ))`.
* `Papers.arxiv_2209_02240.youngProj_mul_commuting_mul_youngProj`: Schur's lemma on
  `range(P_μ)` for `(S_n × GL_d)`-commuting operators.
* `Papers.arxiv_2209_02240.spechtDim_mul_prod_rowLen_le` and `sum_weylDim_le`: dimension bounds
  needed for Lemma 2.2 (HHJ).
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum TauCeti
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate TensorProduct

public section

/-! ### Permutation matrices and tensor-power bridge -/

section PermTensor

/-- Permutation matrix `P_π` on `Fin n → Fin d` matching `TauCeti.permTensorAction`:
`(P_π *ᵥ v) x = v (x ∘ π)`, i.e., `P_π |f⟩ = |f ∘ π⁻¹⟩`. -/
noncomputable def permTensorMatrix (n d : ℕ) (π : Equiv.Perm (Fin n)) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  Matrix.of fun x y => if x = fun i => y (π.symm i) then 1 else 0

/-- Entry formula for `permTensorMatrix`. -/
@[simp] theorem permTensorMatrix_apply (n d : ℕ) (π : Equiv.Perm (Fin n))
    (x y : Fin n → Fin d) :
    permTensorMatrix n d π x y = if x = fun i => y (π.symm i) then 1 else 0 := by
  unfold permTensorMatrix; rfl

/-- `permTensorMatrix` at the identity permutation is the identity matrix. -/
@[simp] theorem permTensorMatrix_one (n d : ℕ) : permTensorMatrix n d 1 = 1 := by
  ext x y
  have h1 : (1 : Equiv.Perm (Fin n)).symm = 1 := rfl
  simp [Matrix.one_apply, h1]

/-- `permTensorMatrix` is multiplicative in `π`. -/
theorem permTensorMatrix_mul (n d : ℕ) (π σ : Equiv.Perm (Fin n)) :
    permTensorMatrix n d (π * σ) = permTensorMatrix n d π * permTensorMatrix n d σ := by
  ext x z
  simp only [permTensorMatrix_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (fun i => z (σ.symm i))]
  · have hcomp : (fun i => z ((π * σ).symm i)) = (fun i => z (σ.symm (π.symm i))) := by
      funext i
      change z ((π * σ)⁻¹ i) = z ((σ⁻¹ * π⁻¹) i)
      rw [_root_.mul_inv_rev]
    rw [hcomp]
    by_cases h : x = fun i => z (σ.symm (π.symm i))
    · simp [h]
    · simp [h]
  · intro y _ hy; simp [hy]
  · simp

/-- Conjugate transpose of `permTensorMatrix π` is `permTensorMatrix π⁻¹`. -/
@[simp] theorem permTensorMatrix_conjTranspose (n d : ℕ) (π : Equiv.Perm (Fin n)) :
    (permTensorMatrix n d π)ᴴ = permTensorMatrix n d π⁻¹ := by
  ext x y
  simp only [conjTranspose_apply, permTensorMatrix_apply]
  have hpi : (π⁻¹).symm = π := rfl
  rw [hpi]
  have hiff : (y = fun i => x (π.symm i)) ↔ (x = fun i => y (π i)) := by
    constructor <;> intro h <;> funext i
    · rw [h]; simp
    · rw [h]; simp
  by_cases h1 : y = fun i => x (π.symm i)
  · have h2 : x = fun i => y (π i) := hiff.mp h1
    rw [show (if y = fun i => x (π.symm i) then (1 : ℂ) else 0) = 1 from by simp [h1],
      show (if x = fun i => y (π i) then (1 : ℂ) else 0) = 1 from by simp [h2], star_one]
  · have h2 : x ≠ fun i => y (π i) := fun h => h1 (hiff.mpr h)
    rw [show (if y = fun i => x (π.symm i) then (1 : ℂ) else 0) = 0 from by simp [h1],
      show (if x = fun i => y (π i) then (1 : ℂ) else 0) = 0 from by simp [h2], star_zero]

/-- `permTensorMatrix π` is unitary: `P_π * P_πᴴ = 1`. -/
theorem permTensorMatrix_mul_conjTranspose (n d : ℕ) (π : Equiv.Perm (Fin n)) :
    permTensorMatrix n d π * (permTensorMatrix n d π)ᴴ = 1 := by
  rw [permTensorMatrix_conjTranspose, ← permTensorMatrix_mul, mul_inv_cancel, permTensorMatrix_one]

/-- `permTensorMatrix π` is unitary: `P_πᴴ * P_π = 1`. -/
theorem permTensorMatrix_conjTranspose_mul (n d : ℕ) (π : Equiv.Perm (Fin n)) :
    (permTensorMatrix n d π)ᴴ * permTensorMatrix n d π = 1 := by
  rw [permTensorMatrix_conjTranspose, ← permTensorMatrix_mul, inv_mul_cancel, permTensorMatrix_one]

/-- Action of `permTensorMatrix π` on a vector `v : (Fin n → Fin d) → ℂ`. -/
theorem permTensorMatrix_mulVec (n d : ℕ) (π : Equiv.Perm (Fin n))
    (v : (Fin n → Fin d) → ℂ) (x : Fin n → Fin d) :
    (permTensorMatrix n d π *ᵥ v) x = v (fun i => x (π i)) := by
  simp only [Matrix.mulVec, dotProduct, permTensorMatrix_apply]
  rw [Finset.sum_eq_single (fun i => x (π i))]
  · simp
  · intro y _ hy
    have hne : x ≠ fun i => y (π.symm i) := by
      intro h; apply hy; funext i; rw [h]; simp
    simp [hne]
  · simp

/-- `tensorPowerState n A` agrees with `TauCeti`'s `A.kroneckerPower (Fin n)`. -/
theorem tensorPowerState_eq_kroneckerPower {d : ℕ} (n : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    tensorPowerState n A = A.kroneckerPower (Fin n) := by
  ext x y
  simp [tensorPowerState_apply, Matrix.kroneckerPower_apply]

/-- `permTensorMatrix π` commutes with `tensorPowerState n A`. -/
theorem commute_permTensorMatrix_tensorPowerState (n d : ℕ) (π : Equiv.Perm (Fin n))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    permTensorMatrix n d π * tensorPowerState n A =
      tensorPowerState n A * permTensorMatrix n d π := by
  ext x y
  simp only [Matrix.mul_apply, permTensorMatrix_apply, tensorPowerState_apply]
  rw [Finset.sum_eq_single (fun i => x (π i)), Finset.sum_eq_single (fun i => y (π.symm i))]
  · have hx : (fun i => x (π (π.symm i))) = x := funext fun i => by simp
    rw [hx]
    simp only [↓reduceIte, one_mul, mul_one]
    exact (Finset.prod_congr rfl fun i _ => by simp).trans
      (Equiv.prod_comp π fun i => A (x i) (y (π.symm i)))
  · intro z _ hz; simp [hz]
  · simp
  · intro z _ hz
    have hne : x ≠ fun i => z (π.symm i) := by
      intro h; apply hz; funext i; rw [h]; simp
    simp [hne]
  · simp

/-- `tensorPowerState n 1 = 1`. -/
@[simp] theorem tensorPowerState_one {ι : Type*} [DecidableEq ι] (n : ℕ) :
    tensorPowerState n (1 : Matrix ι ι ℂ) = 1 := by
  ext x y
  simp only [tensorPowerState_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- For a unitary `U ∈ U(d)`, `tensorPowerState n U` is unitary. -/
theorem tensorPowerState_unitary_mul_conjTranspose {d : ℕ} (n : ℕ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) *
      (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ = 1 := by
  rw [tensorPowerState_conjTranspose, tensorPowerState_mul]
  have hU : (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  rw [hU, tensorPowerState_one]

/-- Matrix representation of `TauCeti.permTensorAction ℂ d n π` in `tensorPowerBasis ℂ d n`. -/
theorem toMatrix_permTensorAction (n d : ℕ) (π : Equiv.Perm (Fin n)) :
    LinearMap.toMatrix (TauCeti.tensorPowerBasis ℂ d n) (TauCeti.tensorPowerBasis ℂ d n)
        (TauCeti.permTensorAction ℂ d n π) =
      permTensorMatrix n d π := by
  ext x y
  rw [LinearMap.toMatrix_apply, TauCeti.permTensorAction_tensorPowerBasis,
    Module.Basis.repr_self, Finsupp.single_apply, permTensorMatrix_apply]
  by_cases h : x = fun i => y (π.symm i)
  · simp [h]
  · have h' : (fun i => y (π.symm i)) ≠ x := Ne.symm h
    simp [h, h']

/-- Matrix representation of `TauCeti.tensorPowerRep ℂ d n g` in `tensorPowerBasis ℂ d n`. -/
theorem toMatrix_tensorPowerRep (n d : ℕ) (g : GL (Fin d) ℂ) :
    LinearMap.toMatrix (TauCeti.tensorPowerBasis ℂ d n) (TauCeti.tensorPowerBasis ℂ d n)
        (TauCeti.tensorPowerRep ℂ d n g) =
      tensorPowerState n (g : Matrix (Fin d) (Fin d) ℂ) := by
  rw [tensorPowerState_eq_kroneckerPower, ← Matrix.toMatrix_piTensorProductMap_tensorPowerBasis]
  congr 1
  rw [TauCeti.tensorPowerRep, Representation.tensorPower_apply]
  congr 1
  funext _
  exact TauCeti.stdRep_apply ℂ d g

end PermTensor

/-! ### Central Young projections `youngProj` via Schur–Weyl decomposition -/

section YoungProjections

/-- Row length `μ_r` of partition `μ : n.Partition` (`0` for `r ≥ μ.parts.card`). -/
@[expose] def partRowLen {n : ℕ} (μ : n.Partition) (r : ℕ) : ℕ :=
  (YoungDiagram.ofPartition μ).rowLen r

/-- Characterization of `partRowLen` as the row length of `YoungDiagram.ofPartition μ`. -/
theorem partRowLen_eq {n : ℕ} (μ : n.Partition) (r : ℕ) :
    partRowLen μ r = (YoungDiagram.ofPartition μ).rowLen r := rfl

/-- Dimension `f^μ = dim_ℚ(Specht(μ))` of the Specht module of partition `μ`. -/
@[expose] noncomputable def spechtDim {n : ℕ} (μ : n.Partition) : ℕ :=
  Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ)

/-- Dimension `d_μ = dim_ℂ(Weyl_d(μ))` of the Weyl module of partition `μ` on `ℂ^d`. -/
@[expose] noncomputable def weylDim (d : ℕ) {n : ℕ} (μ : n.Partition) : ℕ :=
  Module.finrank ℂ (TauCeti.weylModuleOfShape ℂ d (YoungDiagram.ofPartition μ)).toSubmodule

/-- `spechtDim μ` is always strictly positive. -/
theorem spechtDim_pos {n : ℕ} (μ : n.Partition) : 0 < spechtDim μ :=
  TauCeti.finrank_spechtModule_pos (R := ℚ) μ

/-- `weylDim d μ` is strictly positive whenever `μ.parts.card ≤ d`. -/
theorem weylDim_pos {n : ℕ} (d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    0 < weylDim d μ := by
  have hcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ d := by
    rwa [YoungDiagram.colLen_zero_ofPartition]
  have : Nontrivial (TauCeti.weylModuleOfShape ℂ d (YoungDiagram.ofPartition μ)).toSubmodule :=
    TauCeti.nontrivial_weylModuleOfShape ℂ d (YoungDiagram.ofPartition μ) hcol
  exact Module.finrank_pos

/-- Sum of `partRowLen μ r` over `r : Fin d` equals `n` whenever `μ.parts.card ≤ d`. -/
theorem sum_partRowLen_eq {n d : ℕ} (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    ∑ r : Fin d, partRowLen μ r = n := by
  have hcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ d := by
    rwa [YoungDiagram.colLen_zero_ofPartition]
  have hcard : (YoungDiagram.ofPartition μ).card = n := YoungDiagram.card_ofPartition μ
  conv_rhs => rw [← hcard, YoungDiagram.card]
  have hcells : (YoungDiagram.ofPartition μ).cells =
      Finset.biUnion Finset.univ (fun r : Fin d =>
        (Finset.range (partRowLen μ r)).map
          ⟨fun c => (r.1, c), fun a b h => by simpa using h⟩) := by
    ext ⟨r, c⟩
    simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_map, Finset.mem_range, partRowLen]
    constructor
    · intro hrc
      have hr : r < d := by
        have h0 : (r, 0) ∈ YoungDiagram.ofPartition μ :=
          (YoungDiagram.ofPartition μ).isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le c⟩) hrc
        exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp h0) hcol
      exact ⟨⟨r, hr⟩, c, YoungDiagram.mem_iff_lt_rowLen.mp hrc, rfl⟩
    · rintro ⟨r', c', hc', heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact YoungDiagram.mem_iff_lt_rowLen.mpr hc'
  rw [hcells, Finset.card_biUnion]
  · simp [Finset.card_map]
  · intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨c₁, _, rfl⟩
    rcases hx₂ with ⟨c₂, _, heq⟩
    exact hne (Fin.ext (Prod.mk.inj heq).1.symm)

/-- Symmetric group characters satisfy `χ_μ(π⁻¹) = χ_μ(π)`. -/
theorem spechtChar_inv {n : ℕ} (μ : n.Partition) (π : Equiv.Perm (Fin n)) :
    TauCeti.spechtChar μ π⁻¹ = TauCeti.spechtChar μ π := by
  apply TauCeti.spechtChar_eq_of_partition_eq
  ext
  rw [← Equiv.Perm.fullCycleType_def, ← Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_inv]

/-- Central idempotent `e_μ = (f^μ / n!) ∑_{π ∈ S_n} χ_μ(π) · π` in `ℂ[S_n]`. -/
noncomputable def youngCentralIdemp {n : ℕ} (μ : n.Partition) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin n)) :=
  ((spechtDim μ : ℂ) / (n.factorial : ℂ)) •
    ∑ π : Equiv.Perm (Fin n), (TauCeti.spechtChar μ π : ℂ) • MonoidAlgebra.single π 1

/-- Central Young projection matrix `P_μ` on `Fin n → Fin d`. -/
noncomputable def youngProj (n d : ℕ) (μ : n.Partition) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ((spechtDim μ : ℂ) / (n.factorial : ℂ)) •
    ∑ π : Equiv.Perm (Fin n), (TauCeti.spechtChar μ π : ℂ) • permTensorMatrix n d π

/-- `youngProj n d μ` is the matrix of `permTensorActionAlgHom ℂ d n (youngCentralIdemp μ)`. -/
theorem toMatrix_permTensorActionAlgHom_youngCentralIdemp (n d : ℕ) (μ : n.Partition) :
    LinearMap.toMatrix (TauCeti.tensorPowerBasis ℂ d n) (TauCeti.tensorPowerBasis ℂ d n)
        (TauCeti.permTensorActionAlgHom ℂ d n (youngCentralIdemp μ)) =
      youngProj n d μ := by
  simp only [youngCentralIdemp, youngProj, map_smul, map_sum,
    TauCeti.permTensorActionAlgHom_def, Representation.asAlgebraHom_single_one]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [toMatrix_permTensorAction]

/-- `youngCentralIdemp μ` is central in `ℂ[S_n]`: it commutes with every `π ∈ S_n`. -/
theorem youngCentralIdemp_commute_single {n : ℕ} (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    youngCentralIdemp μ * MonoidAlgebra.single σ 1 =
      MonoidAlgebra.single σ 1 * youngCentralIdemp μ := by
  simp only [youngCentralIdemp, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  let eConj : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := (MulAut.conj σ).toEquiv
  refine (Equiv.sum_comp eConj
    (fun π => (TauCeti.spechtChar μ π : ℂ) • (MonoidAlgebra.single π (1 : ℂ) *
      MonoidAlgebra.single σ (1 : ℂ)))).symm.trans ?_
  refine Finset.sum_congr rfl fun π _ => ?_
  have heConj : eConj π = σ * π * σ⁻¹ := rfl
  rw [heConj, TauCeti.spechtChar_conj]
  simp only [MonoidAlgebra.single_mul_single, mul_one, inv_mul_cancel_right]

/-- Antipode leaves `youngCentralIdemp μ` invariant. -/
theorem antipode_youngCentralIdemp {n : ℕ} (μ : n.Partition) :
    HopfAlgebra.antipode ℂ (youngCentralIdemp μ) = youngCentralIdemp μ := by
  simp only [youngCentralIdemp, map_smul, map_sum]
  congr 1
  refine (Finset.sum_congr rfl fun π _ => ?_).trans
    (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
      (fun π => (TauCeti.spechtChar μ π : ℂ) • MonoidAlgebra.single π (1 : ℂ)))
  simp only [Equiv.inv_apply, spechtChar_inv, MonoidAlgebra.antipode_single,
    HopfAlgebra.antipode_one]

/-- `youngCentralIdemp μ` acts as `δ_{μ, ρ} • id` on the irreducible Specht module
`spechtModuleℂ ρ`. -/
theorem asAlgebraHom_youngCentralIdemp_spechtModuleℂ {n : ℕ} (μ ρ : n.Partition) :
    Representation.asAlgebraHom (TauCeti.spechtModuleℂ ρ).ρ (youngCentralIdemp μ) =
      (if μ = ρ then (1 : ℂ) else 0) • LinearMap.id := by
  let fMap : (TauCeti.spechtModuleℂ ρ) →ₗ[ℂ] (TauCeti.spechtModuleℂ ρ) :=
    Representation.asAlgebraHom (TauCeti.spechtModuleℂ ρ).ρ (youngCentralIdemp μ)
  let fRep : (CategoryTheory.forget₂ (FDRep ℂ (Equiv.Perm (Fin n)))
        (Rep ℂ (Equiv.Perm (Fin n)))).obj (TauCeti.spechtModuleℂ ρ) ⟶
      (CategoryTheory.forget₂ (FDRep ℂ (Equiv.Perm (Fin n)))
        (Rep ℂ (Equiv.Perm (Fin n)))).obj (TauCeti.spechtModuleℂ ρ) :=
    Rep.ofHom
      { toLinearMap := fMap
        isIntertwining' := fun σ => by
          change fMap ∘ₗ (TauCeti.spechtModuleℂ ρ).ρ σ =
            (TauCeti.spechtModuleℂ ρ).ρ σ ∘ₗ fMap
          ext v
          have hcomm := congrArg (fun a =>
            Representation.asAlgebraHom (TauCeti.spechtModuleℂ ρ).ρ a v)
            (youngCentralIdemp_commute_single μ σ)
          simpa [fMap, Representation.asAlgebraHom_single_one] using hcomm }
  let fEnd : (TauCeti.spechtModuleℂ ρ) ⟶ (TauCeti.spechtModuleℂ ρ) :=
    FDRep.forget₂HomLinearEquiv (TauCeti.spechtModuleℂ ρ) (TauCeti.spechtModuleℂ ρ) fRep
  obtain ⟨c, hc⟩ := CategoryTheory.endomorphism_simple_eq_smul_id (𝕜 := ℂ) fEnd
  have hact : fMap = c • LinearMap.id := by
    have hc' : fRep = c • CategoryTheory.CategoryStruct.id _ := by
      have h1 := congrArg
        (FDRep.forget₂HomLinearEquiv (TauCeti.spechtModuleℂ ρ) (TauCeti.spechtModuleℂ ρ)).symm
        hc.symm
      rw [LinearEquiv.symm_apply_apply, map_smul] at h1
      exact h1
    ext v
    have hv := LinearMap.congr_fun (congrArg (fun g => g.hom.toLinearMap) hc') v
    exact hv
  have htr_lhs : LinearMap.trace ℂ (TauCeti.spechtModuleℂ ρ) fMap =
      c * (spechtDim ρ : ℂ) := by
    rw [hact, map_smul, LinearMap.trace_id, smul_eq_mul, TauCeti.finrank_spechtModuleℂ]
    rfl
  have htr_rhs : LinearMap.trace ℂ (TauCeti.spechtModuleℂ ρ) fMap =
      if μ = ρ then (spechtDim μ : ℂ) else 0 := by
    simp only [fMap, youngCentralIdemp, map_smul, map_sum, Representation.asAlgebraHom_single_one,
      smul_eq_mul]
    have hsum : ∑ π : Equiv.Perm (Fin n),
        (TauCeti.spechtChar μ π : ℂ) *
          LinearMap.trace ℂ (TauCeti.spechtModuleℂ ρ) ((TauCeti.spechtModuleℂ ρ).ρ π) =
        if μ = ρ then (n.factorial : ℂ) else 0 := by
      have hcast := congrArg (Int.cast (R := ℂ))
        (TauCeti.sum_perm_spechtChar_mul_spechtChar μ ρ)
      push_cast at hcast
      convert hcast using 1
      refine Finset.sum_congr rfl fun π _ => ?_
      congr 1
      exact TauCeti.character_spechtModuleℂ_intCast ρ π
    rw [hsum]
    have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    split_ifs with h
    · exact div_mul_cancel₀ _ hfac_ne
    · simp
  have hc_eq : c = if μ = ρ then 1 else 0 := by
    have hdim_ne : (spechtDim ρ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (spechtDim_pos ρ).ne'
    have hEq := htr_lhs.symm.trans htr_rhs
    split_ifs at hEq ⊢ with h
    · subst h
      exact mul_right_cancel₀ hdim_ne (by simpa using hEq)
    · exact (mul_eq_zero.mp hEq).resolve_right hdim_ne
  exact hact.trans (by rw [hc_eq])

/-- Under `TauCeti.schurWeylDecomposition d n`, `permTensorActionAlgHom ℂ d n (youngCentralIdemp μ)`
acts as the projection onto the `μ`-th direct summand. -/
theorem schurWeylDecomposition_comp_youngCentralIdemp (n d : ℕ) (μ : n.Partition) :
    (TauCeti.schurWeylDecomposition d n).toLinearMap ∘ₗ
        TauCeti.permTensorActionAlgHom ℂ d n (youngCentralIdemp μ) =
      DirectSum.lmap (fun ρ : {ρ : n.Partition // ρ.parts.card ≤ d} =>
        (if μ = ρ.1 then (1 : ℂ) else 0) • LinearMap.id) ∘ₗ
      (TauCeti.schurWeylDecomposition d n).toLinearMap := by
  let Φ := (TauCeti.schurWeylDecomposition d n).toLinearEquiv
  have hact : TauCeti.permTensorActionAlgHom ℂ d n (youngCentralIdemp μ) =
      ((spechtDim μ : ℂ) / (n.factorial : ℂ)) •
        ∑ π : Equiv.Perm (Fin n), (TauCeti.spechtChar μ π : ℂ) •
          TauCeti.permTensorAction ℂ d n π := by
    simp [youngCentralIdemp, TauCeti.permTensorActionAlgHom_def]
  apply LinearMap.ext; intro v
  have hv : v = Φ.symm (Φ v) := (Φ.symm_apply_apply v).symm
  rw [hv]
  generalize Φ v = z
  refine DirectSum.induction_on z ?_ ?_ ?_
  · simp
  · intro ρ x
    refine TensorProduct.inductionOn x ?_ ?_
    · intro s w
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, hact, LinearMap.sum_apply,
        map_smul, map_sum]
      have hterm : ∀ π : Equiv.Perm (Fin n),
          Φ (TauCeti.permTensorAction ℂ d n π (Φ.symm (DirectSum.lof ℂ _ _ ρ (s ⊗ₜ[ℂ] w)))) =
            DirectSum.lof ℂ _ _ ρ (((TauCeti.spechtModuleℂ ρ.1).ρ π s) ⊗ₜ[ℂ] w) := by
        intro π
        have h1 := LinearMap.congr_fun
          (TauCeti.schurWeylDecomposition_comp_permTensorAction (n := d) (d := n) π)
          (Φ.symm (DirectSum.lof ℂ _ _ ρ (s ⊗ₜ[ℂ] w)))
        change Φ (TauCeti.permTensorAction ℂ d n π (Φ.symm (DirectSum.lof ℂ _ _ ρ (s ⊗ₜ[ℂ] w)))) =
          DirectSum.lmap (fun μ : {μ : n.Partition // μ.parts.card ≤ d} =>
            ((TauCeti.spechtModuleℂ μ.1).ρ π).rTensor _)
            (Φ (Φ.symm (DirectSum.lof ℂ _ _ ρ (s ⊗ₜ[ℂ] w)))) at h1
        rw [h1, Φ.apply_symm_apply, DirectSum.lmap_lof, LinearMap.rTensor_tmul]
      change ((spechtDim μ : ℂ) / (n.factorial : ℂ)) •
          ∑ π : Equiv.Perm (Fin n), (TauCeti.spechtChar μ π : ℂ) •
            Φ (TauCeti.permTensorAction ℂ d n π (Φ.symm (DirectSum.lof ℂ _ _ ρ (s ⊗ₜ[ℂ] w)))) =
        DirectSum.lmap (fun ρ : {ρ : n.Partition // ρ.parts.card ≤ d} =>
          (if μ = ρ.1 then (1 : ℂ) else 0) • LinearMap.id)
          (Φ (Φ.symm (DirectSum.lof ℂ _ _ ρ (s ⊗ₜ[ℂ] w))))
      rw [Φ.apply_symm_apply, DirectSum.lmap_lof, LinearMap.smul_apply, LinearMap.id_apply]
      simp_rw [hterm]
      let M := fun ρ' : {ρ' : n.Partition // ρ'.parts.card ≤ d} =>
        (TauCeti.spechtModuleℂ ρ'.1).V ⊗[ℂ]
          (TauCeti.schurFunctor d (YoungDiagram.ofPartition ρ'.1)).V
      have hsw : ((spechtDim μ : ℂ) / (n.factorial : ℂ)) •
          ∑ π : Equiv.Perm (Fin n), (TauCeti.spechtChar μ π : ℂ) •
            DirectSum.lof ℂ _ M ρ (((TauCeti.spechtModuleℂ ρ.1).ρ π s) ⊗ₜ[ℂ] w) =
          DirectSum.lof ℂ _ M ρ
            ((Representation.asAlgebraHom (TauCeti.spechtModuleℂ ρ.1).ρ
              (youngCentralIdemp μ) s) ⊗ₜ[ℂ] w) := by
        have h1 : ∀ π : Equiv.Perm (Fin n),
            (TauCeti.spechtChar μ π : ℂ) •
              DirectSum.lof ℂ _ M ρ (((TauCeti.spechtModuleℂ ρ.1).ρ π s) ⊗ₜ[ℂ] w) =
            DirectSum.lof ℂ _ M ρ
              (((TauCeti.spechtChar μ π : ℂ) • (TauCeti.spechtModuleℂ ρ.1).ρ π s) ⊗ₜ[ℂ] w) := by
          intro π; rw [← map_smul, TensorProduct.smul_tmul']
        simp_rw [h1]
        rw [← map_sum, ← map_smul]
        congr 1
        simp only [youngCentralIdemp, map_smul, map_sum, Representation.asAlgebraHom_single_one,
          LinearMap.smul_apply, LinearMap.sum_apply]
        rw [← TensorProduct.sum_tmul, TensorProduct.smul_tmul']
      rw [hsw, asAlgebraHom_youngCentralIdemp_spechtModuleℂ]
      by_cases hρ : μ = ρ.1
      · simp [hρ]; rfl
      · simp [hρ]
    · intro x y hx hy
      simp only [LinearMap.comp_apply, map_add] at hx hy ⊢
      rw [hx, hy]
  · intro x y hx hy
    simp only [LinearMap.comp_apply, map_add] at hx hy ⊢
    rw [hx, hy]

/-- `youngProj n d μ` is Hermitian. -/
theorem isHermitian_youngProj (n d : ℕ) (μ : n.Partition) :
    (youngProj n d μ).IsHermitian := by
  change (youngProj n d μ)ᴴ = youngProj n d μ
  simp only [youngProj, conjTranspose_smul, conjTranspose_sum, permTensorMatrix_conjTranspose]
  have hsc : star ((spechtDim μ : ℂ) / (n.factorial : ℂ)) =
      (spechtDim μ : ℂ) / (n.factorial : ℂ) := by
    simp
  rw [hsc]
  congr 1
  refine (Finset.sum_congr rfl fun π _ => ?_).trans
    (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
      (fun π => (TauCeti.spechtChar μ π : ℂ) • permTensorMatrix n d π))
  simp [spechtChar_inv]

/-- Central Young projections are orthogonal idempotents: `P_μ * P_ν = δ_{μ,ν} P_μ`. -/
theorem youngProj_mul_youngProj (n d : ℕ) (μ ν : n.Partition) :
    youngProj n d μ * youngProj n d ν = if μ = ν then youngProj n d μ else 0 := by
  rw [← toMatrix_permTensorActionAlgHom_youngCentralIdemp,
    ← toMatrix_permTensorActionAlgHom_youngCentralIdemp,
    ← LinearMap.toMatrix_comp]
  have hlin : TauCeti.permTensorActionAlgHom ℂ d n (youngCentralIdemp μ) ∘ₗ
      TauCeti.permTensorActionAlgHom ℂ d n (youngCentralIdemp ν) =
      if μ = ν then TauCeti.permTensorActionAlgHom ℂ d n (youngCentralIdemp μ) else 0 := by
    let Φ := (TauCeti.schurWeylDecomposition d n).toLinearEquiv
    suffices h : Φ.toLinearMap ∘ₗ
        (TauCeti.permTensorActionAlgHom ℂ d n (youngCentralIdemp μ) ∘ₗ
          TauCeti.permTensorActionAlgHom ℂ d n (youngCentralIdemp ν)) =
        Φ.toLinearMap ∘ₗ
          (if μ = ν then TauCeti.permTensorActionAlgHom ℂ d n (youngCentralIdemp μ) else 0) by
      exact LinearMap.ext fun v => Φ.injective (LinearMap.congr_fun h v)
    rw [← LinearMap.comp_assoc, schurWeylDecomposition_comp_youngCentralIdemp,
      LinearMap.comp_assoc, schurWeylDecomposition_comp_youngCentralIdemp,
      ← LinearMap.comp_assoc]
    split_ifs with h
    · subst h
      rw [schurWeylDecomposition_comp_youngCentralIdemp]
      congr 1
      apply DirectSum.linearMap_ext
      intro ρ
      apply LinearMap.ext; intro v
      by_cases hρ : μ = ρ.1 <;> simp [hρ]
    · rw [LinearMap.comp_zero]
      let M := fun ρ : {ρ : n.Partition // ρ.parts.card ≤ d} =>
        (TauCeti.spechtModuleℂ ρ.1).V ⊗[ℂ]
          (TauCeti.schurFunctor d (YoungDiagram.ofPartition ρ.1)).V
      have hzero : DirectSum.lmap (fun ρ =>
            (if μ = ρ.1 then (1 : ℂ) else 0) • (LinearMap.id (R := ℂ) (M := M ρ))) ∘ₗ
          DirectSum.lmap (fun ρ =>
            (if ν = ρ.1 then (1 : ℂ) else 0) • (LinearMap.id (R := ℂ) (M := M ρ))) = 0 := by
        apply DirectSum.linearMap_ext ℂ
        intro ρ
        apply LinearMap.ext; intro v
        by_cases h1 : μ = ρ.1 <;> by_cases h2 : ν = ρ.1
        · exact absurd (h1.trans h2.symm) h
        · simp [h2]
        · simp [h1]
        · simp [h2]
      rw [hzero, LinearMap.zero_comp]
  rw [hlin]
  split_ifs with h
  · rw [toMatrix_permTensorActionAlgHom_youngCentralIdemp]
  · simp

/-- `youngProj n d μ` vanishes whenever `μ.parts.card > d`. -/
theorem youngProj_eq_zero_of_lt_parts_card {n d : ℕ} {μ : n.Partition} (h : d < μ.parts.card) :
    youngProj n d μ = 0 := by
  rw [← toMatrix_permTensorActionAlgHom_youngCentralIdemp]
  have hlin : TauCeti.permTensorActionAlgHom ℂ d n (youngCentralIdemp μ) = 0 := by
    let Φ := (TauCeti.schurWeylDecomposition d n).toLinearEquiv
    suffices hΦ : Φ.toLinearMap ∘ₗ
        TauCeti.permTensorActionAlgHom ℂ d n (youngCentralIdemp μ) = Φ.toLinearMap ∘ₗ 0 by
      exact LinearMap.ext fun v => Φ.injective (LinearMap.congr_fun hΦ v)
    rw [schurWeylDecomposition_comp_youngCentralIdemp, LinearMap.comp_zero]
    let M := fun ρ : {ρ : n.Partition // ρ.parts.card ≤ d} =>
      (TauCeti.spechtModuleℂ ρ.1).V ⊗[ℂ]
        (TauCeti.schurFunctor d (YoungDiagram.ofPartition ρ.1)).V
    have hzero : DirectSum.lmap (fun ρ =>
        (if μ = ρ.1 then (1 : ℂ) else 0) • (LinearMap.id (R := ℂ) (M := M ρ))) = 0 := by
      apply DirectSum.linearMap_ext ℂ
      intro ρ
      apply LinearMap.ext; intro v
      have hne : μ ≠ ρ.1 := fun heq => by have hρ := ρ.2; rw [← heq] at hρ; omega
      simp [hne]
    rw [hzero, LinearMap.zero_comp]
  rw [hlin, map_zero]

/-- Central Young projections sum to the identity on `(ℂ^d)^{⊗ n}` (over `μ.parts.card ≤ d`). -/
theorem sum_youngProj_subtype_eq_one (n d : ℕ) :
    ∑ μ : {μ : n.Partition // μ.parts.card ≤ d}, youngProj n d μ.1 = 1 := by
  simp_rw [← toMatrix_permTensorActionAlgHom_youngCentralIdemp]
  rw [← map_sum]
  have hlin : ∑ μ : {μ : n.Partition // μ.parts.card ≤ d},
      TauCeti.permTensorActionAlgHom ℂ d n (youngCentralIdemp μ.1) = LinearMap.id := by
    let Φ := (TauCeti.schurWeylDecomposition d n).toLinearEquiv
    suffices hΦ : Φ.toLinearMap ∘ₗ
        (∑ μ : {μ : n.Partition // μ.parts.card ≤ d},
          TauCeti.permTensorActionAlgHom ℂ d n (youngCentralIdemp μ.1)) =
        Φ.toLinearMap ∘ₗ LinearMap.id by
      exact LinearMap.ext fun v => Φ.injective (LinearMap.congr_fun hΦ v)
    apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.id_apply, map_sum]
    have hterm : ∀ μ : {μ : n.Partition // μ.parts.card ≤ d},
        Φ.toLinearMap (TauCeti.permTensorActionAlgHom ℂ d n (youngCentralIdemp μ.1) v) =
          DirectSum.lmap (fun ρ : {ρ : n.Partition // ρ.parts.card ≤ d} =>
            (if μ.1 = ρ.1 then (1 : ℂ) else 0) • LinearMap.id) (Φ.toLinearMap v) :=
      fun μ => LinearMap.congr_fun (schurWeylDecomposition_comp_youngCentralIdemp n d μ.1) v
    simp_rw [hterm]
    generalize Φ.toLinearMap v = z
    refine DirectSum.induction_on z ?_ ?_ ?_
    · simp
    · intro ρ x
      rw [Finset.sum_eq_single ρ]
      · simp
      · intro μ _ hne
        have hne' : μ.1 ≠ ρ.1 := fun h => hne (Subtype.ext h)
        simp [hne']
      · simp
    · intro x y hx hy
      simp only [map_add, Finset.sum_add_distrib]
      rw [hx, hy]
  rw [hlin, LinearMap.toMatrix_id]

/-- Central Young projections sum to the identity over all partitions `μ : n.Partition`. -/
theorem sum_youngProj_eq_one (n d : ℕ) :
    ∑ μ : n.Partition, youngProj n d μ = 1 := by
  have hsub : ∑ μ : {μ : n.Partition // μ.parts.card ≤ d}, youngProj n d μ.1 =
      ∑ μ ∈ Finset.univ.filter (fun μ : n.Partition => μ.parts.card ≤ d), youngProj n d μ := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun μ : n.Partition => μ.parts.card ≤ d)
      (fun _ => by simp)]
  rw [← sum_youngProj_subtype_eq_one n d, hsub]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun μ _ hnot => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
  exact youngProj_eq_zero_of_lt_parts_card hnot

/-- `youngProj n d μ` is positive semidefinite. -/
theorem posSemidef_youngProj (n d : ℕ) (μ : n.Partition) :
    (youngProj n d μ).PosSemidef := by
  have h : youngProj n d μ = (youngProj n d μ)ᴴ * youngProj n d μ := by
    rw [(isHermitian_youngProj n d μ).eq, youngProj_mul_youngProj]
    simp
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- `youngProj n d μ` commutes with `permTensorMatrix n d σ`. -/
theorem commute_youngProj_permTensorMatrix (n d : ℕ) (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    youngProj n d μ * permTensorMatrix n d σ = permTensorMatrix n d σ * youngProj n d μ := by
  rw [← toMatrix_permTensorActionAlgHom_youngCentralIdemp, ← toMatrix_permTensorAction,
    ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  congr 1
  apply LinearMap.ext; intro v
  have h := congrArg (fun a => TauCeti.permTensorActionAlgHom ℂ d n a v)
    (youngCentralIdemp_commute_single μ σ)
  simpa [TauCeti.permTensorActionAlgHom_def, Representation.asAlgebraHom_single_one] using h

/-- `youngProj n d μ` commutes with `tensorPowerState n A` for any `A`. -/
theorem commute_youngProj_tensorPowerState (n d : ℕ) (μ : n.Partition)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    youngProj n d μ * tensorPowerState n A = tensorPowerState n A * youngProj n d μ := by
  simp only [youngProj, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [commute_permTensorMatrix_tensorPowerState]

/-- Trace of `youngProj n d μ` equals `spechtDim μ * weylDim d μ`. -/
theorem trace_youngProj (n d : ℕ) (μ : n.Partition) :
    (youngProj n d μ).trace = (spechtDim μ * weylDim d μ : ℂ) := by
  have hchar := TauCeti.char_weylRepOfShape_ofPartition_eq_sum_spechtChar (k := ℂ) (n := d) μ 1
  simp only [map_one, mul_one] at hchar
  have hchar_lhs : Representation.character
      (V := (TauCeti.weylModuleOfShape ℂ d (YoungDiagram.ofPartition μ)).toSubmodule)
      (TauCeti.weylRepOfShape ℂ d (YoungDiagram.ofPartition μ)) 1 = (weylDim d μ : ℂ) := by
    rw [Representation.char_one]; rfl
  have htr_lin : ∀ π : Equiv.Perm (Fin n),
      LinearMap.trace ℂ (⨂[ℂ]^n (Fin d → ℂ)) (TauCeti.permTensorAction ℂ d n π) =
        (permTensorMatrix n d π).trace := by
    intro π
    rw [LinearMap.trace_eq_matrix_trace ℂ (TauCeti.tensorPowerBasis ℂ d n),
      toMatrix_permTensorAction]
  simp only [youngProj, trace_smul, trace_sum, smul_eq_mul]
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have htr_sum : ∑ π : Equiv.Perm (Fin n),
      (TauCeti.spechtChar μ π : ℂ) * (permTensorMatrix n d π).trace =
      (n.factorial : ℂ) * (weylDim d μ : ℂ) := by
    have h2 : (weylDim d μ : ℂ) = (n.factorial : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n),
          (TauCeti.spechtChar μ π : ℂ) * (permTensorMatrix n d π).trace := by
      rw [← hchar_lhs, hchar]
      simp only [zsmul_eq_mul, htr_lin]
    rw [h2, mul_inv_cancel_left₀ hfac_ne]
  rw [htr_sum]
  field_simp

/-- **Schur's lemma on an irreducible `S_n × GL_d` tensor block**: any `ℂ`-linear endomorphism of
`spechtModuleℂ μ ⊗ schurFunctor d (ofPartition μ)` commuting with both `S_n` and `GL_d` is a
scalar multiple of the identity. -/
private theorem end_tensor_smul_id_of_commute {n d : ℕ} (μ : n.Partition) (hμ : μ.parts.card ≤ d)
    (T : Module.End ℂ ((TauCeti.spechtModuleℂ μ).V ⊗[ℂ]
      (TauCeti.schurFunctor d (YoungDiagram.ofPartition μ)).V))
    (hS : ∀ σ : Equiv.Perm (Fin n),
      T ∘ₗ ((TauCeti.spechtModuleℂ μ).ρ σ).rTensor _ =
        ((TauCeti.spechtModuleℂ μ).ρ σ).rTensor _ ∘ₗ T)
    (hG : ∀ g : GL (Fin d) ℂ,
      T ∘ₗ ((TauCeti.schurFunctor d (YoungDiagram.ofPartition μ)).ρ g).lTensor _ =
        ((TauCeti.schurFunctor d (YoungDiagram.ofPartition μ)).ρ g).lTensor _ ∘ₗ T) :
    ∃ c : ℂ, T = c • LinearMap.id := by
  let S := TauCeti.spechtModuleℂ μ
  let W := TauCeti.schurFunctor d (YoungDiagram.ofPartition μ)
  have hcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ d := by
    rwa [YoungDiagram.colLen_zero_ofPartition]
  have : CategoryTheory.Simple W := (TauCeti.simple_schurFunctor_iff d _).mpr hcol
  have : Nontrivial W.V := TauCeti.nontrivial_weylModuleOfShape ℂ d _ hcol
  let b := Module.finBasis ℂ S.V
  let block : Fin (Module.finrank ℂ S.V) → Fin (Module.finrank ℂ S.V) → Module.End ℂ W.V :=
    fun i j =>
      { toFun := fun w =>
          TensorProduct.lid ℂ W.V ((b.coord i).rTensor W.V (T (b j ⊗ₜ[ℂ] w)))
        map_add' := fun w₁ w₂ => by simp [TensorProduct.tmul_add]
        map_smul' := fun r w => by simp [TensorProduct.tmul_smul] }
  have hblock_inter : ∀ i j (g : GL (Fin d) ℂ) (w : W.V),
      block i j (W.ρ g w) = W.ρ g (block i j w) := by
    intro i j g w
    have hg := congrArg (fun f => f (b j ⊗ₜ[ℂ] w)) (hG g)
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul] at hg
    dsimp [block]
    rw [hg]
    have hcomm_coord : ∀ z : S.V ⊗[ℂ] W.V,
        TensorProduct.lid ℂ W.V ((b.coord i).rTensor W.V ((W.ρ g).lTensor S.V z)) =
          W.ρ g (TensorProduct.lid ℂ W.V ((b.coord i).rTensor W.V z)) := by
      intro z
      refine TensorProduct.inductionOn z (fun s' w' => by simp)
        (fun x y hx hy => by simp [hx, hy])
    exact hcomm_coord (T (b j ⊗ₜ[ℂ] w))
  have hblock_scalar : ∀ i j, ∃ c : ℂ, block i j = c • LinearMap.id := by
    intro i j
    let hRep : (CategoryTheory.forget₂ (FDRep ℂ (GL (Fin d) ℂ))
          (Rep ℂ (GL (Fin d) ℂ))).obj W ⟶
        (CategoryTheory.forget₂ (FDRep ℂ (GL (Fin d) ℂ))
          (Rep ℂ (GL (Fin d) ℂ))).obj W :=
      Rep.ofHom
        { toLinearMap := block i j
          isIntertwining' := fun g => by
            change block i j ∘ₗ W.ρ g = W.ρ g ∘ₗ block i j
            exact LinearMap.ext fun w => hblock_inter i j g w }
    let hEnd : W ⟶ W := FDRep.forget₂HomLinearEquiv W W hRep
    obtain ⟨c, hc⟩ := CategoryTheory.endomorphism_simple_eq_smul_id (𝕜 := ℂ) hEnd
    refine ⟨c, ?_⟩
    have hc' : hRep = c • CategoryTheory.CategoryStruct.id _ := by
      have h1 := congrArg (FDRep.forget₂HomLinearEquiv W W).symm hc.symm
      rw [LinearEquiv.symm_apply_apply, map_smul] at h1
      exact h1
    exact LinearMap.ext fun w =>
      LinearMap.congr_fun (congrArg (fun g => g.hom.toLinearMap) hc') w
  choose coeff hcoeff using hblock_scalar
  let F : Module.End ℂ S.V :=
    b.constr ℂ fun j => ∑ i, coeff i j • b i
  have hT_eq : T = F.rTensor W.V := by
    apply TensorProduct.ext'
    intro s w
    have hs : s = ∑ j, b.repr s j • b j := (b.sum_repr s).symm
    rw [hs]
    simp only [TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← TensorProduct.smul_tmul', map_smul, map_smul]
    congr 1
    have hdecomp : ∀ z : S.V ⊗[ℂ] W.V,
        z = ∑ i, b i ⊗ₜ[ℂ] (TensorProduct.lid ℂ W.V ((b.coord i).rTensor W.V z)) := by
      intro z
      refine TensorProduct.inductionOn z (fun s' w' => ?_)
        (fun x y hx hy => by
          simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
          rw [← hx, ← hy])
      simp only [LinearMap.rTensor_tmul, Module.Basis.coord_apply, TensorProduct.lid_tmul,
        TensorProduct.tmul_smul]
      simp_rw [TensorProduct.smul_tmul']
      rw [← TensorProduct.sum_tmul, b.sum_repr]
    rw [hdecomp (T (b j ⊗ₜ[ℂ] w))]
    simp only [LinearMap.rTensor_tmul, F, Module.Basis.constr_basis, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbi : TensorProduct.lid ℂ W.V ((b.coord i).rTensor W.V (T (b j ⊗ₜ[ℂ] w))) =
        coeff i j • w := by
      change block i j w = coeff i j • w
      rw [hcoeff i j]; simp
    rw [hbi, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W.V)
  let bW := Module.finBasis ℂ W.V
  have hcoord_ne : ∃ k, bW.coord k w₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hw₀
    rw [← bW.sum_repr w₀]
    exact Finset.sum_eq_zero fun k _ => by
      have hk : bW.repr w₀ k = 0 := by simpa [Module.Basis.coord_apply] using h k
      simp [hk]
  obtain ⟨k₀, hk₀⟩ := hcoord_ne
  have hF_inter : ∀ σ : Equiv.Perm (Fin n), F ∘ₗ S.ρ σ = S.ρ σ ∘ₗ F := by
    intro σ
    ext s
    have hσ := congrArg (fun f => f (s ⊗ₜ[ℂ] w₀)) (hS σ)
    rw [hT_eq] at hσ
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul] at hσ
    have hsub : (F (S.ρ σ s) - S.ρ σ (F s)) ⊗ₜ[ℂ] w₀ = 0 := by
      rw [TensorProduct.sub_tmul, hσ, sub_self]
    have hproj := congrArg (fun z => TensorProduct.rid ℂ S.V ((bW.coord k₀).lTensor S.V z)) hsub
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero] at hproj
    exact sub_eq_zero.mp ((smul_eq_zero.mp hproj).resolve_left hk₀)
  let hFRep : (CategoryTheory.forget₂ (FDRep ℂ (Equiv.Perm (Fin n)))
        (Rep ℂ (Equiv.Perm (Fin n)))).obj S ⟶
      (CategoryTheory.forget₂ (FDRep ℂ (Equiv.Perm (Fin n)))
        (Rep ℂ (Equiv.Perm (Fin n)))).obj S :=
    Rep.ofHom
      { toLinearMap := F
        isIntertwining' := fun σ => by
          change F ∘ₗ S.ρ σ = S.ρ σ ∘ₗ F
          exact hF_inter σ }
  let hFEnd : S ⟶ S := FDRep.forget₂HomLinearEquiv S S hFRep
  obtain ⟨c, hc⟩ := CategoryTheory.endomorphism_simple_eq_smul_id (𝕜 := ℂ) hFEnd
  refine ⟨c, ?_⟩
  rw [hT_eq]
  have hF_eq : F = c • LinearMap.id := by
    have hc' : hFRep = c • CategoryTheory.CategoryStruct.id _ := by
      have h1 := congrArg (FDRep.forget₂HomLinearEquiv S S).symm hc.symm
      rw [LinearEquiv.symm_apply_apply, map_smul] at h1
      exact h1
    exact LinearMap.ext fun s =>
      LinearMap.congr_fun (congrArg (fun g => g.hom.toLinearMap) hc') s
  rw [hF_eq]
  apply TensorProduct.ext'
  intro s w
  simp [TensorProduct.smul_tmul']

/-- **Schur's lemma for matrices on `range(youngProj n d μ)`**: any matrix `M` commuting with
`permTensorMatrix n d σ` (all `σ ∈ S_n`) and `tensorPowerState n g` (all `g ∈ GL (Fin d) ℂ`)
satisfies `youngProj n d μ * M * youngProj n d μ = c • youngProj n d μ`. -/
theorem youngProj_mul_commuting_mul_youngProj {n d : ℕ} (μ : n.Partition)
    (hμ : μ.parts.card ≤ d) (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hS : ∀ σ : Equiv.Perm (Fin n),
      M * permTensorMatrix n d σ = permTensorMatrix n d σ * M)
    (hG : ∀ g : GL (Fin d) ℂ,
      M * tensorPowerState n (g : Matrix (Fin d) (Fin d) ℂ) =
        tensorPowerState n (g : Matrix (Fin d) (Fin d) ℂ) * M) :
    ∃ c : ℂ, youngProj n d μ * M * youngProj n d μ = c • youngProj n d μ := by
  let B := TauCeti.tensorPowerBasis ℂ d n
  let Φ := (TauCeti.schurWeylDecomposition d n).toLinearEquiv
  let L : Module.End ℂ (⨂[ℂ]^n (Fin d → ℂ)) := Matrix.toLin B B M
  let P : Module.End ℂ (⨂[ℂ]^n (Fin d → ℂ)) :=
    TauCeti.permTensorActionAlgHom ℂ d n (youngCentralIdemp μ)
  let Mfam := fun ρ : {ρ : n.Partition // ρ.parts.card ≤ d} =>
    (TauCeti.spechtModuleℂ ρ.1).V ⊗[ℂ]
      (TauCeti.schurFunctor d (YoungDiagram.ofPartition ρ.1)).V
  let μSub : {ρ : n.Partition // ρ.parts.card ≤ d} := ⟨μ, hμ⟩
  let ιμ := DirectSum.lof ℂ {ρ : n.Partition // ρ.parts.card ≤ d} Mfam μSub
  let πμ := DirectSum.component ℂ {ρ : n.Partition // ρ.parts.card ≤ d} Mfam μSub
  let T : Module.End ℂ ((TauCeti.spechtModuleℂ μ).V ⊗[ℂ]
      (TauCeti.schurFunctor d (YoungDiagram.ofPartition μ)).V) :=
    πμ ∘ₗ Φ.toLinearMap ∘ₗ L ∘ₗ Φ.symm.toLinearMap ∘ₗ ιμ
  have hcomp_lmap : ∀ (f : ∀ ρ : {ρ : n.Partition // ρ.parts.card ≤ d}, Module.End ℂ (Mfam ρ)) (z),
      πμ (DirectSum.lmap f z) = f μSub (πμ z) := by
    intro f z
    refine DirectSum.induction_on z (by simp) ?_ (fun x y hx hy => by simp [hx, hy])
    intro ρ x
    rw [← DirectSum.lof_eq_of ℂ]
    change DirectSum.component ℂ _ Mfam μSub (DirectSum.lmap f (DirectSum.lof ℂ _ Mfam ρ x)) =
      f μSub (DirectSum.component ℂ _ Mfam μSub (DirectSum.lof ℂ _ Mfam ρ x))
    rw [DirectSum.lmap_lof]
    by_cases hρ : ρ = μSub
    · subst hρ; simp [DirectSum.component.lof_self]
    · rw [DirectSum.component.of, DirectSum.component.of]
      simp [hρ]
  have hLS : ∀ σ : Equiv.Perm (Fin n),
      L ∘ₗ TauCeti.permTensorAction ℂ d n σ = TauCeti.permTensorAction ℂ d n σ ∘ₗ L := by
    intro σ
    apply (LinearMap.toMatrix B B).injective
    rw [LinearMap.toMatrix_comp B B B, LinearMap.toMatrix_comp B B B,
      LinearMap.toMatrix_toLin, toMatrix_permTensorAction, hS σ]
  have hLG : ∀ g : GL (Fin d) ℂ,
      L ∘ₗ TauCeti.tensorPowerRep ℂ d n g = TauCeti.tensorPowerRep ℂ d n g ∘ₗ L := by
    intro g
    apply (LinearMap.toMatrix B B).injective
    rw [LinearMap.toMatrix_comp B B B, LinearMap.toMatrix_comp B B B,
      LinearMap.toMatrix_toLin, toMatrix_tensorPowerRep, hG g]
  have hTS : ∀ σ : Equiv.Perm (Fin n),
      T ∘ₗ ((TauCeti.spechtModuleℂ μ).ρ σ).rTensor _ =
        ((TauCeti.spechtModuleℂ μ).ρ σ).rTensor _ ∘ₗ T := by
    intro σ
    apply LinearMap.ext; intro x
    have hΦσ := TauCeti.schurWeylDecomposition_comp_permTensorAction (n := d) (d := n) σ
    have h1 : Φ.symm (ιμ (((TauCeti.spechtModuleℂ μ).ρ σ).rTensor _ x)) =
        TauCeti.permTensorAction ℂ d n σ (Φ.symm (ιμ x)) := by
      apply Φ.injective
      have hcomp := LinearMap.congr_fun hΦσ (Φ.symm (ιμ x))
      change Φ (TauCeti.permTensorAction ℂ d n σ (Φ.symm (ιμ x))) =
        DirectSum.lmap (fun ρ : {ρ : n.Partition // ρ.parts.card ≤ d} =>
          ((TauCeti.spechtModuleℂ ρ.1).ρ σ).rTensor _) (Φ (Φ.symm (ιμ x))) at hcomp
      rw [Φ.apply_symm_apply, DirectSum.lmap_lof] at hcomp
      rw [Φ.apply_symm_apply, hcomp]
    have h2 : Φ (L (TauCeti.permTensorAction ℂ d n σ (Φ.symm (ιμ x)))) =
        DirectSum.lmap (fun ρ : {ρ : n.Partition // ρ.parts.card ≤ d} =>
          ((TauCeti.spechtModuleℂ ρ.1).ρ σ).rTensor _) (Φ (L (Φ.symm (ιμ x)))) := by
      have hcomm : L (TauCeti.permTensorAction ℂ d n σ (Φ.symm (ιμ x))) =
          TauCeti.permTensorAction ℂ d n σ (L (Φ.symm (ιμ x))) :=
        LinearMap.congr_fun (hLS σ) (Φ.symm (ιμ x))
      rw [hcomm]
      exact LinearMap.congr_fun hΦσ (L (Φ.symm (ιμ x)))
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [h1, h2, hcomp_lmap]
  have hTG : ∀ g : GL (Fin d) ℂ,
      T ∘ₗ ((TauCeti.schurFunctor d (YoungDiagram.ofPartition μ)).ρ g).lTensor _ =
        ((TauCeti.schurFunctor d (YoungDiagram.ofPartition μ)).ρ g).lTensor _ ∘ₗ T := by
    intro g
    apply LinearMap.ext; intro x
    have hΦg := TauCeti.schurWeylDecomposition_comp_tensorPowerRep (n := d) (d := n) g
    have h1 : Φ.symm (ιμ
        (((TauCeti.schurFunctor d (YoungDiagram.ofPartition μ)).ρ g).lTensor _ x)) =
        TauCeti.tensorPowerRep ℂ d n g (Φ.symm (ιμ x)) := by
      apply Φ.injective
      have hcomp := LinearMap.congr_fun hΦg (Φ.symm (ιμ x))
      change Φ (TauCeti.tensorPowerRep ℂ d n g (Φ.symm (ιμ x))) =
        DirectSum.lmap (fun ρ : {ρ : n.Partition // ρ.parts.card ≤ d} =>
          ((TauCeti.schurFunctor d (YoungDiagram.ofPartition ρ.1)).ρ g).lTensor _)
          (Φ (Φ.symm (ιμ x))) at hcomp
      rw [Φ.apply_symm_apply, DirectSum.lmap_lof] at hcomp
      rw [Φ.apply_symm_apply, hcomp]
    have h2 : Φ (L (TauCeti.tensorPowerRep ℂ d n g (Φ.symm (ιμ x)))) =
        DirectSum.lmap (fun ρ : {ρ : n.Partition // ρ.parts.card ≤ d} =>
          ((TauCeti.schurFunctor d (YoungDiagram.ofPartition ρ.1)).ρ g).lTensor _)
          (Φ (L (Φ.symm (ιμ x)))) := by
      have hcomm : L (TauCeti.tensorPowerRep ℂ d n g (Φ.symm (ιμ x))) =
          TauCeti.tensorPowerRep ℂ d n g (L (Φ.symm (ιμ x))) :=
        LinearMap.congr_fun (hLG g) (Φ.symm (ιμ x))
      rw [hcomm]
      exact LinearMap.congr_fun hΦg (L (Φ.symm (ιμ x)))
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [h1, h2, hcomp_lmap]
  obtain ⟨c, hc⟩ := end_tensor_smul_id_of_commute μ hμ T hTS hTG
  refine ⟨c, ?_⟩
  rw [← toMatrix_permTensorActionAlgHom_youngCentralIdemp, ← LinearMap.toMatrix_toLin B B M,
    ← LinearMap.toMatrix_comp B B B, ← LinearMap.toMatrix_comp B B B, ← map_smul]
  congr 1
  suffices hΦ : Φ.toLinearMap ∘ₗ (P ∘ₗ L ∘ₗ P) = Φ.toLinearMap ∘ₗ (c • P) by
    exact LinearMap.ext fun v => Φ.injective (LinearMap.congr_fun hΦ v)
  have hP := schurWeylDecomposition_comp_youngCentralIdemp n d μ
  apply LinearMap.ext; intro v
  have hPv_aux : ∀ u, Φ (P u) = ιμ (πμ (Φ u)) := by
    intro u
    have h1 := LinearMap.congr_fun hP u
    simp only [LinearMap.comp_apply] at h1
    change (TauCeti.schurWeylDecomposition d n).toLinearMap (P u) = _
    rw [h1]
    change DirectSum.lmap (fun ρ : {ρ : n.Partition // ρ.parts.card ≤ d} =>
      (if μ = ρ.1 then (1 : ℂ) else 0) • LinearMap.id) (Φ u) = ιμ (πμ (Φ u))
    generalize Φ u = z
    refine DirectSum.induction_on z (by simp) ?_
      (fun x y hx hy => by simp only [map_add]; rw [hx, hy])
    intro ρ x
    rw [← DirectSum.lof_eq_of ℂ]
    change DirectSum.lmap (fun ρ' : {ρ' : n.Partition // ρ'.parts.card ≤ d} =>
        (if μ = ρ'.1 then (1 : ℂ) else 0) • LinearMap.id) (DirectSum.lof ℂ _ Mfam ρ x) =
      ιμ (DirectSum.component ℂ _ Mfam μSub (DirectSum.lof ℂ _ Mfam ρ x))
    rw [DirectSum.lmap_lof]
    by_cases hρ : ρ = μSub
    · subst hρ; simp [ιμ, μSub, DirectSum.component.lof_self]
    · have hne : μ ≠ ρ.1 := fun h => hρ (Subtype.ext h.symm)
      rw [DirectSum.component.of]
      simp [hne, hρ]
  have hPv := hPv_aux v
  have hPLP := hPv_aux (L (P v))
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, map_smul]
  rw [hPLP, hPv]
  have hPv_eq : P v = Φ.symm (ιμ (πμ (Φ v))) := by
    apply Φ.injective; simp [hPv]
  rw [hPv_eq]
  have hT_app := LinearMap.congr_fun hc (πμ (Φ v))
  simp only [T, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply,
    LinearMap.id_apply] at hT_app
  rw [hT_app, map_smul]

end YoungProjections

/-! ### Combinatorial dimension bounds for Lemma 2.2 (HHJ) -/

section DimensionBounds

/-- Hook-length lower bound: `∏_r (μ_r)! ≤ ∏_{c ∈ μ} hookLength(c)`. -/
private theorem prod_factorial_rowLen_le_prod_hookLength {n d : ℕ} (μ : n.Partition)
    (hμ : μ.parts.card ≤ d) :
    ∏ r : Fin d, (partRowLen μ r).factorial ≤
      ∏ c ∈ (YoungDiagram.ofPartition μ).cells, (YoungDiagram.ofPartition μ).hookLength c := by
  let D := YoungDiagram.ofPartition μ
  have hcol : D.colLen 0 ≤ d := by rwa [YoungDiagram.colLen_zero_ofPartition]
  have hcells : D.cells =
      Finset.biUnion Finset.univ (fun r : Fin d =>
        (Finset.range (partRowLen μ r)).map
          ⟨fun c => (r.1, c), fun a b h => by simpa using h⟩) := by
    ext ⟨r, c⟩
    simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_map, Finset.mem_range, partRowLen]
    constructor
    · intro hrc
      have hr : r < d := by
        have h0 : (r, 0) ∈ D := D.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le c⟩) hrc
        exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp h0) hcol
      exact ⟨⟨r, hr⟩, c, YoungDiagram.mem_iff_lt_rowLen.mp hrc, rfl⟩
    · rintro ⟨r', c', hc', heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact YoungDiagram.mem_iff_lt_rowLen.mpr hc'
  rw [hcells, Finset.prod_biUnion]
  · refine Finset.prod_le_prod fun r _ => ?_
    rw [Finset.prod_map]
    have hfac : (partRowLen μ r).factorial =
        ∏ c ∈ Finset.range (partRowLen μ r), (partRowLen μ r - c) := by
      have h1 : ∀ m : ℕ, m.factorial = ∏ c ∈ Finset.range m, (m - c) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.factorial_succ, ih, Finset.prod_range_succ']
          simp [mul_comm]
      exact h1 (partRowLen μ r)
    rw [hfac]
    refine Finset.prod_le_prod fun c hc => ?_
    have hc_lt : c < D.rowLen r.1 := Finset.mem_range.mp hc
    simp only [YoungDiagram.hookLength_def, partRowLen]
    have hdef : D.armLength (r.1, c) = D.rowLen r.1 - c - 1 := YoungDiagram.armLength_def D (r.1, c)
    dsimp only [D] at hc_lt hdef
    change (YoungDiagram.ofPartition μ).rowLen r.1 - c ≤
      (YoungDiagram.ofPartition μ).armLength (r.1, c) +
        (YoungDiagram.ofPartition μ).legLength (r.1, c) + 1
    omega
  · intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨_, _, rfl⟩
    rcases hx₂ with ⟨_, _, heq⟩
    exact hne (Fin.ext (Prod.mk.inj heq).1.symm)

/-- **Multinomial Specht dimension bound**: for `n > 0` and `μ ⊢ n` with `μ.parts.card ≤ d`,
`dim(Specht(μ)) · ∏_{r : Fin d} (μ_r / n)^{μ_r} ≤ 1`. -/
theorem spechtDim_mul_prod_rowLen_le (n d : ℕ) (hn : 0 < n) (μ : n.Partition)
    (hμ : μ.parts.card ≤ d) :
    (spechtDim μ : ℝ) *
      ∏ r : Fin d, ((partRowLen μ r : ℝ) / (n : ℝ)) ^ (partRowLen μ r) ≤ 1 := by
  let D := YoungDiagram.ofPartition μ
  have hcol : D.colLen 0 ≤ d := by rwa [YoungDiagram.colLen_zero_ofPartition]
  have hcard : D.card = n := YoungDiagram.card_ofPartition μ
  let e : Fin D.card ≃ Fin n := finCongr hcard
  let t := (TauCeti.StandardYoungTableau.rowSuperstandard D).toTableau
  -- Count functions f : Fin n → Fin d with exact fiber counts partRowLen μ r
  let Fset : Finset (Fin n → Fin d) :=
    Finset.univ.filter fun f =>
      ∀ r : Fin d, (Finset.univ.filter fun i => f i = r).card = partRowLen μ r
  let f0 : Fin n → Fin d := fun i => TauCeti.YoungTableau.rowFilling t hcol (e.symm i)
  have hf0_mem : f0 ∈ Fset := by
    simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and]
    intro r
    have hbij : (Finset.univ.filter fun i : Fin n => f0 i = r).card =
        (Finset.univ.filter fun a : Fin D.card =>
          TauCeti.YoungTableau.rowIndex t a = r.1).card := by
      refine Finset.card_bij (fun i _ => e.symm i) ?_ (fun _ _ _ _ h => e.symm.injective h) ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hv := congrArg Fin.val hi
        simpa [f0, TauCeti.YoungTableau.val_rowFilling] using hv
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        refine ⟨e a, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Fin.ext
        simpa [f0, TauCeti.YoungTableau.val_rowFilling] using ha
    rw [hbij, TauCeti.YoungTableau.card_filter_rowIndex_eq]
    rfl
  -- S_n surjects onto Fset via π ↦ f0 ∘ π⁻¹, with fiber size = ∏_r (partRowLen μ r)!
  have hcard_mul : Fset.card * ∏ r : Fin d, (partRowLen μ r).factorial = n.factorial := by
    have htot : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
      simp [Fintype.card_perm]
    rw [← htot]
    have hmap : ∀ π : Equiv.Perm (Fin n), (fun i => f0 (π.symm i)) ∈ Fset := by
      intro π
      simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and]
      intro r
      have h0 := (Finset.mem_filter.mp hf0_mem).2 r
      rw [← h0]
      refine Finset.card_bij (fun i _ => π.symm i) ?_ (fun _ _ _ _ h => π.symm.injective h) ?_
      · intro i hi; simpa using hi
      · intro j hj; exact ⟨π j, by simpa using hj, by simp⟩
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin n))) =
        Fset.biUnion fun f => Finset.univ.filter
          fun π : Equiv.Perm (Fin n) => (fun i => f0 (π.symm i)) = f := by
      ext π
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨fun i => f0 (π.symm i), hmap π, rfl⟩
    rw [huniv, Finset.card_biUnion]
    · have hfib : ∀ f ∈ Fset,
          (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            (fun i => f0 (π.symm i)) = f).card =
            ∏ r : Fin d, (partRowLen μ r).factorial := by
        intro f hf
        have hfr := (Finset.mem_filter.mp hf).2
        have hf0r := (Finset.mem_filter.mp hf0_mem).2
        -- Pick for each r a bijection between {i | f i = r} and {i | f0 i = r}
        have hex_e : ∀ r : Fin d,
            Nonempty ({i : Fin n // f i = r} ≃ {i : Fin n // f0 i = r}) := fun r =>
          Fintype.card_eq.mp (by
            simp only [Fintype.card_subtype, hfr r, hf0r r])
        let er : ∀ r : Fin d, {i : Fin n // f i = r} ≃ {i : Fin n // f0 i = r} :=
          fun r => Classical.choice (hex_e r)
        -- Any π with f0 ∘ π⁻¹ = f corresponds bijectively to (r : Fin d) → Perm {i | f0 i = r}
        let σ0 : Equiv.Perm (Fin n) :=
          (Equiv.ofBijective
            (fun i => (er (f i) ⟨i, rfl⟩).1)
            (Finite.injective_iff_bijective.mp fun i j hij => by
              have hrf : f i = f j := by
                have h1 := (er (f i) ⟨i, rfl⟩).2
                have h2 := (er (f j) ⟨j, rfl⟩).2
                rw [hij] at h1; exact h1.symm.trans h2
              have hsub : ∀ {r₁ r₂ : Fin d} (_ : r₁ = r₂)
                  (a : {k : Fin n // f k = r₁}) (b : {k : Fin n // f k = r₂}),
                  (er r₁ a).1 = (er r₂ b).1 → a.1 = b.1 := by
                rintro r₁ _ rfl a b h
                exact congrArg Subtype.val ((er r₁).injective (Subtype.ext h))
              exact hsub hrf ⟨i, rfl⟩ ⟨j, rfl⟩ hij)).symm
        have hσ0 : (fun i => f0 (σ0.symm i)) = f := by
          funext i
          simpa [σ0] using (er (f i) ⟨i, rfl⟩).2
        -- Fiber = {π | f0 ∘ (π⁻¹ ∘ σ0) = f0} ≃ (r : Fin d) → Perm {i | f0 i = r}
        have hcard1 : (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
              (fun i => f0 (π.symm i)) = f).card =
            (Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
              ∀ i, f0 (τ i) = f0 i).card := by
          refine Finset.card_bij (fun π _ => π.symm * σ0) ?_ ?_ ?_
          · intro π hπ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
            intro i
            have h1 := congrFun hπ (σ0 i)
            have h2 := congrFun hσ0 (σ0 i)
            simpa [Equiv.Perm.mul_apply] using h1.trans h2.symm
          · intro a _ b _ hab
            exact inv_injective (mul_right_cancel hab)
          · intro τ hτ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
            have hsymm : (σ0 * τ⁻¹).symm = τ * σ0.symm := by
              change (σ0 * τ⁻¹)⁻¹ = τ * σ0⁻¹
              rw [_root_.mul_inv_rev, inv_inv]
            refine ⟨σ0 * τ⁻¹, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              funext i
              have h1 := hτ (σ0.symm i)
              have h2 := congrFun hσ0 i
              rw [hsymm]
              simpa [Equiv.Perm.mul_apply, h2] using h1
            · rw [hsymm, mul_assoc]
              change τ * (σ0⁻¹ * σ0) = τ
              rw [inv_mul_cancel, mul_one]
        rw [hcard1]
        have hcard_prod : (Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
              ∀ i, f0 (τ i) = f0 i).card =
            Fintype.card (∀ r : Fin d, Equiv.Perm {i : Fin n // f0 i = r}) := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun τ r => Equiv.Perm.subtypePerm τ.1 (fun i => by
                have h := (Finset.mem_filter.mp τ.2).2 i
                constructor <;> intro hi <;> [exact h.symm.trans hi; exact h.trans hi])
              invFun := fun g =>
                ⟨Equiv.ofBijective (fun i => (g (f0 i) ⟨i, rfl⟩).1)
                  (Finite.injective_iff_bijective.mp fun i j hij => by
                    have hrf : f0 i = f0 j := by
                      have h1 := (g (f0 i) ⟨i, rfl⟩).2
                      have h2 := (g (f0 j) ⟨j, rfl⟩).2
                      rw [hij] at h1; exact h1.symm.trans h2
                    have hsub : ∀ {r₁ r₂ : Fin d} (_ : r₁ = r₂)
                        (a : {k : Fin n // f0 k = r₁}) (b : {k : Fin n // f0 k = r₂}),
                        (g r₁ a).1 = (g r₂ b).1 → a.1 = b.1 := by
                      rintro r₁ _ rfl a b h
                      exact congrArg Subtype.val ((g r₁).injective (Subtype.ext h))
                    exact hsub hrf ⟨i, rfl⟩ ⟨j, rfl⟩ hij),
                  by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    intro i; exact (g (f0 i) ⟨i, rfl⟩).2⟩
              left_inv := fun τ => by
                apply Subtype.ext; ext i; rfl
              right_inv := fun g => by
                funext r; ext ⟨i, hi⟩
                subst hi; rfl }
        rw [hcard_prod, Fintype.card_pi]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [Fintype.card_perm, Fintype.card_subtype, hf0r r]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    · intro f₁ _ f₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro π h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  -- Combine Hook-Length formula with hcard_mul: spechtDim μ ≤ Fset.card
  have hle_card : spechtDim μ ≤ Fset.card := by
    have hhook := TauCeti.finrank_spechtModule_mul_prod_hookLength μ
    have hprod_le := prod_factorial_rowLen_le_prod_hookLength μ hμ
    have hpos : 0 < ∏ r : Fin d, (partRowLen μ r).factorial :=
      Finset.prod_pos fun r _ => Nat.factorial_pos _
    have h1 : spechtDim μ * ∏ r : Fin d, (partRowLen μ r).factorial ≤
        Fset.card * ∏ r : Fin d, (partRowLen μ r).factorial := by
      calc spechtDim μ * ∏ r : Fin d, (partRowLen μ r).factorial
          ≤ spechtDim μ * ∏ c ∈ D.cells, D.hookLength c := Nat.mul_le_mul_left _ hprod_le
        _ = n.factorial := hhook
        _ = Fset.card * ∏ r : Fin d, (partRowLen μ r).factorial := hcard_mul.symm
    exact Nat.le_of_mul_le_mul_right h1 hpos
  -- Bound Fset.card * ∏_r (μ_r / n)^{μ_r} ≤ ∑_{f : Fin n → Fin d} ∏_i p(f i) = 1
  let p : Fin d → ℝ := fun r => (partRowLen μ r : ℝ) / (n : ℝ)
  have hp_nn : ∀ r, 0 ≤ p r := fun r => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hp_sum : ∑ r : Fin d, p r = 1 := by
    simp only [p, ← Finset.sum_div]
    rw [← Nat.cast_sum, sum_partRowLen_eq μ hμ, div_self (Nat.cast_ne_zero.mpr hn.ne')]
  have hprod_eq : ∀ f ∈ Fset,
      ∏ i : Fin n, p (f i) = ∏ r : Fin d, (p r) ^ (partRowLen μ r) := by
    intro f hf
    rw [← Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin d))) (g := f)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hc : ∏ i ∈ Finset.univ.filter (fun i => f i = r), p (f i) =
        ∏ _i ∈ Finset.univ.filter (fun i => f i = r), p r :=
      Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [hc, Finset.prod_const, (Finset.mem_filter.mp hf).2 r]
  have hsum_le : (Fset.card : ℝ) * ∏ r : Fin d, (p r) ^ (partRowLen μ r) ≤ 1 := by
    calc (Fset.card : ℝ) * ∏ r : Fin d, (p r) ^ (partRowLen μ r)
        = ∑ f ∈ Fset, ∏ i : Fin n, p (f i) := by
          rw [Finset.sum_congr rfl hprod_eq, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f : Fin n → Fin d, ∏ i : Fin n, p (f i) :=
          Finset.sum_le_univ_sum_of_nonneg fun f => Finset.prod_nonneg fun i _ => hp_nn (f i)
      _ = (∑ r : Fin d, p r) ^ n := by
          rw [← Fintype.prod_sum (fun (_ : Fin n) (r : Fin d) => p r),
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = 1 := by rw [hp_sum, one_pow]
  have hprod_nn : 0 ≤ ∏ r : Fin d, (p r) ^ (partRowLen μ r) :=
    Finset.prod_nonneg fun r _ => pow_nonneg (hp_nn r) _
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle_card) hprod_nn).trans hsum_le

/-- **Weyl dimension sum bound**: `∑_{μ ⊢ n, ℓ(μ) ≤ d} dim(Weyl_d(μ)) ≤ (n + 1)^{d²}`.
Proved by injecting `(μ, T : BoundedSSYT d (ofPartition μ))` into `(Fin d × Fin d) → Fin (n + 1)`,
recording row-by-value frequencies. -/
theorem sum_weylDim_le (n d : ℕ) :
    ∑ μ : {μ : n.Partition // μ.parts.card ≤ d}, weylDim d μ.1 ≤ (n + 1) ^ (d * d) := by
  have hweyl_card : ∀ μ : {μ : n.Partition // μ.parts.card ≤ d},
      weylDim d μ.1 = Fintype.card (TauCeti.BoundedSSYT d (YoungDiagram.ofPartition μ.1)) := by
    intro μ
    rw [weylDim, TauCeti.finrank_weylModuleOfShape, Nat.card_eq_fintype_card]
  simp_rw [hweyl_card]
  rw [← Fintype.card_sigma]
  have htarget : (n + 1) ^ (d * d) = Fintype.card ((Fin d × Fin d) → Fin (n + 1)) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  rw [htarget]
  -- Define frequency-count map (μ, T) ↦ fun (r, v) => #{c < rowLen r | T r c = v}
  let freq : (Σ μ : {μ : n.Partition // μ.parts.card ≤ d},
        TauCeti.BoundedSSYT d (YoungDiagram.ofPartition μ.1)) →
      ((Fin d × Fin d) → Fin (n + 1)) := fun ⟨μ, T⟩ rv =>
    ⟨((Finset.range ((YoungDiagram.ofPartition μ.1).rowLen rv.1.1)).filter
        fun c => T.1 rv.1.1 c = rv.2.1).card, by
      have h1 : ((Finset.range ((YoungDiagram.ofPartition μ.1).rowLen rv.1.1)).filter
          fun c => T.1 rv.1.1 c = rv.2.1).card ≤ (YoungDiagram.ofPartition μ.1).rowLen rv.1.1 :=
        (Finset.card_filter_le _ _).trans (by simp)
      have h2 : (YoungDiagram.ofPartition μ.1).rowLen rv.1.1 ≤ n := by
        have hsum := sum_partRowLen_eq μ.1 μ.2
        have hle := Finset.single_le_sum (f := fun r : Fin d => partRowLen μ.1 r)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ rv.1)
        exact hle.trans hsum.le
      omega⟩
  refine Fintype.card_le_of_injective freq ?_
  rintro ⟨μ₁, T₁⟩ ⟨μ₂, T₂⟩ hfreq
  -- Step 1: row lengths agree for every r < d, hence μ₁ = μ₂
  have hrowLen_eq : ∀ r : Fin d,
      (YoungDiagram.ofPartition μ₁.1).rowLen r.1 = (YoungDiagram.ofPartition μ₂.1).rowLen r.1 := by
    intro r
    have hsum_eq : ∀ (μ : {μ : n.Partition // μ.parts.card ≤ d})
        (T : TauCeti.BoundedSSYT d (YoungDiagram.ofPartition μ.1)),
        ∑ v : Fin d, (freq ⟨μ, T⟩ (r, v)).1 = (YoungDiagram.ofPartition μ.1).rowLen r.1 := by
      intro μ T
      have hmaps : ∀ c ∈ Finset.range ((YoungDiagram.ofPartition μ.1).rowLen r.1),
          ∃ v : Fin d, T.1 r.1 c = v.1 := fun c hc => by
        have hmem : (r.1, c) ∈ YoungDiagram.ofPartition μ.1 :=
          YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hc)
        exact ⟨⟨T.1 r.1 c, T.2 r.1 c hmem⟩, rfl⟩
      have hbi : Finset.range ((YoungDiagram.ofPartition μ.1).rowLen r.1) =
          Finset.biUnion Finset.univ (fun v : Fin d =>
            (Finset.range ((YoungDiagram.ofPartition μ.1).rowLen r.1)).filter
              fun c => T.1 r.1 c = v.1) := by
        ext c
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · intro hc; rcases hmaps c hc with ⟨v, hv⟩; exact ⟨v, hc, hv⟩
        · rintro ⟨_, hc, _⟩; exact hc
      conv_rhs => rw [← Finset.card_range ((YoungDiagram.ofPartition μ.1).rowLen r.1), hbi]
      rw [Finset.card_biUnion]
      · intro v₁ _ v₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro c hc₁ hc₂
        exact hne (Fin.ext ((Finset.mem_filter.mp hc₁).2.symm.trans (Finset.mem_filter.mp hc₂).2))
    have h1 := hsum_eq μ₁ T₁
    have h2 := hsum_eq μ₂ T₂
    rw [hfreq] at h1
    exact h1.symm.trans h2
  have hdiag_eq : YoungDiagram.ofPartition μ₁.1 = YoungDiagram.ofPartition μ₂.1 := by
    ext ⟨r, c⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    by_cases hr : r < d
    · rw [hrowLen_eq ⟨r, hr⟩]
    · have h1 : (YoungDiagram.ofPartition μ₁.1).rowLen r = 0 := by
        by_contra hne
        have hmem : (r, 0) ∈ YoungDiagram.ofPartition μ₁.1 :=
          YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
        have hlt : r < (YoungDiagram.ofPartition μ₁.1).colLen 0 :=
          YoungDiagram.mem_iff_lt_colLen.mp hmem
        rw [YoungDiagram.colLen_zero_ofPartition] at hlt
        have := μ₁.2; omega
      have h2 : (YoungDiagram.ofPartition μ₂.1).rowLen r = 0 := by
        by_contra hne
        have hmem : (r, 0) ∈ YoungDiagram.ofPartition μ₂.1 :=
          YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
        have hlt : r < (YoungDiagram.ofPartition μ₂.1).colLen 0 :=
          YoungDiagram.mem_iff_lt_colLen.mp hmem
        rw [YoungDiagram.colLen_zero_ofPartition] at hlt
        have := μ₂.2; omega
      rw [h1, h2]
  have hμ_eq : μ₁ = μ₂ := by
    apply Subtype.ext
    exact YoungDiagram.ofPartition_injective hdiag_eq
  subst hμ_eq
  -- Step 2: two monotone functions Fin m → ℕ with identical fiber counts are equal
  congr 1
  apply Subtype.ext
  apply SemistandardYoungTableau.ext
  intro r c
  by_cases hrc : (r, c) ∈ YoungDiagram.ofPartition μ₁.1
  · have hr_lt : r < d := by
      have h0 : (r, 0) ∈ YoungDiagram.ofPartition μ₁.1 :=
        (YoungDiagram.ofPartition μ₁.1).isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le c⟩) hrc
      have hlt := YoungDiagram.mem_iff_lt_colLen.mp h0
      rw [YoungDiagram.colLen_zero_ofPartition] at hlt
      exact lt_of_lt_of_le hlt μ₁.2
    have hc_lt : c < (YoungDiagram.ofPartition μ₁.1).rowLen r :=
      YoungDiagram.mem_iff_lt_rowLen.mp hrc
    -- Count of entries ≤ k in row r equals ∑_{v ≤ k} freq (r, v)
    have hcount_le : ∀ k : ℕ,
        ((Finset.range ((YoungDiagram.ofPartition μ₁.1).rowLen r)).filter
          fun j => T₁.1 r j ≤ k).card =
        ((Finset.range ((YoungDiagram.ofPartition μ₁.1).rowLen r)).filter
          fun j => T₂.1 r j ≤ k).card := by
      intro k
      have hpart : ∀ (T : TauCeti.BoundedSSYT d (YoungDiagram.ofPartition μ₁.1)),
          ((Finset.range ((YoungDiagram.ofPartition μ₁.1).rowLen r)).filter
            fun j => T.1 r j ≤ k).card =
          ∑ v ∈ Finset.univ.filter (fun v : Fin d => v.1 ≤ k),
            (freq ⟨μ₁, T⟩ (⟨r, hr_lt⟩, v)).1 := by
        intro T
        have hbi : (Finset.range ((YoungDiagram.ofPartition μ₁.1).rowLen r)).filter
              (fun j => T.1 r j ≤ k) =
            Finset.biUnion (Finset.univ.filter fun v : Fin d => v.1 ≤ k) (fun v =>
              (Finset.range ((YoungDiagram.ofPartition μ₁.1).rowLen r)).filter
                fun j => T.1 r j = v.1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hj, hjk⟩
            have hmem : (r, j) ∈ YoungDiagram.ofPartition μ₁.1 :=
              YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj)
            exact ⟨⟨T.1 r j, T.2 r j hmem⟩, hjk, hj, rfl⟩
          · rintro ⟨v, hvk, hj, hv⟩
            exact ⟨hj, hv ▸ hvk⟩
        rw [hbi, Finset.card_biUnion]
        · intro v₁ _ v₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro j hj₁ hj₂
          exact hne (Fin.ext ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2))
      rw [hpart T₁, hpart T₂, hfreq]
    -- Monotonicity of row r: T r j ≤ k iff j < #{j' | T r j' ≤ k}
    have hmono_iff : ∀ (T : TauCeti.BoundedSSYT d (YoungDiagram.ofPartition μ₁.1)) (k : ℕ),
        T.1 r c ≤ k ↔
          c < ((Finset.range ((YoungDiagram.ofPartition μ₁.1).rowLen r)).filter
            fun j => T.1 r j ≤ k).card := by
      intro T k
      have hset : (Finset.range ((YoungDiagram.ofPartition μ₁.1).rowLen r)).filter
            (fun j => T.1 r j ≤ k) =
          Finset.range ((Finset.range ((YoungDiagram.ofPartition μ₁.1).rowLen r)).filter
            (fun j => T.1 r j ≤ k)).card := by
        have hlow : ∀ a b, b ∈ (Finset.range ((YoungDiagram.ofPartition μ₁.1).rowLen r)).filter
            (fun j => T.1 r j ≤ k) → a ≤ b →
            a ∈ (Finset.range ((YoungDiagram.ofPartition μ₁.1).rowLen r)).filter
              (fun j => T.1 r j ≤ k) := by
          intro a b hb hab
          rcases Finset.mem_filter.mp hb with ⟨hb_lt, hbk⟩
          have hb_mem : (r, b) ∈ YoungDiagram.ofPartition μ₁.1 :=
            YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hb_lt)
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt hab
            (Finset.mem_range.mp hb_lt)), ?_⟩
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact hbk
          · exact (T.1.row_weak hlt hb_mem).trans hbk
        -- A downward-closed subset S of ℕ equals Finset.range S.card
        let S := (Finset.range ((YoungDiagram.ofPartition μ₁.1).rowLen r)).filter
          (fun j => T.1 r j ≤ k)
        have hS_sub : ∀ x ∈ S, x < S.card := by
          intro x hx
          have hsub : Finset.range (x + 1) ⊆ S := fun y hy =>
            hlow y x hx (Nat.lt_succ_iff.mp (Finset.mem_range.mp hy))
          have hle := Finset.card_le_card hsub
          rw [Finset.card_range] at hle
          omega
        exact Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_range.mpr (hS_sub x hx))
          (by rw [Finset.card_range])
      constructor
      · intro hle
        have hmem : c ∈ (Finset.range ((YoungDiagram.ofPartition μ₁.1).rowLen r)).filter
            (fun j => T.1 r j ≤ k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc_lt, hle⟩
        rw [hset] at hmem
        exact Finset.mem_range.mp hmem
      · intro hlt
        have hmem : c ∈ (Finset.range ((YoungDiagram.ofPartition μ₁.1).rowLen r)).filter
            (fun j => T.1 r j ≤ k) := by
          rw [hset]; exact Finset.mem_range.mpr hlt
        exact (Finset.mem_filter.mp hmem).2
    have hle1 : T₁.1 r c ≤ T₂.1 r c :=
      (hmono_iff T₁ (T₂.1 r c)).mpr (by rw [hcount_le]; exact (hmono_iff T₂ (T₂.1 r c)).mp le_rfl)
    have hle2 : T₂.1 r c ≤ T₁.1 r c :=
      (hmono_iff T₂ (T₁.1 r c)).mpr (by rw [← hcount_le]; exact (hmono_iff T₁ (T₁.1 r c)).mp le_rfl)
    exact le_antisymm hle1 hle2
  · rw [T₁.1.zeros hrc, T₂.1.zeros hrc]

end DimensionBounds

end

end Papers.arxiv_2209_02240
