/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Behr, Georg Dolzmann, Klaus Hackl,
   Ghina Jezdan, "Analytical and numerical relaxation results for models in soil mechanics",
   arXiv:2212.11783 (arXiv:2212.11783v1), https://arxiv.org/abs/2212.11783, DOI:
   https://doi.org/10.1007/s00161-023-01225-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Poromechanics
public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Variational Elastoplasticity for Non-Associated Pressure-Dependent Media

Formalization of the finite-dimensional constitutive theory, pressure-dependent elastic domains,
Helmholtz free energy, stress tensor gradient, and positive-homogeneous indicator dissipation
potential for non-associated pressure-dependent elastoplasticity following
`arXiv:2212.11783v1` (Sections 2 and 3, lines 183--316).

## Main declarations

- **Symmetric trace-free decomposition and elastic domains**:
  `VariationalPlasticity.IsSymmTraceFree`, `VariationalPlasticity.symmTraceFreeSubmodule`,
  `VariationalPlasticity.eq_smul_one_add_deviatoric`,
  `VariationalPlasticity.eq_smul_one_add_of_isSymm`, `VariationalPlasticity.cylinderElasticDomain`,
  `VariationalPlasticity.elasticSlice`, `VariationalPlasticity.pressureElasticDomain`,
  `VariationalPlasticity.convex_pressureElasticDomain`,
  `VariationalPlasticity.convex_pressureElasticDomain_of_concaveOn`, and the concrete 3D capped
  Drucker--Prager witness `VariationalPlasticity.druckerPragerCapDomain`
  (`VariationalPlasticity.convex_druckerPragerCapDomain`,
  `VariationalPlasticity.nonempty_druckerPragerCapDomain`,
  `VariationalPlasticity.isCompact_druckerPragerCapSlice`).
- **Quasistatic systems and non-associated separation**:
  `VariationalPlasticity.HasElasticPlasticSplit`, `VariationalPlasticity.continuumStrain`,
  `VariationalPlasticity.IsQuasistaticAssociated`, `VariationalPlasticity.IsQuasistaticNonAssoc`,
  `VariationalPlasticity.isQuasistaticAssociated_cylinder_iff_isQuasistaticNonAssoc`, and the
  3D witness `VariationalPlasticity.exists_quasistaticNonAssoc_not_associated_fin_three`.
- **Variational potentials**: `VariationalPlasticity.freeEnergy`,
  `VariationalPlasticity.continuous_freeEnergy`, `VariationalPlasticity.stressTensor`,
  `VariationalPlasticity.hasGradientAt_freeEnergy`, `VariationalPlasticity.gradient_freeEnergy`,
  `VariationalPlasticity.consolidationFreeEnergy`, `VariationalPlasticity.altFreeEnergy`,
  `VariationalPlasticity.dissipationPotential`,
  `VariationalPlasticity.convex_epigraph_dissipationPotential`,
  `VariationalPlasticity.altDissipationPotential`, and
  `VariationalPlasticity.convex_epigraph_altDissipationPotential`.

## Source correspondence

Read against `Behr_ea_2022.tex` (`arXiv:2212.11783v1`):
- Section 2 (lines 183--250): spherical--deviatoric orthogonal splitting,
  pressure-dependent elastic domains `⋃ π ∈ I, π • 1 ⊕ K(π)`, cylindrical coincidence,
  quasistatic systems `(i)--(iv)` and `(i)--(iv')`, and Drucker--Prager separation.
- Section 3 (Eqs. (3.3)--(3.8), lines 251--316): Helmholtz free energy
  `freeEnergy`, Frobenius gradient `stressTensor = ∂_ε ψ`, alternative consolidation and
  decoupled potentials, and positive-homogeneous indicator dissipation potentials.

## Formalization Notes

None in the definitions and potentials of Sections 2 and 3 (lines 251--316). Section 3
incremental update discrepancies (Eqs. (3.17) and (3.19), lines 365--378) are formalized in
`Papers.arxiv_2212_11783.IncrementalCondensation`.
-/

public section

namespace Papers.arxiv_2212_11783.VariationalPlasticity

open Matrix Set
open scoped Matrix.Norms.Frobenius InnerProductSpace Pointwise Topology

private lemma frobenius_inner_smul_right_real {ι : Type*} [Fintype ι] (r : ℝ)
    (A B : Matrix ι ι ℝ) : ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]

private lemma frobenius_inner_smul_left_real {ι : Type*} [Fintype ι] (r : ℝ)
    (A B : Matrix ι ι ℝ) : ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [frobenius_inner_smul_left, RCLike.conj_to_real]

private lemma frobenius_inner_one_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ⟪(1 : Matrix ι ι ℝ), A⟫_ℝ = A.trace := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_one, Matrix.one_mul]

private noncomputable def traceCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.trace
      map_add' := fun A B ↦ trace_add A B
      map_smul' := fun c A ↦ by simp only [trace_smul, RingHom.id_apply, smul_eq_mul] }
    ‖(1 : Matrix ι ι ℝ)‖ fun A ↦ by
      change |A.trace| ≤ ‖(1 : Matrix ι ι ℝ)‖ * ‖A‖
      rw [← frobenius_inner_one_left]; exact abs_real_inner_le_norm _ _

section SymmTraceFree

variable {ι : Type*} [Fintype ι]

/-- Predicate characterizing real symmetric trace-free matrices. -/
def IsSymmTraceFree (E : Matrix ι ι ℝ) : Prop := E.IsSymm ∧ E.trace = 0

theorem isSymmTraceFree_def (E : Matrix ι ι ℝ) :
    IsSymmTraceFree E = (E.IsSymm ∧ E.trace = 0) := by rfl

@[simp, grind =]
theorem isSymmTraceFree_iff {E : Matrix ι ι ℝ} :
    IsSymmTraceFree E ↔ E.IsSymm ∧ E.trace = 0 := Iff.rfl

theorem IsSymmTraceFree.isSymm {E : Matrix ι ι ℝ} (hE : IsSymmTraceFree E) : E.IsSymm := hE.1
theorem IsSymmTraceFree.trace_eq_zero {E : Matrix ι ι ℝ} (hE : IsSymmTraceFree E) :
    E.trace = 0 := hE.2

/-- The zero matrix is symmetric and trace-free. -/
theorem isSymmTraceFree_zero : IsSymmTraceFree (0 : Matrix ι ι ℝ) := ⟨isSymm_zero, trace_zero ι ℝ⟩

/-- Sum of two symmetric trace-free matrices is symmetric and trace-free. -/
theorem IsSymmTraceFree.add {A B : Matrix ι ι ℝ} (hA : IsSymmTraceFree A)
    (hB : IsSymmTraceFree B) : IsSymmTraceFree (A + B) :=
  ⟨hA.1.add hB.1, by simp only [trace_add, hA.2, hB.2, add_zero]⟩

/-- Negation of a symmetric trace-free matrix is symmetric and trace-free. -/
theorem IsSymmTraceFree.neg {A : Matrix ι ι ℝ} (hA : IsSymmTraceFree A) : IsSymmTraceFree (-A) :=
  ⟨hA.1.neg, by simp only [trace_neg, hA.2, neg_zero]⟩

/-- Difference of two symmetric trace-free matrices is symmetric and trace-free. -/
theorem IsSymmTraceFree.sub {A B : Matrix ι ι ℝ} (hA : IsSymmTraceFree A)
    (hB : IsSymmTraceFree B) : IsSymmTraceFree (A - B) :=
  ⟨hA.1.sub hB.1, by simp only [trace_sub, hA.2, hB.2, sub_zero]⟩

/-- Scalar multiple of a symmetric trace-free matrix is symmetric and trace-free. -/
theorem IsSymmTraceFree.smul {A : Matrix ι ι ℝ} (hA : IsSymmTraceFree A) (c : ℝ) :
    IsSymmTraceFree (c • A) :=
  ⟨by rw [Matrix.IsSymm, transpose_smul, hA.1],
    by simp only [trace_smul, smul_eq_mul, hA.2, mul_zero]⟩

end SymmTraceFree

section SymmTraceFreeSubmodule

/-- Real linear subspace of symmetric trace-free matrices. -/
def symmTraceFreeSubmodule (ι : Type*) [Fintype ι] : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {E | IsSymmTraceFree E}
  zero_mem' := isSymmTraceFree_zero
  add_mem' hA hB := hA.add hB
  smul_mem' c _ hA := IsSymmTraceFree.smul hA c

theorem symmTraceFreeSubmodule_def (ι : Type*) [Fintype ι] :
    (symmTraceFreeSubmodule ι : Set (Matrix ι ι ℝ)) = {E | IsSymmTraceFree E} := by rfl

@[simp, grind =]
theorem mem_symmTraceFreeSubmodule_iff {ι : Type*} [Fintype ι] {E : Matrix ι ι ℝ} :
    E ∈ symmTraceFreeSubmodule ι ↔ IsSymmTraceFree E := Iff.rfl

end SymmTraceFreeSubmodule

section SymmTraceFreeDecomp

variable {ι : Type*} [Fintype ι]

/-- The deviatoric part of a symmetric matrix is symmetric and trace-free. -/
theorem deviatoric_mem_symmTraceFree [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) : IsSymmTraceFree (Elasticity.deviatoric A) :=
  ⟨Elasticity.isSymm_deviatoric hA, Elasticity.trace_deviatoric A⟩

/-- Every symmetric trace-free matrix is Frobenius-orthogonal to the identity matrix. -/
theorem frobenius_inner_one_of_isSymmTraceFree [DecidableEq ι] {E : Matrix ι ι ℝ}
    (hE : IsSymmTraceFree E) : ⟪(1 : Matrix ι ι ℝ), E⟫_ℝ = 0 := by
  rw [frobenius_inner_one_left, hE.trace_eq_zero]

/-- Orthogonal spherical–deviatoric decomposition of any square matrix. -/
theorem eq_smul_one_add_deviatoric [DecidableEq ι] (σ : Matrix ι ι ℝ) :
    σ = ((Fintype.card ι : ℝ)⁻¹ * σ.trace) • (1 : Matrix ι ι ℝ) + Elasticity.deviatoric σ := by
  rw [Elasticity.deviatoric_def, smul_smul, add_sub_cancel]

/-- Recovery of spherical scalar and deviatoric part from a spherical plus trace-free split. -/
theorem smul_one_add_eq_deviatoric [DecidableEq ι] [Nonempty ι] {σ E : Matrix ι ι ℝ} {π : ℝ}
    (hE : IsSymmTraceFree E) (hσ : σ = π • (1 : Matrix ι ι ℝ) + E) :
    π = (Fintype.card ι : ℝ)⁻¹ * σ.trace ∧ E = Elasticity.deviatoric σ := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htr : σ.trace = π * (Fintype.card ι : ℝ) := by
    rw [hσ, trace_add, trace_smul, trace_one, smul_eq_mul, hE.trace_eq_zero, add_zero]
  have hπ : π = (Fintype.card ι : ℝ)⁻¹ * σ.trace := by rw [htr]; field_simp [hd]
  exact ⟨hπ, by rw [Elasticity.deviatoric_def, smul_smul, ← hπ, hσ, add_sub_cancel_left]⟩

/-- Unique decomposition of a symmetric matrix into a spherical and symmetric trace-free part. -/
theorem eq_smul_one_add_of_isSymm [DecidableEq ι] [Nonempty ι] {σ : Matrix ι ι ℝ}
    (hσ : σ.IsSymm) :
    ∃! p : ℝ × Matrix ι ι ℝ, IsSymmTraceFree p.2 ∧ σ = p.1 • (1 : Matrix ι ι ℝ) + p.2 := by
  refine ⟨(((Fintype.card ι : ℝ)⁻¹ * σ.trace), Elasticity.deviatoric σ),
    ⟨deviatoric_mem_symmTraceFree hσ, eq_smul_one_add_deviatoric σ⟩, fun ⟨π, E⟩ ⟨hE, h⟩ ↦ ?_⟩
  obtain ⟨hπ, hE_eq⟩ := smul_one_add_eq_deviatoric hE h
  exact Prod.ext hπ hE_eq

end SymmTraceFreeDecomp

section ElasticDomainsBasic

variable {ι : Type*} [DecidableEq ι]

/-- Pressure-independent cylindrical elastic domain `⋃ π : ℝ, {π • 1 + E | E ∈ K}`. -/
def cylinderElasticDomain (K : Set (Matrix ι ι ℝ)) : Set (Matrix ι ι ℝ) :=
  ⋃ π : ℝ, {σ | ∃ E ∈ K, π • (1 : Matrix ι ι ℝ) + E = σ}

theorem cylinderElasticDomain_def (K : Set (Matrix ι ι ℝ)) :
    cylinderElasticDomain K = ⋃ π : ℝ, {σ | ∃ E ∈ K, π • (1 : Matrix ι ι ℝ) + E = σ} := by rfl

@[simp, grind =]
theorem mem_cylinderElasticDomain_iff {K : Set (Matrix ι ι ℝ)} {σ : Matrix ι ι ℝ} :
    σ ∈ cylinderElasticDomain K ↔ ∃ π : ℝ, ∃ E ∈ K, π • (1 : Matrix ι ι ℝ) + E = σ := by
  simp only [cylinderElasticDomain_def, Set.mem_iUnion, Set.mem_ofPred_eq]

/-- Constant-pressure cross-sectional slice `π • 1 ⊕ K π` of an elastic domain. -/
def elasticSlice (K : ℝ → Set (Matrix ι ι ℝ)) (π : ℝ) : Set (Matrix ι ι ℝ) :=
  {σ | ∃ E ∈ K π, π • (1 : Matrix ι ι ℝ) + E = σ}

theorem elasticSlice_def (K : ℝ → Set (Matrix ι ι ℝ)) (π : ℝ) :
    elasticSlice K π = {σ | ∃ E ∈ K π, π • (1 : Matrix ι ι ℝ) + E = σ} := by rfl

@[simp, grind =]
theorem mem_elasticSlice_iff {K : ℝ → Set (Matrix ι ι ℝ)} {π : ℝ} {σ : Matrix ι ι ℝ} :
    σ ∈ elasticSlice K π ↔ ∃ E ∈ K π, π • (1 : Matrix ι ι ℝ) + E = σ := Iff.rfl

/-- Pressure-dependent elastic domain `⋃ π ∈ I, π • 1 ⊕ K π`. -/
def pressureElasticDomain (I : Set ℝ) (K : ℝ → Set (Matrix ι ι ℝ)) : Set (Matrix ι ι ℝ) :=
  ⋃ π ∈ I, elasticSlice K π

theorem pressureElasticDomain_def (I : Set ℝ) (K : ℝ → Set (Matrix ι ι ℝ)) :
    pressureElasticDomain I K = ⋃ π ∈ I, elasticSlice K π := by rfl

@[simp, grind =]
theorem mem_pressureElasticDomain_iff {I : Set ℝ} {K : ℝ → Set (Matrix ι ι ℝ)}
    {σ : Matrix ι ι ℝ} :
    σ ∈ pressureElasticDomain I K ↔ ∃ π ∈ I, ∃ E ∈ K π, π • (1 : Matrix ι ι ℝ) + E = σ := by
  simp only [pressureElasticDomain_def, Set.mem_iUnion, mem_elasticSlice_iff, exists_prop]

/-- A cylindrical elastic domain equals a pressure-dependent domain with constant slices. -/
theorem cylinderElasticDomain_eq_pressureElasticDomain (K : Set (Matrix ι ι ℝ)) :
    cylinderElasticDomain K = pressureElasticDomain Set.univ (fun _ ↦ K) := by
  ext σ; simp only [mem_cylinderElasticDomain_iff, mem_pressureElasticDomain_iff, Set.mem_univ,
    true_and]

/-- A pressure-dependent elastic domain is convex whenever the joint parameter–deviator set
`{(π, E) | π ∈ I ∧ E ∈ K π}` is convex. -/
theorem convex_pressureElasticDomain {I : Set ℝ} {K : ℝ → Set (Matrix ι ι ℝ)}
    (hJoint : Convex ℝ {p : ℝ × Matrix ι ι ℝ | p.1 ∈ I ∧ p.2 ∈ K p.1}) :
    Convex ℝ (pressureElasticDomain I K) := by
  let L : (ℝ × Matrix ι ι ℝ) →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun p ↦ p.1 • (1 : Matrix ι ι ℝ) + p.2
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul, smul_smul,
          smul_add] }
  rw [show pressureElasticDomain I K = L '' {p : ℝ × Matrix ι ι ℝ | p.1 ∈ I ∧ p.2 ∈ K p.1} by
    ext σ; simp only [mem_pressureElasticDomain_iff, mem_image, mem_ofPred_eq, Prod.exists, L,
      LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun ⟨π, hπ, E, hE, h⟩ ↦ ⟨π, E, ⟨hπ, hE⟩, h⟩,
      fun ⟨π, E, ⟨hπ, hE⟩, h⟩ ↦ ⟨π, hπ, E, hE, h⟩⟩]
  exact hJoint.linear_image L

end ElasticDomainsBasic

section ElasticDomainsFintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Membership in a pressure-dependent elastic domain with symmetric trace-free slices is
characterized by the spherical coordinate and deviatoric part. -/
theorem mem_pressureElasticDomain_iff_deviatoric [Nonempty ι] {I : Set ℝ}
    {K : ℝ → Set (Matrix ι ι ℝ)} (hK : ∀ π, K π ⊆ {E | IsSymmTraceFree E})
    {σ : Matrix ι ι ℝ} :
    σ ∈ pressureElasticDomain I K ↔
      ((Fintype.card ι : ℝ)⁻¹ * σ.trace) ∈ I ∧
        Elasticity.deviatoric σ ∈ K ((Fintype.card ι : ℝ)⁻¹ * σ.trace) := by
  rw [mem_pressureElasticDomain_iff]
  refine ⟨fun ⟨π, hπ, E, hE, hσ⟩ ↦ ?_, fun ⟨hπ, hdev⟩ ↦
    ⟨_, hπ, Elasticity.deviatoric σ, hdev, (eq_smul_one_add_deviatoric σ).symm⟩⟩
  obtain ⟨hπ_eq, hE_eq⟩ := smul_one_add_eq_deviatoric (hK π hE) hσ.symm
  rw [← hπ_eq, ← hE_eq]; exact ⟨hπ, hE⟩

/-- A pressure-dependent elastic domain with Frobenius-ball slices `‖E‖ ≤ r π` is convex whenever
`I` is convex and `r` is concave on `I`. -/
theorem convex_pressureElasticDomain_of_concaveOn {I : Set ℝ} {r : ℝ → ℝ}
    (hI : Convex ℝ I) (hr : ConcaveOn ℝ I r) :
    Convex ℝ (pressureElasticDomain I
      (fun π ↦ {E : Matrix ι ι ℝ | IsSymmTraceFree E ∧ ‖E‖ ≤ r π})) := by
  refine convex_pressureElasticDomain ?_
  rintro ⟨π₁, E₁⟩ ⟨hπ₁, hE₁_tf, hE₁_norm⟩ ⟨π₂, E₂⟩ ⟨hπ₂, hE₂_tf, hE₂_norm⟩ a b ha hb hab
  refine ⟨hI hπ₁ hπ₂ ha hb hab, (hE₁_tf.smul a).add (hE₂_tf.smul b), ?_⟩
  calc ‖a • E₁ + b • E₂‖ ≤ ‖a • E₁‖ + ‖b • E₂‖ := norm_add_le _ _
    _ = a * ‖E₁‖ + b * ‖E₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * r π₁ + b * r π₂ := by gcongr
    _ ≤ r (a * π₁ + b * π₂) := hr.2 hπ₁ hπ₂ ha hb hab

end ElasticDomainsFintype

section DruckerPragerWitness

/-- Capped Drucker–Prager deviatoric slice of radius `min (1 + π) 1` on `Fin 3`. -/
def druckerPragerCapSlice (π : ℝ) : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {E | IsSymmTraceFree E ∧ ‖E‖ ≤ min (1 + π) 1}

theorem druckerPragerCapSlice_def (π : ℝ) :
    druckerPragerCapSlice π = {E | IsSymmTraceFree E ∧ ‖E‖ ≤ min (1 + π) 1} := by rfl

@[simp, grind =]
theorem mem_druckerPragerCapSlice_iff {π : ℝ} {E : Matrix (Fin 3) (Fin 3) ℝ} :
    E ∈ druckerPragerCapSlice π ↔ IsSymmTraceFree E ∧ ‖E‖ ≤ min (1 + π) 1 := Iff.rfl

/-- Concrete 3D capped Drucker–Prager elastic domain over `π ∈ [-1, 2]`. -/
def druckerPragerCapDomain : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  pressureElasticDomain (Set.Icc (-1 : ℝ) 2) druckerPragerCapSlice

theorem druckerPragerCapDomain_def :
    druckerPragerCapDomain =
      pressureElasticDomain (Set.Icc (-1 : ℝ) 2) druckerPragerCapSlice := by rfl

/-- The 3D capped Drucker–Prager domain is convex. -/
theorem convex_druckerPragerCapDomain : Convex ℝ druckerPragerCapDomain := by
  have hI : Convex ℝ (Set.Icc (-1 : ℝ) 2) := convex_Icc (-1 : ℝ) 2
  exact convex_pressureElasticDomain_of_concaveOn hI
    (((concaveOn_const (1 : ℝ) hI).add (concaveOn_id hI)).inf (concaveOn_const (1 : ℝ) hI))

/-- The 3D capped Drucker–Prager domain is nonempty (containing `0`). -/
theorem nonempty_druckerPragerCapDomain : druckerPragerCapDomain.Nonempty :=
  ⟨0, mem_pressureElasticDomain_iff.mpr
    ⟨0, ⟨by norm_num, by norm_num⟩, 0, ⟨isSymmTraceFree_zero, by norm_num⟩, by simp⟩⟩

/-- Each slice of the 3D capped Drucker–Prager domain is compact. -/
theorem isCompact_druckerPragerCapSlice (π : ℝ) : IsCompact (druckerPragerCapSlice π) := by
  have hsymm_cont : Continuous (fun E : Matrix (Fin 3) (Fin 3) ℝ ↦ Eᵀ) :=
    continuous_iff_continuousAt.mpr fun E ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun {F} hFE ↦ by
        simpa only [dist_eq_norm, ← transpose_sub, frobenius_norm_transpose] using hFE⟩
  have htf_closed : IsClosed {E : Matrix (Fin 3) (Fin 3) ℝ | IsSymmTraceFree E} :=
    (isClosed_eq hsymm_cont continuous_id).inter
      (isClosed_eq (traceCLM (Fin 3)).continuous continuous_const)
  rw [show druckerPragerCapSlice π = {E : Matrix (Fin 3) (Fin 3) ℝ | IsSymmTraceFree E} ∩
      Metric.closedBall (0 : Matrix (Fin 3) (Fin 3) ℝ) (min (1 + π) 1) by
    ext E; simp only [druckerPragerCapSlice_def, mem_inter_iff, mem_ofPred_eq,
      Metric.mem_closedBall, dist_zero_right]]
  exact (isCompact_closedBall 0 (min (1 + π) 1)).inter_left htf_closed

end DruckerPragerWitness

section QuasistaticSystems

section Split

variable {ι : Type*} [Fintype ι]

/-- Additive elastic–plastic strain split `ε = ε_e + ε_p` with trace-free symmetric `ε_p`. -/
def HasElasticPlasticSplit (ε ε_e ε_p : Matrix ι ι ℝ) : Prop :=
  ε = ε_e + ε_p ∧ IsSymmTraceFree ε_p

theorem hasElasticPlasticSplit_def (ε ε_e ε_p : Matrix ι ι ℝ) :
    HasElasticPlasticSplit ε ε_e ε_p = (ε = ε_e + ε_p ∧ IsSymmTraceFree ε_p) := by rfl

@[simp, grind =]
theorem hasElasticPlasticSplit_iff {ε ε_e ε_p : Matrix ι ι ℝ} :
    HasElasticPlasticSplit ε ε_e ε_p ↔ ε = ε_e + ε_p ∧ IsSymmTraceFree ε_p := Iff.rfl

/-- Elastic strain is symmetric whenever total strain is symmetric under an elastic–plastic
split. -/
theorem HasElasticPlasticSplit.isSymm_elastic {ε ε_e ε_p : Matrix ι ι ℝ}
    (hsplit : HasElasticPlasticSplit ε ε_e ε_p) (hε : ε.IsSymm) : ε_e.IsSymm := by
  rw [eq_sub_of_add_eq hsplit.1.symm]; exact hε.sub hsplit.2.isSymm

/-- The elastic strain trace equals the total strain trace under an elastic–plastic split. -/
theorem HasElasticPlasticSplit.trace_elastic {ε ε_e ε_p : Matrix ι ι ℝ}
    (hsplit : HasElasticPlasticSplit ε ε_e ε_p) : ε_e.trace = ε.trace := by
  rw [hsplit.1, trace_add, hsplit.2.trace_eq_zero, add_zero]

end Split

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Infinitesimal total strain field `ε(x) = (1/2) (Du(x) + Du(x)ᵀ)` associated with `y`. -/
noncomputable def continuumStrain (y : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.infinitesimalStrain (Matrix.displacementMatrix y x)

theorem continuumStrain_def (y : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    continuumStrain y x = Matrix.infinitesimalStrain (Matrix.displacementMatrix y x) := by rfl

/-- The continuum strain field is always symmetric. -/
theorem isSymm_continuumStrain (y : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : (continuumStrain y x).IsSymm :=
  Matrix.isSymm_infinitesimalStrain (Matrix.displacementMatrix y x)

/-- Quasistatic associated elastoplastic system `(i)–(iv)` on `Ω`. -/
def IsQuasistaticAssociated (Ω : Set (EuclideanSpace ℝ ι)) (C : Elasticity.FourthOrderTensor ι)
    (K : Set (Matrix ι ι ℝ)) (f y : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ ε_e ε_p ε_p_dot : EuclideanSpace ℝ ι → Matrix ι ι ℝ) : Prop :=
  ∀ x ∈ Ω, DifferentiableAt ℝ y x ∧ (∀ i j, DifferentiableAt ℝ (fun z ↦ σ z i j) x) ∧
    HasElasticPlasticSplit (continuumStrain y x) (ε_e x) (ε_p x) ∧
    IsSymmTraceFree (ε_p_dot x) ∧ σ x = Elasticity.applyMatrix C (ε_e x) ∧
    -Elasticity.tensorDiv σ x = f x ∧ σ x ∈ K ∧ ∀ ξ ∈ K, ⟪ξ - σ x, ε_p_dot x⟫_ℝ ≤ 0

theorem isQuasistaticAssociated_def (Ω : Set (EuclideanSpace ℝ ι))
    (C : Elasticity.FourthOrderTensor ι) (K : Set (Matrix ι ι ℝ))
    (f y : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ ε_e ε_p ε_p_dot : EuclideanSpace ℝ ι → Matrix ι ι ℝ) :
    IsQuasistaticAssociated Ω C K f y σ ε_e ε_p ε_p_dot =
      (∀ x ∈ Ω, DifferentiableAt ℝ y x ∧ (∀ i j, DifferentiableAt ℝ (fun z ↦ σ z i j) x) ∧
        HasElasticPlasticSplit (continuumStrain y x) (ε_e x) (ε_p x) ∧
        IsSymmTraceFree (ε_p_dot x) ∧ σ x = Elasticity.applyMatrix C (ε_e x) ∧
        -Elasticity.tensorDiv σ x = f x ∧ σ x ∈ K ∧
        ∀ ξ ∈ K, ⟪ξ - σ x, ε_p_dot x⟫_ℝ ≤ 0) := by rfl

/-- Quasistatic non-associated pressure-dependent elastoplastic system `(i)–(iv')` on `Ω`. -/
def IsQuasistaticNonAssoc (Ω : Set (EuclideanSpace ℝ ι)) (C : Elasticity.FourthOrderTensor ι)
    (I : Set ℝ) (K_slice : ℝ → Set (Matrix ι ι ℝ))
    (f y : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ ε_e ε_p ε_p_dot : EuclideanSpace ℝ ι → Matrix ι ι ℝ) : Prop :=
  ∀ x ∈ Ω, DifferentiableAt ℝ y x ∧ (∀ i j, DifferentiableAt ℝ (fun z ↦ σ z i j) x) ∧
    HasElasticPlasticSplit (continuumStrain y x) (ε_e x) (ε_p x) ∧
    IsSymmTraceFree (ε_p_dot x) ∧ σ x = Elasticity.applyMatrix C (ε_e x) ∧
    -Elasticity.tensorDiv σ x = f x ∧ σ x ∈ pressureElasticDomain I K_slice ∧
    ∀ ξ ∈ elasticSlice K_slice ((Fintype.card ι : ℝ)⁻¹ * (σ x).trace),
      ⟪ξ - σ x, ε_p_dot x⟫_ℝ ≤ 0

theorem isQuasistaticNonAssoc_def (Ω : Set (EuclideanSpace ℝ ι))
    (C : Elasticity.FourthOrderTensor ι) (I : Set ℝ) (K_slice : ℝ → Set (Matrix ι ι ℝ))
    (f y : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ ε_e ε_p ε_p_dot : EuclideanSpace ℝ ι → Matrix ι ι ℝ) :
    IsQuasistaticNonAssoc Ω C I K_slice f y σ ε_e ε_p ε_p_dot =
      (∀ x ∈ Ω, DifferentiableAt ℝ y x ∧ (∀ i j, DifferentiableAt ℝ (fun z ↦ σ z i j) x) ∧
        HasElasticPlasticSplit (continuumStrain y x) (ε_e x) (ε_p x) ∧
        IsSymmTraceFree (ε_p_dot x) ∧ σ x = Elasticity.applyMatrix C (ε_e x) ∧
        -Elasticity.tensorDiv σ x = f x ∧ σ x ∈ pressureElasticDomain I K_slice ∧
        ∀ ξ ∈ elasticSlice K_slice ((Fintype.card ι : ℝ)⁻¹ * (σ x).trace),
          ⟪ξ - σ x, ε_p_dot x⟫_ℝ ≤ 0) := by rfl

/-- Frobenius pairing against a symmetric trace-free rate annihilates the spherical offset. -/
theorem frobenius_inner_smul_one_add_sub_of_isSymmTraceFree
    {σ E ε_p_dot : Matrix ι ι ℝ} (π : ℝ) (hdot : IsSymmTraceFree ε_p_dot) :
    ⟪π • (1 : Matrix ι ι ℝ) + E - σ, ε_p_dot⟫_ℝ =
      ⟪E - Elasticity.deviatoric σ, ε_p_dot⟫_ℝ := by
  have hdecomp : π • (1 : Matrix ι ι ℝ) + E - σ =
      (π - (Fintype.card ι : ℝ)⁻¹ * σ.trace) • (1 : Matrix ι ι ℝ) +
        (E - Elasticity.deviatoric σ) := by
    conv_lhs => rw [eq_smul_one_add_deviatoric σ]
    rw [sub_smul]; abel
  rw [hdecomp, inner_add_left, frobenius_inner_smul_left_real,
    frobenius_inner_one_of_isSymmTraceFree hdot, mul_zero, zero_add]

/-- Normality of a trace-free rate `ε_p_dot` to `elasticSlice K_slice π` reduces to normality to
the deviatoric cross-section `K_slice π`. -/
theorem normality_elasticSlice_iff {K_slice : ℝ → Set (Matrix ι ι ℝ)} {π : ℝ}
    {σ ε_p_dot : Matrix ι ι ℝ} (hdot : IsSymmTraceFree ε_p_dot) :
    (∀ ξ ∈ elasticSlice K_slice π, ⟪ξ - σ, ε_p_dot⟫_ℝ ≤ 0) ↔
      ∀ E ∈ K_slice π, ⟪E - Elasticity.deviatoric σ, ε_p_dot⟫_ℝ ≤ 0 := by
  refine ⟨fun h E hE ↦ ?_, fun h ξ ⟨E, hE, hξ⟩ ↦ ?_⟩
  · simpa only [frobenius_inner_smul_one_add_sub_of_isSymmTraceFree π hdot] using
      h _ ⟨E, hE, rfl⟩
  · subst hξ; rw [frobenius_inner_smul_one_add_sub_of_isSymmTraceFree π hdot]; exact h E hE

/-- For a cylindrical domain `cylinderElasticDomain K_dev`, `(i)–(iv)` and `(i)–(iv')` coincide. -/
theorem isQuasistaticAssociated_cylinder_iff_isQuasistaticNonAssoc
    (Ω : Set (EuclideanSpace ℝ ι)) (C : Elasticity.FourthOrderTensor ι)
    (K_dev : Set (Matrix ι ι ℝ)) (f y : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ ε_e ε_p ε_p_dot : EuclideanSpace ℝ ι → Matrix ι ι ℝ) :
    IsQuasistaticAssociated Ω C (cylinderElasticDomain K_dev) f y σ ε_e ε_p ε_p_dot ↔
      IsQuasistaticNonAssoc Ω C Set.univ (fun _ ↦ K_dev) f y σ ε_e ε_p ε_p_dot := by
  refine forall₂_congr fun x _ ↦ ?_
  rw [cylinderElasticDomain_eq_pressureElasticDomain]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun hdot ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h ξ hξ ↦ ?_, fun h ξ hξ ↦ ?_⟩
  · exact h ξ (mem_pressureElasticDomain_iff.mpr ⟨_, mem_univ _, mem_elasticSlice_iff.mp hξ⟩)
  · rcases mem_pressureElasticDomain_iff.mp hξ with ⟨π, _, E, hE, rfl⟩
    rw [frobenius_inner_smul_one_add_sub_of_isSymmTraceFree π hdot]
    exact (normality_elasticSlice_iff hdot).mp h E hE

end QuasistaticSystems

section NonAssocSeparationWitness

/-- Explicit unit-norm symmetric trace-free 3×3 deviatoric witness matrix. -/
noncomputable def unitDevWitness3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (1 / 2 : ℝ)
    else if i = 1 ∧ j = 1 then (-1 / 2 : ℝ) else 0

theorem unitDevWitness3_def :
    unitDevWitness3 =
      Matrix.of fun i j : Fin 3 ↦
        if (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (1 / 2 : ℝ)
        else if i = 1 ∧ j = 1 then (-1 / 2 : ℝ) else 0 := by rfl

private lemma isSymmTraceFree_unitDevWitness3 : IsSymmTraceFree unitDevWitness3 := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [unitDevWitness3], ?_⟩
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Fin.isValue, unitDevWitness3,
    Matrix.of_apply]; norm_num

private lemma frobenius_norm_sq_unitDevWitness3 : ‖unitDevWitness3‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_three, Fin.isValue, unitDevWitness3, Matrix.of_apply]; norm_num

private lemma frobenius_norm_unitDevWitness3 : ‖unitDevWitness3‖ = 1 := by
  nlinarith [frobenius_norm_sq_unitDevWitness3, norm_nonneg unitDevWitness3]

/-- Concrete 3D separation witness: a Drucker–Prager cone admits a quasistatic non-associated
solution `(y, σ, ε_e, ε_p, ε_p_dot)` violating the associated normality law `(iv)`. -/
theorem exists_quasistaticNonAssoc_not_associated_fin_three :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 3))) (C : Elasticity.FourthOrderTensor (Fin 3))
      (I : Set ℝ) (K_slice : ℝ → Set (Matrix (Fin 3) (Fin 3) ℝ))
      (f y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (σ ε_e ε_p ε_p_dot : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ),
      IsQuasistaticNonAssoc Ω C I K_slice f y σ ε_e ε_p ε_p_dot ∧
        ¬ IsQuasistaticAssociated Ω C (pressureElasticDomain I K_slice) f y σ ε_e ε_p ε_p_dot := by
  let K_slice : ℝ → Set (Matrix (Fin 3) (Fin 3) ℝ) :=
    fun π ↦ {E | IsSymmTraceFree E ∧ ‖E‖ ≤ 1 + π}
  let y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ x + unitDevWitness3.toEuclideanLin x
  let σ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ unitDevWitness3
  refine ⟨Set.univ, Elasticity.isotropicElasticity 1 (1 / 2), Set.Icc (0 : ℝ) 2, K_slice,
    fun _ ↦ 0, y, σ, σ, fun _ ↦ 0, σ, fun x _ ↦ ?_, fun hassoc ↦ ?_⟩
  · have hdisp : Continuum.displacement y = fun z ↦ unitDevWitness3.toEuclideanLin z + 0 := by
      ext z i; simp only [y, Continuum.displacement_apply, add_sub_cancel_left, add_zero]
    have hstrain : continuumStrain y x = unitDevWitness3 := by
      rw [continuumStrain_def, Matrix.displacementMatrix_def, hdisp,
        Matrix.deformationMatrix_affine,
        Matrix.infinitesimalStrain_eq_self_of_isSymm isSymmTraceFree_unitDevWitness3.isSymm]
    have hC : Elasticity.applyMatrix (Elasticity.isotropicElasticity 1 (1 / 2)) unitDevWitness3 =
        unitDevWitness3 := by
      rw [Elasticity.isotropicElasticity_def,
        Elasticity.applyMatrix_isotropicTensor_of_isSymm _ _ isSymmTraceFree_unitDevWitness3.isSymm,
        isSymmTraceFree_unitDevWitness3.trace_eq_zero,
        Elasticity.deviatoric_eq_self_iff.mpr isSymmTraceFree_unitDevWitness3.trace_eq_zero]
      norm_num
    have hdiv : -Elasticity.tensorDiv σ x = 0 := by
      ext i; simp only [PiLp.neg_apply, Elasticity.tensorDiv_apply, σ, fderiv_const_apply,
        zero_apply, Finset.sum_const_zero, neg_zero, PiLp.zero_apply]
    have hσ_mem : unitDevWitness3 ∈ pressureElasticDomain (Set.Icc (0 : ℝ) 2) K_slice :=
      mem_pressureElasticDomain_iff.mpr ⟨0, ⟨le_rfl, by norm_num⟩, unitDevWitness3,
        ⟨isSymmTraceFree_unitDevWitness3, by rw [frobenius_norm_unitDevWitness3]; norm_num⟩,
        by simp only [zero_smul, zero_add]⟩
    have hslice_norm :
        ∀ ξ ∈ elasticSlice K_slice ((Fintype.card (Fin 3) : ℝ)⁻¹ * unitDevWitness3.trace),
          ⟪ξ - unitDevWitness3, unitDevWitness3⟫_ℝ ≤ 0 := by
      rw [isSymmTraceFree_unitDevWitness3.trace_eq_zero, mul_zero,
        normality_elasticSlice_iff isSymmTraceFree_unitDevWitness3]
      intro E ⟨_, hEnorm⟩
      rw [Elasticity.deviatoric_eq_self_iff.mpr isSymmTraceFree_unitDevWitness3.trace_eq_zero,
        inner_sub_left, real_inner_self_eq_norm_sq, frobenius_norm_sq_unitDevWitness3]
      have hcs := real_inner_le_norm E unitDevWitness3
      rw [frobenius_norm_unitDevWitness3, mul_one] at hcs; linarith
    have hy_diff : DifferentiableAt ℝ y x :=
      differentiableAt_id.add (Matrix.toEuclideanCLM (𝕜 := ℝ) unitDevWitness3).differentiableAt
    have hσ_diff : ∀ i j, DifferentiableAt ℝ (fun z ↦ σ z i j) x := fun i j ↦
      differentiableAt_const _
    exact ⟨hy_diff, hσ_diff, ⟨by rw [hstrain]; simp only [σ, add_zero], isSymmTraceFree_zero⟩,
      isSymmTraceFree_unitDevWitness3, hC.symm, hdiv, hσ_mem, hslice_norm⟩
  · let ξ : Matrix (Fin 3) (Fin 3) ℝ := (1 : ℝ) • 1 + (2 : ℝ) • unitDevWitness3
    have hξ_mem : ξ ∈ pressureElasticDomain (Set.Icc (0 : ℝ) 2) K_slice := by
      refine mem_pressureElasticDomain_iff.mpr ⟨1, ⟨by norm_num, by norm_num⟩,
        (2 : ℝ) • unitDevWitness3, ⟨isSymmTraceFree_unitDevWitness3.smul 2, ?_⟩, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), frobenius_norm_unitDevWitness3]; norm_num
    have hle := (hassoc 0 (mem_univ 0)).2.2.2.2.2.2.2 ξ hξ_mem
    have hcalc : ⟪ξ - σ 0, σ 0⟫_ℝ = 1 := by
      dsimp only [ξ, σ]
      rw [frobenius_inner_smul_one_add_sub_of_isSymmTraceFree 1 isSymmTraceFree_unitDevWitness3,
        Elasticity.deviatoric_eq_self_iff.mpr isSymmTraceFree_unitDevWitness3.trace_eq_zero,
        two_smul, add_sub_cancel_right, real_inner_self_eq_norm_sq,
        frobenius_norm_sq_unitDevWitness3]
    linarith

end NonAssocSeparationWitness

section FreeEnergyHelpers

variable {ι : Type*} [Fintype ι]

private lemma isLittleO_of_abs_le_mul_norm_sq {ε : Matrix ι ι ℝ} (C : ℝ) (f : Matrix ι ι ℝ → ℝ)
    (hf : ∀ e, |f e| ≤ C * ‖e - ε‖ ^ 2) : f =o[𝓝 ε] fun e ↦ e - ε := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let M : ℝ := max C 0 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  filter_upwards [Metric.ball_mem_nhds ε (div_pos hc hM)] with e he
  have he_lt : ‖e - ε‖ ≤ c / M := by
    simpa only [Metric.mem_ball, dist_eq_norm] using (he : dist e ε < c / M).le
  calc ‖f e‖ = |f e| := Real.norm_eq_abs _
    _ ≤ C * ‖e - ε‖ ^ 2 := hf e
    _ ≤ M * ‖e - ε‖ * ‖e - ε‖ := by
        have hC : C ≤ M := by dsimp [M]; linarith [le_max_left C 0]
        nlinarith [sq_nonneg ‖e - ε‖]
    _ ≤ c * ‖e - ε‖ := mul_le_mul_of_nonneg_right ((le_div_iff₀' hM).mp he_lt) (norm_nonneg _)

end FreeEnergyHelpers

section FreeEnergy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Variational elastoplastic free energy `ψ(ε, ε_p, p)`. -/
noncomputable def freeEnergy (K μ β : ℝ) (ρ : ℝ → ℝ) (ε ε_p : Matrix ι ι ℝ) (p : ℝ) : ℝ :=
  (K / 2) * ε.trace ^ 2 + μ * ‖Elasticity.deviatoric ε - ε_p‖ ^ 2 +
    ρ ε.trace * p + (β / 2) * ‖ε_p‖ ^ 2

theorem freeEnergy_def (K μ β : ℝ) (ρ : ℝ → ℝ) (ε ε_p : Matrix ι ι ℝ) (p : ℝ) :
    freeEnergy K μ β ρ ε ε_p p =
      (K / 2) * ε.trace ^ 2 + μ * ‖Elasticity.deviatoric ε - ε_p‖ ^ 2 +
        ρ ε.trace * p + (β / 2) * ‖ε_p‖ ^ 2 := by rfl

/-- Joint continuity of `freeEnergy` whenever the yield profile `ρ` is continuous. -/
theorem continuous_freeEnergy (K μ β : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ) :
    Continuous (fun x : Matrix ι ι ℝ × Matrix ι ι ℝ × ℝ ↦
      freeEnergy K μ β ρ x.1 x.2.1 x.2.2) := by
  have htr : Continuous (fun ε : Matrix ι ι ℝ ↦ ε.trace) := (traceCLM ι).continuous
  have hdev : Continuous (fun ε : Matrix ι ι ℝ ↦ Elasticity.deviatoric ε) := by
    simp only [Elasticity.deviatoric_def, smul_smul]
    exact continuous_id.sub ((continuous_const.mul htr).smul continuous_const)
  exact (((continuous_const.mul ((htr.comp continuous_fst).pow 2)).add
    (continuous_const.mul
      ((((hdev.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).norm).pow 2))).add
    ((hρ.comp (htr.comp continuous_fst)).mul (continuous_snd.comp continuous_snd))).add
    (continuous_const.mul (((continuous_fst.comp continuous_snd).norm).pow 2))

/-- Stress tensor `σ = ∂_ε ψ = (K tr ε + ρ'(tr ε) p) I + 2 μ (dev ε - ε_p)`. -/
noncomputable def stressTensor (K μ : ℝ) (ρ : ℝ → ℝ) (ε ε_p : Matrix ι ι ℝ) (p : ℝ) :
    Matrix ι ι ℝ :=
  (K * ε.trace + deriv ρ ε.trace * p) • (1 : Matrix ι ι ℝ) +
    (2 * μ) • (Elasticity.deviatoric ε - ε_p)

theorem stressTensor_def (K μ : ℝ) (ρ : ℝ → ℝ) (ε ε_p : Matrix ι ι ℝ) (p : ℝ) :
    stressTensor K μ ρ ε ε_p p =
      (K * ε.trace + deriv ρ ε.trace * p) • (1 : Matrix ι ι ℝ) +
        (2 * μ) • (Elasticity.deviatoric ε - ε_p) := by rfl

/-- The deviatoric part of `stressTensor` is `(2 * μ) • (deviatoric ε - ε_p)`. -/
theorem deviatoric_stressTensor [Nonempty ι] (K μ : ℝ) (ρ : ℝ → ℝ) {ε ε_p : Matrix ι ι ℝ}
    (p : ℝ) (hεp : ε_p.trace = 0) :
    Elasticity.deviatoric (stressTensor K μ ρ ε ε_p p) =
      (2 * μ) • (Elasticity.deviatoric ε - ε_p) := by
  rw [stressTensor_def, Elasticity.deviatoric_add, Elasticity.deviatoric_smul,
    Elasticity.deviatoric_one, smul_zero, zero_add, Elasticity.deviatoric_smul,
    Elasticity.deviatoric_sub, Elasticity.deviatoric_deviatoric,
    Elasticity.deviatoric_eq_self_iff.mpr hεp]

/-- The spherical coordinate of `stressTensor` is `K * ε.trace + deriv ρ ε.trace * p`. -/
theorem spherical_stressTensor [Nonempty ι] (K μ : ℝ) (ρ : ℝ → ℝ) {ε ε_p : Matrix ι ι ℝ}
    (p : ℝ) (hεp : ε_p.trace = 0) :
    (Fintype.card ι : ℝ)⁻¹ * (stressTensor K μ ρ ε ε_p p).trace =
      K * ε.trace + deriv ρ ε.trace * p := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [stressTensor_def, trace_add, trace_smul, trace_one, smul_eq_mul, trace_smul, trace_sub,
    Elasticity.trace_deviatoric, hεp, sub_zero, smul_zero, add_zero]
  field_simp [hd]

/-- Exact Frobenius gradient of `ε ↦ freeEnergy K μ β ρ ε ε_p p` assuming `HasDerivAt ρ ρ' ε.trace`
and trace-free plastic strain `ε_p`. -/
theorem hasGradientAt_freeEnergy_of_hasDerivAt [Nonempty ι] (K μ β : ℝ) {ρ : ℝ → ℝ} {ρ' : ℝ}
    {ε ε_p : Matrix ι ι ℝ} (p : ℝ) (hρ : HasDerivAt ρ ρ' ε.trace) (hεp : ε_p.trace = 0) :
    HasGradientAt (fun e : Matrix ι ι ℝ ↦ freeEnergy K μ β ρ e ε_p p)
      ((K * ε.trace + ρ' * p) • (1 : Matrix ι ι ℝ) +
        (2 * μ) • (Elasticity.deviatoric ε - ε_p)) ε := by
  rw [hasGradientAt_iff_isLittleO]
  let d : Matrix ι ι ℝ := Elasticity.deviatoric ε - ε_p
  let g : Matrix ι ι ℝ := (K * ε.trace + ρ' * p) • (1 : Matrix ι ι ℝ) + (2 * μ) • d
  have htr_le : ∀ δ : Matrix ι ι ℝ, |δ.trace| ≤ ‖(1 : Matrix ι ι ℝ)‖ * ‖δ‖ := fun δ ↦ by
    rw [← frobenius_inner_one_left]; exact abs_real_inner_le_norm _ _
  have h1_o : (fun e : Matrix ι ι ℝ ↦ (K / 2) * (e - ε).trace ^ 2) =o[𝓝 ε] fun e ↦ e - ε := by
    refine isLittleO_of_abs_le_mul_norm_sq (|K / 2| * ‖(1 : Matrix ι ι ℝ)‖ ^ 2) _ fun e ↦ ?_
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (htr_le (e - ε)) 2
    rw [sq_abs] at hsq
    rw [abs_mul, abs_of_nonneg (sq_nonneg (e - ε).trace)]
    calc |K / 2| * (e - ε).trace ^ 2 ≤ |K / 2| * (‖(1 : Matrix ι ι ℝ)‖ * ‖e - ε‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
      _ = (|K / 2| * ‖(1 : Matrix ι ι ℝ)‖ ^ 2) * ‖e - ε‖ ^ 2 := by ring
  let Cdev : ℝ := 1 + (Fintype.card ι : ℝ)⁻¹ * ‖(1 : Matrix ι ι ℝ)‖ ^ 2
  have h2_o : (fun e : Matrix ι ι ℝ ↦ μ * ‖Elasticity.deviatoric (e - ε)‖ ^ 2) =o[𝓝 ε]
      fun e ↦ e - ε := by
    refine isLittleO_of_abs_le_mul_norm_sq (|μ| * Cdev ^ 2) _ fun e ↦ ?_
    have hle : ‖Elasticity.deviatoric (e - ε)‖ ≤ Cdev * ‖e - ε‖ := by
      rw [Elasticity.deviatoric_def, smul_smul]
      calc ‖(e - ε) - ((Fintype.card ι : ℝ)⁻¹ * (e - ε).trace) • (1 : Matrix ι ι ℝ)‖
          ≤ ‖e - ε‖ + |(Fintype.card ι : ℝ)⁻¹ * (e - ε).trace| * ‖(1 : Matrix ι ι ℝ)‖ :=
            (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
        _ ≤ ‖e - ε‖ + (Fintype.card ι : ℝ)⁻¹ * (‖(1 : Matrix ι ι ℝ)‖ * ‖e - ε‖) *
              ‖(1 : Matrix ι ι ℝ)‖ := by
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
            have h := htr_le (e - ε); gcongr
        _ = Cdev * ‖e - ε‖ := by dsimp [Cdev]; ring
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖Elasticity.deviatoric (e - ε)‖)]
    calc |μ| * ‖Elasticity.deviatoric (e - ε)‖ ^ 2 ≤ |μ| * (Cdev * ‖e - ε‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) (abs_nonneg _)
      _ = (|μ| * Cdev ^ 2) * ‖e - ε‖ ^ 2 := by ring
  have h3_o : (fun e : Matrix ι ι ℝ ↦ p * (ρ e.trace - ρ ε.trace - ρ' * (e.trace - ε.trace)))
      =o[𝓝 ε] fun e ↦ e - ε := by
    have hρ_o : (fun t : ℝ ↦ ρ t - ρ ε.trace - ρ' * (t - ε.trace)) =o[𝓝 ε.trace]
        fun t ↦ t - ε.trace := by
      simpa only [smul_eq_mul, mul_comm ρ'] using hasDerivAt_iff_isLittleO.mp hρ
    have htr_big : (fun e : Matrix ι ι ℝ ↦ e.trace - ε.trace) =O[𝓝 ε] fun e ↦ e - ε :=
      Asymptotics.IsBigO.of_bound ‖(1 : Matrix ι ι ℝ)‖
        (Filter.Eventually.of_forall fun e ↦ by rw [Real.norm_eq_abs, ← trace_sub]; exact htr_le _)
    exact ((hρ_o.comp_tendsto (traceCLM ι).continuous.continuousAt).trans_isBigO
      htr_big).const_mul_left p
  refine ((h1_o.add h2_o).add h3_o).congr_left fun e ↦ ?_
  have hsplit : Elasticity.deviatoric e - ε_p = d + Elasticity.deviatoric (e - ε) := by
    rw [Elasticity.deviatoric_sub]; dsimp [d]; abel
  have hinner : ⟪d, Elasticity.deviatoric (e - ε)⟫_ℝ = ⟪d, e - ε⟫_ℝ := by
    rw [Elasticity.frobenius_inner_deviatoric_right, ← Elasticity.frobenius_inner_deviatoric_left]
    dsimp [d]
    rw [Elasticity.deviatoric_sub, Elasticity.deviatoric_deviatoric,
      Elasticity.deviatoric_eq_self_iff.mpr hεp]
  have hg_inner : ⟪g, e - ε⟫_ℝ =
      (K * ε.trace + ρ' * p) * (e - ε).trace + ⟪(2 * μ) • d, e - ε⟫_ℝ := by
    dsimp [g]; rw [inner_add_left, frobenius_inner_smul_left_real, frobenius_inner_one_left]
  simp only [freeEnergy_def]
  rw [hsplit, norm_add_sq_real, hinner, hg_inner, frobenius_inner_smul_left_real,
    show e.trace = ε.trace + (e - ε).trace by rw [trace_sub]; ring]
  simp only [trace_sub]; ring

/-- Frobenius gradient of `ε ↦ freeEnergy K μ β ρ ε ε_p p` equals `stressTensor K μ ρ ε ε_p p`
when `ρ` is differentiable at `ε.trace` and `ε_p.trace = 0`. -/
theorem hasGradientAt_freeEnergy [Nonempty ι] (K μ β : ℝ) {ρ : ℝ → ℝ}
    {ε ε_p : Matrix ι ι ℝ} (p : ℝ) (hρ : DifferentiableAt ℝ ρ ε.trace) (hεp : ε_p.trace = 0) :
    HasGradientAt (fun e : Matrix ι ι ℝ ↦ freeEnergy K μ β ρ e ε_p p)
      (stressTensor K μ ρ ε ε_p p) ε := by
  simpa only [stressTensor_def] using
    hasGradientAt_freeEnergy_of_hasDerivAt K μ β p hρ.hasDerivAt hεp

/-- Exact `gradient` formula for `freeEnergy` with respect to `ε`. -/
theorem gradient_freeEnergy [Nonempty ι] (K μ β : ℝ) {ρ : ℝ → ℝ}
    {ε ε_p : Matrix ι ι ℝ} (p : ℝ) (hρ : DifferentiableAt ℝ ρ ε.trace) (hεp : ε_p.trace = 0) :
    gradient (fun e : Matrix ι ι ℝ ↦ freeEnergy K μ β ρ e ε_p p) ε =
      stressTensor K μ ρ ε ε_p p :=
  (hasGradientAt_freeEnergy K μ β p hρ hεp).gradient

/-- Alternative free energy including plastic volumetric consolidation strain `θ_p`. -/
noncomputable def consolidationFreeEnergy (K μ β : ℝ) (ρ : ℝ → ℝ) (ε ε_p : Matrix ι ι ℝ)
    (θ_p p : ℝ) : ℝ :=
  (K / 2) * (ε.trace - θ_p) ^ 2 + μ * ‖Elasticity.deviatoric ε - ε_p‖ ^ 2 +
    ρ θ_p * p + (β / 2) * ‖ε_p‖ ^ 2

theorem consolidationFreeEnergy_def (K μ β : ℝ) (ρ : ℝ → ℝ) (ε ε_p : Matrix ι ι ℝ)
    (θ_p p : ℝ) :
    consolidationFreeEnergy K μ β ρ ε ε_p θ_p p =
      (K / 2) * (ε.trace - θ_p) ^ 2 + μ * ‖Elasticity.deviatoric ε - ε_p‖ ^ 2 +
        ρ θ_p * p + (β / 2) * ‖ε_p‖ ^ 2 := by rfl

/-- Alternative free energy decoupling the `ρ(tr ε)` factor into the dissipation potential. -/
noncomputable def altFreeEnergy (K μ β : ℝ) (ε ε_p : Matrix ι ι ℝ) (p : ℝ) : ℝ :=
  (K / 2) * ε.trace ^ 2 + μ * ‖Elasticity.deviatoric ε - ε_p‖ ^ 2 +
    p + (β / 2) * ‖ε_p‖ ^ 2

theorem altFreeEnergy_def (K μ β : ℝ) (ε ε_p : Matrix ι ι ℝ) (p : ℝ) :
    altFreeEnergy K μ β ε ε_p p =
      (K / 2) * ε.trace ^ 2 + μ * ‖Elasticity.deviatoric ε - ε_p‖ ^ 2 +
        p + (β / 2) * ‖ε_p‖ ^ 2 := by rfl

end FreeEnergy

section DissipationPotential

variable {ι : Type*} [Fintype ι]

/-- Indicator dissipation potential `Δ(ε_p_dot, p_dot) = 0` if `‖ε_p_dot‖ ≤ p_dot`, else `⊤`. -/
noncomputable def dissipationPotential (ε_p_dot : Matrix ι ι ℝ) (p_dot : ℝ) : EReal := by
  classical exact if ‖ε_p_dot‖ ≤ p_dot then (0 : EReal) else ⊤

theorem dissipationPotential_def (ε_p_dot : Matrix ι ι ℝ) (p_dot : ℝ) :
    dissipationPotential ε_p_dot p_dot = by
      classical exact if ‖ε_p_dot‖ ≤ p_dot then (0 : EReal) else ⊤ := by rfl

@[simp]
theorem dissipationPotential_of_le {ε_p_dot : Matrix ι ι ℝ} {p_dot : ℝ}
    (h : ‖ε_p_dot‖ ≤ p_dot) : dissipationPotential ε_p_dot p_dot = 0 := by
  classical simp only [dissipationPotential_def, h, ↓reduceIte]

@[simp]
theorem dissipationPotential_of_lt {ε_p_dot : Matrix ι ι ℝ} {p_dot : ℝ}
    (h : p_dot < ‖ε_p_dot‖) : dissipationPotential ε_p_dot p_dot = ⊤ := by
  classical simp only [dissipationPotential_def, not_le.mpr h, ↓reduceIte]

/-- `dissipationPotential` is always nonnegative. -/
theorem dissipationPotential_nonneg (ε_p_dot : Matrix ι ι ℝ) (p_dot : ℝ) :
    0 ≤ dissipationPotential ε_p_dot p_dot := by
  by_cases h : ‖ε_p_dot‖ ≤ p_dot
  · simp only [dissipationPotential_of_le h, le_refl]
  · simp only [dissipationPotential_of_lt (lt_of_not_ge h), le_top]

/-- `dissipationPotential` never takes the value `⊥`. -/
theorem dissipationPotential_ne_bot (ε_p_dot : Matrix ι ι ℝ) (p_dot : ℝ) :
    dissipationPotential ε_p_dot p_dot ≠ ⊥ := by
  by_cases h : ‖ε_p_dot‖ ≤ p_dot
  · simp only [dissipationPotential_of_le h, ne_eq, EReal.zero_ne_bot, not_false_eq_true]
  · rw [dissipationPotential_of_lt (lt_of_not_ge h)]; exact top_ne_bot

/-- Positive homogeneity of `dissipationPotential` for `c ≥ 0`. -/
theorem dissipationPotential_smul {c : ℝ} (hc : 0 ≤ c) (ε_p_dot : Matrix ι ι ℝ) (p_dot : ℝ) :
    dissipationPotential (c • ε_p_dot) (c * p_dot) =
      (c : EReal) * dissipationPotential ε_p_dot p_dot := by
  rcases hc.eq_or_lt with rfl | hpos
  · rw [zero_smul, zero_mul, EReal.coe_zero, zero_mul,
      dissipationPotential_of_le (norm_zero (E := Matrix ι ι ℝ)).le]
  · by_cases h : ‖ε_p_dot‖ ≤ p_dot
    · rw [dissipationPotential_of_le h, dissipationPotential_of_le (by
        rw [norm_smul, Real.norm_of_nonneg hpos.le]; exact mul_le_mul_of_nonneg_left h hpos.le),
        mul_zero]
    · rw [dissipationPotential_of_lt (lt_of_not_ge h), dissipationPotential_of_lt (by
        rw [norm_smul, Real.norm_of_nonneg hpos.le]
        exact mul_lt_mul_of_pos_left (lt_of_not_ge h) hpos), EReal.coe_mul_top_of_pos hpos]

/-- Subadditivity of `dissipationPotential`. -/
theorem dissipationPotential_add_le (ε₁ ε₂ : Matrix ι ι ℝ) (p₁ p₂ : ℝ) :
    dissipationPotential (ε₁ + ε₂) (p₁ + p₂) ≤
      dissipationPotential ε₁ p₁ + dissipationPotential ε₂ p₂ := by
  by_cases h₁ : ‖ε₁‖ ≤ p₁
  · by_cases h₂ : ‖ε₂‖ ≤ p₂
    · rw [dissipationPotential_of_le h₁, dissipationPotential_of_le h₂,
        dissipationPotential_of_le ((norm_add_le ε₁ ε₂).trans (add_le_add h₁ h₂)), add_zero]
    · rw [dissipationPotential_of_lt (lt_of_not_ge h₂),
        EReal.add_top_of_ne_bot (dissipationPotential_ne_bot ε₁ p₁)]; exact le_top
  · rw [dissipationPotential_of_lt (lt_of_not_ge h₁),
      EReal.top_add_of_ne_bot (dissipationPotential_ne_bot ε₂ p₂)]; exact le_top

/-- Convexity of `dissipationPotential` in convex-combination form. -/
theorem dissipationPotential_convex_combo {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ε₁ ε₂ : Matrix ι ι ℝ) (p₁ p₂ : ℝ) :
    dissipationPotential (a • ε₁ + b • ε₂) (a * p₁ + b * p₂) ≤
      (a : EReal) * dissipationPotential ε₁ p₁ + (b : EReal) * dissipationPotential ε₂ p₂ :=
  (dissipationPotential_add_le _ _ _ _).trans_eq
    (by rw [dissipationPotential_smul ha, dissipationPotential_smul hb])

/-- Convexity of the real epigraph of `dissipationPotential`. -/
theorem convex_epigraph_dissipationPotential :
    Convex ℝ {q : (Matrix ι ι ℝ × ℝ) × ℝ | dissipationPotential q.1.1 q.1.2 ≤ (q.2 : EReal)} := by
  rintro ⟨⟨ε₁, p₁⟩, r₁⟩ hr₁ ⟨⟨ε₂, p₂⟩, r₂⟩ hr₂ a b ha hb _
  have hr₁' : dissipationPotential ε₁ p₁ ≤ (r₁ : EReal) := hr₁
  have hr₂' : dissipationPotential ε₂ p₂ ≤ (r₂ : EReal) := hr₂
  have haE : (0 : EReal) ≤ (a : EReal) := EReal.coe_nonneg.mpr ha
  have hbE : (0 : EReal) ≤ (b : EReal) := EReal.coe_nonneg.mpr hb
  calc dissipationPotential (a • ε₁ + b • ε₂) (a * p₁ + b * p₂)
      ≤ (a : EReal) * dissipationPotential ε₁ p₁ + (b : EReal) * dissipationPotential ε₂ p₂ :=
        dissipationPotential_convex_combo ha hb ε₁ ε₂ p₁ p₂
    _ ≤ (a : EReal) * (r₁ : EReal) + (b : EReal) * (r₂ : EReal) := by gcongr
    _ = ((a * r₁ + b * r₂ : ℝ) : EReal) := by push_cast; rfl

/-- Alternative pressure-weighted dissipation potential `(ρ (tr ε) : EReal) * Δ(ε_p_dot, p_dot)`. -/
noncomputable def altDissipationPotential (ρ : ℝ → ℝ) (ε ε_p_dot : Matrix ι ι ℝ)
    (p_dot : ℝ) : EReal :=
  (ρ ε.trace : EReal) * dissipationPotential ε_p_dot p_dot

theorem altDissipationPotential_def (ρ : ℝ → ℝ) (ε ε_p_dot : Matrix ι ι ℝ) (p_dot : ℝ) :
    altDissipationPotential ρ ε ε_p_dot p_dot =
      (ρ ε.trace : EReal) * dissipationPotential ε_p_dot p_dot := by rfl

/-- Positive homogeneity of `altDissipationPotential` for `c ≥ 0`. -/
theorem altDissipationPotential_smul {ρ : ℝ → ℝ} {ε : Matrix ι ι ℝ} {c : ℝ}
    (hc : 0 ≤ c) (ε_p_dot : Matrix ι ι ℝ) (p_dot : ℝ) :
    altDissipationPotential ρ ε (c • ε_p_dot) (c * p_dot) =
      (c : EReal) * altDissipationPotential ρ ε ε_p_dot p_dot := by
  rw [altDissipationPotential_def, altDissipationPotential_def, dissipationPotential_smul hc,
    ← mul_assoc, ← EReal.coe_mul, mul_comm (ρ ε.trace) c, EReal.coe_mul, mul_assoc]

/-- Convex-combination inequality for `altDissipationPotential` when `0 ≤ ρ (tr ε)`. -/
theorem altDissipationPotential_convex_combo {ρ : ℝ → ℝ} {ε : Matrix ι ι ℝ}
    (hρ : 0 ≤ ρ ε.trace) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ε₁ ε₂ : Matrix ι ι ℝ) (p₁ p₂ : ℝ) :
    altDissipationPotential ρ ε (a • ε₁ + b • ε₂) (a * p₁ + b * p₂) ≤
      (a : EReal) * altDissipationPotential ρ ε ε₁ p₁ +
        (b : EReal) * altDissipationPotential ρ ε ε₂ p₂ := by
  have h1 := mul_le_mul_of_nonneg_left (dissipationPotential_convex_combo ha hb ε₁ ε₂ p₁ p₂)
    (EReal.coe_nonneg.mpr hρ)
  have hnn₁ := mul_nonneg (EReal.coe_nonneg.mpr ha) (dissipationPotential_nonneg ε₁ p₁)
  have hnn₂ := mul_nonneg (EReal.coe_nonneg.mpr hb) (dissipationPotential_nonneg ε₂ p₂)
  rw [altDissipationPotential_def, altDissipationPotential_def, altDissipationPotential_def]
  refine h1.trans_eq ?_
  rw [EReal.left_distrib_of_nonneg hnn₁ hnn₂, ← mul_assoc, ← mul_assoc, ← EReal.coe_mul,
    ← EReal.coe_mul, mul_comm (ρ ε.trace) a, mul_comm (ρ ε.trace) b, EReal.coe_mul, EReal.coe_mul,
    mul_assoc, mul_assoc]

/-- Convexity of the real epigraph of `altDissipationPotential` when `0 ≤ ρ (tr ε)`. -/
theorem convex_epigraph_altDissipationPotential {ρ : ℝ → ℝ} {ε : Matrix ι ι ℝ}
    (hρ : 0 ≤ ρ ε.trace) :
    Convex ℝ {q : (Matrix ι ι ℝ × ℝ) × ℝ |
      altDissipationPotential ρ ε q.1.1 q.1.2 ≤ (q.2 : EReal)} := by
  rintro ⟨⟨ε₁, p₁⟩, r₁⟩ hr₁ ⟨⟨ε₂, p₂⟩, r₂⟩ hr₂ a b ha hb _
  have hr₁' : altDissipationPotential ρ ε ε₁ p₁ ≤ (r₁ : EReal) := hr₁
  have hr₂' : altDissipationPotential ρ ε ε₂ p₂ ≤ (r₂ : EReal) := hr₂
  have haE : (0 : EReal) ≤ (a : EReal) := EReal.coe_nonneg.mpr ha
  have hbE : (0 : EReal) ≤ (b : EReal) := EReal.coe_nonneg.mpr hb
  calc altDissipationPotential ρ ε (a • ε₁ + b • ε₂) (a * p₁ + b * p₂)
      ≤ (a : EReal) * altDissipationPotential ρ ε ε₁ p₁ +
          (b : EReal) * altDissipationPotential ρ ε ε₂ p₂ :=
        altDissipationPotential_convex_combo hρ ha hb ε₁ ε₂ p₁ p₂
    _ ≤ (a : EReal) * (r₁ : EReal) + (b : EReal) * (r₂ : EReal) := by gcongr
    _ = ((a * r₁ + b * r₂ : ℝ) : EReal) := by push_cast; rfl

end DissipationPotential

end Papers.arxiv_2212_11783.VariationalPlasticity
