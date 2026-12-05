module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajit Desai, "Solving Stochastic PDEs Using
   FEniCS and UQtk", arXiv:2209.07882, https://arxiv.org/abs/2209.07882. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.BoundaryTrace
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.VariationalForms
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Deterministic Finite Element Formulation for Stochastic Diffusion

This module formalizes the deterministic finite element discretization of the stochastic elliptic
diffusion PDE in Section 3 of Ajit Desai, *Solving Stochastic PDEs Using
FEniCS and UQTk* (`arXiv:2209.07882`), under standard Lean axioms.

## Main declarations

1. **Conforming Dirichlet space and variational forms**:
   * `DirichletScalarFE`: conforming degree-`k` scalar Lagrange space with homogeneous Dirichlet
     boundary conditions on `boundaryMeshFacets Ω mesh`.
   * `memLp_top_of_ae_bounds`, `integrableOn_diffusionBilin`, `integrableOn_sourceFunctional`:
     `L^∞(Ω)` construction and Bochner integrability of diffusion and source integrands.
   * `diffusionBilin`, `sourceFunctional`, `diffusionBilin_eq_sum_closedInterior`: weighted
     diffusion bilinear form, deterministic forcing functional, and element-level assembly
     decomposition.
2. **Coercivity, unique solvability, and Galerkin stiffness matrices**:
   * `diffusionBilin_pos_of_ne_zero`, `exists_coercivity_diffusionBilin`,
     `existsUnique_detFEM_solution`: coercivity and unique deterministic FEM solvability on
     preconnected domains with nonempty boundary facets.
   * `detStiffnessMatrix`, `isSymm_detStiffnessMatrix`, `posDef_detStiffnessMatrix`,
     `isUnit_detStiffnessMatrix`, `detStiffnessMatrix_eq_sum_mesh`: symmetric positive definite
     Galerkin stiffness matrix, invertibility, and element-level assembly.
3. **Concrete 2D unit-square FEM witnesses**:
   * `unitSquare2_boundaryMeshFacets_nonempty`, `courantHatDirichletFE`,
     `courantHatDirichletFE_ne_zero`, `unitSquareDiffusionWitness`: non-degenerate 2D unit-square
     witness on the `2 × 2` uniform triangulation with lognormal diffusivity and unit forcing.
   * `unitSquareBubbleFun`, `unitSquareBubble_mem_lagrange`,
     `unitSquareBubbleDirichletFE`: quartic bubble function in `DirichletScalarFE` vanishing on
     `∂(0, 1)²`.

## Source correspondence

Corresponds to `myArxivTemplate.tex`, Section 3, lines 508–562:
* , : `DirichletScalarFE`, `diffusionBilin`, `sourceFunctional`,
  `existsUnique_detFEM_solution`, `detStiffnessMatrix`, `posDef_detStiffnessMatrix`,
  `isUnit_detStiffnessMatrix`.
* : `courantHatDirichletFE`, `unitSquareDiffusionWitness`,
  `unitSquareBubbleDirichletFE`.
* , `assemble_local`: `diffusionBilin_eq_sum_closedInterior`,
  `detStiffnessMatrix_eq_sum_mesh`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2209_07882

open MeasureTheory
open scoped RealInnerProductSpace Matrix

/-! ## Section 3: Weak Formulation and Deterministic FEM for Stochastic Diffusion -/

section DeterministicFEM

variable {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {σ Q : ℝ}

/-- Conforming degree-`k` scalar Lagrange finite element space with homogeneous Dirichlet
boundary conditions on `FiniteElement.boundaryMeshFacets Ω mesh`. -/
abbrev DirichletScalarFE (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) :=
  FiniteElement.zeroOnFacetsScalarSubmodule hmesh k (FiniteElement.boundaryMeshFacets Ω mesh)

private lemma integrableOn_inner_grad {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q}
    {k : ℕ} (u v : FiniteElement.ConformingScalarFE hmesh k) :
    IntegrableOn (fun x ↦ ⟪u.grad x, v.grad x⟫) Ω volume := by
  have hu := FiniteElement.memLp_piecewiseGrad hmesh
    (FiniteElement.ConformingFE.toSubmoduleLM u)
  have hv := FiniteElement.memLp_piecewiseGrad hmesh
    (FiniteElement.ConformingFE.toSubmoduleLM v)
  exact (hu.norm.integrable_mul hv.norm).mono'
    (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ norm_inner_le_norm (u.grad x) (v.grad x))

private lemma exists_ae_abs_le_of_memLp_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f ⊤ μ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂μ, |f x| ≤ M := by
  refine ⟨(eLpNorm f ⊤ μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  have hlt : eLpNorm f ⊤ μ < ⊤ := hf.eLpNorm_lt_top
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  have hx' : (‖f x‖ₑ : ENNReal) ≤ eLpNorm f ⊤ μ := by
    rwa [eLpNorm_exponent_top (hf := hf.aestronglyMeasurable)]
  have hreal := ENNReal.toReal_mono hlt.ne hx'
  simpa [Real.norm_eq_abs, ofReal_norm] using hreal

omit [NeZero d] in
/-- Construct `MemLp c_d ⊤ (volume.restrict Ω)` from a.e. strong measurability and a.e.
boundedness on `Ω`. -/
theorem memLp_top_of_ae_bounds {c_d : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc_meas : AEStronglyMeasurable c_d (volume.restrict Ω))
    {M : ℝ} (hc_bdd : ∀ᵐ x ∂volume.restrict Ω, |c_d x| ≤ M) :
    MemLp c_d ⊤ (volume.restrict Ω) := by
  refine memLp_top_of_bound hc_meas M ?_
  filter_upwards [hc_bdd] with x hx
  simpa [Real.norm_eq_abs] using hx

/-- Integrability of the weighted diffusion integrand `c_d x * ⟪u.grad x, v.grad x⟫` on `Ω`
for any bounded measurable diffusivity `c_d ∈ L^∞(Ω)`. -/
theorem integrableOn_diffusionBilin (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {k : ℕ} {c_d : EuclideanSpace ℝ (Fin d) → ℝ} (hc : MemLp c_d ⊤ (volume.restrict Ω))
    (u v : FiniteElement.ConformingScalarFE hmesh k) :
    IntegrableOn (fun x ↦ c_d x * ⟪u.grad x, v.grad x⟫) Ω volume := by
  obtain ⟨M, hM, hbdd⟩ := exists_ae_abs_le_of_memLp_top hc
  have hu := FiniteElement.memLp_piecewiseGrad hmesh
    (FiniteElement.ConformingFE.toSubmoduleLM u)
  have hv := FiniteElement.memLp_piecewiseGrad hmesh
    (FiniteElement.ConformingFE.toSubmoduleLM v)
  have hdom : IntegrableOn (fun x ↦ M * (‖u.grad x‖ * ‖v.grad x‖)) Ω volume :=
    (hu.norm.integrable_mul hv.norm).const_mul M
  refine hdom.mono' (hc.aestronglyMeasurable.mul
    (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)) ?_
  filter_upwards [hbdd] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hx (abs_real_inner_le_norm (u.grad x) (v.grad x))
    (abs_nonneg _) hM

/-- Weighted diffusion bilinear form `(u, v) ↦ ∫ x in Ω, c_d x * ⟪u.1.grad x, v.1.grad x⟫`
on the homogeneous Dirichlet conforming finite element space `DirichletScalarFE hmesh k`. -/
def diffusionBilin (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (c_d : EuclideanSpace ℝ (Fin d) → ℝ) (hc : MemLp c_d ⊤ (volume.restrict Ω)) :
    DirichletScalarFE hmesh k →ₗ[ℝ] DirichletScalarFE hmesh k →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ ∫ x in Ω, c_d x * ⟪u.1.grad x, v.1.grad x⟫
      map_add' := fun v₁ v₂ ↦ by
        have hint : ∀ v : DirichletScalarFE hmesh k,
            IntegrableOn (fun x ↦ c_d x * ⟪u.1.grad x, v.1.grad x⟫) Ω volume :=
          fun v ↦ integrableOn_diffusionBilin hmesh hc u.1 v.1
        have hpt : (fun x ↦ c_d x * ⟪u.1.grad x, (v₁ + v₂).1.grad x⟫) =
            fun x ↦ c_d x * ⟪u.1.grad x, v₁.1.grad x⟫ + c_d x * ⟪u.1.grad x, v₂.1.grad x⟫ := by
          ext x
          change c_d x * ⟪u.1.grad x,
            (FiniteElement.ConformingFE.gradLM (v₁.1 + v₂.1)) x⟫ = _
          rw [map_add, Pi.add_apply, inner_add_right, mul_add]
          rfl
        rw [hpt, integral_add (hint v₁) (hint v₂)]
      map_smul' := fun r v ↦ by
        have hpt : (fun x ↦ c_d x * ⟪u.1.grad x, (r • v).1.grad x⟫) =
            fun x ↦ r * (c_d x * ⟪u.1.grad x, v.1.grad x⟫) := by
          ext x
          change c_d x * ⟪u.1.grad x,
            (FiniteElement.ConformingFE.gradLM (r • v.1)) x⟫ = _
          rw [map_smul, Pi.smul_apply, real_inner_smul_right]
          dsimp only [FiniteElement.ConformingFE.gradLM_apply]
          ring
        simp only [RingHom.id_apply, smul_eq_mul, hpt, integral_const_mul] }
  map_add' u₁ u₂ := by
    ext v
    have hint : ∀ u : DirichletScalarFE hmesh k,
        IntegrableOn (fun x ↦ c_d x * ⟪u.1.grad x, v.1.grad x⟫) Ω volume :=
      fun u ↦ integrableOn_diffusionBilin hmesh hc u.1 v.1
    have hpt : (fun x ↦ c_d x * ⟪(u₁ + u₂).1.grad x, v.1.grad x⟫) =
        fun x ↦ c_d x * ⟪u₁.1.grad x, v.1.grad x⟫ + c_d x * ⟪u₂.1.grad x, v.1.grad x⟫ := by
      ext x
      change c_d x * ⟪(FiniteElement.ConformingFE.gradLM (u₁.1 + u₂.1)) x,
        v.1.grad x⟫ = _
      rw [map_add, Pi.add_apply, inner_add_left, mul_add]
      rfl
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hpt,
      integral_add (hint u₁) (hint u₂)]
  map_smul' r u := by
    ext v
    have hpt : (fun x ↦ c_d x * ⟪(r • u).1.grad x, v.1.grad x⟫) =
        fun x ↦ r * (c_d x * ⟪u.1.grad x, v.1.grad x⟫) := by
      ext x
      change c_d x * ⟪(FiniteElement.ConformingFE.gradLM (r • u.1)) x,
        v.1.grad x⟫ = _
      rw [map_smul, Pi.smul_apply, real_inner_smul_left]
      dsimp only [FiniteElement.ConformingFE.gradLM_apply]
      ring
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, hpt, integral_const_mul]

/-- Definitional formula for `diffusionBilin`. -/
theorem diffusionBilin_def (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (c_d : EuclideanSpace ℝ (Fin d) → ℝ) (hc : MemLp c_d ⊤ (volume.restrict Ω))
    (u v : DirichletScalarFE hmesh k) :
    diffusionBilin hmesh k c_d hc u v = ∫ x in Ω, c_d x * ⟪u.1.grad x, v.1.grad x⟫ :=
  rfl

/-- Evaluation formula for `diffusionBilin`. -/
@[simp, grind =]
theorem diffusionBilin_apply (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (c_d : EuclideanSpace ℝ (Fin d) → ℝ) (hc : MemLp c_d ⊤ (volume.restrict Ω))
    (u v : DirichletScalarFE hmesh k) :
    diffusionBilin hmesh k c_d hc u v = ∫ x in Ω, c_d x * ⟪u.1.grad x, v.1.grad x⟫ :=
  rfl

/-- Symmetry of the weighted diffusion bilinear form `diffusionBilin`. -/
theorem diffusionBilin_comm (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {c_d : EuclideanSpace ℝ (Fin d) → ℝ} (hc : MemLp c_d ⊤ (volume.restrict Ω))
    (u v : DirichletScalarFE hmesh k) :
    diffusionBilin hmesh k c_d hc u v = diffusionBilin hmesh k c_d hc v u := by
  simp only [diffusionBilin_def]
  exact setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ by rw [real_inner_comm]

omit [NeZero d] in
/-- Integrability of `F x * v.1 x` on `Ω` for `F ∈ L¹(Ω)` and `v : DirichletScalarFE hmesh k`. -/
theorem integrableOn_sourceFunctional (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {k : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : IntegrableOn F Ω volume)
    (v : FiniteElement.ConformingScalarFE hmesh k) :
    IntegrableOn (fun x ↦ F x * v x) Ω volume := by
  obtain ⟨M, hM⟩ := hmesh.isCompact_closure.exists_bound_of_continuousOn v.continuousOn_closure
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hv_aesm : AEStronglyMeasurable (v : EuclideanSpace ℝ (Fin d) → ℝ) (volume.restrict Ω) :=
    v.continuousOn_closure.aestronglyMeasurable_of_subset_isCompact hmesh.isCompact_closure
      hmesh.isOpen.measurableSet subset_closure
  refine (hF.norm.const_mul (max M 0)).mono' (hF.aestronglyMeasurable.mul hv_aesm) ?_
  refine (ae_restrict_iff' hmesh.isOpen.measurableSet).mpr (.of_forall fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul ((hM x (subset_closure hx)).trans (le_max_left M 0))
    (by simp) (abs_nonneg _) hM0

/-- Deterministic forcing linear functional `v ↦ ∫ x in Ω, F x * v.1 x` on
`DirichletScalarFE hmesh k` for `F ∈ L¹(Ω)`. -/
def sourceFunctional (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (hF : IntegrableOn F Ω volume) :
    DirichletScalarFE hmesh k →ₗ[ℝ] ℝ where
  toFun v := ∫ x in Ω, F x * v.1 x
  map_add' v₁ v₂ := by
    have hpt : (fun x ↦ F x * (v₁ + v₂).1 x) =
        fun x ↦ F x * v₁.1 x + F x * v₂.1 x := by
      ext x
      simp [mul_add]
    rw [hpt, integral_add (integrableOn_sourceFunctional hmesh hF v₁.1)
      (integrableOn_sourceFunctional hmesh hF v₂.1)]
  map_smul' r v := by
    have hpt : (fun x ↦ F x * (r • v).1 x) = fun x ↦ r * (F x * v.1 x) := by
      ext x
      simp only [SetLike.val_smul, FiniteElement.ConformingFE.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [RingHom.id_apply, smul_eq_mul, hpt, integral_const_mul]

omit [NeZero d] in
/-- Definitional formula for `sourceFunctional`. -/
theorem sourceFunctional_def (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (hF : IntegrableOn F Ω volume)
    (v : DirichletScalarFE hmesh k) :
    sourceFunctional hmesh k F hF v = ∫ x in Ω, F x * v.1 x :=
  rfl

omit [NeZero d] in
/-- Evaluation formula for `sourceFunctional`. -/
@[simp, grind =]
theorem sourceFunctional_apply (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (hF : IntegrableOn F Ω volume)
    (v : DirichletScalarFE hmesh k) :
    sourceFunctional hmesh k F hF v = ∫ x in Ω, F x * v.1 x :=
  rfl

/-- **Element-level assembly decomposition (`assemble_local`)**: the global diffusion bilinear
form decomposes as the sum of element integrals over `T ∈ mesh`. -/
theorem diffusionBilin_eq_sum_closedInterior (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {k : ℕ} {c_d : EuclideanSpace ℝ (Fin d) → ℝ} (hc : MemLp c_d ⊤ (volume.restrict Ω))
    (u v : DirichletScalarFE hmesh k) :
    diffusionBilin hmesh k c_d hc u v =
      ∑ T ∈ mesh, ∫ x in T.closedInterior, c_d x * ⟪u.1.grad x, v.1.grad x⟫ :=
  hmesh.setIntegral_eq_sum_closedInterior (integrableOn_diffusionBilin hmesh hc u.1 v.1)

/-- Lower bound `c_min * pressureGradNormSq hmesh k u.1 ≤ diffusionBilin hmesh k c_d hc u u`
when `c_min ≤ c_d` a.e. on `Ω`. -/
theorem diffusionBilin_ge_mul_pressureGradNormSq (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {k : ℕ} {c_d : EuclideanSpace ℝ (Fin d) → ℝ} (hc : MemLp c_d ⊤ (volume.restrict Ω))
    {c_min : ℝ} (hc_min : ∀ᵐ x ∂volume.restrict Ω, c_min ≤ c_d x)
    (u : DirichletScalarFE hmesh k) :
    c_min * FiniteElement.pressureGradNormSq hmesh k u.1 ≤ diffusionBilin hmesh k c_d hc u u := by
  rw [FiniteElement.pressureGradNormSq_def, FiniteElement.pressureGradInner_def,
    diffusionBilin_def, ← integral_const_mul]
  refine integral_mono_ae ((integrableOn_inner_grad u.1 u.1).const_mul c_min)
    (integrableOn_diffusionBilin hmesh hc u.1 u.1) ?_
  filter_upwards [hc_min] with x hx
  exact mul_le_mul_of_nonneg_right hx real_inner_self_nonneg

/-- Strict positivity of `diffusionBilin hmesh k c_d hc u u` for nonzero `u : DirichletScalarFE`
when `Ω` is preconnected, `boundaryMeshFacets Ω mesh` is nonempty, and `0 < c_min ≤ c_d` a.e.
on `Ω`. -/
theorem diffusionBilin_pos_of_ne_zero (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (hconn : IsPreconnected Ω)
    (hbdry : (FiniteElement.boundaryMeshFacets Ω mesh).Nonempty)
    {k : ℕ} {c_d : EuclideanSpace ℝ (Fin d) → ℝ} (hc : MemLp c_d ⊤ (volume.restrict Ω))
    {c_min : ℝ} (hc_pos : 0 < c_min) (hc_min : ∀ᵐ x ∂volume.restrict Ω, c_min ≤ c_d x)
    {u : DirichletScalarFE hmesh k} (hu : u ≠ 0) :
    0 < diffusionBilin hmesh k c_d hc u u := by
  have hle := diffusionBilin_ge_mul_pressureGradNormSq hmesh hc hc_min u
  have hgrad_pos : 0 < FiniteElement.pressureGradNormSq hmesh k u.1 := by
    refine lt_of_le_of_ne (FiniteElement.pressureGradNormSq_nonneg hmesh u.1) ?_
    intro hzero
    obtain ⟨c, hc_const⟩ :=
      (FiniteElement.pressureGradNormSq_eq_zero_iff_const hmesh hconn u.1).mp hzero.symm
    obtain ⟨b, hb⟩ := hbdry
    have hface_ne : (FiniteElement.simplexFace b.1 b.2).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hpos := FiniteElement.euclideanHausdorffMeasure_simplexFace_pos b.1 b.2
      rw [hempty, measure_empty] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨x₀, hx₀⟩ := hface_ne
    have hx₀_cl : x₀ ∈ closure Ω :=
      frontier_subset_closure ((FiniteElement.mem_boundaryMeshFacets_iff.mp hb).2 hx₀)
    have hc0 : c = 0 := by
      have h1 : u.1 x₀ = c := hc_const x₀ hx₀_cl
      have h2 : u.1 x₀ = 0 :=
        (FiniteElement.mem_zeroOnFacetsScalarSubmodule_iff.mp u.2) b hb x₀ hx₀
      exact h1.symm.trans h2
    apply hu
    refine Subtype.ext (FiniteElement.ConformingFE.ext_iff_eqOn_closure.mpr fun x hx ↦ ?_)
    rw [hc_const x hx, hc0]
    rfl
  exact lt_of_lt_of_le (mul_pos hc_pos hgrad_pos) hle

/-- **Discrete coercivity** of `diffusionBilin` on `DirichletScalarFE hmesh k`: there exists
`α > 0` such that `α * ‖w‖ ^ 2 ≤ diffusionBilin hmesh k c_d hc w w` for all `w`. -/
theorem exists_coercivity_diffusionBilin (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (hconn : IsPreconnected Ω)
    (hbdry : (FiniteElement.boundaryMeshFacets Ω mesh).Nonempty)
    {k : ℕ} {c_d : EuclideanSpace ℝ (Fin d) → ℝ} (hc : MemLp c_d ⊤ (volume.restrict Ω))
    {c_min : ℝ} (hc_pos : 0 < c_min) (hc_min : ∀ᵐ x ∂volume.restrict Ω, c_min ≤ c_d x) :
    ∃ α : ℝ, 0 < α ∧ ∀ w : DirichletScalarFE hmesh k,
      α * ‖w‖ ^ 2 ≤ diffusionBilin hmesh k c_d hc w w := by
  classical
  by_cases hnt : Nontrivial (DirichletScalarFE hmesh k)
  · let b := Module.finBasis ℝ (DirichletScalarFE hmesh k)
    let Qform : DirichletScalarFE hmesh k → ℝ := fun w ↦ diffusionBilin hmesh k c_d hc w w
    have hQ_eq : Qform = fun w ↦
        ∑ i, ∑ j, (b.repr w i * b.repr w j) *
          diffusionBilin hmesh k c_d hc (b j) (b i) := by
      ext w
      have hw : w = ∑ i, b.repr w i • b i := (b.sum_repr w).symm
      dsimp only [Qform]
      conv_lhs => rw [hw]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hcoord_cont : ∀ i, Continuous (fun w : DirichletScalarFE hmesh k ↦ b.repr w i) :=
      fun i ↦ (b.coord i).continuous_of_finiteDimensional
    have hQ_cont : Continuous Qform := by
      rw [hQ_eq]
      refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
      refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
      exact ((hcoord_cont i).mul (hcoord_cont j)).mul continuous_const
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : DirichletScalarFE hmesh k)
    have hsph_ne : (Metric.sphere (0 : DirichletScalarFE hmesh k) 1).Nonempty := by
      refine ⟨‖w₀‖⁻¹ • w₀, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀)]
    have hsph_cp : IsCompact (Metric.sphere (0 : DirichletScalarFE hmesh k) 1) :=
      isCompact_sphere 0 1
    obtain ⟨w_min, hw_mem, hw_le⟩ := hsph_cp.exists_isMinOn hsph_ne hQ_cont.continuousOn
    have hw_ne : w_min ≠ 0 := fun h0 ↦ by
      rw [h0, Metric.mem_sphere, dist_self] at hw_mem
      linarith
    have hα_pos : 0 < Qform w_min :=
      diffusionBilin_pos_of_ne_zero hmesh hconn hbdry hc hc_pos hc_min hw_ne
    refine ⟨Qform w_min, hα_pos, fun w ↦ ?_⟩
    by_cases hw0 : w = 0
    · subst hw0
      simp [Qform]
    · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let u : DirichletScalarFE hmesh k := ‖w‖⁻¹ • w
      have hu_mem : u ∈ Metric.sphere (0 : DirichletScalarFE hmesh k) 1 := by
        rw [mem_sphere_zero_iff_norm]
        simp only [u, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hnorm_pos.ne'
      have hu_ge : Qform w_min ≤ Qform u := hw_le hu_mem
      have hscale : Qform u = (‖w‖ ^ 2)⁻¹ * Qform w := by
        dsimp only [Qform, u]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      rw [hscale, le_inv_mul_iff₀ (sq_pos_of_pos hnorm_pos)] at hu_ge
      linarith [hu_ge]
  · refine ⟨1, one_pos, fun w ↦ ?_⟩
    rw [not_nontrivial_iff_subsingleton] at hnt
    have hw0 : w = 0 := Subsingleton.elim w 0
    subst hw0
    simp

/-- **Unique deterministic FEM solvability**: for any preconnected domain `Ω` with nonempty
boundary facets, uniformly positive bounded diffusivity `c_d`, and forcing `F ∈ L¹(Ω)`, there
exists a unique `u ∈ DirichletScalarFE hmesh k` solving the weak diffusion equation. -/
theorem existsUnique_detFEM_solution (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (hconn : IsPreconnected Ω)
    (hbdry : (FiniteElement.boundaryMeshFacets Ω mesh).Nonempty)
    (k : ℕ) {c_d : EuclideanSpace ℝ (Fin d) → ℝ} (hc : MemLp c_d ⊤ (volume.restrict Ω))
    {c_min : ℝ} (hc_pos : 0 < c_min) (hc_min : ∀ᵐ x ∂volume.restrict Ω, c_min ≤ c_d x)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : IntegrableOn F Ω volume) :
    ∃! u : DirichletScalarFE hmesh k, ∀ v : DirichletScalarFE hmesh k,
      diffusionBilin hmesh k c_d hc u v = sourceFunctional hmesh k F hF v :=
  FiniteElement.existsUnique_bilinear_eq_of_definite (diffusionBilin hmesh k c_d hc)
    (fun _ hv ↦ (diffusionBilin_pos_of_ne_zero hmesh hconn hbdry hc hc_pos hc_min hv).ne')
    (sourceFunctional hmesh k F hF)

/-- Deterministic Galerkin stiffness matrix `A(θ)` associated with `diffusionBilin` and a basis
`Φ : Fin N → DirichletScalarFE hmesh k`. -/
def detStiffnessMatrix (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (c_d : EuclideanSpace ℝ (Fin d) → ℝ) (hc : MemLp c_d ⊤ (volume.restrict Ω))
    {N : ℕ} (Φ : Fin N → DirichletScalarFE hmesh k) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.galerkinStiffness (diffusionBilin hmesh k c_d hc) Φ

/-- Definitional formula for `detStiffnessMatrix`. -/
theorem detStiffnessMatrix_def (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (c_d : EuclideanSpace ℝ (Fin d) → ℝ) (hc : MemLp c_d ⊤ (volume.restrict Ω))
    {N : ℕ} (Φ : Fin N → DirichletScalarFE hmesh k) :
    detStiffnessMatrix hmesh k c_d hc Φ =
      Matrix.galerkinStiffness (diffusionBilin hmesh k c_d hc) Φ :=
  rfl

/-- Entry formula `(A_{rs}) = diffusionBilin (Φ s) (Φ r)` for `detStiffnessMatrix`. -/
@[simp, grind =]
theorem detStiffnessMatrix_apply (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (c_d : EuclideanSpace ℝ (Fin d) → ℝ) (hc : MemLp c_d ⊤ (volume.restrict Ω))
    {N : ℕ} (Φ : Fin N → DirichletScalarFE hmesh k) (r s : Fin N) :
    detStiffnessMatrix hmesh k c_d hc Φ r s =
      diffusionBilin hmesh k c_d hc (Φ s) (Φ r) :=
  rfl

/-- Symmetry of the deterministic FEM stiffness matrix `detStiffnessMatrix`. -/
theorem isSymm_detStiffnessMatrix (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (c_d : EuclideanSpace ℝ (Fin d) → ℝ) (hc : MemLp c_d ⊤ (volume.restrict Ω))
    {N : ℕ} (Φ : Fin N → DirichletScalarFE hmesh k) :
    (detStiffnessMatrix hmesh k c_d hc Φ).IsSymm :=
  Matrix.isSymm_galerkinStiffness Φ (diffusionBilin_comm hmesh hc)

/-- Symmetric positive definiteness of `detStiffnessMatrix` for any linearly independent basis
`Φ : Fin N → DirichletScalarFE hmesh k`. -/
theorem posDef_detStiffnessMatrix (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (hconn : IsPreconnected Ω)
    (hbdry : (FiniteElement.boundaryMeshFacets Ω mesh).Nonempty)
    (k : ℕ) {c_d : EuclideanSpace ℝ (Fin d) → ℝ} (hc : MemLp c_d ⊤ (volume.restrict Ω))
    {c_min : ℝ} (hc_pos : 0 < c_min) (hc_min : ∀ᵐ x ∂volume.restrict Ω, c_min ≤ c_d x)
    {N : ℕ} {Φ : Fin N → DirichletScalarFE hmesh k} (hli : LinearIndependent ℝ Φ) :
    (detStiffnessMatrix hmesh k c_d hc Φ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_detStiffnessMatrix hmesh k c_d hc Φ)) fun c hc0 ↦ ?_
  rw [star_trivial, detStiffnessMatrix_def, Matrix.dotProduct_mulVec_galerkinStiffness]
  have hsum_ne : ∑ i : Fin N, c i • Φ i ≠ 0 :=
    fun hsum ↦ hc0 (funext fun i ↦ Fintype.linearIndependent_iff.mp hli c hsum i)
  exact diffusionBilin_pos_of_ne_zero hmesh hconn hbdry hc hc_pos hc_min hsum_ne

private lemma posDef_isUnit {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ}
    (hpd : M.PosDef) : IsUnit M := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun x y hxy ↦ ?_
  by_contra hne
  have hpos : 0 < dotProduct (x - y) (M *ᵥ (x - y)) := by
    simpa only [star_trivial] using hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [Matrix.mulVec_sub, hxy, sub_self, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Invertibility (`IsUnit`) of `detStiffnessMatrix` for any linearly independent basis `Φ`. -/
theorem isUnit_detStiffnessMatrix (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (hconn : IsPreconnected Ω)
    (hbdry : (FiniteElement.boundaryMeshFacets Ω mesh).Nonempty)
    (k : ℕ) {c_d : EuclideanSpace ℝ (Fin d) → ℝ} (hc : MemLp c_d ⊤ (volume.restrict Ω))
    {c_min : ℝ} (hc_pos : 0 < c_min) (hc_min : ∀ᵐ x ∂volume.restrict Ω, c_min ≤ c_d x)
    {N : ℕ} {Φ : Fin N → DirichletScalarFE hmesh k} (hli : LinearIndependent ℝ Φ) :
    IsUnit (detStiffnessMatrix hmesh k c_d hc Φ) :=
  posDef_isUnit (posDef_detStiffnessMatrix hmesh hconn hbdry k hc hc_pos hc_min hli)

/-- **Element-level assembly decomposition of `detStiffnessMatrix`**: the global stiffness
matrix equals the sum of element stiffness matrices over `T ∈ mesh`. -/
theorem detStiffnessMatrix_eq_sum_mesh (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (c_d : EuclideanSpace ℝ (Fin d) → ℝ) (hc : MemLp c_d ⊤ (volume.restrict Ω))
    {N : ℕ} (Φ : Fin N → DirichletScalarFE hmesh k) :
    detStiffnessMatrix hmesh k c_d hc Φ =
      ∑ T ∈ mesh, Matrix.of fun r s ↦
        ∫ x in T.closedInterior, c_d x * ⟪(Φ s).1.grad x, (Φ r).1.grad x⟫ := by
  ext r s
  rw [detStiffnessMatrix_apply, diffusionBilin_eq_sum_closedInterior hmesh hc (Φ s) (Φ r)]
  simp [Matrix.sum_apply]

/-! ### Concrete 2D Unit-Square Witness -/

section UnitSquareWitness

open FiniteElement.TaylorHood
open PaperLib.FiniteElement.TaylorHood

/-- Nonemptiness of the boundary mesh facets on the `2 × 2` uniform unit-square triangulation. -/
theorem unitSquare2_boundaryMeshFacets_nonempty :
    (FiniteElement.boundaryMeshFacets unitSquareOpen (uniformTriMesh 2 (by norm_num))).Nonempty :=
  by
  let hmesh := FiniteElement.isConformingMesh_uniformTriMesh 2 (by norm_num)
  have hmem : vec2 (1 / 2 : ℝ) 0 ∈ frontier unitSquareOpen := by
    change vec2 (1 / 2 : ℝ) 0 ∈ unitSquareBoundary
    rw [mem_unitSquareBoundary_iff]
    refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
      Or.inr (Or.inr (Or.inl ?_))⟩
    simp
  rw [hmesh.frontier_eq] at hmem
  rcases Set.mem_iUnion₂.mp hmem with ⟨T, hT, h⟩
  rcases Set.mem_iUnion₂.mp h with ⟨i, hsub, _⟩
  exact ⟨(T, i), FiniteElement.mem_boundaryMeshFacets_iff.mpr ⟨hT, hsub⟩⟩

/-- Central Courant hat function on `(0, 1)²` (`2 × 2` uniform mesh, degree `k ≥ 1`) as an
element of `DirichletScalarFE`. -/
def courantHatDirichletFE (k : ℕ) (hk : 1 ≤ k) :
    DirichletScalarFE (FiniteElement.isConformingMesh_uniformTriMesh 2 (by norm_num)) k :=
  ⟨FiniteElement.courantHatScalarFE k hk,
    FiniteElement.mem_zeroOnFacetsScalarSubmodule_iff.mpr fun _ hb _ hx ↦
      FiniteElement.courantHatScalarFE_eq_zero_on_frontier k hk
        ((FiniteElement.mem_boundaryMeshFacets_iff.mp hb).2 hx)⟩

/-- Pointwise evaluation of `courantHatDirichletFE` on `closure unitSquareOpen`. -/
theorem courantHatDirichletFE_apply_of_mem_closure (k : ℕ) (hk : 1 ≤ k) {x : Vec2}
    (hx : x ∈ closure unitSquareOpen) :
    (courantHatDirichletFE k hk).1 x = FiniteElement.courantHatUnitSquare2Fun x :=
  FiniteElement.courantHatScalarFE_apply_of_mem_closure k hk hx

/-- Center evaluation `(courantHatDirichletFE k hk).1 (1/2, 1/2) = 1`. -/
theorem courantHatDirichletFE_one_half (k : ℕ) (hk : 1 ≤ k) :
    (courantHatDirichletFE k hk).1 (vec2 (1 / 2) (1 / 2)) = 1 :=
  FiniteElement.courantHatScalarFE_one_half k hk

/-- `courantHatDirichletFE k hk` is nonzero (evaluates to `1` at `(1/2, 1/2)`). -/
theorem courantHatDirichletFE_ne_zero (k : ℕ) (hk : 1 ≤ k) :
    courantHatDirichletFE k hk ≠ 0 := by
  intro h0
  have hval := congrArg (fun u : DirichletScalarFE _ k ↦ u.1 (vec2 (1 / 2) (1 / 2))) h0
  simp only [courantHatDirichletFE, ZeroMemClass.coe_zero, FiniteElement.ConformingFE.coe_zero,
    Pi.zero_apply, FiniteElement.courantHatScalarFE_one_half] at hval
  exact one_ne_zero hval

/-- Quartic unit-square polynomial bubble `x ↦ x 0 * (1 - x 0) * x 1 * (1 - x 1)`. -/
def unitSquareBubbleFun (x : Vec2) : ℝ :=
  x 0 * (1 - x 0) * x 1 * (1 - x 1)

/-- Definitional formula for `unitSquareBubbleFun`. -/
theorem unitSquareBubbleFun_def (x : Vec2) :
    unitSquareBubbleFun x = x 0 * (1 - x 0) * x 1 * (1 - x 1) :=
  rfl

/-- Membership of `unitSquareBubbleFun` in the degree-4 conforming Lagrange finite element space on
`uniformTriMesh 2`. -/
theorem unitSquareBubble_mem_lagrange :
    unitSquareBubbleFun ∈
      FiniteElement.lagrangeSimplexSubmodule unitSquareOpen (uniformTriMesh 2 (by norm_num)) 4 := by
  have c0 : Continuous (fun x : Vec2 ↦ x 0) := PiLp.continuous_apply 2 _ (0 : Fin 2)
  have c1 : Continuous (fun x : Vec2 ↦ x 1) := PiLp.continuous_apply 2 _ (1 : Fin 2)
  have hcont : Continuous unitSquareBubbleFun :=
    ((c0.mul (continuous_const.sub c0)).mul c1).mul (continuous_const.sub c1)
  let P : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.X 0 * (1 - MvPolynomial.X 0) * MvPolynomial.X 1 * (1 - MvPolynomial.X 1)
  have hdeg_lin : ∀ i : Fin 2,
      (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 ∧
        (1 - MvPolynomial.X i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := fun i ↦
    ⟨(MvPolynomial.totalDegree_X i).le,
     (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (MvPolynomial.totalDegree_X i).le)⟩
  have hdegP : P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 4 := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    have h01 := (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (hdeg_lin 0).1 (hdeg_lin 0).2)
    have h2 := (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h01 (hdeg_lin 1).1)
    exact ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h2 (hdeg_lin 1).2)).trans
      (by norm_num)
  have hpoly : unitSquareBubbleFun ∈ Module.polyFunSubmodule Vec2 4 :=
    Module.mem_polyFunSubmodule_euclidean_iff.mpr
      ⟨P, hdegP, fun x ↦ by simp [P, unitSquareBubbleFun]⟩
  exact ⟨hcont.continuousOn, fun _ _ ↦ ⟨unitSquareBubbleFun, hpoly, fun _ _ ↦ rfl⟩⟩

/-- Quartic polynomial bubble in `DirichletScalarFE (isConformingMesh_uniformTriMesh 2) 4`. -/
def unitSquareBubbleDirichletFE :
    DirichletScalarFE (FiniteElement.isConformingMesh_uniformTriMesh 2 (by norm_num)) 4 :=
  ⟨FiniteElement.toConformingScalarFE _ ⟨unitSquareBubbleFun, unitSquareBubble_mem_lagrange⟩,
    FiniteElement.mem_zeroOnFacetsScalarSubmodule_iff.mpr fun _ hb _ hx ↦ by
      have hxfr : _ ∈ frontier unitSquareOpen :=
        (FiniteElement.mem_boundaryMeshFacets_iff.mp hb).2 hx
      rw [FiniteElement.toConformingScalarFE_apply_of_mem_closure _ _
        (frontier_subset_closure hxfr)]
      dsimp only
      rw [unitSquareBubbleFun_def]
      have hbd : _ ∈ unitSquareBoundary := hxfr
      rw [mem_unitSquareBoundary_iff] at hbd
      rcases hbd.2 with h | h | h | h <;> simp [h]⟩

/-- Pointwise evaluation of `unitSquareBubbleDirichletFE` on `closure unitSquareOpen`. -/
theorem unitSquareBubbleDirichletFE_apply_of_mem_closure {x : Vec2}
    (hx : x ∈ closure unitSquareOpen) :
    unitSquareBubbleDirichletFE.1 x = unitSquareBubbleFun x :=
  FiniteElement.toConformingScalarFE_apply_of_mem_closure _ _ hx

/-- Concrete non-degenerate 2D unit-square stochastic diffusion witness on `uniformTriMesh 2`
with degree `k = 1`, spatially varying lognormal diffusivity `c_d(x) = exp(g₀(x) + ∑ g_j(x) ξ_j)`,
and unit forcing `F = 1`: `DirichletScalarFE` is nontrivial, the diffusion quadratic form is
strictly positive on `courantHatDirichletFE 1 le_rfl`, and the deterministic FEM problem admits
a unique solution. -/
theorem unitSquareDiffusionWitness {L : ℕ} (g₀ : Vec2 → ℝ) (g : Fin L → Vec2 → ℝ)
    (hg₀ : ContinuousOn g₀ (closure unitSquareOpen))
    (hg : ∀ j : Fin L, ContinuousOn (g j) (closure unitSquareOpen))
    (ξ : Fin L → ℝ) :
    let hmesh := FiniteElement.isConformingMesh_uniformTriMesh 2 (by norm_num)
    let c_d : Vec2 → ℝ := fun x ↦ Real.exp (g₀ x + ∑ j : Fin L, g j x * ξ j)
    let F : Vec2 → ℝ := fun _ ↦ 1
    ∃ (hc : MemLp c_d ⊤ (volume.restrict unitSquareOpen))
      (hF : IntegrableOn F unitSquareOpen volume),
      0 < diffusionBilin hmesh 1 c_d hc
        (courantHatDirichletFE 1 le_rfl) (courantHatDirichletFE 1 le_rfl) ∧
      ∃! u : DirichletScalarFE hmesh 1, ∀ v : DirichletScalarFE hmesh 1,
        diffusionBilin hmesh 1 c_d hc u v = sourceFunctional hmesh 1 F hF v := by
  intro hmesh c_d F
  have hexp_cont : ContinuousOn (fun x : Vec2 ↦ g₀ x + ∑ j : Fin L, g j x * ξ j)
      (closure unitSquareOpen) :=
    hg₀.add (continuousOn_finsetSum Finset.univ fun j _ ↦ (hg j).mul continuousOn_const)
  have hc_cont : ContinuousOn c_d (closure unitSquareOpen) :=
    Real.continuous_exp.comp_continuousOn hexp_cont
  have hc : MemLp c_d ⊤ (volume.restrict unitSquareOpen) :=
    TauCeti.memLp_top_of_continuousOn_closure (Ω := ⟨unitSquareOpen, hmesh.isOpen⟩) volume
      hmesh.isBounded hc_cont
  have hF : IntegrableOn F unitSquareOpen volume :=
    (integrableOn_const (by rw [volume_unitSquareOpen]; exact ENNReal.one_ne_top))
  obtain ⟨M, hM⟩ := hmesh.isCompact_closure.exists_bound_of_continuousOn hexp_cont
  have hc_min_le : ∀ x ∈ closure unitSquareOpen, Real.exp (-M) ≤ c_d x := fun x hx ↦ by
    apply Real.exp_le_exp.mpr
    have habs : |g₀ x + ∑ j : Fin L, g j x * ξ j| ≤ M := by
      simpa [Real.norm_eq_abs] using hM x hx
    exact (abs_le.mp habs).1
  have hc_ae : ∀ᵐ x ∂volume.restrict unitSquareOpen, Real.exp (-M) ≤ c_d x :=
    (ae_restrict_iff' hmesh.isOpen.measurableSet).mpr
      (.of_forall fun x hx ↦ hc_min_le x (subset_closure hx))
  refine ⟨hc, hF, ?_, ?_⟩
  · exact diffusionBilin_pos_of_ne_zero hmesh FiniteElement.isPreconnected_unitSquareOpen
      unitSquare2_boundaryMeshFacets_nonempty hc (Real.exp_pos (-M)) hc_ae
      (courantHatDirichletFE_ne_zero 1 le_rfl)
  · exact existsUnique_detFEM_solution hmesh FiniteElement.isPreconnected_unitSquareOpen
      unitSquare2_boundaryMeshFacets_nonempty 1 hc (Real.exp_pos (-M)) hc_ae hF

end UnitSquareWitness

end DeterministicFEM

end Papers.arxiv_2209_07882
