module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viviana Giunzioni, John E. Ortiz G., Adrien
   Merlini, Simon B. Adrian, Francesco P. Andriulli, "On a Calder\'on preconditioner for the
   symmetric formulation of the electroencephalography forward problem without barycentric
   refinements", arXiv:2211.01967 (v1), https://arxiv.org/abs/2211.01967, DOI:
   https://doi.org/10.1016/j.jcp.2023.112374. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalBernstein
public import PaperLib.NumericalAnalysis.BoundaryElement.BoundarySobolev
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Poisson
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple

/-!
# Continuous Stabilized Laplace–Beltrami and Rank-One Stabilized Hilbert Operators

This module formalizes the continuous rank-one stabilized operators of Sections 4.1–4.2 of
Giunzioni, Ortiz G., Merlini, Adrian, and Andriulli, *On a Calderón preconditioner for the
symmetric formulation of the electroencephalography forward problem without barycentric
refinements* (`arXiv:2211.01967v1`):

1. **Stabilized Laplace–Beltrami bilinear form (Section 4.1, Eqs. 589–600)**:
   $(v, \hat{\Delta}_\Gamma w)_{L^2(\Gamma)} := (\nabla_\Gamma w, \nabla_\Gamma v)_{L^2(\Gamma)}
   + (1, w)_{L^2(\Gamma)} (1, v)_{L^2(\Gamma)}$ on `SobolevH1 I M`, constructed via
   `BoundaryElement.stabilizedForm SobolevH1.dirichletForm sobolevIntegralCLM 1`.
2. **Coercivity, Lax–Milgram invertibility, and zero-mean Poisson consistency**: coercivity via
   the Poincaré–Wirtinger inequality on closed connected Riemannian manifolds, the induced Hilbert
   isomorphism `stabilizedLaplaceBeltramiEquiv : SobolevH1 I M ≃L[ℝ] SobolevH1 I M`, unique weak
   solvability for arbitrary $g \in L^2(M)$, consistency with the unstabilized weak
   Laplace–Beltrami equation whenever $\int_M g\,\mathrm{d}V = 0$, and instantiation on the
   round unit two-sphere $S^2(0, 1) \subset \mathbb{R}^3$.
3. **General Hilbert-space rank-one stabilized operators and Galerkin stiffness `PosDef`
   (Sections 4.1–4.2, Eqs. 589–600 & 659–670)**: unified treatment of $\hat{\Delta}_{\Gamma_i}$
   and the stabilized hypersingular operator $\hat{\mathcal{N}}_{ii}$ via
   `BoundaryElement.stabilizedForm`, establishing full-space coercivity, Lax–Milgram equivalence,
   automatic zero-mean Galerkin solvability, and symmetric positive definiteness (`Matrix.PosDef`)
   of the finite-dimensional Galerkin stiffness matrix.
4. **Spherical modal bridge (`SphericalBernstein`)**: specialization of
   `MvPolynomial.HasWeakSphereLaplaceBeltrami` and
   `MvPolynomial.weakSphereLaplaceBeltramiLinearMap` on $L^2(S^2)$ (`n = 3`), connecting the
   degree-$d$ eigenvalues `-d * (d + 1)` to `d * (d + 1)` (positive on `d ≥ 1`, zero on
   constants), `d * (d + 1) + 1` for the shifted $H^1(S^2)$ form, and `(4 * π) ^ 2` for the
   stabilized form on `1_{S²}`.

## Main declarations

* `stabilizedLaplaceBeltramiForm`, `stabilizedLaplaceBeltramiForm_symm`,
  `isCoercive_stabilizedLaplaceBeltramiForm`, `stabilizedLaplaceBeltramiEquiv`,
  `stabilizedLaplaceBeltramiSolve`, `existsUnique_stabilizedLaplaceBeltrami_eq`,
  `stabilizedLaplaceBeltrami_solves_weakPoisson_of_integral_eq_zero`,
  `existsUnique_stabilizedLaplaceBeltrami_unitSphere3D`: stabilized Laplace–Beltrami bilinear
  form, coercivity, Lax–Milgram equivalence, unique solvability, zero-mean Poisson consistency,
  and unit two-sphere instantiation.
* `isCoercive_stabilizedBilinearForm`, `stabilizedBilinearEquiv`,
  `galerkinStabilized_mean_zero_and_solves`, `posDef_galerkinStiffness_stabilizedBilinearForm`,
  `isUnit_galerkinStiffness_stabilizedBilinearForm`: general rank-one stabilized Hilbert-space
  operator theory covering $\hat{\Delta}_{\Gamma_i}$ and $\hat{\mathcal{N}}_{ii}$.
* `weakSphereLaplaceForm`, `weakStabilizedSphereLaplaceForm`, `shiftedSphereH1Form`,
  `weakSphereLaplaceBeltramiLinearMap_fin_three_of_mem`,
  `neg_weakSphereLaplaceBeltramiLinearMap_fin_three_of_mem`,
  `weakStabilizedSphereLaplaceForm_self_of_mem_sphericalHarmonic`,
  `shiftedSphereH1Form_self_of_mem_sphericalHarmonic`,
  `weakStabilizedSphereLaplaceForm_one_self`: concrete spherical modal bridge on $S^2$.

## Source correspondence

* Section 4.1 (`\label{sec:POC}`, lines 588–600): `stabilizedLaplaceBeltramiForm`,
  `stabilizedLaplaceBeltramiForm_symm`, `isCoercive_stabilizedLaplaceBeltramiForm`,
  `stabilizedLaplaceBeltramiEquiv`, `stabilizedLaplaceBeltramiSolve`,
  `existsUnique_stabilizedLaplaceBeltrami_eq`,
  `stabilizedLaplaceBeltrami_solves_weakPoisson_of_integral_eq_zero`,
  `existsUnique_stabilizedLaplaceBeltrami_unitSphere3D`.
* Sections 4.1–4.2 (Eqs. 589–600 & 659–670): `isCoercive_stabilizedBilinearForm`,
  `stabilizedBilinearEquiv`, `galerkinStabilized_mean_zero_and_solves`,
  `posDef_galerkinStiffness_stabilizedBilinearForm`,
  `isUnit_galerkinStiffness_stabilizedBilinearForm`.
* Section 4.1 modal analysis (`sec:POC`): `weakSphereLaplaceForm`,
  `weakStabilizedSphereLaplaceForm`, `shiftedSphereH1Form`,
  `weakSphereLaplaceBeltramiLinearMap_fin_three_of_mem`,
  `weakStabilizedSphereLaplaceForm_self_of_mem_sphericalHarmonic`,
  `shiftedSphereH1Form_self_of_mem_sphericalHarmonic`,
  `weakStabilizedSphereLaplaceForm_one_self`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_01967

open Bundle Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Manifold RealInnerProductSpace
open TauCeti.Manifold

/-! ### Section 4.1: Continuous Stabilized Laplace–Beltrami Operator on Closed Manifolds -/

section StabilizedLaplaceBeltrami

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private def sobolevIntegralCLM : StrongDual ℝ (SobolevH1 I M) :=
  (innerSL ℝ (SobolevH1.toLp (SobolevH1.ofSmooth (1 : C^∞⟮I, M; ℝ⟯)))).comp SobolevH1.toLp

private theorem sobolevIntegralCLM_apply (w : SobolevH1 I M) :
    sobolevIntegralCLM w = ∫ x, SobolevH1.toLp w x ∂TauCeti.riemannianVolume I M := by
  rw [sobolevIntegralCLM, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm,
    SobolevH1.inner_toLp_ofSmooth_right]
  simp

private theorem integral_toLp_ofSmooth_one_eq_volume :
    ∫ x, SobolevH1.toLp (SobolevH1.ofSmooth (1 : C^∞⟮I, M; ℝ⟯)) x ∂TauCeti.riemannianVolume I M =
      (TauCeti.riemannianVolume I M).real univ := by
  rw [integral_congr_ae (SobolevH1.toLp_ofSmooth_ae_eq 1)]
  simp

/-- Continuous stabilized Laplace–Beltrami bilinear form
$(v, \hat{\Delta}_\Gamma w)_{L^2} := (\nabla_\Gamma w, \nabla_\Gamma v)_{L^2} +
(1, w)_{L^2} (1, v)_{L^2}$ on `SobolevH1 I M`, instantiated from
`BoundaryElement.stabilizedForm`. -/
def stabilizedLaplaceBeltramiForm :
    SobolevH1 I M →L[ℝ] SobolevH1 I M →L[ℝ] ℝ :=
  BoundaryElement.stabilizedForm SobolevH1.dirichletForm sobolevIntegralCLM 1

/-- Explicit integral formula for `stabilizedLaplaceBeltramiForm`. -/
theorem stabilizedLaplaceBeltramiForm_def (w v : SobolevH1 I M) :
    stabilizedLaplaceBeltramiForm w v =
      SobolevH1.dirichletForm w v +
        (∫ x, SobolevH1.toLp w x ∂TauCeti.riemannianVolume I M) *
          (∫ x, SobolevH1.toLp v x ∂TauCeti.riemannianVolume I M) := by
  rw [stabilizedLaplaceBeltramiForm, BoundaryElement.stabilizedForm_apply, one_mul,
    sobolevIntegralCLM_apply, sobolevIntegralCLM_apply]

@[simp, grind =]
theorem stabilizedLaplaceBeltramiForm_apply (w v : SobolevH1 I M) :
    stabilizedLaplaceBeltramiForm w v =
      SobolevH1.dirichletForm w v +
        (∫ x, SobolevH1.toLp w x ∂TauCeti.riemannianVolume I M) *
          (∫ x, SobolevH1.toLp v x ∂TauCeti.riemannianVolume I M) :=
  stabilizedLaplaceBeltramiForm_def w v

theorem stabilizedLaplaceBeltramiForm_ofSmooth (u v : C^∞⟮I, M; ℝ⟯) :
    stabilizedLaplaceBeltramiForm (SobolevH1.ofSmooth u) (SobolevH1.ofSmooth v) =
      (∫ x, ⟪mgradient I u x, mgradient I v x⟫_ℝ ∂TauCeti.riemannianVolume I M) +
        (∫ x, u x ∂TauCeti.riemannianVolume I M) * (∫ x, v x ∂TauCeti.riemannianVolume I M) := by
  rw [stabilizedLaplaceBeltramiForm_apply, SobolevH1.dirichletForm_ofSmooth,
    integral_congr_ae (SobolevH1.toLp_ofSmooth_ae_eq u),
    integral_congr_ae (SobolevH1.toLp_ofSmooth_ae_eq v)]

/-- The stabilized Laplace–Beltrami bilinear form is symmetric. -/
theorem stabilizedLaplaceBeltramiForm_symm (w v : SobolevH1 I M) :
    stabilizedLaplaceBeltramiForm w v = stabilizedLaplaceBeltramiForm v w := by
  rw [stabilizedLaplaceBeltramiForm_apply, stabilizedLaplaceBeltramiForm_apply,
    SobolevH1.dirichletForm_comm, mul_comm]

/-- The stabilized Laplace–Beltrami bilinear form is nonnegative on the diagonal. -/
theorem stabilizedLaplaceBeltramiForm_self_nonneg (w : SobolevH1 I M) :
    0 ≤ stabilizedLaplaceBeltramiForm w w := by
  rw [stabilizedLaplaceBeltramiForm_apply]
  exact add_nonneg (SobolevH1.dirichletForm_self_nonneg w) (mul_self_nonneg _)

/-- Any weak solution $w \in H^1(M)$ of the stabilized equation $\hat{\Delta}_\Gamma w = g$ for a
zero-mean right-hand side $\int_M g\,\mathrm{d}V = 0$ has zero integral and satisfies the
unstabilized weak Laplace–Beltrami equation $D(w, v) = \int_M g v\,\mathrm{d}V$. -/
theorem dirichletForm_eq_of_stabilizedLaplaceBeltramiForm_eq
    {g : Lp ℝ 2 (TauCeti.riemannianVolume I M)}
    (hg : ∫ x, g x ∂TauCeti.riemannianVolume I M = 0) {w : SobolevH1 I M}
    (hw : ∀ v : SobolevH1 I M,
      stabilizedLaplaceBeltramiForm w v =
        ∫ x, g x * SobolevH1.toLp v x ∂TauCeti.riemannianVolume I M) :
    (∫ x, SobolevH1.toLp w x ∂TauCeti.riemannianVolume I M = 0) ∧
      ∀ v : SobolevH1 I M,
        SobolevH1.dirichletForm w v =
          ∫ x, g x * SobolevH1.toLp v x ∂TauCeti.riemannianVolume I M := by
  have hw0 : ∫ x, SobolevH1.toLp w x ∂TauCeti.riemannianVolume I M = 0 := by
    have h1 := hw (SobolevH1.ofSmooth 1)
    rw [stabilizedLaplaceBeltramiForm_apply, SobolevH1.dirichletForm_ofSmooth_one, zero_add,
      integral_toLp_ofSmooth_one_eq_volume,
      integral_congr_ae ((SobolevH1.toLp_ofSmooth_ae_eq 1).mono fun x hx ↦
        congrArg (g x * ·) hx)] at h1
    simp only [ContMDiffMap.coe_one, Pi.one_apply, mul_one, hg] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · have hμ : TauCeti.riemannianVolume I M = 0 := by
        rw [← Measure.measure_univ_eq_zero]
        exact (measureReal_eq_zero_iff (measure_ne_top _ univ)).mp h
      refine integral_eq_zero_of_ae ?_
      rw [Filter.EventuallyEq, ae_eq_bot.mpr hμ]
      exact Filter.eventually_bot
  refine ⟨hw0, fun v ↦ ?_⟩
  have hv := hw v
  rw [stabilizedLaplaceBeltramiForm_apply, hw0, zero_mul, add_zero] at hv
  exact hv

section ClosedConnected

variable [I.Boundaryless] [PreconnectedSpace M]

/-- On a closed connected Riemannian manifold, `stabilizedLaplaceBeltramiForm` is coercive on
`SobolevH1 I M`. -/
theorem isCoercive_stabilizedLaplaceBeltramiForm :
    IsCoercive (stabilizedLaplaceBeltramiForm (I := I) (M := M)) := by
  obtain ⟨C, hC0, hC⟩ := SobolevH1.exists_norm_toLp_sq_le (I := I) (M := M)
  set V : ℝ := (TauCeti.riemannianVolume I M).real univ
  have hV : 0 ≤ V⁻¹ := inv_nonneg.mpr measureReal_nonneg
  refine ⟨(C + 1 + V⁻¹)⁻¹, by positivity, fun w ↦ ?_⟩
  have hD := SobolevH1.dirichletForm_self_nonneg w
  have hw := hC w
  have hnorm := SobolevH1.norm_sq_eq_dirichletForm_add w
  rw [stabilizedLaplaceBeltramiForm_apply, mul_assoc, ← sq, ← sq, inv_mul_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (∫ x, SobolevH1.toLp w x ∂TauCeti.riemannianVolume I M)]

/-- Continuous linear Hilbert-space equivalence `SobolevH1 I M ≃L[ℝ] SobolevH1 I M` induced by the
coercive bilinear form `stabilizedLaplaceBeltramiForm` via Lax–Milgram. -/
def stabilizedLaplaceBeltramiEquiv : SobolevH1 I M ≃L[ℝ] SobolevH1 I M :=
  (isCoercive_stabilizedLaplaceBeltramiForm (I := I) (M := M)).continuousLinearEquivOfBilin

theorem stabilizedLaplaceBeltramiEquiv_def :
    stabilizedLaplaceBeltramiEquiv (I := I) (M := M) =
      (isCoercive_stabilizedLaplaceBeltramiForm (I := I) (M := M)).continuousLinearEquivOfBilin :=
  by rfl

@[simp, grind =]
theorem inner_stabilizedLaplaceBeltramiEquiv_left (w v : SobolevH1 I M) :
    ⟪stabilizedLaplaceBeltramiEquiv w, v⟫_ℝ = stabilizedLaplaceBeltramiForm w v := by
  rw [stabilizedLaplaceBeltramiEquiv_def, IsCoercive.continuousLinearEquivOfBilin_apply]

theorem stabilizedLaplaceBeltramiForm_equiv_symm (F v : SobolevH1 I M) :
    stabilizedLaplaceBeltramiForm (stabilizedLaplaceBeltramiEquiv.symm F) v = ⟪F, v⟫_ℝ := by
  rw [← inner_stabilizedLaplaceBeltramiEquiv_left, ContinuousLinearEquiv.apply_symm_apply]

/-- Continuous linear solution operator $g \mapsto \hat{\Delta}_\Gamma^{-1} g$ mapping any
$g \in L^2(M)$ to the unique weak solution $w \in H^1(M)$ of $\hat{\Delta}_\Gamma w = g$. -/
def stabilizedLaplaceBeltramiSolve :
    Lp ℝ 2 (TauCeti.riemannianVolume I M) →L[ℝ] SobolevH1 I M :=
  (isCoercive_stabilizedLaplaceBeltramiForm (I := I) (M := M)).solutionOfFunctional.comp
    ((ContinuousLinearMap.compL ℝ (SobolevH1 I M) (Lp ℝ 2 (TauCeti.riemannianVolume I M)) ℝ).flip
      SobolevH1.toLp ∘L (innerSL ℝ))

theorem stabilizedLaplaceBeltramiSolve_apply_eq (g : Lp ℝ 2 (TauCeti.riemannianVolume I M)) :
    stabilizedLaplaceBeltramiSolve g =
      (isCoercive_stabilizedLaplaceBeltramiForm (I := I) (M := M)).solutionOfFunctional
        ((innerSL ℝ g).comp SobolevH1.toLp) := by rfl

theorem stabilizedLaplaceBeltramiForm_solve (g : Lp ℝ 2 (TauCeti.riemannianVolume I M))
    (v : SobolevH1 I M) :
    stabilizedLaplaceBeltramiForm (stabilizedLaplaceBeltramiSolve g) v =
      ∫ x, g x * SobolevH1.toLp v x ∂TauCeti.riemannianVolume I M := by
  rw [stabilizedLaplaceBeltramiSolve_apply_eq, IsCoercive.apply_solutionOfFunctional_eq]
  simp [L2.inner_def, mul_comm]

/-- Uniqueness characterization of `stabilizedLaplaceBeltramiSolve g`. -/
theorem eq_stabilizedLaplaceBeltramiSolve {g : Lp ℝ 2 (TauCeti.riemannianVolume I M)}
    {w : SobolevH1 I M}
    (hw : ∀ v : SobolevH1 I M,
      stabilizedLaplaceBeltramiForm w v =
        ∫ x, g x * SobolevH1.toLp v x ∂TauCeti.riemannianVolume I M) :
    w = stabilizedLaplaceBeltramiSolve g := by
  rw [stabilizedLaplaceBeltramiSolve_apply_eq]
  refine (isCoercive_stabilizedLaplaceBeltramiForm (I := I) (M := M)).eq_solutionOfFunctional
    fun v ↦ ?_
  rw [hw v]
  simp [L2.inner_def, mul_comm]

/-- **Unique weak solvability of $\hat{\Delta}_\Gamma w = g$.** On a closed connected Riemannian
manifold, for every $g \in L^2(M)$ there exists a unique $w \in H^1(M)$ satisfying
$\hat{b}(w, v) = \int_M g v\,\mathrm{d}V$ for all $v \in H^1(M)$. -/
theorem existsUnique_stabilizedLaplaceBeltrami_eq (g : Lp ℝ 2 (TauCeti.riemannianVolume I M)) :
    ∃! w : SobolevH1 I M, ∀ v : SobolevH1 I M,
      stabilizedLaplaceBeltramiForm w v =
        ∫ x, g x * SobolevH1.toLp v x ∂TauCeti.riemannianVolume I M :=
  ⟨stabilizedLaplaceBeltramiSolve g, stabilizedLaplaceBeltramiForm_solve g,
    fun _ hw ↦ eq_stabilizedLaplaceBeltramiSolve hw⟩

/-- **Consistency of the stabilized operator with the weak Laplace–Beltrami equation.** On a
closed connected Riemannian manifold, when $g \in L^2(M)$ satisfies the compatibility condition
$\int_M g\,\mathrm{d}V = 0$, the unique weak solution `w = stabilizedLaplaceBeltramiSolve g` of
$\hat{\Delta}_\Gamma w = g$ has zero integral ($\int_M w\,\mathrm{d}V = 0$) and solves the
unstabilized weak Laplace–Beltrami equation $D(w, v) = \int_M g v\,\mathrm{d}V$ for every
$v \in H^1(M)$. -/
theorem stabilizedLaplaceBeltrami_solves_weakPoisson_of_integral_eq_zero
    {g : Lp ℝ 2 (TauCeti.riemannianVolume I M)}
    (hg : ∫ x, g x ∂TauCeti.riemannianVolume I M = 0) :
    (∫ x, SobolevH1.toLp (stabilizedLaplaceBeltramiSolve g) x ∂TauCeti.riemannianVolume I M = 0) ∧
      ∀ v : SobolevH1 I M,
        SobolevH1.dirichletForm (stabilizedLaplaceBeltramiSolve g) v =
          ∫ x, g x * SobolevH1.toLp v x ∂TauCeti.riemannianVolume I M :=
  dirichletForm_eq_of_stabilizedLaplaceBeltramiForm_eq hg (stabilizedLaplaceBeltramiForm_solve g)

end ClosedConnected

end StabilizedLaplaceBeltrami

local instance instFactFinrankEuclideanThree :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

local instance instPreconnectedSpaceUnitSphere3D :
    PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact Subtype.preconnectedSpace (isPreconnected_sphere hrank 0 1)

/-- Concrete closed-surface instantiation: on the round unit two-sphere
$S^2 = S(0, 1) \subset \mathbb{R}^3$, every $g \in L^2(S^2)$ admits a unique weak solution
$w \in H^1(S^2)$ of the stabilized Laplace–Beltrami equation $\hat{\Delta}_{S^2} w = g$, and when
$\int_{S^2} g\,\mathrm{d}S = 0$ that unique solution has zero mean and solves the unstabilized
weak Laplace–Beltrami equation $\Delta_{S^2} w = g$. -/
theorem existsUnique_stabilizedLaplaceBeltrami_unitSphere3D
    (g : Lp ℝ 2 (TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    (∃! w : SobolevH1 (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ∀ v : SobolevH1 (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        stabilizedLaplaceBeltramiForm w v =
          ∫ x, g x * SobolevH1.toLp v x
            ∂TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
    (∫ x, g x ∂TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 0 →
      (∫ x, SobolevH1.toLp (stabilizedLaplaceBeltramiSolve g) x
          ∂TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 0) ∧
      ∀ v : SobolevH1 (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        SobolevH1.dirichletForm (stabilizedLaplaceBeltramiSolve g) v =
          ∫ x, g x * SobolevH1.toLp v x
            ∂TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  ⟨existsUnique_stabilizedLaplaceBeltrami_eq g,
    fun hg ↦ stabilizedLaplaceBeltrami_solves_weakPoisson_of_integral_eq_zero hg⟩

/-! ### Sections 4.1–4.2: General Hilbert-Space Rank-One Stabilized Operators -/

section HilbertStabilizedOperators

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- **Full-space coercivity of rank-one stabilized bilinear forms (Sections 4.1–4.2,
Eqs. 589–600 & 659–670).** Both the stabilized Laplace–Beltrami form $\hat{\Delta}_{\Gamma_i}$
and the stabilized hypersingular form $\hat{\mathcal{N}}_{ii}$ arise as
$B_{\mu,\alpha}(u, v) = B(u, v) + \alpha\,\mu(u)\,\mu(v)$ for a symmetric continuous bilinear form
$B$ annihilating a reference constant $e_0$ with $\mu(e_0) \ne 0$ and coercive on $\ker \mu$; for
every $\alpha > 0$, `BoundaryElement.stabilizedForm B μ α` is coercive on all of $\mathcal{H}$. -/
theorem isCoercive_stabilizedBilinearForm
    {B : 𝓗 →L[ℝ] 𝓗 →L[ℝ] ℝ} {μ : 𝓗 →L[ℝ] ℝ} {e₀ : 𝓗} {α α₀ : ℝ}
    (hSymm : ∀ u v : 𝓗, B u v = B v u)
    (hBe₀ : ∀ v : 𝓗, B e₀ v = 0)
    (he₀ : μ e₀ ≠ 0)
    (hα : 0 < α) (hα₀ : 0 < α₀)
    (hcoer : ∀ u₀ : 𝓗, μ u₀ = 0 → α₀ * ‖u₀‖ ^ 2 ≤ B u₀ u₀) :
    IsCoercive (BoundaryElement.stabilizedForm B μ α) :=
  BoundaryElement.isCoercive_stabilizedForm hSymm hBe₀ he₀ hα hα₀ hcoer

/-- Continuous linear Hilbert-space equivalence `𝓗 ≃L[ℝ] 𝓗` induced via Lax–Milgram by the
rank-one stabilized bilinear form `BoundaryElement.stabilizedForm B μ α`. -/
def stabilizedBilinearEquiv [CompleteSpace 𝓗]
    {B : 𝓗 →L[ℝ] 𝓗 →L[ℝ] ℝ} {μ : 𝓗 →L[ℝ] ℝ} {e₀ : 𝓗} {α α₀ : ℝ}
    (hSymm : ∀ u v : 𝓗, B u v = B v u)
    (hBe₀ : ∀ v : 𝓗, B e₀ v = 0)
    (he₀ : μ e₀ ≠ 0)
    (hα : 0 < α) (hα₀ : 0 < α₀)
    (hcoer : ∀ u₀ : 𝓗, μ u₀ = 0 → α₀ * ‖u₀‖ ^ 2 ≤ B u₀ u₀) :
    𝓗 ≃L[ℝ] 𝓗 :=
  (isCoercive_stabilizedBilinearForm hSymm hBe₀ he₀ hα hα₀ hcoer).continuousLinearEquivOfBilin

/-- **Zero-mean Galerkin solvability and unstabilized consistency (Sections 4.1–4.2,
Eqs. 664–670).** On any closed subspace $V \subseteq \mathcal{H}$ containing $e_0$, whenever the
right-hand side $\ell \in \mathcal{H}^*$ satisfies the solvability condition $\ell(e_0) = 0$, the
Galerkin solution $u_V$ of the stabilized variational problem automatically has zero mean
$\mu(u_V) = 0$ and solves the unstabilized variational problem $B(u_V, v) = \ell(v)$ for all
$v \in V$. -/
theorem galerkinStabilized_mean_zero_and_solves
    {B : 𝓗 →L[ℝ] 𝓗 →L[ℝ] ℝ} {μ : 𝓗 →L[ℝ] ℝ} {e₀ : 𝓗} {α α₀ : ℝ}
    (hSymm : ∀ u v : 𝓗, B u v = B v u)
    (hBe₀ : ∀ v : 𝓗, B e₀ v = 0)
    (he₀ : μ e₀ ≠ 0)
    (hα : 0 < α) (hα₀ : 0 < α₀)
    (hcoer : ∀ u₀ : 𝓗, μ u₀ = 0 → α₀ * ‖u₀‖ ^ 2 ≤ B u₀ u₀)
    (V : Submodule ℝ 𝓗) [CompleteSpace V] (he₀V : e₀ ∈ V)
    {ℓ : StrongDual ℝ 𝓗} (hℓe₀ : ℓ e₀ = 0) :
    let hS := isCoercive_stabilizedBilinearForm hSymm hBe₀ he₀ hα hα₀ hcoer
    μ (hS.galerkinSolution V ℓ) = 0 ∧
      ∀ v ∈ V, B (hS.galerkinSolution V ℓ) v = ℓ v := by
  intro hS
  have hBe₀R : ∀ v ∈ V, B v e₀ = 0 := fun v _ ↦ (hSymm v e₀).trans (hBe₀ v)
  exact ⟨BoundaryElement.mean_galerkinSolution_stabilizedForm_eq_zero hS V he₀V hBe₀R
      he₀ hα.ne' hℓe₀,
    fun v hv ↦ BoundaryElement.apply_galerkinSolution_stabilizedForm_eq hS V he₀V hBe₀R
      he₀ hα.ne' hℓe₀ hv⟩

/-- **Symmetric positive definiteness of the stabilized Galerkin stiffness matrix
(Sections 4.1–4.2, Eqs. 604 & 673).** For any finite linearly independent basis `Φ : ι → 𝓗`, the
Galerkin stiffness matrix
`Matrix.galerkinStiffness (BoundaryElement.toBilinearLinearMap`
`(BoundaryElement.stabilizedForm B μ α)) Φ`
is symmetric positive definite (`Matrix.PosDef`). -/
theorem posDef_galerkinStiffness_stabilizedBilinearForm
    {ι : Type*} [Finite ι]
    {B : 𝓗 →L[ℝ] 𝓗 →L[ℝ] ℝ} {μ : 𝓗 →L[ℝ] ℝ} {e₀ : 𝓗} {α α₀ : ℝ}
    (hSymm : ∀ u v : 𝓗, B u v = B v u)
    (hBe₀ : ∀ v : 𝓗, B e₀ v = 0)
    (he₀ : μ e₀ ≠ 0)
    (hα : 0 < α) (hα₀ : 0 < α₀)
    (hcoer : ∀ u₀ : 𝓗, μ u₀ = 0 → α₀ * ‖u₀‖ ^ 2 ≤ B u₀ u₀)
    {Φ : ι → 𝓗} (hli : LinearIndependent ℝ Φ) :
    (Matrix.galerkinStiffness
      (BoundaryElement.toBilinearLinearMap (BoundaryElement.stabilizedForm B μ α)) Φ).PosDef :=
  BoundaryElement.posDef_galerkinStiffness_stabilizedForm hli hSymm
    (isCoercive_stabilizedBilinearForm hSymm hBe₀ he₀ hα hα₀ hcoer)

/-- Nonsingularity (`IsUnit`) of the Galerkin stiffness matrix of
`BoundaryElement.stabilizedForm B μ α` for any finite linearly independent basis `Φ : ι → 𝓗`. -/
theorem isUnit_galerkinStiffness_stabilizedBilinearForm
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : 𝓗 →L[ℝ] 𝓗 →L[ℝ] ℝ} {μ : 𝓗 →L[ℝ] ℝ} {e₀ : 𝓗} {α α₀ : ℝ}
    (hSymm : ∀ u v : 𝓗, B u v = B v u)
    (hBe₀ : ∀ v : 𝓗, B e₀ v = 0)
    (he₀ : μ e₀ ≠ 0)
    (hα : 0 < α) (hα₀ : 0 < α₀)
    (hcoer : ∀ u₀ : 𝓗, μ u₀ = 0 → α₀ * ‖u₀‖ ^ 2 ≤ B u₀ u₀)
    {Φ : ι → 𝓗} (hli : LinearIndependent ℝ Φ) :
    IsUnit (Matrix.galerkinStiffness
      (BoundaryElement.toBilinearLinearMap (BoundaryElement.stabilizedForm B μ α)) Φ) :=
  BoundaryElement.isUnit_galerkinStiffness_stabilizedForm hli
    (isCoercive_stabilizedBilinearForm hSymm hBe₀ he₀ hα hα₀ hcoer)

end HilbertStabilizedOperators

/-! ### Section 4: Concrete Spherical Modal Bridge on $S^2$ (`SphericalBernstein`) -/

section SphericalModalBridge

/-- Surface area of the unit two-sphere $S^2 \subset \mathbb{R}^3$: `sphereSurfaceArea 3 = 4 * π`.
-/
theorem sphereSurfaceArea_fin_three : MvPolynomial.sphereSurfaceArea 3 = 4 * Real.pi := by
  rw [MvPolynomial.sphereSurfaceArea_def]
  have hG : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * √Real.pi := by
    rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hP : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by ring, Real.rpow_add Real.pi_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hs : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, hG, hP]
  field_simp [hs]
  ring

/-- Definitional identification between
`MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3)` and
`MvPolynomial.sphericalHarmonicLpSubmoduleP 3 2`. -/
theorem sphericalHarmonicToSphereLpSubmodule_fin_three_eq (d : ℕ) :
    MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) d =
      MvPolynomial.sphericalHarmonicLpSubmoduleP 3 2 d :=
  rfl

/-- Specialization of `MvPolynomial.sphereLaplaceEig` to $S^2 \subset \mathbb{R}^3$:
`-(d * (d + 1))`. -/
theorem sphereLaplaceEig_fin_three (d : ℕ) :
    MvPolynomial.sphereLaplaceEig 3 d = -((d : ℝ) * ((d : ℝ) + 1)) := by
  rw [MvPolynomial.sphereLaplaceEig_def]
  simp only [Nat.cast_ofNat]
  ring

/-- Every degree-$d$ spherical harmonic in $L^2(S^2)$ belongs to every spherical Sobolev
submodule `MvPolynomial.sphereSobolevSubmodule 3 2 (by decide) r`. -/
theorem mem_sphereSobolevSubmodule_of_mem_sphericalHarmonic {d r : ℕ}
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hf : f ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) d) :
    f ∈ MvPolynomial.sphereSobolevSubmodule 3 2 (by decide) r :=
  ⟨_, MvPolynomial.HasWeakSphereLaplaceBeltrami.of_mem_sphericalHarmonicLpSubmoduleP
    (by decide) r hf⟩

/-- Every degree-$d$ spherical harmonic $f \in L^2(S^2)$ satisfies
`HasWeakSphereLaplaceBeltrami 3 2 (by decide) 1 f (-(d * (d + 1)) • f)`. -/
theorem hasWeakSphereLaplaceBeltrami_fin_three_of_mem {d : ℕ}
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hf : f ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) d) :
    MvPolynomial.HasWeakSphereLaplaceBeltrami 3 2 (by decide) 1 f
      (-((d : ℝ) * ((d : ℝ) + 1)) • f) := by
  have h := MvPolynomial.HasWeakSphereLaplaceBeltrami.of_mem_sphericalHarmonicLpSubmoduleP
    (n := 3) (p := 2) (by decide) 1 hf
  convert h using 2
  simp only [pow_one, Nat.cast_ofNat]
  ring

/-- Exact modal eigenvalue `-d * (d + 1)` of
`weakSphereLaplaceBeltramiLinearMap 3 2 (by decide) 1` on degree-$d$ spherical harmonics. -/
theorem weakSphereLaplaceBeltramiLinearMap_fin_three_of_mem {d : ℕ}
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hf : f ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) d) :
    MvPolynomial.weakSphereLaplaceBeltramiLinearMap 3 2 (by decide) 1
        ⟨f, mem_sphereSobolevSubmodule_of_mem_sphericalHarmonic hf⟩ =
      -((d : ℝ) * ((d : ℝ) + 1)) • f :=
  MvPolynomial.weakSphereLaplaceBeltramiLinearMap_eq_of_hasWeak
    (hasWeakSphereLaplaceBeltrami_fin_three_of_mem hf)

/-- Exact modal eigenvalue `d * (d + 1)` of `-weakSphereLaplaceBeltramiLinearMap` on degree-$d$
spherical harmonics. -/
theorem neg_weakSphereLaplaceBeltramiLinearMap_fin_three_of_mem {d : ℕ}
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hf : f ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) d) :
    (-MvPolynomial.weakSphereLaplaceBeltramiLinearMap 3 2 (by decide) 1)
        ⟨f, mem_sphereSobolevSubmodule_of_mem_sphericalHarmonic hf⟩ =
      ((d : ℝ) * ((d : ℝ) + 1)) • f := by
  simp [weakSphereLaplaceBeltramiLinearMap_fin_three_of_mem hf]

/-- Strict positivity of the negated spherical Laplace–Beltrami eigenvalue `d * (d + 1)` for
every harmonic degree `d ≥ 1`. -/
theorem sphereNegLaplaceEig_pos {d : ℕ} (hd : 1 ≤ d) : 0 < (d : ℝ) * ((d : ℝ) + 1) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

/-- On the constant subspace `MvPolynomial.sphereConstLpSubmodule 3 2` ($d = 0$),
`-weakSphereLaplaceBeltramiLinearMap 3 2 (by decide) 1` vanishes identically. -/
theorem neg_weakSphereLaplaceBeltramiLinearMap_const_eq_zero
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hf : f ∈ MvPolynomial.sphereConstLpSubmodule 3 2) :
    (-MvPolynomial.weakSphereLaplaceBeltramiLinearMap 3 2 (by decide) 1)
        ⟨f, mem_sphereSobolevSubmodule_of_mem_sphericalHarmonic hf⟩ = 0 := by
  rw [neg_weakSphereLaplaceBeltramiLinearMap_fin_three_of_mem hf]
  simp

/-- Weak spherical Laplace–Beltrami bilinear form
$\langle -\widetilde{\Delta}_{S^2} w, v \rangle_{L^2(S^2)}$ on
`MvPolynomial.sphereSobolevSubmodule 3 2 (by decide) 1`. -/
def weakSphereLaplaceForm
    (w v : MvPolynomial.sphereSobolevSubmodule 3 2 (by decide) 1) : ℝ :=
  ⟪(-MvPolynomial.weakSphereLaplaceBeltramiLinearMap 3 2 (by decide) 1) w, v.1⟫_ℝ

theorem weakSphereLaplaceForm_def
    (w v : MvPolynomial.sphereSobolevSubmodule 3 2 (by decide) 1) :
    weakSphereLaplaceForm w v =
      ⟪(-MvPolynomial.weakSphereLaplaceBeltramiLinearMap 3 2 (by decide) 1) w, v.1⟫_ℝ := by
  rw [weakSphereLaplaceForm]

@[simp, grind =]
theorem weakSphereLaplaceForm_apply
    (w v : MvPolynomial.sphereSobolevSubmodule 3 2 (by decide) 1) :
    weakSphereLaplaceForm w v =
      ⟪(-MvPolynomial.weakSphereLaplaceBeltramiLinearMap 3 2 (by decide) 1) w, v.1⟫_ℝ := by
  rw [weakSphereLaplaceForm]

/-- Stabilized weak spherical Laplace–Beltrami bilinear form
$\langle -\widetilde{\Delta}_{S^2} w, v \rangle_{L^2(S^2)} + (\int_{S^2} w)(\int_{S^2} v)$ on
`MvPolynomial.sphereSobolevSubmodule 3 2 (by decide) 1`. -/
def weakStabilizedSphereLaplaceForm
    (w v : MvPolynomial.sphereSobolevSubmodule 3 2 (by decide) 1) : ℝ :=
  weakSphereLaplaceForm w v +
    (∫ x, w.1 x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) *
      (∫ x, v.1 x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)

theorem weakStabilizedSphereLaplaceForm_def
    (w v : MvPolynomial.sphereSobolevSubmodule 3 2 (by decide) 1) :
    weakStabilizedSphereLaplaceForm w v =
      weakSphereLaplaceForm w v +
        (∫ x, w.1 x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) *
          (∫ x, v.1 x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) := by
  rw [weakStabilizedSphereLaplaceForm]

@[simp, grind =]
theorem weakStabilizedSphereLaplaceForm_apply
    (w v : MvPolynomial.sphereSobolevSubmodule 3 2 (by decide) 1) :
    weakStabilizedSphereLaplaceForm w v =
      weakSphereLaplaceForm w v +
        (∫ x, w.1 x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) *
          (∫ x, v.1 x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) := by
  rw [weakStabilizedSphereLaplaceForm]

/-- Shifted $H^1(S^2)$ weak bilinear form
$\langle -\widetilde{\Delta}_{S^2} w, v \rangle_{L^2(S^2)} + \langle w, v \rangle_{L^2(S^2)}$
on `MvPolynomial.sphereSobolevSubmodule 3 2 (by decide) 1`. -/
def shiftedSphereH1Form
    (w v : MvPolynomial.sphereSobolevSubmodule 3 2 (by decide) 1) : ℝ :=
  weakSphereLaplaceForm w v + ⟪w.1, v.1⟫_ℝ

theorem shiftedSphereH1Form_def
    (w v : MvPolynomial.sphereSobolevSubmodule 3 2 (by decide) 1) :
    shiftedSphereH1Form w v = weakSphereLaplaceForm w v + ⟪w.1, v.1⟫_ℝ := by
  rw [shiftedSphereH1Form]

@[simp, grind =]
theorem shiftedSphereH1Form_apply
    (w v : MvPolynomial.sphereSobolevSubmodule 3 2 (by decide) 1) :
    shiftedSphereH1Form w v = weakSphereLaplaceForm w v + ⟪w.1, v.1⟫_ℝ := by
  rw [shiftedSphereH1Form]

/-- Every spherical harmonic of degree `d ≥ 1` on $S^2$ has zero surface integral. -/
theorem integral_sphereHarmonic_eq_zero_of_one_le {d : ℕ} (hd : 1 ≤ d)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hf : f ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) d) :
    ∫ x, f x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 0 := by
  let oneC : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) :=
    MvPolynomial.sphereEval (1 : MvPolynomial (Fin 3) ℝ)
  let oneLp : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    ContinuousMap.toLp 2 _ ℝ oneC
  have hone : oneLp ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) 0 :=
    MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mpr
      ⟨oneC, MvPolynomial.sphereEval_one_mem_sphericalHarmonicSubmodule_zero, rfl⟩
  have horth : ⟪oneLp, f⟫_ℝ = 0 :=
    MvPolynomial.orthogonalFamily_sphericalHarmonicToSphereLpSubmodule (σ := Fin 3)
      (by omega : 0 ≠ d) ⟨oneLp, hone⟩ ⟨f, hf⟩
  have hinner : ⟪oneLp, f⟫_ℝ =
      ∫ x, f x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    have hae := ContinuousMap.coeFn_toLp (p := 2)
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (𝕜 := ℝ) oneC
    filter_upwards [hae] with x hx
    change f x * oneLp x = f x
    rw [show oneLp x = 1 by simpa [oneLp, oneC] using hx, mul_one]
  exact hinner.symm.trans horth

/-- On any spherical harmonic of degree `d ≥ 1`, `weakStabilizedSphereLaplaceForm f f` equals
`d * (d + 1) * ⟪f, f⟫_ℝ` (the integral stabilization term vanishes). -/
theorem weakStabilizedSphereLaplaceForm_self_of_mem_sphericalHarmonic {d : ℕ} (hd : 1 ≤ d)
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hf : f ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) d) :
    weakStabilizedSphereLaplaceForm
        ⟨f, mem_sphereSobolevSubmodule_of_mem_sphericalHarmonic hf⟩
        ⟨f, mem_sphereSobolevSubmodule_of_mem_sphericalHarmonic hf⟩ =
      ((d : ℝ) * ((d : ℝ) + 1)) * ⟪f, f⟫_ℝ := by
  rw [weakStabilizedSphereLaplaceForm_apply, weakSphereLaplaceForm_apply,
    neg_weakSphereLaplaceBeltramiLinearMap_fin_three_of_mem hf, inner_smul_left, conj_trivial,
    integral_sphereHarmonic_eq_zero_of_one_le hd hf, mul_zero, add_zero]

/-- On any spherical harmonic of degree `d : ℕ`, `shiftedSphereH1Form f f` equals
`(d * (d + 1) + 1) * ⟪f, f⟫_ℝ`. -/
theorem shiftedSphereH1Form_self_of_mem_sphericalHarmonic {d : ℕ}
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hf : f ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) d) :
    shiftedSphereH1Form
        ⟨f, mem_sphereSobolevSubmodule_of_mem_sphericalHarmonic hf⟩
        ⟨f, mem_sphereSobolevSubmodule_of_mem_sphericalHarmonic hf⟩ =
      ((d : ℝ) * ((d : ℝ) + 1) + 1) * ⟪f, f⟫_ℝ := by
  rw [shiftedSphereH1Form_apply, weakSphereLaplaceForm_apply,
    neg_weakSphereLaplaceBeltramiLinearMap_fin_three_of_mem hf, inner_smul_left, conj_trivial]
  ring

/-- On the constant mode `1_{S²}` (`d = 0`), the unstabilized weak Laplace–Beltrami term vanishes
while `weakStabilizedSphereLaplaceForm` equals `(4 * π) ^ 2 = (sphereSurfaceArea 3) ^ 2`. -/
theorem weakStabilizedSphereLaplaceForm_one_self :
    let oneLp : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
      ContinuousMap.toLp 2 _ ℝ (MvPolynomial.sphereEval (1 : MvPolynomial (Fin 3) ℝ))
    have hone : oneLp ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) 0 :=
      MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mpr
        ⟨MvPolynomial.sphereEval 1,
          MvPolynomial.sphereEval_one_mem_sphericalHarmonicSubmodule_zero, rfl⟩
    weakStabilizedSphereLaplaceForm
        ⟨oneLp, mem_sphereSobolevSubmodule_of_mem_sphericalHarmonic hone⟩
        ⟨oneLp, mem_sphereSobolevSubmodule_of_mem_sphericalHarmonic hone⟩ =
      (4 * Real.pi) ^ 2 := by
  intro oneLp hone
  rw [weakStabilizedSphereLaplaceForm_apply, weakSphereLaplaceForm_apply,
    neg_weakSphereLaplaceBeltramiLinearMap_const_eq_zero hone, inner_zero_left, zero_add]
  have hint : ∫ x, oneLp x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      4 * Real.pi := by
    have hae := ContinuousMap.coeFn_toLp (p := 2)
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (𝕜 := ℝ)
      (MvPolynomial.sphereEval (1 : MvPolynomial (Fin 3) ℝ))
    rw [integral_congr_ae hae]
    simp only [map_one, ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one,
      MvPolynomial.toSphere_volume_real_univ (by decide : 1 ≤ 3), sphereSurfaceArea_fin_three]
  rw [hint, sq]

/-- Degree-1 modal non-vacuity witness: on `firstCoordHarmonic 3`, the stabilized spherical form
equals `2 * ‖f₁‖ ^ 2 > 0` and the shifted $H^1$ form equals `3 * ‖f₁‖ ^ 2`. -/
theorem weakStabilizedSphereLaplaceForm_firstCoordHarmonic :
    let f₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
      ContinuousMap.toLp 2 _ ℝ (MvPolynomial.firstCoordHarmonic 3 (by decide))
    have hf₁ : f₁ ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) 1 :=
      MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mpr
        ⟨MvPolynomial.firstCoordHarmonic 3 (by decide),
          MvPolynomial.firstCoordHarmonic_mem_sphericalHarmonicSubmodule (by decide), rfl⟩
    0 < weakStabilizedSphereLaplaceForm
        ⟨f₁, mem_sphereSobolevSubmodule_of_mem_sphericalHarmonic hf₁⟩
        ⟨f₁, mem_sphereSobolevSubmodule_of_mem_sphericalHarmonic hf₁⟩ ∧
      shiftedSphereH1Form
        ⟨f₁, mem_sphereSobolevSubmodule_of_mem_sphericalHarmonic hf₁⟩
        ⟨f₁, mem_sphereSobolevSubmodule_of_mem_sphericalHarmonic hf₁⟩ = 3 * ‖f₁‖ ^ 2 := by
  intro f₁ hf₁
  have hne : f₁ ≠ 0 := by
    intro h0
    apply MvPolynomial.firstCoordHarmonic_ne_zero (n := 3) (by decide)
    exact ContinuousMap.toLp_injective (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      (h0.trans (map_zero (ContinuousMap.toLp 2
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ℝ)).symm)
  have h1 :=
    weakStabilizedSphereLaplaceForm_self_of_mem_sphericalHarmonic (d := 1) (by decide) hf₁
  have h2 := shiftedSphereH1Form_self_of_mem_sphericalHarmonic (d := 1) hf₁
  rw [real_inner_self_eq_norm_sq] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hne))
  · rw [h2]
    norm_num

end SphericalModalBridge

end Papers.arxiv_2211_01967

end
