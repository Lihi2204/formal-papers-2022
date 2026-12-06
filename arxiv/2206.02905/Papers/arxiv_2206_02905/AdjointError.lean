module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb Chaudhry, Zachary Stevens,
   "Adjoint-based Adaptive Multi-Level Monte Carlo for Differential Equations",
   arXiv:2206.02905, https://arxiv.org/abs/2206.02905. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02905.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Adjoint-Based Error Representations for Standard QoIs (`arXiv:2206.02905`)

This module formalizes the stationary PDE and time-dependent ODE adjoint-based error
representations for standard Quantities of Interest (QoIs), together with Galerkin orthogonality,
spatial and temporal error decompositions, affine/linearized adjoint coincidence, and concrete
non-degenerate witnesses and sharpness counterexamples, verified under standard Lean axioms.

## Main declarations

- Stationary PDEs (Theorem 3.1):
  `Papers.arxiv_2206_02905.formalAdjoint_comp`,
  `Papers.arxiv_2206_02905.isStationaryVariationalSolution_of_formalAdjoint`,
  `Papers.arxiv_2206_02905.isStationaryAdjointVariationalSolution_of_formalAdjoint`,
  `Papers.arxiv_2206_02905.isStationaryAdjointVariationalSolution_of_comp_formalAdjoint`,
  `Papers.arxiv_2206_02905.stationary_standard_error_representation`,
  `Papers.arxiv_2206_02905.stationary_standard_error_representation_sub`,
  `Papers.arxiv_2206_02905.continuousGalerkin_stationary_orthogonality`,
  `Papers.arxiv_2206_02905.continuousGalerkin_stationary_error_representation`,
  `Papers.arxiv_2206_02905.stationary_spatial_error_decomposition_ae`,
  `Papers.arxiv_2206_02905.stationary_spatial_error_decomposition`,
  `Papers.arxiv_2206_02905.exists_stationary_error_witness`.
- Time-dependent ODEs (Theorem 3.2):
  `Papers.arxiv_2206_02905.secantAveragedJacobian_apply_sub`,
  `Papers.arxiv_2206_02905.secantAveragedJacobian_apply_sub_of_contDiff`,
  `Papers.arxiv_2206_02905.isODEWeakSolutionOn_of_isODEStrongSolutionOn`,
  `Papers.arxiv_2206_02905.intervalIntegrable_inner_of_isODEStrongSolutionOn`,
  `Papers.arxiv_2206_02905.ode_standard_error_representation_general`,
  `Papers.arxiv_2206_02905.ode_standard_error_representation`,
  `Papers.arxiv_2206_02905.ode_standard_error_initial_mismatch_counterexample`,
  `Papers.arxiv_2206_02905.ode_temporal_error_decomposition_of_integrable`,
  `Papers.arxiv_2206_02905.ode_temporal_error_decomposition`,
  `Papers.arxiv_2206_02905.secantAveragedJacobian_affine`,
  `Papers.arxiv_2206_02905.isODEAdjointSolutionOn_affine_iff`,
  `Papers.arxiv_2206_02905.continuousGalerkinP1_orthogonality`,
  `Papers.arxiv_2206_02905.continuousGalerkinP1_intervalError_eq_sub`,
  `Papers.arxiv_2206_02905.ode_standard_error_witness`.

## Source correspondence

- `main.tex` (`arXiv:2206.02905`), Section 3.1 (`main.tex:214-235`):
  formal adjoint composition, strong-to-variational bridges.
- `main.tex:249-274`: stationary standard QoI error
  representation and spatial partition decomposition.
- `main.tex:279-311`: ODE standard QoI
  error representation via secant-averaged Jacobian FTC, temporal decomposition, and linearized
  adjoint coincidence for affine/linear ODEs.
- `main.tex:540-564`: Galerkin orthogonality for stationary cG and cG(1) linear ODE methods.

## Formalization notes

See `Papers/arxiv_2206_02905/README.md` (`## Formalization Notes`) for documented statement
discrepancies and machine-checked counterexamples.
-/

public section

namespace Papers.arxiv_2206_02905

open MeasureTheory Finset Set TopologicalSpace Function
open scoped RealInnerProductSpace

/-! ### 1. Stationary PDE Adjoint Bridge, Theorem 3.1, and Spatial Decomposition -/

section StationaryPDE

/-- Composition of formal adjoints for factored differential operators `D = D₂Star ∘ D₁`. -/
theorem formalAdjoint_comp {W G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D₁ D₂ : W → G} {D₁Star D₂Star : G → H} {j : W → H}
    (hD₁ : IsFormalAdjointOperator D₁ D₁Star (id : G → G) j)
    (hD₂ : IsFormalAdjointOperator D₂ D₂Star (id : G → G) j) :
    IsFormalAdjointOperator (D₂Star ∘ D₁) (D₁Star ∘ D₂) j j := by
  simp only [isFormalAdjointOperator_iff, id_eq, Function.comp_apply] at hD₁ hD₂ ⊢
  intro z v
  calc
    ⟪j z, D₂Star (D₁ v)⟫ = ⟪D₂Star (D₁ v), j z⟫ := real_inner_comm _ _
    _ = ⟪D₁ v, D₂ z⟫ := (hD₂ (D₁ v) z).symm
    _ = ⟪D₂ z, D₁ v⟫ := real_inner_comm _ _
    _ = ⟪D₁Star (D₂ z), j v⟫ := hD₁ (D₂ z) v

/-- Strong-to-variational primal bridge: `D₂Star (D₁ u) = f` implies
`IsStationaryVariationalSolution D₁ D₂ j f u`. -/
theorem isStationaryVariationalSolution_of_formalAdjoint {W G H : Type*}
    [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D₁ D₂ : W →ₗ[ℝ] G} {D₂Star : G → H} {j : W →ₗ[ℝ] H} {f : H} {u : W}
    (hD₂ : IsFormalAdjointOperator D₂ D₂Star (id : G → G) j)
    (hu : D₂Star (D₁ u) = f) :
    IsStationaryVariationalSolution D₁ D₂ j f u := by
  simp only [isFormalAdjointOperator_iff, id_eq] at hD₂
  rw [isStationaryVariationalSolution_iff]
  intro v
  calc
    ⟪D₁ u, D₂ v⟫ = ⟪D₂Star (D₁ u), j v⟫ := hD₂ (D₁ u) v
    _ = ⟪f, j v⟫ := by rw [hu]

/-- Strong-to-variational adjoint bridge: `D₁Star (D₂ φ) + ψ = 0` implies
`IsStationaryAdjointVariationalSolution D₁ D₂ j ψ φ`. -/
theorem isStationaryAdjointVariationalSolution_of_formalAdjoint {W G H : Type*}
    [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D₁ D₂ : W →ₗ[ℝ] G} {D₁Star : G → H} {j : W →ₗ[ℝ] H} {ψ : H} {φ : W}
    (hD₁ : IsFormalAdjointOperator D₁ D₁Star (id : G → G) j)
    (hφ : D₁Star (D₂ φ) + ψ = 0) :
    IsStationaryAdjointVariationalSolution D₁ D₂ j ψ φ := by
  simp only [isFormalAdjointOperator_iff, id_eq] at hD₁
  rw [isStationaryAdjointVariationalSolution_iff]
  intro w
  calc
    ⟪D₁ w, D₂ φ⟫ + ⟪j w, ψ⟫ = ⟪D₂ φ, D₁ w⟫ + ⟪ψ, j w⟫ := by
      rw [real_inner_comm (D₁ w) (D₂ φ), real_inner_comm (j w) ψ]
    _ = ⟪D₁Star (D₂ φ), j w⟫ + ⟪ψ, j w⟫ := by rw [hD₁ (D₂ φ) w]
    _ = ⟪D₁Star (D₂ φ) + ψ, j w⟫ := (inner_add_left _ _ _).symm
    _ = 0 := by rw [hφ, inner_zero_left]

/-- Strong-to-variational adjoint bridge via the factored operator `D = D₂Star ∘ D₁`: if
`DStar` is formally adjoint to `D₂Star ∘ D₁` and `DStar φ + ψ = 0`, then `φ` solves
`IsStationaryAdjointVariationalSolution D₁ D₂ j ψ φ`. -/
theorem isStationaryAdjointVariationalSolution_of_comp_formalAdjoint {W G H : Type*}
    [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D₁ D₂ : W →ₗ[ℝ] G} {D₂Star : G → H} {DStar : W → H} {j : W →ₗ[ℝ] H}
    {ψ : H} {φ : W}
    (hD₂ : IsFormalAdjointOperator D₂ D₂Star (id : G → G) j)
    (hAdj : IsFormalAdjointOperator (D₂Star ∘ D₁) DStar j j)
    (hφ : DStar φ + ψ = 0) :
    IsStationaryAdjointVariationalSolution D₁ D₂ j ψ φ := by
  simp only [isFormalAdjointOperator_iff, id_eq, Function.comp_apply] at hD₂ hAdj
  rw [isStationaryAdjointVariationalSolution_iff]
  intro w
  calc
    ⟪D₁ w, D₂ φ⟫ + ⟪j w, ψ⟫ = ⟪D₂Star (D₁ w), j φ⟫ + ⟪ψ, j w⟫ := by
      rw [hD₂ (D₁ w) φ, real_inner_comm (j w) ψ]
    _ = ⟪j φ, D₂Star (D₁ w)⟫ + ⟪ψ, j w⟫ := by
      rw [real_inner_comm (D₂Star (D₁ w)) (j φ)]
    _ = ⟪DStar φ, j w⟫ + ⟪ψ, j w⟫ := by rw [hAdj φ w]
    _ = ⟪DStar φ + ψ, j w⟫ := (inner_add_left _ _ _).symm
    _ = 0 := by rw [hφ, inner_zero_left]

/-- **Theorem 3.1 (Stationary PDE Standard QoI Error Representation)**:
Given a variational solution `u` to `⟪D₁ u, D₂ v⟫ = ⟪f, j v⟫`, any approximation `U ∈ W` with
`e = u - U`, and an adjoint solution `φ` to `⟪D₁ w, D₂ φ⟫ + ⟪j w, ψ⟫ = 0`, the QoI error equals
`⟪D₁ U, D₂ φ⟫ - ⟪f, j φ⟫`. -/
theorem stationary_standard_error_representation {W G H : Type*} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D₁ D₂ : W →ₗ[ℝ] G} {j : W →ₗ[ℝ] H} {f ψ : H} {u φ : W}
    (hu : IsStationaryVariationalSolution D₁ D₂ j f u)
    (hφ : IsStationaryAdjointVariationalSolution D₁ D₂ j ψ φ) (U : W) :
    stationaryStandardQoI j ψ (u - U) = ⟪D₁ U, D₂ φ⟫ - ⟪f, j φ⟫ := by
  rw [isStationaryVariationalSolution_iff] at hu
  rw [isStationaryAdjointVariationalSolution_iff] at hφ
  rw [stationaryStandardQoI_apply]
  have hAdj := hφ (u - U)
  have hLin : ⟪D₁ (u - U), D₂ φ⟫ = ⟪D₁ u, D₂ φ⟫ - ⟪D₁ U, D₂ φ⟫ := by
    rw [D₁.map_sub, inner_sub_left]
  have hPrimal : ⟪D₁ u, D₂ φ⟫ = ⟪f, j φ⟫ := hu φ
  linarith

/-- Equivalent difference form `Q_S(u) - Q_S(U) = ⟪D₁ U, D₂ φ⟫ - ⟪f, j φ⟫` of Theorem 3.1. -/
theorem stationary_standard_error_representation_sub {W G H : Type*}
    [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D₁ D₂ : W →ₗ[ℝ] G} {j : W →ₗ[ℝ] H} {f ψ : H} {u φ : W}
    (hu : IsStationaryVariationalSolution D₁ D₂ j f u)
    (hφ : IsStationaryAdjointVariationalSolution D₁ D₂ j ψ φ) (U : W) :
    stationaryStandardQoI j ψ u - stationaryStandardQoI j ψ U = ⟪D₁ U, D₂ φ⟫ - ⟪f, j φ⟫ := by
  rw [← stationary_standard_error_representation hu hφ U]
  simp [stationaryStandardQoI_apply, map_sub, inner_sub_left]

/-- Galerkin orthogonality for a Continuous Galerkin stationary solution `U ∈ V_h`. -/
theorem continuousGalerkin_stationary_orthogonality {W G H : Type*}
    [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Vh : Submodule ℝ W} {D₁ D₂ : W →ₗ[ℝ] G} {j : W →ₗ[ℝ] H} {f : H} {U φh : W}
    (hU : IsContinuousGalerkinStationarySolution Vh D₁ D₂ j f U) (hφh : φh ∈ Vh) :
    ⟪D₁ U, D₂ φh⟫ - ⟪f, j φh⟫ = 0 := by
  rw [isContinuousGalerkinStationarySolution_iff] at hU
  exact sub_eq_zero.mpr (hU.2 φh hφh)

/-- Dual Weighted Residual form of Theorem 3.1 for a Continuous Galerkin solution `U ∈ V_h`. -/
theorem continuousGalerkin_stationary_error_representation {W G H : Type*}
    [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Vh : Submodule ℝ W} {D₁ D₂ : W →ₗ[ℝ] G} {j : W →ₗ[ℝ] H} {f ψ : H} {u U φ φh : W}
    (hu : IsStationaryVariationalSolution D₁ D₂ j f u)
    (hU : IsContinuousGalerkinStationarySolution Vh D₁ D₂ j f U)
    (hφ : IsStationaryAdjointVariationalSolution D₁ D₂ j ψ φ) (hφh : φh ∈ Vh) :
    stationaryStandardQoI j ψ (u - U) = ⟪D₁ U, D₂ (φ - φh)⟫ - ⟪f, j (φ - φh)⟫ := by
  rw [stationary_standard_error_representation hu hφ U]
  have hOrtho := continuousGalerkin_stationary_orthogonality hU hφh
  rw [D₂.map_sub, j.map_sub, inner_sub_right, inner_sub_right]
  linarith

/-- Spatial partition error decomposition over an almost-everywhere disjoint, null-measurable
finite cover `𝒯` of `Ω`: `Q_S(u - U) = ∑ τ ∈ 𝒯, e_τ`. -/
theorem stationary_spatial_error_decomposition_ae {W G H X F E ι : Type*}
    [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D₁ D₂ : W →ₗ[ℝ] G} {j : W →ₗ[ℝ] H} {f ψ : H} {u φ : W}
    {μ : Measure X} {Ω : Set X} {𝒯 : Finset ι} {cell : ι → Set X}
    {d₁U d₂φ : X → F} {fFun φFun : X → E}
    (hu : IsStationaryVariationalSolution D₁ D₂ j f u)
    (hφ : IsStationaryAdjointVariationalSolution D₁ D₂ j ψ φ)
    (U : W)
    (hΩ : Ω = ⋃ τ ∈ 𝒯, cell τ)
    (hm : ∀ τ ∈ 𝒯, NullMeasurableSet (cell τ) μ)
    (hd : Set.Pairwise (↑𝒯) (AEDisjoint μ on cell))
    (hint₁ : IntegrableOn (fun x ↦ ⟪d₁U x, d₂φ x⟫) Ω μ)
    (hint₂ : IntegrableOn (fun x ↦ ⟪fFun x, φFun x⟫) Ω μ)
    (hinner₁ : ⟪D₁ U, D₂ φ⟫ = ∫ x in Ω, ⟪d₁U x, d₂φ x⟫ ∂μ)
    (hinner₂ : ⟪f, j φ⟫ = ∫ x in Ω, ⟪fFun x, φFun x⟫ ∂μ) :
    stationaryStandardQoI j ψ (u - U) =
      ∑ τ ∈ 𝒯, stationaryElementErrorContribution μ d₁U d₂φ fFun φFun (cell τ) := by
  rw [stationary_standard_error_representation hu hφ U, hinner₁, hinner₂,
    ← integral_sub hint₁ hint₂, hΩ]
  have hint :
      IntegrableOn (fun x ↦ ⟪d₁U x, d₂φ x⟫ - ⟪fFun x, φFun x⟫) (⋃ τ ∈ 𝒯, cell τ) μ :=
    hΩ ▸ hint₁.sub hint₂
  simpa only [stationaryElementErrorContribution_apply] using
    TauCeti.MeasureTheory.integral_biUnion_finset₀ 𝒯 hd hm hint

/-- Spatial partition error decomposition over a measurable pairwise disjoint finite partition
`𝒯` of `Ω`. -/
theorem stationary_spatial_error_decomposition {W G H X F E ι : Type*}
    [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D₁ D₂ : W →ₗ[ℝ] G} {j : W →ₗ[ℝ] H} {f ψ : H} {u φ : W}
    {μ : Measure X} {Ω : Set X} {𝒯 : Finset ι} {cell : ι → Set X}
    {d₁U d₂φ : X → F} {fFun φFun : X → E}
    (hu : IsStationaryVariationalSolution D₁ D₂ j f u)
    (hφ : IsStationaryAdjointVariationalSolution D₁ D₂ j ψ φ)
    (U : W)
    (hΩ : Ω = ⋃ τ ∈ 𝒯, cell τ)
    (hm : ∀ τ ∈ 𝒯, MeasurableSet (cell τ))
    (hd : Set.Pairwise (↑𝒯) (Disjoint on cell))
    (hint₁ : IntegrableOn (fun x ↦ ⟪d₁U x, d₂φ x⟫) Ω μ)
    (hint₂ : IntegrableOn (fun x ↦ ⟪fFun x, φFun x⟫) Ω μ)
    (hinner₁ : ⟪D₁ U, D₂ φ⟫ = ∫ x in Ω, ⟪d₁U x, d₂φ x⟫ ∂μ)
    (hinner₂ : ⟪f, j φ⟫ = ∫ x in Ω, ⟪fFun x, φFun x⟫ ∂μ) :
    stationaryStandardQoI j ψ (u - U) =
      ∑ τ ∈ 𝒯, stationaryElementErrorContribution μ d₁U d₂φ fFun φFun (cell τ) :=
  stationary_spatial_error_decomposition_ae hu hφ U hΩ
    (fun τ hτ ↦ (hm τ hτ).nullMeasurableSet) (hd.mono' fun _ _ h ↦ h.aedisjoint)
    hint₁ hint₂ hinner₁ hinner₂

section UnitIntervalWitness

open TauCeti

private lemma ibp_unitInterval_testFun
    (φ : TestFunction (⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤) :
    ∫ x in Ioo (0 : ℝ) 1, (1 - 2 * x) * deriv (φ : ℝ → ℝ) x ∂volume =
      ∫ x in Ioo (0 : ℝ) 1, 2 * (φ : ℝ → ℝ) x ∂volume := by
  let g : ℝ → ℝ := fun x ↦ (1 - 2 * x) * (φ : ℝ → ℝ) x
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt g ((-2) * (φ : ℝ → ℝ) x + (1 - 2 * x) * deriv (φ : ℝ → ℝ) x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub 1
    have h2 : HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) x) x :=
      (φ.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
    exact h1.mul h2
  have hcont :
      Continuous fun x ↦ (-2) * (φ : ℝ → ℝ) x + (1 - 2 * x) * deriv (φ : ℝ → ℝ) x :=
    (continuous_const.mul φ.continuous).add
      ((continuous_const.sub (continuous_const.mul continuous_id)).mul
        (φ.contDiff.continuous_deriv (by simp)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    hcont.continuousOn.intervalIntegrable
  have hφ0 : (φ : ℝ → ℝ) 0 = 0 := by
    by_contra hne
    have hsub := φ.tsupport_subset (subset_tsupport _ hne)
    simp at hsub
  have hφ1 : (φ : ℝ → ℝ) 1 = 0 := by
    by_contra hne
    have hsub := φ.tsupport_subset (subset_tsupport _ hne)
    simp at hsub
  have hg_zero : g 1 - g 0 = 0 := by simp [g, hφ0, hφ1]
  rw [hg_zero, intervalIntegral.integral_of_le (by norm_num),
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  have hintA : IntegrableOn (fun x ↦ (-2) * (φ : ℝ → ℝ) x) (Ioo (0 : ℝ) 1) volume :=
    (continuous_const.mul φ.continuous).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hintB : IntegrableOn (fun x ↦ (1 - 2 * x) * deriv (φ : ℝ → ℝ) x)
      (Ioo (0 : ℝ) 1) volume :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).mul
      (φ.contDiff.continuous_deriv (by simp))).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  rw [integral_add hintA hintB] at hftc
  have hneg : ∫ x in Ioo (0 : ℝ) 1, (-2) * (φ : ℝ → ℝ) x ∂volume =
      -(∫ x in Ioo (0 : ℝ) 1, 2 * (φ : ℝ → ℝ) x ∂volume) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    ring
  linarith

/-- Non-degenerate intended-domain witness for Theorem 3.1 and its spatial partition decomposition
on `H₀¹(0, 1)` (`TauCeti.W1p0 volume ⟨Ioo 0 1, isOpen_Ioo⟩ 2`), with exact solution
`u(x) = x(1 - x)`, approximation `U = (1 / 2) • u`, adjoint `φ = -u`, source `f = 2`, QoI weight
`ψ = 2`, two-interval partition `{(0, 1/2), [1/2, 1)}`, and nonzero QoI error `1 / 6`. -/
theorem exists_stationary_error_witness :
    let Ω₀ : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    let D : W1p0 volume Ω₀ 2 →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ω₀ : Set ℝ)) :=
      W1p.gradientL.toLinearMap.comp (w1p0Submodule volume Ω₀ 2).subtype
    let j : W1p0 volume Ω₀ 2 →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ω₀ : Set ℝ)) :=
      W1p0.valueL.toLinearMap
    ∃ (f ψ : Lp ℝ 2 (volume.restrict (Ω₀ : Set ℝ)))
      (u U φ : W1p0 volume Ω₀ 2)
      (d₁U d₂φ fFun φFun : ℝ → ℝ)
      (cell : Fin 2 → Set ℝ),
      (W1p.value (u : W1p volume Ω₀ 2) =ᵐ[volume.restrict (Ω₀ : Set ℝ)]
        fun x ↦ x * (1 - x)) ∧
      U ≠ u ∧
      IsStationaryVariationalSolution D D j f u ∧
      IsStationaryAdjointVariationalSolution D D j ψ φ ∧
      ((Ω₀ : Set ℝ) = ⋃ τ ∈ (Finset.univ : Finset (Fin 2)), cell τ) ∧
      (∀ τ ∈ (Finset.univ : Finset (Fin 2)), MeasurableSet (cell τ)) ∧
      Set.Pairwise (↑(Finset.univ : Finset (Fin 2))) (Disjoint on cell) ∧
      IntegrableOn (fun x ↦ ⟪d₁U x, d₂φ x⟫) (Ω₀ : Set ℝ) volume ∧
      IntegrableOn (fun x ↦ ⟪fFun x, φFun x⟫) (Ω₀ : Set ℝ) volume ∧
      ⟪D U, D φ⟫ = ∫ x in (Ω₀ : Set ℝ), ⟪d₁U x, d₂φ x⟫ ∂volume ∧
      ⟪f, j φ⟫ = ∫ x in (Ω₀ : Set ℝ), ⟪fFun x, φFun x⟫ ∂volume ∧
      stationaryStandardQoI j ψ (u - U) = 1 / 6 ∧
      stationaryStandardQoI j ψ (u - U) ≠ 0 ∧
      stationaryStandardQoI j ψ (u - U) =
        ∑ τ ∈ (Finset.univ : Finset (Fin 2)),
          stationaryElementErrorContribution volume d₁U d₂φ fFun φFun (cell τ) := by
  intro Ω₀ D j
  let g : ℝ → ℝ := fun x ↦ x * (1 - x)
  have hg_c1 : ContDiffOn ℝ 1 g Set.univ :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn
  obtain ⟨u0, hu0_val, hu0_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω₀) (p := 2) isOpen_univ hg_c1 isCompact_Icc
    Ioo_subset_Icc_self (subset_univ _)
  have hg_cont : ContinuousOn g (closure (Ω₀ : Set ℝ)) :=
    (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  have hg_front : ∀ x ∈ frontier (Ω₀ : Set ℝ), g x = 0 := by
    intro x hx
    have hx' : x ∈ frontier (Ioo (0 : ℝ) 1) := hx
    rw [frontier_Ioo (by norm_num : (0 : ℝ) < 1)] at hx'
    rcases hx' with rfl | rfl <;> simp [g]
  have hu0_mem : u0 ∈ w1p0Submodule volume Ω₀ 2 :=
    W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp) (Metric.isBounded_Ioo 0 1)
      hg_cont hg_front hu0_val
  let u : W1p0 volume Ω₀ 2 := ⟨u0, hu0_mem⟩
  let U : W1p0 volume Ω₀ 2 := (1 / 2 : ℝ) • u
  let φ : W1p0 volume Ω₀ 2 := -u
  have hfin : IsFiniteMeasure (volume.restrict (Ω₀ : Set ℝ)) :=
    ⟨by simp [Ω₀, Real.volume_Ioo]⟩
  let twoFun : ℝ → ℝ := fun _ ↦ 2
  have htwo_mem : MemLp twoFun 2 (volume.restrict (Ω₀ : Set ℝ)) :=
    @MemLp.of_bound _ _ _ _ _ _ hfin _ aestronglyMeasurable_const 2
      (Filter.Eventually.of_forall fun _ ↦ by norm_num)
  let f : Lp ℝ 2 (volume.restrict (Ω₀ : Set ℝ)) := htwo_mem.toLp twoFun
  have hu_grad_ae :
      W1p.gradient (u : W1p volume Ω₀ 2) =ᵐ[volume.restrict (Ω₀ : Set ℝ)]
        fun x ↦ 1 - 2 * x := by
    filter_upwards [hu0_grad] with x hx
    rw [hx]
    have hd : HasDerivAt g (1 - 2 * x) x := by
      have hsub : HasDerivAt (fun t : ℝ ↦ t - t * t) (1 - (1 * x + x * 1)) x :=
        (hasDerivAt_id x).sub ((hasDerivAt_id x).mul (hasDerivAt_id x))
      have hge : g = fun t : ℝ ↦ t - t * t := by funext t; simp [g]; ring
      rw [hge]
      convert hsub using 1
      ring
    have hfg : fderiv ℝ g x 1 = 1 - 2 * x := by
      rw [hd.hasFDerivAt.fderiv]
      simp
    simpa [mul_one] using (inner_gradient_left (f := g) (x := x) (y := (1 : ℝ))).trans hfg
  have hu_sol : IsStationaryVariationalSolution D D j f u := by
    rw [isStationaryVariationalSolution_iff]
    have hclosed : IsClosed {w : W1p volume Ω₀ 2 |
        ⟪W1p.gradientL (u : W1p volume Ω₀ 2), W1p.gradientL w⟫ =
          ⟪f, W1p.valueL w⟫} :=
      isClosed_eq ((innerSL ℝ (W1p.gradientL (u : W1p volume Ω₀ 2))).continuous.comp
        W1p.gradientL.continuous) ((innerSL ℝ f).continuous.comp W1p.valueL.continuous)
    have htest : ∀ ψt : TestFunction Ω₀ ℝ ⊤,
        W1p.ofTestFunctionₗ volume Ω₀ 2 ψt ∈ {w : W1p volume Ω₀ 2 |
          ⟪W1p.gradientL (u : W1p volume Ω₀ 2), W1p.gradientL w⟫ =
            ⟪f, W1p.valueL w⟫} := by
      intro ψt
      change ⟪W1p.gradientL (u : W1p volume Ω₀ 2),
          W1p.gradientL (W1p.ofTestFunctionₗ volume Ω₀ 2 ψt)⟫ =
        ⟪f, W1p.valueL (W1p.ofTestFunctionₗ volume Ω₀ 2 ψt)⟫
      simp only [W1p.gradientL_apply, W1p.valueL_apply]
      rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
      have hgrad_test : W1p.gradient (W1p.ofTestFunctionₗ volume Ω₀ 2 ψt) =ᵐ[
          volume.restrict (Ω₀ : Set ℝ)] fun x ↦ deriv (ψt : ℝ → ℝ) x := by
        rw [W1p.gradient_ofTestFunctionₗ]
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 ψt] with x hx
        rw [hx]
        have hhd := ((ψt.contDiff.differentiable (by simp)) x).hasDerivAt
        have hfg : fderiv ℝ (ψt : ℝ → ℝ) x 1 = deriv (ψt : ℝ → ℝ) x := by
          rw [hhd.hasFDerivAt.fderiv]
          simp
        simpa [mul_one] using
          (inner_gradient_left (f := (ψt : ℝ → ℝ)) (x := x) (y := 1)).trans hfg
      have hlhs : ∫ x in (Ω₀ : Set ℝ),
          ⟪W1p.gradient (u : W1p volume Ω₀ 2) x,
            W1p.gradient (W1p.ofTestFunctionₗ volume Ω₀ 2 ψt) x⟫ ∂volume =
          ∫ x in Ioo (0 : ℝ) 1, (1 - 2 * x) * deriv (ψt : ℝ → ℝ) x ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [hu_grad_ae, hgrad_test] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply, conj_trivial]
        ring
      have hrhs : ∫ x in (Ω₀ : Set ℝ),
          ⟪f x, W1p.value (W1p.ofTestFunctionₗ volume Ω₀ 2 ψt) x⟫ ∂volume =
          ∫ x in Ioo (0 : ℝ) 1, 2 * (ψt : ℝ → ℝ) x ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [htwo_mem.coeFn_toLp,
          W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω₀) (p := 2) ψt] with x hx1 hx2
        have hxf : (f : ℝ → ℝ) x = 2 := hx1
        rw [hxf, hx2, RCLike.inner_apply, conj_trivial]
        ring
      rw [hlhs, hrhs]
      exact ibp_unitInterval_testFun ψt
    intro v
    have hv_mem := w1p0Submodule_subset_of_isClosed hclosed htest v.2
    change ⟪W1p.gradientL (u : W1p volume Ω₀ 2), W1p.gradientL (v : W1p volume Ω₀ 2)⟫ =
      ⟪f, W1p.valueL (v : W1p volume Ω₀ 2)⟫ at hv_mem
    simpa only [D, j, LinearMap.comp_apply, Submodule.coe_subtype, ContinuousLinearMap.coe_coe,
      W1p.valueL_apply, W1p0.valueL_apply] using hv_mem
  have hφ_sol : IsStationaryAdjointVariationalSolution D D j f φ := by
    rw [isStationaryAdjointVariationalSolution_iff]
    rw [isStationaryVariationalSolution_iff] at hu_sol
    intro w
    have hw := hu_sol w
    have hDφ : D φ = -D u := D.map_neg u
    have h1 : ⟪D w, D u⟫ = ⟪D u, D w⟫ := (real_inner_comm (D w) (D u)).symm
    have h2 : ⟪j w, f⟫ = ⟪f, j w⟫ := (real_inner_comm (j w) f).symm
    rw [hDφ, inner_neg_right]
    linarith
  have hval_uU : ⟪j (u - U), f⟫ = 1 / 6 := by
    have hsub : u - U = (1 / 2 : ℝ) • u := by
      apply Subtype.ext
      change (u0 : W1p volume Ω₀ 2) - (1 / 2 : ℝ) • u0 = (1 / 2 : ℝ) • u0
      module
    rw [hsub, j.map_smul, inner_smul_left]
    have hjf : ⟪j u, f⟫ = ∫ x in Ioo (0 : ℝ) 1, (x - x * x) * 2 ∂volume := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu0_val, htwo_mem.coeFn_toLp] with x hx1 hx2
      have hxu : W1p.value (u : W1p volume Ω₀ 2) x = x * (1 - x) := hx1
      have hxf : (f : ℝ → ℝ) x = 2 := hx2
      have hju : (j u : ℝ → ℝ) x = x * (1 - x) := by
        simp [j, W1p0.valueL_apply, hxu]
      rw [hju, hxf, RCLike.inner_apply, conj_trivial]
      ring
    have hint_poly : ∫ x in Ioo (0 : ℝ) 1, (x - x * x) * 2 ∂volume = 1 / 3 := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num)]
      have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ t ^ 2 - 2 / 3 * t ^ 3) ((x - x * x) * 2) x := by
        intro x _
        have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        have hd2 :
            HasDerivAt (fun t : ℝ ↦ (2 / 3 : ℝ) * t ^ 3) ((2 / 3 : ℝ) * (3 * x ^ 2)) x :=
          (hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ)
        convert hd1.sub hd2 using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_id.sub (continuous_id.mul continuous_id)).mul
          continuous_const).continuousOn.intervalIntegrable)]
      norm_num
    rw [conj_trivial, hjf, hint_poly]
    norm_num
  have hUneu : U ≠ u := by
    intro hEq
    have hzero : u - U = 0 := sub_eq_zero.mpr hEq.symm
    rw [hzero, j.map_zero, inner_zero_left] at hval_uU
    norm_num at hval_uU
  let d₁U : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (1 - 2 * x)
  let d₂φ : ℝ → ℝ := fun x ↦ -(1 - 2 * x)
  let φFun : ℝ → ℝ := fun x ↦ -(x * (1 - x))
  let cell : Fin 2 → Set ℝ := ![Ioo (0 : ℝ) (1 / 2), Ico (1 / 2) 1]
  have hcell_union : (Ω₀ : Set ℝ) = ⋃ τ ∈ (Finset.univ : Finset (Fin 2)), cell τ := by
    ext x
    simp only [Ω₀, Opens.coe_mk, mem_iUnion, Finset.mem_univ, exists_true_left,
      Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, cell,
      Set.mem_Ioo, Set.mem_Ico]
    constructor
    · rintro ⟨hx0, hx1⟩
      rcases lt_or_ge x (1 / 2) with h | h
      · exact Or.inl ⟨hx0, h⟩
      · exact Or.inr ⟨h, hx1⟩
    · rintro (⟨hx0, hx1⟩ | ⟨hx0, hx1⟩)
      · exact ⟨hx0, lt_trans hx1 (by norm_num)⟩
      · exact ⟨lt_of_lt_of_le (by norm_num) hx0, hx1⟩
  have hcell_meas : ∀ τ ∈ (Finset.univ : Finset (Fin 2)), MeasurableSet (cell τ) := by
    intro τ _
    fin_cases τ
    · exact measurableSet_Ioo
    · exact measurableSet_Ico
  have hcell_disj : Set.Pairwise (↑(Finset.univ : Finset (Fin 2))) (Disjoint on cell) := by
    intro i _ j' _ hij
    fin_cases i <;> fin_cases j'
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun x h1 h2 ↦ not_le_of_gt h1.2 h2.1
    · exact Set.disjoint_left.mpr fun x h1 h2 ↦ not_le_of_gt h2.2 h1.1
    · exact (hij rfl).elim
  have hint₁ : IntegrableOn (fun x ↦ ⟪d₁U x, d₂φ x⟫) (Ω₀ : Set ℝ) volume := by
    have hd1 : Continuous d₁U :=
      continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))
    have hd2 : Continuous d₂φ :=
      (continuous_const.sub (continuous_const.mul continuous_id)).neg
    exact (hd1.inner hd2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint₂ : IntegrableOn (fun x ↦ ⟪twoFun x, φFun x⟫) (Ω₀ : Set ℝ) volume := by
    have hφc : Continuous φFun :=
      (continuous_id.mul (continuous_const.sub continuous_id)).neg
    exact (continuous_const.inner hφc).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hinner₁ : ⟪D U, D φ⟫ = ∫ x in (Ω₀ : Set ℝ), ⟪d₁U x, d₂φ x⟫ ∂volume := by
    rw [MeasureTheory.L2.inner_def]
    have hDU_eq : D U = (1 / 2 : ℝ) • W1p.gradient u0 := by
      have h1 : D U = (1 / 2 : ℝ) • D u := D.map_smul (1 / 2 : ℝ) u
      simpa only [D, LinearMap.comp_apply, Submodule.coe_subtype, ContinuousLinearMap.coe_coe,
        W1p.gradientL_apply] using h1
    have hDφ_eq : D φ = -W1p.gradient u0 := by
      have h1 : D φ = -D u := D.map_neg u
      simpa only [D, LinearMap.comp_apply, Submodule.coe_subtype, ContinuousLinearMap.coe_coe,
        W1p.gradientL_apply] using h1
    have hDU_ae : (D U : ℝ → ℝ) =ᵐ[volume.restrict (Ω₀ : Set ℝ)] d₁U := by
      rw [hDU_eq]
      filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (W1p.gradient u0), hu_grad_ae]
        with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
    have hDφ_ae : (D φ : ℝ → ℝ) =ᵐ[volume.restrict (Ω₀ : Set ℝ)] d₂φ := by
      rw [hDφ_eq]
      filter_upwards [Lp.coeFn_neg (W1p.gradient u0), hu_grad_ae] with x hx1 hx2
      rw [hx1, Pi.neg_apply, hx2]
    refine integral_congr_ae ?_
    filter_upwards [hDU_ae, hDφ_ae] with x hx1 hx2
    simp [hx1, hx2]
  have hinner₂ : ⟪f, j φ⟫ = ∫ x in (Ω₀ : Set ℝ), ⟪twoFun x, φFun x⟫ ∂volume := by
    rw [MeasureTheory.L2.inner_def]
    have hjφ_eq : j φ = -W1p.value u0 := by
      have h1 : j φ = -j u := j.map_neg u
      have hju : j u = W1p.value u0 := W1p0.valueL_apply u
      rw [h1, hju]
    have hjφ_ae : (j φ : ℝ → ℝ) =ᵐ[volume.restrict (Ω₀ : Set ℝ)] φFun := by
      rw [hjφ_eq]
      filter_upwards [Lp.coeFn_neg (W1p.value u0), hu0_val] with x hx1 hx2
      rw [hx1, Pi.neg_apply, hx2]
    refine integral_congr_ae ?_
    filter_upwards [htwo_mem.coeFn_toLp, hjφ_ae] with x hx1 hx2
    have hxf : (f : ℝ → ℝ) x = twoFun x := hx1
    rw [hxf, hx2]
  have hqoi : stationaryStandardQoI j f (u - U) = 1 / 6 := by
    simpa [stationaryStandardQoI_apply] using hval_uU
  have hqoi_ne : stationaryStandardQoI j f (u - U) ≠ 0 := by
    rw [hqoi]
    norm_num
  have hdecomp := stationary_spatial_error_decomposition hu_sol hφ_sol U hcell_union
    hcell_meas hcell_disj hint₁ hint₂ hinner₁ hinner₂
  exact ⟨f, f, u, U, φ, d₁U, d₂φ, twoFun, φFun, cell, hu0_val, hUneu, hu_sol, hφ_sol,
    hcell_union, hcell_meas, hcell_disj, hint₁, hint₂, hinner₁, hinner₂, hqoi, hqoi_ne, hdecomp⟩

end UnitIntervalWitness

end StationaryPDE

/-! ### 2. Time-Dependent ODEs, Theorem 3.2, and Temporal Decomposition -/

section TimeDependentODE

/-- Fundamental Theorem of Calculus along the secant segment `s ↦ s u(t) + (1 - s) U(t)`:
`secantAveragedJacobian f u U t (u t - U t) = f (u t) t - f (U t) t`. -/
theorem secantAveragedJacobian_apply_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ → E} {u U : ℝ → E} {t : ℝ}
    (hf_diff : ∀ s ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (fun z ↦ f z t) (secantState (u t) (U t) s))
    (hf_cont : ContinuousOn
      (fun s ↦ fderiv ℝ (fun z ↦ f z t) (secantState (u t) (U t) s)) (Icc 0 1)) :
    secantAveragedJacobian f u U t (u t - U t) = f (u t) t - f (U t) t := by
  rw [secantAveragedJacobian_apply_op]
  have hint_op : IntervalIntegrable
      (fun s ↦ fderiv ℝ (fun z ↦ f z t) (secantState (u t) (U t) s)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hf_cont
  have hcomm :
      (∫ s in (0 : ℝ)..1, fderiv ℝ (fun z ↦ f z t) (secantState (u t) (U t) s)) (u t - U t) =
        ∫ s in (0 : ℝ)..1,
          (fderiv ℝ (fun z ↦ f z t) (secantState (u t) (U t) s)) (u t - U t) := by
    symm
    exact (ContinuousLinearMap.apply ℝ E (u t - U t)).intervalIntegral_comp_comm hint_op
  rw [hcomm]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r ↦ f (secantState (u t) (U t) r) t)
        ((fderiv ℝ (fun z ↦ f z t) (secantState (u t) (U t) s)) (u t - U t)) s := by
    intro s hs
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
    have hsec : HasDerivAt (secantState (u t) (U t)) (u t - U t) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r • u t) ((1 : ℝ) • u t) s :=
        (hasDerivAt_id s).smul_const (u t)
      have h2 : HasDerivAt (fun r : ℝ ↦ (1 - r) • U t) ((-1 : ℝ) • U t) s :=
        ((hasDerivAt_id s).const_sub (1 : ℝ)).smul_const (U t)
      rw [secantState_def]
      convert h1.add h2 using 1
      module
    exact (hf_diff s hs).hasFDerivAt.comp_hasDerivAt s hsec
  have hint_val : IntervalIntegrable
      (fun s ↦ (fderiv ℝ (fun z ↦ f z t) (secantState (u t) (U t) s)) (u t - U t))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact (ContinuousLinearMap.apply ℝ E (u t - U t)).continuous.comp_continuousOn hf_cont
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_val,
    secantState_one, secantState_zero]

/-- Secant Fundamental Theorem of Calculus when `z ↦ f z t` is globally `C¹`. -/
theorem secantAveragedJacobian_apply_sub_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → ℝ → E} {u U : ℝ → E} {t : ℝ}
    (hf : ContDiff ℝ 1 (fun z ↦ f z t)) :
    secantAveragedJacobian f u U t (u t - U t) = f (u t) t - f (U t) t := by
  refine secantAveragedJacobian_apply_sub
    (fun s _ ↦ (hf.differentiable_one).differentiableAt) ?_
  have hsec_cont : Continuous (secantState (u t) (U t)) := by
    rw [secantState_def]
    exact (continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)
  exact ((hf.continuous_fderiv one_ne_zero).comp hsec_cont).continuousOn

/-- Strong-to-weak ODE bridge on `[0, T]` (`0 ≤ T`): every strong solution `u` to
`u'(t) = f(u(t), t)` satisfies `IsODEWeakSolutionOn f T u (deriv u)`. -/
theorem isODEWeakSolutionOn_of_isODEStrongSolutionOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ → E} {u₀ : E} {T : ℝ} {u : ℝ → E}
    (hT : 0 ≤ T) (hu : IsODEStrongSolutionOn f u₀ T u) :
    IsODEWeakSolutionOn f T u (deriv u) := by
  rw [isODEStrongSolutionOn_iff] at hu
  rw [isODEWeakSolutionOn_iff]
  intro v _
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [(hu.2 t (Ioc_subset_Icc_self ht)).deriv]

/-- Genuine integrability of both sides of `IsODEWeakSolutionOn` when `t ↦ f (u t) t` is
continuous on `[0, T]` and `v ∈ L²((0, T])`. -/
theorem intervalIntegrable_inner_of_isODEStrongSolutionOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ → E} {u₀ : E} {T : ℝ} {u v : ℝ → E}
    (hT : 0 ≤ T) (hu : IsODEStrongSolutionOn f u₀ T u)
    (hf_cont : ContinuousOn (fun t ↦ f (u t) t) (Icc 0 T))
    (hv : MemLp v 2 (volume.restrict (Ioc 0 T))) :
    IntervalIntegrable (fun t ↦ ⟪f (u t) t, v t⟫) volume 0 T ∧
      IntervalIntegrable (fun t ↦ ⟪deriv u t, v t⟫) volume 0 T := by
  rw [isODEStrongSolutionOn_iff] at hu
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hv_int : IntegrableOn v (Ioc 0 T) volume :=
    @MemLp.integrable _ _ _ _ _ _ _ (by norm_num) _ hfin hv
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  have hf_meas :
      AEStronglyMeasurable (fun t ↦ ⟪f (u t) t, v t⟫) (volume.restrict (Ioc 0 T)) :=
    (hf_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.inner
      hv.aestronglyMeasurable
  have hint_f : IntegrableOn (fun t ↦ ⟪f (u t) t, v t⟫) (Ioc 0 T) volume := by
    refine (hv_int.norm.const_mul C).mono' hf_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    calc
      ‖⟪f (u t) t, v t⟫‖ ≤ ‖f (u t) t‖ * ‖v t‖ := norm_inner_le_norm _ _
      _ ≤ C * ‖v t‖ :=
        mul_le_mul_of_nonneg_right (hC t (Ioc_subset_Icc_self ht)) (norm_nonneg _)
  have hcongr : IntegrableOn (fun t ↦ ⟪deriv u t, v t⟫) (Ioc 0 T) volume := by
    refine hint_f.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    rw [(hu.2 t (Ioc_subset_Icc_self ht)).deriv]
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hint_f,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hcongr⟩

/-- General ODE standard QoI error identity with arbitrary initial condition `U 0`:
`Q_S(u) - Q_S(U) = ⟪u 0 - U 0, φ 0⟫ + ∫ t in 0..t*, (⟪f(U(t), t), φ(t)⟫ - ⟪U'(t), φ(t)⟫)`. -/
theorem ode_standard_error_representation_general {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ → E} {u U U' φ : ℝ → E} {tStar : ℝ} {ψ : E}
    (htStar : 0 ≤ tStar)
    (hu : ∀ t ∈ Icc (0 : ℝ) tStar, HasDerivAt u (f (u t) t) t)
    (hU : ∀ t ∈ Icc (0 : ℝ) tStar, HasDerivAt U (U' t) t)
    (hf_diff : ∀ t ∈ Icc (0 : ℝ) tStar, ∀ s ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (fun z ↦ f z t) (secantState (u t) (U t) s))
    (hf_cont : ∀ t ∈ Icc (0 : ℝ) tStar,
      ContinuousOn (fun s ↦ fderiv ℝ (fun z ↦ f z t) (secantState (u t) (U t) s)) (Icc 0 1))
    (hfU_cont : ContinuousOn (fun t ↦ f (U t) t) (Icc 0 tStar))
    (hU'_cont : ContinuousOn U' (Icc 0 tStar))
    (hφ : IsODEAdjointSolutionOn f u U tStar ψ φ) :
    odeStandardQoI tStar ψ u - odeStandardQoI tStar ψ U =
      ⟪u 0 - U 0, φ 0⟫ + ∫ t in (0 : ℝ)..tStar, (⟪f (U t) t, φ t⟫ - ⟪U' t, φ t⟫) := by
  rw [isODEAdjointSolutionOn_iff] at hφ
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) tStar,
      HasDerivAt (fun s ↦ ⟪u s - U s, φ s⟫) (⟪f (U t) t, φ t⟫ - ⟪U' t, φ t⟫) t := by
    intro t ht
    rw [uIcc_of_le htStar] at ht
    have he : HasDerivAt (fun s ↦ u s - U s) (f (u t) t - U' t) t :=
      (hu t ht).sub (hU t ht)
    have hinner := he.inner ℝ (hφ.2 t ht)
    have hsec : secantAveragedJacobian f u U t (u t - U t) = f (u t) t - f (U t) t :=
      secantAveragedJacobian_apply_sub (hf_diff t ht) (hf_cont t ht)
    convert hinner using 1
    calc
      ⟪f (U t) t, φ t⟫ - ⟪U' t, φ t⟫
          = -(⟪f (u t) t, φ t⟫ - ⟪f (U t) t, φ t⟫) + (⟪f (u t) t, φ t⟫ - ⟪U' t, φ t⟫) := by
              ring
      _ = -⟪f (u t) t - f (U t) t, φ t⟫ + ⟪f (u t) t - U' t, φ t⟫ := by
            rw [inner_sub_left, inner_sub_left]
      _ = -⟪secantAveragedJacobian f u U t (u t - U t), φ t⟫ + ⟪f (u t) t - U' t, φ t⟫ := by
            rw [hsec]
      _ = -⟪u t - U t, (secantAveragedJacobian f u U t).adjoint (φ t)⟫ +
            ⟪f (u t) t - U' t, φ t⟫ := by
            rw [ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪u t - U t, -((secantAveragedJacobian f u U t).adjoint (φ t))⟫ +
            ⟪f (u t) t - U' t, φ t⟫ := by
            rw [inner_neg_right]
  have hφ_cont : ContinuousOn φ (Icc 0 tStar) := fun t ht ↦
    (hφ.2 t ht).differentiableAt.continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun t ↦ ⟪f (U t) t, φ t⟫ - ⟪U' t, φ t⟫) volume 0 tStar := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le htStar]
    exact (hfU_cont.inner hφ_cont).sub (hU'_cont.inner hφ_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hφ.1, inner_sub_left] at hftc
  simp only [odeStandardQoI_apply]
  linarith

/-- **Theorem 3.2 (ODE Standard QoI Error Representation)**:
Given a strong solution `u` to `u'(t) = f(u(t), t)` on `[0, T]` with `u(0) = u₀`, an approximation
`U` on `[0, t*]` (`0 < t* ≤ T`) with exact initial data `U(0) = u₀`, and a backward adjoint
solution `φ` to `-φ'(t) = (Ā_{u,U}(t))* φ(t)`, `φ(t*) = ψ`,
`Q_S(u) - Q_S(U) = ∫_0^{t*} (⟪f(U(t), t), φ(t)⟫ - ⟪U'(t), φ(t)⟫) dt`. -/
theorem ode_standard_error_representation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ → E} {u₀ ψ : E} {T tStar : ℝ} {u U U' φ : ℝ → E}
    (htStar0 : 0 < tStar) (htStarT : tStar ≤ T)
    (hu : IsODEStrongSolutionOn f u₀ T u)
    (hU0 : U 0 = u₀)
    (hU : ∀ t ∈ Icc (0 : ℝ) tStar, HasDerivAt U (U' t) t)
    (hf : ∀ t ∈ Icc (0 : ℝ) tStar, ContDiff ℝ 1 (fun z ↦ f z t))
    (hfU_cont : ContinuousOn (fun t ↦ f (U t) t) (Icc 0 tStar))
    (hU'_cont : ContinuousOn U' (Icc 0 tStar))
    (hφ : IsODEAdjointSolutionOn f u U tStar ψ φ) :
    odeStandardQoI tStar ψ u - odeStandardQoI tStar ψ U =
      ∫ t in (0 : ℝ)..tStar, (⟪f (U t) t, φ t⟫ - ⟪U' t, φ t⟫) := by
  have hsec_cont : ∀ t ∈ Icc (0 : ℝ) tStar,
      ContinuousOn (fun s ↦ fderiv ℝ (fun z ↦ f z t) (secantState (u t) (U t) s)) (Icc 0 1) := by
    intro t ht
    have hsc : Continuous (secantState (u t) (U t)) := by
      rw [secantState_def]
      exact (continuous_id.smul continuous_const).add
        ((continuous_const.sub continuous_id).smul continuous_const)
    exact (((hf t ht).continuous_fderiv one_ne_zero).comp hsc).continuousOn
  rw [isODEStrongSolutionOn_iff] at hu
  have hgen := ode_standard_error_representation_general htStar0.le
    (fun t ht ↦ hu.2 t ⟨ht.1, ht.2.trans htStarT⟩) hU
    (fun t ht s _ ↦ (hf t ht).differentiable_one.differentiableAt) hsec_cont
    hfU_cont hU'_cont hφ
  have hinit : u 0 - U 0 = 0 := by rw [hu.1, hU0, sub_self]
  rw [hinit, inner_zero_left, zero_add] at hgen
  exact hgen

/-- Concrete counterexample showing that the initial condition `U(0) = u₀` is sharp in
Theorem 3.2: on `EuclideanSpace ℝ (Fin 1)` with `f = 0`, `T = 1`, `t* = 1`, `u(t) = e₀`,
`U(t) = 0`, `φ(t) = e₀`, every differential and adjoint hypothesis holds, yet `U(0) ≠ u(0)` yields
`Q_S(u) - Q_S(U) = 1 ≠ 0 = ∫_0^1 (⟪f(U(t), t), φ(t)⟫ - ⟪U'(t), φ(t)⟫)`. -/
theorem ode_standard_error_initial_mismatch_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
    let f : E → ℝ → E := fun _ _ ↦ 0
    let u : ℝ → E := fun _ ↦ e₀
    let U : ℝ → E := fun _ ↦ 0
    let U' : ℝ → E := fun _ ↦ 0
    let φ : ℝ → E := fun _ ↦ e₀
    IsODEStrongSolutionOn f e₀ 1 u ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt U (U' t) t) ∧
      IsODEAdjointSolutionOn f u U 1 e₀ φ ∧
      U 0 ≠ u 0 ∧
      odeStandardQoI 1 e₀ u - odeStandardQoI 1 e₀ U = 1 ∧
      (∫ t in (0 : ℝ)..1, (⟪f (U t) t, φ t⟫ - ⟪U' t, φ t⟫)) = 0 ∧
      odeStandardQoI 1 e₀ u - odeStandardQoI 1 e₀ U ≠
        ∫ t in (0 : ℝ)..1, (⟪f (U t) t, φ t⟫ - ⟪U' t, φ t⟫) := by
  intro E e₀ f u U U' φ
  have hu : IsODEStrongSolutionOn f e₀ 1 u := by
    rw [isODEStrongSolutionOn_iff]
    exact ⟨rfl, fun t _ ↦ hasDerivAt_const t e₀⟩
  have hU : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt U (U' t) t :=
    fun t _ ↦ hasDerivAt_const t (0 : E)
  have hsec_zero : ∀ t : ℝ, secantAveragedJacobian f u U t = 0 := by
    intro t
    have hfd : ∀ z : E, fderiv ℝ (fun w ↦ f w t) z = 0 := fun z ↦
      (hasFDerivAt_const (0 : E) z).fderiv
    simp [secantAveragedJacobian_apply_op, hfd]
  have hφ : IsODEAdjointSolutionOn f u U 1 e₀ φ := by
    rw [isODEAdjointSolutionOn_iff]
    refine ⟨rfl, fun t _ ↦ ?_⟩
    rw [hsec_zero t]
    simpa using hasDerivAt_const t e₀
  have hinner : ⟪e₀, e₀⟫ = (1 : ℝ) := by
    dsimp [e₀]
    rw [EuclideanSpace.inner_single_left]
    simp
  have hneq : U 0 ≠ u 0 := by
    intro h
    have := congrArg (fun x : E ↦ ⟪x, e₀⟫) h
    simp only [U, u, inner_zero_left, hinner] at this
    norm_num at this
  have hqoi : odeStandardQoI 1 e₀ u - odeStandardQoI 1 e₀ U = 1 := by
    simp only [odeStandardQoI_apply, u, U, inner_zero_left, hinner, sub_zero]
  have hint : (∫ t in (0 : ℝ)..1, (⟪f (U t) t, φ t⟫ - ⟪U' t, φ t⟫)) = 0 := by
    simp [f, U']
  refine ⟨hu, hU, hφ, hneq, hqoi, hint, ?_⟩
  rw [hqoi, hint]
  norm_num

/-- Temporal subinterval error decomposition given subinterval integrability on any partition
`tGrid 0 = 0`, `tGrid NStar = t*`. -/
theorem ode_temporal_error_decomposition_of_integrable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ → E} {u₀ ψ : E} {T tStar : ℝ} {u U U' φ : ℝ → E}
    {NStar : ℕ} {tGrid : ℕ → ℝ}
    (htStar0 : 0 < tStar) (htStarT : tStar ≤ T)
    (hu : IsODEStrongSolutionOn f u₀ T u)
    (hU0 : U 0 = u₀)
    (hU : ∀ t ∈ Icc (0 : ℝ) tStar, HasDerivAt U (U' t) t)
    (hf : ∀ t ∈ Icc (0 : ℝ) tStar, ContDiff ℝ 1 (fun z ↦ f z t))
    (hfU_cont : ContinuousOn (fun t ↦ f (U t) t) (Icc 0 tStar))
    (hU'_cont : ContinuousOn U' (Icc 0 tStar))
    (hφ : IsODEAdjointSolutionOn f u U tStar ψ φ)
    (ht0 : tGrid 0 = 0) (htN : tGrid NStar = tStar)
    (hint : ∀ i < NStar,
      IntervalIntegrable (fun t ↦ ⟪f (U t) t, φ t⟫ - ⟪U' t, φ t⟫)
        volume (tGrid i) (tGrid (i + 1))) :
    odeStandardQoI tStar ψ u - odeStandardQoI tStar ψ U =
      ∑ i ∈ Finset.range NStar,
        odeIntervalErrorContribution f U U' φ (tGrid i) (tGrid (i + 1)) := by
  rw [ode_standard_error_representation htStar0 htStarT hu hU0 hU hf hfU_cont hU'_cont hφ]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [ht0, htN] at hsum
  simpa only [odeIntervalErrorContribution_apply] using hsum.symm

private lemma tGrid_mem_Icc_of_mono {NStar : ℕ} {tGrid : ℕ → ℝ}
    (htMono : ∀ n < NStar, tGrid n ≤ tGrid (n + 1)) {i : ℕ} (hi : i ≤ NStar) :
    tGrid 0 ≤ tGrid i ∧ tGrid i ≤ tGrid NStar := by
  have hle : ∀ a b : ℕ, a ≤ b → b ≤ NStar → tGrid a ≤ tGrid b := by
    intro a b hab hb
    induction b with
    | zero =>
      obtain rfl := Nat.le_zero.mp hab
      exact le_rfl
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_lt hb)).trans
          (htMono k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hb))
  exact ⟨hle 0 i (Nat.zero_le i) hi, hle i NStar hi le_rfl⟩

/-- Temporal subinterval error decomposition (`\eqref{eq:error_decomp_time}`) over a nondecreasing
partition `0 = t₀ ≤ t₁ ≤ ... ≤ t_{N*} = t*`. -/
theorem ode_temporal_error_decomposition {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ → E} {u₀ ψ : E} {T tStar : ℝ} {u U U' φ : ℝ → E}
    {NStar : ℕ} {tGrid : ℕ → ℝ}
    (htStar0 : 0 < tStar) (htStarT : tStar ≤ T)
    (hu : IsODEStrongSolutionOn f u₀ T u)
    (hU0 : U 0 = u₀)
    (hU : ∀ t ∈ Icc (0 : ℝ) tStar, HasDerivAt U (U' t) t)
    (hf : ∀ t ∈ Icc (0 : ℝ) tStar, ContDiff ℝ 1 (fun z ↦ f z t))
    (hfU_cont : ContinuousOn (fun t ↦ f (U t) t) (Icc 0 tStar))
    (hU'_cont : ContinuousOn U' (Icc 0 tStar))
    (hφ : IsODEAdjointSolutionOn f u U tStar ψ φ)
    (ht0 : tGrid 0 = 0) (htN : tGrid NStar = tStar)
    (htMono : ∀ i < NStar, tGrid i ≤ tGrid (i + 1)) :
    odeStandardQoI tStar ψ u - odeStandardQoI tStar ψ U =
      ∑ i ∈ Finset.range NStar,
        odeIntervalErrorContribution f U U' φ (tGrid i) (tGrid (i + 1)) := by
  have hφ_alt := isODEAdjointSolutionOn_iff.mp hφ
  have hφ_cont : ContinuousOn φ (Icc 0 tStar) := fun t ht ↦
    (hφ_alt.2 t ht).differentiableAt.continuousAt.continuousWithinAt
  refine ode_temporal_error_decomposition_of_integrable htStar0 htStarT hu hU0 hU hf
    hfU_cont hU'_cont hφ ht0 htN fun i hi ↦ ?_
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (htMono i hi)]
  have hsub : Icc (tGrid i) (tGrid (i + 1)) ⊆ Icc 0 tStar := by
    have h0 := (tGrid_mem_Icc_of_mono htMono hi.le).1
    have h1 := (tGrid_mem_Icc_of_mono htMono hi).2
    rw [ht0] at h0
    rw [htN] at h1
    exact fun x hx ↦ ⟨h0.trans hx.1, hx.2.trans h1⟩
  exact ((hfU_cont.inner hφ_cont).sub (hU'_cont.inner hφ_cont)).mono hsub

/-- For an affine/linear ODE `f(z, t) = f̃(t) - A z`, the secant-averaged Jacobian equals `-A`
identically, independent of `u` and `U`. -/
theorem secantAveragedJacobian_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (fTilde : ℝ → E) (A : E →L[ℝ] E) (u U : ℝ → E) (t : ℝ) :
    secantAveragedJacobian (fun z t ↦ fTilde t - A z) u U t = -A := by
  rw [secantAveragedJacobian_apply_op]
  have hfderiv : ∀ z : E, fderiv ℝ (fun w ↦ fTilde t - A w) z = -A := by
    intro z
    have hc : HasFDerivAt (fun _ : E ↦ fTilde t) (0 : E →L[ℝ] E) z := hasFDerivAt_const _ _
    have hA : HasFDerivAt (fun w : E ↦ A w) A z := A.hasFDerivAt
    have hsub : HasFDerivAt (fun w : E ↦ fTilde t - A w) (0 - A) z := hc.sub hA
    simpa using hsub.fderiv
  simp [hfderiv]

/-- For an affine/linear ODE `f(z, t) = f̃(t) - A z`, the secant-averaged adjoint problem and the
linearized adjoint problem coincide identically. -/
theorem isODEAdjointSolutionOn_affine_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (fTilde : ℝ → E) (A : E →L[ℝ] E) (u U : ℝ → E) (tStar : ℝ) (ψ : E) (φ : ℝ → E) :
    IsODEAdjointSolutionOn (fun z t ↦ fTilde t - A z) u U tStar ψ φ ↔
      IsLinearizedODEAdjointSolutionOn (fun z t ↦ fTilde t - A z) U tStar ψ φ := by
  have hderiv : ∀ t : ℝ, fderiv ℝ (fun z ↦ fTilde t - A z) (U t) = -A := by
    intro t
    have hc : HasFDerivAt (fun _ : E ↦ fTilde t) (0 : E →L[ℝ] E) (U t) := hasFDerivAt_const _ _
    have hA : HasFDerivAt (fun w : E ↦ A w) A (U t) := A.hasFDerivAt
    have hsub : HasFDerivAt (fun z : E ↦ fTilde t - A z) (0 - A) (U t) := hc.sub hA
    simpa using hsub.fderiv
  rw [isODEAdjointSolutionOn_iff, isLinearizedODEAdjointSolutionOn_iff]
  simp only [secantAveragedJacobian_affine, hderiv]

/-- Subinterval Galerkin orthogonality for a first-order (`q = 1`) Continuous Galerkin solution
`U` to `u' = f̃(t) - A u`: any function `φ_h` equal to a constant `c` on `(t_i, t_{i+1})` has
vanishing subinterval error contribution. -/
theorem continuousGalerkinP1_orthogonality {d : ℕ}
    {fTilde : ℝ → EuclideanSpace ℝ (Fin d)}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {NStar : ℕ} {tGrid : ℕ → ℝ} {U U' φh : ℝ → EuclideanSpace ℝ (Fin d)}
    {i : ℕ} {c : EuclideanSpace ℝ (Fin d)}
    (hU : IsContinuousGalerkinLinearODESolutionP1 fTilde A NStar tGrid U U')
    (hi : i < NStar) (hi_le : tGrid i ≤ tGrid (i + 1))
    (hInt₁ : IntervalIntegrable (fun t ↦ ⟪fTilde t - A (U t), c⟫)
      volume (tGrid i) (tGrid (i + 1)))
    (hInt₂ : IntervalIntegrable (fun t ↦ ⟪U' t, c⟫) volume (tGrid i) (tGrid (i + 1)))
    (hφh : ∀ t ∈ Ioo (tGrid i) (tGrid (i + 1)), φh t = c) :
    odeIntervalErrorContribution (fun z t ↦ fTilde t - A z) U U' φh
      (tGrid i) (tGrid (i + 1)) = 0 := by
  rw [isContinuousGalerkinLinearODESolutionP1_def] at hU
  rw [odeIntervalErrorContribution_apply, intervalIntegral.integral_of_le hi_le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcongr :
      ∫ t in Ioo (tGrid i) (tGrid (i + 1)), (⟪fTilde t - A (U t), φh t⟫ - ⟪U' t, φh t⟫) =
        ∫ t in Ioo (tGrid i) (tGrid (i + 1)), (⟪fTilde t - A (U t), c⟫ - ⟪U' t, c⟫) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [hφh t ht]
  rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hi_le, intervalIntegral.integral_sub hInt₁ hInt₂]
  exact sub_eq_zero.mpr (hU.2 i hi c).symm

/-- For a `cG(1)` solution `U` to `u' = f̃(t) - A u`, subtracting any piecewise-constant
interpolant `φ_h` agreeing with `c` on `(t_i, t_{i+1})` preserves the subinterval error
contribution `e_{(t_i, t_{i+1})}`. -/
theorem continuousGalerkinP1_intervalError_eq_sub {d : ℕ}
    {fTilde : ℝ → EuclideanSpace ℝ (Fin d)}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {NStar : ℕ} {tGrid : ℕ → ℝ} {U U' φ φh : ℝ → EuclideanSpace ℝ (Fin d)}
    {i : ℕ} {c : EuclideanSpace ℝ (Fin d)}
    (hU : IsContinuousGalerkinLinearODESolutionP1 fTilde A NStar tGrid U U')
    (hi : i < NStar) (htMono : ∀ n < NStar, tGrid n ≤ tGrid (n + 1))
    (hfTilde : ContinuousOn fTilde (Icc (tGrid i) (tGrid (i + 1))))
    (hU' : ContinuousOn U' (Icc (tGrid i) (tGrid (i + 1))))
    (hφ : ContinuousOn φ (Icc (tGrid i) (tGrid (i + 1))))
    (hφh : ∀ t ∈ Ioo (tGrid i) (tGrid (i + 1)), φh t = c) :
    odeIntervalErrorContribution (fun z t ↦ fTilde t - A z) U U' φ (tGrid i) (tGrid (i + 1)) =
      odeIntervalErrorContribution (fun z t ↦ fTilde t - A z) U U'
        (fun t ↦ φ t - φh t) (tGrid i) (tGrid (i + 1)) := by
  have hi_le := htMono i hi
  have hsub : Icc (tGrid i) (tGrid (i + 1)) ⊆ Icc (tGrid 0) (tGrid NStar) :=
    fun _ hx ↦ ⟨(tGrid_mem_Icc_of_mono htMono hi.le).1.trans hx.1,
      hx.2.trans (tGrid_mem_Icc_of_mono htMono hi).2⟩
  have hU_alt := hU
  rw [isContinuousGalerkinLinearODESolutionP1_def] at hU_alt
  have hU_cont : ContinuousOn U (Icc (tGrid i) (tGrid (i + 1))) := by
    have hcomp :
        ∀ k : Fin d, ContinuousOn (fun t ↦ (U t).ofLp k) (Icc (tGrid 0) (tGrid NStar)) :=
      fun k ↦ (mem_continuousLagrangeFESpace_iff.mp (hU_alt.1 k)).1
    have hpi : ContinuousOn (fun t ↦ WithLp.toLp 2 fun k ↦ (U t).ofLp k)
        (Icc (tGrid 0) (tGrid NStar)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_continuousOn (continuousOn_pi.mpr hcomp)
    exact hpi.mono hsub
  have hf_cont : ContinuousOn (fun t ↦ fTilde t - A (U t)) (Icc (tGrid i) (tGrid (i + 1))) :=
    hfTilde.sub (A.continuous.comp_continuousOn hU_cont)
  have hc_cont : ContinuousOn (fun _ : ℝ ↦ c) (Icc (tGrid i) (tGrid (i + 1))) :=
    continuousOn_const
  have hInt₁ : IntervalIntegrable (fun t ↦ ⟪fTilde t - A (U t), c⟫)
      volume (tGrid i) (tGrid (i + 1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hi_le]
    exact hf_cont.inner hc_cont
  have hInt₂ : IntervalIntegrable (fun t ↦ ⟪U' t, c⟫) volume (tGrid i) (tGrid (i + 1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hi_le]
    exact hU'.inner hc_cont
  have hInt_φ : IntervalIntegrable
      (fun t ↦ ⟪fTilde t - A (U t), φ t⟫ - ⟪U' t, φ t⟫)
      volume (tGrid i) (tGrid (i + 1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hi_le]
    exact (hf_cont.inner hφ).sub (hU'.inner hφ)
  have hInt_c : IntervalIntegrable
      (fun t ↦ ⟪fTilde t - A (U t), c⟫ - ⟪U' t, c⟫)
      volume (tGrid i) (tGrid (i + 1)) := hInt₁.sub hInt₂
  have hdiff_eq :
      odeIntervalErrorContribution (fun z t ↦ fTilde t - A z) U U'
          (fun t ↦ φ t - φh t) (tGrid i) (tGrid (i + 1)) =
        odeIntervalErrorContribution (fun z t ↦ fTilde t - A z) U U'
          (fun t ↦ φ t - c) (tGrid i) (tGrid (i + 1)) := by
    rw [odeIntervalErrorContribution_apply, odeIntervalErrorContribution_apply,
      intervalIntegral.integral_of_le hi_le, intervalIntegral.integral_of_le hi_le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [hφh t ht]
  rw [hdiff_eq, odeIntervalErrorContribution_apply, odeIntervalErrorContribution_apply]
  have hpt :
      (fun t ↦ ⟪fTilde t - A (U t), φ t - c⟫ - ⟪U' t, φ t - c⟫) =
        fun t ↦ (⟪fTilde t - A (U t), φ t⟫ - ⟪U' t, φ t⟫) -
          (⟪fTilde t - A (U t), c⟫ - ⟪U' t, c⟫) := by
    funext t
    rw [inner_sub_right, inner_sub_right]
    ring
  rw [hpt, intervalIntegral.integral_sub hInt_φ hInt_c]
  have hOrtho_c : ∫ t in tGrid i..tGrid (i + 1), (⟪fTilde t - A (U t), c⟫ - ⟪U' t, c⟫) = 0 := by
    rw [intervalIntegral.integral_sub hInt₁ hInt₂]
    exact sub_eq_zero.mpr (hU_alt.2 i hi c).symm
  linarith

/-- Non-degenerate intended-domain witness for Theorem 3.2 and its temporal partition
decomposition on `EuclideanSpace ℝ (Fin 1)`: `u'(t) = -u(t)` with exact solution
`u(t) = exp(-t) • e₀`, matched linear approximation `U(t) = (1 - t) • e₀`, backward adjoint
`φ(t) = exp(t - 1) • e₀`, two-subinterval partition `{0, 1/2, 1}`, and nonzero QoI error
`exp (-1)`. -/
theorem ode_standard_error_witness :
    let E := EuclideanSpace ℝ (Fin 1)
    let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
    let f : E → ℝ → E := fun z _ ↦ -z
    let u : ℝ → E := fun t ↦ Real.exp (-t) • e₀
    let U : ℝ → E := fun t ↦ (1 - t) • e₀
    let U' : ℝ → E := fun _ ↦ -e₀
    let φ : ℝ → E := fun t ↦ Real.exp (t - 1) • e₀
    let tGrid : ℕ → ℝ := fun k ↦ (k : ℝ) / 2
    U ≠ u ∧
      IsODEStrongSolutionOn f e₀ 1 u ∧
      U 0 = u 0 ∧
      IsODEAdjointSolutionOn f u U 1 e₀ φ ∧
      odeStandardQoI 1 e₀ u - odeStandardQoI 1 e₀ U = Real.exp (-1) ∧
      odeStandardQoI 1 e₀ u - odeStandardQoI 1 e₀ U ≠ 0 ∧
      odeStandardQoI 1 e₀ u - odeStandardQoI 1 e₀ U =
        ∑ i ∈ Finset.range 2,
          odeIntervalErrorContribution f U U' φ (tGrid i) (tGrid (i + 1)) := by
  intro E e₀ f u U U' φ tGrid
  have hinner : ⟪e₀, e₀⟫ = (1 : ℝ) := by
    dsimp [e₀]
    rw [EuclideanSpace.inner_single_left]
    simp
  have hUneu : U ≠ u := by
    intro h
    have h1 := congrArg (fun g : ℝ → E ↦ ⟪g 1, e₀⟫) h
    simp only [U, u, sub_self, zero_smul, inner_zero_left, inner_smul_left, hinner,
      mul_one] at h1
    exact (Real.exp_pos (-1)).ne h1
  have hu : IsODEStrongSolutionOn f e₀ 1 u := by
    rw [isODEStrongSolutionOn_iff]
    refine ⟨by simp [u], fun t _ ↦ ?_⟩
    have hneg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    simpa [u, f, neg_smul] using hneg.smul_const e₀
  have hU0 : U 0 = u 0 := by simp [U, u]
  have hU : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt U (U' t) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    simpa [U, U', neg_smul] using hlin.smul_const e₀
  have hf_c1 : ∀ t ∈ Icc (0 : ℝ) 1, ContDiff ℝ 1 (fun z : E ↦ f z t) :=
    fun _ _ ↦ contDiff_neg
  have hfU_cont : ContinuousOn (fun t ↦ f (U t) t) (Icc 0 1) :=
    ((continuous_const.sub continuous_id).smul continuous_const).neg.continuousOn
  have hU'_cont : ContinuousOn U' (Icc 0 1) := continuousOn_const
  have hφ : IsODEAdjointSolutionOn f u U 1 e₀ φ := by
    rw [isODEAdjointSolutionOn_iff]
    refine ⟨by simp [φ], fun t _ ↦ ?_⟩
    have hadj : (secantAveragedJacobian f u U t).adjoint = -ContinuousLinearMap.id ℝ E := by
      have hf_eq : f = fun z (_ : ℝ) ↦ (0 : E) - (ContinuousLinearMap.id ℝ E) z := by
        funext z _
        simp [f]
      rw [hf_eq, secantAveragedJacobian_affine (fun _ ↦ (0 : E))
        (ContinuousLinearMap.id ℝ E) u U t, map_neg, ContinuousLinearMap.adjoint_id]
    rw [hadj]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s - 1)) (Real.exp (t - 1)) t := by
      simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).exp
    simpa [φ] using hexp.smul_const e₀
  have hqoi : odeStandardQoI 1 e₀ u - odeStandardQoI 1 e₀ U = Real.exp (-1) := by
    simp only [odeStandardQoI_apply, u, U, inner_smul_left, conj_trivial, hinner, mul_one,
      sub_self, sub_zero]
  have hqoi_ne : odeStandardQoI 1 e₀ u - odeStandardQoI 1 e₀ U ≠ 0 := by
    rw [hqoi]
    exact (Real.exp_pos (-1)).ne'
  have ht0 : tGrid 0 = 0 := by simp [tGrid]
  have ht2 : tGrid 2 = 1 := by norm_num [tGrid]
  have htMono : ∀ i < 2, tGrid i ≤ tGrid (i + 1) := by
    intro i _
    simp only [tGrid, Nat.cast_add, Nat.cast_one]
    linarith
  have hU0' : U 0 = e₀ := by simp [U]
  have hdecomp := ode_temporal_error_decomposition zero_lt_one le_rfl hu hU0' hU hf_c1
    hfU_cont hU'_cont hφ ht0 ht2 htMono
  exact ⟨hUneu, hu, hU0, hφ, hqoi, hqoi_ne, hdecomp⟩

end TimeDependentODE

end Papers.arxiv_2206_02905
