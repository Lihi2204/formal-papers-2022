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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import PaperLib.Probability.MonteCarlo.Multilevel.Allocation
public import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Definitions for Adjoint-based Adaptive Multi-Level Monte Carlo (`arXiv:2206.02905`)

This module defines the variational differential equation problems, quantities of interest (QoIs),
adjoint boundary and final-value problems, elementwise and subinterval error contributions, and
continuous Galerkin finite element spaces studied in Jehanzeb Chaudhry and Zachary Stevens,
*Adjoint-based Adaptive Multi-Level Monte Carlo for Differential Equations* (`arXiv:2206.02905`),
verified under standard Lean axioms.

## Main declarations

- Stationary variational PDEs and standard QoIs:
  `Papers.arxiv_2206_02905.stationaryStandardQoI`,
  `Papers.arxiv_2206_02905.stationaryL2QoI`,
  `Papers.arxiv_2206_02905.IsStationaryVariationalSolution`,
  `Papers.arxiv_2206_02905.IsStationaryAdjointVariationalSolution`,
  `Papers.arxiv_2206_02905.IsFormalAdjointOperator`,
  `Papers.arxiv_2206_02905.stationaryElementErrorContribution`.
- Time-dependent ODEs, standard QoIs, and backward adjoint problems:
  `Papers.arxiv_2206_02905.IsODEStrongSolutionOn`,
  `Papers.arxiv_2206_02905.IsODEWeakSolutionOn`,
  `Papers.arxiv_2206_02905.odeStandardQoI`,
  `Papers.arxiv_2206_02905.secantState`,
  `Papers.arxiv_2206_02905.secantAveragedJacobian`,
  `Papers.arxiv_2206_02905.IsODEAdjointSolutionOn`,
  `Papers.arxiv_2206_02905.IsLinearizedODEAdjointSolutionOn`,
  `Papers.arxiv_2206_02905.odeIntervalErrorContribution`.
- Nonstandard time-to-event QoI:
  `Papers.arxiv_2206_02905.odeEventFunctional`,
  `Papers.arxiv_2206_02905.odeEventTimesAfter`,
  `Papers.arxiv_2206_02905.odeFirstEventTimeAfter`,
  `Papers.arxiv_2206_02905.odeNonstandardQoI`,
  `Papers.arxiv_2206_02905.IsAttainedFirstEventTimeAfter`.
- Continuous Lagrange finite element spaces and Continuous Galerkin formulations:
  `Papers.arxiv_2206_02905.continuousLagrangeFESpace`,
  `Papers.arxiv_2206_02905.IsContinuousGalerkinStationarySolution`,
  `Papers.arxiv_2206_02905.IsContinuousGalerkinODESolution`,
  `Papers.arxiv_2206_02905.IsContinuousGalerkinLinearODESolutionP1`.

## Source correspondence

- `main.tex` (`arXiv:2206.02905`), Section 2:
  reuses `ProbabilityTheory.mcSampleMean`, `ProbabilityTheory.mcSampleBesselVariance`,
  `ProbabilityTheory.mlmcLevelDiff`, `ProbabilityTheory.mlmcEstimator`,
  `ProbabilityTheory.mlmcSplitEstimator`, `ProbabilityTheory.randomMLMCEstimator`,
  `ProbabilityTheory.sampleBias`, `ProbabilityTheory.sampleMSE`,
  `ProbabilityTheory.mlmcTotalCost`, `ProbabilityTheory.mlmcTotalVariance`,
  `ProbabilityTheory.mlmcOptimalSampleCount`, and `ProbabilityTheory.mlmcRatioSampleCount` from
  `PaperLib.Probability.MonteCarlo.Multilevel.{Basic,Allocation}`.
- `main.tex:132-193`:
  `stationaryStandardQoI`, `stationaryL2QoI`, `IsODEStrongSolutionOn`, `odeStandardQoI`,
  `odeEventFunctional`, `odeEventTimesAfter`, `odeFirstEventTimeAfter`, `odeNonstandardQoI`.
- `main.tex:214-311`: `IsStationaryVariationalSolution`, `IsFormalAdjointOperator`,
  `IsStationaryAdjointVariationalSolution`, `stationaryElementErrorContribution`,
  `IsODEWeakSolutionOn`, `secantState`, `secantAveragedJacobian`, `IsODEAdjointSolutionOn`,
  `IsLinearizedODEAdjointSolutionOn`, `odeIntervalErrorContribution`.
- `main.tex:540-565` (Section 5.1, Continuous Galerkin FEM):
  `continuousLagrangeFESpace`, `IsContinuousGalerkinStationarySolution`,
  `IsContinuousGalerkinODESolution`, `IsContinuousGalerkinLinearODESolutionP1`.

## Formalization notes

See `Papers/arxiv_2206_02905/README.md` (`## Formalization Notes`) for documented statement
discrepancies and machine-checked counterexamples.
-/

public section

namespace Papers.arxiv_2206_02905

open MeasureTheory Finset Set
open scoped RealInnerProductSpace

/-! ### 1. Stationary Variational PDEs, Adjoint Operators, and Standard QoIs -/

section StationaryPDE

/-- The standard linear-functional quantity of interest `Q_S(u) = ⟪u, ψ⟫` in a real inner-product
space `H` (such as `L²(Ω)`), pairing the solution embedding `j u` against a weight `ψ ∈ H`. -/
def stationaryStandardQoI {W H : Type*} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : W →ₗ[ℝ] H) (ψ : H) (u : W) : ℝ :=
  ⟪j u, ψ⟫

lemma stationaryStandardQoI_def {W H : Type*} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : W →ₗ[ℝ] H) (ψ : H) :
    stationaryStandardQoI j ψ = fun u ↦ ⟪j u, ψ⟫ := by
  rfl

@[simp, grind =]
lemma stationaryStandardQoI_apply {W H : Type*} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : W →ₗ[ℝ] H) (ψ : H) (u : W) :
    stationaryStandardQoI j ψ u = ⟪j u, ψ⟫ := by
  rfl

/-- Integral form `Q_S(u) = ∫_{x ∈ Ω} ⟪u(x), ψ(x)⟫ dμ(x)` of the stationary standard QoI over a
measurable domain `Ω`. -/
noncomputable def stationaryL2QoI {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure X) (Ω : Set X) (ψ : X → E) (u : X → E) : ℝ :=
  ∫ x in Ω, ⟪u x, ψ x⟫ ∂μ

lemma stationaryL2QoI_def {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure X) (Ω : Set X) (ψ : X → E) :
    stationaryL2QoI μ Ω ψ = fun u ↦ ∫ x in Ω, ⟪u x, ψ x⟫ ∂μ := by
  rfl

@[simp, grind =]
lemma stationaryL2QoI_apply {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure X) (Ω : Set X) (ψ u : X → E) :
    stationaryL2QoI μ Ω ψ u = ∫ x in Ω, ⟪u x, ψ x⟫ ∂μ := by
  rfl

/-- Variational stationary problem: `u ∈ W` satisfies `⟪D₁ u, D₂ v⟫ = ⟪f, j v⟫` for all `v ∈ W`,
where `D₁, D₂ : W →ₗ[ℝ] G` map the trial/test space `W` into a flux inner-product space `G` and
`j : W →ₗ[ℝ] H` embeds `W` into the load/QoI inner-product space `H`. -/
def IsStationaryVariationalSolution {W G H : Type*} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D₁ D₂ : W →ₗ[ℝ] G) (j : W →ₗ[ℝ] H) (f : H) (u : W) : Prop :=
  ∀ v : W, ⟪D₁ u, D₂ v⟫ = ⟪f, j v⟫

lemma isStationaryVariationalSolution_def {W G H : Type*} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D₁ D₂ : W →ₗ[ℝ] G) (j : W →ₗ[ℝ] H) (f : H) (u : W) :
    IsStationaryVariationalSolution D₁ D₂ j f u =
      (∀ v : W, ⟪D₁ u, D₂ v⟫ = ⟪f, j v⟫) := by
  rfl

@[simp, grind =]
lemma isStationaryVariationalSolution_iff {W G H : Type*} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D₁ D₂ : W →ₗ[ℝ] G} {j : W →ₗ[ℝ] H} {f : H} {u : W} :
    IsStationaryVariationalSolution D₁ D₂ j f u ↔
      ∀ v : W, ⟪D₁ u, D₂ v⟫ = ⟪f, j v⟫ := by
  rfl

/-- Formal adjoint relation `⟪z, A v⟫_G = ⟪AStar z, j v⟫_H` for operators pairing `W` between
inner-product spaces `G` and `H`. -/
def IsFormalAdjointOperator {W Z G H : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : W → G) (AStar : Z → H) (zEmb : Z → G) (j : W → H) : Prop :=
  ∀ (z : Z) (v : W), ⟪zEmb z, A v⟫ = ⟪AStar z, j v⟫

lemma isFormalAdjointOperator_def {W Z G H : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : W → G) (AStar : Z → H) (zEmb : Z → G) (j : W → H) :
    IsFormalAdjointOperator A AStar zEmb j =
      (∀ (z : Z) (v : W), ⟪zEmb z, A v⟫ = ⟪AStar z, j v⟫) := by
  rfl

@[simp, grind =]
lemma isFormalAdjointOperator_iff {W Z G H : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : W → G} {AStar : Z → H} {zEmb : Z → G} {j : W → H} :
    IsFormalAdjointOperator A AStar zEmb j ↔
      ∀ (z : Z) (v : W), ⟪zEmb z, A v⟫ = ⟪AStar z, j v⟫ := by
  rfl

/-- Variational adjoint problem corresponding to `D*(φ) + ψ = 0` on `Ω` with homogeneous boundary
conditions `φ ∈ W`: `⟪D₁ w, D₂ φ⟫ + ⟪j w, ψ⟫ = 0` for all test functions `w ∈ W`. -/
def IsStationaryAdjointVariationalSolution {W G H : Type*} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D₁ D₂ : W →ₗ[ℝ] G) (j : W →ₗ[ℝ] H) (ψ : H) (φ : W) : Prop :=
  ∀ w : W, ⟪D₁ w, D₂ φ⟫ + ⟪j w, ψ⟫ = 0

lemma isStationaryAdjointVariationalSolution_def {W G H : Type*} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D₁ D₂ : W →ₗ[ℝ] G) (j : W →ₗ[ℝ] H) (ψ : H) (φ : W) :
    IsStationaryAdjointVariationalSolution D₁ D₂ j ψ φ =
      (∀ w : W, ⟪D₁ w, D₂ φ⟫ + ⟪j w, ψ⟫ = 0) := by
  rfl

@[simp, grind =]
lemma isStationaryAdjointVariationalSolution_iff {W G H : Type*} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D₁ D₂ : W →ₗ[ℝ] G} {j : W →ₗ[ℝ] H} {ψ : H} {φ : W} :
    IsStationaryAdjointVariationalSolution D₁ D₂ j ψ φ ↔
      ∀ w : W, ⟪D₁ w, D₂ φ⟫ + ⟪j w, ψ⟫ = 0 := by
  rfl

/-- Elementwise stationary DWR error contribution
`e_τ = ∫_{x ∈ τ} (⟪d₁U(x), d₂φ(x)⟫ - ⟪f(x), φ(x)⟫) dμ(x)` over a subdomain `τ ⊆ Ω`. -/
noncomputable def stationaryElementErrorContribution {X F E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure X) (d₁U d₂φ : X → F) (f φ : X → E) (τ : Set X) : ℝ :=
  ∫ x in τ, (⟪d₁U x, d₂φ x⟫ - ⟪f x, φ x⟫) ∂μ

lemma stationaryElementErrorContribution_def {X F E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure X) (d₁U d₂φ : X → F) (f φ : X → E) :
    stationaryElementErrorContribution μ d₁U d₂φ f φ =
      fun τ ↦ ∫ x in τ, (⟪d₁U x, d₂φ x⟫ - ⟪f x, φ x⟫) ∂μ := by
  rfl

@[simp, grind =]
lemma stationaryElementErrorContribution_apply {X F E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure X) (d₁U d₂φ : X → F) (f φ : X → E) (τ : Set X) :
    stationaryElementErrorContribution μ d₁U d₂φ f φ τ =
      ∫ x in τ, (⟪d₁U x, d₂φ x⟫ - ⟪f x, φ x⟫) ∂μ := by
  rfl

end StationaryPDE

/-! ### 2. Time-Dependent ODEs, Standard QoIs, and Secant-Linearized Adjoint Problems -/

section TimeDependentODE

/-- Strong initial-value ODE solution on `[0, T]`: `u(0) = u₀` and `u'(t) = f(u(t), t)` for all
`t ∈ [0, T]`. -/
def IsODEStrongSolutionOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ → E) (u₀ : E) (T : ℝ) (u : ℝ → E) : Prop :=
  u 0 = u₀ ∧ ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt u (f (u t) t) t

lemma isODEStrongSolutionOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ → E) (u₀ : E) (T : ℝ) (u : ℝ → E) :
    IsODEStrongSolutionOn f u₀ T u =
      (u 0 = u₀ ∧ ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt u (f (u t) t) t) := by
  rfl

@[simp, grind =]
lemma isODEStrongSolutionOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → E} {u₀ : E} {T : ℝ} {u : ℝ → E} :
    IsODEStrongSolutionOn f u₀ T u ↔
      u 0 = u₀ ∧ ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt u (f (u t) t) t := by
  rfl

/-- Variational (weak) ODE formulation on `[0, T]` with weak derivative `u'`:
`∫_{0}^{T} ⟪u'(t), v(t)⟫ dt = ∫_{0}^{T} ⟪f(u(t), t), v(t)⟫ dt` for every square-integrable test
function `v` on `(0, T]`. -/
def IsODEWeakSolutionOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ → E) (T : ℝ) (u u' : ℝ → E) : Prop :=
  ∀ v : ℝ → E, MemLp v 2 (volume.restrict (Ioc (0 : ℝ) T)) →
    ∫ t in (0 : ℝ)..T, ⟪u' t, v t⟫ = ∫ t in (0 : ℝ)..T, ⟪f (u t) t, v t⟫

lemma isODEWeakSolutionOn_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ → E) (T : ℝ) (u u' : ℝ → E) :
    IsODEWeakSolutionOn f T u u' =
      (∀ v : ℝ → E, MemLp v 2 (volume.restrict (Ioc (0 : ℝ) T)) →
        ∫ t in (0 : ℝ)..T, ⟪u' t, v t⟫ = ∫ t in (0 : ℝ)..T, ⟪f (u t) t, v t⟫) := by
  rfl

@[simp, grind =]
lemma isODEWeakSolutionOn_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ → E} {T : ℝ} {u u' : ℝ → E} :
    IsODEWeakSolutionOn f T u u' ↔
      ∀ v : ℝ → E, MemLp v 2 (volume.restrict (Ioc (0 : ℝ) T)) →
        ∫ t in (0 : ℝ)..T, ⟪u' t, v t⟫ = ∫ t in (0 : ℝ)..T, ⟪f (u t) t, v t⟫ := by
  rfl

/-- Standard point-evaluation QoI `Q_S(u) = ⟪u(t*), ψ⟫` for an ODE trajectory at `t*`. -/
def odeStandardQoI {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (tStar : ℝ) (ψ : E) (u : ℝ → E) : ℝ :=
  ⟪u tStar, ψ⟫

lemma odeStandardQoI_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (tStar : ℝ) (ψ : E) :
    odeStandardQoI tStar ψ = fun u ↦ ⟪u tStar, ψ⟫ := by
  rfl

@[simp, grind =]
lemma odeStandardQoI_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (tStar : ℝ) (ψ : E) (u : ℝ → E) :
    odeStandardQoI tStar ψ u = ⟪u tStar, ψ⟫ := by
  rfl

/-- Convex combination `z(s) = s • u + (1 - s) • U` along the secant segment from `U` to `u`. -/
def secantState {E : Type*} [AddCommGroup E] [Module ℝ E] (u U : E) (s : ℝ) : E :=
  s • u + (1 - s) • U

lemma secantState_def {E : Type*} [AddCommGroup E] [Module ℝ E] (u U : E) :
    secantState u U = fun s ↦ s • u + (1 - s) • U := by
  rfl

@[simp, grind =]
lemma secantState_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (u U : E) (s : ℝ) :
    secantState u U s = s • u + (1 - s) • U := by
  rfl

lemma secantState_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (u U : E) :
    secantState u U 0 = U := by
  simp [secantState_apply]

lemma secantState_one {E : Type*} [AddCommGroup E] [Module ℝ E] (u U : E) :
    secantState u U 1 = u := by
  simp [secantState_apply]

/-- Secant-averaged spatial Fréchet derivative
`\overline{A_{u,U}(t)} = ∫_{0}^{1} D_z f(s u(t) + (1 - s) U(t), t) ds` as a continuous linear
operator `E →L[ℝ] E`. -/
noncomputable def secantAveragedJacobian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ → E) (u U : ℝ → E) (t : ℝ) : E →L[ℝ] E :=
  ∫ s in (0 : ℝ)..1, fderiv ℝ (fun z ↦ f z t) (secantState (u t) (U t) s)

lemma secantAveragedJacobian_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ → E) (u U : ℝ → E) :
    secantAveragedJacobian f u U =
      fun t ↦ ∫ s in (0 : ℝ)..1, fderiv ℝ (fun z ↦ f z t) (secantState (u t) (U t) s) := by
  rfl

@[simp, grind =]
lemma secantAveragedJacobian_apply_op {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ → E) (u U : ℝ → E) (t : ℝ) :
    secantAveragedJacobian f u U t =
      ∫ s in (0 : ℝ)..1, fderiv ℝ (fun z ↦ f z t) (secantState (u t) (U t) s) := by
  rfl

/-- Backward-in-time adjoint problem on `[0, t*]` (`\eqref{eq:std_time_adj}`):
`-φ'(t) = (\overline{A_{u,U}(t)})^* φ(t)` on `[0, t*]` with terminal data `φ(t*) = ψ`, where `^*`
is the Hilbert-space adjoint (`ContinuousLinearMap.adjoint`, i.e. matrix transpose on `ℝ^d`). -/
def IsODEAdjointSolutionOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ → E) (u U : ℝ → E) (tStar : ℝ) (ψ : E) (φ : ℝ → E) : Prop :=
  φ tStar = ψ ∧
    ∀ t ∈ Icc (0 : ℝ) tStar,
      HasDerivAt φ (-((secantAveragedJacobian f u U t).adjoint (φ t))) t

lemma isODEAdjointSolutionOn_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ → E) (u U : ℝ → E) (tStar : ℝ) (ψ : E) (φ : ℝ → E) :
    IsODEAdjointSolutionOn f u U tStar ψ φ =
      (φ tStar = ψ ∧
        ∀ t ∈ Icc (0 : ℝ) tStar,
          HasDerivAt φ (-((secantAveragedJacobian f u U t).adjoint (φ t))) t) := by
  rfl

@[simp, grind =]
lemma isODEAdjointSolutionOn_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ → E} {u U : ℝ → E} {tStar : ℝ} {ψ : E} {φ : ℝ → E} :
    IsODEAdjointSolutionOn f u U tStar ψ φ ↔
      φ tStar = ψ ∧
        ∀ t ∈ Icc (0 : ℝ) tStar,
          HasDerivAt φ (-((secantAveragedJacobian f u U t).adjoint (φ t))) t := by
  rfl

/-- Linearized backward adjoint problem around the computed trajectory `U`, replacing
`\overline{A_{u,U}(t)}` by `D_u f(U(t), t)` (`main.tex:298-301`). -/
def IsLinearizedODEAdjointSolutionOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ → E) (U : ℝ → E) (tStar : ℝ) (ψ : E) (φ : ℝ → E) : Prop :=
  φ tStar = ψ ∧
    ∀ t ∈ Icc (0 : ℝ) tStar,
      HasDerivAt φ (-((fderiv ℝ (fun z ↦ f z t) (U t)).adjoint (φ t))) t

lemma isLinearizedODEAdjointSolutionOn_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ → E) (U : ℝ → E) (tStar : ℝ) (ψ : E) (φ : ℝ → E) :
    IsLinearizedODEAdjointSolutionOn f U tStar ψ φ =
      (φ tStar = ψ ∧
        ∀ t ∈ Icc (0 : ℝ) tStar,
          HasDerivAt φ (-((fderiv ℝ (fun z ↦ f z t) (U t)).adjoint (φ t))) t) := by
  rfl

@[simp, grind =]
lemma isLinearizedODEAdjointSolutionOn_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ → E} {U : ℝ → E} {tStar : ℝ} {ψ : E} {φ : ℝ → E} :
    IsLinearizedODEAdjointSolutionOn f U tStar ψ φ ↔
      φ tStar = ψ ∧
        ∀ t ∈ Icc (0 : ℝ) tStar,
          HasDerivAt φ (-((fderiv ℝ (fun z ↦ f z t) (U t)).adjoint (φ t))) t := by
  rfl

/-- Temporal subinterval error contribution
`e_{(a, b)} = ∫_{a}^{b} (⟪f(U(t), t), φ(t)⟫ - ⟪U'(t), φ(t)⟫) dt` (`\eqref{eq:e_I}`). -/
noncomputable def odeIntervalErrorContribution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → ℝ → E) (U U' φ : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, (⟪f (U t) t, φ t⟫ - ⟪U' t, φ t⟫)

lemma odeIntervalErrorContribution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → ℝ → E) (U U' φ : ℝ → E) :
    odeIntervalErrorContribution f U U' φ =
      fun a b ↦ ∫ t in a..b, (⟪f (U t) t, φ t⟫ - ⟪U' t, φ t⟫) := by
  rfl

@[simp, grind =]
lemma odeIntervalErrorContribution_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → ℝ → E) (U U' φ : ℝ → E) (a b : ℝ) :
    odeIntervalErrorContribution f U U' φ a b =
      ∫ t in a..b, (⟪f (U t) t, φ t⟫ - ⟪U' t, φ t⟫) := by
  rfl

end TimeDependentODE

/-! ### 3. Nonstandard Time-to-Event QoI -/

section NonstandardQoI

/-- Instantaneous linear event functional `G(u; t) = ⟪u(t), ψ⟫` (`\eqref{eq:G}`). -/
def odeEventFunctional {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E) (u : ℝ → E) (t : ℝ) : ℝ :=
  ⟪u t, ψ⟫

lemma odeEventFunctional_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E) (u : ℝ → E) :
    odeEventFunctional ψ u = fun t ↦ ⟪u t, ψ⟫ := by
  rfl

@[simp, grind =]
lemma odeEventFunctional_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E) (u : ℝ → E) (t : ℝ) :
    odeEventFunctional ψ u t = ⟪u t, ψ⟫ := by
  rfl

/-- Set of event occurrence times `{t ∈ (tHat, T] | G(u; t) = R}` strictly after `tHat` up to
`T`. -/
def odeEventTimesAfter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E) (R T : ℝ) (u : ℝ → E) (tHat : ℝ) : Set ℝ :=
  {t ∈ Ioc tHat T | odeEventFunctional ψ u t = R}

lemma odeEventTimesAfter_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E) (R T : ℝ) (u : ℝ → E) (tHat : ℝ) :
    odeEventTimesAfter ψ R T u tHat = {t ∈ Ioc tHat T | odeEventFunctional ψ u t = R} := by
  rfl

@[simp, grind =]
lemma mem_odeEventTimesAfter_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : E} {R T : ℝ} {u : ℝ → E} {tHat t : ℝ} :
    t ∈ odeEventTimesAfter ψ R T u tHat ↔ t ∈ Ioc tHat T ∧ ⟪u t, ψ⟫ = R := by
  rfl

/-- First event time `H(u, tHat) = inf {t ∈ (tHat, T] | G(u; t) = R}` (`\eqref{eq:defn_H}`),
attaining the minimum whenever `{t ∈ (tHat, T] | G(u; t) = R}` is nonempty and closed on `(tHat, T]`
(in particular when `u` is continuous and the infimum is strictly greater than `tHat`). -/
noncomputable def odeFirstEventTimeAfter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E) (R T : ℝ) (u : ℝ → E) (tHat : ℝ) : ℝ :=
  sInf (odeEventTimesAfter ψ R T u tHat)

lemma odeFirstEventTimeAfter_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E) (R T : ℝ) (u : ℝ → E) :
    odeFirstEventTimeAfter ψ R T u = fun tHat ↦ sInf (odeEventTimesAfter ψ R T u tHat) := by
  rfl

@[simp, grind =]
lemma odeFirstEventTimeAfter_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E) (R T : ℝ) (u : ℝ → E) (tHat : ℝ) :
    odeFirstEventTimeAfter ψ R T u tHat = sInf (odeEventTimesAfter ψ R T u tHat) := by
  rfl

/-- Nonstandard time-to-event quantity of interest `Q_{NS}(u) = H(u, tHat)`
(`\eqref{eq:QoI_time_to_event}`). -/
noncomputable def odeNonstandardQoI {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E) (R T tHat : ℝ) (u : ℝ → E) : ℝ :=
  odeFirstEventTimeAfter ψ R T u tHat

lemma odeNonstandardQoI_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E) (R T tHat : ℝ) :
    odeNonstandardQoI ψ R T tHat = fun u ↦ odeFirstEventTimeAfter ψ R T u tHat := by
  rfl

@[simp, grind =]
lemma odeNonstandardQoI_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E) (R T tHat : ℝ) (u : ℝ → E) :
    odeNonstandardQoI ψ R T tHat u = sInf (odeEventTimesAfter ψ R T u tHat) := by
  rfl

/-- Predicate asserting that `tStar` is the minimum time in `(tHat, T]` where `G(u; t) = R`,
guarding `sInf` against empty-set or open-left-endpoint totalization. -/
def IsAttainedFirstEventTimeAfter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E) (R T tHat : ℝ) (u : ℝ → E) (tStar : ℝ) : Prop :=
  tStar ∈ odeEventTimesAfter ψ R T u tHat ∧
    ∀ t ∈ odeEventTimesAfter ψ R T u tHat, tStar ≤ t

lemma isAttainedFirstEventTimeAfter_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E) (R T tHat : ℝ) (u : ℝ → E) (tStar : ℝ) :
    IsAttainedFirstEventTimeAfter ψ R T tHat u tStar =
      (tStar ∈ odeEventTimesAfter ψ R T u tHat ∧
        ∀ t ∈ odeEventTimesAfter ψ R T u tHat, tStar ≤ t) := by
  rfl

@[simp, grind =]
lemma isAttainedFirstEventTimeAfter_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : E} {R T tHat : ℝ} {u : ℝ → E} {tStar : ℝ} :
    IsAttainedFirstEventTimeAfter ψ R T tHat u tStar ↔
      (tStar ∈ Ioc tHat T ∧ ⟪u tStar, ψ⟫ = R) ∧
        ∀ t ∈ Ioc tHat T, ⟪u t, ψ⟫ = R → tStar ≤ t := by
  simp [IsAttainedFirstEventTimeAfter]

/-- When `tStar` attains the minimum of `{t ∈ (tHat, T] | G(u; t) = R}`, `odeNonstandardQoI`
evaluates directly to `tStar`. -/
theorem odeNonstandardQoI_eq_of_isAttained {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ψ : E} {R T tHat : ℝ} {u : ℝ → E} {tStar : ℝ}
    (h : IsAttainedFirstEventTimeAfter ψ R T tHat u tStar) :
    odeNonstandardQoI ψ R T tHat u = tStar := by
  rw [odeNonstandardQoI_apply]
  exact csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨tStar, h.1⟩ h.2 fun w hw ↦ ⟨tStar, h.1, hw⟩

end NonstandardQoI

/-! ### 4. Continuous Lagrange Finite Element Spaces and Continuous Galerkin Formulations -/

section ContinuousGalerkin

/-- Degree-`q` continuous Lagrange finite element space `𝒫_h^q` on a domain `Ω ⊆ E` with mesh
elements `𝒯_h` (`main.tex:545-548`): functions continuous on `Ω` whose restriction to each element
`τ ∈ 𝒯_h` agrees with a polynomial function of total degree at most `q` in
`Module.polyFunSubmodule E q`. -/
def continuousLagrangeFESpace (E : Type*) [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (Ω : Set E) (mesh : Set (Set E)) (q : ℕ) : Submodule ℝ (E → ℝ) where
  carrier := {v : E → ℝ | ContinuousOn v Ω ∧
    ∀ τ ∈ mesh, ∃ p ∈ Module.polyFunSubmodule E q, EqOn v p τ}
  zero_mem' := ⟨continuousOn_const, fun _ _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩⟩
  add_mem' := by
    rintro v₁ v₂ ⟨hc₁, hp₁⟩ ⟨hc₂, hp₂⟩
    refine ⟨hc₁.add hc₂, fun τ hτ ↦ ?_⟩
    obtain ⟨p₁, hp₁m, heq₁⟩ := hp₁ τ hτ
    obtain ⟨p₂, hp₂m, heq₂⟩ := hp₂ τ hτ
    exact ⟨p₁ + p₂, Submodule.add_mem _ hp₁m hp₂m, fun x hx ↦ by simp [heq₁ hx, heq₂ hx]⟩
  smul_mem' := by
    rintro c v ⟨hc, hp⟩
    refine ⟨continuousOn_const.smul hc, fun τ hτ ↦ ?_⟩
    obtain ⟨p, hpm, heq⟩ := hp τ hτ
    exact ⟨c • p, Submodule.smul_mem _ c hpm, fun x hx ↦ by simp [heq hx]⟩

lemma mem_continuousLagrangeFESpace_iff {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] {Ω : Set E} {mesh : Set (Set E)} {q : ℕ} {v : E → ℝ} :
    v ∈ continuousLagrangeFESpace E Ω mesh q ↔
      ContinuousOn v Ω ∧ ∀ τ ∈ mesh, ∃ p ∈ Module.polyFunSubmodule E q, EqOn v p τ := by
  rfl

/-- Stationary Continuous Galerkin finite element formulation on a discrete subspace `V_h ≤ W`
(`main.tex:550-553`): `U ∈ V_h` and `⟪D₁ U, D₂ v⟫ = ⟪f, j v⟫` for all `v ∈ V_h`. -/
def IsContinuousGalerkinStationarySolution {W G H : Type*} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Vh : Submodule ℝ W) (D₁ D₂ : W →ₗ[ℝ] G) (j : W →ₗ[ℝ] H) (f : H) (U : W) : Prop :=
  U ∈ Vh ∧ ∀ v ∈ Vh, ⟪D₁ U, D₂ v⟫ = ⟪f, j v⟫

lemma isContinuousGalerkinStationarySolution_def {W G H : Type*} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Vh : Submodule ℝ W) (D₁ D₂ : W →ₗ[ℝ] G) (j : W →ₗ[ℝ] H) (f : H) (U : W) :
    IsContinuousGalerkinStationarySolution Vh D₁ D₂ j f U =
      (U ∈ Vh ∧ ∀ v ∈ Vh, ⟪D₁ U, D₂ v⟫ = ⟪f, j v⟫) := by
  rfl

@[simp, grind =]
lemma isContinuousGalerkinStationarySolution_iff {W G H : Type*} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Vh : Submodule ℝ W} {D₁ D₂ : W →ₗ[ℝ] G} {j : W →ₗ[ℝ] H} {f : H} {U : W} :
    IsContinuousGalerkinStationarySolution Vh D₁ D₂ j f U ↔
      U ∈ Vh ∧ ∀ v ∈ Vh, ⟪D₁ U, D₂ v⟫ = ⟪f, j v⟫ := by
  rfl

/-- Degree-`q` Continuous Galerkin ODE method (`main.tex:555-558`) on a temporal partition
`tGrid 0 ≤ tGrid 1 ≤ ... ≤ tGrid NStar` for `ℝ^d`-valued trajectories: each component of `U`
belongs to `𝒫_h^q`, and on each subinterval `(t_n, t_{n+1})` the residual is `L²`-orthogonal to
vector-valued polynomials of degree at most `q - 1`. -/
def IsContinuousGalerkinODESolution {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ →
    EuclideanSpace ℝ (Fin d)) (NStar : ℕ) (tGrid : ℕ → ℝ) (q : ℕ)
    (U U' : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i : Fin d, (fun t ↦ (U t).ofLp i) ∈
    continuousLagrangeFESpace ℝ (Icc (tGrid 0) (tGrid NStar))
      {Icc (tGrid n) (tGrid (n + 1)) | n < NStar} q) ∧
  ∀ n < NStar, ∀ v : ℝ → EuclideanSpace ℝ (Fin d),
    (∀ i : Fin d, (fun t ↦ (v t).ofLp i) ∈ Module.polyFunSubmodule ℝ (q - 1)) →
      ∫ t in tGrid n..tGrid (n + 1), ⟪U' t, v t⟫ =
        ∫ t in tGrid n..tGrid (n + 1), ⟪f (U t) t, v t⟫

lemma isContinuousGalerkinODESolution_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ →
    EuclideanSpace ℝ (Fin d)) (NStar : ℕ) (tGrid : ℕ → ℝ) (q : ℕ)
    (U U' : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsContinuousGalerkinODESolution f NStar tGrid q U U' =
      ((∀ i : Fin d, (fun t ↦ (U t).ofLp i) ∈
        continuousLagrangeFESpace ℝ (Icc (tGrid 0) (tGrid NStar))
          {Icc (tGrid n) (tGrid (n + 1)) | n < NStar} q) ∧
      ∀ n < NStar, ∀ v : ℝ → EuclideanSpace ℝ (Fin d),
        (∀ i : Fin d, (fun t ↦ (v t).ofLp i) ∈ Module.polyFunSubmodule ℝ (q - 1)) →
          ∫ t in tGrid n..tGrid (n + 1), ⟪U' t, v t⟫ =
            ∫ t in tGrid n..tGrid (n + 1), ⟪f (U t) t, v t⟫) := by
  rfl

/-- First-order (`q = 1`, piecewise-linear trial, piecewise-constant test) Continuous Galerkin
scheme for the linear ODE `u' = f̃(t) - A u` (`main.tex:560-564`). -/
def IsContinuousGalerkinLinearODESolutionP1 {d : ℕ}
    (fTilde : ℝ → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (NStar : ℕ) (tGrid : ℕ → ℝ) (U U' : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i : Fin d, (fun t ↦ (U t).ofLp i) ∈
    continuousLagrangeFESpace ℝ (Icc (tGrid 0) (tGrid NStar))
      {Icc (tGrid n) (tGrid (n + 1)) | n < NStar} 1) ∧
  ∀ n < NStar, ∀ v : EuclideanSpace ℝ (Fin d),
    ∫ t in tGrid n..tGrid (n + 1), ⟪U' t, v⟫ =
      ∫ t in tGrid n..tGrid (n + 1), ⟪fTilde t - A (U t), v⟫

lemma isContinuousGalerkinLinearODESolutionP1_def {d : ℕ}
    (fTilde : ℝ → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (NStar : ℕ) (tGrid : ℕ → ℝ) (U U' : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsContinuousGalerkinLinearODESolutionP1 fTilde A NStar tGrid U U' =
      ((∀ i : Fin d, (fun t ↦ (U t).ofLp i) ∈
        continuousLagrangeFESpace ℝ (Icc (tGrid 0) (tGrid NStar))
          {Icc (tGrid n) (tGrid (n + 1)) | n < NStar} 1) ∧
      ∀ n < NStar, ∀ v : EuclideanSpace ℝ (Fin d),
        ∫ t in tGrid n..tGrid (n + 1), ⟪U' t, v⟫ =
          ∫ t in tGrid n..tGrid (n + 1), ⟪fTilde t - A (U t), v⟫) := by
  rfl

end ContinuousGalerkin

end Papers.arxiv_2206_02905
