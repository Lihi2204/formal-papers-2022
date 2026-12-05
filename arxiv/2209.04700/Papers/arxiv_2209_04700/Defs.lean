module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Mitsopoulos, Michael Tsamparlis,
   "Quadratic first integrals of constrained autonomous conservative dynamical systems with
   fixed energy", arXiv:2209.04700 (v1), https://arxiv.org/abs/2209.04700, DOI:
   https://doi.org/10.3390/sym14091870. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.ConformalKillingTensor
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration

import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.NondegenerateMetric
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Definitions for Constrained Autonomous Conservative Dynamical Systems and QFIs

Core definitions, smooth time-dependent tensor calculus, curve-differentiation identities,
direct-method PDE system, and the three QFI families of Mitsopoulos and Tsamparlis (2022)
(`arXiv:2209.04700v1`, Sections 1 and 2, equations (1)--(33)), formalized on smooth
finite-dimensional pseudo-Riemannian manifolds `(M, g)` under standard Lean axioms.

## Main declarations
- `IsConservativeTrajectoryOn`, `IsConservativeTrajectory`, `totalEnergyAt`,
  `energyConstraintResidual`, `IsConstrainedTrajectoryOn`, `IsConstrainedTrajectory`: autonomous
  conservative dynamical systems with fixed energy constraint, geodesic specialization (`V = 0`),
  and automatic energy conservation along trajectories.
- `timeDerivOneForm`, `timeDerivBilin`, `IsSmoothTimeDepScalar`, `IsSmoothTimeDepOneForm`,
  `IsSmoothTimeDepBilin`: smooth time-dependent scalars, 1-forms, and `(0, 2)` tensor fields with
  extraction, algebraic closure, spatial differential, and Schwarz mixed-partial commutation.
- `evalQuadraticForm`, `IsConstrainedQFI`, `directResidualCubic`, `IsDirectQFISolution`,
  `IsConservativeTrajectoryOn.hasDerivWithinAt_evalQuadraticForm`,
  `IsDirectQFISolution.isConstrainedQFI`: the direct-method curve derivative identity and
  PDE system.
- `qfiTypeOne`, `IsTypeOneQFICondition`, `qfiTypeTwo`, `IsTypeTwoQFICondition`,
  `qfiExponential`, `IsExponentialQFICondition`: the three independent QFI families of Theorem 1.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2209_04700

/-! ### 1. Constrained Autonomous Conservative Trajectories -/

section Trajectories

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- A curve `γ : ℝ → M` is an **autonomous conservative trajectory** for `(g, V)` on `s` if `s` has
unique derivatives, `γ` is `C²` on `s`, and `D_t γ' = -∇_g V(γ(t))` on `s`. -/
structure IsConservativeTrajectoryOn (V : M → ℝ) (γ : ℝ → M) (s : Set ℝ) : Prop where
  /-- The parameter set has unique derivatives. -/
  uniqueDiffOn : UniqueDiffOn ℝ s
  /-- The trajectory is `C²` on `s`. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s
  /-- Equation of motion `D_t γ' = -∇_g V(γ(t))`. -/
  accel_eq : ∀ t ∈ s,
    accelerationWithin g.leviCivitaConnection γ s t = -lorentzGrad g V (γ t)

/-- An all-time autonomous conservative trajectory (`s = Set.univ`). -/
def IsConservativeTrajectory (V : M → ℝ) (γ : ℝ → M) : Prop :=
  IsConservativeTrajectoryOn g V γ Set.univ

omit [FiniteDimensional ℝ E] in
/-- The **total energy** `(1 / 2) g_x(v, v) + V(x)` at `(x, v) ∈ T M`. -/
def totalEnergyAt (V : M → ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  (1 / 2 : ℝ) * g x v v + V x

omit [FiniteDimensional ℝ E] in
/-- The **energy constraint residual** `g_x(v, v) + 2 (V(x) - E₀)`. -/
def energyConstraintResidual (V : M → ℝ) (E₀ : ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  g x v v + 2 * (V x - E₀)

/-- A curve `γ : ℝ → M` is a **constrained autonomous conservative trajectory** on `s` at fixed
energy level `E₀` if it solves the equations of motion and satisfies `totalEnergyAt = E₀` on `s`. -/
structure IsConstrainedTrajectoryOn (V : M → ℝ) (E₀ : ℝ) (γ : ℝ → M) (s : Set ℝ) : Prop where
  /-- Underlying conservative trajectory. -/
  isConservativeTrajectoryOn : IsConservativeTrajectoryOn g V γ s
  /-- Fixed energy constraint along the trajectory. -/
  energy_eq : ∀ t ∈ s, totalEnergyAt g V (γ t) (curveVelocityWithin I γ s t) = E₀

/-- An all-time constrained autonomous conservative trajectory (`s = Set.univ`). -/
def IsConstrainedTrajectory (V : M → ℝ) (E₀ : ℝ) (γ : ℝ → M) : Prop :=
  IsConstrainedTrajectoryOn g V E₀ γ Set.univ

variable {g} {V : M → ℝ} {E₀ : ℝ} {γ : ℝ → M} {s : Set ℝ}

theorem isConservativeTrajectory_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : M → ℝ) (γ : ℝ → M) :
    IsConservativeTrajectory g V γ = IsConservativeTrajectoryOn g V γ Set.univ := (rfl)

@[simp, grind =] theorem isConservativeTrajectoryOn_univ :
    IsConservativeTrajectoryOn g V γ Set.univ ↔ IsConservativeTrajectory g V γ := Iff.rfl

theorem isConservativeTrajectoryOn_iff :
    IsConservativeTrajectoryOn g V γ s ↔
      UniqueDiffOn ℝ s ∧ ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s ∧
        ∀ t ∈ s, accelerationWithin g.leviCivitaConnection γ s t = -lorentzGrad g V (γ t) :=
  ⟨fun h ↦ ⟨h.uniqueDiffOn, h.contMDiffOn, h.accel_eq⟩, fun ⟨hu, hc, ha⟩ ↦ ⟨hu, hc, ha⟩⟩

theorem isConservativeTrajectoryOn_iff_of_isOpen (hs : IsOpen s) :
    IsConservativeTrajectoryOn g V γ s ↔
      ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s ∧
        ∀ t ∈ s, acceleration g.leviCivitaConnection γ t = -lorentzGrad g V (γ t) := by
  refine ⟨fun h ↦ ⟨h.contMDiffOn, fun t ht ↦ ?_⟩,
    fun ⟨hγ, hacc⟩ ↦ ⟨hs.uniqueDiffOn, hγ, fun t ht ↦ ?_⟩⟩
  · rw [← accelerationWithin_of_mem_nhds g.leviCivitaConnection γ (hs.mem_nhds ht)]
    exact h.accel_eq t ht
  · rw [accelerationWithin_of_mem_nhds g.leviCivitaConnection γ (hs.mem_nhds ht)]
    exact hacc t ht

theorem isConservativeTrajectory_iff :
    IsConservativeTrajectory g V γ ↔
      ContMDiff 𝓘(ℝ, ℝ) I 2 γ ∧
        ∀ t : ℝ, acceleration g.leviCivitaConnection γ t = -lorentzGrad g V (γ t) := by
  rw [← isConservativeTrajectoryOn_univ, isConservativeTrajectoryOn_iff_of_isOpen isOpen_univ,
    contMDiffOn_univ]; simp

theorem isConservativeTrajectoryOn_zero_iff_isPseudoGeodesicCurveOn :
    IsConservativeTrajectoryOn g (0 : M → ℝ) γ s ↔ g.IsPseudoGeodesicCurveOn γ s := by
  have hgrad : lorentzGrad g (0 : M → ℝ) = 0 := lorentzGrad_const g 0
  exact ⟨fun h ↦ ⟨h.uniqueDiffOn, h.contMDiffOn, fun t ht ↦ by simpa [hgrad] using h.accel_eq t ht⟩,
    fun h ↦ ⟨h.uniqueDiffOn, h.contMDiffOn, fun t ht ↦ by
      simpa [hgrad] using h.accelerationWithin_eq_zero t ht⟩⟩

theorem isConservativeTrajectory_zero_iff_isPseudoGeodesicCurve :
    IsConservativeTrajectory g (0 : M → ℝ) γ ↔ g.IsPseudoGeodesicCurve γ := by
  rw [← isConservativeTrajectoryOn_univ, ← g.isPseudoGeodesicCurveOn_univ]
  exact isConservativeTrajectoryOn_zero_iff_isPseudoGeodesicCurveOn

theorem IsConservativeTrajectoryOn.mdifferentiableOn (h : IsConservativeTrajectoryOn g V γ s) :
    MDifferentiableOn 𝓘(ℝ, ℝ) I γ s := h.contMDiffOn.mdifferentiableOn (by norm_num)

theorem IsConservativeTrajectoryOn.continuousOn (h : IsConservativeTrajectoryOn g V γ s) :
    ContinuousOn γ s := h.contMDiffOn.continuousOn

omit [FiniteDimensional ℝ E] in
theorem totalEnergyAt_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (V : M → ℝ) :
    totalEnergyAt g V = fun x v ↦ (1 / 2 : ℝ) * g x v v + V x := (rfl)

omit [FiniteDimensional ℝ E] in
@[simp, grind =] theorem totalEnergyAt_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : M → ℝ) (x : M) (v : TangentSpace I x) :
    totalEnergyAt g V x v = (1 / 2 : ℝ) * g x v v + V x := (rfl)

omit [FiniteDimensional ℝ E] in
theorem energyConstraintResidual_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : M → ℝ) (E₀ : ℝ) :
    energyConstraintResidual g V E₀ = fun x v ↦ g x v v + 2 * (V x - E₀) := (rfl)

omit [FiniteDimensional ℝ E] in
@[simp, grind =] theorem energyConstraintResidual_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (V : M → ℝ) (E₀ : ℝ) (x : M)
    (v : TangentSpace I x) :
    energyConstraintResidual g V E₀ x v = g x v v + 2 * (V x - E₀) := (rfl)

omit [FiniteDimensional ℝ E] in
theorem energyConstraintResidual_eq_zero_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : M → ℝ) (E₀ : ℝ) (x : M) (v : TangentSpace I x) :
    energyConstraintResidual g V E₀ x v = 0 ↔ totalEnergyAt g V x v = E₀ := by
  simp only [energyConstraintResidual_apply, totalEnergyAt_apply]
  constructor <;> intro h <;> linarith

/-- Along any conservative trajectory with smooth potential `V`, the total energy has vanishing
derivative within `s`. -/
theorem IsConservativeTrajectoryOn.hasDerivWithinAt_totalEnergyAt
    (h : IsConservativeTrajectoryOn g V γ s) (hV : ContMDiff I 𝓘(ℝ) ∞ V) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun r ↦ totalEnergyAt g V (γ r) (curveVelocityWithin I γ s r)) 0 s t := by
  have hγt : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t := h.mdifferentiableOn t ht
  have hcoord : DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) γ (curveVelocityWithin I γ s) (γ t)) s t :=
    differentiableWithinAt_sectionCoord_curveVelocityWithin γ h.uniqueDiffOn h.contMDiffOn ht
      (mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hkin := (g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    |>.hasDerivWithinAt_apply_alongCurveWithin hγt hcoord hcoord).const_mul (1 / 2 : ℝ)
  have hpot : HasDerivWithinAt (fun r ↦ V (γ r))
      (mvfderiv I V (γ t) (curveVelocityWithin I γ s t)) s t :=
    hasDerivWithinAt_comp_curve ((hV (γ t)).mdifferentiableAt (by simp))
      (hasMFDerivWithinAt_curveVelocityWithin hγt)
  refine (hkin.add hpot).congr_deriv ?_
  rw [← accelerationWithin_def, h.accel_eq t ht, map_neg, neg_apply, map_neg,
    apply_lorentzGrad_apply, apply_apply_lorentzGrad]; ring

/-- Along any conservative trajectory with smooth potential `V` on a preconnected set `s`, the total
energy is constant. -/
theorem IsConservativeTrajectoryOn.totalEnergyAt_eq_of_isPreconnected
    (h : IsConservativeTrajectoryOn g V γ s) (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hconn : IsPreconnected s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    totalEnergyAt g V (γ t₁) (curveVelocityWithin I γ s t₁) =
      totalEnergyAt g V (γ t₂) (curveVelocityWithin I γ s t₂) :=
  IsPreconnected.eq_of_hasDerivWithinAt_zero hconn
    (fun _ ht ↦ h.hasDerivWithinAt_totalEnergyAt hV ht) ht₁ ht₂

theorem isConstrainedTrajectory_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : M → ℝ) (E₀ : ℝ) (γ : ℝ → M) :
    IsConstrainedTrajectory g V E₀ γ = IsConstrainedTrajectoryOn g V E₀ γ Set.univ := (rfl)

@[simp, grind =] theorem isConstrainedTrajectoryOn_univ :
    IsConstrainedTrajectoryOn g V E₀ γ Set.univ ↔ IsConstrainedTrajectory g V E₀ γ := Iff.rfl

theorem isConstrainedTrajectoryOn_iff :
    IsConstrainedTrajectoryOn g V E₀ γ s ↔
      IsConservativeTrajectoryOn g V γ s ∧
        ∀ t ∈ s, totalEnergyAt g V (γ t) (curveVelocityWithin I γ s t) = E₀ :=
  ⟨fun h ↦ ⟨h.isConservativeTrajectoryOn, h.energy_eq⟩, fun ⟨hc, he⟩ ↦ ⟨hc, he⟩⟩

theorem IsConstrainedTrajectoryOn.energyConstraintResidual_eq_zero
    (h : IsConstrainedTrajectoryOn g V E₀ γ s) {t : ℝ} (ht : t ∈ s) :
    energyConstraintResidual g V E₀ (γ t) (curveVelocityWithin I γ s t) = 0 :=
  (energyConstraintResidual_eq_zero_iff g V E₀ (γ t) (curveVelocityWithin I γ s t)).2
    (h.energy_eq t ht)

end Trajectories

/-! ### 2. Time-Dependent Smooth Tensors and Time Derivatives -/

section TimeDependentTensors

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A time-dependent scalar field `K₀ : ℝ → M → ℝ` is jointly `C^∞` on `ℝ × M`. -/
def IsSmoothTimeDepScalar (K₀ : ℝ → M → ℝ) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M ↦ K₀ p.1 p.2)

theorem isSmoothTimeDepScalar_def (K₀ : ℝ → M → ℝ) :
    IsSmoothTimeDepScalar (I := I) K₀ =
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M ↦ K₀ p.1 p.2) := (rfl)

@[simp, grind =] theorem isSmoothTimeDepScalar_iff (K₀ : ℝ → M → ℝ) :
    IsSmoothTimeDepScalar (I := I) K₀ ↔
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M ↦ K₀ p.1 p.2) := Iff.rfl

section BundleTimeDep

variable [IsManifold I ∞ M]

/-- Partial time derivative `K_{a,t}` of a time-dependent 1-form via the local trivialization at
`x` (canonical and trivialization-independent for smooth families). -/
def timeDerivOneForm (K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (t : ℝ) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  let e := trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
  e.symmL ℝ x (deriv (fun τ ↦ (e ⟨x, K₁ τ x⟩).2) t)

/-- Partial time derivative `K_{ab,t}` of a time-dependent `(0, 2)` tensor field via the local
trivialization at `x` (canonical and trivialization-independent for smooth families). -/
def timeDerivBilin (K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (t : ℝ) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let e := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
  e.symmL ℝ x (deriv (fun τ ↦ (e ⟨x, K₂ τ x⟩).2) t)

/-- A time-dependent 1-form `K₁` is jointly `C^∞` on `ℝ × M` via local bundle trivializations. -/
def IsSmoothTimeDepOneForm (K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ x₀ : M, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E →L[ℝ] ℝ) ∞
    (fun p : ℝ × M ↦ (trivializationAt (E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀ ⟨p.2, K₁ p.1 p.2⟩).2)
    (Set.univ ×ˢ (trivializationAt (E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀).baseSet)

/-- A time-dependent `(0, 2)` tensor field `K₂` is jointly `C^∞` on `ℝ × M` via local bundle
trivializations. -/
def IsSmoothTimeDepBilin
    (K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ x₀ : M, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
    (fun p : ℝ × M ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀ ⟨p.2, K₂ p.1 p.2⟩).2)
    (Set.univ ×ˢ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀).baseSet)

theorem timeDerivOneForm_def (K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    timeDerivOneForm (I := I) K₁ = fun t x ↦
      let e := trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
      e.symmL ℝ x (deriv (fun τ ↦ (e ⟨x, K₁ τ x⟩).2) t) := (rfl)

theorem timeDerivBilin_def
    (K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    timeDerivBilin (I := I) K₂ = fun t x ↦
      let e := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
      e.symmL ℝ x (deriv (fun τ ↦ (e ⟨x, K₂ τ x⟩).2) t) := (rfl)

theorem isSmoothTimeDepOneForm_def (K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsSmoothTimeDepOneForm (I := I) K₁ =
      ∀ x₀ : M, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E →L[ℝ] ℝ) ∞
        (fun p : ℝ × M ↦ (trivializationAt (E →L[ℝ] ℝ)
          (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀ ⟨p.2, K₁ p.1 p.2⟩).2)
        (Set.univ ×ˢ (trivializationAt (E →L[ℝ] ℝ)
          (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀).baseSet) := (rfl)

theorem isSmoothTimeDepBilin_def
    (K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsSmoothTimeDepBilin (I := I) K₂ =
      ∀ x₀ : M, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
        (fun p : ℝ × M ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀
            ⟨p.2, K₂ p.1 p.2⟩).2)
        (Set.univ ×ˢ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀).baseSet) := (rfl)

private theorem contMDiffOn_deriv_fst_of_contMDiffOn
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × M → W} {u : Set M} (hu : IsOpen u)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, W) ∞ F (Set.univ ×ˢ u)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, W) ∞ (fun p : ℝ × M ↦ deriv (fun τ ↦ F (τ, p.2)) p.1)
      (Set.univ ×ˢ u) := by
  have hopen : IsOpen (Set.univ ×ˢ u : Set (ℝ × M)) := (isOpen_univ (X := ℝ)).prod hu
  have hclock : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun s : ℝ ↦ (⟨s, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have hunit : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
      (fun q : ℝ × M ↦ (⟨q, ((1 : ℝ), (0 : E))⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I) (M' := M)).comp
      ((hclock.comp contMDiff_fst).prodMk
        ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).comp contMDiff_snd))
  intro p hp
  have hFat : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, W) ∞ F p := hF.contMDiffAt (hopen.mem_nhds hp)
  have htan : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, W).tangent ∞
      (fun q ↦ tangentMap (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, W) F (⟨q, ((1 : ℝ), (0 : E))⟩)) p :=
    (hFat.contMDiffAt_tangentMap (X := ⟨p, ((1 : ℝ), (0 : E))⟩) (by simp)).comp p (hunit p)
  have hsnd : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, W) ∞
      (fun q ↦ mvfderiv (𝓘(ℝ, ℝ).prod I) F q ((1 : ℝ), (0 : E))) p :=
    (contMDiffAt_totalSpace_iff.mp htan).2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by
        simp [tangentMap, mvfderiv, trivializationAt_model_space_apply]; rfl)
  refine (hsnd.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hopen.mem_nhds hp] with q hq
  have hqdiff : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, W) F q :=
    (hF.contMDiffAt (hopen.mem_nhds hq)).mdifferentiableAt (by simp)
  have hcur : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun τ ↦ (τ, q.2)) q.1
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), (0 : E))) := by
    have heq : (1 : ℝ →L[ℝ] ℝ).prod (0 : ℝ →L[ℝ] TangentSpace I q.2) =
        (1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), (0 : E)) :=
      ContinuousLinearMap.ext fun r ↦ by
        change (r, (0 : E)) = r • ((1 : ℝ), (0 : E)); simp
    exact heq ▸ (hasMFDerivAt_id q.1).prodMk (hasMFDerivAt_const q.2 q.1)
  exact (hasDerivAt_comp_curve hqdiff hcur).deriv

section GenericBundle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

private abbrev SmoothTD (K : ℝ → Π x : M, V x) : Prop :=
  ∀ x₀ : M, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) ∞
    (fun p : ℝ × M ↦ (trivializationAt F V x₀ ⟨p.2, K p.1 p.2⟩).2)
    (Set.univ ×ˢ (trivializationAt F V x₀).baseSet)

omit [IsManifold I ∞ M] in
private theorem smoothTD_iff_contMDiff (K : ℝ → Π x : M, V x) :
    SmoothTD (I := I) (F := F) K ↔
      ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F)) ∞
        (fun p : ℝ × M ↦ TotalSpace.mk' F (E := V) p.2 (K p.1 p.2)) := by
  refine ⟨fun h p ↦ ?_, fun h x₀ ↦ ?_⟩
  · let e := trivializationAt F V p.2
    have hopen : IsOpen (Set.univ ×ˢ e.baseSet : Set (ℝ × M)) :=
      (isOpen_univ (X := ℝ)).prod e.open_baseSet
    rw [contMDiffAt_totalSpace_iff]
    exact ⟨contMDiffAt_snd,
      (h p.2).contMDiffAt (hopen.mem_nhds ⟨mem_univ _, mem_baseSet_trivializationAt F V p.2⟩)⟩
  · let e := trivializationAt F V x₀
    exact ((e.contMDiffOn_iff (s := Set.univ ×ˢ e.baseSet) fun p hp ↦ by
      simpa [e, Trivialization.mem_source] using hp.2).1 h.contMDiffOn).2

omit [IsManifold I ∞ M] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] in
private theorem smoothTD_contDiff_at {K : ℝ → Π x : M, V x}
    (h : SmoothTD (I := I) (F := F) K) (x : M) :
    ContDiff ℝ ∞ (fun t ↦ (trivializationAt F V x ⟨x, K t x⟩).2) := by
  let e := trivializationAt F V x
  have hopen : IsOpen (Set.univ ×ˢ e.baseSet : Set (ℝ × M)) :=
    (isOpen_univ (X := ℝ)).prod e.open_baseSet
  exact contMDiff_iff_contDiff.mp fun t ↦
    ((h x).contMDiffAt (hopen.mem_nhds ⟨mem_univ t, mem_baseSet_trivializationAt F V x⟩)).comp t
      (contMDiffAt_id.prodMk contMDiffAt_const)

omit [ContMDiffVectorBundle ∞ F V I] in
private theorem smoothTD_timeDeriv {K : ℝ → Π x : M, V x}
    (h : SmoothTD (I := I) (F := F) K) :
    SmoothTD (I := I) (F := F) (fun t x ↦
      let e := trivializationAt F V x
      e.symmL ℝ x (deriv (fun τ ↦ (e ⟨x, K τ x⟩).2) t)) := by
  intro x₀
  let e₀ := trivializationAt F V x₀
  refine (contMDiffOn_deriv_fst_of_contMDiffOn e₀.open_baseSet (h x₀)).congr fun p hp ↦ ?_
  let e := trivializationAt F V p.2
  have hp2 : p.2 ∈ e.baseSet := mem_baseSet_trivializationAt F V p.2
  let T : F →L[ℝ] F := (e₀.continuousLinearMapAt ℝ p.2).comp (e.symmL ℝ p.2)
  have hdiff : DifferentiableAt ℝ (fun τ ↦ (e ⟨p.2, K τ p.2⟩).2) p.1 :=
    ((smoothTD_contDiff_at h p.2).contDiffAt).differentiableAt (by simp)
  have hT := T.hasFDerivAt.comp_hasDerivAt p.1 hdiff.hasDerivAt
  have hEq : (⇑T ∘ fun τ ↦ (e ⟨p.2, K τ p.2⟩).2) = fun τ ↦ (e₀ ⟨p.2, K τ p.2⟩).2 := by
    funext τ
    change e₀.continuousLinearMapAt ℝ p.2 (e.symmL ℝ p.2 (e ⟨p.2, K τ p.2⟩).2) = _
    rw [e.symmL_apply hp2, e.symm_apply_apply_mk hp2,
      e₀.continuousLinearMapAt_apply_of_mem ℝ hp.2 (K τ p.2)]
  rw [hEq] at hT
  have hlhs : (e₀ ⟨p.2, e.symmL ℝ p.2 (deriv (fun τ ↦ (e ⟨p.2, K τ p.2⟩).2) p.1)⟩).2 =
      T (deriv (fun τ ↦ (e ⟨p.2, K τ p.2⟩).2) p.1) := by
    rw [← e₀.continuousLinearMapAt_apply_of_mem ℝ hp.2]; rfl
  exact hlhs.trans hT.deriv.symm

omit [IsManifold I ∞ M] in
private theorem smoothTD_smul_time {φ : ℝ → ℝ} {α : Π x : M, V x}
    (hφ : ContDiff ℝ ∞ φ)
    (hα : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F (E := V) x (α x))) :
    SmoothTD (I := I) (F := F) (fun t x ↦ φ t • α x) := by
  have hα' : SmoothTD (I := I) (F := F) (fun _ ↦ α) :=
    (smoothTD_iff_contMDiff _).2 (hα.comp contMDiff_snd)
  intro x₀; let e := trivializationAt F V x₀
  refine ((hφ.contMDiff.comp contMDiff_fst).contMDiffOn.smul (hα' x₀)).congr fun p hp ↦ ?_
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hp.2, map_smul,
    e.continuousLinearMapAt_apply_of_mem ℝ hp.2]; rfl

omit [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I] in
private theorem smoothTD_neg {K : ℝ → Π x : M, V x} (h : SmoothTD (I := I) (F := F) K) :
    SmoothTD (I := I) (F := F) (fun t x ↦ -K t x) := fun x₀ ↦ by
  let e := trivializationAt F V x₀
  refine (h x₀).neg.congr fun p hp ↦ ?_
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hp.2, map_neg,
    e.continuousLinearMapAt_apply_of_mem ℝ hp.2]

omit [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I] in
private theorem smoothTD_add {K K' : ℝ → Π x : M, V x}
    (h₁ : SmoothTD (I := I) (F := F) K) (h₂ : SmoothTD (I := I) (F := F) K') :
    SmoothTD (I := I) (F := F) (fun t x ↦ K t x + K' t x) := fun x₀ ↦ by
  let e := trivializationAt F V x₀
  refine ((h₁ x₀).add (h₂ x₀)).congr fun p hp ↦ ?_
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hp.2, map_add,
    e.continuousLinearMapAt_apply_of_mem ℝ hp.2, e.continuousLinearMapAt_apply_of_mem ℝ hp.2]; rfl

omit [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I] in
private theorem smoothTD_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → Π x : M, V x}
    (hf : ∀ i ∈ s, SmoothTD (I := I) (F := F) (f i)) :
    SmoothTD (I := I) (F := F) (fun t x ↦ ∑ i ∈ s, f i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x₀; let e := trivializationAt F V x₀
    refine (contMDiffOn_const (c := (0 : F))).congr fun p hp ↦ ?_
    simp only [Finset.sum_empty]
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hp.2, map_zero]
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := smoothTD_add (F := F) h1 h2
    simpa only [Finset.sum_insert ha] using hadd

end GenericBundle

/-- Characterization of `IsSmoothTimeDepOneForm` as a smooth section along `ℝ × M → M`. -/
theorem isSmoothTimeDepOneForm_iff_contMDiff (K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsSmoothTimeDepOneForm (I := I) K₁ ↔
      ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) p.2 (K₁ p.1 p.2)) :=
  smoothTD_iff_contMDiff (I := I) (F := E →L[ℝ] ℝ)
    (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) K₁

/-- Characterization of `IsSmoothTimeDepBilin` as a smooth section along `ℝ × M → M`. -/
theorem isSmoothTimeDepBilin_iff_contMDiff
    (K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsSmoothTimeDepBilin (I := I) K₂ ↔
      ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) p.2 (K₂ p.1 p.2)) :=
  smoothTD_iff_contMDiff (I := I) (F := E →L[ℝ] E →L[ℝ] ℝ)
    (V := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) K₂

end BundleTimeDep

section TimeDerivApply

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

theorem timeDerivOneForm_apply {K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ} {t : ℝ} {x : M}
    (hK₁ : DifferentiableAt ℝ (fun τ ↦ (trivializationAt (E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x ⟨x, K₁ τ x⟩).2) t) (u : TangentSpace I x) :
    timeDerivOneForm (I := I) K₁ t x u = deriv (fun τ ↦ K₁ τ x u) t := by
  let e := trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x
  let Φ : (E →L[ℝ] ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun L ↦ e.symmL ℝ x L u, map_add' := fun _ _ ↦ by simp,
      map_smul' := fun _ _ ↦ by simp }
  have hΦ := Φ.hasFDerivAt.comp_hasDerivAt t hK₁.hasDerivAt
  have hfun : (⇑Φ ∘ fun τ ↦ (e ⟨x, K₁ τ x⟩).2) = fun τ ↦ K₁ τ x u := funext fun τ ↦ by
    change e.symmL ℝ x (e ⟨x, K₁ τ x⟩).2 u = K₁ τ x u
    rw [e.symmL_apply hx, e.symm_apply_apply_mk hx]
  rw [hfun] at hΦ; exact hΦ.deriv.symm

theorem timeDerivBilin_apply
    {K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {t : ℝ} {x : M}
    (hK₂ : DifferentiableAt ℝ (fun τ ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x ⟨x, K₂ τ x⟩).2) t)
    (u v : TangentSpace I x) :
    timeDerivBilin (I := I) K₂ t x u v = deriv (fun τ ↦ K₂ τ x u v) t := by
  let e := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x
  let Φ : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun L ↦ e.symmL ℝ x L u v, map_add' := fun _ _ ↦ by simp,
      map_smul' := fun _ _ ↦ by simp }
  have hΦ := Φ.hasFDerivAt.comp_hasDerivAt t hK₂.hasDerivAt
  have hfun : (⇑Φ ∘ fun τ ↦ (e ⟨x, K₂ τ x⟩).2) = fun τ ↦ K₂ τ x u v := funext fun τ ↦ by
    change e.symmL ℝ x (e ⟨x, K₂ τ x⟩).2 u v = K₂ τ x u v
    rw [e.symmL_apply hx, e.symm_apply_apply_mk hx]
  rw [hfun] at hΦ; exact hΦ.deriv.symm

end TimeDerivApply

/-! #### Scalar, 1-Form, and Bilinear Tensor Extraction and Closure -/

namespace IsSmoothTimeDepScalar
variable {K₀ K₀' : ℝ → M → ℝ}
theorem contMDiff_at (h : IsSmoothTimeDepScalar (I := I) K₀) (t : ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ (K₀ t) := h.comp (contMDiff_const.prodMk contMDiff_id)
theorem contDiff_at (h : IsSmoothTimeDepScalar (I := I) K₀) (x : M) :
    ContDiff ℝ ∞ (fun t ↦ K₀ t x) :=
  contMDiff_iff_contDiff.mp (h.comp (contMDiff_id.prodMk contMDiff_const))
theorem differentiableAt (h : IsSmoothTimeDepScalar (I := I) K₀) (x : M) (t : ℝ) :
    DifferentiableAt ℝ (fun τ ↦ K₀ τ x) t :=
  ((h.contDiff_at x).contDiffAt).differentiableAt (by simp)
theorem const {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    IsSmoothTimeDepScalar (I := I) (fun _ ↦ f) := hf.comp contMDiff_snd
theorem smul_time {φ : ℝ → ℝ} {f : M → ℝ} (hφ : ContDiff ℝ ∞ φ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    IsSmoothTimeDepScalar (I := I) (fun t x ↦ φ t * f x) :=
  (hφ.contMDiff.comp contMDiff_fst).mul (hf.comp contMDiff_snd)
theorem zero : IsSmoothTimeDepScalar (I := I) (M := M) (fun _ _ ↦ (0 : ℝ)) := contMDiff_const
theorem neg (h : IsSmoothTimeDepScalar (I := I) K₀) :
    IsSmoothTimeDepScalar (I := I) (fun t x ↦ -K₀ t x) := ContMDiff.neg h
theorem add (h₁ : IsSmoothTimeDepScalar (I := I) K₀) (h₂ : IsSmoothTimeDepScalar (I := I) K₀') :
    IsSmoothTimeDepScalar (I := I) (fun t x ↦ K₀ t x + K₀' t x) := ContMDiff.add h₁ h₂
theorem sub (h₁ : IsSmoothTimeDepScalar (I := I) K₀) (h₂ : IsSmoothTimeDepScalar (I := I) K₀') :
    IsSmoothTimeDepScalar (I := I) (fun t x ↦ K₀ t x - K₀' t x) := ContMDiff.sub h₁ h₂
theorem finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → M → ℝ}
    (hf : ∀ i ∈ s, IsSmoothTimeDepScalar (I := I) (f i)) :
    IsSmoothTimeDepScalar (I := I) (fun t x ↦ ∑ i ∈ s, f i t x) := ContMDiff.sum fun i hi ↦ hf i hi

variable [IsManifold I ∞ M]
theorem timeDeriv (h : IsSmoothTimeDepScalar (I := I) K₀) :
    IsSmoothTimeDepScalar (I := I) (fun t x ↦ deriv (fun τ ↦ K₀ τ x) t) := by
  rw [isSmoothTimeDepScalar_iff, ← contMDiffOn_univ, ← Set.univ_prod_univ]
  exact contMDiffOn_deriv_fst_of_contMDiffOn (I := I) (F := fun p : ℝ × M ↦ K₀ p.1 p.2)
    isOpen_univ (Set.univ_prod_univ ▸ contMDiffOn_univ.2 h)
/-- Schwarz mixed-partial commutation between `∂_t` and the spatial differential `d_x`. -/
theorem deriv_mvfderiv_comm (h : IsSmoothTimeDepScalar (I := I) K₀) (t : ℝ) (x : M)
    (u : TangentSpace I x) :
    deriv (fun τ ↦ _root_.mvfderiv I (K₀ τ) x u) t =
      _root_.mvfderiv I (fun y ↦ deriv (fun τ ↦ K₀ τ y) t) x u :=
  (hasDerivAt_mvfderiv_apply ((h (t, x)).of_le (by simp)) u).deriv
/-- The spatial exterior derivative `d(K₀ t)` is a smooth time-dependent 1-form. -/
theorem mvfderiv [FiniteDimensional ℝ E] (h : IsSmoothTimeDepScalar (I := I) K₀) :
    IsSmoothTimeDepOneForm (I := I) (fun t y ↦ _root_.mvfderiv I (K₀ t) y) := by
  rw [isSmoothTimeDepOneForm_iff_contMDiff]
  refine (TauCeti.contMDiff_hom_bundle_prod_iff (IP := 𝓘(ℝ, ℝ)) (IB := I)
    (F₁ := E) (E₁ := TangentSpace I) (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ)
    (ϕ := fun q : ℝ × M ↦ _root_.mvfderiv I (K₀ q.1) q.2)).2 ?_
  have hzero : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun s : ℝ ↦ (⟨s, (0 : TangentSpace 𝓘(ℝ, ℝ) s)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)
  let hlift : ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) (𝓘(ℝ, ℝ).prod I).tangent ∞
      (fun p : ℝ × TangentBundle I M ↦
        (equivTangentBundleProd (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I) (M' := M)).symm
          (⟨p.1, (0 : TangentSpace 𝓘(ℝ, ℝ) p.1)⟩, p.2)) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I) (M' := M)).comp
      ((hzero.comp contMDiff_fst).prodMk contMDiff_snd)
  have hK₀' : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun r : ℝ × M ↦ K₀ r.1 r.2) := h
  have htan := (hK₀'.contMDiff_tangentMap (m := ∞) (by simp)).comp hlift
  intro p
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨(contMDiffAt_proj (TangentSpace I)).comp p contMDiffAt_snd, ?_⟩
  have hsnd : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ) ∞
      (fun q : ℝ × TangentBundle I M ↦
        (tangentMap (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (fun r : ℝ × M ↦ K₀ r.1 r.2)
          ((equivTangentBundleProd (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I) (M' := M)).symm
            (⟨q.1, (0 : TangentSpace 𝓘(ℝ, ℝ) q.1)⟩, q.2))).2) p :=
    (contMDiffAt_totalSpace_iff.mp (htan p)).2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by simp [trivializationAt_model_space_apply]; rfl)
  refine hsnd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
  have hdiff : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (fun r : ℝ × M ↦ K₀ r.1 r.2)
      (q.1, q.2.proj) := (h (q.1, q.2.proj)).mdifferentiableAt (by simp)
  have hcomp : HasMFDerivAt I 𝓘(ℝ) (K₀ q.1) q.2.proj
      ((mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (fun r : ℝ × M ↦ K₀ r.1 r.2) (q.1, q.2.proj)).comp
        (ContinuousLinearMap.inr ℝ ℝ (TangentSpace I q.2.proj))) :=
    hdiff.hasMFDerivAt.comp q.2.proj ((hasMFDerivAt_const q.1 q.2.proj).prodMk
      (hasMFDerivAt_id q.2.proj))
  have hmv : _root_.mvfderiv I (K₀ q.1) q.2.proj q.2.2 =
      mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (fun r : ℝ × M ↦ K₀ r.1 r.2) (q.1, q.2.proj)
        ((0 : TangentSpace 𝓘(ℝ, ℝ) q.1), q.2.2) := by rw [_root_.mvfderiv, hcomp.mfderiv]; rfl
  simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply,
    tangentMap]
  rw [hmv]
  rfl
end IsSmoothTimeDepScalar

namespace IsSmoothTimeDepOneForm
variable [IsManifold I ∞ M] {K₁ K₁' : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
theorem contMDiff_at (h : IsSmoothTimeDepOneForm (I := I) K₁) (t : ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (K₁ t x)) :=
  ((isSmoothTimeDepOneForm_iff_contMDiff K₁).1 h).comp (contMDiff_const.prodMk contMDiff_id)
theorem contDiff_at (h : IsSmoothTimeDepOneForm (I := I) K₁) (x : M) :
    ContDiff ℝ ∞ (fun t ↦ (trivializationAt (E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x ⟨x, K₁ t x⟩).2) :=
  smoothTD_contDiff_at (F := E →L[ℝ] ℝ) (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) h x
theorem differentiableAt (h : IsSmoothTimeDepOneForm (I := I) K₁) (x : M) (t : ℝ) :
    DifferentiableAt ℝ (fun τ ↦ (trivializationAt (E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x ⟨x, K₁ τ x⟩).2) t :=
  ((h.contDiff_at x).contDiffAt).differentiableAt (by simp)
theorem timeDeriv_apply [FiniteDimensional ℝ E] (h : IsSmoothTimeDepOneForm (I := I) K₁)
    (t : ℝ) (x : M) (u : TangentSpace I x) :
    timeDerivOneForm (I := I) K₁ t x u = deriv (fun τ ↦ K₁ τ x u) t :=
  timeDerivOneForm_apply (h.differentiableAt x t) u
theorem timeDeriv (h : IsSmoothTimeDepOneForm (I := I) K₁) :
    IsSmoothTimeDepOneForm (I := I) (timeDerivOneForm (I := I) K₁) :=
  smoothTD_timeDeriv (F := E →L[ℝ] ℝ) (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) h
theorem const {α : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (α x))) :
    IsSmoothTimeDepOneForm (I := I) (fun _ ↦ α) :=
  (isSmoothTimeDepOneForm_iff_contMDiff _).2 (hα.comp contMDiff_snd)
theorem smul_time {φ : ℝ → ℝ} {α : (x : M) → TangentSpace I x →L[ℝ] ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (α x))) :
    IsSmoothTimeDepOneForm (I := I) (fun t x ↦ φ t • α x) :=
  smoothTD_smul_time (F := E →L[ℝ] ℝ) (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) hφ hα
theorem zero : IsSmoothTimeDepOneForm (I := I) (M := M)
    (fun _ _ ↦ (0 : TangentSpace I _ →L[ℝ] ℝ)) :=
  const (Bundle.contMDiff_zeroSection ℝ (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ))
theorem neg (h : IsSmoothTimeDepOneForm (I := I) K₁) :
    IsSmoothTimeDepOneForm (I := I) (fun t x ↦ -K₁ t x) :=
  smoothTD_neg (F := E →L[ℝ] ℝ) (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) h
theorem add (h₁ : IsSmoothTimeDepOneForm (I := I) K₁) (h₂ : IsSmoothTimeDepOneForm (I := I) K₁') :
    IsSmoothTimeDepOneForm (I := I) (fun t x ↦ K₁ t x + K₁' t x) :=
  smoothTD_add (F := E →L[ℝ] ℝ) (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) h₁ h₂
theorem sub (h₁ : IsSmoothTimeDepOneForm (I := I) K₁) (h₂ : IsSmoothTimeDepOneForm (I := I) K₁') :
    IsSmoothTimeDepOneForm (I := I) (fun t x ↦ K₁ t x - K₁' t x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg
theorem finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hf : ∀ i ∈ s, IsSmoothTimeDepOneForm (I := I) (f i)) :
    IsSmoothTimeDepOneForm (I := I) (fun t x ↦ ∑ i ∈ s, f i t x) :=
  smoothTD_finset_sum (F := E →L[ℝ] ℝ) (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) s hf
end IsSmoothTimeDepOneForm

namespace IsSmoothTimeDepBilin
variable [IsManifold I ∞ M]
  {K₂ K₂' : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
theorem contMDiff_at (h : IsSmoothTimeDepBilin (I := I) K₂) (t : ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (K₂ t x)) :=
  ((isSmoothTimeDepBilin_iff_contMDiff K₂).1 h).comp (contMDiff_const.prodMk contMDiff_id)
theorem contDiff_at (h : IsSmoothTimeDepBilin (I := I) K₂) (x : M) :
    ContDiff ℝ ∞ (fun t ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x ⟨x, K₂ t x⟩).2) :=
  smoothTD_contDiff_at (F := E →L[ℝ] E →L[ℝ] ℝ)
    (V := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) h x
theorem differentiableAt (h : IsSmoothTimeDepBilin (I := I) K₂) (x : M) (t : ℝ) :
    DifferentiableAt ℝ (fun τ ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x ⟨x, K₂ τ x⟩).2) t :=
  ((h.contDiff_at x).contDiffAt).differentiableAt (by simp)
theorem timeDeriv_apply [FiniteDimensional ℝ E] (h : IsSmoothTimeDepBilin (I := I) K₂)
    (t : ℝ) (x : M) (u v : TangentSpace I x) :
    timeDerivBilin (I := I) K₂ t x u v = deriv (fun τ ↦ K₂ τ x u v) t :=
  timeDerivBilin_apply (h.differentiableAt x t) u v
theorem timeDeriv (h : IsSmoothTimeDepBilin (I := I) K₂) :
    IsSmoothTimeDepBilin (I := I) (timeDerivBilin (I := I) K₂) :=
  smoothTD_timeDeriv (F := E →L[ℝ] E →L[ℝ] ℝ)
    (V := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) h
theorem const {B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (B x))) :
    IsSmoothTimeDepBilin (I := I) (fun _ ↦ B) :=
  (isSmoothTimeDepBilin_iff_contMDiff _).2 (hB.comp contMDiff_snd)
theorem smul_time {φ : ℝ → ℝ}
    {B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (B x))) :
    IsSmoothTimeDepBilin (I := I) (fun t x ↦ φ t • B x) :=
  smoothTD_smul_time (F := E →L[ℝ] E →L[ℝ] ℝ)
    (V := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) hφ hB
theorem zero : IsSmoothTimeDepBilin (I := I) (M := M)
    (fun _ _ ↦ (0 : TangentSpace I _ →L[ℝ] TangentSpace I _ →L[ℝ] ℝ)) :=
  const (Bundle.contMDiff_zeroSection ℝ
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))
theorem neg (h : IsSmoothTimeDepBilin (I := I) K₂) :
    IsSmoothTimeDepBilin (I := I) (fun t x ↦ -K₂ t x) :=
  smoothTD_neg (F := E →L[ℝ] E →L[ℝ] ℝ)
    (V := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) h
theorem add (h₁ : IsSmoothTimeDepBilin (I := I) K₂) (h₂ : IsSmoothTimeDepBilin (I := I) K₂') :
    IsSmoothTimeDepBilin (I := I) (fun t x ↦ K₂ t x + K₂' t x) :=
  smoothTD_add (F := E →L[ℝ] E →L[ℝ] ℝ)
    (V := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) h₁ h₂
theorem sub (h₁ : IsSmoothTimeDepBilin (I := I) K₂) (h₂ : IsSmoothTimeDepBilin (I := I) K₂') :
    IsSmoothTimeDepBilin (I := I) (fun t x ↦ K₂ t x - K₂' t x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg
theorem finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hf : ∀ i ∈ s, IsSmoothTimeDepBilin (I := I) (f i)) :
    IsSmoothTimeDepBilin (I := I) (fun t x ↦ ∑ i ∈ s, f i t x) :=
  smoothTD_finset_sum (F := E →L[ℝ] E →L[ℝ] ℝ)
    (V := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) s hf
end IsSmoothTimeDepBilin

end TimeDependentTensors

/-! ### 3. Quadratic First Integrals, Curve Differentiation, and Direct-Method PDE System -/

section DirectMethod

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Evaluation of the quadratic expression `K_{ab}(t, x) v^a v^b + K_a(t, x) v^a + K(t, x)`. -/
def evalQuadraticForm
    (K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (K₀ : ℝ → M → ℝ) (t : ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  K₂ t x v v + K₁ t x v + K₀ t x

theorem evalQuadraticForm_def
    (K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (K₀ : ℝ → M → ℝ) :
    evalQuadraticForm (I := I) K₂ K₁ K₀ = fun t x v ↦ K₂ t x v v + K₁ t x v + K₀ t x := (rfl)

@[simp, grind =] theorem evalQuadraticForm_apply
    (K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (K₀ : ℝ → M → ℝ)
    (t : ℝ) (x : M) (v : TangentSpace I x) :
    evalQuadraticForm (I := I) K₂ K₁ K₀ t x v = K₂ t x v v + K₁ t x v + K₀ t x := (rfl)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- A function `I_fn` on `ℝ × T M` is a **first integral of the constrained system** `(g, V, E₀)`
if it is constant along every constrained trajectory on any preconnected time interval. -/
def IsConstrainedQFI (V : M → ℝ) (E₀ : ℝ)
    (I_fn : ℝ → Π x : M, TangentSpace I x → ℝ) : Prop :=
  ∀ ⦃γ : ℝ → M⦄ ⦃s : Set ℝ⦄, IsPreconnected s → IsConstrainedTrajectoryOn g V E₀ γ s →
    ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ s → t₂ ∈ s →
      I_fn t₁ (γ t₁) (curveVelocityWithin I γ s t₁) =
        I_fn t₂ (γ t₂) (curveVelocityWithin I γ s t₂)

theorem isConstrainedQFI_def (V : M → ℝ) (E₀ : ℝ)
    (I_fn : ℝ → Π x : M, TangentSpace I x → ℝ) :
    IsConstrainedQFI g V E₀ I_fn =
      (∀ ⦃γ : ℝ → M⦄ ⦃s : Set ℝ⦄, IsPreconnected s → IsConstrainedTrajectoryOn g V E₀ γ s →
        ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ s → t₂ ∈ s →
          I_fn t₁ (γ t₁) (curveVelocityWithin I γ s t₁) =
            I_fn t₂ (γ t₂) (curveVelocityWithin I γ s t₂)) := (rfl)

@[simp, grind =] theorem isConstrainedQFI_iff (V : M → ℝ) (E₀ : ℝ)
    (I_fn : ℝ → Π x : M, TangentSpace I x → ℝ) :
    IsConstrainedQFI g V E₀ I_fn ↔
      ∀ ⦃γ : ℝ → M⦄ ⦃s : Set ℝ⦄, IsPreconnected s → IsConstrainedTrajectoryOn g V E₀ γ s →
        ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ s → t₂ ∈ s →
          I_fn t₁ (γ t₁) (curveVelocityWithin I γ s t₁) =
            I_fn t₂ (γ t₂) (curveVelocityWithin I γ s t₂) := Iff.rfl

/-- The cubic-in-velocity direct-method residual (after substituting the equations of motion and
separating the Lagrange-multiplier term). -/
def directResidualCubic (V : M → ℝ) (E₀ : ℝ)
    (K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (K₀ : ℝ → M → ℝ) (ψ : ℝ → M → ℝ)
    (X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (t : ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  (g.leviCivitaConnection.derivBilinearTensor (K₂ t) x v v v - X t x v * g x v v) +
    (timeDerivBilin (I := I) K₂ t x v v + g.symmCovDerivOneForm (K₁ t) x v v - ψ t x * g x v v) +
    (timeDerivOneForm (I := I) K₁ t x v + mvfderiv I (K₀ t) x v -
      2 * K₂ t x v (lorentzGrad g V x) - 2 * (V x - E₀) * X t x v) +
    (deriv (fun τ ↦ K₀ τ x) t - K₁ t x (lorentzGrad g V x) - 2 * (V x - E₀) * ψ t x)

theorem directResidualCubic_def (V : M → ℝ) (E₀ : ℝ)
    (K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (K₀ : ℝ → M → ℝ) (ψ : ℝ → M → ℝ)
    (X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    directResidualCubic g V E₀ K₂ K₁ K₀ ψ X = fun t x v ↦
      (g.leviCivitaConnection.derivBilinearTensor (K₂ t) x v v v - X t x v * g x v v) +
        (timeDerivBilin (I := I) K₂ t x v v + g.symmCovDerivOneForm (K₁ t) x v v -
          ψ t x * g x v v) +
        (timeDerivOneForm (I := I) K₁ t x v + mvfderiv I (K₀ t) x v -
          2 * K₂ t x v (lorentzGrad g V x) - 2 * (V x - E₀) * X t x v) +
        (deriv (fun τ ↦ K₀ τ x) t - K₁ t x (lorentzGrad g V x) - 2 * (V x - E₀) * ψ t x) := (rfl)

@[simp, grind =] theorem directResidualCubic_apply (V : M → ℝ) (E₀ : ℝ)
    (K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (K₀ : ℝ → M → ℝ) (ψ : ℝ → M → ℝ)
    (X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (t : ℝ) (x : M) (v : TangentSpace I x) :
    directResidualCubic g V E₀ K₂ K₁ K₀ ψ X t x v =
      (g.leviCivitaConnection.derivBilinearTensor (K₂ t) x v v v - X t x v * g x v v) +
        (timeDerivBilin (I := I) K₂ t x v v + g.symmCovDerivOneForm (K₁ t) x v v -
          ψ t x * g x v v) +
        (timeDerivOneForm (I := I) K₁ t x v + mvfderiv I (K₀ t) x v -
          2 * K₂ t x v (lorentzGrad g V x) - 2 * (V x - E₀) * X t x v) +
        (deriv (fun τ ↦ K₀ τ x) t - K₁ t x (lorentzGrad g V x) - 2 * (V x - E₀) * ψ t x) := (rfl)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem hasDerivWithinAt_scalar_along_curve
    (f : ℝ → M → ℝ) {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (fun p : ℝ × M ↦ f p.1 p.2) (t, γ t))
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t) :
    HasDerivWithinAt (fun r ↦ f r (γ r))
      (deriv (fun τ ↦ f τ (γ t)) t + mvfderiv I (f t) (γ t) (curveVelocityWithin I γ s t)) s t := by
  let w : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, γ t) := ((1 : ℝ), curveVelocityWithin I γ s t)
  have hcur : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun r ↦ (r, γ r)) s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight w) := by
    have heq : (1 : ℝ →L[ℝ] ℝ).prod
        ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocityWithin I γ s t)) =
        (1 : ℝ →L[ℝ] ℝ).smulRight w :=
      ContinuousLinearMap.ext fun r ↦ Prod.ext
        (by change r = r * (1 : ℝ); ring)
        (by change r • curveVelocityWithin I γ s t = (r • w).2; rfl)
    exact heq ▸ (hasMFDerivWithinAt_id (I := 𝓘(ℝ, ℝ)) s t).prodMk
      (hasMFDerivWithinAt_curveVelocityWithin hγ)
  refine (hasDerivWithinAt_comp_curve hf hcur).congr_deriv ?_
  let w₁ : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, γ t) := ((1 : ℝ), (0 : TangentSpace I (γ t)))
  let w₂ : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, γ t) := ((0 : ℝ), curveVelocityWithin I γ s t)
  have hfst : HasDerivAt (fun τ ↦ f τ (γ t))
      (mvfderiv (𝓘(ℝ, ℝ).prod I) (fun p : ℝ × M ↦ f p.1 p.2) (t, γ t) w₁) t := by
    have heq : (1 : ℝ →L[ℝ] ℝ).prod (0 : ℝ →L[ℝ] TangentSpace I (γ t)) =
        (1 : ℝ →L[ℝ] ℝ).smulRight w₁ :=
      ContinuousLinearMap.ext fun r ↦ Prod.ext
        (by change r = r * (1 : ℝ); ring)
        (by change (0 : TangentSpace I (γ t)) = r • (0 : TangentSpace I (γ t)); simp)
    exact hasDerivAt_comp_curve hf (heq ▸ (hasMFDerivAt_id t).prodMk (hasMFDerivAt_const (γ t) t))
  have hsnd : HasMFDerivAt I 𝓘(ℝ) (f t) (γ t)
      ((mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (fun p : ℝ × M ↦ f p.1 p.2) (t, γ t)).comp
        (ContinuousLinearMap.inr ℝ ℝ (TangentSpace I (γ t)))) :=
    hf.hasMFDerivAt.comp (γ t) ((hasMFDerivAt_const t (γ t)).prodMk (hasMFDerivAt_id (γ t)))
  have hmv : mvfderiv I (f t) (γ t) (curveVelocityWithin I γ s t) =
      mvfderiv (𝓘(ℝ, ℝ).prod I) (fun p : ℝ × M ↦ f p.1 p.2) (t, γ t) w₂ := by
    rw [mvfderiv, hsnd.mfderiv]; rfl
  have hsplit : w = w₁ + w₂ := by
    change ((1 : ℝ), curveVelocityWithin I γ s t) =
      ((1 : ℝ) + (0 : ℝ), (0 : TangentSpace I (γ t)) + curveVelocityWithin I γ s t)
    simp
  rw [hfst.deriv, hmv, ← map_add, hsplit]

private theorem accelerationWithin_eq_frame_sum
    {γ : ℝ → M} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) (ht : t ∈ s) :
    let e := trivializationAt E (TangentSpace I) (γ t)
    let β := Module.finBasis ℝ E
    let X : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y := fun i ↦ e.localFrame β i
    let a : Fin (Module.finrank ℝ E) → ℝ → ℝ :=
      fun i r ↦ β.repr (sectionCoord ℝ (F := E) γ (curveVelocityWithin I γ s) (γ t) r) i
    accelerationWithin g.leviCivitaConnection γ s t =
      ∑ i, (derivWithin (a i) s t • X i (γ t) +
        a i t • g.leviCivitaConnection (X i) (γ t) (curveVelocityWithin I γ s t)) := by
  intro e β X a
  have hγt : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t :=
    (hγ.mdifferentiableOn (by norm_num)) t ht
  have hbase : γ t ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hnear : ∀ᶠ r in 𝓝[s] t, γ r ∈ e.baseSet :=
    hγt.continuousWithinAt.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hbase)
  have hv_coord : DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) γ (curveVelocityWithin I γ s) (γ t)) s t :=
    differentiableWithinAt_sectionCoord_curveVelocityWithin γ hs hγ ht hbase
  have ha_diff (i) : DifferentiableWithinAt ℝ (a i) s t :=
    (LinearMap.toContinuousLinearMap (β.coord i)).differentiableAt.comp_differentiableWithinAt t
      hv_coord
  have hX_diff (i) : MDiffAt (T% (X i)) (γ t) :=
    ((e.contMDiffOn_localFrame_baseSet ∞ β i).contMDiffAt
      (e.open_baseSet.mem_nhds hbase)).mdifferentiableAt (by simp)
  have hX_coord (i) :
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ X i (γ r)) (γ t)) s t :=
    differentiableWithinAt_sectionCoord γ (fun r ↦ X i (γ r))
      ((hX_diff i).comp_mdifferentiableWithinAt t hγt) hbase
  let W : Fin (Module.finrank ℝ E) → ∀ r, TangentSpace I (γ r) := fun i r ↦ a i r • X i (γ r)
  have hexp (r : ℝ) (hr : γ r ∈ e.baseSet) : ∑ i, W i r = curveVelocityWithin I γ s r := by
    simp only [W, a, X, sectionCoord_apply]
    exact (β.eq_sum_repr_continuousLinearMapAt_smul_localFrame hr _).symm
  rw [accelerationWithin_def,
    alongCurveWithin_congr g.leviCivitaConnection γ _ (hnear.mono fun r hr ↦ (hexp r hr).symm)
      (hexp t hbase).symm,
    alongCurveWithin_sum g.leviCivitaConnection γ Finset.univ W (fun i _ ↦ by
      change DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ a i r • X i (γ r)) (γ t))
        s t
      rw [sectionCoord_fun_smul]; exact (ha_diff i).smul (hX_coord i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show W i = fun r ↦ a i r • X i (γ r) from rfl,
    alongCurveWithin_smul g.leviCivitaConnection γ _ (a i) s (ha_diff i) (hX_coord i),
    alongCurveWithin_pullback_curveVelocityWithin g.leviCivitaConnection γ (X i) (hs t ht) hγt
      (hX_diff i)]

private theorem hasDerivWithinAt_oneForm_along_curve
    {K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ} {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) (ht : t ∈ s)
    (hK₁ : IsSmoothTimeDepOneForm (I := I) K₁) :
    HasDerivWithinAt (fun r ↦ K₁ r (γ r) (curveVelocityWithin I γ s r))
      (timeDerivOneForm (I := I) K₁ t (γ t) (curveVelocityWithin I γ s t) +
        g.symmCovDerivOneForm (K₁ t) (γ t) (curveVelocityWithin I γ s t)
          (curveVelocityWithin I γ s t) +
        K₁ t (γ t) (accelerationWithin g.leviCivitaConnection γ s t)) s t := by
  let v := curveVelocityWithin I γ s
  let e := trivializationAt E (TangentSpace I) (γ t)
  let β := Module.finBasis ℝ E
  let X (i : Fin (Module.finrank ℝ E)) : Π y : M, TangentSpace I y := e.localFrame β i
  let a (i : Fin (Module.finrank ℝ E)) (r : ℝ) : ℝ :=
    β.repr (sectionCoord ℝ (F := E) γ v (γ t) r) i
  have hγt : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t := (hγ.mdifferentiableOn (by norm_num)) t ht
  have hbase : γ t ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hnear : ∀ᶠ r in 𝓝[s] t, γ r ∈ e.baseSet :=
    hγt.continuousWithinAt.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hbase)
  have ha_diff (i) : DifferentiableWithinAt ℝ (a i) s t :=
    (LinearMap.toContinuousLinearMap (β.coord i)).differentiableAt.comp_differentiableWithinAt t
      (differentiableWithinAt_sectionCoord_curveVelocityWithin γ hs hγ ht hbase)
  have hX_smooth (i) : ContMDiffAt I I.tangent ∞ (T% (X i)) (γ t) :=
    (e.contMDiffOn_localFrame_baseSet ∞ β i).contMDiffAt (e.open_baseSet.mem_nhds hbase)
  have hX_diff (i) : MDiffAt (T% (X i)) (γ t) := (hX_smooth i).mdifferentiableAt (by simp)
  have hX_prod (i) : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, X i p.2⟩ : TangentBundle I M)) (t, γ t) :=
    ContMDiffAt.comp (t, γ t) (hX_smooth i)
      (contMDiffAt_snd : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ Prod.snd (t, γ t))
  have hK₁X_diff (i) :
      MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (fun p : ℝ × M ↦ K₁ p.1 p.2 (X i p.2)) (t, γ t) := by
    have hcomp := ContMDiffAt.clm_bundle_apply (F₁ := E) (E₁ := TangentSpace I)
      (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) (b := Prod.snd) (ϕ := fun p : ℝ × M ↦ K₁ p.1 p.2)
      (((isSmoothTimeDepOneForm_iff_contMDiff K₁).1 hK₁) (t, γ t)) (hX_prod i)
    simpa [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply] using
      (contMDiffAt_totalSpace_iff.mp hcomp).2.mdifferentiableAt (by simp)
  have hexp (r : ℝ) (hr : γ r ∈ e.baseSet) : ∑ i, a i r • X i (γ r) = v r := by
    simp only [a, X, sectionCoord_apply]
    exact (β.eq_sum_repr_continuousLinearMapAt_smul_localFrame hr (v r)).symm
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦
    (ha_diff i).hasDerivWithinAt.mul
      (hasDerivWithinAt_scalar_along_curve (fun τ y ↦ K₁ τ y (X i y)) (hK₁X_diff i) hγt)
  have hEq (r : ℝ) (hr : γ r ∈ e.baseSet) :
      ∑ i, a i r * K₁ r (γ r) (X i (γ r)) = K₁ r (γ r) (v r) := by
    rw [← hexp r hr, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  refine (hsum.congr_of_eventuallyEq (hnear.mono fun r hr ↦ (hEq r hr).symm)
    (hEq t hbase).symm).congr_deriv ?_
  have hK₁t_diff := ((hK₁.contMDiff_at t) (γ t)).mdifferentiableAt (by simp)
  have hhom (i) : mvfderiv I (fun y ↦ K₁ t y (X i y)) (γ t) (v t) =
      g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (K₁ t) (γ t) (v t) (X i (γ t)) +
        K₁ t (γ t) (g.leviCivitaConnection (X i) (γ t) (v t)) := by
    have hh := g.leviCivitaConnection.hom_apply (CovariantDerivative.trivial ℝ) hK₁t_diff
      (hX_diff i) (v t)
    rw [CovariantDerivative.trivial_apply] at hh; linarith
  have hvt : v t = ∑ i, a i t • X i (γ t) := (hexp t hbase).symm
  have hacc : accelerationWithin g.leviCivitaConnection γ s t =
      ∑ i, (derivWithin (a i) s t • X i (γ t) +
        a i t • g.leviCivitaConnection (X i) (γ t) (v t)) :=
    accelerationWithin_eq_frame_sum g hs hγ ht
  have h_td : timeDerivOneForm (I := I) K₁ t (γ t) (v t) =
      ∑ i, a i t * timeDerivOneForm (I := I) K₁ t (γ t) (X i (γ t)) := by
    conv_lhs => rw [hvt]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  have h_hom : g.symmCovDerivOneForm (K₁ t) (γ t) (v t) (v t) =
      ∑ i, a i t *
        g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (K₁ t) (γ t)
          (v t) (X i (γ t)) := by
    have hH : g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (K₁ t) (γ t) (v t) (v t) =
        ∑ i, a i t * g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (K₁ t) (γ t)
          (v t) (X i (γ t)) := by
      conv_lhs => rhs; rw [hvt]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    rw [g.symmCovDerivOneForm_apply, hH]; ring
  have h_acc : K₁ t (γ t) (accelerationWithin g.leviCivitaConnection γ s t) =
      ∑ i, (derivWithin (a i) s t * K₁ t (γ t) (X i (γ t)) +
        a i t * K₁ t (γ t) (g.leviCivitaConnection (X i) (γ t) (v t))) := by
    rw [hacc, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change ∑ i, (derivWithin (a i) s t * K₁ t (γ t) (X i (γ t)) +
      a i t * (deriv (fun τ ↦ K₁ τ (γ t) (X i (γ t))) t +
        mvfderiv I (fun y ↦ K₁ t y (X i y)) (γ t) (v t))) = _
  rw [h_td, h_hom, h_acc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hK₁.timeDeriv_apply t (γ t) (X i (γ t)), hhom i]; ring

private theorem hasDerivWithinAt_bilin_along_curve
    {K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {γ : ℝ → M}
    {s : Set ℝ} {t : ℝ} (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) (ht : t ∈ s)
    (hK₂ : IsSmoothTimeDepBilin (I := I) K₂) :
    HasDerivWithinAt (fun r ↦ K₂ r (γ r) (curveVelocityWithin I γ s r)
        (curveVelocityWithin I γ s r))
      (timeDerivBilin (I := I) K₂ t (γ t) (curveVelocityWithin I γ s t)
          (curveVelocityWithin I γ s t) +
        g.leviCivitaConnection.derivBilinearTensor (K₂ t) (γ t) (curveVelocityWithin I γ s t)
          (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) +
        K₂ t (γ t) (accelerationWithin g.leviCivitaConnection γ s t)
          (curveVelocityWithin I γ s t) +
        K₂ t (γ t) (curveVelocityWithin I γ s t)
          (accelerationWithin g.leviCivitaConnection γ s t)) s t := by
  let v := curveVelocityWithin I γ s
  let e := trivializationAt E (TangentSpace I) (γ t)
  let β := Module.finBasis ℝ E
  let X (i : Fin (Module.finrank ℝ E)) : Π y : M, TangentSpace I y := e.localFrame β i
  let a (i : Fin (Module.finrank ℝ E)) (r : ℝ) : ℝ :=
    β.repr (sectionCoord ℝ (F := E) γ v (γ t) r) i
  have hγt : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t := (hγ.mdifferentiableOn (by norm_num)) t ht
  have hbase : γ t ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hnear : ∀ᶠ r in 𝓝[s] t, γ r ∈ e.baseSet :=
    hγt.continuousWithinAt.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hbase)
  have ha_diff (i) : DifferentiableWithinAt ℝ (a i) s t :=
    (LinearMap.toContinuousLinearMap (β.coord i)).differentiableAt.comp_differentiableWithinAt t
      (differentiableWithinAt_sectionCoord_curveVelocityWithin γ hs hγ ht hbase)
  have hX_smooth (i) : ContMDiffAt I I.tangent ∞ (T% (X i)) (γ t) :=
    (e.contMDiffOn_localFrame_baseSet ∞ β i).contMDiffAt (e.open_baseSet.mem_nhds hbase)
  have hX_diff (i) : MDiffAt (T% (X i)) (γ t) := (hX_smooth i).mdifferentiableAt (by simp)
  have hX_prod (i) : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, X i p.2⟩ : TangentBundle I M)) (t, γ t) :=
    ContMDiffAt.comp (t, γ t) (hX_smooth i)
      (contMDiffAt_snd : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ Prod.snd (t, γ t))
  have hK₂XX_diff (i j) : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ)
      (fun p : ℝ × M ↦ K₂ p.1 p.2 (X i p.2) (X j p.2)) (t, γ t) := by
    have hcomp := ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (E₁ := TangentSpace I)
      (F₂ := E) (E₂ := TangentSpace I) (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
      (b := Prod.snd) (ψ := fun p : ℝ × M ↦ K₂ p.1 p.2)
      (((isSmoothTimeDepBilin_iff_contMDiff K₂).1 hK₂) (t, γ t)) (hX_prod i) (hX_prod j)
    simpa [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply] using
      (contMDiffAt_totalSpace_iff.mp hcomp).2.mdifferentiableAt (by simp)
  have hexp (r : ℝ) (hr : γ r ∈ e.baseSet) : ∑ i, a i r • X i (γ r) = v r := by
    simp only [a, X, sectionCoord_apply]
    exact (β.eq_sum_repr_continuousLinearMapAt_smul_localFrame hr (v r)).symm
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦
      ((ha_diff i).hasDerivWithinAt.mul (ha_diff j).hasDerivWithinAt).mul
        (hasDerivWithinAt_scalar_along_curve (fun τ y ↦ K₂ τ y (X i y) (X j y))
          (hK₂XX_diff i j) hγt)
  have h_bilin (r : ℝ) (hr : γ r ∈ e.baseSet)
      (B : TangentSpace I (γ r) →L[ℝ] TangentSpace I (γ r) →L[ℝ] ℝ) :
      B (v r) (v r) = ∑ i, ∑ j, a i r * a j r * B (X i (γ r)) (X j (γ r)) := by
    conv_lhs => rw [← hexp r hr]
    rw [map_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans Finset.sum_comm
    rw [map_sum, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, map_smul, _root_.smul_apply, smul_eq_mul]; ring
  have hEq (r : ℝ) (hr : γ r ∈ e.baseSet) :
      ∑ i, ∑ j, (a i r * a j r) * K₂ r (γ r) (X i (γ r)) (X j (γ r)) = K₂ r (γ r) (v r) (v r) :=
    (h_bilin r hr (K₂ r (γ r))).symm
  refine (hsum.congr_of_eventuallyEq (hnear.mono fun r hr ↦ (hEq r hr).symm)
    (hEq t hbase).symm).congr_deriv ?_
  have hK₂t_pair : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) (γ t) →
      MDiffAt (T% τ) (γ t) → MDiffAt (fun y ↦ K₂ t y (σ y) (τ y)) (γ t) := fun _ _ hσ hτ ↦ by
    simpa [mdifferentiableAt_section] using
      (((hK₂.contMDiff_at t) (γ t)).mdifferentiableAt (by simp)).clm_bundle_apply₂ hσ hτ
  have hdb (i j) : mvfderiv I (fun y ↦ K₂ t y (X i y) (X j y)) (γ t) (v t) =
      g.leviCivitaConnection.derivBilinearTensor (K₂ t) (γ t) (X i (γ t)) (X j (γ t)) (v t) +
        K₂ t (γ t) (g.leviCivitaConnection (X i) (γ t) (v t)) (X j (γ t)) +
        K₂ t (γ t) (X i (γ t)) (g.leviCivitaConnection (X j) (γ t) (v t)) := by
    have hd := g.leviCivitaConnection.derivBilinearTensor_apply hK₂t_pair
      (hX_diff i) (hX_diff j) (v t)
    linarith
  have hvt : v t = ∑ i, a i t • X i (γ t) := (hexp t hbase).symm
  have hacc : accelerationWithin g.leviCivitaConnection γ s t =
      ∑ i, (derivWithin (a i) s t • X i (γ t) +
        a i t • g.leviCivitaConnection (X i) (γ t) (v t)) :=
    accelerationWithin_eq_frame_sum g hs hγ ht
  have h_td : timeDerivBilin (I := I) K₂ t (γ t) (v t) (v t) =
      ∑ i, ∑ j, a i t * a j t * timeDerivBilin (I := I) K₂ t (γ t) (X i (γ t)) (X j (γ t)) :=
    h_bilin t hbase (timeDerivBilin (I := I) K₂ t (γ t))
  have h_db : g.leviCivitaConnection.derivBilinearTensor (K₂ t) (γ t) (v t) (v t) (v t) =
      ∑ i, ∑ j, a i t * a j t *
        g.leviCivitaConnection.derivBilinearTensor (K₂ t) (γ t) (X i (γ t)) (X j (γ t)) (v t) := by
    have h1 : g.leviCivitaConnection.derivBilinearTensor (K₂ t) (γ t) (v t) (v t) (v t) =
        ∑ i, a i t • g.leviCivitaConnection.derivBilinearTensor
          (K₂ t) (γ t) (X i (γ t)) (v t) (v t) := by
      conv_lhs => lhs; lhs; rw [hvt]
      rw [map_sum, _root_.sum_apply, _root_.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, _root_.smul_apply, _root_.smul_apply]
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rhs; lhs; rw [hvt]
    rw [map_sum, _root_.sum_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, _root_.smul_apply, smul_eq_mul]; ring
  have h_acc1 : K₂ t (γ t) (accelerationWithin g.leviCivitaConnection γ s t) (v t) =
      ∑ i, ∑ j, (derivWithin (a i) s t * a j t * K₂ t (γ t) (X i (γ t)) (X j (γ t)) +
        a i t * a j t * K₂ t (γ t) (g.leviCivitaConnection (X i) (γ t) (v t)) (X j (γ t))) := by
    rw [hacc]
    conv_lhs => lhs; rw [map_sum]
    rw [_root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hL1 : K₂ t (γ t) (derivWithin (a i) s t • X i (γ t) +
          a i t • g.leviCivitaConnection (X i) (γ t) (v t)) (v t) =
        derivWithin (a i) s t * K₂ t (γ t) (X i (γ t)) (v t) +
          a i t * K₂ t (γ t) (g.leviCivitaConnection (X i) (γ t) (v t)) (v t) := by
      rw [map_add, map_smul, map_smul, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
        smul_eq_mul, smul_eq_mul]
    have h1 : K₂ t (γ t) (X i (γ t)) (v t) =
        ∑ j, a j t * K₂ t (γ t) (X i (γ t)) (X j (γ t)) := by
      conv_lhs => rhs; rw [hvt]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
    have h2 : K₂ t (γ t) (g.leviCivitaConnection (X i) (γ t) (v t)) (v t) =
        ∑ j, a j t * K₂ t (γ t) (g.leviCivitaConnection (X i) (γ t) (v t)) (X j (γ t)) := by
      conv_lhs => rhs; rw [hvt]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hL1, h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h_acc2 : K₂ t (γ t) (v t) (accelerationWithin g.leviCivitaConnection γ s t) =
      ∑ i, ∑ j, (a i t * derivWithin (a j) s t * K₂ t (γ t) (X i (γ t)) (X j (γ t)) +
        a i t * a j t * K₂ t (γ t) (X i (γ t)) (g.leviCivitaConnection (X j) (γ t) (v t))) := by
    conv_lhs => lhs; rw [hvt]
    rw [map_sum, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, _root_.smul_apply, hacc, map_sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [h_td, h_db, h_acc1, h_acc2,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hK₂.timeDeriv_apply t (γ t) (X i (γ t)) (X j (γ t)), hdb i j]
  simp only [Pi.mul_apply]; ring

/-- A **direct-method QFI solution** `(K₂, K₁, K₀, ψ, X)` satisfies the smooth tensor hypotheses
and the four PDEs `eq.cons5.1`–`eq.cons5.4` for `(g, V, E₀)`. -/
structure IsDirectQFISolution (V : M → ℝ) (E₀ : ℝ)
    (K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (K₀ : ℝ → M → ℝ) (ψ : ℝ → M → ℝ)
    (X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop where
  /-- Joint smoothness of `K₂`. -/
  smooth₂ : IsSmoothTimeDepBilin (I := I) K₂
  /-- Joint smoothness of `K₁`. -/
  smooth₁ : IsSmoothTimeDepOneForm (I := I) K₁
  /-- Joint smoothness of `K₀`. -/
  smooth₀ : IsSmoothTimeDepScalar (I := I) K₀
  /-- Joint smoothness of `ψ`. -/
  smoothψ : IsSmoothTimeDepScalar (I := I) ψ
  /-- Joint smoothness of `X`. -/
  smoothX : IsSmoothTimeDepOneForm (I := I) X
  /-- Symmetry `K_{ab} = K_{ba}`. -/
  symm₂ : ∀ t x u v, K₂ t x u v = K₂ t x v u
  /-- Conformal Killing tensor equation `K_{(ab;c)} = X_{(a} g_{bc)}` (`eq.cons5.1`). -/
  eq_ckt : ∀ t, g.IsConformalKillingTensor2With (X t) (K₂ t)
  /-- Symmetrized covariant derivative equation `K_{(a;b)} = ψ g_{ab} - K_{ab,t}` (`eq.cons5.2`). -/
  eq_symm_deriv : ∀ t x u v,
    g.symmCovDerivOneForm (K₁ t) x u v = ψ t x * g x u v - timeDerivBilin (I := I) K₂ t x u v
  /-- Spatial gradient equation `K_{,a} = 2 K_{ab} V^{,b} + 2 (V - E₀) X_a - K_{a,t}`
  (`eq.cons5.3`). -/
  eq_grad_scalar : ∀ t x u,
    mvfderiv I (K₀ t) x u =
      2 * K₂ t x u (lorentzGrad g V x) + 2 * (V x - E₀) * X t x u -
        timeDerivOneForm (I := I) K₁ t x u
  /-- Time derivative equation `K_{,t} = K_a V^{,a} + 2 (V - E₀) ψ` (`eq.cons5.4`). -/
  eq_time_scalar : ∀ t x,
    deriv (fun τ ↦ K₀ τ x) t = K₁ t x (lorentzGrad g V x) + 2 * (V x - E₀) * ψ t x

variable {g}

/-- **Direct-method curve differentiation identity (`eq.cons4.1`).** Along any autonomous
conservative trajectory `γ` on `s`, the time derivative of `evalQuadraticForm K₂ K₁ K₀` equals
`directResidualCubic` plus the Lagrange-multiplier multiple of `energyConstraintResidual`. -/
theorem IsConservativeTrajectoryOn.hasDerivWithinAt_evalQuadraticForm
    {V : M → ℝ} {E₀ : ℝ} {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    {K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ} {K₀ : ℝ → M → ℝ} (ψ : ℝ → M → ℝ)
    (X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (hγ : IsConservativeTrajectoryOn g V γ s) (ht : t ∈ s)
    (hK₂ : IsSmoothTimeDepBilin (I := I) K₂) (hsymm : ∀ τ x u v, K₂ τ x u v = K₂ τ x v u)
    (hK₁ : IsSmoothTimeDepOneForm (I := I) K₁) (hK₀ : IsSmoothTimeDepScalar (I := I) K₀) :
    HasDerivWithinAt
      (fun r ↦ evalQuadraticForm (I := I) K₂ K₁ K₀ r (γ r) (curveVelocityWithin I γ s r))
      (directResidualCubic g V E₀ K₂ K₁ K₀ ψ X t (γ t) (curveVelocityWithin I γ s t) +
        (ψ t (γ t) + X t (γ t) (curveVelocityWithin I γ s t)) *
          energyConstraintResidual g V E₀ (γ t) (curveVelocityWithin I γ s t)) s t := by
  have h2 := hasDerivWithinAt_bilin_along_curve (g := g) hγ.uniqueDiffOn hγ.contMDiffOn ht hK₂
  have h1 := hasDerivWithinAt_oneForm_along_curve (g := g) hγ.uniqueDiffOn hγ.contMDiffOn ht hK₁
  have h0 := hasDerivWithinAt_scalar_along_curve K₀ ((hK₀ (t, γ t)).mdifferentiableAt (by simp))
    (hγ.mdifferentiableOn t ht)
  refine ((h2.add h1).add h0).congr_deriv ?_
  rw [hγ.accel_eq t ht, directResidualCubic_apply, energyConstraintResidual_apply,
    map_neg, neg_apply, map_neg, map_neg,
    hsymm t (γ t) (lorentzGrad g V (γ t)) (curveVelocityWithin I γ s t)]; ring

/-- Every direct-method PDE solution has identically vanishing cubic residual. -/
theorem IsDirectQFISolution.directResidualCubic_eq_zero {V : M → ℝ} {E₀ : ℝ}
    {K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ} {K₀ : ℝ → M → ℝ} {ψ : ℝ → M → ℝ}
    {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g V E₀ K₂ K₁ K₀ ψ X) (t : ℝ) (x : M) (v : TangentSpace I x) :
    directResidualCubic g V E₀ K₂ K₁ K₀ ψ X t x v = 0 := by
  have hckt : g.leviCivitaConnection.derivBilinearTensor (K₂ t) x v v v = X t x v * g x v v :=
    ((g.isConformalKillingTensor2With_iff_diag (X t) (K₂ t)).1 (h.eq_ckt t)).2.2 x v
  rw [directResidualCubic_apply, hckt, h.eq_symm_deriv t x v v, h.eq_grad_scalar t x v,
    h.eq_time_scalar t x]; ring

/-- Every direct-method PDE solution defines a quadratic first integral of the constrained
autonomous conservative system `(g, V, E₀)`. -/
theorem IsDirectQFISolution.isConstrainedQFI {V : M → ℝ} {E₀ : ℝ}
    {K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ} {K₀ : ℝ → M → ℝ} {ψ : ℝ → M → ℝ}
    {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g V E₀ K₂ K₁ K₀ ψ X) :
    IsConstrainedQFI g V E₀ (evalQuadraticForm (I := I) K₂ K₁ K₀) := by
  intro γ s hconn hγ t₁ t₂ ht₁ ht₂
  refine IsPreconnected.eq_of_hasDerivWithinAt_zero
    (f := fun r ↦ evalQuadraticForm (I := I) K₂ K₁ K₀ r (γ r) (curveVelocityWithin I γ s r))
    hconn (fun t ht ↦ ?_) ht₁ ht₂
  have hderiv := hγ.isConservativeTrajectoryOn.hasDerivWithinAt_evalQuadraticForm
    (E₀ := E₀) ψ X ht h.smooth₂ h.symm₂ h.smooth₁ h.smooth₀
  rwa [h.directResidualCubic_eq_zero t (γ t) (curveVelocityWithin I γ s t),
    hγ.energyConstraintResidual_eq_zero ht, mul_zero, add_zero] at hderiv

end DirectMethod

/-! ### 4. The Three Independent QFI Families of Theorem 1 -/

section TheoremOneFamilies

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- **Integral 1** (`I_{(ℓ)1}`, `eq.cons19.1`) of Theorem 1, indexed by `k : Fin ℓ` representing
`k' = k + 1 ∈ {1, …, ℓ}`. -/
def qfiTypeOne (V : M → ℝ) (ℓ : ℕ)
    (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (G : M → ℝ) (t : ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  (-∑ k : Fin ℓ, (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) *
      g.symmCovDerivOneForm (L k) x v v + C₀ x v v) +
    (∑ k : Fin ℓ, t ^ (2 * k.1 + 1) * L k x v) +
    (∑ k : Fin ℓ, (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) *
      L k x (lorentzGrad g V x)) + G x

theorem qfiTypeOne_def (V : M → ℝ) (ℓ : ℕ)
    (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ) :
    qfiTypeOne g V ℓ C₀ L G = fun t x v ↦
      (-∑ k : Fin ℓ, (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) *
          g.symmCovDerivOneForm (L k) x v v + C₀ x v v) +
        (∑ k : Fin ℓ, t ^ (2 * k.1 + 1) * L k x v) +
        (∑ k : Fin ℓ, (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) *
          L k x (lorentzGrad g V x)) + G x := (rfl)

@[simp, grind =] theorem qfiTypeOne_apply (V : M → ℝ) (ℓ : ℕ)
    (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (G : M → ℝ) (t : ℝ) (x : M) (v : TangentSpace I x) :
    qfiTypeOne g V ℓ C₀ L G t x v =
      (-∑ k : Fin ℓ, (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) *
          g.symmCovDerivOneForm (L k) x v v + C₀ x v v) +
        (∑ k : Fin ℓ, t ^ (2 * k.1 + 1) * L k x v) +
        (∑ k : Fin ℓ, (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) *
          L k x (lorentzGrad g V x)) + G x := (rfl)

/-- Geometric and differential conditions (`eq.cons19.2`–`eq.cons19.4`) for **Integral 1**
`qfiTypeOne`. -/
structure IsTypeOneQFICondition (V : M → ℝ) (E₀ : ℝ) (ℓ : ℕ)
    (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (X₀ : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (L : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (Y : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ) : Prop where
  /-- Smoothness of the potential `V`. -/
  smoothV : ContMDiff I 𝓘(ℝ) ∞ V
  /-- Smoothness of the 1-forms `L_{(2k-1)}`. -/
  smoothL : ∀ k : Fin ℓ, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L k x))
  /-- Smoothness of the scalar `G`. -/
  smoothG : ContMDiff I 𝓘(ℝ) ∞ G
  /-- `C_{(0)ab}` is a second-order CKT with associated 1-form `X_{(0)a}`. -/
  ckt₀ : g.IsConformalKillingTensor2With X₀ C₀
  /-- Each `L_{(2k-1)(a;b)}` is a second-order CKT with associated 1-form `Y_{(2k-1)a}`. -/
  ckt_L : ∀ k : Fin ℓ, g.IsConformalKillingTensor2With (Y k) (g.symmCovDerivOneForm (L k))
  /-- Top-degree condition (`eq.cons19.2`) when `ℓ > 0`. -/
  cond_top : ∀ (hℓ : 0 < ℓ) (x : M) (u : TangentSpace I x),
    let k : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩
    mvfderiv I (fun y ↦ L k y (lorentzGrad g V y)) x u =
      -2 * g.symmCovDerivOneForm (L k) x u (lorentzGrad g V x) - 2 * (V x - E₀) * Y k x u
  /-- Recursive condition (`eq.cons19.3`) for `k + 1 < ℓ`. -/
  cond_rec : ∀ (k : Fin ℓ) (hk : k.1 + 1 < ℓ) (x : M) (u : TangentSpace I x),
    mvfderiv I (fun y ↦ L k y (lorentzGrad g V y)) x u =
      -2 * g.symmCovDerivOneForm (L k) x u (lorentzGrad g V x) -
        2 * ((k.1 : ℝ) + 1) * (2 * ((k.1 : ℝ) + 1) + 1) * L ⟨k.1 + 1, hk⟩ x u -
        2 * (V x - E₀) * Y k x u
  /-- Scalar gradient condition for `G` (`eq.cons19.4`). -/
  cond_G : ∀ (x : M) (u : TangentSpace I x),
    mvfderiv I G x u =
      2 * C₀ x u (lorentzGrad g V x) + 2 * (V x - E₀) * X₀ x u -
        (if h : 0 < ℓ then L ⟨0, h⟩ x u else 0)

/-- **Integral 2** (`I_{(ℓ)2}`, `eq.cons20.1`) of Theorem 1, indexed by `k : Fin (ℓ + 1)`. -/
def qfiTypeTwo (V : M → ℝ) (ℓ : ℕ) (L : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (t : ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  ∑ k : Fin (ℓ + 1),
    (-(t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) * g.symmCovDerivOneForm (L k) x v v +
      t ^ (2 * k.1) * L k x v +
      (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) * L k x (lorentzGrad g V x))

theorem qfiTypeTwo_def (V : M → ℝ) (ℓ : ℕ)
    (L : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    qfiTypeTwo g V ℓ L = fun t x v ↦
      ∑ k : Fin (ℓ + 1),
        (-(t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) * g.symmCovDerivOneForm (L k) x v v +
          t ^ (2 * k.1) * L k x v +
          (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) * L k x (lorentzGrad g V x)) := (rfl)

@[simp, grind =] theorem qfiTypeTwo_apply (V : M → ℝ) (ℓ : ℕ)
    (L : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (t : ℝ) (x : M) (v : TangentSpace I x) :
    qfiTypeTwo g V ℓ L t x v =
      ∑ k : Fin (ℓ + 1),
        (-(t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) * g.symmCovDerivOneForm (L k) x v v +
          t ^ (2 * k.1) * L k x v +
          (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) * L k x (lorentzGrad g V x)) := (rfl)

/-- Geometric and differential conditions (`eq.cons20.2`–`eq.cons20.3`) for **Integral 2**
`qfiTypeTwo`. -/
structure IsTypeTwoQFICondition (V : M → ℝ) (E₀ : ℝ) (ℓ : ℕ)
    (L : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (Y : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop where
  /-- Smoothness of the potential `V`. -/
  smoothV : ContMDiff I 𝓘(ℝ) ∞ V
  /-- Smoothness of the 1-forms `L_{(2k)}`. -/
  smoothL : ∀ k : Fin (ℓ + 1), ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L k x))
  /-- Each `L_{(2k)(a;b)}` is a second-order CKT with associated 1-form `Y_{(2k)a}`. -/
  ckt_L : ∀ k : Fin (ℓ + 1), g.IsConformalKillingTensor2With (Y k) (g.symmCovDerivOneForm (L k))
  /-- Top-degree condition (`eq.cons20.2`) for `k = ℓ`. -/
  cond_top : ∀ (x : M) (u : TangentSpace I x),
    mvfderiv I (fun y ↦ L (Fin.last ℓ) y (lorentzGrad g V y)) x u =
      -2 * g.symmCovDerivOneForm (L (Fin.last ℓ)) x u (lorentzGrad g V x) -
        2 * (V x - E₀) * Y (Fin.last ℓ) x u
  /-- Recursive condition (`eq.cons20.3`) for `k < ℓ`. -/
  cond_rec : ∀ (k : Fin (ℓ + 1)) (hk : k.1 < ℓ) (x : M) (u : TangentSpace I x),
    mvfderiv I (fun y ↦ L k y (lorentzGrad g V y)) x u =
      -2 * g.symmCovDerivOneForm (L k) x u (lorentzGrad g V x) -
        2 * ((k.1 : ℝ) + 1) * (2 * (k.1 : ℝ) + 1) * L ⟨k.1 + 1, Nat.succ_lt_succ hk⟩ x u -
        2 * (V x - E₀) * Y k x u

/-- **Integral 3** (`I_{(e)}`, `eq.cons21.1`) of Theorem 1. -/
def qfiExponential (V : M → ℝ) (lam : ℝ)
    (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) (t : ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  Real.exp (lam * t) *
    (-g.symmCovDerivOneForm L x v v + lam * L x v + L x (lorentzGrad g V x))

theorem qfiExponential_def (V : M → ℝ) (lam : ℝ)
    (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    qfiExponential g V lam L = fun t x v ↦
      Real.exp (lam * t) *
        (-g.symmCovDerivOneForm L x v v + lam * L x v + L x (lorentzGrad g V x)) := (rfl)

@[simp, grind =] theorem qfiExponential_apply (V : M → ℝ) (lam : ℝ)
    (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) (t : ℝ) (x : M) (v : TangentSpace I x) :
    qfiExponential g V lam L t x v =
      Real.exp (lam * t) *
        (-g.symmCovDerivOneForm L x v v + lam * L x v + L x (lorentzGrad g V x)) := (rfl)

/-- Geometric and differential conditions (`eq.cons21.2`) for **Integral 3** `qfiExponential`. -/
structure IsExponentialQFICondition (V : M → ℝ) (E₀ : ℝ) (lam : ℝ)
    (L : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (Y : (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop where
  /-- Nonzero exponential rate `λ ≠ 0`. -/
  lam_ne : lam ≠ 0
  /-- Smoothness of the potential `V`. -/
  smoothV : ContMDiff I 𝓘(ℝ) ∞ V
  /-- Smoothness of the 1-form `L`. -/
  smoothL : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L x))
  /-- `L_{(a;b)}` is a second-order CKT with associated 1-form `Y_a`. -/
  ckt_L : g.IsConformalKillingTensor2With Y (g.symmCovDerivOneForm L)
  /-- Exponential differential condition (`eq.cons21.2`). -/
  cond_exp : ∀ (x : M) (u : TangentSpace I x),
    mvfderiv I (fun y ↦ L y (lorentzGrad g V y)) x u =
      -2 * g.symmCovDerivOneForm L x u (lorentzGrad g V x) -
        lam ^ 2 * L x u - 2 * (V x - E₀) * Y x u

end TheoremOneFamilies

end Papers.arxiv_2209_04700
