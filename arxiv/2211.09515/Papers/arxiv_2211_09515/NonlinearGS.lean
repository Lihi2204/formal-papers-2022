module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G Hart, "Generalised
   Synchronisations, Embeddings, and Approximations for Continuous Time Reservoir Computers",
   arXiv:2211.09515, https://arxiv.org/abs/2211.09515. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.Flow
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Generalised Synchronisations for Nonlinear Continuous-Time Reservoir Systems

Formalization of Section 2 (`GS for Nonlinear Reservoir Systems`) and Appendix `notation_lemma` of
Allen G. Hart, *"Generalised Synchronisations, Embeddings, and Approximations for Continuous Time
Reservoir Computers"*, `arXiv:2211.09515` (`CC BY 4.0`), under standard Lean axioms.

## Source correspondence (`elsarticle-template-num.tex`)

- `L244-251`: `V`-invariance → `IsVInvariant`.
- `L268-280`: Uniform `V`-asymptotic stability →
  `IsUniformVAsymptoticallyStable`.
- `L288-293`: Reservoir system → `reservoirSol`, `hasDerivAt_reservoirSol_flow`,
  `eq_reservoirSol_flow_of_hasDerivAt`, `TauCeti.globalFlow`.
- `L297-303`: Lie derivative → `lieDeriv`, `lieDeriv_globalFlow_eq_mvfderiv`.
- `L307-322`: `V`-GS and Uniform `V`-GS → `IsVGS`, `IsUniformVGSAmbient`, `IsUniformVGS`.
- `L326-332`: Equivalence theorem → `gs_iff_as`, `gs_iff_as_of_isClosed`.
- `L401-411`: Contraction theorem → `norm_sub_reservoirSol_le_exp`,
  `gs_condition_as`, `gs_condition`, `gs_condition_of_isClosed`, `gs_condition_of_contDiff`,
  `gs_condition_nonempty_witness`.
- `L1085-1092`: Cocycle identity → `notation_lemma`.

## Formalization Notes

- `GS_iff_as` (`L326-332`): forward construction needs `V.Nonempty` and `∀ m, IsVInvariant` (used
  implicitly at `L336`). Without `IsClosed V`, the limit lands in `closure V`; with `IsClosed V`,
  it lands in `V` (`gs_iff_as_of_isClosed`).
- `GS_condition` (`L401-411`): requires `inner ℝ v (fderiv ℝ (fun x ↦ F x z) w v) ≤ -δ * ‖v‖ ^ 2`
  for all `v : EuclideanSpace ℝ (Fin N)` (not only `v ∈ V` with division by `‖v‖ ^ 2`),
  `V.Nonempty` for the resulting `V`-GS, `ψ t = (Metric.diam V + 1) * Real.exp (-δ * t)`, and
  segment FTC along `y + θ • (x - y) ∈ V` instead of the single-point MVT (`L421`).
-/

namespace Papers.arxiv_2211_09515

public section

open Filter Function Metric Set Topology
open scoped Manifold RealInnerProductSpace

/-! ### 1. Nonautonomous Reservoir Solutions and Section 2 Definitions -/

section ReservoirDefs

variable {N : ℕ} {D : Type*}

/-- Canonical global solution at time `t` (starting at time `0` from `x₀`) of the nonautonomous
reservoir ODE `x'(s) = F (x s) (z s)` on `EuclideanSpace ℝ (Fin N)`. -/
@[expose] noncomputable def reservoirSol
    (F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N))
    (z : ℝ → D) (x₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  ODE.nonautFlowGlobal (fun s x ↦ F x (z s)) 0 x₀ t

/-- Defining equality for `reservoirSol`. -/
theorem reservoirSol_def (F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N))
    (z : ℝ → D) (x₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    reservoirSol F z x₀ t = ODE.nonautFlowGlobal (fun s x ↦ F x (z s)) 0 x₀ t := rfl

/-- Initial condition at `t = 0` for `reservoirSol`. -/
@[simp] theorem reservoirSol_zero (F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N))
    (z : ℝ → D) (x₀ : EuclideanSpace ℝ (Fin N)) : reservoirSol F z x₀ 0 = x₀ :=
  ODE.nonautFlowGlobal_init _ 0 x₀

private lemma continuous_drive [TopologicalSpace D]
    {F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N)}
    (hF_cont : Continuous (Function.uncurry F)) {z : ℝ → D} (hz : Continuous z) :
    Continuous (uncurry fun s (x : EuclideanSpace ℝ (Fin N)) ↦ F x (z s)) :=
  hF_cont.comp (continuous_snd.prodMk (hz.comp continuous_fst))

section DerivODE

variable [TopologicalSpace D] {F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N)}
variable {K : ℝ} (hF_cont : Continuous (Function.uncurry F))
variable (hF_lip : ∀ d x y, ‖F x d - F y d‖ ≤ K * ‖x - y‖)
include hF_cont hF_lip

/-- Global differentiability of `reservoirSol` solving `x'(t) = F (x t) (z t)` on `ℝ`. -/
theorem hasDerivAt_reservoirSol {z : ℝ → D} (hz : Continuous z)
    (x₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    HasDerivAt (reservoirSol F z x₀) (F (reservoirSol F z x₀ t) (z t)) t :=
  ODE.hasDerivAt_nonautFlowGlobal (continuous_drive hF_cont hz)
    (fun s x y ↦ hF_lip (z s) x y) 0 x₀ t

/-- Global uniqueness on `ℝ` for solutions of `x'(t) = F (x t) (z t)` with `γ 0 = x₀`. -/
theorem eq_reservoirSol_of_hasDerivAt {z : ℝ → D} (hz : Continuous z)
    {x₀ : EuclideanSpace ℝ (Fin N)} {γ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hγ₀ : γ 0 = x₀) (hγ_deriv : ∀ t : ℝ, HasDerivAt γ (F (γ t) (z t)) t) (t : ℝ) :
    γ t = reservoirSol F z x₀ t :=
  ODE.eq_nonautFlowGlobal_of_hasDerivAt (continuous_drive hF_cont hz)
    (fun s x y ↦ hF_lip (z s) x y) hγ₀ hγ_deriv t

/-- Driven reservoir trajectory `reservoirSol F (fun s ↦ ω (φ s m)) x₀` solves
`x'(t) = F (x t) (ω (φ t m))` globally on `ℝ`. -/
theorem hasDerivAt_reservoirSol_flow {M : Type*} [TopologicalSpace M]
    (φ : Flow ℝ M) {ω : M → D} (hω : Continuous ω) (m : M)
    (x₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    HasDerivAt (reservoirSol F (fun s ↦ ω (φ s m)) x₀)
      (F (reservoirSol F (fun s ↦ ω (φ s m)) x₀ t) (ω (φ t m))) t :=
  hasDerivAt_reservoirSol hF_cont hF_lip (hω.comp (φ.continuous continuous_id continuous_const))
    x₀ t

/-- Global uniqueness on `ℝ` for trajectories of `x'(t) = F (x t) (ω (φ t m))` with
`γ 0 = x₀`. -/
theorem eq_reservoirSol_flow_of_hasDerivAt {M : Type*} [TopologicalSpace M]
    (φ : Flow ℝ M) {ω : M → D} (hω : Continuous ω) (m : M)
    {x₀ : EuclideanSpace ℝ (Fin N)} {γ : ℝ → EuclideanSpace ℝ (Fin N)} (hγ₀ : γ 0 = x₀)
    (hγ_deriv : ∀ t : ℝ, HasDerivAt γ (F (γ t) (ω (φ t m))) t) (t : ℝ) :
    γ t = reservoirSol F (fun s ↦ ω (φ s m)) x₀ t :=
  eq_reservoirSol_of_hasDerivAt hF_cont hF_lip
    (hω.comp (φ.continuous continuous_id continuous_const)) hγ₀ hγ_deriv t

end DerivODE

/-- A nonautonomous reservoir ODE is `V`-invariant with respect to `z` if every trajectory
starting at `x₀ ∈ V` remains in `V` for all `t ≥ 0`. -/
def IsVInvariant (F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N))
    (z : ℝ → D) (V : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∀ x₀ ∈ V, ∀ t : ℝ, 0 ≤ t → reservoirSol F z x₀ t ∈ V

/-- Defining equality for `IsVInvariant`. -/
theorem isVInvariant_def (F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N))
    (z : ℝ → D) (V : Set (EuclideanSpace ℝ (Fin N))) :
    IsVInvariant F z V ↔ ∀ x₀ ∈ V, ∀ t : ℝ, 0 ≤ t → reservoirSol F z x₀ t ∈ V := Iff.rfl

/-- Uniform `V`-asymptotic stability of `{z m}_{m ∈ M}`: a positive decay envelope `ψ → 0`
uniformly bounds `‖reservoirSol F (z m) x₀ t - reservoirSol F (z m) y₀ t‖` for `x₀, y₀ ∈ V`
and `t ≥ 0`. -/
def IsUniformVAsymptoticallyStable {M : Type*}
    (F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N))
    (z : M → ℝ → D) (V : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∃ ψ : ℝ → ℝ, (∀ t ≥ 0, 0 < ψ t) ∧ Tendsto ψ atTop (𝓝 0) ∧
    ∀ m x₀ y₀, x₀ ∈ V → y₀ ∈ V → ∀ t ≥ 0,
      ‖reservoirSol F (z m) x₀ t - reservoirSol F (z m) y₀ t‖ ≤ ψ t

/-- Defining equality for `IsUniformVAsymptoticallyStable`. -/
theorem isUniformVAsymptoticallyStable_def {M : Type*}
    (F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N))
    (z : M → ℝ → D) (V : Set (EuclideanSpace ℝ (Fin N))) :
    IsUniformVAsymptoticallyStable F z V ↔
      ∃ ψ : ℝ → ℝ, (∀ t ≥ 0, 0 < ψ t) ∧ Tendsto ψ atTop (𝓝 0) ∧
        ∀ m x₀ y₀, x₀ ∈ V → y₀ ∈ V → ∀ t ≥ 0,
          ‖reservoirSol F (z m) x₀ t - reservoirSol F (z m) y₀ t‖ ≤ ψ t := Iff.rfl

/-- Lie derivative of `u : M → EuclideanSpace ℝ (Fin N)` along a flow `φ : Flow ℝ M` at `m`,
defined as the time derivative of `t ↦ u (φ t m)` at `t = 0`. -/
@[expose] noncomputable def lieDeriv {M : Type*} [TopologicalSpace M]
    (φ : Flow ℝ M) (u : M → EuclideanSpace ℝ (Fin N)) (m : M) : EuclideanSpace ℝ (Fin N) :=
  deriv (fun t : ℝ ↦ u (φ t m)) 0

/-- Defining equality for `lieDeriv`. -/
theorem lieDeriv_def {M : Type*} [TopologicalSpace M]
    (φ : Flow ℝ M) (u : M → EuclideanSpace ℝ (Fin N)) (m : M) :
    lieDeriv φ u m = deriv (fun t : ℝ ↦ u (φ t m)) 0 := rfl

/-- Evaluation of `lieDeriv` from a `HasDerivAt` certificate at `0`. -/
theorem lieDeriv_eq_of_hasDerivAt {M : Type*} [TopologicalSpace M]
    {φ : Flow ℝ M} {u : M → EuclideanSpace ℝ (Fin N)} {m : M} {y : EuclideanSpace ℝ (Fin N)}
    (hu : HasDerivAt (fun t : ℝ ↦ u (φ t m)) y 0) : lieDeriv φ u m = y := hu.deriv

/-- On a smooth manifold `M`, the flow of a complete `C¹` vector field `v` via
`TauCeti.globalFlow` realizes `lieDeriv` as `mvfderiv I u m (v m)`. -/
theorem lieDeriv_globalFlow_eq_mvfderiv
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
    [BoundarylessManifold I M] {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hcomplete : TauCeti.IsCompleteVectorField v)
    {u : M → EuclideanSpace ℝ (Fin N)} {m : M}
    (hu : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) u m) :
    lieDeriv (TauCeti.globalFlow v hv hcomplete) u m = mvfderiv I u m (v m) := by
  let γ : ℝ → M := fun t ↦ TauCeti.globalFlow v hv hcomplete t m
  have hγ := TauCeti.isMIntegralCurve_globalFlow hv hcomplete m
  have hγ0 : γ 0 = m := (TauCeti.globalFlow v hv hcomplete).map_zero_apply m
  have hu' : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) u (γ 0) := by
    simpa only [hγ0] using hu
  have hd : HasDerivAt (u ∘ γ) (mvfderiv I u (γ 0) (v (γ 0))) 0 :=
    TauCeti.Manifold.hasDerivAt_comp_curve hu' (hγ 0)
  have heq := lieDeriv_eq_of_hasDerivAt hd; rwa [hγ0] at heq

section FlowGS

variable {M : Type*} [TopologicalSpace M]

/-- `V`-generalised synchronisation: for every `r ∈ V` and `m : M`,
`‖f (φ t m) - reservoirSol F (fun s ↦ ω (φ s m)) r t‖ → 0` as `t → atTop`. -/
def IsVGS (F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (ω : M → D) (V : Set (EuclideanSpace ℝ (Fin N)))
    (f : M → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ r ∈ V, ∀ m : M,
    Tendsto (fun t ↦ ‖f (φ t m) - reservoirSol F (fun s ↦ ω (φ s m)) r t‖) atTop (𝓝 0)

theorem isVGS_def (F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (ω : M → D) (V : Set (EuclideanSpace ℝ (Fin N)))
    (f : M → EuclideanSpace ℝ (Fin N)) :
    IsVGS F φ ω V f ↔ ∀ r ∈ V, ∀ m : M,
      Tendsto (fun t ↦ ‖f (φ t m) - reservoirSol F (fun s ↦ ω (φ s m)) r t‖) atTop (𝓝 0) :=
  Iff.rfl

/-- Ambient (`C^0(M, ℝ^N)`) uniform `V`-generalised synchronisation: continuous `f` with a
positive decay envelope `ψ → 0` bounding `‖f (φ t m) - x^r_m(t)‖` uniformly over `r ∈ V`,
`m : M`, and `t ≥ 0`. -/
def IsUniformVGSAmbient (F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (ω : M → D) (V : Set (EuclideanSpace ℝ (Fin N)))
    (f : M → EuclideanSpace ℝ (Fin N)) : Prop :=
  Continuous f ∧ ∃ ψ : ℝ → ℝ, (∀ t ≥ 0, 0 < ψ t) ∧ Tendsto ψ atTop (𝓝 0) ∧
    ∀ r ∈ V, ∀ m : M, ∀ t ≥ 0,
      ‖f (φ t m) - reservoirSol F (fun s ↦ ω (φ s m)) r t‖ ≤ ψ t

theorem isUniformVGSAmbient_def (F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (ω : M → D) (V : Set (EuclideanSpace ℝ (Fin N)))
    (f : M → EuclideanSpace ℝ (Fin N)) :
    IsUniformVGSAmbient F φ ω V f ↔
      Continuous f ∧ ∃ ψ : ℝ → ℝ, (∀ t ≥ 0, 0 < ψ t) ∧ Tendsto ψ atTop (𝓝 0) ∧
        ∀ r ∈ V, ∀ m : M, ∀ t ≥ 0,
          ‖f (φ t m) - reservoirSol F (fun s ↦ ω (φ s m)) r t‖ ≤ ψ t := Iff.rfl

/-- Uniform `V`-generalised synchronisation into `V`: `Continuous f`, `∀ m, f m ∈ V`, and the
uniform decay envelope property of `IsUniformVGSAmbient`. -/
def IsUniformVGS (F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (ω : M → D) (V : Set (EuclideanSpace ℝ (Fin N)))
    (f : M → EuclideanSpace ℝ (Fin N)) : Prop :=
  Continuous f ∧ (∀ m, f m ∈ V) ∧ ∃ ψ : ℝ → ℝ, (∀ t ≥ 0, 0 < ψ t) ∧ Tendsto ψ atTop (𝓝 0) ∧
    ∀ r ∈ V, ∀ m : M, ∀ t ≥ 0,
      ‖f (φ t m) - reservoirSol F (fun s ↦ ω (φ s m)) r t‖ ≤ ψ t

theorem isUniformVGS_def (F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (ω : M → D) (V : Set (EuclideanSpace ℝ (Fin N)))
    (f : M → EuclideanSpace ℝ (Fin N)) :
    IsUniformVGS F φ ω V f ↔
      Continuous f ∧ (∀ m, f m ∈ V) ∧ ∃ ψ : ℝ → ℝ, (∀ t ≥ 0, 0 < ψ t) ∧ Tendsto ψ atTop (𝓝 0) ∧
        ∀ r ∈ V, ∀ m : M, ∀ t ≥ 0,
          ‖f (φ t m) - reservoirSol F (fun s ↦ ω (φ s m)) r t‖ ≤ ψ t := Iff.rfl

/-- Every `IsUniformVGS` is an `IsUniformVGSAmbient`. -/
theorem IsUniformVGS.isUniformVGSAmbient
    {F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N)}
    {φ : Flow ℝ M} {ω : M → D} {V : Set (EuclideanSpace ℝ (Fin N))}
    {f : M → EuclideanSpace ℝ (Fin N)} (h : IsUniformVGS F φ ω V f) :
    IsUniformVGSAmbient F φ ω V f := ⟨h.1, h.2.2⟩

/-- Every `IsUniformVGSAmbient` satisfies pointwise `IsVGS`. -/
theorem IsUniformVGSAmbient.isVGS
    {F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N)}
    {φ : Flow ℝ M} {ω : M → D} {V : Set (EuclideanSpace ℝ (Fin N))}
    {f : M → EuclideanSpace ℝ (Fin N)} (h : IsUniformVGSAmbient F φ ω V f) :
    IsVGS F φ ω V f := fun r hr m ↦ by
  obtain ⟨_, ψ, _, hψ0, hbound⟩ := h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hψ0
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop 0).mono fun t ht ↦ hbound r hr m t ht)

end FlowGS

end ReservoirDefs

/-! ### 2. Cocycle Identity (`notation_lemma`) and Continuous Dependence -/

section CocycleAndContinuity

private lemma continuous_reservoirSol_init {N : ℕ} {D : Type*} [TopologicalSpace D]
    {F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N)} {K : ℝ}
    (hF_cont : Continuous (Function.uncurry F))
    (hF_lip : ∀ d x y, ‖F x d - F y d‖ ≤ K * ‖x - y‖) {z : ℝ → D} (hz : Continuous z) (t : ℝ) :
    Continuous fun x₀ : EuclideanSpace ℝ (Fin N) ↦ reservoirSol F z x₀ t := by
  have hle : ∀ x₀ y₀, dist (reservoirSol F z x₀ t) (reservoirSol F z y₀ t) ≤
      dist x₀ y₀ * Real.exp (K * |t - 0|) := fun x₀ y₀ ↦ by
    simpa only [reservoirSol_def, ODE.nonautFlowGlobal_def] using ODE.dist_nonautFlow_self_le
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
      (continuous_drive hF_cont hz).continuousOn (fun τ _ x y ↦ hF_lip (z τ) x y) x₀ y₀
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have hC : 0 < Real.exp (K * |t - 0|) := Real.exp_pos _
  exact ⟨ε / Real.exp (K * |t - 0|), div_pos hε hC, fun {y₀} hy₀ ↦
    (hle y₀ x₀).trans_lt ((lt_div_iff₀ hC).mp hy₀)⟩

section FlowDrive

variable {N : ℕ} {D M : Type*} [TopologicalSpace D] [TopologicalSpace M]
variable {F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N)} {K : ℝ}
variable (hF_cont : Continuous (Function.uncurry F))
variable (hF_lip : ∀ d x y, ‖F x d - F y d‖ ≤ K * ‖x - y‖)
variable (φ : Flow ℝ M) {ω : M → D} (hω : Continuous ω)
include hF_cont hF_lip φ hω

/-- General time-shift cocycle identity for flow-driven reservoir solutions. -/
theorem reservoirSol_shift (r : EuclideanSpace ℝ (Fin N)) (m : M) (t₁ t₂ : ℝ) :
    reservoirSol F (fun u ↦ ω (φ u m)) r (t₁ + t₂) =
      reservoirSol F (fun u ↦ ω (φ u (φ t₁ m)))
        (reservoirSol F (fun u ↦ ω (φ u m)) r t₁) t₂ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun τ ↦ reservoirSol F (fun u ↦ ω (φ u m)) r (τ + t₁)
  have hz₁ : Continuous fun u ↦ ω (φ u m) := hω.comp (φ.continuous continuous_id continuous_const)
  have hz₂ : Continuous fun u ↦ ω (φ u (φ t₁ m)) :=
    hω.comp (φ.continuous continuous_id continuous_const)
  have hγ_deriv : ∀ τ : ℝ, HasDerivAt γ (F (γ τ) (ω (φ τ (φ t₁ m)))) τ := fun τ ↦ by
    have h1 := hasDerivAt_reservoirSol hF_cont hF_lip hz₁ r (τ + t₁)
    have h2 : HasDerivAt (fun s : ℝ ↦ s + t₁) 1 τ := by simpa using (hasDerivAt_id τ).add_const t₁
    simpa only [γ, Function.comp_def, one_smul, φ.map_add] using h1.scomp τ h2
  simpa only [γ, add_comm t₂ t₁] using
    eq_reservoirSol_of_hasDerivAt hF_cont hF_lip hz₂ (by simp [γ]) hγ_deriv t₂

/-- Cocycle identity `notation_lemma` for arbitrary `s σ : ℝ` and
`r : EuclideanSpace ℝ (Fin N)`. -/
theorem notation_lemma (r : EuclideanSpace ℝ (Fin N)) (m : M) (s σ : ℝ) :
    reservoirSol F (fun t ↦ ω (φ t (φ (-σ) m))) r σ =
      reservoirSol F (fun t ↦ ω (φ t (φ (-s) m)))
        (reservoirSol F (fun t ↦ ω (φ t (φ (-σ) m))) r (σ - s)) s := by
  have hpt : φ (σ - s) (φ (-σ) m) = φ (-s) m := by
    rw [← φ.map_add, show σ - s + -σ = -s by ring]
  simpa only [sub_add_cancel, hpt] using
    reservoirSol_shift hF_cont hF_lip φ hω r (φ (-σ) m) (σ - s) s

private lemma continuous_reservoirSol_flow (r : EuclideanSpace ℝ (Fin N)) (s : ℝ) :
    Continuous fun m : M ↦ reservoirSol F (fun τ ↦ ω (φ τ (φ (-s) m))) r s := by
  rw [continuous_iff_continuousAt]; intro m₀; rw [Metric.continuousAt_iff']; intro η hη
  let K' : ℝ := max K 0
  have hF_lip' : ∀ d x y, ‖F x d - F y d‖ ≤ K' * ‖x - y‖ := fun d x y ↦
    (hF_lip d x y).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _))
  have hgr_cont : Tendsto (fun ε ↦ gronwallBound 0 K' ε |s - 0|) (𝓝 0) (𝓝 0) := by
    simpa only [gronwallBound_ε0_δ0] using
      ((gronwallBound_continuous_ε 0 K' |s - 0|).continuousAt (x := 0)).tendsto
  obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hgr_cont η hη
  let ε : ℝ := δ / 2
  have hεpos : 0 < ε := half_pos hδpos
  have hgr_lt : gronwallBound 0 K' ε |s - 0| < η := by
    have hd : dist ε 0 < δ := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hεpos] using half_lt_self hδpos
    simpa only [Real.dist_eq, sub_zero] using (le_abs_self _).trans_lt (hδ hd)
  let z : M → ℝ → D := fun m τ ↦ ω (φ τ (φ (-s) m))
  have hz_cont : ∀ m, Continuous (z m) :=
    fun m ↦ hω.comp (φ.continuous continuous_id continuous_const)
  let γ : M → ℝ → EuclideanSpace ℝ (Fin N) := fun m τ ↦ reservoirSol F (z m) r τ
  have hγ_cont : ∀ m, Continuous (γ m) := fun m ↦ continuous_iff_continuousAt.mpr fun τ ↦
    (hasDerivAt_reservoirSol hF_cont hF_lip (hz_cont m) r τ).continuousAt
  let H : M → ℝ → ℝ := fun m τ ↦ ‖F (γ m₀ τ) (z m τ) - F (γ m₀ τ) (z m₀ τ)‖
  have hH_cont : Continuous (uncurry H) :=
    ((hF_cont.comp (((hγ_cont m₀).comp continuous_snd).prodMk
      (hω.comp (φ.continuous continuous_snd (φ.continuous continuous_const continuous_fst))))).sub
      (hF_cont.comp (((hγ_cont m₀).comp continuous_snd).prodMk
        ((hz_cont m₀).comp continuous_snd)))).norm
  have hP : ∀ τ ∈ Icc (min 0 s) (max 0 s), ∀ᶠ p : M × ℝ in 𝓝 (m₀, τ), H p.1 p.2 < ε :=
    fun τ _ ↦ (hH_cont.continuousAt (x := (m₀, τ))).eventually
      (by simp only [uncurry_apply_pair, show H m₀ τ = 0 by simp [H]]; exact Iio_mem_nhds hεpos)
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun m τ ↦ H m τ < ε) hP] with m hm
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun τ ↦ γ m τ - γ m₀ τ) (f' := fun τ ↦ F (γ m τ) (z m τ) - F (γ m₀ τ) (z m₀ τ))
    (a := min 0 s) (b := max 0 s) (t₀ := 0) (δ := 0) (K := K') (ε := ε)
    ⟨min_le_left _ _, le_max_left _ _⟩ ((hγ_cont m).sub (hγ_cont m₀)).continuousOn
    (fun τ _ ↦ (hasDerivAt_reservoirSol hF_cont hF_lip (hz_cont m) r τ).sub
      (hasDerivAt_reservoirSol hF_cont hF_lip (hz_cont m₀) r τ)) (by simp [γ])
    (fun τ hτ ↦ by
      have htri : ‖F (γ m τ) (z m τ) - F (γ m₀ τ) (z m₀ τ)‖ ≤
          ‖F (γ m τ) (z m τ) - F (γ m₀ τ) (z m τ)‖ + H m τ := by
        simpa only [H, sub_add_sub_cancel] using
          norm_add_le (F (γ m τ) (z m τ) - F (γ m₀ τ) (z m τ))
            (F (γ m₀ τ) (z m τ) - F (γ m₀ τ) (z m₀ τ))
      exact htri.trans (add_le_add (hF_lip' _ _ _) (hm τ (Ioo_subset_Icc_self hτ)).le))
    s ⟨min_le_right _ _, le_max_right _ _⟩
  rw [dist_eq_norm]; exact hgr.trans_lt hgr_lt

end FlowDrive

end CocycleAndContinuity

/-! ### 3. Equivalence of Uniform `V`-Asymptotic Stability and Uniform `V`-GS -/

section Equivalence

/-- Every `IsUniformVGSAmbient` implies `IsUniformVAsymptoticallyStable` unconditionally
(via triangle inequality with envelope `2 * ψ t`). -/
theorem isUniformVAsymptoticallyStable_of_isUniformVGSAmbient
    {N : ℕ} {D M : Type*} [TopologicalSpace M]
    {F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N)}
    {φ : Flow ℝ M} {ω : M → D} {V : Set (EuclideanSpace ℝ (Fin N))}
    {f : M → EuclideanSpace ℝ (Fin N)} (h : IsUniformVGSAmbient F φ ω V f) :
    IsUniformVAsymptoticallyStable F (fun m s ↦ ω (φ s m)) V := by
  obtain ⟨_, ψ, hψpos, hψ0, hbound⟩ := h
  refine ⟨fun t ↦ 2 * ψ t, fun t ht ↦ mul_pos zero_lt_two (hψpos t ht),
    by simpa only [mul_zero] using hψ0.const_mul 2, fun m x₀ y₀ hx₀ hy₀ t ht ↦ ?_⟩
  calc ‖reservoirSol F (fun s ↦ ω (φ s m)) x₀ t - reservoirSol F (fun s ↦ ω (φ s m)) y₀ t‖
    _ = ‖(reservoirSol F (fun s ↦ ω (φ s m)) x₀ t - f (φ t m)) +
          (f (φ t m) - reservoirSol F (fun s ↦ ω (φ s m)) y₀ t)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖reservoirSol F (fun s ↦ ω (φ s m)) x₀ t - f (φ t m)‖ +
          ‖f (φ t m) - reservoirSol F (fun s ↦ ω (φ s m)) y₀ t‖ := norm_add_le _ _
    _ = ‖f (φ t m) - reservoirSol F (fun s ↦ ω (φ s m)) x₀ t‖ +
          ‖f (φ t m) - reservoirSol F (fun s ↦ ω (φ s m)) y₀ t‖ := by rw [norm_sub_rev]
    _ ≤ ψ t + ψ t := add_le_add (hbound x₀ hx₀ m t ht) (hbound y₀ hy₀ m t ht)
    _ = 2 * ψ t := (two_mul (ψ t)).symm

section EqvDeriv

variable {N : ℕ} {D M : Type*} [TopologicalSpace D] [TopologicalSpace M]
variable {F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N)} {K : ℝ}
variable (hF_cont : Continuous (Function.uncurry F))
variable (hF_lip : ∀ d x y, ‖F x d - F y d‖ ≤ K * ‖x - y‖)
variable {φ : Flow ℝ M} {ω : M → D} (hω : Continuous ω)
include hF_cont hF_lip hω

private lemma gs_ode_of_tendsto (r : EuclideanSpace ℝ (Fin N)) {f : M → EuclideanSpace ℝ (Fin N)}
    (hx_lim : ∀ p : M, Tendsto
      (fun s ↦ reservoirSol F (fun τ ↦ ω (φ τ (φ (-s) p))) r s) atTop (𝓝 (f p)))
    (m : M) :
    HasDerivAt (fun t ↦ f (φ t m)) (F (f m) (ω m)) 0 ∧ lieDeriv φ f m = F (f m) (ω m) := by
  have hf_ode : ∀ t : ℝ, f (φ t m) = reservoirSol F (fun s ↦ ω (φ s m)) (f m) t := fun t ↦ by
    have h1 : Tendsto (fun s ↦ reservoirSol F (fun τ ↦ ω (φ τ m))
          (reservoirSol F (fun τ ↦ ω (φ τ (φ (-s) m))) r s) t)
        atTop (𝓝 (reservoirSol F (fun τ ↦ ω (φ τ m)) (f m) t)) :=
      ((continuous_reservoirSol_init hF_cont hF_lip
        (hω.comp (φ.continuous continuous_id continuous_const)) t).continuousAt).tendsto.comp
        (hx_lim m)
    have h2 : Tendsto (fun s ↦ reservoirSol F (fun τ ↦ ω (φ τ (φ (-(s + t)) (φ t m)))) r (s + t))
        atTop (𝓝 (f (φ t m))) :=
      (hx_lim (φ t m)).comp (tendsto_id.atTop_add (tendsto_const_nhds (x := t)))
    refine tendsto_nhds_unique h2 (h1.congr fun s ↦ ?_)
    have hp1 : φ s (φ (-s) m) = m := by rw [← φ.map_add, add_neg_cancel, φ.map_zero_apply]
    have hp2 : φ (-(s + t)) (φ t m) = φ (-s) m := by
      rw [← φ.map_add, show -(s + t) + t = -s by ring]
    simpa only [hp1, hp2] using (reservoirSol_shift hF_cont hF_lip φ hω r (φ (-s) m) s t).symm
  have hd : HasDerivAt (fun t ↦ f (φ t m)) (F (f m) (ω m)) 0 := by
    have hcongr : (fun t ↦ f (φ t m)) = reservoirSol F (fun s ↦ ω (φ s m)) (f m) :=
      funext hf_ode
    simpa only [hcongr, reservoirSol_zero, φ.map_zero_apply] using
      hasDerivAt_reservoirSol_flow hF_cont hF_lip φ hω m (f m) 0
  exact ⟨hd, lieDeriv_eq_of_hasDerivAt hd⟩

/-- Any `IsUniformVGSAmbient` (when `V.Nonempty`) automatically solves the reservoir flow ODE and
the Lie-derivative PDE `lieDeriv φ f m = F (f m) (ω m)`. -/
theorem hasDerivAt_of_isUniformVGSAmbient
    {V : Set (EuclideanSpace ℝ (Fin N))} (hVne : V.Nonempty)
    {f : M → EuclideanSpace ℝ (Fin N)} (hf : IsUniformVGSAmbient F φ ω V f) (m : M) :
    HasDerivAt (fun t ↦ f (φ t m)) (F (f m) (ω m)) 0 ∧ lieDeriv φ f m = F (f m) (ω m) := by
  obtain ⟨r, hr⟩ := hVne
  obtain ⟨_, ψ, _, hψ0, hbound⟩ := hf
  refine gs_ode_of_tendsto hF_cont hF_lip hω r (fun p ↦ tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hψ0
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun s hs ↦ ?_))) m
  have hp : φ s (φ (-s) p) = p := by rw [← φ.map_add, add_neg_cancel, φ.map_zero_apply]
  simpa only [hp, norm_sub_rev] using hbound r hr (φ (-s) p) s hs

end EqvDeriv

section EqvMain

variable {N : ℕ} {D M : Type*} [TopologicalSpace D] [TopologicalSpace M]
variable {F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N)} {K : ℝ}
variable (hF_cont : Continuous (Function.uncurry F))
variable (hF_lip : ∀ d x y, ‖F x d - F y d‖ ≤ K * ‖x - y‖)
variable (φ : Flow ℝ M) {ω : M → D} (hω : Continuous ω)
variable {V : Set (EuclideanSpace ℝ (Fin N))} (hVne : V.Nonempty)
variable (hVinv : ∀ m : M, IsVInvariant F (fun s ↦ ω (φ s m)) V)
include hF_cont hF_lip φ hω hVne hVinv

private lemma gs_iff_as_forward
    (has : IsUniformVAsymptoticallyStable F (fun m s ↦ ω (φ s m)) V) :
    ∃ f : M → EuclideanSpace ℝ (Fin N),
      Continuous f ∧ (∀ m, f m ∈ closure V) ∧ IsUniformVGSAmbient F φ ω V f ∧
        (∀ m, HasDerivAt (fun t ↦ f (φ t m)) (F (f m) (ω m)) 0) ∧
        (∀ m, lieDeriv φ f m = F (f m) (ω m)) := by
  obtain ⟨r, hr⟩ := hVne
  obtain ⟨ψ, hψpos, hψ0, hψ_bound⟩ := has
  let g : ℝ → M → EuclideanSpace ℝ (Fin N) := fun s m ↦
    reservoirSol F (fun τ ↦ ω (φ τ (φ (-s) m))) r s
  have hg_cauchy : ∀ (s σ : ℝ), 0 ≤ s → s ≤ σ → ∀ m : M, ‖g s m - g σ m‖ ≤ ψ s :=
    fun s σ hs hσ m ↦ by
      simpa only [g, ← notation_lemma hF_cont hF_lip φ hω r m s σ] using
        hψ_bound (φ (-s) m) r _ hr (hVinv (φ (-σ) m) r hr (σ - s) (sub_nonneg.mpr hσ)) s hs
  have hg_conv : ∀ m : M, ∃ l, Tendsto (fun s ↦ g s m) atTop (𝓝 l) := fun m ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp hψ0 (ε / 2) (half_pos hε)
    let S' : ℝ := max S 0
    have hS' : ψ S' < ε / 2 := by
      have hd := hS S' (le_max_left S 0)
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hψpos S' (le_max_right S 0))] at hd
    refine ⟨S', fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    rw [dist_eq_norm, ← sub_add_sub_cancel (g s₁ m) (g S' m) (g s₂ m)]
    calc ‖g s₁ m - g S' m + (g S' m - g s₂ m)‖
      _ ≤ ‖g S' m - g s₁ m‖ + ‖g S' m - g s₂ m‖ := by
          rw [← norm_sub_rev (g s₁ m)]; exact norm_add_le _ _
      _ ≤ ψ S' + ψ S' := add_le_add (hg_cauchy S' s₁ (le_max_right S 0) hs₁ m)
          (hg_cauchy S' s₂ (le_max_right S 0) hs₂ m)
      _ < ε / 2 + ε / 2 := add_lt_add hS' hS'
      _ = ε := add_halves ε
  choose f hf_tendsto using hg_conv
  have hf_cont : Continuous f := by
    have hunif : TendstoUniformly g f atTop := Metric.tendstoUniformly_iff.mpr fun ε hε ↦ by
      obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp hψ0 ε hε
      refine (eventually_ge_atTop (max S 0)).mono fun s hs m ↦ ?_
      have hs0 := (le_max_right S 0).trans hs
      have hd := hS s ((le_max_left S 0).trans hs)
      rw [Real.dist_eq, sub_zero, abs_of_pos (hψpos s hs0)] at hd
      rw [dist_eq_norm, norm_sub_rev]
      exact (le_of_tendsto ((tendsto_const_nhds.sub (hf_tendsto m)).norm)
        ((eventually_ge_atTop s).mono fun σ hσ ↦ hg_cauchy s σ hs0 hσ m)).trans_lt hd
    exact hunif.continuous (Eventually.of_forall fun s ↦
      continuous_reservoirSol_flow hF_cont hF_lip φ hω r s).frequently
  have hf_cl : ∀ m, f m ∈ closure V := fun m ↦ mem_closure_of_tendsto (hf_tendsto m)
    ((eventually_ge_atTop 0).mono fun s hs ↦ hVinv (φ (-s) m) r hr s hs)
  have hf_vgs : IsUniformVGSAmbient F φ ω V f := by
    refine ⟨hf_cont, ψ, hψpos, hψ0, fun ρ hρ m t ht ↦ ?_⟩
    let y : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦
      reservoirSol F (fun τ ↦ ω (φ τ (φ (-s) m))) ρ s
    have hflow_id : ∀ s : ℝ, reservoirSol F (fun τ ↦ ω (φ τ m)) (y s) t =
        reservoirSol F (fun τ ↦ ω (φ τ (φ (-(s + t)) (φ t m)))) ρ (s + t) := fun s ↦ by
      have h2 : φ s (φ (-s) m) = m := by rw [← φ.map_add, add_neg_cancel, φ.map_zero_apply]
      have h3 : φ (-(s + t)) (φ t m) = φ (-s) m := by
        rw [← φ.map_add, show -(s + t) + t = -s by ring]
      simpa only [y, h2, h3] using (reservoirSol_shift hF_cont hF_lip φ hω ρ (φ (-s) m) s t).symm
    have htadd : Tendsto (fun s : ℝ ↦ s + t) atTop atTop :=
      tendsto_id.atTop_add (tendsto_const_nhds (x := t))
    have hy_lim : Tendsto (fun s ↦
        reservoirSol F (fun τ ↦ ω (φ τ m)) (y s) t) atTop (𝓝 (f (φ t m))) := by
      have hdiff : Tendsto (fun s ↦
          reservoirSol F (fun τ ↦ ω (φ τ (φ (-(s + t)) (φ t m)))) ρ (s + t) - g (s + t) (φ t m))
          atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
          tendsto_const_nhds (hψ0.comp htadd) (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((eventually_ge_atTop 0).mono fun s hs ↦ by
            simpa only [g, Function.comp_apply] using
              hψ_bound (φ (-(s + t)) (φ t m)) ρ r hρ hr (s + t) (add_nonneg hs ht)))
      have hsum := hdiff.add ((hf_tendsto (φ t m)).comp htadd)
      rw [zero_add] at hsum
      exact hsum.congr (fun s ↦ by simp only [hflow_id s, Function.comp_apply, sub_add_cancel])
    exact le_of_tendsto ((hy_lim.sub tendsto_const_nhds).norm)
      ((eventually_ge_atTop 0).mono fun s hs ↦
        hψ_bound m (y s) ρ (hVinv (φ (-s) m) ρ hρ s hs) hρ t ht)
  exact ⟨f, hf_cont, hf_cl, hf_vgs,
    fun m ↦ (gs_ode_of_tendsto hF_cont hF_lip hω r hf_tendsto m).1,
    fun m ↦ (gs_ode_of_tendsto hF_cont hF_lip hω r hf_tendsto m).2⟩

/-- Equivalence between uniform `V`-asymptotic stability and existence of a continuous ambient
uniform `V`-generalised synchronisation `f` (taking values in `closure V` and solving
`lieDeriv φ f m = F (f m) (ω m)`). -/
theorem gs_iff_as :
    (∃ f : M → EuclideanSpace ℝ (Fin N), IsUniformVGSAmbient F φ ω V f ∧
      (∀ m, f m ∈ closure V) ∧ (∀ m, HasDerivAt (fun t ↦ f (φ t m)) (F (f m) (ω m)) 0) ∧
      (∀ m, lieDeriv φ f m = F (f m) (ω m))) ↔
    IsUniformVAsymptoticallyStable F (fun m s ↦ ω (φ s m)) V := by
  refine ⟨fun ⟨_, hf, _⟩ ↦ isUniformVAsymptoticallyStable_of_isUniformVGSAmbient hf, fun has ↦ ?_⟩
  obtain ⟨f, _, hf_cl, hf_vgs, hf_deriv, hf_lie⟩ :=
    gs_iff_as_forward hF_cont hF_lip φ hω hVne hVinv has
  exact ⟨f, hf_vgs, hf_cl, hf_deriv, hf_lie⟩

/-- Closed-`V` equivalence between uniform `V`-asymptotic stability and existence of a uniform
`V`-generalised synchronisation `f : M → EuclideanSpace ℝ (Fin N)` with `∀ m, f m ∈ V` solving
`lieDeriv φ f m = F (f m) (ω m)`. -/
theorem gs_iff_as_of_isClosed (hVclosed : IsClosed V) :
    (∃ f : M → EuclideanSpace ℝ (Fin N), IsUniformVGS F φ ω V f ∧
      (∀ m, HasDerivAt (fun t ↦ f (φ t m)) (F (f m) (ω m)) 0) ∧
      (∀ m, lieDeriv φ f m = F (f m) (ω m))) ↔
    IsUniformVAsymptoticallyStable F (fun m s ↦ ω (φ s m)) V := by
  refine ⟨fun ⟨_, hf, _⟩ ↦
    isUniformVAsymptoticallyStable_of_isUniformVGSAmbient hf.isUniformVGSAmbient, fun has ↦ ?_⟩
  obtain ⟨f, hf_cont, hf_cl, ⟨_, ψ, hψpos, hψ0, hbound⟩, hf_deriv, hf_lie⟩ :=
    gs_iff_as_forward hF_cont hF_lip φ hω hVne hVinv has
  refine ⟨f, ⟨hf_cont, fun m ↦ ?_, ψ, hψpos, hψ0, hbound⟩, hf_deriv, hf_lie⟩
  rw [← hVclosed.closure_eq]; exact hf_cl m

end EqvMain

end Equivalence

/-! ### 4. Contraction Condition for Uniform `V`-Stability and `V`-GS (`GS_condition`) -/

section ContractionCondition

private lemma inner_sub_le_neg_mul_norm_sq_of_convex {N : ℕ} {D : Type*}
    {F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N)}
    {V : Set (EuclideanSpace ℝ (Fin N))} (hV_conv : Convex ℝ V)
    {z : D} (hFc1 : ContDiff ℝ 1 (fun x ↦ F x z)) {δ : ℝ}
    (hcontr : ∀ w ∈ V, ∀ v : EuclideanSpace ℝ (Fin N),
      inner ℝ v (fderiv ℝ (fun x ↦ F x z) w v) ≤ -δ * ‖v‖ ^ 2)
    {x y : EuclideanSpace ℝ (Fin N)} (hx : x ∈ V) (hy : y ∈ V) :
    inner ℝ (x - y) (F x z - F y z) ≤ -δ * ‖x - y‖ ^ 2 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun θ ↦ y + θ • (x - y)
  let g' : ℝ → EuclideanSpace ℝ (Fin N) := fun θ ↦ fderiv ℝ (fun w ↦ F w z) (γ θ) (x - y)
  have hg_deriv : ∀ θ : ℝ, HasDerivAt (fun r ↦ F (γ r) z) (g' θ) θ := fun θ ↦ by
    have hmul : HasDerivAt (fun r : ℝ ↦ r • (x - y)) ((1 : ℝ) • (x - y)) θ :=
      (hasDerivAt_id θ).smul_const (x - y)
    exact (hFc1.differentiable one_ne_zero (γ θ)).hasFDerivAt.comp_hasDerivAt θ
      (by simpa only [one_smul] using hmul.const_add y)
  have hg'_cont : Continuous g' := ((hFc1.continuous_fderiv one_ne_zero).comp
    (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hftc : F x z - F y z = ∫ θ in (0 : ℝ)..1, g' θ := by
    simpa [γ] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ hg_deriv θ) (hg'_cont.intervalIntegrable 0 1)).symm
  have hcomm : inner ℝ (x - y) (∫ θ in (0 : ℝ)..1, g' θ) =
      ∫ θ in (0 : ℝ)..1, inner ℝ (x - y) (g' θ) :=
    ((innerSL ℝ (x - y)).intervalIntegral_comp_comm (hg'_cont.intervalIntegrable 0 1)).symm
  calc inner ℝ (x - y) (F x z - F y z)
    _ = ∫ θ in (0 : ℝ)..1, inner ℝ (x - y) (g' θ) := by rw [hftc, hcomm]
    _ ≤ ∫ _ in (0 : ℝ)..1, (-δ * ‖x - y‖ ^ 2) := intervalIntegral.integral_mono_on zero_le_one
        ((continuous_const.inner hg'_cont).intervalIntegrable 0 1)
        continuousOn_const.intervalIntegrable fun θ hθ ↦
          hcontr (γ θ) (hV_conv.add_smul_sub_mem hy hx hθ) (x - y)
    _ = -δ * ‖x - y‖ ^ 2 := by simp

section ContractionMain

variable {N : ℕ} {D M : Type*} [TopologicalSpace D] [TopologicalSpace M]
variable {F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N)} {K : ℝ}
variable (hF_cont : Continuous (Function.uncurry F))
variable (hF_lip : ∀ d x y, ‖F x d - F y d‖ ≤ K * ‖x - y‖)
variable (φ : Flow ℝ M) {ω : M → D} (hω : Continuous ω)
variable (hF_c1 : ∀ z ∈ Set.range ω, ContDiff ℝ 1 (fun x ↦ F x z))
variable {V : Set (EuclideanSpace ℝ (Fin N))}
variable (hV_conv : Convex ℝ V) (hV_bdd : Bornology.IsBounded V)
variable (hV_inv : ∀ m : M, IsVInvariant F (fun s ↦ ω (φ s m)) V)
variable {δ : ℝ}
variable (hcontr : ∀ w ∈ V, ∀ z ∈ Set.range ω, ∀ v : EuclideanSpace ℝ (Fin N),
  inner ℝ v (fderiv ℝ (fun x ↦ F x z) w v) ≤ -δ * ‖v‖ ^ 2)
include hF_cont hF_lip φ hω hF_c1 hV_conv hV_bdd hV_inv hcontr

/-- Explicit exponential contraction bound for bounded convex `V`-invariant reservoir systems. -/
theorem norm_sub_reservoirSol_le_exp (m : M) {x₀ y₀ : EuclideanSpace ℝ (Fin N)}
    (hx₀ : x₀ ∈ V) (hy₀ : y₀ ∈ V) {t : ℝ} (ht : 0 ≤ t) :
    ‖reservoirSol F (fun s ↦ ω (φ s m)) x₀ t - reservoirSol F (fun s ↦ ω (φ s m)) y₀ t‖ ≤
      (Metric.diam V + 1) * Real.exp (-δ * t) := by
  let z : ℝ → D := fun s ↦ ω (φ s m)
  have hz : Continuous z := hω.comp (φ.continuous continuous_id continuous_const)
  let diff : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ reservoirSol F z x₀ s - reservoirSol F z y₀ s
  have hg_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun τ ↦ ‖diff τ‖ ^ 2) (2 * inner ℝ (diff s)
      (F (reservoirSol F z x₀ s) (z s) - F (reservoirSol F z y₀ s) (z s))) s := fun s _ ↦
    ((hasDerivAt_reservoirSol hF_cont hF_lip hz x₀ s).sub
      (hasDerivAt_reservoirSol hF_cont hF_lip hz y₀ s)).norm_sq
  have hgle : ∀ s ∈ Ici (0 : ℝ), 2 * inner ℝ (diff s) (F (reservoirSol F z x₀ s) (z s) -
      F (reservoirSol F z y₀ s) (z s)) ≤ -(2 * δ) * ‖diff s‖ ^ 2 := fun s hs ↦
    (mul_le_mul_of_nonneg_left (inner_sub_le_neg_mul_norm_sq_of_convex hV_conv
      (hF_c1 (z s) ⟨φ s m, rfl⟩) (fun w hw v ↦ hcontr w hw (z s) ⟨φ s m, rfl⟩ v)
      (hV_inv m x₀ hx₀ s hs) (hV_inv m y₀ hy₀ s hs)) zero_le_two).trans_eq (by ring)
  have hgr := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hg_deriv hgle ht
  have hdiam : ‖x₀ - y₀‖ ≤ Metric.diam V + 1 := by
    have hd := Metric.dist_le_diam_of_mem hV_bdd hx₀ hy₀; rw [dist_eq_norm] at hd; linarith
  have hbound : ‖diff t‖ ^ 2 ≤ ((Metric.diam V + 1) * Real.exp (-δ * t)) ^ 2 := by
    have hsq := sq_le_sq' (by linarith [norm_nonneg (x₀ - y₀), Metric.diam_nonneg (s := V)]) hdiam
    calc ‖diff t‖ ^ 2
      _ ≤ ‖x₀ - y₀‖ ^ 2 * Real.exp (-(2 * δ * t)) := by simpa [diff] using hgr
      _ ≤ (Metric.diam V + 1) ^ 2 * Real.exp (-(2 * δ * t)) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = ((Metric.diam V + 1) * Real.exp (-δ * t)) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hsq := sq_le_sq.mp hbound
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg
    (by linarith [Metric.diam_nonneg (s := V)]) (Real.exp_pos _).le)] at hsq

/-- Uniform `V`-asymptotic stability from the contraction condition (without requiring
`V.Nonempty`). -/
theorem gs_condition_as (hδ : 0 < δ) :
    IsUniformVAsymptoticallyStable F (fun m s ↦ ω (φ s m)) V := by
  refine ⟨fun t ↦ (Metric.diam V + 1) * Real.exp (-δ * t),
    fun t _ ↦ mul_pos (by linarith [Metric.diam_nonneg (s := V)]) (Real.exp_pos _), ?_,
    fun m x₀ y₀ hx₀ hy₀ t ht ↦ norm_sub_reservoirSol_le_exp hF_cont hF_lip φ hω hF_c1
      hV_conv hV_bdd hV_inv hcontr m hx₀ hy₀ ht⟩
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-δ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))
  simpa only [mul_zero] using hexp.const_mul (Metric.diam V + 1)

/-- Repaired contraction theorem `GS_condition`: on a nonempty bounded convex `V`-invariant
system satisfying uniform negative-definiteness of the spatial differential on `V × Set.range ω`,
the system is uniformly `V`-asymptotically stable and admits a continuous uniform `V`-GS
`f : M → closure V` solving `lieDeriv φ f m = F (f m) (ω m)`. -/
theorem gs_condition (hVne : V.Nonempty) (hδ : 0 < δ) :
    IsUniformVAsymptoticallyStable F (fun m s ↦ ω (φ s m)) V ∧
      ∃ f : M → EuclideanSpace ℝ (Fin N),
        Continuous f ∧ (∀ m, f m ∈ closure V) ∧ IsUniformVGSAmbient F φ ω V f ∧
          (∀ m, HasDerivAt (fun t ↦ f (φ t m)) (F (f m) (ω m)) 0) ∧
          (∀ m, lieDeriv φ f m = F (f m) (ω m)) := by
  have has := gs_condition_as hF_cont hF_lip φ hω hF_c1 hV_conv hV_bdd hV_inv hcontr hδ
  obtain ⟨f, hf_vgs, hf_cl, hf_deriv, hf_lie⟩ :=
    (gs_iff_as hF_cont hF_lip φ hω hVne hV_inv).mpr has
  exact ⟨has, f, hf_vgs.1, hf_cl, hf_vgs, hf_deriv, hf_lie⟩

/-- Closed-`V` variant of `gs_condition` yielding `IsUniformVGS F φ ω V f` (`∀ m, f m ∈ V`). -/
theorem gs_condition_of_isClosed (hVne : V.Nonempty) (hVclosed : IsClosed V) (hδ : 0 < δ) :
    IsUniformVAsymptoticallyStable F (fun m s ↦ ω (φ s m)) V ∧
      ∃ f : M → EuclideanSpace ℝ (Fin N), IsUniformVGS F φ ω V f ∧
        (∀ m, HasDerivAt (fun t ↦ f (φ t m)) (F (f m) (ω m)) 0) ∧
        (∀ m, lieDeriv φ f m = F (f m) (ω m)) := by
  have has := gs_condition_as hF_cont hF_lip φ hω hF_c1 hV_conv hV_bdd hV_inv hcontr hδ
  obtain ⟨f, hf_vgs, hf_deriv, hf_lie⟩ :=
    (gs_iff_as_of_isClosed hF_cont hF_lip φ hω hVne hV_inv hVclosed).mpr has
  exact ⟨has, f, hf_vgs, hf_deriv, hf_lie⟩

end ContractionMain

/-- Variant of `gs_condition_of_isClosed` assuming joint `C¹` regularity
`ContDiff ℝ 1 (Function.uncurry F)` on a normed input space `D`. -/
theorem gs_condition_of_contDiff {N : ℕ} {D M : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace M]
    {F : EuclideanSpace ℝ (Fin N) → D → EuclideanSpace ℝ (Fin N)} {K : ℝ}
    (hF_c1 : ContDiff ℝ 1 (Function.uncurry F))
    (hF_lip : ∀ d x y, ‖F x d - F y d‖ ≤ K * ‖x - y‖)
    (φ : Flow ℝ M) {ω : M → D} (hω : Continuous ω)
    {V : Set (EuclideanSpace ℝ (Fin N))} (hVne : V.Nonempty) (hVclosed : IsClosed V)
    (hV_conv : Convex ℝ V) (hV_bdd : Bornology.IsBounded V)
    (hV_inv : ∀ m : M, IsVInvariant F (fun s ↦ ω (φ s m)) V)
    {δ : ℝ} (hδ : 0 < δ)
    (hcontr : ∀ w ∈ V, ∀ z ∈ Set.range ω, ∀ v : EuclideanSpace ℝ (Fin N),
      inner ℝ v (fderiv ℝ (fun x ↦ F x z) w v) ≤ -δ * ‖v‖ ^ 2) :
    IsUniformVAsymptoticallyStable F (fun m s ↦ ω (φ s m)) V ∧
      ∃ f : M → EuclideanSpace ℝ (Fin N), IsUniformVGS F φ ω V f ∧
        (∀ m, HasDerivAt (fun t ↦ f (φ t m)) (F (f m) (ω m)) 0) ∧
        (∀ m, lieDeriv φ f m = F (f m) (ω m)) :=
  gs_condition_of_isClosed hF_c1.continuous hF_lip φ hω
    (fun _ _ ↦ hF_c1.comp (contDiff_id.prodMk contDiff_const))
    hV_conv hV_bdd hV_inv hcontr hVne hVclosed hδ

end ContractionCondition

/-! ### 5. Non-Vacuity Check on a Non-Degenerate 2D Convex Compact Set -/

section NonVacuity

/-- Concrete non-vacuity check on `N = 2`, `V = Metric.closedBall 0 1`, `F x z = -x`, and
translation flow `φ t m = t + m` on `ℝ` with `ω = Real.sin`: jointly satisfies every hypothesis
of `gs_condition_of_contDiff` and produces the uniform `V`-GS `f = 0`. -/
theorem gs_condition_nonempty_witness :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun x _ ↦ -x
    let V : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let φ : Flow ℝ ℝ :=
      { toFun := fun t m ↦ t + m, cont' := continuous_fst.add continuous_snd,
        map_add' := fun t₁ t₂ m ↦ by ring, map_zero' := fun m ↦ zero_add m }
    let ω : ℝ → ℝ := Real.sin
    V.Nonempty ∧ IsClosed V ∧ Convex ℝ V ∧ Bornology.IsBounded V ∧
      (∀ m, IsVInvariant F (fun s ↦ ω (φ s m)) V) ∧
      IsUniformVAsymptoticallyStable F (fun m s ↦ ω (φ s m)) V ∧
      IsUniformVGS F φ ω V (fun _ ↦ 0) ∧
      (∀ m, lieDeriv φ (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) m = F 0 (ω m)) := by
  intro F V φ ω
  have hF_c1 : ContDiff ℝ 1 (Function.uncurry F) := contDiff_fst.neg
  have hF_lip : ∀ (d : ℝ) (x y : EuclideanSpace ℝ (Fin 2)), ‖F x d - F y d‖ ≤ 1 * ‖x - y‖ :=
    fun d x y ↦ by simp only [F, neg_sub_neg, one_mul, norm_sub_rev, le_rfl]
  have hVne : V.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hVcl : IsClosed V := Metric.isClosed_closedBall
  have hVconv : Convex ℝ V := convex_closedBall 0 1
  have hVbdd : Bornology.IsBounded V := Metric.isBounded_closedBall
  have hsol : ∀ (z : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      reservoirSol F z x₀ t = Real.exp (-t) • x₀ := fun z x₀ t ↦
    (eq_reservoirSol_of_hasDerivAt hF_c1.continuous hF_lip (z := fun _ ↦ 0) continuous_const
      (x₀ := x₀) (γ := fun s ↦ Real.exp (-s) • x₀) (by simp) (fun s ↦ by
        simpa only [F, mul_neg, mul_one, neg_smul] using
          ((hasDerivAt_neg s).exp).smul_const x₀) t).symm
  have hVinv : ∀ m : ℝ, IsVInvariant F (fun s ↦ ω (φ s m)) V := fun m x₀ hx₀ t ht ↦ by
    rw [hsol, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hxnorm : ‖x₀‖ ≤ 1 := by simpa only [V, Metric.mem_closedBall, dist_zero_right] using hx₀
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    nlinarith [Real.exp_pos (-t), norm_nonneg x₀]
  have hcontr : ∀ w ∈ V, ∀ z ∈ Set.range ω, ∀ v : EuclideanSpace ℝ (Fin 2),
      inner ℝ v (fderiv ℝ (fun x ↦ F x z) w v) ≤ -(1 : ℝ) * ‖v‖ ^ 2 := fun w _ z _ v ↦ by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      -(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
    have hfd : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ F x z) w = L := L.hasFDerivAt.fderiv
    rw [hfd, neg_apply, ContinuousLinearMap.id_apply, inner_neg_right, real_inner_self_eq_norm_sq]
    linarith
  obtain ⟨has, _⟩ := gs_condition_of_contDiff hF_c1 hF_lip φ Real.continuous_sin
    hVne hVcl hVconv hVbdd hVinv one_pos hcontr
  refine ⟨hVne, hVcl, hVconv, hVbdd, hVinv, has, ?_, fun m ↦ by simp [F, lieDeriv_def]⟩
  refine ⟨continuous_const, fun _ ↦ Metric.mem_closedBall_self zero_le_one,
    fun t ↦ Real.exp (-t), fun t _ ↦ Real.exp_pos _,
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot, fun r hr m t _ ↦ ?_⟩
  rw [zero_sub, norm_neg, hsol, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (by simpa only [V, Metric.mem_closedBall, dist_zero_right] using hr)

end NonVacuity

end

end Papers.arxiv_2211_09515
