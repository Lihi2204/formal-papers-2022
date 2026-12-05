module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Gaset, Manuel Lainz, Arnau Mas,
   Xavier Rivas, "The Herglotz variational principle for dissipative field theories",
   arXiv:2211.17058, https://arxiv.org/abs/2211.17058, DOI:
   https://doi.org/10.1142/S2972458924500060. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Implicit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CurveInTotalSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Geometric Carriers and Action Operators for the Herglotz Principle in Mechanics

Shared definitions, chart-invariance lemmas, and Cauchy-problem infrastructure for Section 2 of
*The Herglotz variational principle for dissipative field theories* (`arXiv:2211.17058`) on smooth
boundaryless configuration manifolds `Q`, proved under standard Lean axioms:

1. **Curves, variations, and chart-invariant Herglotz equations**: velocity lift `tangentLift`,
   fixed-endpoint curve space `FixedEndpointCurve`, smooth variations `IsFixedEndpointVariation`,
   centered-chart partial derivatives `partialQ`, `partialV`, `partialZ`, fiberwise chart
   invariance `partialV_in_chart`, and `IsHerglotzSolution`.
2. **Implicit Cauchy problem and contact action**: action operator `herglotzActionODE` via
   `ODE.nonautFlow`, contact action functional `contactActionFunctional`, compact-set Lipschitz
   growth condition `LocallyUniformlyLipschitzInAction`, uniqueness via Gronwall, and integral
   representation `contactActionFunctional_eq_integral`.
3. **Vakonomic and non-holonomic curve spaces**: `ExtendedFixedCurve`, `extendedActionFunctional`,
   `constraintPhiL`, `ConstrainedHerglotzPaths`, `IsConstrainedCurveVariation`,
   `IsCriticalVakonomicAction`, vertical endomorphism `verticalEndomorphism`, Chetaev admissibility
   `chetaevAdmissible`, `lagrangianIntegralAction`, and `IsNonholonomicHerglotzMech`.

## Main declarations

* `Papers.arxiv_2211_17058.tangentLift`, `Papers.arxiv_2211_17058.FixedEndpointCurve`,
  `Papers.arxiv_2211_17058.IsFixedEndpointVariation`,
  `Papers.arxiv_2211_17058.IsHerglotzSolution`.
* `Papers.arxiv_2211_17058.herglotzActionODE`,
  `Papers.arxiv_2211_17058.contactActionFunctional`,
  `Papers.arxiv_2211_17058.IsCriticalContactAction`,
  `Papers.arxiv_2211_17058.LocallyUniformlyLipschitzInAction`.
* `Papers.arxiv_2211_17058.ExtendedFixedCurve`,
  `Papers.arxiv_2211_17058.extendedActionFunctional`,
  `Papers.arxiv_2211_17058.constraintPhiL`,
  `Papers.arxiv_2211_17058.ConstrainedHerglotzPaths`,
  `Papers.arxiv_2211_17058.IsCriticalVakonomicAction`.
* `Papers.arxiv_2211_17058.verticalEndomorphism`,
  `Papers.arxiv_2211_17058.chetaevAdmissible`,
  `Papers.arxiv_2211_17058.lagrangianIntegralAction`,
  `Papers.arxiv_2211_17058.IsNonholonomicHerglotzMech`.

## Source correspondence

* Section 2.1 (`\label{sect:MecImp}`, `\eqref{eq:Z_operator}`, `\eqref{contact_var_ode}`,
  `\eqref{eq:contact_action}`): `FixedEndpointCurve`, `IsFixedEndpointVariation`,
  `herglotzActionODE`, `contactActionFunctional`, `IsHerglotzSolution`, `IsCriticalContactAction`.
* Section 2.2 (`\label{subs:mechanicsLagMult}`, `\eqref{eq:lag_constraints}`):
  `ExtendedFixedCurve`, `extendedActionFunctional`, `constraintPhiL`, `ConstrainedHerglotzPaths`,
  `IsCriticalVakonomicAction`.
* Section 2.3: `verticalEndomorphism`, `chetaevAdmissible`,
  `lagrangianIntegralAction`, `IsNonholonomicHerglotzMech`.

## Formalization Notes

* Section 2.1 (`\eqref{contact_var_ode}`): global existence of `herglotzActionODE` on `[0, 1]`
  requires growth/Lipschitz control in `z` (`LocallyUniformlyLipschitzInAction`); see
  `riccati_blowup_counterexample` in `MechanicsImplicit.lean`.
* Section 2.3: the non-holonomic principle varies the Lagrangian
  integral `lagrangianIntegralAction` rather than `ζ(1) - ζ(0)`; see
  `unrepaired_nonholonomic_action_collapse` in `MechanicsNonholonomic.lean`.
-/

public section

namespace Papers.arxiv_2211_17058

open Bundle ContinuousLinearMap Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped ContDiff Manifold Topology

/-! ### 1. Curves, Variations, Charts, and the Herglotz Equations -/

section GeometryAndEquations

variable {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
  [TopologicalSpace Q] [ChartedSpace HQ Q]

/-- The velocity lift `t ↦ (c t, mfderiv 𝓘(ℝ, ℝ) IQ c t 1) ∈ TQ` of a curve `c : ℝ → Q`. -/
noncomputable def tangentLift (c : ℝ → Q) (t : ℝ) : TangentBundle IQ Q :=
  TotalSpace.mk' EQ (c t) (mfderiv 𝓘(ℝ, ℝ) IQ c t (1 : ℝ))

theorem tangentLift_def (c : ℝ → Q) (t : ℝ) :
    tangentLift IQ c t = TotalSpace.mk' EQ (c t) (mfderiv 𝓘(ℝ, ℝ) IQ c t (1 : ℝ)) := by rfl

@[simp, grind =]
theorem tangentLift_proj (c : ℝ → Q) (t : ℝ) : (tangentLift IQ c t).proj = c t := by rfl

@[simp, grind =]
theorem tangentLift_snd (c : ℝ → Q) (t : ℝ) :
    (tangentLift IQ c t).snd = mfderiv 𝓘(ℝ, ℝ) IQ c t (1 : ℝ) := by rfl

/-- Smooth curves `c : ℝ → Q` connecting `q₀` at `t = 0` to `q₁` at `t = 1`. -/
abbrev FixedEndpointCurve (q₀ q₁ : Q) : Type _ :=
  { c : C^∞⟮𝓘(ℝ, ℝ), ℝ; IQ, Q⟯ // c 0 = q₀ ∧ c 1 = q₁ }

/-- A smooth 1-parameter variation `C : ℝ → ℝ → Q` of `c : ℝ → Q` fixing the endpoints
`C s 0 = c 0` and `C s 1 = c 1` for all `s : ℝ`. -/
def IsFixedEndpointVariation (c : ℝ → Q) (C : ℝ → ℝ → Q) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞ (Function.uncurry C) ∧
    (∀ t : ℝ, C 0 t = c t) ∧ (∀ s : ℝ, C s 0 = c 0) ∧ (∀ s : ℝ, C s 1 = c 1)

theorem isFixedEndpointVariation_def (c : ℝ → Q) (C : ℝ → ℝ → Q) :
    IsFixedEndpointVariation IQ c C =
      (ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞ (Function.uncurry C) ∧
        (∀ t : ℝ, C 0 t = c t) ∧ (∀ s : ℝ, C s 0 = c 0) ∧ (∀ s : ℝ, C s 1 = c 1)) := by rfl

@[simp, grind =]
theorem isFixedEndpointVariation_iff (c : ℝ → Q) (C : ℝ → ℝ → Q) :
    IsFixedEndpointVariation IQ c C ↔
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞ (Function.uncurry C) ∧
        (∀ t : ℝ, C 0 t = c t) ∧ (∀ s : ℝ, C s 0 = c 0) ∧ (∀ s : ℝ, C s 1 = c 1) := by rfl

/-- The variation vector field `δc(t) := ∂_s|_{s=0} C(s, t) ∈ T_{C 0 t} Q`. -/
noncomputable def variationField (C : ℝ → ℝ → Q) (t : ℝ) : TangentSpace IQ (C 0 t) :=
  mfderiv 𝓘(ℝ, ℝ) IQ (fun s ↦ C s t) 0 (1 : ℝ)

theorem variationField_def (C : ℝ → ℝ → Q) :
    variationField IQ C = fun t ↦ mfderiv 𝓘(ℝ, ℝ) IQ (fun s ↦ C s t) 0 (1 : ℝ) := by rfl

@[simp, grind =]
theorem variationField_apply (C : ℝ → ℝ → Q) (t : ℝ) :
    variationField IQ C t = mfderiv 𝓘(ℝ, ℝ) IQ (fun s ↦ C s t) 0 (1 : ℝ) := by rfl

/-- Global partial derivative `∂L / ∂z` along the action variable `z : ℝ`. -/
noncomputable def partialZ (L : TangentBundle IQ Q × ℝ → ℝ) (p : TangentBundle IQ Q) (z : ℝ) :
    ℝ :=
  deriv (fun z' ↦ L (p, z')) z

theorem partialZ_def (L : TangentBundle IQ Q × ℝ → ℝ) (p : TangentBundle IQ Q) :
    partialZ IQ L p = fun z ↦ deriv (fun z' ↦ L (p, z')) z := by rfl

@[simp, grind =]
theorem partialZ_apply (L : TangentBundle IQ Q × ℝ → ℝ) (p : TangentBundle IQ Q) (z : ℝ) :
    partialZ IQ L p z = deriv (fun z' ↦ L (p, z')) z := by rfl

/-- Coordinate curve `t ↦ extChartAt IQ q₀ (c t)` of `c` in the preferred chart at `q₀`. -/
noncomputable def qChart (c : ℝ → Q) (q₀ : Q) (t : ℝ) : EQ :=
  extChartAt IQ q₀ (c t)

theorem qChart_def (c : ℝ → Q) (q₀ : Q) :
    qChart IQ c q₀ = fun t ↦ extChartAt IQ q₀ (c t) := by rfl

@[simp, grind =]
theorem qChart_apply (c : ℝ → Q) (q₀ : Q) (t : ℝ) :
    qChart IQ c q₀ t = extChartAt IQ q₀ (c t) := by rfl

section WithManifold
variable [IsManifold IQ ∞ Q]

/-- Joint smoothness of `(s, t) ↦ tangentLift IQ (C s) t` for a smooth 2-parameter map `C`. -/
theorem contMDiff_tangentLift_unc {C : ℝ → ℝ → Q}
    (hC : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞ (Function.uncurry C)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ.tangent ∞
      (fun p : ℝ × ℝ ↦ tangentLift IQ (C p.1) p.2) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hC ⊢
  intro p
  have hp : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) IQ ∞ (Function.uncurry C) p := hC p
  have hvel := hp.contMDiffAt_curveVelocity_snd (m := ∞) (by simp)
  simpa only [tangentLift_def, TauCeti.Manifold.curveVelocity_apply] using hvel

/-- Smoothness of `tangentLift IQ c` for a smooth curve `c : ℝ → Q`. -/
theorem contMDiff_tangentLift {c : ℝ → Q}
    (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) :
    ContMDiff 𝓘(ℝ, ℝ) IQ.tangent ∞ (tangentLift IQ c) := by
  have hC : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞
      (Function.uncurry fun (_ s : ℝ) ↦ c s) :=
    hc.comp contMDiff_snd
  have h0 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun t : ℝ ↦ ((0 : ℝ), t)) :=
    contMDiff_const.prodMk contMDiff_id
  exact (contMDiff_tangentLift_unc IQ hC).comp h0

/-- Chart-local representation `(q, v) ↦ TotalSpace.mk' EQ (φ⁻¹ q) ((triv_q₀).symmL ℝ (φ⁻¹ q) v)`
of `TQ` in the preferred chart at `q₀ : Q`. -/
noncomputable def chartLift (q₀ : Q) (q v : EQ) : TangentBundle IQ Q :=
  TotalSpace.mk' EQ ((extChartAt IQ q₀).symm q)
    ((trivializationAt EQ (TangentSpace IQ) q₀).symmL ℝ ((extChartAt IQ q₀).symm q) v)

theorem chartLift_def (q₀ : Q) (q v : EQ) :
    chartLift IQ q₀ q v =
      TotalSpace.mk' EQ ((extChartAt IQ q₀).symm q)
        ((trivializationAt EQ (TangentSpace IQ) q₀).symmL ℝ ((extChartAt IQ q₀).symm q) v) := by rfl

/-- A Lagrangian `L : TQ × ℝ → ℝ` expressed in the preferred chart at `q₀ : Q`. -/
noncomputable def chartL (L : TangentBundle IQ Q × ℝ → ℝ) (q₀ : Q) (q v : EQ) (z : ℝ) : ℝ :=
  L (chartLift IQ q₀ q v, z)

theorem chartL_def (L : TangentBundle IQ Q × ℝ → ℝ) (q₀ : Q) :
    chartL IQ L q₀ = fun q v z ↦ L (chartLift IQ q₀ q v, z) := by rfl

@[simp, grind =]
theorem chartL_apply (L : TangentBundle IQ Q × ℝ → ℝ) (q₀ : Q) (q v : EQ) (z : ℝ) :
    chartL IQ L q₀ q v z = L (chartLift IQ q₀ q v, z) := by rfl

/-- Coordinate velocity `t ↦ (triv_{q₀} (tangentLift IQ c t)).2` in the chart at `q₀`. -/
noncomputable def vChart (c : ℝ → Q) (q₀ : Q) (t : ℝ) : EQ :=
  (trivializationAt EQ (TangentSpace IQ) q₀ (tangentLift IQ c t)).2

theorem vChart_def (c : ℝ → Q) (q₀ : Q) :
    vChart IQ c q₀ = fun t ↦ (trivializationAt EQ (TangentSpace IQ) q₀ (tangentLift IQ c t)).2 := by
  rfl

@[simp, grind =]
theorem vChart_apply (c : ℝ → Q) (q₀ : Q) (t : ℝ) :
    vChart IQ c q₀ t = (trivializationAt EQ (TangentSpace IQ) q₀ (tangentLift IQ c t)).2 := by rfl

/-- Partial derivative `∂L / ∂q` in the preferred chart at `q₀ : Q`. -/
noncomputable def partialQ (L : TangentBundle IQ Q × ℝ → ℝ) (q₀ : Q) (q v : EQ) (z : ℝ) :
    EQ →L[ℝ] ℝ :=
  fderiv ℝ (fun q' ↦ chartL IQ L q₀ q' v z) q

/-- Partial derivative `∂L / ∂q̇` in the preferred chart at `q₀ : Q`. -/
noncomputable def partialV (L : TangentBundle IQ Q × ℝ → ℝ) (q₀ : Q) (q v : EQ) (z : ℝ) :
    EQ →L[ℝ] ℝ :=
  fderiv ℝ (fun v' ↦ chartL IQ L q₀ q v' z) v

theorem partialQ_def (L : TangentBundle IQ Q × ℝ → ℝ) (q₀ : Q) :
    partialQ IQ L q₀ = fun q v z ↦ fderiv ℝ (fun q' ↦ chartL IQ L q₀ q' v z) q := by rfl

@[simp, grind =]
theorem partialQ_apply (L : TangentBundle IQ Q × ℝ → ℝ) (q₀ : Q) (q v : EQ) (z : ℝ) :
    partialQ IQ L q₀ q v z = fderiv ℝ (fun q' ↦ chartL IQ L q₀ q' v z) q := by rfl

theorem partialV_def (L : TangentBundle IQ Q × ℝ → ℝ) (q₀ : Q) :
    partialV IQ L q₀ = fun q v z ↦ fderiv ℝ (fun v' ↦ chartL IQ L q₀ q v' z) v := by rfl

@[simp, grind =]
theorem partialV_apply (L : TangentBundle IQ Q × ℝ → ℝ) (q₀ : Q) (q v : EQ) (z : ℝ) :
    partialV IQ L q₀ q v z = fderiv ℝ (fun v' ↦ chartL IQ L q₀ q v' z) v := by rfl

/-- Smoothness of `chartLift` on `(extChartAt IQ q₀).target ×ˢ univ`. -/
theorem contMDiffOn_chartLift (q₀ : Q) :
    ContMDiffOn (𝓘(ℝ, EQ).prod 𝓘(ℝ, EQ)) IQ.tangent ∞
      (fun p : EQ × EQ ↦ chartLift IQ q₀ p.1 p.2)
      ((extChartAt IQ q₀).target ×ˢ univ) := by
  let e := trivializationAt EQ (TangentSpace IQ) q₀
  have hsymm_e := Trivialization.contMDiffOn_symm (𝕜 := ℝ) (IB := IQ) (n := ∞) e
  have hbase : ContMDiffOn (𝓘(ℝ, EQ).prod 𝓘(ℝ, EQ)) (IQ.prod 𝓘(ℝ, EQ)) ∞
      (fun p : EQ × EQ ↦ ((extChartAt IQ q₀).symm p.1, p.2))
      ((extChartAt IQ q₀).target ×ˢ univ) :=
    (contMDiffOn_extChartAt_symm q₀).prodMap contMDiffOn_id
  refine (hsymm_e.comp hbase ?_).congr ?_
  · intro p hp
    rw [e.target_eq]
    refine ⟨?_, mem_univ _⟩
    have h1 := (extChartAt IQ q₀).map_target hp.1
    rw [extChartAt_source] at h1
    simpa [e, TangentBundle.trivializationAt_baseSet] using h1
  · intro p hp
    have h1 : (extChartAt IQ q₀).symm p.1 ∈ e.baseSet := by
      have hm := (extChartAt IQ q₀).map_target hp.1
      rw [extChartAt_source] at hm
      simpa [e, TangentBundle.trivializationAt_baseSet] using hm
    have htgt : ((extChartAt IQ q₀).symm p.1, p.2) ∈ e.target := by
      rw [e.target_eq]; exact ⟨h1, mem_univ _⟩
    have hmem_symm : e.toOpenPartialHomeomorph.symm ((extChartAt IQ q₀).symm p.1, p.2) ∈ e.source :=
      e.toOpenPartialHomeomorph.map_target htgt
    have hmem_cl : chartLift IQ q₀ p.1 p.2 ∈ e.source := by
      rw [e.source_eq, chartLift_def]
      exact h1
    refine e.injOn hmem_cl hmem_symm ?_
    change e.toOpenPartialHomeomorph (chartLift IQ q₀ p.1 p.2) =
      e.toOpenPartialHomeomorph
        (e.toOpenPartialHomeomorph.symm ((extChartAt IQ q₀).symm p.1, p.2))
    rw [e.toOpenPartialHomeomorph.right_inv htgt]
    ext
    · rfl
    · have hc : (e (chartLift IQ q₀ p.1 p.2)).2 =
          e.continuousLinearMapAt ℝ ((extChartAt IQ q₀).symm p.1)
            (e.symmL ℝ ((extChartAt IQ q₀).symm p.1) p.2) :=
        (e.continuousLinearMapAt_apply_of_mem (R := ℝ) h1 _).symm
      simpa only [chartLift_def, Trivialization.coe_coe] using
        hc.trans (e.continuousLinearMapAt_symmL h1 p.2)

/-- Smoothness of `chartL` on `(((extChartAt IQ q₀).target ×ˢ univ) ×ˢ univ)` for smooth `L`. -/
theorem contDiffOn_chartL {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L) (q₀ : Q) :
    ContDiffOn ℝ ∞ (fun p : (EQ × EQ) × ℝ ↦ chartL IQ L q₀ p.1.1 p.1.2 p.2)
      (((extChartAt IQ q₀).target ×ˢ univ) ×ˢ univ) := by
  have hL' : ContMDiffOn (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L univ := hL.contMDiffOn
  have hpair : ContMDiffOn ((𝓘(ℝ, EQ).prod 𝓘(ℝ, EQ)).prod 𝓘(ℝ, ℝ)) (IQ.tangent.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : (EQ × EQ) × ℝ ↦ (chartLift IQ q₀ p.1.1 p.1.2, p.2))
      (((extChartAt IQ q₀).target ×ˢ univ) ×ˢ univ) :=
    (contMDiffOn_chartLift IQ q₀).prodMap contMDiffOn_id
  have hcomp : ContMDiffOn ((𝓘(ℝ, EQ).prod 𝓘(ℝ, EQ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : (EQ × EQ) × ℝ ↦ chartL IQ L q₀ p.1.1 p.1.2 p.2)
      (((extChartAt IQ q₀).target ×ˢ univ) ×ˢ univ) :=
    hL'.comp hpair (mapsTo_univ _ _)
  have hid1 : ContMDiff 𝓘(ℝ, EQ × EQ) (𝓘(ℝ, EQ).prod 𝓘(ℝ, EQ)) ∞ (fun p : EQ × EQ ↦ p) :=
    (ContinuousLinearMap.fst ℝ EQ EQ).contDiff.contMDiff.prodMk
      (ContinuousLinearMap.snd ℝ EQ EQ).contDiff.contMDiff
  have hid2 : ContMDiff 𝓘(ℝ, (EQ × EQ) × ℝ) ((𝓘(ℝ, EQ).prod 𝓘(ℝ, EQ)).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : (EQ × EQ) × ℝ ↦ p) :=
    (hid1.comp (ContinuousLinearMap.fst ℝ (EQ × EQ) ℝ).contDiff.contMDiff).prodMk
      (ContinuousLinearMap.snd ℝ (EQ × EQ) ℝ).contDiff.contMDiff
  exact contMDiffOn_iff_contDiffOn.mp (hcomp.comp hid2.contMDiffOn fun _ hp ↦ hp)

/-- Reconstructing `tangentLift IQ c t` from `(qChart, vChart)` inside `(chartAt HQ q₀).source`. -/
theorem chartLift_qChart_vChart (c : ℝ → Q) {q₀ : Q} {t : ℝ}
    (ht : c t ∈ (chartAt HQ q₀).source) :
    chartLift IQ q₀ (qChart IQ c q₀ t) (vChart IQ c q₀ t) = tangentLift IQ c t := by
  let e := trivializationAt EQ (TangentSpace IQ) q₀
  have hbase : c t ∈ e.baseSet := by simpa [e, TangentBundle.trivializationAt_baseSet] using ht
  have hsrc : c t ∈ (extChartAt IQ q₀).source := by rwa [extChartAt_source]
  have hleft : (extChartAt IQ q₀).symm (extChartAt IQ q₀ (c t)) = c t :=
    (extChartAt IQ q₀).left_inv hsrc
  rw [chartLift_def]
  refine TotalSpace.ext (by rw [qChart_apply, hleft, tangentLift_proj]) ?_
  have hsnd : e.symmL ℝ ((extChartAt IQ q₀).symm (qChart IQ c q₀ t)) (vChart IQ c q₀ t) =
      (tangentLift IQ c t).snd := by
    rw [qChart_apply, hleft, vChart_apply, Trivialization.symmL_apply _ hbase]
    exact e.symm_apply_apply_mk hbase (tangentLift IQ c t).snd
  exact heq_of_eq hsnd

/-- Inside `(chartAt HQ q₀).source`, `vChart` equals `deriv qChart`. -/
theorem vChart_eq_deriv_qChart
    {c : ℝ → Q} {q₀ : Q} {t : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) IQ c t) (ht : c t ∈ (chartAt HQ q₀).source) :
    vChart IQ c q₀ t = deriv (qChart IQ c q₀) t := by
  have hext : ContMDiffAt IQ 𝓘(ℝ, EQ) ∞ (extChartAt IQ q₀) (c t) :=
    contMDiffAt_extChartAt' ht
  have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EQ) (qChart IQ c q₀) t
      ((mfderiv IQ 𝓘(ℝ, EQ) (extChartAt IQ q₀) (c t)).comp (mfderiv 𝓘(ℝ, ℝ) IQ c t)) := by
    rw [qChart_def]
    exact (hext.mdifferentiableAt (by simp)).hasMFDerivAt.comp t hc.hasMFDerivAt
  have hfd : HasDerivAt (qChart IQ c q₀)
      (mfderiv IQ 𝓘(ℝ, EQ) (extChartAt IQ q₀) (c t) (mfderiv 𝓘(ℝ, ℝ) IQ c t (1 : ℝ))) t := by
    have hf := hcomp.2
    rw [writtenInExtChartAt, extChartAt_model_space_eq_id, extChartAt_model_space_eq_id,
      modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at hf
    exact hf.hasDerivAt
  have hderiv : deriv (qChart IQ c q₀) t =
      mfderiv IQ 𝓘(ℝ, EQ) (extChartAt IQ q₀) (c t) (mfderiv 𝓘(ℝ, ℝ) IQ c t (1 : ℝ)) :=
    hfd.deriv
  rw [hderiv, vChart_apply, tangentLift_def]
  have hbase : c t ∈ (trivializationAt EQ (TangentSpace IQ) q₀).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using ht
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hbase,
    TangentBundle.continuousLinearMapAt_trivializationAt ht]
  rfl

/-- In the centered chart at `c t`, `vChart` equals `mfderiv 𝓘(ℝ, ℝ) IQ c t 1`. -/
theorem vChart_self (c : ℝ → Q) (t : ℝ) :
    vChart IQ c (c t) t = mfderiv 𝓘(ℝ, ℝ) IQ c t (1 : ℝ) := by
  rw [vChart_apply, tangentLift_def,
    ← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _
      (FiberBundle.mem_baseSet_trivializationAt' (c t)),
    TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]

/-- **Chart invariance of the fiberwise Legendre covector `∂L / ∂q̇`.** Evaluating `partialV` in any
chart `q₀` containing `x` agrees with evaluating `partialV` in the centered chart at `x`. -/
theorem partialV_in_chart {L : TangentBundle IQ Q × ℝ → ℝ}
    {q₀ : Q} {x : Q} (hx : x ∈ (chartAt HQ q₀).source) (v : EQ) (z : ℝ) (w : EQ) :
    partialV IQ L q₀ (extChartAt IQ q₀ x)
      ((trivializationAt EQ (TangentSpace IQ) q₀ (TotalSpace.mk' EQ x (v : TangentSpace IQ x))).2)
      z
      ((trivializationAt EQ (TangentSpace IQ) q₀ (TotalSpace.mk' EQ x (w : TangentSpace IQ x))).2) =
      partialV IQ L x (extChartAt IQ x x) v z w := by
  let e := trivializationAt EQ (TangentSpace IQ) q₀
  have hbase : x ∈ e.baseSet := by simpa [e, TangentBundle.trivializationAt_baseSet] using hx
  have hsrc : x ∈ (extChartAt IQ q₀).source := by rwa [extChartAt_source]
  have hleft : (extChartAt IQ q₀).symm (extChartAt IQ q₀ x) = x :=
    (extChartAt IQ q₀).left_inv hsrc
  have hleft₀ : (extChartAt IQ x).symm (extChartAt IQ x x) = x :=
    (extChartAt IQ x).left_inv (mem_extChartAt_source x)
  let T : EQ →L[ℝ] EQ := tangentCoordChange IQ x q₀ x
  let Tinv : EQ →L[ℝ] EQ := tangentCoordChange IQ q₀ x x
  have hT_eq (u : EQ) : (e (TotalSpace.mk' EQ x (u : TangentSpace IQ x))).2 = T u := by
    simp [e, TangentBundle.trivializationAt_apply, T]
  have hTinv_T (u : EQ) : Tinv (T u) = u := by
    dsimp only [Tinv, T]
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hsrc⟩, mem_extChartAt_source x⟩,
      tangentCoordChange_self (mem_extChartAt_source x)]
  have hT_Tinv (u : EQ) : T (Tinv u) = u := by
    dsimp only [Tinv, T]
    rw [tangentCoordChange_comp ⟨⟨hsrc, mem_extChartAt_source x⟩, hsrc⟩,
      tangentCoordChange_self hsrc]
  have hcomp : ∀ u : EQ,
      chartL IQ L q₀ (extChartAt IQ q₀ x) (T u) z =
        chartL IQ L x (extChartAt IQ x x) u z := fun u ↦ by
    rw [chartL_apply, chartLift_def, chartL_apply, chartLift_def, hleft, hleft₀]
    congr 2
    refine TotalSpace.ext rfl ?_
    apply heq_of_eq
    let ux : TangentSpace IQ x := u
    have he1 : e.symmL ℝ x (T u) = ux := by
      rw [← hT_eq u,
        ← (e.continuousLinearMapAt_apply_of_mem (R := ℝ) hbase ux),
        e.symmL_continuousLinearMapAt hbase]
    rw [he1, TauCeti.Manifold.symmL_trivializationAt_self x u]
  have hcomp_fun : (fun u' ↦ chartL IQ L q₀ (extChartAt IQ q₀ x) (T u') z) =
      (fun u' ↦ chartL IQ L x (extChartAt IQ x x) u' z) := funext hcomp
  have hcomp_inv : (fun u' ↦ chartL IQ L q₀ (extChartAt IQ q₀ x) u' z) =
      (fun u' ↦ chartL IQ L x (extChartAt IQ x x) (Tinv u') z) := by
    ext u'
    rw [← hcomp (Tinv u'), hT_Tinv u']
  rw [hT_eq v, hT_eq w]
  by_cases hdiff : DifferentiableAt ℝ (fun u' ↦ chartL IQ L q₀ (extChartAt IQ q₀ x) u' z) (T v)
  · have hd : HasFDerivAt (fun u' ↦ chartL IQ L x (extChartAt IQ x x) u' z)
        ((partialV IQ L q₀ (extChartAt IQ q₀ x) (T v) z).comp T) v := by
      rw [← hcomp_fun]
      exact hdiff.hasFDerivAt.comp v T.hasFDerivAt
    rw [partialV_apply IQ L x, hd.fderiv, ContinuousLinearMap.comp_apply]
  · have hnd₀ : ¬ DifferentiableAt ℝ (fun u' ↦ chartL IQ L x (extChartAt IQ x x) u' z) v := by
      intro hd₀
      apply hdiff
      rw [hcomp_inv]
      have hd₁ : DifferentiableAt ℝ (fun u' ↦ chartL IQ L x (extChartAt IQ x x) u' z)
          (Tinv (T v)) := by
        rwa [hTinv_T v]
      exact hd₁.comp (T v) Tinv.differentiableAt
    simp only [partialV_apply, fderiv_zero_of_not_differentiableAt hdiff,
      fderiv_zero_of_not_differentiableAt hnd₀, zero_apply]

/-- The chart-independent Herglotz equations along `(c, ζ)` on `[0, 1]`:
`(d/dt)(∂L / ∂q̇) - ∂L / ∂q = (∂L / ∂z) (∂L / ∂q̇)` evaluated in the canonical centered chart
at each point `c t`. -/
def IsHerglotzSolution (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1,
    deriv (fun s ↦ partialV IQ L (c t) (qChart IQ c (c t) s) (vChart IQ c (c t) s) (ζ s)) t -
      partialQ IQ L (c t) (qChart IQ c (c t) t) (vChart IQ c (c t) t) (ζ t) =
    partialZ IQ L (tangentLift IQ c t) (ζ t) •
      partialV IQ L (c t) (qChart IQ c (c t) t) (vChart IQ c (c t) t) (ζ t)

theorem isHerglotzSolution_def (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ) :
    IsHerglotzSolution IQ L c ζ =
      (∀ t ∈ Icc (0 : ℝ) 1,
        deriv (fun s ↦ partialV IQ L (c t) (qChart IQ c (c t) s) (vChart IQ c (c t) s) (ζ s)) t -
          partialQ IQ L (c t) (qChart IQ c (c t) t) (vChart IQ c (c t) t) (ζ t) =
        partialZ IQ L (tangentLift IQ c t) (ζ t) •
          partialV IQ L (c t) (qChart IQ c (c t) t) (vChart IQ c (c t) t) (ζ t)) := by rfl

@[simp, grind =]
theorem isHerglotzSolution_iff (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ) :
    IsHerglotzSolution IQ L c ζ ↔
      ∀ t ∈ Icc (0 : ℝ) 1,
        deriv (fun s ↦ partialV IQ L (c t) (qChart IQ c (c t) s) (vChart IQ c (c t) s) (ζ s)) t -
          partialQ IQ L (c t) (qChart IQ c (c t) t) (vChart IQ c (c t) t) (ζ t) =
        partialZ IQ L (tangentLift IQ c t) (ζ t) •
          partialV IQ L (c t) (qChart IQ c (c t) t) (vChart IQ c (c t) t) (ζ t) := by rfl

end WithManifold

end GeometryAndEquations

/-! ### 2. Implicit Herglotz Cauchy Problem and Contact Action -/

section ImplicitHerglotz

variable {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
  [TopologicalSpace Q] [ChartedSpace HQ Q]

/-- The Herglotz action ODE operator `c ↦ 𝒵_{z₀}(c)` solving `ζ'(t) = L(c t, ċ t, ζ t)` with
initial value `ζ(0) = z₀` on `[-1, 2]` (containing `[0, 1]` in its interior). -/
noncomputable def herglotzActionODE (L : TangentBundle IQ Q × ℝ → ℝ) (z₀ : ℝ) (c : ℝ → Q) :
    ℝ → ℝ :=
  ODE.nonautFlow (fun t z ↦ L (tangentLift IQ c t, z)) (-1) 2 0 z₀

theorem herglotzActionODE_def (L : TangentBundle IQ Q × ℝ → ℝ) (z₀ : ℝ) (c : ℝ → Q) :
    herglotzActionODE IQ L z₀ c =
      ODE.nonautFlow (fun t z ↦ L (tangentLift IQ c t, z)) (-1) 2 0 z₀ := by rfl

@[simp, grind =]
theorem herglotzActionODE_zero (L : TangentBundle IQ Q × ℝ → ℝ) (z₀ : ℝ) (c : ℝ → Q) :
    herglotzActionODE IQ L z₀ c 0 = z₀ := by
  rw [herglotzActionODE_def]
  exact ODE.nonautFlow_init _ ⟨by norm_num, by norm_num⟩ z₀

/-- The contact action functional `𝒜_{z₀}(c) := 𝒵_{z₀}(c)(1) - 𝒵_{z₀}(c)(0)`. -/
noncomputable def contactActionFunctional (L : TangentBundle IQ Q × ℝ → ℝ) (z₀ : ℝ)
    (c : ℝ → Q) : ℝ :=
  herglotzActionODE IQ L z₀ c 1 - herglotzActionODE IQ L z₀ c 0

theorem contactActionFunctional_def (L : TangentBundle IQ Q × ℝ → ℝ) (z₀ : ℝ) :
    contactActionFunctional IQ L z₀ =
      fun c ↦ herglotzActionODE IQ L z₀ c 1 - herglotzActionODE IQ L z₀ c 0 := by rfl

@[simp, grind =]
theorem contactActionFunctional_apply (L : TangentBundle IQ Q × ℝ → ℝ) (z₀ : ℝ) (c : ℝ → Q) :
    contactActionFunctional IQ L z₀ c =
      herglotzActionODE IQ L z₀ c 1 - herglotzActionODE IQ L z₀ c 0 := by rfl

/-- Stationarity of `contactActionFunctional IQ L z₀` along all smooth fixed-endpoint variations. -/
def IsCriticalContactAction (L : TangentBundle IQ Q × ℝ → ℝ) (z₀ : ℝ) (c : ℝ → Q) : Prop :=
  ∀ C : ℝ → ℝ → Q, IsFixedEndpointVariation IQ c C →
    deriv (fun s ↦ contactActionFunctional IQ L z₀ (C s)) 0 = 0

theorem isCriticalContactAction_def (L : TangentBundle IQ Q × ℝ → ℝ) (z₀ : ℝ) (c : ℝ → Q) :
    IsCriticalContactAction IQ L z₀ c =
      (∀ C : ℝ → ℝ → Q, IsFixedEndpointVariation IQ c C →
        deriv (fun s ↦ contactActionFunctional IQ L z₀ (C s)) 0 = 0) := by rfl

@[simp, grind =]
theorem isCriticalContactAction_iff (L : TangentBundle IQ Q × ℝ → ℝ) (z₀ : ℝ) (c : ℝ → Q) :
    IsCriticalContactAction IQ L z₀ c ↔
      ∀ C : ℝ → ℝ → Q, IsFixedEndpointVariation IQ c C →
        deriv (fun s ↦ contactActionFunctional IQ L z₀ (C s)) 0 = 0 := by rfl

section WithManifoldLip
variable [IsManifold IQ ∞ Q]

/-- Uniform Lipschitz condition in the action variable `z` on compact subsets of `TQ`, ensuring
global existence and uniqueness of `herglotzActionODE` on `[0, 1]` (and `[-1, 2]`). -/
def LocallyUniformlyLipschitzInAction (L : TangentBundle IQ Q × ℝ → ℝ) : Prop :=
  ∀ K : Set (TangentBundle IQ Q), IsCompact K →
    ∃ C : ℝ, ∀ p ∈ K, ∀ z₁ z₂ : ℝ, |L (p, z₁) - L (p, z₂)| ≤ C * |z₁ - z₂|

theorem locallyUniformlyLipschitzInAction_def (L : TangentBundle IQ Q × ℝ → ℝ) :
    LocallyUniformlyLipschitzInAction IQ L =
      (∀ K : Set (TangentBundle IQ Q), IsCompact K →
        ∃ C : ℝ, ∀ p ∈ K, ∀ z₁ z₂ : ℝ, |L (p, z₁) - L (p, z₂)| ≤ C * |z₁ - z₂|) := by rfl

@[simp, grind =]
theorem locallyUniformlyLipschitzInAction_iff (L : TangentBundle IQ Q × ℝ → ℝ) :
    LocallyUniformlyLipschitzInAction IQ L ↔
      ∀ K : Set (TangentBundle IQ Q), IsCompact K →
        ∃ C : ℝ, ∀ p ∈ K, ∀ z₁ z₂ : ℝ, |L (p, z₁) - L (p, z₂)| ≤ C * |z₁ - z₂| := by rfl

private lemma herglotz_vecField_cont_lip {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : Continuous L) (hLip : LocallyUniformlyLipschitzInAction IQ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) :
    ContinuousOn (uncurry fun t z ↦ L (tangentLift IQ c t, z)) (Icc (-1 : ℝ) 2 ×ˢ univ) ∧
      ∃ K : ℝ, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ z₁ z₂ : ℝ,
        |L (tangentLift IQ c t, z₁) - L (tangentLift IQ c t, z₂)| ≤ K * |z₁ - z₂| := by
  have htl : Continuous (tangentLift IQ c) := (contMDiff_tangentLift IQ hc).continuous
  have hcont : Continuous (uncurry fun t z ↦ L (tangentLift IQ c t, z)) :=
    hL.comp ((htl.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨K, hK⟩ := hLip (tangentLift IQ c '' Icc (-1) 2) (isCompact_Icc.image htl)
  exact ⟨hcont.continuousOn, K, fun t ht z₁ z₂ ↦ hK _ ⟨t, ht, rfl⟩ z₁ z₂⟩

/-- Continuity of `herglotzActionODE` on `[-1, 2]` (hence on `[0, 1]`). -/
theorem continuousOn_herglotzActionODE {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : Continuous L) (hLip : LocallyUniformlyLipschitzInAction IQ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) (z₀ : ℝ) :
    ContinuousOn (herglotzActionODE IQ L z₀ c) (Icc (-1) 2) := by
  obtain ⟨hcont, K, hK⟩ := herglotz_vecField_cont_lip IQ hL hLip hc
  rw [herglotzActionODE_def]
  exact ODE.continuousOn_nonautFlow ⟨by norm_num, by norm_num⟩ hcont
    (fun t ht z₁ z₂ ↦ by simpa only [Real.norm_eq_abs] using hK t ht z₁ z₂) z₀

/-- `herglotzActionODE` solves `ζ'(t) = L(tangentLift c t, ζ(t))` at every `t ∈ [0, 1]`. -/
theorem hasDerivAt_herglotzActionODE {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : Continuous L) (hLip : LocallyUniformlyLipschitzInAction IQ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) (z₀ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (herglotzActionODE IQ L z₀ c)
      (L (tangentLift IQ c t, herglotzActionODE IQ L z₀ c t)) t := by
  obtain ⟨hcont, K, hK⟩ := herglotz_vecField_cont_lip IQ hL hLip hc
  rw [herglotzActionODE_def]
  exact ODE.hasDerivAt_nonautFlow ⟨by norm_num, by norm_num⟩ hcont
    (fun s hs z₁ z₂ ↦ by simpa only [Real.norm_eq_abs] using hK s hs z₁ z₂) z₀
    ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Uniqueness on `[0, 1]` of the Herglotz Cauchy problem via Gronwall's inequality. -/
theorem eq_herglotzActionODE_of_hasDerivWithinAt {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : Continuous L) (hLip : LocallyUniformlyLipschitzInAction IQ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) {z₀ : ℝ} {ζ : ℝ → ℝ}
    (hζ_cont : ContinuousOn ζ (Icc 0 1)) (hζ0 : ζ 0 = z₀)
    (hζ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt ζ (L (tangentLift IQ c t, ζ t)) (Icc 0 1) t) :
    EqOn ζ (herglotzActionODE IQ L z₀ c) (Icc 0 1) := by
  obtain ⟨_, K, hK⟩ := herglotz_vecField_cont_lip IQ hL hLip hc
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc (-1) 2 := fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hFlow_cont : ContinuousOn (herglotzActionODE IQ L z₀ c) (Icc 0 1) :=
    (continuousOn_herglotzActionODE IQ hL hLip hc z₀).mono hsub
  have hFlow_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (herglotzActionODE IQ L z₀ c)
      (L (tangentLift IQ c t, herglotzActionODE IQ L z₀ c t)) t :=
    fun t ht ↦ hasDerivAt_herglotzActionODE IQ hL hLip hc z₀ (Ioo_subset_Icc_self ht)
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun s ↦ ζ s - herglotzActionODE IQ L z₀ c s)
    (f' := fun s ↦ L (tangentLift IQ c s, ζ s) -
      L (tangentLift IQ c s, herglotzActionODE IQ L z₀ c s))
    (δ := 0) (K := K) (ε := 0) ⟨le_rfl, zero_le_one⟩
    (hζ_cont.sub hFlow_cont)
    (fun s hs ↦ ((hζ_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).sub (hFlow_deriv s hs))
    (by simp [hζ0, herglotzActionODE_zero])
    (fun s hs ↦ by
      simpa only [Real.norm_eq_abs, add_zero] using hK s (hsub (Ioo_subset_Icc_self hs)) _ _)
  intro t ht
  have hle := hgr t ht
  rw [gronwallBound_ε0_δ0] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Integral representation `𝒜_{z₀}(c) = ∫₀¹ L(c t, ċ t, 𝒵_{z₀}(c)(t)) dt` via the fundamental
theorem of calculus. -/
theorem contactActionFunctional_eq_integral {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : Continuous L) (hLip : LocallyUniformlyLipschitzInAction IQ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) (z₀ : ℝ) :
    contactActionFunctional IQ L z₀ c =
      ∫ t in (0 : ℝ)..1, L (tangentLift IQ c t, herglotzActionODE IQ L z₀ c t) := by
  rw [contactActionFunctional_apply, herglotzActionODE_zero]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (herglotzActionODE IQ L z₀ c)
      (L (tangentLift IQ c t, herglotzActionODE IQ L z₀ c t)) t :=
    fun t ht ↦ hasDerivAt_herglotzActionODE IQ hL hLip hc z₀ ht
  have hint_cont : ContinuousOn
      (fun t ↦ L (tangentLift IQ c t, herglotzActionODE IQ L z₀ c t)) (Icc 0 1) :=
    hL.comp_continuousOn
      (((contMDiff_tangentLift IQ hc).continuous.continuousOn).prodMk
        ((continuousOn_herglotzActionODE IQ hL hLip hc z₀).mono
          (fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)))
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hderiv t (by rwa [uIcc_of_le zero_le_one] at ht))
    (hint_cont.intervalIntegrable_of_Icc zero_le_one)
  rw [heval, herglotzActionODE_zero]

end WithManifoldLip

end ImplicitHerglotz

/-! ### 3. Vakonomic and Non-Holonomic Curve Spaces in Mechanics -/

section VakonomicAndNonholonomicDefs

variable {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
  [TopologicalSpace Q] [ChartedSpace HQ Q]

/-- Extended path space `Ω̃(q₀, q₁, z₀)` of pairs `(c, ζ) : [0, 1] → Q × ℝ` with `c(0) = q₀`,
`c(1) = q₁`, and `ζ(0) = z₀` (`ζ(1)` unconstrained). -/
@[ext]
structure ExtendedFixedCurve (q₀ q₁ : Q) (z₀ : ℝ) where
  /-- Base curve `c : ℝ → Q` with `c 0 = q₀` and `c 1 = q₁`. -/
  curve : FixedEndpointCurve IQ q₀ q₁
  /-- Action trajectory `ζ : [0, 1] → ℝ`. -/
  action : Icc (0 : ℝ) 1 → ℝ
  /-- Continuity of `ζ` on `[0, 1]`. -/
  continuous_action : Continuous action
  /-- Initial action condition `ζ(0) = z₀`. -/
  action_zero : action ⟨0, left_mem_Icc.mpr zero_le_one⟩ = z₀

/-- Extended action functional `𝒜̃(c, ζ) := ζ(1) - ζ(0)` on `ExtendedFixedCurve`. -/
def extendedActionFunctional {q₀ q₁ : Q} {z₀ : ℝ} (w : ExtendedFixedCurve IQ q₀ q₁ z₀) : ℝ :=
  w.action ⟨1, right_mem_Icc.mpr zero_le_one⟩ - w.action ⟨0, left_mem_Icc.mpr zero_le_one⟩

theorem extendedActionFunctional_def {q₀ q₁ : Q} {z₀ : ℝ} :
    extendedActionFunctional (IQ := IQ) (q₀ := q₀) (q₁ := q₁) (z₀ := z₀) =
      fun w ↦ w.action ⟨1, right_mem_Icc.mpr zero_le_one⟩ -
        w.action ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by rfl

@[simp, grind =]
theorem extendedActionFunctional_apply {q₀ q₁ : Q} {z₀ : ℝ}
    (w : ExtendedFixedCurve IQ q₀ q₁ z₀) :
    extendedActionFunctional IQ w =
      w.action ⟨1, right_mem_Icc.mpr zero_le_one⟩ -
        w.action ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by rfl

/-- The Herglotz contact constraint function `ϕ_L(v, z, ż) := ż - L(v, z)`. -/
def constraintPhiL (L : TangentBundle IQ Q × ℝ → ℝ) (p : TangentBundle IQ Q) (z zdot : ℝ) : ℝ :=
  zdot - L (p, z)

theorem constraintPhiL_def (L : TangentBundle IQ Q × ℝ → ℝ) :
    constraintPhiL IQ L = fun p z zdot ↦ zdot - L (p, z) := by rfl

@[simp, grind =]
theorem constraintPhiL_apply (L : TangentBundle IQ Q × ℝ → ℝ) (p : TangentBundle IQ Q)
    (z zdot : ℝ) :
    constraintPhiL IQ L p z zdot = zdot - L (p, z) := by rfl

/-- Predicate that `w : ExtendedFixedCurve IQ q₀ q₁ z₀` satisfies the differential constraint
`ϕ_L(c t, ċ t, ζ t, ζ̇ t) = 0` on `[0, 1]`. -/
def SatisfiesHerglotzConstraint (L : TangentBundle IQ Q × ℝ → ℝ) {q₀ q₁ : Q} {z₀ : ℝ}
    (w : ExtendedFixedCurve IQ q₀ q₁ z₀) : Prop :=
  ∃ ζ : ℝ → ℝ, ContinuousOn ζ (Icc 0 1) ∧ (∀ t : Icc (0 : ℝ) 1, w.action t = ζ t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ζ (L (tangentLift IQ w.curve.1 t, ζ t)) (Icc 0 1) t

@[simp, grind =]
theorem satisfiesHerglotzConstraint_iff (L : TangentBundle IQ Q × ℝ → ℝ) {q₀ q₁ : Q} {z₀ : ℝ}
    (w : ExtendedFixedCurve IQ q₀ q₁ z₀) :
    SatisfiesHerglotzConstraint IQ L w ↔
      ∃ ζ : ℝ → ℝ, ContinuousOn ζ (Icc 0 1) ∧ (∀ t : Icc (0 : ℝ) 1, w.action t = ζ t) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt ζ (L (tangentLift IQ w.curve.1 t, ζ t)) (Icc 0 1) t := by rfl

/-- Constrained path space `Ω̃_L(q₀, q₁, z₀)` where `ζ̇ = L(c, ċ, ζ)` holds on `[0, 1]`. -/
abbrev ConstrainedHerglotzPaths (L : TangentBundle IQ Q × ℝ → ℝ) (q₀ q₁ : Q) (z₀ : ℝ) : Type _ :=
  { w : ExtendedFixedCurve IQ q₀ q₁ z₀ // SatisfiesHerglotzConstraint IQ L w }

/-- Smooth 1-parameter variation `(C, Z)` inside `Ω̃_L(q₀, q₁, z₀)` through `(c, ζ)`. -/
def IsConstrainedCurveVariation (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ)
    (C : ℝ → ℝ → Q) (Z : ℝ → ℝ → ℝ) : Prop :=
  IsFixedEndpointVariation IQ c C ∧
    (∀ s : ℝ, ContinuousOn (Z s) (Icc 0 1)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Z 0 t = ζ t) ∧
    (∀ s : ℝ, Z s 0 = ζ 0) ∧
    (∀ s : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (Z s) (L (tangentLift IQ (C s) t, Z s t)) (Icc 0 1) t)

@[simp, grind =]
theorem isConstrainedCurveVariation_iff (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ)
    (C : ℝ → ℝ → Q) (Z : ℝ → ℝ → ℝ) :
    IsConstrainedCurveVariation IQ L c ζ C Z ↔
      IsFixedEndpointVariation IQ c C ∧
        (∀ s : ℝ, ContinuousOn (Z s) (Icc 0 1)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, Z 0 t = ζ t) ∧
        (∀ s : ℝ, Z s 0 = ζ 0) ∧
        (∀ s : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (Z s) (L (tangentLift IQ (C s) t, Z s t)) (Icc 0 1) t) := by rfl

/-- Stationarity of `𝒜̃` restricted to `Ω̃_L(q₀, q₁, z₀)` along all constrained variations. -/
def IsCriticalVakonomicAction (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ) : Prop :=
  ∀ (C : ℝ → ℝ → Q) (Z : ℝ → ℝ → ℝ), IsConstrainedCurveVariation IQ L c ζ C Z →
    deriv (fun s ↦ Z s 1 - Z s 0) 0 = 0

@[simp, grind =]
theorem isCriticalVakonomicAction_iff (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ) :
    IsCriticalVakonomicAction IQ L c ζ ↔
      ∀ (C : ℝ → ℝ → Q) (Z : ℝ → ℝ → ℝ), IsConstrainedCurveVariation IQ L c ζ C Z →
        deriv (fun s ↦ Z s 1 - Z s 0) 0 = 0 := by rfl

/-- Smooth 1-parameter variation `(C, Z)` in the ambient extended space `Ω̃(q₀, q₁, z₀)` fixing
`C s 0 = c 0`, `C s 1 = c 1`, and `Z s 0 = ζ 0` (`Z s 1` free). -/
def IsExtendedVariation (c : ℝ → Q) (ζ : ℝ → ℝ) (C : ℝ → ℝ → Q) (Z : ℝ → ℝ → ℝ) : Prop :=
  IsFixedEndpointVariation IQ c C ∧
    ContDiff ℝ ∞ (Function.uncurry Z) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Z 0 t = ζ t) ∧
    (∀ s : ℝ, Z s 0 = ζ 0)

@[simp, grind =]
theorem isExtendedVariation_iff (c : ℝ → Q) (ζ : ℝ → ℝ) (C : ℝ → ℝ → Q) (Z : ℝ → ℝ → ℝ) :
    IsExtendedVariation IQ c ζ C Z ↔
      IsFixedEndpointVariation IQ c C ∧
        ContDiff ℝ ∞ (Function.uncurry Z) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, Z 0 t = ζ t) ∧
        (∀ s : ℝ, Z s 0 = ζ 0) := by rfl

/-- Fiberwise vertical endomorphism `ℐ(δq, δz, δq̇, δż) = (0, 0, δq, δz)` on the local model
`(EQ × ℝ) × (EQ × ℝ)` of `T(T(Q × ℝ))`. -/
def verticalEndomorphism : (EQ × ℝ) × (EQ × ℝ) →L[ℝ] (EQ × ℝ) × (EQ × ℝ) :=
  (0 : (EQ × ℝ) × (EQ × ℝ) →L[ℝ] EQ × ℝ).prod
    (ContinuousLinearMap.fst ℝ (EQ × ℝ) (EQ × ℝ))

@[simp, grind =]
theorem verticalEndomorphism_apply (w : (EQ × ℝ) × (EQ × ℝ)) :
    verticalEndomorphism (EQ := EQ) w = ((0, 0), w.1) := by rfl

/-- The Lagrangian integral functional `∫₀¹ L(c t, ċ t, ζ t) dt` on `(c, ζ)`. -/
noncomputable def lagrangianIntegralAction (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q)
    (ζ : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, L (tangentLift IQ c t, ζ t)

theorem lagrangianIntegralAction_def (L : TangentBundle IQ Q × ℝ → ℝ) :
    lagrangianIntegralAction IQ L =
      fun c ζ ↦ ∫ t in (0 : ℝ)..1, L (tangentLift IQ c t, ζ t) := by rfl

@[simp, grind =]
theorem lagrangianIntegralAction_apply (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q)
    (ζ : ℝ → ℝ) :
    lagrangianIntegralAction IQ L c ζ = ∫ t in (0 : ℝ)..1, L (tangentLift IQ c t, ζ t) := by rfl

section WithManifoldChetaev
variable [IsManifold IQ ∞ Q]

/-- Chetaev admissibility condition `dϕ_L(ℐ(δc̃)) = 0`, i.e., `δz(t) = (∂L / ∂q̇)(t)(δc(t))`
at every `t ∈ [0, 1]`. -/
def chetaevAdmissible (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ)
    (C : ℝ → ℝ → Q) (Z : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1,
    deriv (fun s ↦ Z s t) 0 =
      partialV IQ L (c t) (qChart IQ c (c t) t) (vChart IQ c (c t) t) (ζ t)
        ((trivializationAt EQ (TangentSpace IQ) (c t)
          (TotalSpace.mk' EQ (C 0 t) (variationField IQ C t))).2)

@[simp, grind =]
theorem chetaevAdmissible_iff (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ)
    (C : ℝ → ℝ → Q) (Z : ℝ → ℝ → ℝ) :
    chetaevAdmissible IQ L c ζ C Z ↔
      ∀ t ∈ Icc (0 : ℝ) 1,
        deriv (fun s ↦ Z s t) 0 =
          partialV IQ L (c t) (qChart IQ c (c t) t) (vChart IQ c (c t) t) (ζ t)
            ((trivializationAt EQ (TangentSpace IQ) (c t)
              (TotalSpace.mk' EQ (C 0 t) (variationField IQ C t))).2) := by rfl

/-- **Non-holonomic Herglotz variational principle in mechanics** (`\label{dfn:noholonomicmech}`,
repaired to vary `lagrangianIntegralAction`). -/
def IsNonholonomicHerglotzMech (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ) : Prop :=
  ∀ (C : ℝ → ℝ → Q) (Z : ℝ → ℝ → ℝ),
    IsExtendedVariation IQ c ζ C Z → chetaevAdmissible IQ L c ζ C Z →
      deriv (fun s ↦ lagrangianIntegralAction IQ L (C s) (Z s)) 0 = 0

@[simp, grind =]
theorem isNonholonomicHerglotzMech_iff (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q)
    (ζ : ℝ → ℝ) :
    IsNonholonomicHerglotzMech IQ L c ζ ↔
      ∀ (C : ℝ → ℝ → Q) (Z : ℝ → ℝ → ℝ),
        IsExtendedVariation IQ c ζ C Z → chetaevAdmissible IQ L c ζ C Z →
          deriv (fun s ↦ lagrangianIntegralAction IQ L (C s) (Z s)) 0 = 0 := by rfl

end WithManifoldChetaev

end VakonomicAndNonholonomicDefs

end Papers.arxiv_2211_17058
