module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, "Analytic
   solution and Noether symmetries for the hyperbolic inflationary model in the Jordan frame",
   arXiv:2206.03302 (v1), https://arxiv.org/abs/2206.03302, DOI:
   https://doi.org/10.3390/universe8060325. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.RobertsonWalker.Ricci
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Core Definitions for Jordan-Frame Hyperbolic Inflation

Foundational carriers, FLRW spacetime metric, minisuperspace geometry, point-like Lagrangian,
Hamiltonian energy, and cosmological observables for `arXiv:2206.03302v1`.

## Main declarations

* `Papers.arxiv_2206_03302.flrwMetric`: Spatially flat 4D FLRW metric `dt² - a(t)² (dx²+dy²+dz²)`
  constructed via `TauCeti.Manifold.negNondegenerateMetric` and `grwWarpedMetric`.
* `Papers.arxiv_2206_03302.positiveConfigDomain`, `positivePhaseSpace`: Open domains where
  `a > 0` and `φ > 0`.
* `Papers.arxiv_2206_03302.powerCoupling`, `powerPotential`: Power-law `F(φ) = F₀ φ^κ` and
  `V(φ) = V₀ φ^λ`.
* `Papers.arxiv_2206_03302.jordanLagrangian`, `jordanPowerLagrangian`, `jordanEnergy`:
  Minisuperspace point-like Lagrangian (Eq. (7)) and its energy `E_H`.
* `Papers.arxiv_2206_03302.minisuperspaceMatrix`: Kinetic bilinear form matrix of the
  3D minisuperspace (`det = 3 a⁷ F(φ)² (3 + 2 ω_BD)`).
* `Papers.arxiv_2206_03302.hubble`, `effEoS`: Hubble parameter `H = a'/a` and effective equation
  of state `w_eff = -1 - (2/3) H'/H²`.

## Source correspondence

* `main.tex`, Section 2 (*Field equations*):
  - Eq. (1): `flrwMetric`, `flrwMetric_apply`, `signature_flrwMetric`,
    `scalarCurvature_flrwWarpedBase`, `scalarCurvature_flrwMetric`.
  - Eq. (7): `jordanLagrangian`, `jordanPowerLagrangian`, `minisuperspaceMatrix`.
  - Unlabelled observables (Section 4): `hubble`, `effEoS`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_03302

open Bundle ContinuousLinearMap Matrix RealInnerProductSpace Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

/-! ### 1. Configuration and Phase Space Coordinates -/

/-- Constructor for configuration/velocity vectors `(a, φ, ψ)` in `EuclideanSpace ℝ (Fin 3)`. -/
def mkConfig (a φ ψ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a, φ, ψ]

@[simp]
lemma mkConfig_apply (a φ ψ : ℝ) (i : Fin 3) :
    mkConfig a φ ψ i = ![a, φ, ψ] i := by
  rfl

/-- Unfolding lemma for `mkConfig`. -/
lemma mkConfig_def (a φ ψ : ℝ) : mkConfig a φ ψ = WithLp.toLp 2 ![a, φ, ψ] := by
  rfl

/-- Continuous linear functional extracting the `i`-th coordinate of `EuclideanSpace ℝ (Fin 3)`. -/
def coordProj (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp]
lemma coordProj_apply (i : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    coordProj i q = q i := by
  rfl

/-- Coordinate projection `hasFDerivAt` for `EuclideanSpace ℝ (Fin 3)`. -/
lemma hasFDerivAt_coord (i : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) (coordProj i) q :=
  (coordProj i).hasFDerivAt

/-- Open domain `{q : EuclideanSpace ℝ (Fin 3) | 0 < q 0 ∧ 0 < q 1}` where scale factor `a > 0`
and Brans–Dicke scalar `φ > 0`. -/
def positiveConfigDomain : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{q | 0 < q 0 ∧ 0 < q 1},
    (isOpen_lt continuous_const (coordProj 0).continuous).inter
      (isOpen_lt continuous_const (coordProj 1).continuous)⟩

@[simp]
lemma mem_positiveConfigDomain_iff (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ positiveConfigDomain ↔ 0 < q 0 ∧ 0 < q 1 := by
  rfl

/-- Open phase-space domain `{(q, p) | 0 < q 0 ∧ 0 < q 1}` in `ℝ³ × ℝ³`. -/
def positivePhaseSpace :
    Opens (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  ⟨{x | 0 < x.1 0 ∧ 0 < x.1 1},
    (isOpen_lt continuous_const ((coordProj 0).continuous.comp continuous_fst)).inter
      (isOpen_lt continuous_const ((coordProj 1).continuous.comp continuous_fst))⟩

@[simp]
lemma mem_positivePhaseSpace_iff
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    x ∈ positivePhaseSpace ↔ 0 < x.1 0 ∧ 0 < x.1 1 := by
  rfl

/-! ### 2. Spatially Flat 4D FLRW Spacetime Metric (Eq. (1)) -/

section FLRWMetric

/-- The flat 3D spatial metric on `EuclideanSpace ℝ (Fin 3)`. -/
private def flatSpatialMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (EuclideanSpace ℝ (Fin 3))
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) :=
  (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top

private lemma inner_flatSpatialMetric (y : EuclideanSpace ℝ (Fin 3))
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) :
    flatSpatialMetric.inner y u w = inner ℝ u w := by
  rw [flatSpatialMetric, Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  rfl

/-- Underlying `(-, +, +, +)` GRW warped-product metric `-dt² + a(t)² (dx² + dy² + dz²)`
for Eq. (1) on `U × ℝ³`. -/
def flrwWarpedBase (U : Opens ℝ) (a : U → ℝ)
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ a) (ha_pos : ∀ t : U, 0 < a t) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := U × EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.Manifold.grwWarpedMetric U a ha ha_pos flatSpatialMetric

/-- **Spatially flat 4D FLRW spacetime metric** `ds² = dt² - a(t)² (dx² + dy² + dz²)`
(Eq. (1)) with `(+,-,-,-)` signature `(1, 3)`, obtained by negating `flrwWarpedBase`. -/
def flrwMetric (U : Opens ℝ) (a : U → ℝ)
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ a) (ha_pos : ∀ t : U, 0 < a t) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := U × EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.Manifold.negNondegenerateMetric (flrwWarpedBase U a ha ha_pos)

/-- Unfolding of `flrwMetric`. -/
lemma flrwMetric_def (U : Opens ℝ) (a : U → ℝ)
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ a) (ha_pos : ∀ t : U, 0 < a t) :
    flrwMetric U a ha ha_pos =
      TauCeti.Manifold.negNondegenerateMetric (flrwWarpedBase U a ha ha_pos) := by
  rfl

/-- Pointwise evaluation of `flrwMetric`: `ds² = dt² - a(t)² (dx² + dy² + dz²)`. -/
@[simp]
lemma flrwMetric_apply (U : Opens ℝ) (a : U → ℝ)
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ a) (ha_pos : ∀ t : U, 0 < a t)
    (p : U × EuclideanSpace ℝ (Fin 3))
    (u w : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p) :
    flrwMetric U a ha ha_pos p u w =
      NormedSpace.fromTangentSpace p.1.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1
            (TauCeti.Manifold.tangentSpaceProdEquiv p u).1) *
        NormedSpace.fromTangentSpace p.1.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1
            (TauCeti.Manifold.tangentSpaceProdEquiv p w).1) -
      a p.1 ^ 2 *
        inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).2 := by
  rw [flrwMetric_def, TauCeti.Manifold.negNondegenerateMetric_apply, flrwWarpedBase,
    TauCeti.Manifold.grwWarpedMetric_apply, inner_flatSpatialMetric]
  ring

/-- Signature `(1, 3)` of `flrwMetric` at every spacetime point. -/
@[simp]
theorem signature_flrwMetric (U : Opens ℝ) (a : U → ℝ)
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ a) (ha_pos : ∀ t : U, 0 < a t)
    (p : U × EuclideanSpace ℝ (Fin 3)) :
    (flrwMetric U a ha ha_pos).signature p = (1, 3) := by
  rw [flrwMetric_def, TauCeti.Manifold.signature_negNondegenerateMetric, flrwWarpedBase,
    TauCeti.Manifold.signature_grwWarpedMetric, finrank_euclideanSpace_fin]

/-- Scalar curvature of the warped base `flrwWarpedBase` equals `6 (a''/a + (a'/a)²)`
via O'Neill's warped-product formula on 3D Euclidean space. -/
theorem scalarCurvature_flrwWarpedBase (U : Opens ℝ) (a : U → ℝ)
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ a) (ha_pos : ∀ t : U, 0 < a t)
    (p : U × EuclideanSpace ℝ (Fin 3)) :
    (flrwWarpedBase U a ha ha_pos).scalarCurvature
        (flrwWarpedBase U a ha ha_pos).leviCivitaConnection p =
      6 * (TauCeti.Manifold.timeDeriv U (TauCeti.Manifold.timeDeriv U a) p.1 / a p.1) +
        6 * (TauCeti.Manifold.timeDeriv U a p.1 ^ 2 / a p.1 ^ 2) := by
  rw [flrwWarpedBase, TauCeti.Manifold.scalarCurvature_grwWarpedMetric,
    finrank_euclideanSpace_fin]
  have hflat :
      flatSpatialMetric.toNondegenerateMetric.scalarCurvature
          flatSpatialMetric.toNondegenerateMetric.leviCivitaConnection p.2 = 0 := by
    rw [TauCeti.Manifold.scalarCurvature_toNondegenerateMetric_eq_of_inner_eq
      flatSpatialMetric inner_flatSpatialMetric p.2]
    exact TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space p.2
  rw [hflat, zero_div, zero_add]
  norm_num

private lemma isLeviCivitaConnection_negNondegenerateMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    (TauCeti.Manifold.negNondegenerateMetric g).IsLeviCivitaConnection
      g.leviCivitaConnection := by
  have hLC := g.isLeviCivitaConnection_leviCivitaConnection
  refine ⟨?_, hLC.torsion⟩
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.isMetricCompatible_def]
  intro x Y Z hY hZ v
  have hneg :
      (fun y ↦ (TauCeti.Manifold.negNondegenerateMetric g) y (Y y) (Z y)) =
        -(fun y ↦ g y (Y y) (Z y)) := by
    ext y
    exact TauCeti.Manifold.negNondegenerateMetric_apply g y (Y y) (Z y)
  rw [hneg, mvfderiv_neg, neg_apply,
    hLC.isMetricCompatible.mvfderiv_eq hY hZ v,
    TauCeti.Manifold.negNondegenerateMetric_apply,
    TauCeti.Manifold.negNondegenerateMetric_apply]
  ring

private lemma leviCivitaConnection_negNondegenerateMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    (TauCeti.Manifold.negNondegenerateMetric g).leviCivitaConnection =
      g.leviCivitaConnection := by
  ext Y x v
  by_cases hY : MDiffAt (T% Y) x
  · exact (TauCeti.Manifold.negNondegenerateMetric
        g).isLeviCivitaConnection_leviCivitaConnection.uniqueness
      (isLeviCivitaConnection_negNondegenerateMetric g) hY v
  · rw [(TauCeti.Manifold.negNondegenerateMetric
        g).leviCivitaConnection_eq_zero_of_not_mdifferentiableAt hY,
      g.leviCivitaConnection_eq_zero_of_not_mdifferentiableAt hY]

private lemma scalarCurvature_negNondegenerateMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    (TauCeti.Manifold.negNondegenerateMetric g).scalarCurvature
        (TauCeti.Manifold.negNondegenerateMetric g).leviCivitaConnection x =
      -(g.scalarCurvature g.leviCivitaConnection x) := by
  have hcurv :
      (TauCeti.Manifold.negNondegenerateMetric g).leviCivitaConnection.curvatureTensor x =
        g.leviCivitaConnection.curvatureTensor x := by
    refine CovariantDerivative.curvatureTensor_congr
      (TauCeti.Manifold.negNondegenerateMetric g).leviCivitaConnection ?_ x
    intro σ _ y
    rw [leviCivitaConnection_negNondegenerateMetric g]
  have hricci :
      (TauCeti.Manifold.negNondegenerateMetric g).leviCivitaConnection.ricciTensor x =
        g.leviCivitaConnection.ricciTensor x := by
    ext u v
    simp only [CovariantDerivative.ricciTensor_apply, hcurv]
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.scalarCurvature_def,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.scalarCurvature_def,
    hricci, LinearMap.BilinForm.metricTrace_def, LinearMap.BilinForm.metricTrace_def]
  have hop :
      ((TauCeti.Manifold.negNondegenerateMetric g) x).toBilinForm.metricOp
          ((TauCeti.Manifold.negNondegenerateMetric g).nondegenerate x)
          (g.leviCivitaConnection.ricciTensor x) =
        -((g x).toBilinForm.metricOp (g.nondegenerate x)
          (g.leviCivitaConnection.ricciTensor x)) := by
    symm
    rw [LinearMap.BilinForm.eq_metricOp_iff]
    intro u v
    change (TauCeti.Manifold.negNondegenerateMetric g) x
        (-((g x).toBilinForm.metricOp (g.nondegenerate x)
          (g.leviCivitaConnection.ricciTensor x) u)) v =
      g.leviCivitaConnection.ricciTensor x u v
    rw [TauCeti.Manifold.negNondegenerateMetric_apply, map_neg, neg_apply, neg_neg]
    exact LinearMap.BilinForm.apply_metricOp_apply (g x).toBilinForm (g.nondegenerate x)
      (g.leviCivitaConnection.ricciTensor x) u v
  rw [hop, map_neg]

/-- Scalar curvature of the `(+,-,-,-)` FLRW metric `flrwMetric` (Eq. (1)) equals
`-6 (a''/a + (a'/a)²)` by negating `scalarCurvature_flrwWarpedBase`. -/
theorem scalarCurvature_flrwMetric (U : Opens ℝ) (a : U → ℝ)
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ a) (ha_pos : ∀ t : U, 0 < a t)
    (p : U × EuclideanSpace ℝ (Fin 3)) :
    (flrwMetric U a ha ha_pos).scalarCurvature
        (flrwMetric U a ha ha_pos).leviCivitaConnection p =
      -(6 * (TauCeti.Manifold.timeDeriv U (TauCeti.Manifold.timeDeriv U a) p.1 / a p.1) +
        6 * (TauCeti.Manifold.timeDeriv U a p.1 ^ 2 / a p.1 ^ 2)) := by
  rw [flrwMetric_def, scalarCurvature_negNondegenerateMetric, scalarCurvature_flrwWarpedBase]

/-- Evaluating `TauCeti.Manifold.timeDeriv` on `⊤ : Opens ℝ` for `f ∘ Subtype.val` as
`deriv f`. -/
lemma timeDeriv_top_apply {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    TauCeti.Manifold.timeDeriv (⊤ : Opens ℝ) (fun s : (⊤ : Opens ℝ) ↦ f s.1) ⟨t, trivial⟩ =
      deriv f t :=
  TauCeti.Manifold.timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) hf

/-- Evaluating the second iterated `TauCeti.Manifold.timeDeriv` on `⊤ : Opens ℝ` for a smooth
function `f` as `deriv (deriv f)`. -/
lemma timeDeriv_timeDeriv_top_apply {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    TauCeti.Manifold.timeDeriv (⊤ : Opens ℝ)
        (TauCeti.Manifold.timeDeriv (⊤ : Opens ℝ) (fun s : (⊤ : Opens ℝ) ↦ f s.1))
        ⟨t, trivial⟩ =
      deriv (deriv f) t := by
  have hcd := contDiff_infty_iff_deriv.mp hf
  have hfun :
      TauCeti.Manifold.timeDeriv (⊤ : Opens ℝ) (fun s : (⊤ : Opens ℝ) ↦ f s.1) =
        fun s : (⊤ : Opens ℝ) ↦ deriv f s.1 :=
    funext fun s ↦ TauCeti.Manifold.timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) (hcd.1 s.1)
  rw [hfun]
  exact TauCeti.Manifold.timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) (h := deriv f) (t := ⟨t, trivial⟩)
    ((contDiff_infty_iff_deriv.mp hcd.2).1 t)

end FLRWMetric

/-! ### 3. Power-Law Coupling, Potential, Lagrangian, and Energy (Eq. (7)) -/

/-- Coupling function `F(φ) = F₀ φ^κ` for hyperbolic inflation in the Jordan frame. -/
def powerCoupling (F₀ κ φ : ℝ) : ℝ :=
  F₀ * φ ^ κ

@[simp]
lemma powerCoupling_apply (F₀ κ φ : ℝ) : powerCoupling F₀ κ φ = F₀ * φ ^ κ := by
  rfl

/-- Potential function `V(φ) = V₀ φ^λ` for hyperbolic inflation in the Jordan frame. -/
def powerPotential (V₀ lam φ : ℝ) : ℝ :=
  V₀ * φ ^ lam

@[simp]
lemma powerPotential_apply (V₀ lam φ : ℝ) : powerPotential V₀ lam φ = V₀ * φ ^ lam := by
  rfl

/-- Point-like minisuperspace Lagrangian (Eq. (7)):
`L(a, φ, ψ; a', φ', ψ') = 3 a φ a'² + 3 a² a' φ' - (ω/(2φ)) a³ φ'² - (1/2) a³ F(φ)² ψ'² + a³ V`. -/
def jordanLagrangian (ωBD : ℝ) (F V : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  3 * x.1 0 * x.1 1 * x.2 0 ^ 2 + 3 * x.1 0 ^ 2 * x.2 0 * x.2 1 -
    ωBD / (2 * x.1 1) * x.1 0 ^ 3 * x.2 1 ^ 2 -
    (1 / 2 : ℝ) * x.1 0 ^ 3 * F (x.1 1) ^ 2 * x.2 2 ^ 2 +
    x.1 0 ^ 3 * V (x.1 1)

@[simp]
lemma jordanLagrangian_apply (ωBD : ℝ) (F V : ℝ → ℝ)
    (q v : EuclideanSpace ℝ (Fin 3)) :
    jordanLagrangian ωBD F V (q, v) =
      3 * q 0 * q 1 * v 0 ^ 2 + 3 * q 0 ^ 2 * v 0 * v 1 -
        ωBD / (2 * q 1) * q 0 ^ 3 * v 1 ^ 2 -
        (1 / 2 : ℝ) * q 0 ^ 3 * F (q 1) ^ 2 * v 2 ^ 2 +
        q 0 ^ 3 * V (q 1) := by
  rfl

/-- Specialized point-like Lagrangian with `F(φ) = F₀ φ^κ` and `V(φ) = V₀ φ^λ`. -/
def jordanPowerLagrangian (ωBD F₀ V₀ κ lam : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  jordanLagrangian ωBD (powerCoupling F₀ κ) (powerPotential V₀ lam) x

/-- Unfolding of `jordanPowerLagrangian`. -/
lemma jordanPowerLagrangian_def (ωBD F₀ V₀ κ lam : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    jordanPowerLagrangian ωBD F₀ V₀ κ lam x =
      jordanLagrangian ωBD (powerCoupling F₀ κ) (powerPotential V₀ lam) x := by
  rfl

@[simp]
lemma jordanPowerLagrangian_apply (ωBD F₀ V₀ κ lam : ℝ)
    (q v : EuclideanSpace ℝ (Fin 3)) :
    jordanPowerLagrangian ωBD F₀ V₀ κ lam (q, v) =
      3 * q 0 * q 1 * v 0 ^ 2 + 3 * q 0 ^ 2 * v 0 * v 1 -
        ωBD / (2 * q 1) * q 0 ^ 3 * v 1 ^ 2 -
        (1 / 2 : ℝ) * q 0 ^ 3 * (F₀ * q 1 ^ κ) ^ 2 * v 2 ^ 2 +
        q 0 ^ 3 * (V₀ * q 1 ^ lam) := by
  rfl

/-- Hamiltonian energy `E_H = ∂_v L(q, v)(v) - L(q, v)` for `jordanLagrangian`:
`3 a φ a'² + 3 a² a' φ' - (ω / (2φ)) a³ φ'² - (1/2) a³ F(φ)² ψ'² - a³ V(φ)`. -/
def jordanEnergy (ωBD : ℝ) (F V : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  3 * x.1 0 * x.1 1 * x.2 0 ^ 2 + 3 * x.1 0 ^ 2 * x.2 0 * x.2 1 -
    ωBD / (2 * x.1 1) * x.1 0 ^ 3 * x.2 1 ^ 2 -
    (1 / 2 : ℝ) * x.1 0 ^ 3 * F (x.1 1) ^ 2 * x.2 2 ^ 2 -
    x.1 0 ^ 3 * V (x.1 1)

@[simp]
lemma jordanEnergy_apply (ωBD : ℝ) (F V : ℝ → ℝ)
    (q v : EuclideanSpace ℝ (Fin 3)) :
    jordanEnergy ωBD F V (q, v) =
      3 * q 0 * q 1 * v 0 ^ 2 + 3 * q 0 ^ 2 * v 0 * v 1 -
        ωBD / (2 * q 1) * q 0 ^ 3 * v 1 ^ 2 -
        (1 / 2 : ℝ) * q 0 ^ 3 * F (q 1) ^ 2 * v 2 ^ 2 -
        q 0 ^ 3 * V (q 1) := by
  rfl

/-- Power-law Hamiltonian energy `E_H` for `F(φ) = F₀ φ^κ` and `V(φ) = V₀ φ^λ`. -/
def jordanPowerEnergy (ωBD F₀ V₀ κ lam : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  jordanEnergy ωBD (powerCoupling F₀ κ) (powerPotential V₀ lam) x

lemma jordanPowerEnergy_def (ωBD F₀ V₀ κ lam : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    jordanPowerEnergy ωBD F₀ V₀ κ lam x =
      jordanEnergy ωBD (powerCoupling F₀ κ) (powerPotential V₀ lam) x := by
  rfl

/-! ### 4. Minisuperspace Metric (`ds_γ²`) -/

/-- Symmetric matrix `G(q)` representing the 3D minisuperspace line element
`ds_γ² = 6 a φ da² + 6 a² da dφ - (ω / φ) a³ dφ² - a³ F(φ)² dψ²`. -/
def minisuperspaceMatrix (ωBD : ℝ) (F : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![6 * q 0 * q 1, 3 * q 0 ^ 2, 0],
    ![3 * q 0 ^ 2, -(ωBD / q 1) * q 0 ^ 3, 0],
    ![0, 0, -q 0 ^ 3 * F (q 1) ^ 2]
  ]

lemma minisuperspaceMatrix_apply (ωBD : ℝ) (F : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) :
    minisuperspaceMatrix ωBD F q i j =
      ![
        ![6 * q 0 * q 1, 3 * q 0 ^ 2, 0],
        ![3 * q 0 ^ 2, -(ωBD / q 1) * q 0 ^ 3, 0],
        ![0, 0, -q 0 ^ 3 * F (q 1) ^ 2]
      ] i j := by
  rfl

lemma minisuperspaceMatrix_isSymm (ωBD : ℝ) (F : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    (minisuperspaceMatrix ωBD F q).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Decomposition `L(q, v) = (1 / 2) vᵀ G(q) v + a³ V(φ)`. -/
theorem jordanLagrangian_eq_minisuperspace (ωBD : ℝ) (F V : ℝ → ℝ)
    (q v : EuclideanSpace ℝ (Fin 3)) :
    jordanLagrangian ωBD F V (q, v) =
      (1 / 2 : ℝ) * dotProduct v ((minisuperspaceMatrix ωBD F q).mulVec v) +
        q 0 ^ 3 * V (q 1) := by
  simp only [jordanLagrangian_apply, dotProduct, mulVec, Fin.sum_univ_three,
    minisuperspaceMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Determinant of the minisuperspace metric matrix: `det G = 3 a⁷ F(φ)² (3 + 2 ω)` when
`φ ≠ 0`. -/
theorem det_minisuperspaceMatrix (ωBD : ℝ) (F : ℝ → ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq1 : q 1 ≠ 0) :
    (minisuperspaceMatrix ωBD F q).det = 3 * q 0 ^ 7 * F (q 1) ^ 2 * (3 + 2 * ωBD) := by
  rw [Matrix.det_fin_three]
  simp only [minisuperspaceMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp [hq1]
  ring

/-- Nondegeneracy criterion for the minisuperspace metric (`det G ≠ 0` iff `a ≠ 0`, `F(φ) ≠ 0`,
and `3 + 2 ω ≠ 0` when `φ ≠ 0`). -/
theorem det_minisuperspaceMatrix_ne_zero (ωBD : ℝ) (F : ℝ → ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq0 : q 0 ≠ 0) (hq1 : q 1 ≠ 0)
    (hF : F (q 1) ≠ 0) (hωBD : 3 + 2 * ωBD ≠ 0) :
    (minisuperspaceMatrix ωBD F q).det ≠ 0 := by
  rw [det_minisuperspaceMatrix ωBD F hq1]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 7 hq0))
    (pow_ne_zero 2 hF)) hωBD

/-! ### 5. Derivatives of `jordanLagrangian` and Energy Identity -/

/-- Velocity partial derivative linear map `∂_v L(q, v)` for `jordanLagrangian`. -/
def jordanVelDerivLM (ωBD : ℝ) (F : ℝ → ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (6 * q 0 * q 1 * v 0 + 3 * q 0 ^ 2 * v 1) • coordProj 0 +
    (3 * q 0 ^ 2 * v 0 - ωBD / q 1 * q 0 ^ 3 * v 1) • coordProj 1 -
    (q 0 ^ 3 * F (q 1) ^ 2 * v 2) • coordProj 2

@[simp]
lemma jordanVelDerivLM_apply (ωBD : ℝ) (F : ℝ → ℝ)
    (q v w : EuclideanSpace ℝ (Fin 3)) :
    jordanVelDerivLM ωBD F q v w =
      (6 * q 0 * q 1 * v 0 + 3 * q 0 ^ 2 * v 1) * w 0 +
        (3 * q 0 ^ 2 * v 0 - ωBD / q 1 * q 0 ^ 3 * v 1) * w 1 -
        (q 0 ^ 3 * F (q 1) ^ 2 * v 2) * w 2 := by
  simp only [jordanVelDerivLM, sub_apply, add_apply, smul_apply, coordProj_apply,
    smul_eq_mul]

/-- Position partial derivative linear map `∂_q L(q, v)` for `jordanLagrangian` given
`F'(φ)` and `V'(φ)`. -/
def jordanPosDerivLM (ωBD : ℝ) (F F' V V' : ℝ)
    (q v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (3 * q 1 * v 0 ^ 2 + 6 * q 0 * v 0 * v 1 - 3 * ωBD / (2 * q 1) * q 0 ^ 2 * v 1 ^ 2 -
      (3 / 2 : ℝ) * q 0 ^ 2 * F ^ 2 * v 2 ^ 2 + 3 * q 0 ^ 2 * V) • coordProj 0 +
    (3 * q 0 * v 0 ^ 2 + ωBD / (2 * q 1 ^ 2) * q 0 ^ 3 * v 1 ^ 2 -
      q 0 ^ 3 * F * F' * v 2 ^ 2 + q 0 ^ 3 * V') • coordProj 1

@[simp]
lemma jordanPosDerivLM_apply (ωBD F F' V V' : ℝ)
    (q v w : EuclideanSpace ℝ (Fin 3)) :
    jordanPosDerivLM ωBD F F' V V' q v w =
      (3 * q 1 * v 0 ^ 2 + 6 * q 0 * v 0 * v 1 - 3 * ωBD / (2 * q 1) * q 0 ^ 2 * v 1 ^ 2 -
        (3 / 2 : ℝ) * q 0 ^ 2 * F ^ 2 * v 2 ^ 2 + 3 * q 0 ^ 2 * V) * w 0 +
      (3 * q 0 * v 0 ^ 2 + ωBD / (2 * q 1 ^ 2) * q 0 ^ 3 * v 1 ^ 2 -
        q 0 ^ 3 * F * F' * v 2 ^ 2 + q 0 ^ 3 * V') * w 1 := by
  simp only [jordanPosDerivLM, add_apply, smul_apply, coordProj_apply, smul_eq_mul]

/-- Exact Fréchet derivative of `jordanLagrangian` in velocity `v`. -/
theorem hasFDerivAt_jordanLagrangian_vel (ωBD : ℝ) (F V : ℝ → ℝ)
    (q v : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun u ↦ jordanLagrangian ωBD F V (q, u))
      (jordanVelDerivLM ωBD F q v) v := by
  have hc0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) (coordProj 0) v :=
    hasFDerivAt_coord 0 v
  have hc1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) (coordProj 1) v :=
    hasFDerivAt_coord 1 v
  have hc2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) (coordProj 2) v :=
    hasFDerivAt_coord 2 v
  have hraw :=
    (((((hc0.pow 2).const_mul (3 * q 0 * q 1)).add
      ((hc0.const_mul (3 * q 0 ^ 2)).mul hc1)).sub
      ((hc1.pow 2).const_mul (ωBD / (2 * q 1) * q 0 ^ 3))).sub
      ((hc2.pow 2).const_mul ((1 / 2 : ℝ) * q 0 ^ 3 * F (q 1) ^ 2))).add
      (hasFDerivAt_const (q 0 ^ 3 * V (q 1)) v)
  refine hraw.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, coordProj_apply, jordanVelDerivLM_apply,
    smul_eq_mul, zero_apply]
  ring

/-- `fderiv` in velocity equals `jordanVelDerivLM`. -/
theorem fderiv_jordanLagrangian_vel (ωBD : ℝ) (F V : ℝ → ℝ)
    (q v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun u ↦ jordanLagrangian ωBD F V (q, u)) v =
      jordanVelDerivLM ωBD F q v :=
  (hasFDerivAt_jordanLagrangian_vel ωBD F V q v).fderiv

/-- Exact Fréchet derivative of `jordanLagrangian` in position `q` when `q 1 ≠ 0` and
`F, V` are differentiable at `q 1`. -/
theorem hasFDerivAt_jordanLagrangian_pos (ωBD : ℝ) {F V : ℝ → ℝ} {F' V' : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hq1 : q 1 ≠ 0)
    (hF : HasDerivAt F F' (q 1)) (hV : HasDerivAt V V' (q 1))
    (v : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y ↦ jordanLagrangian ωBD F V (y, v))
      (jordanPosDerivLM ωBD (F (q 1)) F' (V (q 1)) V' q v) q := by
  have hc0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) (coordProj 0) q :=
    hasFDerivAt_coord 0 q
  have hc1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) (coordProj 1) q :=
    hasFDerivAt_coord 1 q
  have hFc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ F (y 1))
      (F' • coordProj 1) q :=
    (hF.comp_hasFDerivAt q hc1).congr_fderiv (by ext w; simp [smul_eq_mul])
  have hVc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ V (y 1))
      (V' • coordProj 1) q :=
    (hV.comp_hasFDerivAt q hc1).congr_fderiv (by ext w; simp [smul_eq_mul])
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 * y 1)⁻¹)
      ((-(2 * q 1 ^ 2)⁻¹) • coordProj 1) q := by
    refine ((hasDerivAt_inv (mul_ne_zero two_ne_zero hq1)).comp_hasFDerivAt q
      (hc1.const_mul 2)).congr_fderiv ?_
    ext w
    simp only [smul_apply, coordProj_apply, smul_eq_mul]
    field_simp [hq1]
  have hq3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 3)
      ((3 * q 0 ^ 2) • coordProj 0) q := by
    refine (hc0.pow 3).congr_fderiv ?_
    ext w
    simp only [smul_apply, coordProj_apply, smul_eq_mul]
    ring
  have hq2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 2)
      ((2 * q 0) • coordProj 0) q := by
    refine (hc0.pow 2).congr_fderiv ?_
    ext w
    simp only [smul_apply, coordProj_apply, smul_eq_mul]
    ring
  have ht1 := ((hc0.mul hc1).const_mul (3 * v 0 ^ 2))
  have ht2 := (hq2.const_mul (3 * v 0 * v 1))
  have ht3 := (((hinv.const_mul ωBD).mul hq3).const_mul (v 1 ^ 2))
  have ht4 := ((hq3.mul (hFc.pow 2)).const_mul ((1 / 2 : ℝ) * v 2 ^ 2))
  have ht5 := hq3.mul hVc
  have hcomb := (((ht1.add ht2).sub ht3).sub ht4).add ht5
  refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp only [jordanLagrangian_apply, div_eq_mul_inv, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  · ext w
    simp only [add_apply, sub_apply, smul_apply, coordProj_apply, jordanPosDerivLM_apply,
      smul_eq_mul]
    field_simp [hq1]
    ring

/-- Joint Fréchet derivative of `jordanLagrangian` on `(q, v)`. -/
theorem hasFDerivAt_jordanLagrangian (ωBD : ℝ) {F V : ℝ → ℝ} {F' V' : ℝ}
    {q v : EuclideanSpace ℝ (Fin 3)} (hq1 : q 1 ≠ 0)
    (hF : HasDerivAt F F' (q 1)) (hV : HasDerivAt V V' (q 1)) :
    HasFDerivAt (jordanLagrangian ωBD F V)
      ((jordanPosDerivLM ωBD (F (q 1)) F' (V (q 1)) V' q v).coprod
        (jordanVelDerivLM ωBD F q v)) (q, v) := by
  have hc0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ x.1 0)
      ((coordProj 0).comp (fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))))
      (q, v) :=
    ((coordProj 0).comp (fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))).hasFDerivAt
  have hc1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ x.1 1)
      ((coordProj 1).comp (fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))))
      (q, v) :=
    ((coordProj 1).comp (fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))).hasFDerivAt
  have hv0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ x.2 0)
      ((coordProj 0).comp (snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))))
      (q, v) :=
    ((coordProj 0).comp (snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))).hasFDerivAt
  have hv1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ x.2 1)
      ((coordProj 1).comp (snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))))
      (q, v) :=
    ((coordProj 1).comp (snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))).hasFDerivAt
  have hv2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ x.2 2)
      ((coordProj 2).comp (snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))))
      (q, v) :=
    ((coordProj 2).comp (snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))).hasFDerivAt
  have hFc := hF.comp_hasFDerivAt (q, v) hc1
  have hVc := hV.comp_hasFDerivAt (q, v) hc1
  have hinv := (hasDerivAt_inv (mul_ne_zero two_ne_zero hq1)).comp_hasFDerivAt (q, v)
    (hc1.const_mul 2)
  have hcomb :=
    ((((((hc0.mul hc1).mul (hv0.pow 2)).const_mul 3).add
      ((((hc0.pow 2).mul hv0).mul hv1).const_mul 3)).sub
      ((((hinv.const_mul ωBD).mul (hc0.pow 3)).mul (hv1.pow 2)))).sub
      (((((hc0.pow 3).mul (hFc.pow 2)).mul (hv2.pow 2)).const_mul (1 / 2 : ℝ)))).add
      ((hc0.pow 3).mul hVc)
  refine (hcomb.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ⟨q', v'⟩ ↦ ?_)).congr_fderiv ?_
  · simp only [jordanLagrangian_apply, div_eq_mul_inv, Pi.add_apply, Pi.sub_apply,
      Pi.mul_apply, Function.comp_apply]
    ring
  · refine ContinuousLinearMap.ext fun w ↦ ?_
    simp only [coprod_apply, jordanPosDerivLM_apply, jordanVelDerivLM_apply,
      add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      coe_fst', coe_snd', coordProj_apply, Pi.mul_apply, Function.comp_apply, smul_eq_mul]
    field_simp [hq1]
    ring

/-- The Hamiltonian energy `∂_v L(q, v)(v) - L(q, v)` equals `jordanEnergy`. -/
theorem fderiv_vel_sub_jordanLagrangian (ωBD : ℝ) (F V : ℝ → ℝ)
    (q v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun u ↦ jordanLagrangian ωBD F V (q, u)) v v -
        jordanLagrangian ωBD F V (q, v) =
      jordanEnergy ωBD F V (q, v) := by
  rw [fderiv_jordanLagrangian_vel, jordanVelDerivLM_apply, jordanLagrangian_apply,
    jordanEnergy_apply]
  ring

/-- `jordanLagrangian` is `C^∞` on `positiveConfigDomain ×ˢ Set.univ` when `F, V` are `C^∞`
on `Ioi 0`. -/
theorem contDiffOn_jordanLagrangian (ωBD : ℝ) {F V : ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Ioi 0)) (hV : ContDiffOn ℝ ∞ V (Ioi 0)) :
    ContDiffOn ℝ ∞ (jordanLagrangian ωBD F V)
      ((positiveConfigDomain : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ Set.univ) := by
  set S : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
    (positiveConfigDomain : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ Set.univ
  have hc0 : ContDiffOn ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ x.1 0) S :=
    ((coordProj 0).comp (fst ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)))).contDiff.contDiffOn
  have hc1 : ContDiffOn ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ x.1 1) S :=
    ((coordProj 1).comp (fst ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)))).contDiff.contDiffOn
  have hv0 : ContDiffOn ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ x.2 0) S :=
    ((coordProj 0).comp (snd ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)))).contDiff.contDiffOn
  have hv1 : ContDiffOn ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ x.2 1) S :=
    ((coordProj 1).comp (snd ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)))).contDiff.contDiffOn
  have hv2 : ContDiffOn ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ x.2 2) S :=
    ((coordProj 2).comp (snd ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)))).contDiff.contDiffOn
  have hFc : ContDiffOn ℝ ∞ (fun x ↦ F (x.1 1)) S :=
    hF.comp hc1 (fun x hx ↦ hx.1.2)
  have hVc : ContDiffOn ℝ ∞ (fun x ↦ V (x.1 1)) S :=
    hV.comp hc1 (fun x hx ↦ hx.1.2)
  have hinv : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ωBD / (2 * x.1 1)) S :=
    contDiffOn_const.div (contDiffOn_const.mul hc1) fun x hx ↦
      mul_ne_zero two_ne_zero hx.1.2.ne'
  have h1 : ContDiffOn ℝ ∞ (fun x ↦ 3 * x.1 0 * x.1 1 * x.2 0 ^ 2) S :=
    ((contDiffOn_const.mul hc0).mul hc1).mul (hv0.pow 2)
  have h2 : ContDiffOn ℝ ∞ (fun x ↦ 3 * x.1 0 ^ 2 * x.2 0 * x.2 1) S :=
    ((contDiffOn_const.mul (hc0.pow 2)).mul hv0).mul hv1
  have h3 : ContDiffOn ℝ ∞ (fun x ↦ ωBD / (2 * x.1 1) * x.1 0 ^ 3 * x.2 1 ^ 2) S :=
    (hinv.mul (hc0.pow 3)).mul (hv1.pow 2)
  have h4 : ContDiffOn ℝ ∞ (fun x ↦ (1 / 2 : ℝ) * x.1 0 ^ 3 * F (x.1 1) ^ 2 * x.2 2 ^ 2) S :=
    ((contDiffOn_const.mul (hc0.pow 3)).mul (hFc.pow 2)).mul (hv2.pow 2)
  have h5 : ContDiffOn ℝ ∞ (fun x ↦ x.1 0 ^ 3 * V (x.1 1)) S :=
    (hc0.pow 3).mul hVc
  exact (((h1.add h2).sub h3).sub h4).add h5

/-- `powerCoupling F₀ κ` is `C^∞` on `Ioi 0`. -/
theorem contDiffOn_powerCoupling (F₀ κ : ℝ) :
    ContDiffOn ℝ ∞ (powerCoupling F₀ κ) (Ioi 0) :=
  contDiffOn_const.mul fun _ hx ↦
    (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt

/-- `powerPotential V₀ lam` is `C^∞` on `Ioi 0`. -/
theorem contDiffOn_powerPotential (V₀ lam : ℝ) :
    ContDiffOn ℝ ∞ (powerPotential V₀ lam) (Ioi 0) :=
  contDiffOn_const.mul fun _ hx ↦
    (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt

/-! ### 6. Cosmological Observables -/

/-- Hubble function `H(t) = a'(t) / a(t)`. -/
def hubble (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv a t / a t

@[simp]
lemma hubble_apply (a : ℝ → ℝ) (t : ℝ) : hubble a t = deriv a t / a t := by
  rfl

/-- Effective equation of state parameter `w_eff(t) = -1 - (2/3) H'(t) / H(t)²`. -/
def effEoS (H : ℝ → ℝ) (t : ℝ) : ℝ :=
  -1 - (2 / 3 : ℝ) * (deriv H t / H t ^ 2)

@[simp]
lemma effEoS_apply (H : ℝ → ℝ) (t : ℝ) :
    effEoS H t = -1 - (2 / 3 : ℝ) * (deriv H t / H t ^ 2) := by
  rfl

/-- Reparametrization of `w_eff` as `-1 - (2/3) H'/H²` from `a(t)` directly. -/
def effEoSOfScale (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  effEoS (hubble a) t

@[simp]
lemma effEoSOfScale_apply (a : ℝ → ℝ) (t : ℝ) :
    effEoSOfScale a t = -1 - (2 / 3 : ℝ) * (deriv (hubble a) t / hubble a t ^ 2) := by
  rfl

end Papers.arxiv_2206_03302

end
