module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krishnendu De, Young Jin Suh, and Uday Chand De,
"Characterizations of Perfect fluid spacetimes obeying $f(\mathcal{R})$-gravity equipped with
different gradient solitons", arXiv:2202.03254 (v1), https://arxiv.org/abs/2202.03254 (DOI:
10.1142/S0219887823501748). Original paper copyright (c) 2022 the author(s), licensed under CC BY
4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import PaperLib.Geometry.RobertsonWalker.Ricci
public import Papers.arxiv_2202_03254.PerfectFluidFR

import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Existence of $\eta$-Ricci Solitons on Four-Dimensional Flat-Sliced de Sitter Spacetime

Formalization of Section 2 of Krishnendu De, Young Jin Suh, and Uday Chand De, *Characterizations
of Perfect fluid spacetimes obeying $f(\mathcal{R})$-gravity equipped with different gradient
solitons* (`arXiv:2202.03254v1`), constructing the four-dimensional Lorentzian metric
$ds^2 = -(d\mathrm{w}_4)^2 + e^{2\mathrm{w}_4}[(d\mathrm{w}_3)^2 + (d\mathrm{w}_2)^2 +
(d\mathrm{w}_1)^2]$ on $\mathbb{R}^4$ (`flatDeSitterMetric 3 1`), verifying its coordinate metric
components, Levi-Civita connection (Christoffel) components, Riemann curvature components, Ricci
tensor, scalar curvature, and Lie derivative along $\rho = \partial_{\mathrm{w}_4}$, and classifying
all $\eta$-Ricci and gradient $\eta$-Ricci soliton parameters $(\beta_1, \beta_2)$ with $\eta =
\mathcal{B}$.

## Main declarations

- `Papers.arxiv_2202_03254.deSitterTimeVelocity`,
  `Papers.arxiv_2202_03254.deSitterTimeForm`,
  `Papers.arxiv_2202_03254.deSitterSpatialFrame`,
  `Papers.arxiv_2202_03254.deSitterSpatialField`,
  `Papers.arxiv_2202_03254.deSitterNegTimePotential`: unit timelike velocity field
  $\rho = \partial_{\mathrm{w}_4}$, its metric-dual $1$-form $\mathcal{B}(u) = g(u, \rho)$, the
  spatial coordinate frame fields $\partial_{\mathrm{w}_i}$, and the non-constant cosmic time
  potential $\psi(\mathrm{w}_4, y) = -\mathrm{w}_4$.
- `Papers.arxiv_2202_03254.isLorentzianMetric_flatDeSitterMetric_three_one`,
  `Papers.arxiv_2202_03254.flatDeSitterMetric_three_one_time_time`,
  `Papers.arxiv_2202_03254.flatDeSitterMetric_three_one_spatial_spatial`,
  `Papers.arxiv_2202_03254.flatDeSitterMetric_three_one_time_spatial`: Lorentzian signature
  `(3, 1)` and coordinate metric components $g_{44} = -1$, $g_{ij} = \delta_{ij} e^{2\mathrm{w}_4}$,
  and $g_{4i} = 0$.
- `Papers.arxiv_2202_03254.leviCivitaConnection_deSitterTimeVelocity_time`,
  `Papers.arxiv_2202_03254.leviCivitaConnection_deSitterTimeVelocity_spatial`,
  `Papers.arxiv_2202_03254.leviCivitaConnection_deSitterSpatialField_spatial`,
  `Papers.arxiv_2202_03254.curvatureTensor_flatDeSitterMetric_three_one_spatial_time`,
  `Papers.arxiv_2202_03254.curvatureTensor_flatDeSitterMetric_three_one_spatial_spatial`,
  `Papers.arxiv_2202_03254.ricciTensor_flatDeSitterMetric_three_one_time_time`,
  `Papers.arxiv_2202_03254.ricciTensor_flatDeSitterMetric_three_one_spatial_spatial`: coordinate
  Christoffel / Levi-Civita connection formulas, Riemann curvature components, and Ricci tensor
  components under the standard Levi-Civita curvature convention.
- `Papers.arxiv_2202_03254.lieDerivMetric_deSitterTimeVelocity`,
  `Papers.arxiv_2202_03254.isEtaRicciSoliton_flatDeSitterMetric_three_one_iff`,
  `Papers.arxiv_2202_03254.isGradientEtaRicciSoliton_flatDeSitterMetric_three_one_neg_time_iff`,
  `Papers.arxiv_2202_03254.exists_proper_etaRicciSoliton_flatDeSitterMetric_three_one`,
  `Papers.arxiv_2202_03254.not_isEtaRicciSoliton_flatDeSitterMetric_three_one_printed`,
  `Papers.arxiv_2202_03254.not_isExpandingSoliton_of_isEtaRicciSoliton_flatDeSitter`,
  `Papers.arxiv_2202_03254.obeysFRGravity_flatDeSitterMetric_three_one_starobinsky`: unique
  parameter classification $(\beta_1, \beta_2) = (-1, -4)$, non-constant gradient potential
  realization, refutation of the printed expanding parameters $(-1, 2)$, and Starobinsky
  $f(\mathcal{R}) = \mathcal{R} + \alpha \mathcal{R}^2$ field equations on four-dimensional
  de Sitter spacetime.

## Source correspondence

- `arXiv:2202.03254v1` (`gradient_soliton_in_F_R_-gravity.tex`):
  - Section 2, Eqs. (2.1)–(2.2) (, , lines 145–155):
    `deSitterTimeVelocity`, `deSitterTimeForm`, `deSitterSpatialFrame`,
    `isLorentzianMetric_flatDeSitterMetric_three_one`,
    `flatDeSitterMetric_three_one_time_time`,
    `flatDeSitterMetric_three_one_spatial_spatial`,
    `flatDeSitterMetric_three_one_time_spatial`.
  - Section 2, lines 156–163 (Christoffel symbols, curvature tensor, Ricci tensor, and scalar
    curvature): `leviCivitaConnection_deSitterTimeVelocity_time`,
    `leviCivitaConnection_deSitterTimeVelocity_spatial`,
    `leviCivitaConnection_deSitterSpatialField_spatial`,
    `curvatureTensor_flatDeSitterMetric_three_one_spatial_time`,
    `curvatureTensor_flatDeSitterMetric_three_one_spatial_spatial`,
    `ricciTensor_flatDeSitterMetric_three_one_time_time`,
    `ricciTensor_flatDeSitterMetric_three_one_spatial_spatial`, and
    `TauCeti.Manifold.scalarCurvature_flatDeSitterMetric_three_one`.
  - Section 2, Eq. (2.3) (, line 167) and line 171:
    `lieDerivMetric_deSitterTimeVelocity`,
    `isEtaRicciSoliton_flatDeSitterMetric_three_one_iff`,
    `isGradientEtaRicciSoliton_flatDeSitterMetric_three_one_neg_time_iff`,
    `exists_proper_etaRicciSoliton_flatDeSitterMetric_three_one`,
    `not_isEtaRicciSoliton_flatDeSitterMetric_three_one_printed`,
    `not_isExpandingSoliton_of_isEtaRicciSoliton_flatDeSitter`.

## Formalization notes

- **Section 2 (lines 159–171 of `arXiv:2202.03254v1`)**: Lines 159–163 record $K_{1441} =
  e^{2\mathrm{w}_4}$, $K_{1221} = -e^{4\mathrm{w}_4}$, $\mathcal{S}_{11} = -3e^{2\mathrm{w}_4}$,
  $\mathcal{S}_{44} = 3$, and $\mathcal{R} = -12$ using the opposite curvature sign convention from
  Eq. (1.5) and Section 3. Under the standard Levi-Civita curvature convention used in Eqs. (1.1),
  (1.5), and Section 3, $K_{i44i} = -e^{2\mathrm{w}_4}$, $K_{ijji} = e^{4\mathrm{w}_4}$ ($i \neq
  j$), $\mathcal{S} = 3g$ ($\mathcal{S}_{ii} = 3e^{2\mathrm{w}_4}$, $\mathcal{S}_{44} = -3$), and
  $\mathcal{R} = 12$; since $\mathcal{L}_\rho g = 2(g + \eta \otimes \eta)$, the $\eta$-Ricci
  soliton equation holds if and only if $\beta_1 = -1$ and $\beta_2 = -4$, so the soliton is
  shrinking ($\beta_2 = -4 < 0$) rather than expanding ($\beta_2 = 2 > 0$).
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2202_03254

/-! ### 1. Four-Dimensional Flat-Sliced de Sitter Coordinates and Metric Components -/

section DeSitterMetric

/-- Unit timelike coordinate velocity field `ρ = ∂_t` (`∂_{w₄}`) on four-dimensional flat-sliced
de Sitter spacetime `↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)`. -/
def deSitterTimeVelocity :
    Π q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3),
      TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q :=
  grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3))

/-- Propositional unfolding of `deSitterTimeVelocity`. -/
theorem deSitterTimeVelocity_def :
    deSitterTimeVelocity =
      grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3)) := rfl

/-- Velocity 1-form `η_q(u) = B_q(u) = g_q(u, ρ_q)` metric-dual to `deSitterTimeVelocity`. -/
def deSitterTimeForm :
    (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) →
      TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q → ℝ :=
  perfectFluidForm (flatDeSitterMetric 3 1) deSitterTimeVelocity

/-- Propositional unfolding of `deSitterTimeForm`. -/
theorem deSitterTimeForm_def :
    deSitterTimeForm = perfectFluidForm (flatDeSitterMetric 3 1) deSitterTimeVelocity := rfl

/-- Pointwise evaluation of `deSitterTimeForm`. -/
@[simp, grind =]
theorem deSitterTimeForm_apply
    (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3))
    (u : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q) :
    deSitterTimeForm q u = flatDeSitterMetric 3 1 q u (deSitterTimeVelocity q) := rfl

/-- Standard spatial coordinate frame vector `∂_{w_{i+1}}` (`i : Fin 3`) on four-dimensional
flat-sliced de Sitter spacetime `↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)`. -/
def deSitterSpatialFrame
    (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q :=
  (tangentSpaceProdEquiv q).symm
    (0, (EuclideanSpace.basisFun (Fin 3) ℝ i : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) q.2))

/-- Propositional unfolding of `deSitterSpatialFrame`. -/
theorem deSitterSpatialFrame_def
    (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    deSitterSpatialFrame q i =
      (tangentSpaceProdEquiv q).symm
        (0, (EuclideanSpace.basisFun (Fin 3) ℝ i :
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) q.2)) := rfl

/-- Global smooth spatial coordinate vector field `∂_{w_{i+1}}` (`i : Fin 3`) on four-dimensional
flat-sliced de Sitter spacetime. -/
def deSitterSpatialField (i : Fin 3) :
    Π q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3),
      TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q :=
  prodVectorField (0 : Π _ : ↥(⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) _)
    (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (EuclideanSpace.basisFun (Fin 3) ℝ i : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y))

theorem deSitterSpatialField_def (i : Fin 3) :
    deSitterSpatialField i =
      prodVectorField (0 : Π _ : ↥(⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) _)
        (fun y : EuclideanSpace ℝ (Fin 3) ↦
          (EuclideanSpace.basisFun (Fin 3) ℝ i :
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y)) := rfl

@[simp, grind =]
theorem deSitterSpatialField_apply
    (i : Fin 3) (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    deSitterSpatialField i q = deSitterSpatialFrame q i := by
  apply (tangentSpaceProdEquiv q).injective
  have h1 := tangentSpaceProdEquiv_prodVectorField (I := 𝓘(ℝ, ℝ))
    (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (0 : Π _ : ↥(⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) _)
    (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (EuclideanSpace.basisFun (Fin 3) ℝ i : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y)) q
  have h2 := (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ))
    (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q).apply_symm_apply
    (0, (EuclideanSpace.basisFun (Fin 3) ℝ i : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) q.2))
  exact h1.trans h2.symm

/-- Non-constant cosmic time potential `ψ(t, y) = -t` on four-dimensional flat-sliced de Sitter
spacetime, satisfying `grad_g ψ = ∂_t`. -/
def deSitterNegTimePotential (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) : ℝ := -q.1.1

theorem deSitterNegTimePotential_def (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    deSitterNegTimePotential q = -q.1.1 := rfl

@[simp, grind =]
theorem deSitterNegTimePotential_apply (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    deSitterNegTimePotential q = -q.1.1 := rfl

/-- `deSitterNegTimePotential` is `C^∞` on `↥(⊤ : Opens ℝ) × ℝ³`. -/
theorem contMDiff_deSitterNegTimePotential :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ) ∞ deSitterNegTimePotential :=
  (contMDiff_subtype_val.comp contMDiff_fst).neg

/-- `deSitterNegTimePotential` is non-constant (`¬ IsTrivialGradientEinsteinSoliton`). -/
theorem not_isTrivialGradientEinsteinSoliton_deSitterNegTimePotential :
    ¬ IsTrivialGradientEinsteinSoliton deSitterNegTimePotential :=
  not_isTrivialGradientEinsteinSoliton_of_ne (x := (⟨0, trivial⟩, 0)) (y := (⟨1, trivial⟩, 0))
    (by simp [deSitterNegTimePotential_apply])

/-- `flatDeSitterMetric 3 1` is a four-dimensional Lorentzian metric of signature `(3, 1)`. -/
theorem isLorentzianMetric_flatDeSitterMetric_three_one :
    IsLorentzianMetric 3 (flatDeSitterMetric 3 1) := by
  have h := isLorentzianMetric_grwWarpedMetric (⊤ : Opens ℝ)
    (fun t ↦ Real.exp (1 * t.1)) (contMDiff_exp_warping (⊤ : Opens ℝ) 1)
    (fun t ↦ Real.exp_pos (1 * t.1))
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top)
  rwa [finrank_euclideanSpace_fin, ← flatDeSitterMetric_def] at h

/-- Timelike metric component `g(∂_t, ∂_t) = -1` (`g_{44} = -1`) on `flatDeSitterMetric 3 1`. -/
theorem flatDeSitterMetric_three_one_time_time
    (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    flatDeSitterMetric 3 1 q (deSitterTimeVelocity q) (deSitterTimeVelocity q) = -1 := by
  rw [flatDeSitterMetric_def, deSitterTimeVelocity_def]
  exact grwWarpedMetric_grwUnitTimeField_self (⊤ : Opens ℝ) _ _ _ _ q

/-- Spatial metric components `g(∂_{w_i}, ∂_{w_j}) = δ_{ij} e^{2 w_4}` on `flatDeSitterMetric 3 1`.
-/
theorem flatDeSitterMetric_three_one_spatial_spatial
    (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    flatDeSitterMetric 3 1 q (deSitterSpatialFrame q i) (deSitterSpatialFrame q j) =
      if i = j then Real.exp (2 * q.1.1) else 0 := by
  rw [flatDeSitterMetric_apply, deSitterSpatialFrame_def, deSitterSpatialFrame_def,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  simp only [map_zero, mul_zero, neg_zero, zero_add]
  have hexp : Real.exp (1 * q.1.1) ^ 2 = Real.exp (2 * q.1.1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  change Real.exp (1 * q.1.1) ^ 2 *
    inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) = _
  rw [hexp, (EuclideanSpace.basisFun (Fin 3) ℝ).inner_eq_ite i j]
  split_ifs
  · ring
  · ring

/-- Mixed time-space metric components `g(∂_t, ∂_{w_i}) = 0` (`g_{4i} = 0`) on
`flatDeSitterMetric 3 1`. -/
theorem flatDeSitterMetric_three_one_time_spatial
    (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    flatDeSitterMetric 3 1 q (deSitterTimeVelocity q) (deSitterSpatialFrame q i) = 0 := by
  rw [flatDeSitterMetric_apply, deSitterTimeVelocity_def, deSitterSpatialFrame_def,
    tangentSpaceProdEquiv_grwUnitTimeField, ContinuousLinearEquiv.apply_symm_apply]
  simp only [map_zero, mul_zero, neg_zero, zero_add]
  exact mul_eq_zero_of_right _ (inner_zero_left _)

/-- Evaluation `η_q(∂_t) = -1` of `deSitterTimeForm` on `deSitterTimeVelocity`. -/
theorem deSitterTimeForm_time (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    deSitterTimeForm q (deSitterTimeVelocity q) = -1 := by
  rw [deSitterTimeForm_apply, flatDeSitterMetric_three_one_time_time]

/-- Evaluation `η_q(∂_{w_i}) = 0` of `deSitterTimeForm` on `deSitterSpatialFrame`. -/
theorem deSitterTimeForm_spatial
    (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    deSitterTimeForm q (deSitterSpatialFrame q i) = 0 := by
  rw [deSitterTimeForm_apply, flatDeSitterMetric_apply, deSitterTimeVelocity_def,
    deSitterSpatialFrame_def, tangentSpaceProdEquiv_grwUnitTimeField,
    ContinuousLinearEquiv.apply_symm_apply]
  simp only [map_zero, zero_mul, neg_zero, zero_add]
  exact mul_eq_zero_of_right _ (inner_zero_right _)

/-! ### 2. Coordinate Connection (Christoffel), Curvature, and Ricci Components -/

private lemma timeDeriv_exp_one_div (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    timeDeriv (⊤ : Opens ℝ) (fun t : ↥(⊤ : Opens ℝ) ↦ Real.exp (1 * t.1)) q.1 /
      Real.exp (1 * q.1.1) = 1 := by
  have hcomp : (fun t : ↥(⊤ : Opens ℝ) ↦ Real.exp (1 * t.1)) =
      (fun s : ℝ ↦ Real.exp (1 * s)) ∘ Subtype.val := rfl
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (1 * s)) (Real.exp (1 * q.1.1)) q.1.1 := by
    simpa using ((hasDerivAt_id q.1.1).const_mul (1 : ℝ)).exp
  rw [hcomp, timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) hd.differentiableAt, hd.deriv,
    div_self (Real.exp_pos _).ne']

private lemma timeDeriv_exp_one_eq (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    timeDeriv (⊤ : Opens ℝ) (fun t : ↥(⊤ : Opens ℝ) ↦ Real.exp (1 * t.1)) q.1 =
      Real.exp (1 * q.1.1) := by
  have h := timeDeriv_exp_one_div q
  exact (div_eq_one_iff_eq (Real.exp_pos _).ne').mp h

/-- Geodesic time acceleration `∇_{∂_t} ∂_t = 0` (`Γ^α_{44} = 0`) on `flatDeSitterMetric 3 1`. -/
theorem leviCivitaConnection_deSitterTimeVelocity_time
    (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    (flatDeSitterMetric 3 1).leviCivitaConnection deSitterTimeVelocity q
      (deSitterTimeVelocity q) = 0 := by
  apply (tangentSpaceProdEquiv q).injective
  rw [flatDeSitterMetric_def, deSitterTimeVelocity_def, leviCivitaConnection_grwUnitTimeField,
    tangentSpaceProdEquiv_grwUnitTimeField, smul_zero, map_zero]
  rfl

/-- Mixed Christoffel connection formula `∇_{∂_{w_i}} ∂_t = ∂_{w_i}` (`Γ^i_{i4} = 1`) on
`flatDeSitterMetric 3 1`. -/
theorem leviCivitaConnection_deSitterTimeVelocity_spatial
    (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (flatDeSitterMetric 3 1).leviCivitaConnection deSitterTimeVelocity q
      (deSitterSpatialFrame q i) = deSitterSpatialFrame q i := by
  apply (tangentSpaceProdEquiv q).injective
  rw [flatDeSitterMetric_def, deSitterTimeVelocity_def, deSitterSpatialFrame_def,
    leviCivitaConnection_grwUnitTimeField, timeDeriv_exp_one_div q, one_smul,
    ContinuousLinearEquiv.apply_symm_apply]

private lemma inner_euclidean3_ofLE (y : EuclideanSpace ℝ (Fin 3))
    (a b : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) :
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE (m := ∞) le_top).inner y a b =
      inner ℝ a b := by
  rw [Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  rfl

/-- Spatial Christoffel connection formula `∇_{∂_{w_i}} ∂_{w_j} = δ_{ij} e^{2 w_4} ∂_t`
(`Γ^4_{ii} = e^{2 w_4}`) on `flatDeSitterMetric 3 1`. -/
theorem leviCivitaConnection_deSitterSpatialField_spatial
    (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    (flatDeSitterMetric 3 1).leviCivitaConnection (deSitterSpatialField j) q
      (deSitterSpatialFrame q i) =
      (if i = j then Real.exp (2 * q.1.1) else 0) • deSitterTimeVelocity q := by
  let gE := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE (m := ∞) le_top
  let ei : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
    fun y ↦ (EuclideanSpace.basisFun (Fin 3) ℝ i : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y)
  let ej : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
    fun y ↦ (EuclideanSpace.basisFun (Fin 3) ℝ j : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y)
  have hej_sm : CMDiff ∞ (T% ej) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hej_cov : gE.toNondegenerateMetric.leviCivitaConnection ej q.2 (ei q.2) = 0 := by
    rw [leviCivitaConnection_toNondegenerateMetric_apply_eq_of_inner_eq gE inner_euclidean3_ofLE
      ((hej_sm q.2).mdifferentiableAt (by simp))]
    change (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) ej q.2) (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0
    rw [leviCivitaConnection_const_model_space]
    rfl
  apply (tangentSpaceProdEquiv q).injective
  rw [← deSitterSpatialField_apply i q, flatDeSitterMetric_def, deSitterSpatialField_def,
    deSitterSpatialField_def,
    leviCivitaConnection_grwWarpedMetric_vertical _ _ _ _ gE ei
      ((hej_sm q.2).mdifferentiableAt (by simp)),
    hej_cov, timeDeriv_exp_one_eq q, inner_euclidean3_ofLE, map_smul, deSitterTimeVelocity_def,
    tangentSpaceProdEquiv_grwUnitTimeField]
  change ((Real.exp (1 * q.1.1) * Real.exp (1 * q.1.1) *
      inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) •
        openRealUnitField (⊤ : Opens ℝ) q.1, 0) = _
  rw [← Real.exp_add, (EuclideanSpace.basisFun (Fin 3) ℝ).inner_eq_ite i j]
  ext
  · dsimp only
    split_ifs
    · simp [← two_mul]
    · simp
  · split_ifs
    · simp
    · simp

/-- Mixed timelike-spacelike Riemann curvature component `g(R(∂_{w_i}, ∂_t) ∂_t, ∂_{w_i}) =
-e^{2 w_4}` on `flatDeSitterMetric 3 1` (standard Levi-Civita curvature convention; opposite sign
to `+e^{2 w_4}` in Section 2 line 159). -/
theorem curvatureTensor_flatDeSitterMetric_three_one_spatial_time
    (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    flatDeSitterMetric 3 1 q
        ((flatDeSitterMetric 3 1).leviCivitaConnection.curvatureTensor q
          (deSitterSpatialFrame q i) (deSitterTimeVelocity q) (deSitterTimeVelocity q))
        (deSitterSpatialFrame q i) =
      -Real.exp (2 * q.1.1) := by
  let ei : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
    fun y ↦ (EuclideanSpace.basisFun (Fin 3) ℝ i : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y)
  have hei_sm : CMDiff ∞ (T% ei) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hei_ne : ei q.2 ≠ 0 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ne_zero i
  have hY_sm : CMDiff ∞ (T% (deSitterSpatialField i)) := by
    rw [deSitterSpatialField_def]
    exact contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))) hei_sm
  have hρ_sm : CMDiff ∞ (T% deSitterTimeVelocity) := by
    rw [deSitterTimeVelocity_def]
    exact contMDiff_grwUnitTimeField (⊤ : Opens ℝ)
  have hsec := pseudoSectionalCurvature_grwWarpedMetric (⊤ : Opens ℝ)
    (fun t ↦ Real.exp (1 * t.1)) (contMDiff_exp_warping (⊤ : Opens ℝ) 1)
    (fun t ↦ Real.exp_pos (1 * t.1))
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top) hei_sm q hei_ne
  have htd2 : timeDeriv (⊤ : Opens ℝ)
      (timeDeriv (⊤ : Opens ℝ) (fun t : ↥(⊤ : Opens ℝ) ↦ Real.exp (1 * t.1))) q.1 /
      Real.exp (1 * q.1.1) = 1 := by
    have h1 : timeDeriv (⊤ : Opens ℝ) (fun t : ↥(⊤ : Opens ℝ) ↦ Real.exp (1 * t.1)) =
        fun t ↦ Real.exp (1 * t.1) := funext fun t ↦ timeDeriv_exp_one_eq (t, 0)
    rw [h1]
    exact timeDeriv_exp_one_div q
  rw [← flatDeSitterMetric_def, ← deSitterTimeVelocity_def, ← deSitterSpatialField_def,
    pseudoSectionalCurvature_def, htd2] at hsec
  have hswap := apply_curvatureOperator_self_swap (flatDeSitterMetric 3 1) hρ_sm hY_sm q
  rw [hswap, ← (flatDeSitterMetric 3 1).leviCivitaConnection.curvatureTensor_apply q
    hY_sm hρ_sm hρ_sm, deSitterSpatialField_apply, flatDeSitterMetric_three_one_time_time,
    flatDeSitterMetric_three_one_spatial_spatial, flatDeSitterMetric_three_one_time_spatial] at hsec
  simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hsec
  have hden : (-1 : ℝ) * Real.exp (2 * q.1.1) ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.exp_pos _).ne'
  rw [div_eq_one_iff_eq hden] at hsec
  linarith

/-- Purely spatial Riemann curvature component `g(R(∂_{w_i}, ∂_{w_j}) ∂_{w_j}, ∂_{w_i}) =
e^{4 w_4}` for `i ≠ j` on `flatDeSitterMetric 3 1` (standard Levi-Civita curvature convention;
opposite sign to `-e^{4 w_4}` in Section 2 line 159). -/
theorem curvatureTensor_flatDeSitterMetric_three_one_spatial_spatial
    (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) {i j : Fin 3} (hij : i ≠ j) :
    flatDeSitterMetric 3 1 q
        ((flatDeSitterMetric 3 1).leviCivitaConnection.curvatureTensor q
          (deSitterSpatialFrame q i) (deSitterSpatialFrame q j) (deSitterSpatialFrame q j))
        (deSitterSpatialFrame q i) =
      Real.exp (4 * q.1.1) := by
  let gE := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE (m := ∞) le_top
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let bi : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) q.2 := b i
  let bj : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) q.2 := b j
  have hcurvE : gE.toNondegenerateMetric.leviCivitaConnection.curvatureTensor q.2
      bi bj bj = 0 := by
    rw [curvatureTensor_toNondegenerateMetric_eq_of_inner_eq gE inner_euclidean3_ofLE q.2,
      curvatureTensor_leviCivitaConnection_model_space]
    rfl
  have hprod := curvatureTensor_grwWarpedMetric_vertical (⊤ : Opens ℝ)
    (fun t ↦ Real.exp (1 * t.1)) (contMDiff_exp_warping (⊤ : Opens ℝ) 1)
    (fun t ↦ Real.exp_pos (1 * t.1)) gE q bi bj bj
  rw [← flatDeSitterMetric_def, hcurvE, timeDeriv_exp_one_eq q] at hprod
  have hin_jj : gE.inner q.2 bj bj = 1 := by
    rw [inner_euclidean3_ofLE]
    change inner ℝ (b j) (b j) = 1
    simp
  have hin_ij : gE.inner q.2 bi bj = 0 := by
    rw [inner_euclidean3_ofLE]
    change inner ℝ (b i) (b j) = 0
    simp [b.inner_eq_ite, hij]
  change tangentSpaceProdEquiv q
      ((flatDeSitterMetric 3 1).leviCivitaConnection.curvatureTensor q
        ((tangentSpaceProdEquiv q).symm (0, bi))
        ((tangentSpaceProdEquiv q).symm (0, bj))
        ((tangentSpaceProdEquiv q).symm (0, bj))) =
    (0, 0 + Real.exp (1 * q.1.1) ^ 2 • (gE.inner q.2 bj bj • bi - gE.inner q.2 bi bj • bj)) at hprod
  rw [hin_jj, hin_ij] at hprod
  simp only [zero_add, one_smul, zero_smul, sub_zero] at hprod
  rw [flatDeSitterMetric_apply, deSitterSpatialFrame_def, deSitterSpatialFrame_def]
  change -(NormedSpace.fromTangentSpace q.1.1 _ * NormedSpace.fromTangentSpace q.1.1 _) +
      Real.exp (1 * q.1.1) ^ 2 *
        inner ℝ (tangentSpaceProdEquiv q _).2 (tangentSpaceProdEquiv q _).2 = _
  rw [hprod, ContinuousLinearEquiv.apply_symm_apply]
  simp only [map_zero, mul_zero, neg_zero, zero_add]
  change Real.exp (1 * q.1.1) ^ 2 * inner ℝ (Real.exp (1 * q.1.1) ^ 2 • b i) (b i) =
    Real.exp (4 * q.1.1)
  rw [real_inner_smul_left, b.inner_eq_ite i i]
  simp only [↓reduceIte, mul_one]
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- Timelike Ricci component `Ric(∂_t, ∂_t) = -3` on `flatDeSitterMetric 3 1` (standard Levi-Civita
curvature sign convention). -/
theorem ricciTensor_flatDeSitterMetric_three_one_time_time
    (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    (flatDeSitterMetric 3 1).leviCivitaConnection.ricciTensor q
        (deSitterTimeVelocity q) (deSitterTimeVelocity q) = -3 := by
  rw [ricciTensor_flatDeSitterMetric_three_one_apply, flatDeSitterMetric_three_one_time_time]
  ring

/-- Spatial diagonal Ricci components `Ric(∂_{w_i}, ∂_{w_i}) = 3 e^{2 w_4}` on
`flatDeSitterMetric 3 1` (standard Levi-Civita curvature sign convention). -/
theorem ricciTensor_flatDeSitterMetric_three_one_spatial_spatial
    (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (flatDeSitterMetric 3 1).leviCivitaConnection.ricciTensor q
        (deSitterSpatialFrame q i) (deSitterSpatialFrame q i) =
      3 * Real.exp (2 * q.1.1) := by
  rw [ricciTensor_flatDeSitterMetric_three_one_apply, flatDeSitterMetric_three_one_spatial_spatial]
  simp

end DeSitterMetric

/-! ### 3. Lie Derivative, Gradient Potential, and Exact $\eta$-Ricci Soliton Classification -/

section DeSitterEtaRicciSoliton

private lemma apply_leviCivitaConnection_deSitterTimeVelocity
    (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q) :
    flatDeSitterMetric 3 1 q
        ((flatDeSitterMetric 3 1).leviCivitaConnection deSitterTimeVelocity q u) v =
      Real.exp (1 * q.1.1) ^ 2 *
        inner ℝ (tangentSpaceProdEquiv q u).2 (tangentSpaceProdEquiv q v).2 := by
  have hcov : tangentSpaceProdEquiv q
      ((flatDeSitterMetric 3 1).leviCivitaConnection deSitterTimeVelocity q u) =
      (0, (tangentSpaceProdEquiv q u).2) := by
    rw [flatDeSitterMetric_def, deSitterTimeVelocity_def, leviCivitaConnection_grwUnitTimeField,
      timeDeriv_exp_one_div q, one_smul]
  rw [flatDeSitterMetric_apply, hcov]
  simp [map_zero]

private lemma deSitterTimeForm_eq_neg_timeCoord
    (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3))
    (u : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q) :
    deSitterTimeForm q u =
      -NormedSpace.fromTangentSpace q.1.1
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) q.1 (tangentSpaceProdEquiv q u).1) := by
  rw [deSitterTimeForm_apply, flatDeSitterMetric_apply, deSitterTimeVelocity_def,
    tangentSpaceProdEquiv_grwUnitTimeField, fromTangentSpace_openRealUnitField]
  simp

/-- On four-dimensional flat-sliced de Sitter spacetime, `deSitterTimeVelocity` equals the metric
gradient of `deSitterNegTimePotential` (`ψ(t, y) = -t`). -/
theorem lorentzGrad_deSitterNegTimePotential :
    lorentzGrad (flatDeSitterMetric 3 1) deSitterNegTimePotential = deSitterTimeVelocity := by
  funext q
  refine ((eq_lorentzGrad_iff (flatDeSitterMetric 3 1) deSitterNegTimePotential q _).2
    fun v ↦ ?_).symm
  have hcomp : deSitterNegTimePotential =
      (((Neg.neg : ℝ → ℝ) ∘ Subtype.val) ∘ Prod.fst) := rfl
  have hdiff_neg : DifferentiableAt ℝ (Neg.neg : ℝ → ℝ) q.1.1 :=
    differentiableAt_neg_iff.mpr differentiableAt_id
  have hderiv_neg : deriv (Neg.neg : ℝ → ℝ) q.1.1 = -1 := by simp
  have hfst : mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (((Neg.neg : ℝ → ℝ) ∘ Subtype.val) ∘ Prod.fst) q v =
      mvfderiv 𝓘(ℝ, ℝ) ((Neg.neg : ℝ → ℝ) ∘ Subtype.val) q.1 (tangentSpaceProdEquiv q v).1 := by
    rw [TauCeti.mvfderiv_comp_fst_apply, tangentSpaceProdEquiv_apply]
  rw [flatDeSitterMetric_apply, deSitterTimeVelocity_def, tangentSpaceProdEquiv_grwUnitTimeField,
    fromTangentSpace_openRealUnitField, hcomp, hfst, mvfderiv_openReal_eq_mul_timeDeriv,
    timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) hdiff_neg, hderiv_neg]
  simp only [inner_zero_left, mul_zero, add_zero]
  ring

/-- Non-vanishing Hessian formula `Hess_g(-t) = g + η ⊗ η` on `flatDeSitterMetric 3 1`. -/
theorem hessian_deSitterNegTimePotential
    (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q) :
    (flatDeSitterMetric 3 1).hessian deSitterNegTimePotential q u v =
      flatDeSitterMetric 3 1 q u v + deSitterTimeForm q u * deSitterTimeForm q v := by
  rw [ContMDiffNondegenerateMetric.hessian_apply, lorentzGrad_deSitterNegTimePotential,
    apply_leviCivitaConnection_deSitterTimeVelocity, flatDeSitterMetric_apply,
    deSitterTimeForm_eq_neg_timeCoord q u, deSitterTimeForm_eq_neg_timeCoord q v]
  ring

/-- **Metric Lie derivative along `ρ = ∂_t` on `flatDeSitterMetric 3 1`**:
`(𝓛_ρ g)_q(u, v) = 2 (g_q(u, v) + η_q(u) η_q(v))`. -/
theorem lieDerivMetric_deSitterTimeVelocity
    (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q) :
    (flatDeSitterMetric 3 1).lieDerivMetric
        (flatDeSitterMetric 3 1).leviCivitaConnection deSitterTimeVelocity q u v =
      2 * (flatDeSitterMetric 3 1 q u v + deSitterTimeForm q u * deSitterTimeForm q v) := by
  rw [ContMDiffNondegenerateMetric.lieDerivMetric_apply,
    (flatDeSitterMetric 3 1).apply_comm q u,
    apply_leviCivitaConnection_deSitterTimeVelocity,
    apply_leviCivitaConnection_deSitterTimeVelocity,
    real_inner_comm (tangentSpaceProdEquiv q u).2 (tangentSpaceProdEquiv q v).2,
    flatDeSitterMetric_apply, deSitterTimeForm_eq_neg_timeCoord q u,
    deSitterTimeForm_eq_neg_timeCoord q v]
  ring

/-- Timelike evaluation `(𝓛_ρ g)_q(∂_t, ∂_t) = 0`. -/
theorem lieDerivMetric_deSitterTimeVelocity_time_time
    (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    (flatDeSitterMetric 3 1).lieDerivMetric
        (flatDeSitterMetric 3 1).leviCivitaConnection deSitterTimeVelocity q
        (deSitterTimeVelocity q) (deSitterTimeVelocity q) = 0 := by
  rw [lieDerivMetric_deSitterTimeVelocity, flatDeSitterMetric_three_one_time_time,
    deSitterTimeForm_time]
  ring

/-- Spatial diagonal evaluation `(𝓛_ρ g)_q(∂_{w_i}, ∂_{w_i}) = 2 e^{2 w_4}`. -/
theorem lieDerivMetric_deSitterTimeVelocity_spatial_spatial
    (q : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (flatDeSitterMetric 3 1).lieDerivMetric
        (flatDeSitterMetric 3 1).leviCivitaConnection deSitterTimeVelocity q
        (deSitterSpatialFrame q i) (deSitterSpatialFrame q i) =
      2 * Real.exp (2 * q.1.1) := by
  rw [lieDerivMetric_deSitterTimeVelocity, flatDeSitterMetric_three_one_spatial_spatial,
    deSitterTimeForm_spatial]
  simp

/-- **Exact classification of `η`-Ricci soliton parameters on four-dimensional flat-sliced
de Sitter spacetime**: `(flatDeSitterMetric 3 1, ρ, η, β₁, β₂)` is an `η`-Ricci soliton if and
only if `β₁ = -1` and `β₂ = -4`. -/
theorem isEtaRicciSoliton_flatDeSitterMetric_three_one_iff (β₁ β₂ : ℝ) :
    (flatDeSitterMetric 3 1).IsEtaRicciSoliton deSitterTimeVelocity deSitterTimeForm β₁ β₂ ↔
      β₁ = -1 ∧ β₂ = -4 := by
  rw [(flatDeSitterMetric 3 1).isEtaRicciSoliton_iff]
  refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun ⟨hβ₁, hβ₂⟩ ↦ ⟨?_, fun q u v ↦ ?_⟩⟩
  · let q0 : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) := (⟨0, trivial⟩, 0)
    have ht := heq q0 (deSitterTimeVelocity q0) (deSitterTimeVelocity q0)
    have hs := heq q0 (deSitterSpatialFrame q0 0) (deSitterSpatialFrame q0 0)
    rw [lieDerivMetric_deSitterTimeVelocity_time_time, flatDeSitterMetric_three_one_time_time,
      deSitterTimeForm_time, ricciTensor_flatDeSitterMetric_three_one_time_time] at ht
    rw [lieDerivMetric_deSitterTimeVelocity_spatial_spatial,
      flatDeSitterMetric_three_one_spatial_spatial, deSitterTimeForm_spatial,
      ricciTensor_flatDeSitterMetric_three_one_spatial_spatial] at hs
    simp only [q0, mul_zero, Real.exp_zero, ↓reduceIte] at hs
    refine ⟨by linarith, by linarith⟩
  · rw [deSitterTimeVelocity_def]
    exact contMDiff_grwUnitTimeField (⊤ : Opens ℝ)
  · rw [hβ₁, hβ₂, lieDerivMetric_deSitterTimeVelocity,
      ricciTensor_flatDeSitterMetric_three_one_apply]
    ring

/-- **Exact classification of gradient `η`-Ricci soliton parameters for `ψ(t, y) = -t` on
`flatDeSitterMetric 3 1`**: `(flatDeSitterMetric 3 1, ψ, η, β₁, β₂)` is a gradient `η`-Ricci
soliton if and only if `β₁ = -1` and `β₂ = -4`. -/
theorem isGradientEtaRicciSoliton_flatDeSitterMetric_three_one_neg_time_iff (β₁ β₂ : ℝ) :
    (flatDeSitterMetric 3 1).IsGradientEtaRicciSoliton deSitterNegTimePotential deSitterTimeForm
      β₁ β₂ ↔ β₁ = -1 ∧ β₂ = -4 := by
  rw [(flatDeSitterMetric 3 1).isGradientEtaRicciSoliton_iff_isEtaRicciSoliton_lorentzGrad
    contMDiff_deSitterNegTimePotential, lorentzGrad_deSitterNegTimePotential]
  exact isEtaRicciSoliton_flatDeSitterMetric_three_one_iff β₁ β₂

/-- **Existence of a proper shrinking `η`-Ricci soliton on four-dimensional flat-sliced de Sitter
spacetime**: `(flatDeSitterMetric 3 1, ρ, η, -1, -4)` is a proper (`β₁ = -1 ≠ 0`), shrinking
(`β₂ = -4 < 0`) `η`-Ricci soliton. -/
theorem exists_proper_etaRicciSoliton_flatDeSitterMetric_three_one :
    ∃ β₁ β₂ : ℝ,
      (flatDeSitterMetric 3 1).IsEtaRicciSoliton deSitterTimeVelocity deSitterTimeForm β₁ β₂ ∧
      IsProperEtaRicciSoliton β₁ ∧
      IsShrinkingSoliton β₂ :=
  ⟨-1, -4, (isEtaRicciSoliton_flatDeSitterMetric_three_one_iff (-1) (-4)).2 ⟨rfl, rfl⟩,
    by norm_num [isProperEtaRicciSoliton_iff],
    by norm_num [isShrinkingSoliton_iff]⟩

/-- **Sign-convention counterexample for `(β₁, β₂) = (-1, 2)`**: under the standard Levi-Civita
curvature sign convention used in the `η`-Ricci soliton equation, `(β₁, β₂) = (-1, 2)` does not
satisfy the `η`-Ricci soliton equation on four-dimensional flat-sliced de Sitter spacetime. -/
theorem not_isEtaRicciSoliton_flatDeSitterMetric_three_one_printed :
    ¬ (flatDeSitterMetric 3 1).IsEtaRicciSoliton deSitterTimeVelocity deSitterTimeForm (-1) 2 := by
  rw [isEtaRicciSoliton_flatDeSitterMetric_three_one_iff]
  norm_num

/-- **Regime counterexample on `flatDeSitterMetric 3 1`**: no `η`-Ricci soliton along
`deSitterTimeVelocity` with `η = deSitterTimeForm` is expanding (`β₂ > 0`). -/
theorem not_isExpandingSoliton_of_isEtaRicciSoliton_flatDeSitter {β₁ β₂ : ℝ}
    (hsol : (flatDeSitterMetric 3 1).IsEtaRicciSoliton deSitterTimeVelocity deSitterTimeForm
      β₁ β₂) :
    ¬ IsExpandingSoliton β₂ := by
  obtain ⟨_, rfl⟩ := (isEtaRicciSoliton_flatDeSitterMetric_three_one_iff β₁ β₂).mp hsol
  rw [isExpandingSoliton_iff]
  norm_num

/-- Four-dimensional flat-sliced de Sitter spacetime with `deSitterTimeVelocity`, `p = -3`, and
`σ = 3 > 0` is a smooth perfect fluid spacetime obeying Starobinsky `f(R) = R + α R²` gravity for
every coupling `α : ℝ` (including genuinely higher-order `α ≠ 0` with `f''(12) = 2 α ≠ 0`). -/
theorem obeysFRGravity_flatDeSitterMetric_three_one_starobinsky (α : ℝ) :
    let p : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ -3
    let σ : ↥(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 3
    IsPerfectFluidSpacetime (flatDeSitterMetric 3 1) deSitterTimeVelocity p σ ∧
    ObeysFRGravity (flatDeSitterMetric 3 1) (starobinskyFR α) 1
      (perfectFluidStressEnergy (flatDeSitterMetric 3 1) deSitterTimeVelocity p σ) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [isPerfectFluidSpacetime_iff]
    refine ⟨isLorentzianMetric_flatDeSitterMetric_three_one, ?_,
      flatDeSitterMetric_three_one_time_time, contMDiff_const, contMDiff_const⟩
    rw [deSitterTimeVelocity_def]
    exact contMDiff_grwUnitTimeField (⊤ : Opens ℝ)
  · rw [obeysFRGravity_starobinskyFR_iff_obeysEinsteinFieldEquation_of_einstein
      (flatDeSitterMetric 3 1) α 1 12 scalarCurvature_flatDeSitterMetric_three_one
      (fun q u v ↦ by
        rw [ricciTensor_flatDeSitterMetric_three_one_apply]
        ring)]
    rw [obeysEinsteinFieldEquation_iff]
    refine ⟨one_ne_zero, fun q u v ↦ ?_⟩
    rw [ricciTensor_flatDeSitterMetric_three_one_apply,
      scalarCurvature_flatDeSitterMetric_three_one, perfectFluidStressEnergy_apply]
    ring

end DeSitterEtaRicciSoliton

end Papers.arxiv_2202_03254
