module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mozhgan Pourmoradnasseri, Kaveh Khoshkhah,
   Amnir Hadachi, "Real-Time Calibration of Disaggregated Traffic Demand", arXiv:2210.17315,
   https://arxiv.org/abs/2210.17315. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2210_17315.Calibration
public import Papers.arxiv_2210_17315.ErrorMetrics
public import Papers.arxiv_2210_17315.NetworkAssignment
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Clamped Travel-Time Fixed-Point Formulation, Steffensen Acceleration, and Grid Equilibrium

This module formalizes the supply--demand fixed-point formulation on link travel times, coordinate
box clamping onto $[\nu, d \cdot \nu]$, Aitken's $\Delta^2$ process and Steffensen's accelerated
fixed-point iteration, and the end-to-end Brouwer equilibrium synthesis on the $4 \times 4$
synthetic grid road network from Mozhgan Pourmoradnasseri, Kaveh Khoshkhah, and Amnir Hadachi,
*Real-Time Calibration of Disaggregated Traffic Demand* (`arXiv:2210.17315v1`), in Lean with
standard axioms:

1. **Concrete network demand operator and end-to-end pipeline synthesis**:
   the upper-level demand operator `networkDemandOperator` mapping link travel times
   $\tau \in \mathbb{R}^{|\mathcal{L}|}$ to the calibrated origin-destination (OD) demand vector
   $\mathcal{G}(\tau) = \mathbf{X}^*$ built from `networkAssignmentMatrix`, `initialOdDemand`, and
   `calibratedOdDemand`, proving box feasibility, unique optimality for `lam ≠ 0`, route-to-sensor
   expected traffic count consistency, uniform positivity of `expectedSensorHits` across
   $[\nu, d \cdot \nu]$, and continuity on $[\nu, d \cdot \nu]$.
2. **Coordinatewise box clamping, Brouwer fixed-point existence, and Banach uniqueness**:
   `boxClamp` and `clampedFixedPointMap` restricting iterates to $[\nu, d \cdot \nu]$, range
   invariance, identity on $[\nu, d \cdot \nu]$, fixed-point equivalence for box-invariant maps,
   non-expansiveness (`1`-Lipschitz) in both the supremum norm and the Euclidean $\ell_2$ norm,
   Brouwer fixed-point existence (`exists_isFixedPt_clampedFixedPointMap` and
   `exists_supply_demand_clamped_equilibrium`) via
   `TauCeti.brouwerFixedPoint_compactConvex_continuousOn`, and Banach contraction uniqueness and
   Picard convergence when contracting on $[\nu, d \cdot \nu]$.
3. **Aitken's $\Delta^2$ acceleration, Steffensen's divided-difference method, and loop tracking**:
   scalar `aitkenStep`, `steffensenScalarStep`, and `dividedDiff`, proving fixed-point preservation,
   the derivative-free divided-difference representation, exact one-step convergence on non-unit
   slope affine maps, local $O((x_0 - x^*)^2)$ quadratic convergence for $C^2$ maps at any fixed
   point with $f'(x^*) \neq 1$, and the vectorized clamped Steffensen algorithm
   (`steffensenClampedUpdate`, `SteffensenState`, `steffensenLoopBody`, `steffensenRun`,
   `steffensenAlgorithm`) with box feasibility, monotonic `minErr` tracking, exact attainment of
   minimum `fixedPointError` at `tauBest`, and exact fixed-point stability.
4. **Joint intended-domain equilibrium on the $4 \times 4$ synthetic grid network**:
   canonical Manhattan shortest-path directed walks `manhattanGridWalk` across all $16$ junctions,
   $48$ sensor-equipped directed links, and $240$ distinct ordered OD pairs of `smallGridDigraph`,
   coupled with the continuous positive Bureau of Public Roads (BPR) congestion supply operator
   `smallGridBprSupply`, culminating in `exists_smallGrid_end_to_end_equilibrium`.

## Main declarations

- `networkDemandOperator`, `sum_expectedRouteTrips_networkDemandOperator_eq`,
  `expectedSensorHits_networkAssignmentMatrix_pos_on_Icc`, `continuousOn_networkDemandOperator`:
  concrete network demand operator $\mathcal{G}(\tau)$, route-to-sensor count synthesis, uniform
  sensor-hit positivity, and continuity on $[\nu, d \cdot \nu]$.
- `boxClamp`, `clampedFixedPointMap`, `lipschitzWith_boxClamp`, `norm_toLp_boxClamp_sub_le`,
  `exists_isFixedPt_clampedFixedPointMap`, `exists_supply_demand_clamped_equilibrium`,
  `existsUnique_isFixedPt_clampedFixedPointMap_of_lipschitzOnWith`: box clamping, $\ell_\infty$ and
  $\ell_2$ non-expansiveness, Brouwer existence, and Banach contraction uniqueness.
- `aitkenStep`, `steffensenScalarStep`, `dividedDiff`, `steffensenScalarStep_affine`,
  `exists_steffensenScalarStep_quad_conv_of_contDiffAt`, `exists_steffensenScalarStep_quad_conv`:
  scalar Aitken--Steffensen divided differences, affine exactness, and $C^2$ quadratic convergence.
- `steffensenClampedUpdate`, `SteffensenState`, `steffensenLoopBody`, `steffensenRun`,
  `steffensenAlgorithm`, `exists_lt_steffensenRun_best`, `steffensenAlgorithm_of_isFixedPt`:
  vectorized clamped Steffensen iteration, best-error loop invariants, and fixed-point stability.
- `SmallGridOdPair`, `manhattanGridWalk`, `smallGridBprSupply`,
  `exists_smallGrid_end_to_end_equilibrium`: Manhattan grid routing, continuous BPR supply, and
  unconditional $4 \times 4$ synthetic grid equilibrium.

## Source correspondence

- `main.tex`, Section 4 (,
  , lines 357--386): $\mathcal{G}$ (`networkDemandOperator`), box
  $[\nu, d \cdot \nu]$, and $\bar{\mathcal{F}}$ (`boxClamp`, `clampedFixedPointMap`,
  `exists_supply_demand_clamped_equilibrium`).
- `main.tex`, Section 4, Algorithm 1 (,
  lines 387--411): Aitken/Steffensen acceleration (`aitkenStep`, `steffensenScalarStep`,
  `dividedDiff`, `exists_steffensenScalarStep_quad_conv`) and clamped loop (`steffensenAlgorithm`).
- `main.tex`, Section 6.1 (,
  , lines 440--462): $4 \times 4$ synthetic grid (`manhattanGridWalk`,
  `smallGridBprSupply`, `exists_smallGrid_end_to_end_equilibrium`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Matrix ContDiff Topology

namespace Papers.arxiv_2210_17315

/-! ### 1. Concrete Network Demand Operator and End-to-End Pipeline Synthesis -/

section NetworkDemandSynthesis

section DemandOperatorApi

variable {V W Q : Type*} [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype Q]

/-- Concrete upper-level network demand operator $\mathcal{G} : \mathbb{R}^{|\mathcal{L}|} \to
\mathbb{R}^{|W|}$ mapping link travel times `τ` to the box-constrained calibrated OD demand vector
`calibratedOdDemand lam l u A cObs (initialOdDemand cObs η A)` associated with
`A = networkAssignmentMatrix D endpoints sensorLink routes γ Δ τ`. -/
noncomputable def networkDemandOperator (D : Digraph V) (endpoints : W → V × V)
    (sensorLink : Q → LinkArc D)
    (routes : ∀ m : W, Finset (TauCeti.ArrowWalk D.AdjHom (endpoints m).1 (endpoints m).2))
    (γ Δ lam : ℝ) (l u : W → ℝ) (cObs : Q → ℝ) (η : W → ℝ) (τ : LinkArc D → ℝ) : W → ℝ :=
  let A := networkAssignmentMatrix D endpoints sensorLink routes γ Δ τ
  calibratedOdDemand lam l u A cObs (initialOdDemand cObs η A)
/-- Definitional unfolding of `networkDemandOperator`. -/
lemma networkDemandOperator_def (D : Digraph V) (endpoints : W → V × V)
    (sensorLink : Q → LinkArc D)
    (routes : ∀ m : W, Finset (TauCeti.ArrowWalk D.AdjHom (endpoints m).1 (endpoints m).2))
    (γ Δ lam : ℝ) (l u : W → ℝ) (cObs : Q → ℝ) (η : W → ℝ) (τ : LinkArc D → ℝ) :
    networkDemandOperator D endpoints sensorLink routes γ Δ lam l u cObs η τ =
      calibratedOdDemand lam l u
        (networkAssignmentMatrix D endpoints sensorLink routes γ Δ τ) cObs
        (initialOdDemand cObs η
          (networkAssignmentMatrix D endpoints sensorLink routes γ Δ τ)) := rfl
/-- Whenever `l ≤ u`, `networkDemandOperator` produces an OD demand vector inside `Set.Icc l u`. -/
theorem networkDemandOperator_mem_Icc (D : Digraph V) (endpoints : W → V × V)
    (sensorLink : Q → LinkArc D)
    (routes : ∀ m : W, Finset (TauCeti.ArrowWalk D.AdjHom (endpoints m).1 (endpoints m).2))
    (γ Δ lam : ℝ) {l u : W → ℝ} (hlu : l ≤ u) (cObs : Q → ℝ) (η : W → ℝ)
    (τ : LinkArc D → ℝ) :
    networkDemandOperator D endpoints sensorLink routes γ Δ lam l u cObs η τ ∈ Set.Icc l u := by
  rw [networkDemandOperator_def]; exact calibratedOdDemand_mem_Icc lam hlu _ cObs _
/-- Explicit coordinatewise lower and upper bounds on `networkDemandOperator` when `l ≤ u`. -/
theorem networkDemandOperator_bounds (D : Digraph V) (endpoints : W → V × V)
    (sensorLink : Q → LinkArc D)
    (routes : ∀ m : W, Finset (TauCeti.ArrowWalk D.AdjHom (endpoints m).1 (endpoints m).2))
    (γ Δ lam : ℝ) {l u : W → ℝ} (hlu : l ≤ u) (cObs : Q → ℝ) (η : W → ℝ)
    (τ : LinkArc D → ℝ) :
    l ≤ networkDemandOperator D endpoints sensorLink routes γ Δ lam l u cObs η τ ∧
      networkDemandOperator D endpoints sensorLink routes γ Δ lam l u cObs η τ ≤ u :=
  networkDemandOperator_mem_Icc D endpoints sensorLink routes γ Δ lam hlu cObs η τ
/-- Whenever the lower demand bound satisfies `0 ≤ l`, `networkDemandOperator` is non-negative. -/
theorem networkDemandOperator_nonneg (D : Digraph V) (endpoints : W → V × V)
    (sensorLink : Q → LinkArc D)
    (routes : ∀ m : W, Finset (TauCeti.ArrowWalk D.AdjHom (endpoints m).1 (endpoints m).2))
    (γ Δ lam : ℝ) {l u : W → ℝ} (hl : 0 ≤ l) (cObs : Q → ℝ) (η : W → ℝ)
    (τ : LinkArc D → ℝ) :
    0 ≤ networkDemandOperator D endpoints sensorLink routes γ Δ lam l u cObs η τ := by
  rw [networkDemandOperator_def]; exact calibratedOdDemand_nonneg lam hl _ cObs _
/-- When `l ≤ u`, `networkDemandOperator` minimizes `thirdOptObjective` over `Set.Icc l u` for the
assignment matrix and scaled seed OD prior induced by `τ`. -/
theorem networkDemandOperator_isMinOn (D : Digraph V) (endpoints : W → V × V)
    (sensorLink : Q → LinkArc D)
    (routes : ∀ m : W, Finset (TauCeti.ArrowWalk D.AdjHom (endpoints m).1 (endpoints m).2))
    (γ Δ lam : ℝ) {l u : W → ℝ} (hlu : l ≤ u) (cObs : Q → ℝ) (η : W → ℝ)
    (τ : LinkArc D → ℝ) :
    let A := networkAssignmentMatrix D endpoints sensorLink routes γ Δ τ
    IsMinOn (thirdOptObjective lam A cObs (initialOdDemand cObs η A)) (Set.Icc l u)
      (networkDemandOperator D endpoints sensorLink routes γ Δ lam l u cObs η τ) := by
  dsimp only; rw [networkDemandOperator_def]; exact calibratedOdDemand_spec lam hlu _ cObs _
/-- Exact characterization of `networkDemandOperator` as the unique box-constrained minimizer of
`thirdOptObjective` when `lam ≠ 0` and `l ≤ u`. -/
theorem isMinOn_thirdOptObjective_iff_eq_networkDemandOperator (D : Digraph V)
    (endpoints : W → V × V) (sensorLink : Q → LinkArc D)
    (routes : ∀ m : W, Finset (TauCeti.ArrowWalk D.AdjHom (endpoints m).1 (endpoints m).2))
    (γ Δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) {l u : W → ℝ} (hlu : l ≤ u) (cObs : Q → ℝ)
    (η : W → ℝ) (τ : LinkArc D → ℝ) (X : W → ℝ) :
    let A := networkAssignmentMatrix D endpoints sensorLink routes γ Δ τ
    (X ∈ Set.Icc l u ∧ IsMinOn (thirdOptObjective lam A cObs (initialOdDemand cObs η A))
      (Set.Icc l u) X) ↔
      X = networkDemandOperator D endpoints sensorLink routes γ Δ lam l u cObs η τ := by
  dsimp only
  refine ⟨fun ⟨hX, hmin⟩ ↦ ?_, fun h ↦ h ▸
    ⟨networkDemandOperator_mem_Icc D endpoints sensorLink routes γ Δ lam hlu cObs η τ,
      networkDemandOperator_isMinOn D endpoints sensorLink routes γ Δ lam hlu cObs η τ⟩⟩
  rw [networkDemandOperator_def]; exact eq_calibratedOdDemand_of_isMinOn hlam hX hmin

/-- Route-level demand conservation: on any OD pair `m` with a nonempty route set `routes m`,
summing `expectedRouteTrips` over `p ∈ routes m` under `logitRouteProb` recovers
`networkDemandOperator ... τ m`. -/
theorem sum_expectedRouteTrips_networkDemandOperator_route_eq (D : Digraph V)
    (endpoints : W → V × V) (sensorLink : Q → LinkArc D)
    (routes : ∀ m : W, Finset (TauCeti.ArrowWalk D.AdjHom (endpoints m).1 (endpoints m).2))
    (γ Δ lam : ℝ) (l u : W → ℝ) (cObs : Q → ℝ) (η : W → ℝ) (τ : LinkArc D → ℝ)
    {m : W} (hm : (routes m).Nonempty) :
    ∑ p ∈ routes m,
      expectedRouteTrips
        (networkDemandOperator D endpoints sensorLink routes γ Δ lam l u cObs η τ m)
        (logitRouteProb (routes m) γ (routeTravelTime D τ) p) =
      networkDemandOperator D endpoints sensorLink routes γ Δ lam l u cObs η τ m :=
  sum_expectedRouteTrips_eq (routes m) _ _ (sum_logitRouteProb_eq_one hm γ (routeTravelTime D τ))

/-- End-to-end route-to-sensor count synthesis: summing expected route trips weighted by uniform
departure sensor crossing probabilities across all OD pairs `m : W` and routes `p ∈ routes m`
reproduces `(networkAssignmentMatrix ... τ *ᵥ networkDemandOperator ... τ) k`. -/
theorem sum_expectedRouteTrips_networkDemandOperator_eq (D : Digraph V) (endpoints : W → V × V)
    (sensorLink : Q → LinkArc D)
    (routes : ∀ m : W, Finset (TauCeti.ArrowWalk D.AdjHom (endpoints m).1 (endpoints m).2))
    (γ Δ lam : ℝ) (l u : W → ℝ) (cObs : Q → ℝ) (η : W → ℝ) (τ : LinkArc D → ℝ) (k : Q) :
    (∑ m : W, ∑ p ∈ routes m,
      expectedRouteTrips
        (networkDemandOperator D endpoints sensorLink routes γ Δ lam l u cObs η τ m)
        (logitRouteProb (routes m) γ (routeTravelTime D τ) p) *
        sensorCrossingProb Δ (sensorArrivalTime D τ p (sensorLink k))) =
      (networkAssignmentMatrix D endpoints sensorLink routes γ Δ τ *ᵥ
        networkDemandOperator D endpoints sensorLink routes γ Δ lam l u cObs η τ) k := by
  let RouteSigma := Σ m : W, TauCeti.ArrowWalk D.AdjHom (endpoints m).1 (endpoints m).2
  let RSigma : W → Finset RouteSigma := fun m ↦ (routes m).map ⟨Sigma.mk m, sigma_mk_injective⟩
  let PSensor : W → RouteSigma → Q → ℝ := fun _ r q ↦
    sensorCrossingProb Δ (sensorArrivalTime D τ r.2 (sensorLink q))
  let PRoute : W → RouteSigma → ℝ := fun _ r ↦
    logitRouteProb (routes r.1) γ (routeTravelTime D τ) r.2
  have hA : ∀ m : W, networkAssignmentMatrix D endpoints sensorLink routes γ Δ τ k m =
      ∑ r ∈ RSigma m, PSensor m r k * PRoute m r := fun m ↦ by
    rw [networkAssignmentMatrix_apply, assignmentEntry_def, Finset.sum_map]; rfl
  rw [← sum_expectedRouteTrips_mul_sensorProb_eq RSigma PSensor PRoute
    (networkAssignmentMatrix D endpoints sensorLink routes γ Δ τ)
    (networkDemandOperator D endpoints sensorLink routes γ Δ lam l u cObs η τ) k hA]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Finset.sum_map]; rfl

/-- **Continuity of the upper-level network demand operator**: when `0 < Δ`, `lam ≠ 0`, `l ≤ u`,
`∀ e, 0 ≤ ν e`, and `expectedSensorHits` never vanishes on `Set.Icc ν (d • ν)`, the composite
demand operator `networkDemandOperator` is continuous on `Set.Icc ν (d • ν)`. -/
theorem continuousOn_networkDemandOperator (D : Digraph V) (endpoints : W → V × V)
    (sensorLink : Q → LinkArc D)
    (routes : ∀ m : W, Finset (TauCeti.ArrowWalk D.AdjHom (endpoints m).1 (endpoints m).2))
    (γ : ℝ) {Δ lam d : ℝ} (hΔ : 0 < Δ) (hlam : lam ≠ 0) {l u : W → ℝ} (hlu : l ≤ u)
    (cObs : Q → ℝ) (η : W → ℝ) {ν : LinkArc D → ℝ} (hν : ∀ e, 0 ≤ ν e)
    (hs : ∀ τ ∈ Set.Icc ν (d • ν),
      expectedSensorHits η (networkAssignmentMatrix D endpoints sensorLink routes γ Δ τ) ≠ 0) :
    ContinuousOn (networkDemandOperator D endpoints sensorLink routes γ Δ lam l u cObs η)
      (Set.Icc ν (d • ν)) := by
  have hA_cont : ContinuousOn (networkAssignmentMatrix D endpoints sensorLink routes γ Δ)
      (Set.Icc ν (d • ν)) :=
    (continuousOn_networkAssignmentMatrix D endpoints sensorLink routes γ hΔ).mono
      fun τ hτ e ↦ (hν e).trans (hτ.1 e)
  have hcal_cont : Continuous (fun p : Matrix Q W ℝ × (W → ℝ) ↦
      calibratedOdDemand lam l u p.1 cObs p.2) :=
    continuous_calibratedOdDemand hlam hlu
  let pairMap : Matrix Q W ℝ → Matrix Q W ℝ × (W → ℝ) := fun A ↦ (A, initialOdDemand cObs η A)
  have heq : networkDemandOperator D endpoints sensorLink routes γ Δ lam l u cObs η =
      (fun p : Matrix Q W ℝ × (W → ℝ) ↦ calibratedOdDemand lam l u p.1 cObs p.2) ∘
        pairMap ∘ networkAssignmentMatrix D endpoints sensorLink routes γ Δ :=
    funext fun τ ↦ networkDemandOperator_def D endpoints sensorLink routes γ Δ lam l u cObs η τ
  rw [heq]
  intro τ hτ
  have hpair_contAt : ContinuousAt pairMap
      (networkAssignmentMatrix D endpoints sensorLink routes γ Δ τ) :=
    continuousAt_id.prodMk (continuousAt_initialOdDemand cObs (hs τ hτ))
  exact hcal_cont.continuousAt.comp_continuousWithinAt
    (hpair_contAt.comp_continuousWithinAt (hA_cont τ hτ))

end DemandOperatorApi

/-- Sufficient network condition guaranteeing uniform strict positivity of `expectedSensorHits`
over `Set.Icc ν (d • ν)`: if all free-flow travel times `ν` and NOD weights `η` are non-negative,
`0 < Δ`, and at least one positively weighted OD pair `m₀` has a route `p₀ ∈ routes m₀` traversing
some sensor link `sensorLink k₀` with congested travel time `routeTravelTime D (d • ν) p₀ < Δ`,
then `0 < expectedSensorHits η (networkAssignmentMatrix ... τ)` for all `τ ∈ Set.Icc ν (d • ν)`. -/
theorem expectedSensorHits_networkAssignmentMatrix_pos_on_Icc {V W Q : Type*} [DecidableEq V]
    [Fintype W] [Fintype Q] (D : Digraph V) (endpoints : W → V × V)
    (sensorLink : Q → LinkArc D)
    (routes : ∀ m : W, Finset (TauCeti.ArrowWalk D.AdjHom (endpoints m).1 (endpoints m).2))
    (γ : ℝ) {Δ d : ℝ} {ν : LinkArc D → ℝ} {η : W → ℝ}
    (hν : ∀ e, 0 ≤ ν e) (hΔ : 0 < Δ) (hη : ∀ m, 0 ≤ η m)
    (hwit : ∃ (m₀ : W) (k₀ : Q), ∃ p₀ ∈ routes m₀,
      0 < η m₀ ∧ sensorLink k₀ ∈ walkLinks D p₀ ∧ routeTravelTime D (d • ν) p₀ < Δ) :
    ∀ τ ∈ Set.Icc ν (d • ν),
      0 < expectedSensorHits η (networkAssignmentMatrix D endpoints sensorLink routes γ Δ τ) := by
  obtain ⟨m₀, k₀, p₀, hp₀, hη₀, hk₀, htime⟩ := hwit
  intro τ hτ
  have hτ_nonneg : ∀ e, 0 ≤ τ e := fun e ↦ (hν e).trans (hτ.1 e)
  have hroute_lt : routeTravelTime D τ p₀ < Δ := (routeTravelTime_mono D hτ.2 p₀).trans_lt htime
  have harr_lt : sensorArrivalTime D τ p₀ (sensorLink k₀) < ENNReal.ofReal Δ :=
    (sensorArrivalTime_le_ofReal_routeTravelTime hτ_nonneg hk₀).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hΔ).mpr hroute_lt)
  refine expectedSensorHits_pos hη
    (fun k m ↦ networkAssignmentMatrix_nonneg D endpoints sensorLink routes γ Δ τ k m)
    ⟨m₀, k₀, hη₀, ?_⟩
  rw [networkAssignmentMatrix_apply, assignmentEntry_pos_iff]
  exact ⟨p₀, hp₀, harr_lt⟩

end NetworkDemandSynthesis

/-! ### 2. Box Clamping, Clamped Fixed-Point Operator, Brouwer Existence, and Banach Uniqueness -/

section BoxClampingAndEquilibrium

/-- Coordinatewise travel-time box clamping onto $[\nu, d \cdot \nu]$, mapping each coordinate
$\tau_e$ to $\max\{\min\{\tau_e, d \cdot \nu_e\}, \nu_e\}$. -/
def boxClamp {L : Type*} (ν : L → ℝ) (d : ℝ) (τ : L → ℝ) : L → ℝ :=
  fun e ↦ max (min (τ e) (d * ν e)) (ν e)
/-- Definitional unfolding of `boxClamp`. -/
lemma boxClamp_def {L : Type*} (ν : L → ℝ) (d : ℝ) (τ : L → ℝ) :
    boxClamp ν d τ = fun e ↦ max (min (τ e) (d * ν e)) (ν e) := rfl
/-- Coordinatewise evaluation of `boxClamp`. -/
@[simp, grind =] theorem boxClamp_apply {L : Type*} (ν : L → ℝ) (d : ℝ) (τ : L → ℝ) (e : L) :
    boxClamp ν d τ e = max (min (τ e) (d * ν e)) (ν e) := rfl

/-- Clamped fixed-point operator $\bar{\mathcal{F}}(\tau) =
\max\{\min\{\mathcal{F}(\tau), d \cdot \nu\}, \nu\}$ restricting iterates of `F` to the box
$[\nu, d \cdot \nu]$. -/
def clampedFixedPointMap {L : Type*} (F : (L → ℝ) → (L → ℝ)) (ν : L → ℝ) (d : ℝ)
    (τ : L → ℝ) : L → ℝ := boxClamp ν d (F τ)
/-- Definitional unfolding of `clampedFixedPointMap`. -/
lemma clampedFixedPointMap_def {L : Type*} (F : (L → ℝ) → (L → ℝ)) (ν : L → ℝ) (d : ℝ)
    (τ : L → ℝ) : clampedFixedPointMap F ν d τ = boxClamp ν d (F τ) := rfl
/-- Coordinatewise evaluation of `clampedFixedPointMap`. -/
@[simp, grind =] theorem clampedFixedPointMap_apply {L : Type*} (F : (L → ℝ) → (L → ℝ))
    (ν : L → ℝ) (d : ℝ) (τ : L → ℝ) (e : L) :
    clampedFixedPointMap F ν d τ e = max (min (F τ e) (d * ν e)) (ν e) := rfl

private lemma le_smul_of_one_le {L : Type*} {ν : L → ℝ} {d : ℝ} (hν : ∀ e, 0 ≤ ν e)
    (hd : 1 ≤ d) : ν ≤ d • ν := fun e ↦ by
  simpa only [Pi.smul_apply, smul_eq_mul, one_mul] using mul_le_mul_of_nonneg_right hd (hν e)
private lemma nonempty_Icc_smul {L : Type*} {ν : L → ℝ} {d : ℝ} (hν : ∀ e, 0 ≤ ν e)
    (hd : 1 ≤ d) : (Set.Icc ν (d • ν)).Nonempty :=
  Set.nonempty_Icc.mpr (le_smul_of_one_le hν hd)
/-- `boxClamp ν d τ` is always bounded below coordinatewise by `ν`. -/
theorem le_boxClamp {L : Type*} (ν : L → ℝ) (d : ℝ) (τ : L → ℝ) : ν ≤ boxClamp ν d τ :=
  fun e ↦ le_max_right (min (τ e) (d * ν e)) (ν e)
/-- Range invariance of `boxClamp`: when `∀ e, 0 ≤ ν e` and `1 ≤ d`, `boxClamp ν d τ` lies in
`Set.Icc ν (d • ν)` for every `τ : L → ℝ`. -/
theorem boxClamp_mem_Icc {L : Type*} {ν : L → ℝ} {d : ℝ} (hν : ∀ e, 0 ≤ ν e) (hd : 1 ≤ d)
    (τ : L → ℝ) : boxClamp ν d τ ∈ Set.Icc ν (d • ν) :=
  ⟨le_boxClamp ν d τ, fun e ↦ max_le (min_le_right (τ e) (d * ν e)) (le_smul_of_one_le hν hd e)⟩
/-- Range invariance of `clampedFixedPointMap`: when `∀ e, 0 ≤ ν e` and `1 ≤ d`,
`clampedFixedPointMap F ν d τ ∈ Set.Icc ν (d • ν)` for every `τ : L → ℝ`. -/
theorem clampedFixedPointMap_mem_Icc {L : Type*} (F : (L → ℝ) → (L → ℝ)) {ν : L → ℝ} {d : ℝ}
    (hν : ∀ e, 0 ≤ ν e) (hd : 1 ≤ d) (τ : L → ℝ) :
    clampedFixedPointMap F ν d τ ∈ Set.Icc ν (d • ν) := boxClamp_mem_Icc hν hd (F τ)
/-- `clampedFixedPointMap F ν d` maps `Set.Icc ν (d • ν)` into itself when `0 ≤ ν` and `1 ≤ d`. -/
theorem mapsTo_clampedFixedPointMap {L : Type*} (F : (L → ℝ) → (L → ℝ)) {ν : L → ℝ} {d : ℝ}
    (hν : ∀ e, 0 ≤ ν e) (hd : 1 ≤ d) :
    Set.MapsTo (clampedFixedPointMap F ν d) (Set.Icc ν (d • ν)) (Set.Icc ν (d • ν)) :=
  fun τ _ ↦ clampedFixedPointMap_mem_Icc F hν hd τ
/-- Identity on the travel-time box: if `τ ∈ Set.Icc ν (d • ν)`, then `boxClamp ν d τ = τ`. -/
theorem boxClamp_eq_self_of_mem_Icc {L : Type*} {ν : L → ℝ} {d : ℝ} {τ : L → ℝ}
    (hτ : τ ∈ Set.Icc ν (d • ν)) : boxClamp ν d τ = τ := by
  ext e; have hhi : τ e ≤ d * ν e := hτ.2 e
  rw [boxClamp_apply, min_eq_left hhi, max_eq_left (hτ.1 e)]
/-- Idempotence of `boxClamp` whenever `∀ e, 0 ≤ ν e` and `1 ≤ d`. -/
theorem boxClamp_idem {L : Type*} {ν : L → ℝ} {d : ℝ} (hν : ∀ e, 0 ≤ ν e) (hd : 1 ≤ d)
    (τ : L → ℝ) : boxClamp ν d (boxClamp ν d τ) = boxClamp ν d τ :=
  boxClamp_eq_self_of_mem_Icc (boxClamp_mem_Icc hν hd τ)

/-- Every fixed point of `F` inside `Set.Icc ν (d • ν)` is also a fixed point of
`clampedFixedPointMap F ν d`. -/
theorem isFixedPt_clampedFixedPointMap_of_isFixedPt {L : Type*} {F : (L → ℝ) → (L → ℝ)}
    {ν : L → ℝ} {d : ℝ} {τ : L → ℝ} (hτ : τ ∈ Set.Icc ν (d • ν))
    (hfp : Function.IsFixedPt F τ) : Function.IsFixedPt (clampedFixedPointMap F ν d) τ := by
  change boxClamp ν d (F τ) = τ; rw [hfp.eq, boxClamp_eq_self_of_mem_Icc hτ]
/-- When `∀ e, 0 ≤ ν e` and `1 ≤ d`, every fixed point of `clampedFixedPointMap F ν d` necessarily
lies in `Set.Icc ν (d • ν)`. -/
theorem mem_Icc_of_isFixedPt_clampedFixedPointMap {L : Type*} {F : (L → ℝ) → (L → ℝ)}
    {ν : L → ℝ} {d : ℝ} (hν : ∀ e, 0 ≤ ν e) (hd : 1 ≤ d) {τ : L → ℝ}
    (hfp : Function.IsFixedPt (clampedFixedPointMap F ν d) τ) : τ ∈ Set.Icc ν (d • ν) := by
  rw [← hfp.eq]; exact clampedFixedPointMap_mem_Icc F hν hd τ
/-- Interior/box-image fixed-point recovery: if `τ` is a fixed point of
`clampedFixedPointMap F ν d` and `F τ ∈ Set.Icc ν (d • ν)`, then `τ ∈ Set.Icc ν (d • ν)` and `τ`
is a genuine fixed point of `F`. -/
theorem isFixedPt_of_isFixedPt_clampedFixedPointMap {L : Type*} {F : (L → ℝ) → (L → ℝ)}
    {ν : L → ℝ} {d : ℝ} {τ : L → ℝ}
    (hfp : Function.IsFixedPt (clampedFixedPointMap F ν d) τ)
    (hFτ : F τ ∈ Set.Icc ν (d • ν)) : τ ∈ Set.Icc ν (d • ν) ∧ Function.IsFixedPt F τ := by
  have heq : F τ = τ := (boxClamp_eq_self_of_mem_Icc hFτ).symm.trans hfp.eq
  exact ⟨heq ▸ hFτ, heq⟩
/-- When `F` maps `Set.Icc ν (d • ν)` into itself (`0 ≤ ν`, `1 ≤ d`), fixed points of
`clampedFixedPointMap F ν d` coincide with fixed points of `F` lying in `Set.Icc ν (d • ν)`. -/
theorem isFixedPt_clampedFixedPointMap_iff_of_mapsTo {L : Type*} {F : (L → ℝ) → (L → ℝ)}
    {ν : L → ℝ} {d : ℝ} (hν : ∀ e, 0 ≤ ν e) (hd : 1 ≤ d)
    (hmaps : Set.MapsTo F (Set.Icc ν (d • ν)) (Set.Icc ν (d • ν))) (τ : L → ℝ) :
    Function.IsFixedPt (clampedFixedPointMap F ν d) τ ↔
      τ ∈ Set.Icc ν (d • ν) ∧ Function.IsFixedPt F τ :=
  ⟨fun hfp ↦ isFixedPt_of_isFixedPt_clampedFixedPointMap hfp
      (hmaps (mem_Icc_of_isFixedPt_clampedFixedPointMap hν hd hfp)),
    fun ⟨hmem, hfp⟩ ↦ isFixedPt_clampedFixedPointMap_of_isFixedPt hmem hfp⟩

private lemma abs_max_sub_max_le (u v a : ℝ) : |max u a - max v a| ≤ |u - v| := by
  have h1 : max u a ≤ max v a + |u - v| := max_le
    (by linarith [le_max_left v a, le_abs_self (u - v)])
    (by linarith [le_max_right v a, abs_nonneg (u - v)])
  have h2 : max v a ≤ max u a + |u - v| := max_le
    (by linarith [le_max_left u a, neg_le_abs (u - v)])
    (by linarith [le_max_right u a, abs_nonneg (u - v)])
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma abs_min_sub_min_le (u v b : ℝ) : |min u b - min v b| ≤ |u - v| := by
  have h1 : min u b - |u - v| ≤ min v b := le_min
    (by linarith [min_le_left u b, le_abs_self (u - v)])
    (by linarith [min_le_right u b, abs_nonneg (u - v)])
  have h2 : min v b - |u - v| ≤ min u b := le_min
    (by linarith [min_le_left v b, neg_le_abs (u - v)])
    (by linarith [min_le_right v b, abs_nonneg (u - v)])
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Coordinatewise non-expansiveness of `boxClamp`. -/
theorem abs_boxClamp_sub_le {L : Type*} (ν : L → ℝ) (d : ℝ) (τ₁ τ₂ : L → ℝ) (e : L) :
    |boxClamp ν d τ₁ e - boxClamp ν d τ₂ e| ≤ |τ₁ e - τ₂ e| :=
  (abs_max_sub_max_le _ _ _).trans (abs_min_sub_min_le _ _ _)
/-- Supremum-norm non-expansiveness of `boxClamp` on finite link sets. -/
theorem norm_boxClamp_sub_le {L : Type*} [Fintype L] (ν : L → ℝ) (d : ℝ) (τ₁ τ₂ : L → ℝ) :
    ‖boxClamp ν d τ₁ - boxClamp ν d τ₂‖ ≤ ‖τ₁ - τ₂‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (τ₁ - τ₂))).mpr fun e ↦ ?_
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using
    (abs_boxClamp_sub_le ν d τ₁ τ₂ e).trans (by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (τ₁ - τ₂) e)
/-- `boxClamp ν d` is globally `1`-Lipschitz in the supremum norm on `L → ℝ`. -/
theorem lipschitzWith_boxClamp {L : Type*} [Fintype L] (ν : L → ℝ) (d : ℝ) :
    LipschitzWith 1 (boxClamp ν d) :=
  LipschitzWith.of_dist_le_mul fun τ₁ τ₂ ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using norm_boxClamp_sub_le ν d τ₁ τ₂
/-- Euclidean $\ell_2$-norm non-expansiveness of `boxClamp` on finite link sets. -/
theorem norm_toLp_boxClamp_sub_le {L : Type*} [Fintype L] (ν : L → ℝ) (d : ℝ) (τ₁ τ₂ : L → ℝ) :
    ‖WithLp.toLp 2 (boxClamp ν d τ₁ - boxClamp ν d τ₂)‖ ≤ ‖WithLp.toLp 2 (τ₁ - τ₂)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_sum fun e _ ↦ by
    simpa only [WithLp.ofLp_toLp, Pi.sub_apply, sq_le_sq] using abs_boxClamp_sub_le ν d τ₁ τ₂ e
/-- Global continuity of `boxClamp ν d` in the product topology on `L → ℝ`. -/
theorem continuous_boxClamp {L : Type*} (ν : L → ℝ) (d : ℝ) : Continuous (boxClamp ν d) :=
  continuous_pi fun e ↦ ((continuous_apply e).min continuous_const).max continuous_const
/-- Continuity of `clampedFixedPointMap F ν d` on any set `s` where `F` is continuous. -/
theorem continuousOn_clampedFixedPointMap {L : Type*} {F : (L → ℝ) → (L → ℝ)}
    {s : Set (L → ℝ)} (hF : ContinuousOn F s) (ν : L → ℝ) (d : ℝ) :
    ContinuousOn (clampedFixedPointMap F ν d) s :=
  (continuous_boxClamp ν d).comp_continuousOn hF

private lemma isCompact_Icc_pi {L : Type*} (a b : L → ℝ) : IsCompact (Set.Icc a b) := by
  have heq : Set.Icc a b = Set.univ.pi fun e ↦ Set.Icc (a e) (b e) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- **Brouwer Fixed-Point Existence for Clamped Operators**: on a finite link set `L`, whenever
`∀ e, 0 ≤ ν e`, `1 ≤ d`, and `F` is continuous on `Set.Icc ν (d • ν)`, the clamped fixed-point
operator `clampedFixedPointMap F ν d` admits at least one fixed point `τStar ∈ Set.Icc ν (d • ν)`.
-/
theorem exists_isFixedPt_clampedFixedPointMap {L : Type*} [Finite L]
    {F : (L → ℝ) → (L → ℝ)} {ν : L → ℝ} {d : ℝ} (hν : ∀ e, 0 ≤ ν e) (hd : 1 ≤ d)
    (hF : ContinuousOn F (Set.Icc ν (d • ν))) :
    ∃ τStar ∈ Set.Icc ν (d • ν), Function.IsFixedPt (clampedFixedPointMap F ν d) τStar := by
  let _ : Fintype L := Fintype.ofFinite L
  exact TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (isCompact_Icc_pi ν (d • ν)) (convex_Icc ν (d • ν)) (nonempty_Icc_smul hν hd)
    (continuousOn_clampedFixedPointMap hF ν d) (mapsTo_clampedFixedPointMap F hν hd)

/-- Unclamped Brouwer corollary: if `F` is continuous on `Set.Icc ν (d • ν)` and maps
`Set.Icc ν (d • ν)` into itself (`0 ≤ ν`, `1 ≤ d`), then `F` itself has a fixed point in
`Set.Icc ν (d • ν)`. -/
theorem exists_isFixedPt_of_mapsTo_Icc {L : Type*} [Finite L]
    {F : (L → ℝ) → (L → ℝ)} {ν : L → ℝ} {d : ℝ} (hν : ∀ e, 0 ≤ ν e) (hd : 1 ≤ d)
    (hF : ContinuousOn F (Set.Icc ν (d • ν)))
    (hmaps : Set.MapsTo F (Set.Icc ν (d • ν)) (Set.Icc ν (d • ν))) :
    ∃ τStar ∈ Set.Icc ν (d • ν), Function.IsFixedPt F τStar := by
  obtain ⟨τStar, hmem, hfp⟩ := exists_isFixedPt_clampedFixedPointMap hν hd hF
  exact ⟨τStar, hmem, (isFixedPt_of_isFixedPt_clampedFixedPointMap hfp (hmaps hmem)).2⟩

/-- **End-to-End Supply--Demand Brouwer Equilibrium Theorem**: for any continuous supply operator
`H : (W → ℝ) → (LinkArc D → ℝ)` on `Set.Icc l u`, when `0 < Δ`, `lam ≠ 0`, `l ≤ u`, `0 ≤ ν`,
`1 ≤ d`, and `expectedSensorHits` is non-vanishing on `Set.Icc ν (d • ν)`, the clamped composite
supply--demand map `clampedFixedPointMap (H ∘ networkDemandOperator ...) ν d` admits an
equilibrium link travel-time vector `τStar ∈ Set.Icc ν (d • ν)`. -/
theorem exists_supply_demand_clamped_equilibrium {V W Q : Type*} [Finite V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype Q] (D : Digraph V)
    (endpoints : W → V × V) (sensorLink : Q → LinkArc D)
    (routes : ∀ m : W, Finset (TauCeti.ArrowWalk D.AdjHom (endpoints m).1 (endpoints m).2))
    (γ : ℝ) {Δ lam : ℝ} (hΔ : 0 < Δ) (hlam : lam ≠ 0) {l u : W → ℝ} (hlu : l ≤ u)
    (cObs : Q → ℝ) (η : W → ℝ) {ν : LinkArc D → ℝ} {d : ℝ} (hν : ∀ e, 0 ≤ ν e) (hd : 1 ≤ d)
    (hs : ∀ τ ∈ Set.Icc ν (d • ν),
      expectedSensorHits η (networkAssignmentMatrix D endpoints sensorLink routes γ Δ τ) ≠ 0)
    {H : (W → ℝ) → (LinkArc D → ℝ)} (hH : ContinuousOn H (Set.Icc l u)) :
    ∃ τStar ∈ Set.Icc ν (d • ν),
      Function.IsFixedPt
        (clampedFixedPointMap
          (H ∘ networkDemandOperator D endpoints sensorLink routes γ Δ lam l u cObs η) ν d)
        τStar := by
  have hG_cont :=
    continuousOn_networkDemandOperator D endpoints sensorLink routes γ hΔ hlam hlu cObs η hν hs
  exact exists_isFixedPt_clampedFixedPointMap hν hd (hH.comp hG_cont fun τ _ ↦
    networkDemandOperator_mem_Icc D endpoints sensorLink routes γ Δ lam hlu cObs η τ)

/-- Supply--demand Brouwer equilibrium theorem under the explicit route-duration sufficient
condition `routeTravelTime D (d • ν) p₀ < Δ`. -/
theorem exists_supply_demand_clamped_equilibrium_of_route_lt {V W Q : Type*} [Finite V]
    [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype Q] (D : Digraph V)
    (endpoints : W → V × V) (sensorLink : Q → LinkArc D)
    (routes : ∀ m : W, Finset (TauCeti.ArrowWalk D.AdjHom (endpoints m).1 (endpoints m).2))
    (γ : ℝ) {Δ lam : ℝ} (hΔ : 0 < Δ) (hlam : lam ≠ 0) {l u : W → ℝ} (hlu : l ≤ u)
    (cObs : Q → ℝ) {η : W → ℝ} (hη : ∀ m, 0 ≤ η m) {ν : LinkArc D → ℝ} {d : ℝ}
    (hν : ∀ e, 0 ≤ ν e) (hd : 1 ≤ d)
    (hwit : ∃ (m₀ : W) (k₀ : Q), ∃ p₀ ∈ routes m₀,
      0 < η m₀ ∧ sensorLink k₀ ∈ walkLinks D p₀ ∧ routeTravelTime D (d • ν) p₀ < Δ)
    {H : (W → ℝ) → (LinkArc D → ℝ)} (hH : ContinuousOn H (Set.Icc l u)) :
    ∃ τStar ∈ Set.Icc ν (d • ν),
      Function.IsFixedPt
        (clampedFixedPointMap
          (H ∘ networkDemandOperator D endpoints sensorLink routes γ Δ lam l u cObs η) ν d)
        τStar :=
  exists_supply_demand_clamped_equilibrium D endpoints sensorLink routes γ hΔ hlam hlu cObs η hν hd
    (fun τ hτ ↦ (expectedSensorHits_networkAssignmentMatrix_pos_on_Icc D endpoints sensorLink
      routes γ hν hΔ hη hwit τ hτ).ne') hH

/-- Because `boxClamp ν d` is `1`-Lipschitz, clamping preserves any Lipschitz constant `K` of `F`
on any subset `s`. -/
theorem lipschitzOnWith_clampedFixedPointMap {L : Type*} [Fintype L] {K : ℝ≥0}
    {F : (L → ℝ) → (L → ℝ)} {s : Set (L → ℝ)} (hF : LipschitzOnWith K F s) (ν : L → ℝ) (d : ℝ) :
    LipschitzOnWith K (clampedFixedPointMap F ν d) s := by
  change LipschitzOnWith K (boxClamp ν d ∘ F) s
  simpa only [one_mul] using (lipschitzWith_boxClamp ν d).comp_lipschitzOnWith hF

/-- **Banach Contraction Uniqueness and Convergence on the Travel-Time Box**: when `F` is
`K`-Lipschitz on `Set.Icc ν (d • ν)` with `K < 1` (`0 ≤ ν`, `1 ≤ d`), `clampedFixedPointMap F ν d`
is a contraction on `Set.Icc ν (d • ν)` admitting a globally unique fixed point
`τStar ∈ Set.Icc ν (d • ν)`, and Picard iterates from any `τ₀ ∈ Set.Icc ν (d • ν)` converge to
`τStar`. -/
theorem existsUnique_isFixedPt_clampedFixedPointMap_of_lipschitzOnWith {L : Type*} [Fintype L]
    {K : ℝ≥0} (hK : K < 1) {F : (L → ℝ) → (L → ℝ)} {ν : L → ℝ} {d : ℝ}
    (hν : ∀ e, 0 ≤ ν e) (hd : 1 ≤ d) (hF : LipschitzOnWith K F (Set.Icc ν (d • ν))) :
    ∃! τStar : L → ℝ,
      Function.IsFixedPt (clampedFixedPointMap F ν d) τStar ∧
        ∀ τ₀ ∈ Set.Icc ν (d • ν),
          Filter.Tendsto (fun n ↦ (clampedFixedPointMap F ν d)^[n] τ₀) Filter.atTop (𝓝 τStar) := by
  set C := Set.Icc ν (d • ν)
  have hcomp : IsComplete C := (isCompact_Icc_pi ν (d • ν)).isComplete
  have hmaps : Set.MapsTo (clampedFixedPointMap F ν d) C C :=
    mapsTo_clampedFixedPointMap F hν hd
  have hlip : LipschitzOnWith K (clampedFixedPointMap F ν d) C :=
    lipschitzOnWith_clampedFixedPointMap hF ν d
  have hcontr : ContractingWith K (hmaps.restrict (clampedFixedPointMap F ν d) C C) :=
    ⟨hK, fun x y ↦ hlip x.2 y.2⟩
  have hν_mem : ν ∈ C := ⟨le_rfl, le_smul_of_one_le hν hd⟩
  obtain ⟨τStar, hτStar_mem, hfp, _, _⟩ :=
    hcontr.exists_fixedPoint' hcomp hmaps hν_mem (edist_ne_top _ _)
  have huniq : ∀ y : L → ℝ, Function.IsFixedPt (clampedFixedPointMap F ν d) y → y = τStar := by
    intro y hy
    have hy_mem : y ∈ C := mem_Icc_of_isFixedPt_clampedFixedPointMap hν hd hy
    have hy_sub : Function.IsFixedPt (hmaps.restrict (clampedFixedPointMap F ν d) C C)
        ⟨y, hy_mem⟩ := Subtype.ext hy.eq
    have hτ_sub : Function.IsFixedPt (hmaps.restrict (clampedFixedPointMap F ν d) C C)
        ⟨τStar, hτStar_mem⟩ := Subtype.ext hfp.eq
    exact congrArg Subtype.val (hcontr.fixedPoint_unique' hy_sub hτ_sub)
  refine ⟨τStar, ⟨hfp, fun τ₀ hτ₀ ↦ ?_⟩, fun y hy ↦ huniq y hy.1⟩
  obtain ⟨y, _, hy_fp, htend, _⟩ :=
    hcontr.exists_fixedPoint' hcomp hmaps hτ₀ (edist_ne_top _ _)
  rwa [huniq y hy_fp] at htend

/-- Specialization of Banach contraction uniqueness to globally contracting operators
`ContractingWith K F`. -/
theorem existsUnique_isFixedPt_clampedFixedPointMap_of_contractingWith {L : Type*} [Fintype L]
    {K : ℝ≥0} {F : (L → ℝ) → (L → ℝ)} (hF : ContractingWith K F) (ν : L → ℝ) (d : ℝ) :
    ∃! τStar : L → ℝ, Function.IsFixedPt (clampedFixedPointMap F ν d) τStar := by
  have hcontr : ContractingWith K (clampedFixedPointMap F ν d) := by
    refine ⟨hF.1, ?_⟩
    change LipschitzWith K (boxClamp ν d ∘ F)
    simpa only [one_mul] using (lipschitzWith_boxClamp ν d).comp hF.2
  exact ⟨hcontr.fixedPoint (clampedFixedPointMap F ν d), hcontr.fixedPoint_isFixedPt,
    fun _ hx ↦ hcontr.fixedPoint_unique hx⟩

end BoxClampingAndEquilibrium

/-! ### 3. Aitken Acceleration, Divided-Difference Quadratic Convergence, and Steffensen Loop -/

section AitkenAndSteffensen

/-- Scalar Aitken $\Delta^2$ acceleration step returning
$x_0 - \frac{(x_1 - x_0)^2}{x_2 - 2 x_1 + x_0}$ when $x_2 - 2 x_1 + x_0 \neq 0$, and falling back
to the Picard iterate $x_1$ when $x_2 - 2 x_1 + x_0 = 0$. -/
noncomputable def aitkenStep (x₀ x₁ x₂ : ℝ) : ℝ :=
  let _ := Classical.propDecidable (x₂ - 2 * x₁ + x₀ = 0)
  if x₂ - 2 * x₁ + x₀ = 0 then x₁ else x₀ - (x₁ - x₀) ^ 2 / (x₂ - 2 * x₁ + x₀)
/-- Definitional unfolding of `aitkenStep`. -/
lemma aitkenStep_def (x₀ x₁ x₂ : ℝ) :
    aitkenStep x₀ x₁ x₂ =
      let _ := Classical.propDecidable (x₂ - 2 * x₁ + x₀ = 0)
      if x₂ - 2 * x₁ + x₀ = 0 then x₁ else x₀ - (x₁ - x₀) ^ 2 / (x₂ - 2 * x₁ + x₀) := rfl
/-- Fallback to the Picard iterate `x₁` when `x₂ - 2 * x₁ + x₀ = 0`. -/
theorem aitkenStep_of_denom_eq_zero {x₀ x₁ x₂ : ℝ} (h : x₂ - 2 * x₁ + x₀ = 0) :
    aitkenStep x₀ x₁ x₂ = x₁ := by
  dsimp only [aitkenStep]; split_ifs with h0
  · rfl
  · exact (h0 h).elim
/-- Standard Aitken $\Delta^2$ ratio when `x₂ - 2 * x₁ + x₀ ≠ 0`. -/
theorem aitkenStep_of_denom_ne_zero {x₀ x₁ x₂ : ℝ} (h : x₂ - 2 * x₁ + x₀ ≠ 0) :
    aitkenStep x₀ x₁ x₂ = x₀ - (x₁ - x₀) ^ 2 / (x₂ - 2 * x₁ + x₀) := by
  dsimp only [aitkenStep]; split_ifs with h0
  · exact (h h0).elim
  · rfl
/-- Whenever `x₁ = x₀`, `aitkenStep x₀ x₀ x₂` leaves `x₀` unchanged. -/
@[simp, grind =] theorem aitkenStep_same_left (x₀ x₂ : ℝ) : aitkenStep x₀ x₀ x₂ = x₀ := by
  dsimp only [aitkenStep]; split_ifs with h0
  · rfl
  · field_simp [h0]; ring

/-- Scalar Steffensen fixed-point step applying `aitkenStep` to `x₀`, `f x₀`, and `f (f x₀)`. -/
noncomputable def steffensenScalarStep (f : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  aitkenStep x₀ (f x₀) (f (f x₀))
/-- Definitional unfolding of `steffensenScalarStep`. -/
lemma steffensenScalarStep_def (f : ℝ → ℝ) (x₀ : ℝ) :
    steffensenScalarStep f x₀ = aitkenStep x₀ (f x₀) (f (f x₀)) := rfl
/-- Fixed-point preservation: if `f x₀ = x₀`, then `steffensenScalarStep f x₀ = x₀`. -/
theorem steffensenScalarStep_of_isFixedPt {f : ℝ → ℝ} {x₀ : ℝ} (hf : f x₀ = x₀) :
    steffensenScalarStep f x₀ = x₀ := by
  rw [steffensenScalarStep_def, hf, aitkenStep_same_left]

/-- First-order divided difference $\frac{g(b) - g(a)}{b - a}$ of a scalar function `g`. -/
noncomputable def dividedDiff (g : ℝ → ℝ) (a b : ℝ) : ℝ := (g b - g a) / (b - a)
/-- Definitional unfolding of `dividedDiff`. -/
lemma dividedDiff_def (g : ℝ → ℝ) (a b : ℝ) : dividedDiff g a b = (g b - g a) / (b - a) := rfl
/-- Symmetry of the first-order divided difference `dividedDiff g a b = dividedDiff g b a`. -/
theorem dividedDiff_comm (g : ℝ → ℝ) (a b : ℝ) : dividedDiff g a b = dividedDiff g b a := by
  rw [dividedDiff_def, dividedDiff_def, ← neg_sub (g a) (g b), ← neg_sub a b, neg_div_neg_eq]
/-- Algebraic identity relating the divided difference of `x ↦ f x - x` between `x₀` and `f x₀`
to the second-order forward difference `f (f x₀) - 2 * f x₀ + x₀`. -/
theorem dividedDiff_sub_id_self (f : ℝ → ℝ) (x₀ : ℝ) :
    dividedDiff (fun x ↦ f x - x) x₀ (f x₀) = (f (f x₀) - 2 * f x₀ + x₀) / (f x₀ - x₀) := by
  rw [dividedDiff_def]; congr 1; ring

/-- **Divided-difference representation of Steffensen's method**: at any non-fixed point `f x₀ ≠ x₀`
with nonzero secant slope `dividedDiff (fun x ↦ f x - x) x₀ (f x₀) ≠ 0`, the Aitken denominator
`f (f x₀) - 2 * f x₀ + x₀` is nonzero and `steffensenScalarStep f x₀` equals the derivative-free
secant root-finding step `x₀ - (f x₀ - x₀) / dividedDiff (fun x ↦ f x - x) x₀ (f x₀)`. -/
theorem steffensenScalarStep_dividedDiff {f : ℝ → ℝ} {x₀ : ℝ} (hne : f x₀ ≠ x₀)
    (hdd : dividedDiff (fun x ↦ f x - x) x₀ (f x₀) ≠ 0) :
    f (f x₀) - 2 * f x₀ + x₀ ≠ 0 ∧
      steffensenScalarStep f x₀ =
        x₀ - (f x₀ - x₀) / dividedDiff (fun x ↦ f x - x) x₀ (f x₀) := by
  have hsub : f x₀ - x₀ ≠ 0 := sub_ne_zero.mpr hne
  rw [dividedDiff_sub_id_self] at hdd ⊢
  have hdenom : f (f x₀) - 2 * f x₀ + x₀ ≠ 0 := fun h0 ↦ hdd (by rw [h0, zero_div])
  refine ⟨hdenom, ?_⟩
  rw [steffensenScalarStep_def, aitkenStep_of_denom_ne_zero hdenom]; field_simp [hsub, hdenom]

/-- **Exact one-step affine convergence**: for any affine map `f x = a * x + b` with slope `a ≠ 1`
and fixed point `xStar = b / (1 - a)`, starting from any `x₀ ≠ b / (1 - a)` produces a nonzero
Aitken denominator and lands on `b / (1 - a)` in a single Steffensen step. -/
theorem steffensenScalarStep_affine {a b x₀ : ℝ} (ha : a ≠ 1) (hx₀ : x₀ ≠ b / (1 - a)) :
    (a * (a * x₀ + b) + b) - 2 * (a * x₀ + b) + x₀ ≠ 0 ∧
      steffensenScalarStep (fun x ↦ a * x + b) x₀ = b / (1 - a) := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  have hres : (a - 1) * x₀ + b ≠ 0 := fun h0 ↦ hx₀ ((eq_div_iff h1a).mpr (by linarith))
  have hdenom_eq : (a * (a * x₀ + b) + b) - 2 * (a * x₀ + b) + x₀ =
      (a - 1) * ((a - 1) * x₀ + b) := by ring
  have hsub_eq : (a * x₀ + b) - x₀ = (a - 1) * x₀ + b := by ring
  have hdenom : (a * (a * x₀ + b) + b) - 2 * (a * x₀ + b) + x₀ ≠ 0 :=
    hdenom_eq ▸ mul_ne_zero ha1 hres
  refine ⟨hdenom, ?_⟩
  rw [steffensenScalarStep_def, aitkenStep_of_denom_ne_zero hdenom, hdenom_eq, hsub_eq]
  field_simp [ha1, h1a, hres]; ring
/-- Global affine exactness: for any `a ≠ 1` and every `x₀ : ℝ` (including `x₀ = b / (1 - a)`),
`steffensenScalarStep (fun x ↦ a * x + b) x₀ = b / (1 - a)`. -/
theorem steffensenScalarStep_affine_all {a b : ℝ} (ha : a ≠ 1) (x₀ : ℝ) :
    steffensenScalarStep (fun x ↦ a * x + b) x₀ = b / (1 - a) := by
  by_cases hx₀ : x₀ = b / (1 - a)
  · subst hx₀; refine steffensenScalarStep_of_isFixedPt ?_
    have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
    field_simp [h1a]; ring
  · exact (steffensenScalarStep_affine ha hx₀).2

/-- Local second-order Taylor remainder bound around `xStar` for `ContDiffAt ℝ 2 f xStar`. -/
private lemma exists_quadratic_taylor_remainder_of_contDiffAt {f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 2 f xStar) :
    ∃ δ₁ > 0, ∃ M > 0, δ₁ ≤ 1 ∧ ∀ x : ℝ, |x - xStar| ≤ δ₁ →
      |f x - f xStar - deriv f xStar * (x - xStar)| ≤ M * (x - xStar) ^ 2 := by
  obtain ⟨u, huo, hxu, hfu⟩ := hf.contDiffOn' (m := (2 : ℕ)) le_rfl (by simp)
  have hfu' : ContDiffOn ℝ (2 : ℕ) f u := by
    simpa only [Set.insert_eq_of_mem (Set.mem_univ xStar), Set.univ_inter] using hfu
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp huo xStar hxu
  let δ₁ : ℝ := min (r / 2) 1
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hr_pos) zero_lt_one
  have hδ₁_le_one : δ₁ ≤ 1 := min_le_right _ _
  have hδ₁_lt_r : δ₁ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  let I : Set ℝ := Set.Icc (xStar - δ₁) (xStar + δ₁)
  have hI_sub_u : I ⊆ u := fun y hy ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq]
    exact (abs_sub_le_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩).trans_lt hδ₁_lt_r
  have hcont_fderiv : ContinuousOn (iteratedFDerivWithin ℝ 2 f u) u :=
    hfu'.continuousOn_iteratedFDerivWithin le_rfl huo.uniqueDiffOn
  have hcont_d2_within : ContinuousOn (iteratedDerivWithin 2 f u) u := by
    rw [iteratedDerivWithin_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 2) ℝ).symm.continuous.comp_continuousOn
      hcont_fderiv
  have hcont_d2 : ContinuousOn (iteratedDeriv 2 f) u :=
    hcont_d2_within.congr fun y hy ↦ (iteratedDerivWithin_of_isOpen huo hy).symm
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont_d2.mono hI_sub_u)
  let M : ℝ := max B 0 + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨δ₁, hδ₁_pos, M, hM_pos, hδ₁_le_one, fun x hx ↦ ?_⟩
  by_cases hxx : xStar = x
  · subst hxx; simp
  · have hxI : x ∈ I := ⟨by linarith [(abs_sub_le_iff.mp hx).2],
      by linarith [(abs_sub_le_iff.mp hx).1]⟩
    have hxStarI : xStar ∈ I := ⟨by linarith, by linarith⟩
    have huIcc_sub : Set.uIcc xStar x ⊆ I := fun y hy ↦ by
      rcases Set.mem_uIcc.mp hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
      · exact ⟨hxStarI.1.trans hy1, hy2.trans hxI.2⟩
      · exact ⟨hxI.1.trans hy1, hy2.trans hxStarI.2⟩
    have hf_seg : ContDiffOn ℝ (1 + 1 : ℕ) f (Set.uIcc xStar x) :=
      hfu'.mono (huIcc_sub.trans hI_sub_u)
    obtain ⟨x', hx'_mem, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hxx hf_seg
    have hd1 : iteratedDerivWithin 1 f (Set.uIcc xStar x) xStar = deriv f xStar := by
      have h1 := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxx)
        (hf.of_le (m := (1 : ℕ)) (by norm_num)) Set.left_mem_uIcc
      simpa only [iteratedDeriv_one] using h1
    have htaylor1 : taylorWithinEval f 1 (Set.uIcc xStar x) xStar x =
        f xStar + deriv f xStar * (x - xStar) := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval, hd1]; simp [mul_comm]
    have hrem_eq : f x - f xStar - deriv f xStar * (x - xStar) =
        iteratedDeriv 2 f x' * (x - xStar) ^ 2 / 2 := by
      rw [htaylor1] at hlag
      have hfact : ((Nat.factorial (1 + 1) : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
      linarith [hlag, hfact]
    have hx'_bound : |iteratedDeriv 2 f x'| ≤ B := by
      simpa only [Real.norm_eq_abs] using hB x' (huIcc_sub (Set.Ioo_subset_Icc_self hx'_mem))
    have hB_le_M : B ≤ M := (le_max_left B 0).trans (by linarith)
    rw [hrem_eq, abs_div, abs_mul, abs_pow, sq_abs (x - xStar),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h0 : 0 ≤ |iteratedDeriv 2 f x'| * (x - xStar) ^ 2 :=
      mul_nonneg (abs_nonneg _) (sq_nonneg _)
    have hmul_le : |iteratedDeriv 2 f x'| * (x - xStar) ^ 2 ≤ M * (x - xStar) ^ 2 :=
      mul_le_mul_of_nonneg_right (hx'_bound.trans hB_le_M) (sq_nonneg _)
    linarith

/-- **Local Quadratic Convergence of Steffensen's Method ($C^2$ at $x^*$)**: if `f : ℝ → ℝ` has a
fixed point `f xStar = xStar` with `deriv f xStar ≠ 1` and is twice continuously differentiable at
`xStar` (`ContDiffAt ℝ 2 f xStar`), then there exist `δ > 0` and `C ≥ 0` such that for every
`x₀` with `0 < |x₀ - xStar| < δ`, the Aitken denominator `f (f x₀) - 2 * f x₀ + x₀` is nonzero and
`|steffensenScalarStep f x₀ - xStar| ≤ C * (x₀ - xStar) ^ 2`. -/
theorem exists_steffensenScalarStep_quad_conv_of_contDiffAt {f : ℝ → ℝ} {xStar : ℝ}
    (hfix : f xStar = xStar) (hderiv : deriv f xStar ≠ 1) (hf : ContDiffAt ℝ 2 f xStar) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ x₀ : ℝ, 0 < |x₀ - xStar| → |x₀ - xStar| < δ →
      f (f x₀) - 2 * f x₀ + x₀ ≠ 0 ∧
        |steffensenScalarStep f x₀ - xStar| ≤ C * (x₀ - xStar) ^ 2 := by
  obtain ⟨δ₁, hδ₁_pos, M, hM_pos, hδ₁_le_one, htaylor⟩ :=
    exists_quadratic_taylor_remainder_of_contDiffAt hf
  set a := deriv f xStar
  have ha_sq_pos : 0 < (a - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hderiv)
  set L₁ := |a| + M
  have hL₁_pos : 0 < L₁ := add_pos_of_nonneg_of_pos (abs_nonneg a) hM_pos
  set K₁ := |a - 2| * M + M * L₁ ^ 2
  have hK₁_nonneg : 0 ≤ K₁ := by positivity
  set K₂ := M * L₁ ^ 2 + |a| * M + M ^ 2
  have hK₂_nonneg : 0 ≤ K₂ := by positivity
  let δ : ℝ := min δ₁ (min (δ₁ / (L₁ + 1)) ((a - 1) ^ 2 / (2 * (K₁ + 1))))
  have hδ_pos : 0 < δ :=
    lt_min hδ₁_pos (lt_min (div_pos hδ₁_pos (by positivity)) (div_pos ha_sq_pos (by positivity)))
  let C : ℝ := 2 * K₂ / (a - 1) ^ 2
  have hC_nonneg : 0 ≤ C := div_nonneg (mul_nonneg (by norm_num) hK₂_nonneg) ha_sq_pos.le
  refine ⟨δ, hδ_pos, C, hC_nonneg, fun x₀ he_pos he_lt ↦ ?_⟩
  set e := x₀ - xStar
  have he_le_δ₁ : |e| ≤ δ₁ := he_lt.le.trans (min_le_left _ _)
  have he_le_one : |e| ≤ 1 := he_le_δ₁.trans hδ₁_le_one
  have he_lt_step : |e| < δ₁ / (L₁ + 1) :=
    he_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have he_lt_denom : |e| < (a - 1) ^ 2 / (2 * (K₁ + 1)) :=
    he_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set x₁ := f x₀
  set x₂ := f x₁
  set r₀ := x₁ - xStar - a * e
  have hx₁_eq : x₁ = xStar + a * e + r₀ := by simp [r₀]
  have hr₀_bound : |r₀| ≤ M * e ^ 2 := by simpa only [hfix] using htaylor x₀ he_le_δ₁
  set e₁ := x₁ - xStar
  have he₁_eq : e₁ = a * e + r₀ := by simp [e₁, r₀]
  have he₁_abs : |e₁| ≤ L₁ * |e| := by
    calc |e₁| = |a * e + r₀| := by rw [he₁_eq]
      _ ≤ |a * e| + |r₀| := abs_add_le _ _
      _ ≤ |a| * |e| + M * |e| ^ 2 := by rw [abs_mul, sq_abs e]; linarith [hr₀_bound]
      _ ≤ |a| * |e| + M * (1 * |e|) := by gcongr; nlinarith [abs_nonneg e]
      _ = L₁ * |e| := by simp [L₁]; ring
  have he₁_le_δ₁ : |e₁| ≤ δ₁ := by
    have hmul : |e| * (L₁ + 1) < δ₁ := (lt_div_iff₀ (by positivity)).mp he_lt_step
    exact he₁_abs.trans (by nlinarith [abs_nonneg e])
  set r₁ := x₂ - xStar - a * e₁
  have hx₂_eq : x₂ = xStar + a * e₁ + r₁ := by simp [r₁]
  have hr₁_bound : |r₁| ≤ M * L₁ ^ 2 * e ^ 2 := by
    have h : |r₁| ≤ M * e₁ ^ 2 := by simpa only [hfix] using htaylor x₁ he₁_le_δ₁
    have he₁_sq : e₁ ^ 2 ≤ L₁ ^ 2 * e ^ 2 := by
      calc e₁ ^ 2 = |e₁| * |e₁| := by rw [← sq, sq_abs]
        _ ≤ (L₁ * |e|) * (L₁ * |e|) := mul_self_le_mul_self (abs_nonneg e₁) he₁_abs
        _ = L₁ ^ 2 * e ^ 2 := by rw [← sq_abs e]; ring
    exact h.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he₁_sq hM_pos.le)
  set D := x₂ - 2 * x₁ + x₀
  set q := (a - 2) * r₀ + r₁
  have hx₀_eq : x₀ = xStar + e := by simp [e]
  have hD_eq : D = (a - 1) ^ 2 * e + q := by simp only [D, q, hx₂_eq, hx₁_eq, he₁_eq, hx₀_eq]; ring
  have hq_bound : |q| ≤ K₁ * e ^ 2 := by
    calc |q| ≤ |(a - 2) * r₀| + |r₁| := abs_add_le _ _
      _ ≤ |a - 2| * (M * e ^ 2) + M * L₁ ^ 2 * e ^ 2 := by rw [abs_mul]; gcongr
      _ = K₁ * e ^ 2 := by simp [K₁]; ring
  have hK₁_e_le : K₁ * |e| ≤ (a - 1) ^ 2 / 2 := by
    have h1 : |e| * (2 * (K₁ + 1)) < (a - 1) ^ 2 := (lt_div_iff₀ (by positivity)).mp he_lt_denom
    nlinarith [abs_nonneg e]
  have hD_lower : (a - 1) ^ 2 / 2 * |e| ≤ |D| := by
    have hmain : |(a - 1) ^ 2 * e| - |q| ≤ |D| := by
      rw [hD_eq]
      simpa only [abs_neg, sub_neg_eq_add] using abs_sub_abs_le_abs_sub ((a - 1) ^ 2 * e) (-q)
    have hterm : |(a - 1) ^ 2 * e| = (a - 1) ^ 2 * |e| := by rw [abs_mul, abs_of_pos ha_sq_pos]
    have hq_e : |q| ≤ (a - 1) ^ 2 / 2 * |e| := by
      calc |q| ≤ (K₁ * |e|) * |e| := by rw [mul_assoc, ← sq, sq_abs e]; exact hq_bound
        _ ≤ ((a - 1) ^ 2 / 2) * |e| := mul_le_mul_of_nonneg_right hK₁_e_le (abs_nonneg e)
    linarith
  have hD_pos : 0 < |D| := lt_of_lt_of_le (mul_pos (half_pos ha_sq_pos) he_pos) hD_lower
  have hD_ne : D ≠ 0 := abs_pos.mp hD_pos
  refine ⟨hD_ne, ?_⟩
  have hstep_sub : steffensenScalarStep f x₀ - xStar = (e * (r₁ - a * r₀) - r₀ ^ 2) / D := by
    rw [steffensenScalarStep_def, aitkenStep_of_denom_ne_zero hD_ne]
    change x₀ - (x₁ - x₀) ^ 2 / D - xStar = (e * (r₁ - a * r₀) - r₀ ^ 2) / D
    have hnum_id : e * D - (x₁ - x₀) ^ 2 = e * (r₁ - a * r₀) - r₀ ^ 2 := by
      simp only [hD_eq, q, hx₁_eq, hx₀_eq]; ring
    field_simp [hD_ne]; linarith [hnum_id]
  have hnum_bound : |e * (r₁ - a * r₀) - r₀ ^ 2| ≤ K₂ * |e| ^ 3 := by
    have hr₀_sq : r₀ ^ 2 ≤ M ^ 2 * |e| ^ 3 := by
      have hr₀_abs : |r₀| ≤ M * |e| ^ 2 := by rwa [← sq_abs e] at hr₀_bound
      have he4_le : |e| ^ 4 ≤ |e| ^ 3 := by nlinarith [he_le_one, pow_nonneg (abs_nonneg e) 3]
      calc r₀ ^ 2 = |r₀| * |r₀| := by rw [← sq, sq_abs]
        _ ≤ (M * |e| ^ 2) * (M * |e| ^ 2) := mul_self_le_mul_self (abs_nonneg r₀) hr₀_abs
        _ = M ^ 2 * |e| ^ 4 := by ring
        _ ≤ M ^ 2 * |e| ^ 3 := mul_le_mul_of_nonneg_left he4_le (sq_nonneg M)
    have hinner : |r₁ - a * r₀| ≤ (M * L₁ ^ 2 + |a| * M) * |e| ^ 2 := by
      calc |r₁ - a * r₀| ≤ |r₁| + |a| * |r₀| := (abs_sub _ _).trans_eq (by rw [abs_mul])
        _ ≤ M * L₁ ^ 2 * e ^ 2 + |a| * (M * e ^ 2) := by gcongr
        _ = (M * L₁ ^ 2 + |a| * M) * |e| ^ 2 := by rw [← sq_abs e]; ring
    calc |e * (r₁ - a * r₀) - r₀ ^ 2|
        ≤ |e| * |r₁ - a * r₀| + r₀ ^ 2 :=
          (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (sq_nonneg r₀)])
      _ ≤ |e| * ((M * L₁ ^ 2 + |a| * M) * |e| ^ 2) + M ^ 2 * |e| ^ 3 := by gcongr
      _ = K₂ * |e| ^ 3 := by simp only [K₂]; ring
  rw [hstep_sub, abs_div]
  calc |e * (r₁ - a * r₀) - r₀ ^ 2| / |D|
      ≤ (K₂ * |e| ^ 3) / ((a - 1) ^ 2 / 2 * |e|) :=
        div_le_div₀ (mul_nonneg hK₂_nonneg (pow_nonneg (abs_nonneg e) 3)) hnum_bound
          (mul_pos (half_pos ha_sq_pos) he_pos) hD_lower
    _ = C * e ^ 2 := by
        have he_ne : |e| ≠ 0 := he_pos.ne'
        have ha_ne : (a - 1) ^ 2 ≠ 0 := ha_sq_pos.ne'
        rw [← sq_abs e]; dsimp only [C]; field_simp [he_ne, ha_ne]

/-- **Local Quadratic Convergence of Steffensen's Method ($C^2$ on $\mathbb{R}$)**: global
`ContDiff ℝ 2 f` specialization of `exists_steffensenScalarStep_quad_conv_of_contDiffAt`. -/
theorem exists_steffensenScalarStep_quad_conv {f : ℝ → ℝ} {xStar : ℝ}
    (hfix : f xStar = xStar) (hderiv : deriv f xStar ≠ 1) (hf : ContDiff ℝ 2 f) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ x₀ : ℝ, 0 < |x₀ - xStar| → |x₀ - xStar| < δ →
      f (f x₀) - 2 * f x₀ + x₀ ≠ 0 ∧
        |steffensenScalarStep f x₀ - xStar| ≤ C * (x₀ - xStar) ^ 2 :=
  exists_steffensenScalarStep_quad_conv_of_contDiffAt hfix hderiv hf.contDiffAt

/-! #### Vector Clamped Steffensen Fixed-Point Algorithm -/

/-- Single clamped vector Steffensen update step computing $\tau_1 = \bar{\mathcal{F}}(\tau_0)$,
$\tau_2 = \bar{\mathcal{F}}(\tau_1)$, coordinatewise Aitken extrapolation, and clamping onto
$[\nu, d \cdot \nu]$. -/
noncomputable def steffensenClampedUpdate {L : Type*} (FBar : (L → ℝ) → (L → ℝ)) (ν : L → ℝ)
    (d : ℝ) (τ₀ : L → ℝ) : L → ℝ :=
  let τ₁ := FBar τ₀
  let τ₂ := FBar τ₁
  boxClamp ν d (fun e ↦ aitkenStep (τ₀ e) (τ₁ e) (τ₂ e))
/-- Definitional unfolding of `steffensenClampedUpdate`. -/
lemma steffensenClampedUpdate_def {L : Type*} (FBar : (L → ℝ) → (L → ℝ)) (ν : L → ℝ)
    (d : ℝ) (τ₀ : L → ℝ) :
    steffensenClampedUpdate FBar ν d τ₀ =
      boxClamp ν d (fun e ↦ aitkenStep (τ₀ e) (FBar τ₀ e) (FBar (FBar τ₀) e)) := rfl
/-- Coordinatewise evaluation of `steffensenClampedUpdate`. -/
@[simp, grind =] theorem steffensenClampedUpdate_apply {L : Type*} (FBar : (L → ℝ) → (L → ℝ))
    (ν : L → ℝ) (d : ℝ) (τ₀ : L → ℝ) (e : L) :
    steffensenClampedUpdate FBar ν d τ₀ e =
      max (min (aitkenStep (τ₀ e) (FBar τ₀ e) (FBar (FBar τ₀) e)) (d * ν e)) (ν e) := rfl
/-- Box feasibility of `steffensenClampedUpdate` whenever `∀ e, 0 ≤ ν e` and `1 ≤ d`. -/
theorem steffensenClampedUpdate_mem_Icc {L : Type*} (FBar : (L → ℝ) → (L → ℝ)) {ν : L → ℝ}
    {d : ℝ} (hν : ∀ e, 0 ≤ ν e) (hd : 1 ≤ d) (τ₀ : L → ℝ) :
    steffensenClampedUpdate FBar ν d τ₀ ∈ Set.Icc ν (d • ν) := boxClamp_mem_Icc hν hd _
/-- Fixed-point stability of `steffensenClampedUpdate`: any fixed point `FBar τ₀ = τ₀` lying in
`Set.Icc ν (d • ν)` is fixed by `steffensenClampedUpdate FBar ν d`. -/
theorem steffensenClampedUpdate_of_isFixedPt {L : Type*} {FBar : (L → ℝ) → (L → ℝ)}
    {ν : L → ℝ} {d : ℝ} {τ₀ : L → ℝ} (hτ₀ : τ₀ ∈ Set.Icc ν (d • ν)) (hfp : FBar τ₀ = τ₀) :
    steffensenClampedUpdate FBar ν d τ₀ = τ₀ := by
  rw [steffensenClampedUpdate_def, hfp, hfp]
  have haitken : (fun e : L ↦ aitkenStep (τ₀ e) (τ₀ e) (τ₀ e)) = τ₀ :=
    funext fun e ↦ aitkenStep_same_left (τ₀ e) (τ₀ e)
  rw [haitken, boxClamp_eq_self_of_mem_Icc hτ₀]

/-- Loop state of the clamped Steffensen fixed-point algorithm tracking the current link
travel-time iterate `tauCurr`, minimum observed fixed-point percentage relative error
`minErr ∈ ℝ ∪ {∞}`, and best travel-time iterate `tauBest` attaining `minErr`. -/
@[ext]
structure SteffensenState (L : Type*) where
  /-- Current link travel-time iterate $\tau_0$. -/
  tauCurr : L → ℝ
  /-- Minimum percentage relative fixed-point error observed so far (`⊤` initially). -/
  minErr : WithTop ℝ
  /-- Best link travel-time iterate $\tau^*$ attaining `minErr`. -/
  tauBest : L → ℝ

/-- Single while-loop body of the clamped Steffensen fixed-point algorithm: updates `tauCurr` via
`steffensenClampedUpdate`, computes `relativeError st.tauCurr τ`, and updates `minErr` and
`tauBest` whenever `(relativeError st.tauCurr τ : WithTop ℝ) < st.minErr`. -/
noncomputable def steffensenLoopBody {L : Type*} [Fintype L] (FBar : (L → ℝ) → (L → ℝ))
    (ν : L → ℝ) (d : ℝ) (st : SteffensenState L) : SteffensenState L :=
  let τ := steffensenClampedUpdate FBar ν d st.tauCurr
  let err : WithTop ℝ := (relativeError st.tauCurr τ : ℝ)
  let _ := Classical.propDecidable (err < st.minErr)
  if err < st.minErr then ⟨τ, err, τ⟩ else ⟨τ, st.minErr, st.tauBest⟩
/-- Definitional unfolding of `steffensenLoopBody`. -/
lemma steffensenLoopBody_def {L : Type*} [Fintype L] (FBar : (L → ℝ) → (L → ℝ))
    (ν : L → ℝ) (d : ℝ) (st : SteffensenState L) :
    steffensenLoopBody FBar ν d st =
      let τ := steffensenClampedUpdate FBar ν d st.tauCurr
      let err : WithTop ℝ := (relativeError st.tauCurr τ : ℝ)
      let _ := Classical.propDecidable (err < st.minErr)
      if err < st.minErr then ⟨τ, err, τ⟩ else ⟨τ, st.minErr, st.tauBest⟩ := rfl
/-- Every loop step advances `tauCurr` by `steffensenClampedUpdate FBar ν d`. -/
theorem tauCurr_steffensenLoopBody {L : Type*} [Fintype L] (FBar : (L → ℝ) → (L → ℝ))
    (ν : L → ℝ) (d : ℝ) (st : SteffensenState L) :
    (steffensenLoopBody FBar ν d st).tauCurr = steffensenClampedUpdate FBar ν d st.tauCurr := by
  dsimp only [steffensenLoopBody]; split_ifs <;> rfl
/-- Exact lattice characterization of `minErr` after one loop step in terms of `fixedPointError`.
-/
theorem minErr_steffensenLoopBody_eq_min {L : Type*} [Fintype L] (FBar : (L → ℝ) → (L → ℝ))
    (ν : L → ℝ) (d : ℝ) (st : SteffensenState L) :
    (steffensenLoopBody FBar ν d st).minErr =
      min st.minErr
        ((fixedPointError st.tauCurr (steffensenClampedUpdate FBar ν d st.tauCurr) : ℝ) :
          WithTop ℝ) := by
  dsimp only [steffensenLoopBody]; rw [← fixedPointError_def]
  split_ifs with hlt
  · exact (min_eq_right hlt.le).symm
  · exact (min_eq_left (not_lt.mp hlt)).symm
/-- `minErr` never increases across an iteration of `steffensenLoopBody`. -/
theorem minErr_steffensenLoopBody_le {L : Type*} [Fintype L] (FBar : (L → ℝ) → (L → ℝ))
    (ν : L → ℝ) (d : ℝ) (st : SteffensenState L) :
    (steffensenLoopBody FBar ν d st).minErr ≤ st.minErr := by
  rw [minErr_steffensenLoopBody_eq_min]; exact min_le_left _ _

/-- State of the clamped Steffensen algorithm after `iterNum` loop steps starting from
`(⟨τ₀, ⊤, τ₀⟩ : SteffensenState L)`. -/
noncomputable def steffensenRun {L : Type*} [Fintype L] (FBar : (L → ℝ) → (L → ℝ))
    (ν : L → ℝ) (d : ℝ) (τ₀ : L → ℝ) (iterNum : ℕ) : SteffensenState L :=
  (steffensenLoopBody FBar ν d)^[iterNum] ⟨τ₀, ⊤, τ₀⟩
/-- Definitional unfolding of `steffensenRun`. -/
lemma steffensenRun_def {L : Type*} [Fintype L] (FBar : (L → ℝ) → (L → ℝ))
    (ν : L → ℝ) (d : ℝ) (τ₀ : L → ℝ) (iterNum : ℕ) :
    steffensenRun FBar ν d τ₀ iterNum = (steffensenLoopBody FBar ν d)^[iterNum] ⟨τ₀, ⊤, τ₀⟩ := rfl
/-- Initial state of `steffensenRun` at `iterNum = 0`. -/
@[simp, grind =] theorem steffensenRun_zero {L : Type*} [Fintype L] (FBar : (L → ℝ) → (L → ℝ))
    (ν : L → ℝ) (d : ℝ) (τ₀ : L → ℝ) : steffensenRun FBar ν d τ₀ 0 = ⟨τ₀, ⊤, τ₀⟩ := rfl
/-- Single-step recurrence for `steffensenRun` at `n + 1`. -/
theorem steffensenRun_succ {L : Type*} [Fintype L] (FBar : (L → ℝ) → (L → ℝ))
    (ν : L → ℝ) (d : ℝ) (τ₀ : L → ℝ) (n : ℕ) :
    steffensenRun FBar ν d τ₀ (n + 1) =
      steffensenLoopBody FBar ν d (steffensenRun FBar ν d τ₀ n) :=
  Function.iterate_succ_apply' (steffensenLoopBody FBar ν d) n ⟨τ₀, ⊤, τ₀⟩
/-- Explicit state after the first loop iteration (`iterNum = 1`), where `err < ⊤` always triggers
the `minErr` and `tauBest` update. -/
theorem steffensenRun_one {L : Type*} [Fintype L] (FBar : (L → ℝ) → (L → ℝ))
    (ν : L → ℝ) (d : ℝ) (τ₀ : L → ℝ) :
    steffensenRun FBar ν d τ₀ 1 =
      ⟨steffensenClampedUpdate FBar ν d τ₀,
        (fixedPointError τ₀ (steffensenClampedUpdate FBar ν d τ₀) : ℝ),
        steffensenClampedUpdate FBar ν d τ₀⟩ := by
  rw [steffensenRun_succ, steffensenRun_zero]; dsimp only [steffensenLoopBody]
  split_ifs with hlt
  · rw [← fixedPointError_def]
  · exact (hlt (WithTop.coe_lt_top _)).elim
/-- After `n` loop iterations, `tauCurr` equals the `n`-fold iterate of
`steffensenClampedUpdate FBar ν d` starting from `τ₀`. -/
theorem tauCurr_steffensenRun {L : Type*} [Fintype L] (FBar : (L → ℝ) → (L → ℝ))
    (ν : L → ℝ) (d : ℝ) (τ₀ : L → ℝ) (n : ℕ) :
    (steffensenRun FBar ν d τ₀ n).tauCurr = (steffensenClampedUpdate FBar ν d)^[n] τ₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [steffensenRun_succ, tauCurr_steffensenLoopBody, ih, Function.iterate_succ_apply']

/-- Output $\tau^*$ of the clamped Steffensen fixed-point algorithm after `iterNum` iterations
applied to `clampedFixedPointMap F ν d`. -/
noncomputable def steffensenAlgorithm {L : Type*} [Fintype L] (F : (L → ℝ) → (L → ℝ))
    (ν : L → ℝ) (d : ℝ) (τ₀ : L → ℝ) (iterNum : ℕ) : L → ℝ :=
  (steffensenRun (clampedFixedPointMap F ν d) ν d τ₀ iterNum).tauBest
/-- Definitional unfolding of `steffensenAlgorithm`. -/
lemma steffensenAlgorithm_def {L : Type*} [Fintype L] (F : (L → ℝ) → (L → ℝ))
    (ν : L → ℝ) (d : ℝ) (τ₀ : L → ℝ) (iterNum : ℕ) :
    steffensenAlgorithm F ν d τ₀ iterNum =
      (steffensenRun (clampedFixedPointMap F ν d) ν d τ₀ iterNum).tauBest := rfl
/-- At `iterNum = 0`, `steffensenAlgorithm` returns the initial iterate `τ₀`. -/
@[simp, grind =] theorem steffensenAlgorithm_zero {L : Type*} [Fintype L] (F : (L → ℝ) → (L → ℝ))
    (ν : L → ℝ) (d : ℝ) (τ₀ : L → ℝ) : steffensenAlgorithm F ν d τ₀ 0 = τ₀ := rfl

private lemma tauBest_loopBody_mem_Icc {L : Type*} [Fintype L] (FBar : (L → ℝ) → (L → ℝ))
    {ν : L → ℝ} {d : ℝ} (hν : ∀ e, 0 ≤ ν e) (hd : 1 ≤ d) {st : SteffensenState L}
    (hst : st.tauBest ∈ Set.Icc ν (d • ν)) :
    (steffensenLoopBody FBar ν d st).tauBest ∈ Set.Icc ν (d • ν) := by
  dsimp only [steffensenLoopBody]
  split_ifs
  · exact steffensenClampedUpdate_mem_Icc FBar hν hd st.tauCurr
  · exact hst

/-- For `1 ≤ iterNum`, `(steffensenRun FBar ν d τ₀ iterNum).tauBest` lies in `Set.Icc ν (d • ν)`
for every initial vector `τ₀` (`0 ≤ ν`, `1 ≤ d`). -/
theorem tauBest_steffensenRun_mem_Icc_of_pos {L : Type*} [Fintype L] (FBar : (L → ℝ) → (L → ℝ))
    {ν : L → ℝ} {d : ℝ} (hν : ∀ e, 0 ≤ ν e) (hd : 1 ≤ d) (τ₀ : L → ℝ) {iterNum : ℕ}
    (hiter : 1 ≤ iterNum) :
    (steffensenRun FBar ν d τ₀ iterNum).tauBest ∈ Set.Icc ν (d • ν) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hiter
  induction k with
  | zero =>
    rw [Nat.add_zero, steffensenRun_one]
    exact steffensenClampedUpdate_mem_Icc FBar hν hd τ₀
  | succ k ih =>
    rw [Nat.add_succ, steffensenRun_succ]
    exact tauBest_loopBody_mem_Icc FBar hν hd (ih (Nat.le_add_right 1 k))
/-- When `τ₀ ∈ Set.Icc ν (d • ν)`, `(steffensenRun FBar ν d τ₀ iterNum).tauBest` lies in
`Set.Icc ν (d • ν)` for all `iterNum : ℕ` (including `0`). -/
theorem tauBest_steffensenRun_mem_Icc_of_init {L : Type*} [Fintype L] (FBar : (L → ℝ) → (L → ℝ))
    {ν : L → ℝ} {d : ℝ} (hν : ∀ e, 0 ≤ ν e) (hd : 1 ≤ d) {τ₀ : L → ℝ}
    (hτ₀ : τ₀ ∈ Set.Icc ν (d • ν)) (iterNum : ℕ) :
    (steffensenRun FBar ν d τ₀ iterNum).tauBest ∈ Set.Icc ν (d • ν) := by
  induction iterNum with
  | zero => exact hτ₀
  | succ n ih => rw [steffensenRun_succ]; exact tauBest_loopBody_mem_Icc FBar hν hd ih
/-- Box feasibility of `steffensenAlgorithm` for `1 ≤ iterNum` from any initial `τ₀`. -/
theorem steffensenAlgorithm_mem_Icc {L : Type*} [Fintype L] (F : (L → ℝ) → (L → ℝ))
    {ν : L → ℝ} {d : ℝ} (hν : ∀ e, 0 ≤ ν e) (hd : 1 ≤ d) (τ₀ : L → ℝ) {iterNum : ℕ}
    (hiter : 1 ≤ iterNum) : steffensenAlgorithm F ν d τ₀ iterNum ∈ Set.Icc ν (d • ν) :=
  tauBest_steffensenRun_mem_Icc_of_pos (clampedFixedPointMap F ν d) hν hd τ₀ hiter
/-- Box feasibility of `steffensenAlgorithm` for all `iterNum : ℕ` when `τ₀ ∈ Set.Icc ν (d • ν)`.
-/
theorem steffensenAlgorithm_mem_Icc_of_init {L : Type*} [Fintype L] (F : (L → ℝ) → (L → ℝ))
    {ν : L → ℝ} {d : ℝ} (hν : ∀ e, 0 ≤ ν e) (hd : 1 ≤ d) {τ₀ : L → ℝ}
    (hτ₀ : τ₀ ∈ Set.Icc ν (d • ν)) (iterNum : ℕ) :
    steffensenAlgorithm F ν d τ₀ iterNum ∈ Set.Icc ν (d • ν) :=
  tauBest_steffensenRun_mem_Icc_of_init (clampedFixedPointMap F ν d) hν hd hτ₀ iterNum

/-- Monotonic decrease (`Antitone`) of `(steffensenRun FBar ν d τ₀ n).minErr` in `n`. -/
theorem antitone_minErr_steffensenRun {L : Type*} [Fintype L] (FBar : (L → ℝ) → (L → ℝ))
    (ν : L → ℝ) (d : ℝ) (τ₀ : L → ℝ) :
    Antitone (fun n ↦ (steffensenRun FBar ν d τ₀ n).minErr) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [steffensenRun_succ]; exact minErr_steffensenLoopBody_le FBar ν d _
/-- Exact `Finset.inf` formula: after `iterNum` steps, `minErr` equals the infimum of
`(fixedPointError τ_k τ_{k+1} : WithTop ℝ)` across all `k ∈ Finset.range iterNum`. -/
theorem minErr_steffensenRun_eq_inf_range {L : Type*} [Fintype L] (FBar : (L → ℝ) → (L → ℝ))
    (ν : L → ℝ) (d : ℝ) (τ₀ : L → ℝ) (iterNum : ℕ) :
    (steffensenRun FBar ν d τ₀ iterNum).minErr =
      (Finset.range iterNum).inf fun k ↦
        ((fixedPointError ((steffensenClampedUpdate FBar ν d)^[k] τ₀)
          ((steffensenClampedUpdate FBar ν d)^[k + 1] τ₀) : ℝ) : WithTop ℝ) := by
  induction iterNum with
  | zero => simp
  | succ n ih =>
    rw [steffensenRun_succ, minErr_steffensenLoopBody_eq_min, ih, tauCurr_steffensenRun,
      ← Function.iterate_succ_apply' (steffensenClampedUpdate FBar ν d) n τ₀,
      Finset.range_add_one, Finset.inf_insert]
    exact min_comm _ _
/-- For `1 ≤ iterNum`, `(steffensenRun FBar ν d τ₀ iterNum).minErr` is strictly finite (`< ⊤`). -/
theorem minErr_steffensenRun_lt_top {L : Type*} [Fintype L] (FBar : (L → ℝ) → (L → ℝ))
    (ν : L → ℝ) (d : ℝ) (τ₀ : L → ℝ) {iterNum : ℕ} (hiter : 1 ≤ iterNum) :
    (steffensenRun FBar ν d τ₀ iterNum).minErr < ⊤ := by
  refine (antitone_minErr_steffensenRun FBar ν d τ₀ hiter).trans_lt ?_
  dsimp only; rw [steffensenRun_one]; exact WithTop.coe_lt_top _

/-- **Best-iterate optimality invariant of Steffensen's loop**: for every `iterNum ≥ 1`, there
exists an index `k < iterNum` such that `tauBest` is the `(k + 1)`-st clamped Steffensen iterate,
`minErr` equals `(fixedPointError τ_k tauBest : WithTop ℝ)`, and `minErr` lower-bounds
`fixedPointError τ_j τ_{j+1}` for all `j < iterNum`. -/
theorem exists_lt_steffensenRun_best {L : Type*} [Fintype L] (FBar : (L → ℝ) → (L → ℝ))
    (ν : L → ℝ) (d : ℝ) (τ₀ : L → ℝ) {iterNum : ℕ} (hiter : 1 ≤ iterNum) :
    ∃ k < iterNum,
      (steffensenRun FBar ν d τ₀ iterNum).tauBest =
        (steffensenClampedUpdate FBar ν d)^[k + 1] τ₀ ∧
      (steffensenRun FBar ν d τ₀ iterNum).minErr =
        (fixedPointError ((steffensenClampedUpdate FBar ν d)^[k] τ₀)
          ((steffensenRun FBar ν d τ₀ iterNum).tauBest) : ℝ) ∧
      ∀ j < iterNum,
        (steffensenRun FBar ν d τ₀ iterNum).minErr ≤
          (fixedPointError ((steffensenClampedUpdate FBar ν d)^[j] τ₀)
            ((steffensenClampedUpdate FBar ν d)^[j + 1] τ₀) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hiter
  induction m with
  | zero =>
    refine ⟨0, by omega, ?_, ?_, fun j hj ↦ ?_⟩
    · rw [Nat.add_zero, steffensenRun_one, Function.iterate_one]
    · rw [Nat.add_zero, steffensenRun_one, Function.iterate_zero_apply]
    · obtain rfl : j = 0 := by omega
      rw [Nat.add_zero, steffensenRun_one, Function.iterate_zero_apply, Function.iterate_one]
  | succ m ih =>
    obtain ⟨k, hk_lt, hbest_k, herr_k, hle_k⟩ := ih (Nat.le_add_right 1 m)
    set n := 1 + m
    have hsucc : 1 + (m + 1) = n + 1 := by omega
    rw [hsucc, steffensenRun_succ]
    set st := steffensenRun FBar ν d τ₀ n
    have hcurr : st.tauCurr = (steffensenClampedUpdate FBar ν d)^[n] τ₀ :=
      tauCurr_steffensenRun FBar ν d τ₀ n
    have hnext : steffensenClampedUpdate FBar ν d st.tauCurr =
        (steffensenClampedUpdate FBar ν d)^[n + 1] τ₀ := by
      rw [hcurr, Function.iterate_succ_apply']
    dsimp only [steffensenLoopBody]
    split_ifs with hlt
    · refine ⟨n, by omega, hnext, ?_, fun j hj ↦ ?_⟩
      · dsimp only; rw [← fixedPointError_def, hcurr]
      · dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
        · exact hlt.le.trans (hle_k j hj_lt)
        · rw [hnext, hcurr, ← fixedPointError_def]
    · have hge : st.minErr ≤
          (fixedPointError ((steffensenClampedUpdate FBar ν d)^[n] τ₀)
            ((steffensenClampedUpdate FBar ν d)^[n + 1] τ₀) : ℝ) := by
        rw [fixedPointError_def, ← hcurr, ← hnext]; exact not_lt.mp hlt
      refine ⟨k, by omega, hbest_k, herr_k, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
      · exact hle_k j hj_lt
      · exact hge

/-- **Exact fixed-point stability of `steffensenAlgorithm`**: if `τ₀ ∈ Set.Icc ν (d • ν)` is a
fixed point of `clampedFixedPointMap F ν d`, then `steffensenAlgorithm F ν d τ₀ iterNum = τ₀` for
every `iterNum : ℕ`. -/
theorem steffensenAlgorithm_of_isFixedPt {L : Type*} [Fintype L] {F : (L → ℝ) → (L → ℝ)}
    {ν : L → ℝ} {d : ℝ} {τ₀ : L → ℝ} (hτ₀ : τ₀ ∈ Set.Icc ν (d • ν))
    (hfp : clampedFixedPointMap F ν d τ₀ = τ₀) (iterNum : ℕ) :
    steffensenAlgorithm F ν d τ₀ iterNum = τ₀ := by
  have hiter_eq : ∀ m : ℕ,
      (steffensenClampedUpdate (clampedFixedPointMap F ν d) ν d)^[m] τ₀ = τ₀ :=
    Function.IsFixedPt.iterate (steffensenClampedUpdate_of_isFixedPt hτ₀ hfp)
  cases iterNum with
  | zero => rfl
  | succ n =>
    obtain ⟨k, _, hbest, _, _⟩ :=
      exists_lt_steffensenRun_best (clampedFixedPointMap F ν d) ν d τ₀ (Nat.succ_pos n)
    rw [steffensenAlgorithm_def, hbest, hiter_eq (k + 1)]
/-- At any nonzero fixed point `τ₀ ∈ Set.Icc ν (d • ν)` (`τ₀ ≠ 0`) of `clampedFixedPointMap F ν d`,
`minErr` equals `(0 : ℝ)` for every `iterNum ≥ 1`. -/
theorem minErr_steffensenRun_of_isFixedPt {L : Type*} [Fintype L] {F : (L → ℝ) → (L → ℝ)}
    {ν : L → ℝ} {d : ℝ} {τ₀ : L → ℝ} (hτ₀ : τ₀ ∈ Set.Icc ν (d • ν)) (hτ₀_ne : τ₀ ≠ 0)
    (hfp : clampedFixedPointMap F ν d τ₀ = τ₀) {iterNum : ℕ} (hiter : 1 ≤ iterNum) :
    (steffensenRun (clampedFixedPointMap F ν d) ν d τ₀ iterNum).minErr = (0 : ℝ) := by
  have hiter_eq : ∀ m : ℕ,
      (steffensenClampedUpdate (clampedFixedPointMap F ν d) ν d)^[m] τ₀ = τ₀ :=
    Function.IsFixedPt.iterate (steffensenClampedUpdate_of_isFixedPt hτ₀ hfp)
  obtain ⟨k, _, hbest, herr, _⟩ :=
    exists_lt_steffensenRun_best (clampedFixedPointMap F ν d) ν d τ₀ hiter
  rw [herr, hbest, hiter_eq k, hiter_eq (k + 1), fixedPointError_self hτ₀_ne]
/-- Zero-error characterization on strictly positive travel-time boxes (`[Nonempty L]`, `0 < ν e`,
`1 ≤ d`): for `τ₀ ∈ Set.Icc ν (d • ν)` and `1 ≤ iterNum`, `minErr = (0 : ℝ)` if and only if some
iterate `k < iterNum` is an exact fixed point of `steffensenClampedUpdate FBar ν d`. -/
theorem minErr_steffensenRun_eq_zero_iff {L : Type*} [Fintype L] [Nonempty L]
    (FBar : (L → ℝ) → (L → ℝ)) {ν : L → ℝ} {d : ℝ} (hν : ∀ e, 0 < ν e) (hd : 1 ≤ d)
    {τ₀ : L → ℝ} (hτ₀ : τ₀ ∈ Set.Icc ν (d • ν)) {iterNum : ℕ} (hiter : 1 ≤ iterNum) :
    (steffensenRun FBar ν d τ₀ iterNum).minErr = (0 : ℝ) ↔
      ∃ k < iterNum,
        steffensenClampedUpdate FBar ν d ((steffensenClampedUpdate FBar ν d)^[k] τ₀) =
          (steffensenClampedUpdate FBar ν d)^[k] τ₀ := by
  have hν_nonneg : ∀ e, 0 ≤ ν e := fun e ↦ (hν e).le
  have hiter_mem : ∀ k : ℕ, (steffensenClampedUpdate FBar ν d)^[k] τ₀ ∈ Set.Icc ν (d • ν) := by
    intro k; cases k with
    | zero => exact hτ₀
    | succ m =>
      rw [Function.iterate_succ_apply']
      exact steffensenClampedUpdate_mem_Icc FBar hν_nonneg hd _
  obtain ⟨e₀⟩ := ‹Nonempty L›
  have hiter_ne : ∀ k : ℕ, (steffensenClampedUpdate FBar ν d)^[k] τ₀ ≠ 0 := fun k hz ↦ by
    have hpos := (hν e₀).trans_le ((hiter_mem k).1 e₀)
    simp [hz] at hpos
  constructor
  · intro h0
    obtain ⟨k, hk_lt, hbest, herr, _⟩ := exists_lt_steffensenRun_best FBar ν d τ₀ hiter
    rw [h0, hbest] at herr
    have herr_real : fixedPointError ((steffensenClampedUpdate FBar ν d)^[k] τ₀)
        ((steffensenClampedUpdate FBar ν d)^[k + 1] τ₀) = 0 := WithTop.coe_inj.mp herr.symm
    have heq := ((fixedPointError_eq_zero_iff (hiter_ne k)).mp herr_real).symm
    rw [Function.iterate_succ_apply'] at heq
    exact ⟨k, hk_lt, heq⟩
  · rintro ⟨k, hk_lt, hfix_k⟩
    obtain ⟨j, _, _, herr_j, hle⟩ := exists_lt_steffensenRun_best FBar ν d τ₀ hiter
    have hupper : (steffensenRun FBar ν d τ₀ iterNum).minErr ≤ (0 : ℝ) := by
      refine (hle k hk_lt).trans_eq ?_
      rw [Function.iterate_succ_apply', hfix_k, fixedPointError_self (hiter_ne k)]
    have hlower : ((0 : ℝ) : WithTop ℝ) ≤ (steffensenRun FBar ν d τ₀ iterNum).minErr := by
      rw [herr_j]; exact WithTop.coe_le_coe.mpr (fixedPointError_nonneg _ _)
    exact le_antisymm hupper hlower

end AitkenAndSteffensen

/-! ### 4. Joint Intended-Domain Equilibrium on the $4 \times 4$ Synthetic Grid Network -/

section SmallGridEquilibrium

/-- Type of the `240` distinct ordered origin-destination (OD) pairs on the $4 \times 4$ synthetic
grid network `smallGridDigraph`. -/
abbrev SmallGridOdPair : Type := {p : SmallGridNode × SmallGridNode // p ∈ smallGridOdPairs}
/-- `smallGridDigraph` has `48` directed road links `LinkArc smallGridDigraph`. -/
theorem card_linkArc_smallGridDigraph : Fintype.card (LinkArc smallGridDigraph) = 48 := by
  rw [card_linkArc_eq_arcCount, smallGridDigraph_arcCount]
/-- `SmallGridOdPair` has `240` distinct ordered OD pairs. -/
theorem card_smallGridOdPair : Fintype.card SmallGridOdPair = 240 := by
  rw [Fintype.card_coe, smallGridOdPairs_card]
/-- Adjacency in `smallGridDigraph` coincides with unit-Manhattan-step adjacency in
`Combinatorics.Grid.rectGridGraph 4 4`. -/
theorem smallGridDigraph_adj {u v : SmallGridNode} :
    smallGridDigraph.Adj u v ↔ (Combinatorics.Grid.rectGridGraph 4 4).Adj u v := by
  rw [smallGridDigraph_def, gridNetworkDigraph_adj]
/-- Membership in `smallGridOdPairs` holds if and only if `p.1 ≠ p.2`. -/
theorem mem_smallGridOdPairs {p : SmallGridNode × SmallGridNode} :
    p ∈ smallGridOdPairs ↔ p.1 ≠ p.2 := by
  rw [smallGridOdPairs_def, mem_distinctOdPairs]; simp

private lemma list_sum_map_le_length_mul {α : Type*} (f : α → ℝ) {M : ℝ} (hf : ∀ x, f x ≤ M) :
    ∀ l : List α, (l.map f).sum ≤ (l.length : ℝ) * M
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_one_mul]
    linarith [hf a, list_sum_map_le_length_mul f hf l]

/-- Uniform link-bound estimate on `routeTravelTime`: if `∀ e, τ e ≤ M`, then
`routeTravelTime D τ p ≤ p.length * M`. -/
theorem routeTravelTime_le_length_mul {V : Type*} (D : Digraph V) {τ : LinkArc D → ℝ} {M : ℝ}
    (hτ : ∀ e, τ e ≤ M) {o d : V} (p : TauCeti.ArrowWalk D.AdjHom o d) :
    routeTravelTime D τ p ≤ (p.length : ℝ) * M := by
  rw [routeTravelTime_eq_sum_walkLinks, ← length_walkLinks D p]
  exact list_sum_map_le_length_mul τ hτ (walkLinks D p)

/-- Auxiliary Manhattan shortest-path walk constructor on `smallGridDigraph` indexed by the exact
$\ell_1$ distance `d = Combinatorics.Grid.rectGridDist u v`, stepping first vertically across rows
and then horizontally across columns. -/
def manhattanGridWalkOfDist :
    ∀ (d : ℕ) (u v : SmallGridNode),
      Combinatorics.Grid.rectGridDist u v = d → TauCeti.ArrowWalk smallGridDigraph.AdjHom u v
  | 0, u, v, hd =>
    have huv : u = v := by exact Combinatorics.Grid.rectGridDist_eq_zero.mp hd
    huv ▸ TauCeti.ArrowWalk.nil u
  | d + 1, u, v, hd =>
    if hlt : (u.1 : ℕ) < v.1 then
      let u' : SmallGridNode := (⟨(u.1 : ℕ) + 1, by omega⟩, u.2)
      have hadj : smallGridDigraph.Adj u u' := by
        rw [smallGridDigraph_adj]; exact Combinatorics.Grid.IsDownStep.adj ⟨rfl, rfl⟩
      ((TauCeti.ArrowWalk.nil u).cons ⟨hadj⟩).comp (manhattanGridWalkOfDist d u' v
        (by rw [Combinatorics.Grid.rectGridDist_def] at hd ⊢; simp only [u']; omega))
    else if hgt : (v.1 : ℕ) < u.1 then
      let u' : SmallGridNode := (⟨(u.1 : ℕ) - 1, by omega⟩, u.2)
      have hadj : smallGridDigraph.Adj u u' := by
        rw [smallGridDigraph_adj]
        exact Combinatorics.Grid.IsUpStep.adj ⟨by simp only [u']; omega, rfl⟩
      ((TauCeti.ArrowWalk.nil u).cons ⟨hadj⟩).comp (manhattanGridWalkOfDist d u' v
        (by rw [Combinatorics.Grid.rectGridDist_def] at hd ⊢; simp only [u']; omega))
    else if hclt : (u.2 : ℕ) < v.2 then
      let u' : SmallGridNode := (u.1, ⟨(u.2 : ℕ) + 1, by omega⟩)
      have hadj : smallGridDigraph.Adj u u' := by
        rw [smallGridDigraph_adj]; exact Combinatorics.Grid.IsRightStep.adj ⟨rfl, rfl⟩
      ((TauCeti.ArrowWalk.nil u).cons ⟨hadj⟩).comp (manhattanGridWalkOfDist d u' v
        (by rw [Combinatorics.Grid.rectGridDist_def] at hd ⊢; simp only [u']; omega))
    else
      let u' : SmallGridNode := (u.1, ⟨(u.2 : ℕ) - 1, by omega⟩)
      have hadj : smallGridDigraph.Adj u u' := by
        rw [smallGridDigraph_adj]
        refine Combinatorics.Grid.IsLeftStep.adj ⟨rfl, ?_⟩
        rw [Combinatorics.Grid.rectGridDist_def] at hd; simp only [u']; omega
      ((TauCeti.ArrowWalk.nil u).cons ⟨hadj⟩).comp (manhattanGridWalkOfDist d u' v
        (by rw [Combinatorics.Grid.rectGridDist_def] at hd ⊢; simp only [u']; omega))

/-- Canonical Manhattan shortest-path directed walk from junction `u` to junction `v` on
`smallGridDigraph`, stepping row-wise from `u.1` to `v.1` and then column-wise from `u.2` to `v.2`.
-/
def manhattanGridWalk (u v : SmallGridNode) : TauCeti.ArrowWalk smallGridDigraph.AdjHom u v :=
  manhattanGridWalkOfDist (Combinatorics.Grid.rectGridDist u v) u v rfl
/-- Definitional unfolding of `manhattanGridWalk`. -/
lemma manhattanGridWalk_def (u v : SmallGridNode) :
    manhattanGridWalk u v =
      manhattanGridWalkOfDist (Combinatorics.Grid.rectGridDist u v) u v rfl := rfl

private lemma arrowWalk_length_single_comp {V : Type*} (D : Digraph V) {o u d : V}
    (e : D.AdjHom o u) (q : TauCeti.ArrowWalk D.AdjHom u d) :
    (((TauCeti.ArrowWalk.nil o).cons e).comp q).length = q.length + 1 := by
  rw [← length_walkLinks D (((TauCeti.ArrowWalk.nil o).cons e).comp q), walkLinks_comp,
    List.length_append, length_walkLinks D q]
  have h1 : (walkLinks D ((TauCeti.ArrowWalk.nil o).cons e)).length = 1 := rfl
  omega

/-- `manhattanGridWalkOfDist d u v hd` has exact walk length `d`. -/
theorem length_manhattanGridWalkOfDist :
    ∀ (d : ℕ) (u v : SmallGridNode) (hd : Combinatorics.Grid.rectGridDist u v = d),
      (manhattanGridWalkOfDist d u v hd).length = d
  | 0, u, v, hd => by
    obtain rfl : u = v := Combinatorics.Grid.rectGridDist_eq_zero.mp hd; rfl
  | d + 1, u, v, hd => by
    dsimp only [manhattanGridWalkOfDist]
    split_ifs <;> rw [arrowWalk_length_single_comp, length_manhattanGridWalkOfDist d _ v]
/-- The length of `manhattanGridWalk u v` equals the Manhattan distance
`Combinatorics.Grid.rectGridDist u v`. -/
@[simp, grind =] theorem length_manhattanGridWalk (u v : SmallGridNode) :
    (manhattanGridWalk u v).length = Combinatorics.Grid.rectGridDist u v :=
  length_manhattanGridWalkOfDist _ u v rfl
/-- For distinct junctions `u ≠ v`, `manhattanGridWalk u v` traverses at least one link. -/
theorem length_manhattanGridWalk_pos_of_ne {u v : SmallGridNode} (huv : u ≠ v) :
    1 ≤ (manhattanGridWalk u v).length := by
  rw [length_manhattanGridWalk]
  exact Nat.one_le_iff_ne_zero.mpr (Combinatorics.Grid.rectGridDist_eq_zero.not.mpr huv)
/-- Every Manhattan shortest-path walk on the $4 \times 4$ grid traverses at most `6` links. -/
theorem length_manhattanGridWalk_le_six (u v : SmallGridNode) :
    (manhattanGridWalk u v).length ≤ 6 := by
  rw [length_manhattanGridWalk, Combinatorics.Grid.rectGridDist_def]; omega
/-- For distinct junctions `u ≠ v`, `walkLinks smallGridDigraph (manhattanGridWalk u v)` contains at
least one directed road link. -/
theorem exists_mem_walkLinks_manhattanGridWalk_of_ne {u v : SmallGridNode} (huv : u ≠ v) :
    ∃ e : LinkArc smallGridDigraph, e ∈ walkLinks smallGridDigraph (manhattanGridWalk u v) := by
  refine List.exists_mem_of_ne_nil _ ?_
  rw [ne_eq, walkLinks_eq_nil_iff]
  have hpos := length_manhattanGridWalk_pos_of_ne huv
  omega

/-- Canonical singleton Manhattan route set for each of the `240` OD pairs on `smallGridDigraph`.
-/
def smallGridRoutes (m : SmallGridOdPair) :
    Finset (TauCeti.ArrowWalk smallGridDigraph.AdjHom m.1.1 m.1.2) :=
  {manhattanGridWalk m.1.1 m.1.2}
/-- Free-flow link travel-time vector `ν_e = 36` seconds (`400` m at `40` km/h) across all `48`
directed links of `smallGridDigraph`. -/
def smallGridFreeFlow : LinkArc smallGridDigraph → ℝ := fun _ ↦ 36
/-- Definitional unfolding of `smallGridFreeFlow`. -/
lemma smallGridFreeFlow_def : smallGridFreeFlow = fun _ : LinkArc smallGridDigraph ↦ (36 : ℝ) :=
  rfl
/-- Uniform normalized OD (NOD) trip distribution `η_m = 1 / 240` across all `240` OD pairs of
`smallGridDigraph`. -/
noncomputable def smallGridUniformNod : SmallGridOdPair → ℝ := fun _ ↦ 1 / 240
/-- Definitional unfolding of `smallGridUniformNod`. -/
lemma smallGridUniformNod_def : smallGridUniformNod = fun _ : SmallGridOdPair ↦ (1 / 240 : ℝ) :=
  rfl
/-- Every OD pair receives strictly positive weight under `smallGridUniformNod`. -/
theorem smallGridUniformNod_pos (m : SmallGridOdPair) : 0 < smallGridUniformNod m := by
  rw [smallGridUniformNod_def]; norm_num
/-- `smallGridUniformNod` sums to `1` across all `240` distinct ordered OD pairs. -/
theorem sum_smallGridUniformNod : ∑ m : SmallGridOdPair, smallGridUniformNod m = 1 := by
  simp only [smallGridUniformNod_def, Finset.sum_const, Finset.card_univ, card_smallGridOdPair,
    nsmul_eq_mul]
  norm_num

/-- Under free-flow travel times `ν_e = 36` s and congestion cap `d = 3` (`108` s per link), every
Manhattan route on `smallGridDigraph` has congested travel time at most `648` s, strictly below the
one-hour time frame `Δ = 3600` s. -/
theorem routeTravelTime_smallGrid_congested_lt (u v : SmallGridNode) :
    routeTravelTime smallGridDigraph ((3 : ℝ) • smallGridFreeFlow) (manhattanGridWalk u v) <
      3600 := by
  have hlink : ∀ e : LinkArc smallGridDigraph, ((3 : ℝ) • smallGridFreeFlow) e ≤ 108 := fun _ ↦ by
    rw [Pi.smul_apply, smallGridFreeFlow_def, smul_eq_mul]; norm_num
  have hle := routeTravelTime_le_length_mul smallGridDigraph hlink (manhattanGridWalk u v)
  have hlen : ((manhattanGridWalk u v).length : ℝ) ≤ 6 :=
    Nat.cast_le.mpr (length_manhattanGridWalk_le_six u v)
  linarith

/-- Concrete Bureau of Public Roads (BPR) quartic congestion supply operator mapping an OD demand
vector `X : SmallGridOdPair → ℝ` to experienced link travel times on `smallGridDigraph`. -/
noncomputable def smallGridBprSupply (X : SmallGridOdPair → ℝ) : LinkArc smallGridDigraph → ℝ :=
  fun e ↦ 36 * (1 + (0.15 : ℝ) *
    (∑ m : SmallGridOdPair,
      if e ∈ walkLinks smallGridDigraph (manhattanGridWalk m.1.1 m.1.2) then
        max 0 (X m) / 1000
      else 0) ^ 4)
/-- Definitional unfolding of `smallGridBprSupply`. -/
lemma smallGridBprSupply_def (X : SmallGridOdPair → ℝ) :
    smallGridBprSupply X =
      fun e ↦ 36 * (1 + (0.15 : ℝ) *
        (∑ m : SmallGridOdPair,
          if e ∈ walkLinks smallGridDigraph (manhattanGridWalk m.1.1 m.1.2) then
            max 0 (X m) / 1000
          else 0) ^ 4) := rfl
/-- `smallGridBprSupply` always produces link travel times bounded below by the free-flow travel
time `smallGridFreeFlow` (`36` s). -/
theorem le_smallGridBprSupply (X : SmallGridOdPair → ℝ) :
    smallGridFreeFlow ≤ smallGridBprSupply X := fun e ↦ by
  rw [smallGridFreeFlow_def, smallGridBprSupply_def]; dsimp only
  have hpow : 0 ≤ (∑ m : SmallGridOdPair,
      if e ∈ walkLinks smallGridDigraph (manhattanGridWalk m.1.1 m.1.2) then
        max 0 (X m) / 1000
      else 0) ^ 4 := by positivity
  linarith

private lemma continuous_sum_finset_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a u ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Global continuity of the BPR congestion supply operator `smallGridBprSupply`. -/
theorem continuous_smallGridBprSupply : Continuous smallGridBprSupply := by
  refine continuous_pi fun e ↦ ?_
  have hsum : Continuous (fun X : SmallGridOdPair → ℝ ↦
      ∑ m : SmallGridOdPair,
        if e ∈ walkLinks smallGridDigraph (manhattanGridWalk m.1.1 m.1.2) then
          max 0 (X m) / 1000
        else 0) :=
    continuous_sum_finset_real Finset.univ fun m _ ↦ by
      by_cases hm : e ∈ walkLinks smallGridDigraph (manhattanGridWalk m.1.1 m.1.2)
      · simp only [hm, ↓reduceIte]; exact (continuous_const.max (continuous_apply m)).div_const 1000
      · simp only [hm, ↓reduceIte]; exact continuous_const
  exact continuous_const.mul (continuous_const.add (continuous_const.mul (hsum.pow 4)))

/-- For every link travel-time vector `τ ∈ Set.Icc smallGridFreeFlow (3 • smallGridFreeFlow)`,
`expectedSensorHits` under `smallGridUniformNod` and all-link sensor coverage (`id`) is strictly
positive. -/
theorem expectedSensorHits_smallGrid_pos (γ : ℝ) {τ : LinkArc smallGridDigraph → ℝ}
    (hτ : τ ∈ Set.Icc smallGridFreeFlow ((3 : ℝ) • smallGridFreeFlow)) :
    0 < expectedSensorHits smallGridUniformNod
      (networkAssignmentMatrix smallGridDigraph Subtype.val id smallGridRoutes γ 3600 τ) := by
  let m₀ : SmallGridOdPair :=
    ⟨(((0 : Fin 4), (0 : Fin 4)), ((0 : Fin 4), (1 : Fin 4))), by rw [mem_smallGridOdPairs]; decide⟩
  obtain ⟨k₀, hk₀⟩ := exists_mem_walkLinks_manhattanGridWalk_of_ne (mem_smallGridOdPairs.mp m₀.2)
  exact expectedSensorHits_networkAssignmentMatrix_pos_on_Icc smallGridDigraph Subtype.val id
    smallGridRoutes γ (fun _ ↦ by rw [smallGridFreeFlow_def]; norm_num) (by norm_num)
    (fun m ↦ (smallGridUniformNod_pos m).le)
    ⟨m₀, k₀, manhattanGridWalk m₀.1.1 m₀.1.2, Finset.mem_singleton_self _,
      smallGridUniformNod_pos m₀, hk₀, routeTravelTime_smallGrid_congested_lt m₀.1.1 m₀.1.2⟩
    τ hτ

/-- **Joint Intended-Domain Equilibrium Theorem on the $4 \times 4$ Synthetic Grid Network**:
simultaneously establishes on `smallGridDigraph` (`16` junctions, `48` sensor-equipped links,
`240` distinct ordered OD pairs, one-hour frame `Δ = 3600` s, regularization weight `lam = 1`,
demand box `[0, 500]`, free-flow travel times `ν = 36` s, congestion cap `d = 3`, and BPR supply
`smallGridBprSupply`):
1. exact network cardinalities (`16` nodes, `48` directed links, `240` OD pairs);
2. strict positivity and unit-simplex normalization of `smallGridUniformNod`;
3. uniform positivity of `expectedSensorHits` and unique `thirdOptObjective` optimality of
   `networkDemandOperator` across `Set.Icc smallGridFreeFlow (3 • smallGridFreeFlow)`;
4. existence of a Brouwer equilibrium travel-time vector
   `τStar ∈ Set.Icc smallGridFreeFlow (3 • smallGridFreeFlow)` across all `48` links that is fixed
   by both `clampedFixedPointMap` and `steffensenAlgorithm` with zero `minErr`. -/
theorem exists_smallGrid_end_to_end_equilibrium :
    let uMax : SmallGridOdPair → ℝ := fun _ ↦ 500
    let cObs : LinkArc smallGridDigraph → ℝ := fun _ ↦ 300
    let G := networkDemandOperator smallGridDigraph Subtype.val id smallGridRoutes (-0.1) 3600 1 0
      uMax cObs smallGridUniformNod
    (Fintype.card SmallGridNode = 16 ∧
      Fintype.card (LinkArc smallGridDigraph) = 48 ∧
      Fintype.card SmallGridOdPair = 240) ∧
    ((∀ m : SmallGridOdPair, 0 < smallGridUniformNod m) ∧
      ∑ m : SmallGridOdPair, smallGridUniformNod m = 1) ∧
    (∀ τ ∈ Set.Icc smallGridFreeFlow ((3 : ℝ) • smallGridFreeFlow),
      let A := networkAssignmentMatrix smallGridDigraph Subtype.val id smallGridRoutes (-0.1) 3600 τ
      0 < expectedSensorHits smallGridUniformNod A ∧ 0 ≤ G τ ∧
      ∀ X : SmallGridOdPair → ℝ,
        (X ∈ Set.Icc 0 uMax ∧
          IsMinOn (thirdOptObjective 1 A cObs (initialOdDemand cObs smallGridUniformNod A))
            (Set.Icc 0 uMax) X) ↔ X = G τ) ∧
    ∃ τStar ∈ Set.Icc smallGridFreeFlow ((3 : ℝ) • smallGridFreeFlow),
      Function.IsFixedPt (clampedFixedPointMap (smallGridBprSupply ∘ G) smallGridFreeFlow 3) τStar ∧
      steffensenAlgorithm (smallGridBprSupply ∘ G) smallGridFreeFlow 3 τStar 10 = τStar ∧
      (steffensenRun (clampedFixedPointMap (smallGridBprSupply ∘ G) smallGridFreeFlow 3)
        smallGridFreeFlow 3 τStar 10).minErr = (0 : ℝ) := by
  intro uMax cObs G
  have hlu : (0 : SmallGridOdPair → ℝ) ≤ uMax := fun _ ↦ by norm_num
  have hν : ∀ e : LinkArc smallGridDigraph, 0 ≤ smallGridFreeFlow e := fun _ ↦ by
    rw [smallGridFreeFlow_def]; norm_num
  refine ⟨⟨card_smallGridNode, card_linkArc_smallGridDigraph, card_smallGridOdPair⟩,
    ⟨smallGridUniformNod_pos, sum_smallGridUniformNod⟩,
    fun τ hτ ↦ ⟨expectedSensorHits_smallGrid_pos (-0.1) hτ,
      networkDemandOperator_nonneg smallGridDigraph Subtype.val id smallGridRoutes (-0.1) 3600 1
        le_rfl cObs smallGridUniformNod τ,
      isMinOn_thirdOptObjective_iff_eq_networkDemandOperator smallGridDigraph Subtype.val id
        smallGridRoutes (-0.1) 3600 one_ne_zero hlu cObs smallGridUniformNod τ⟩,
    ?_⟩
  obtain ⟨τStar, hmem, hfp⟩ := exists_supply_demand_clamped_equilibrium smallGridDigraph
    Subtype.val id smallGridRoutes (-0.1) (by norm_num) one_ne_zero hlu cObs
    smallGridUniformNod hν (by norm_num)
    (fun τ hτ ↦ (expectedSensorHits_smallGrid_pos (-0.1) hτ).ne')
    continuous_smallGridBprSupply.continuousOn
  obtain ⟨e₀⟩ := Fintype.card_pos_iff.mp (by rw [card_linkArc_smallGridDigraph]; decide)
  have hτ_ne : τStar ≠ 0 := fun h0 ↦ by
    have h36 := hmem.1 e₀; rw [smallGridFreeFlow_def, h0] at h36; norm_num at h36
  exact ⟨τStar, hmem, hfp, steffensenAlgorithm_of_isFixedPt hmem hfp.eq 10,
    minErr_steffensenRun_of_isFixedPt hmem hτ_ne hfp.eq (by decide)⟩

end SmallGridEquilibrium

end Papers.arxiv_2210_17315
