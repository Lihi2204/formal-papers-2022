module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando H. C. Dias, David Rey, "Aircraft
   Conflict Resolution with Trajectory Recovery Using Mixed-Integer Programming",
   arXiv:2203.11990v1, https://arxiv.org/abs/2203.11990. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_11990.TrajectoryRecovery

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Penalty-Based Iterative Algorithm, Sensitivity Trade-Offs, and Circle Problem Geometry
(`arXiv:2203.11990v1`, Sections 2.4 & 3)

Formalizes the penalty-based two-stage iterative conflict resolution and trajectory recovery
algorithm of Fernando H. C. Dias and David Rey, *Aircraft Conflict Resolution with Trajectory
Recovery Using Mixed-Integer Programming* (`arXiv:2203.11990v1`), Section 2.4, together with the
sensitivity-analysis trade-off laws (Section 3.3) and Circle Problem (CP-N) benchmark geometry
(Sections 3.1 & 3.4):
* per-aircraft total cost `TC_i` (`totalCost`), fleet total cost (`fleetTotalCost`), anticipated
  recovery penalty `r_i` (`recoveryPenalty`), penalized Stage 1 objective decompositions, and
  iteration cost difference `ΔTC` (`deltaTotalCost`);
* sensitivity-analysis metrics `Σ_d` (`totalDeviationSq`) and `Σ_t` (`totalRecoveryTimeSq`), the
  exact `w = 1 / 2` decomposition of `fleetTotalCost`, and variational comparative-statics
  monotonicity laws (`minimizer_manoeuvre_count_antitone_lamF`,
  `minimizer_recoveryTimeSq_antitone_lamT`);
* Algorithm 1 iteration state (`AlgorithmIteration`), penalty update (`nextPenalty`), convergence
  predicate (`isConverged`), full-horizon separation invariant
  (`algorithmIteration_full_horizon_separated`), and intended-domain joint witness
  (`witnessAlgorithmIteration`);
* Circle Problem (`CP-N`) benchmark construction (`circleProblemAircraft`), proving simultaneous
  origin collision at `t = R / v̂`, exact initial conflict count `N (N - 1) / 2`
  (`circleProblem_all_pairs_initiallyInConflict`, `circleProblem_conflict_count`), and minimum
  manoeuvre count `N - 1` (`circleProblem_min_manoeuvres`).

## Main declarations

* `Papers.arxiv_2203_11990.totalCost`, `Papers.arxiv_2203_11990.fleetTotalCost`,
  `Papers.arxiv_2203_11990.recoveryPenalty`, `Papers.arxiv_2203_11990.deltaTotalCost`,
  `Papers.arxiv_2203_11990.totalCost_eq_avoidance_add_time`,
  `Papers.arxiv_2203_11990.totalCost_eq_recoveryPenalty_add_control`,
  `Papers.arxiv_2203_11990.avoidanceObjective_eq_unpenalized_add_penalty`,
  `Papers.arxiv_2203_11990.firstIteration_zero_penalty_eq_naive`,
  `Papers.arxiv_2203_11990.avoidanceObjective_mono_penalty`: total cost, recovery penalty, and
  penalized Stage 1 objective identities.
* `Papers.arxiv_2203_11990.totalDeviationSq`,
  `Papers.arxiv_2203_11990.totalRecoveryTimeSq`,
  `Papers.arxiv_2203_11990.fleetTotalCost_half_weight`,
  `Papers.arxiv_2203_11990.minimizer_manoeuvre_count_antitone_lamF`,
  `Papers.arxiv_2203_11990.minimizer_recoveryTimeSq_antitone_lamT`: Section 3.3 sensitivity
  metrics and variational comparative statics in `λ_f` and `λ_t`.
* `Papers.arxiv_2203_11990.AlgorithmIteration`,
  `Papers.arxiv_2203_11990.nextPenalty`, `Papers.arxiv_2203_11990.isConverged`,
  `Papers.arxiv_2203_11990.algorithmIteration_full_horizon_separated`,
  `Papers.arxiv_2203_11990.witnessAlgorithmIteration`: Algorithm 1 state, full-horizon
  separation invariant, and joint intended-domain witness.
* `Papers.arxiv_2203_11990.circleProblemAircraft`,
  `Papers.arxiv_2203_11990.circleProblem_reaches_origin`,
  `Papers.arxiv_2203_11990.circleProblem_all_pairs_collide`,
  `Papers.arxiv_2203_11990.circleProblem_all_pairs_initiallyInConflict`,
  `Papers.arxiv_2203_11990.circleProblem_conflict_count`,
  `Papers.arxiv_2203_11990.circleProblem_min_manoeuvres`: Circle Problem (`CP-N`) benchmark
  theorems.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2203.11990v1`, Sections 2.4
and 3):
* Section 2.4, Eqs. `\eqref{totalcost}`, `\eqref{eq:recovery}`, `\eqref{total}`,
  `\eqref{deltatc}`, Algorithm :
  `totalCost`, `fleetTotalCost`, `recoveryPenalty`, `deltaTotalCost`, `AlgorithmIteration`,
  `nextPenalty`, `isConverged`, `algorithmIteration_full_horizon_separated`,
  `firstIteration_zero_penalty_eq_naive`, `witnessAlgorithmIteration`.
* Section 3.3, Figures  and :
  `totalDeviationSq`, `totalRecoveryTimeSq`, `fleetTotalCost_half_weight`,
  `minimizer_manoeuvre_count_antitone_lamF`, `minimizer_recoveryTimeSq_antitone_lamT`.
* Sections 3.1 & 3.4, Figure , Table :
  `circleProblemAircraft`, `circleProblem_reaches_origin`,
  `circleProblem_all_pairs_initiallyInConflict`, `circleProblem_conflict_count`,
  `circleProblem_min_manoeuvres`.

## Formalization Notes

None in Section 2.4 or Section 3 beyond the repaired Model 1 and Model 2 feasibility predicates
imported from Sections 2.2–2.3 (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2203_11990

open EuclideanGeometry

/-! ### Total cost, recovery penalty, and penalized avoidance objective (Section 2.4) -/

/-- Combined per-aircraft total cost `TC_i = (1 - w)(1 - q_i)² + w θ_i² + λ_f f_i + λ_t t_i²`. -/
def totalCost (w lamF lamT : ℝ) (u : AvoidanceControl) (f : Bool) (tRec : ℝ) : ℝ :=
  (1 - w) * (1 - u.speedRate) ^ 2 + w * u.headingDev ^ 2 +
    lamF * (if f then 1 else 0) + lamT * tRec ^ 2

/-- Definitional unfolding of `totalCost`. -/
theorem totalCost_def (w lamF lamT : ℝ) (u : AvoidanceControl) (f : Bool) (tRec : ℝ) :
    totalCost w lamF lamT u f tRec =
      (1 - w) * (1 - u.speedRate) ^ 2 + w * u.headingDev ^ 2 +
        lamF * (if f then 1 else 0) + lamT * tRec ^ 2 := by rfl

@[simp, grind =]
theorem totalCost_nominal_false_zero (w lamF lamT : ℝ) :
    totalCost w lamF lamT AvoidanceControl.nominal false 0 = 0 := by
  simp [totalCost_def]

/-- Fleet total cost `∑_{i ∈ A} TC_i`. -/
def fleetTotalCost {ι : Type*} [Fintype ι] (w lamF lamT : ℝ)
    (u : ι → AvoidanceControl) (f : ι → Bool) (tRec : ι → ℝ) : ℝ :=
  ∑ i : ι, totalCost w lamF lamT (u i) (f i) (tRec i)

/-- Definitional unfolding of `fleetTotalCost`. -/
theorem fleetTotalCost_def {ι : Type*} [Fintype ι] (w lamF lamT : ℝ)
    (u : ι → AvoidanceControl) (f : ι → Bool) (tRec : ι → ℝ) :
    fleetTotalCost w lamF lamT u f tRec =
      ∑ i : ι, totalCost w lamF lamT (u i) (f i) (tRec i) := by rfl

/-- Anticipated recovery penalty `r_i = (1 - w)(1 - q_i*)² + w (θ_i*)² + λ_t t_i²`. -/
def recoveryPenalty (w lamT : ℝ) (u : AvoidanceControl) (tRec : ℝ) : ℝ :=
  (1 - w) * (1 - u.speedRate) ^ 2 + w * u.headingDev ^ 2 + lamT * tRec ^ 2

/-- Definitional unfolding of `recoveryPenalty`. -/
theorem recoveryPenalty_def (w lamT : ℝ) (u : AvoidanceControl) (tRec : ℝ) :
    recoveryPenalty w lamT u tRec =
      (1 - w) * (1 - u.speedRate) ^ 2 + w * u.headingDev ^ 2 + lamT * tRec ^ 2 := by rfl

@[simp, grind =]
theorem recoveryPenalty_nominal_zero (w lamT : ℝ) :
    recoveryPenalty w lamT AvoidanceControl.nominal 0 = 0 := by
  simp [recoveryPenalty_def]

/-- Iteration total-cost variation `ΔTC = ∑_{i ∈ A} (TC_i^n - TC_i^{n-1})`. -/
def deltaTotalCost {ι : Type*} [Fintype ι] (tcCurr tcPrev : ι → ℝ) : ℝ :=
  ∑ i : ι, (tcCurr i - tcPrev i)

/-- Definitional unfolding of `deltaTotalCost`. -/
theorem deltaTotalCost_def {ι : Type*} [Fintype ι] (tcCurr tcPrev : ι → ℝ) :
    deltaTotalCost tcCurr tcPrev = ∑ i : ι, (tcCurr i - tcPrev i) := by rfl

@[simp, grind =]
theorem deltaTotalCost_self {ι : Type*} [Fintype ι] (tc : ι → ℝ) :
    deltaTotalCost tc tc = 0 := by
  simp [deltaTotalCost_def]

/-- Exact decomposition `TC_i = a_i + λ_t t_i²` linking `totalCost` and `avoidanceAircraftCost`. -/
theorem totalCost_eq_avoidance_add_time (w lamF lamT : ℝ) (u : AvoidanceControl) (f : Bool)
    (tRec : ℝ) :
    totalCost w lamF lamT u f tRec =
      avoidanceAircraftCost w lamF u f + lamT * tRec ^ 2 := by
  rw [totalCost_def, avoidanceAircraftCost_def]
  ring

/-- Exact decomposition `TC_i = r_i + λ_f f_i` linking `totalCost` and `recoveryPenalty`. -/
theorem totalCost_eq_recoveryPenalty_add_control (w lamF lamT : ℝ) (u : AvoidanceControl)
    (f : Bool) (tRec : ℝ) :
    totalCost w lamF lamT u f tRec =
      recoveryPenalty w lamT u tRec + lamF * (if f then 1 else 0) := by
  rw [totalCost_def, recoveryPenalty_def]
  ring

/-- Nonnegativity of `r_i` for `w ∈ [0, 1]` and `λ_t ≥ 0`. -/
theorem recoveryPenalty_nonneg {w lamT : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hlamT : 0 ≤ lamT)
    (u : AvoidanceControl) (tRec : ℝ) :
    0 ≤ recoveryPenalty w lamT u tRec := by
  rw [recoveryPenalty_def]
  have h1 : 0 ≤ (1 - w) * (1 - u.speedRate) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ w * u.headingDev ^ 2 := mul_nonneg hw0 (sq_nonneg _)
  have h3 : 0 ≤ lamT * tRec ^ 2 := mul_nonneg hlamT (sq_nonneg _)
  linarith

/-- Nonnegativity of `TC_i` for `w ∈ [0, 1]`, `λ_f ≥ 0`, and `λ_t ≥ 0`. -/
theorem totalCost_nonneg {w lamF lamT : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hlamF : 0 ≤ lamF) (hlamT : 0 ≤ lamT) (u : AvoidanceControl) (f : Bool) (tRec : ℝ) :
    0 ≤ totalCost w lamF lamT u f tRec := by
  rw [totalCost_eq_avoidance_add_time]
  exact add_nonneg (avoidanceAircraftCost_nonneg hw0 hw1 hlamF u f)
    (mul_nonneg hlamT (sq_nonneg _))

/-- Monotonicity of `TC_i` in the control-cost weight `λ_f`. -/
theorem totalCost_mono_lamF {w lamF1 lamF2 lamT : ℝ} (hlam : lamF1 ≤ lamF2)
    (u : AvoidanceControl) (f : Bool) (tRec : ℝ) :
    totalCost w lamF1 lamT u f tRec ≤ totalCost w lamF2 lamT u f tRec := by
  rw [totalCost_def, totalCost_def]
  cases f
  · simp
  · simp; linarith

/-- Monotonicity of `TC_i` in the recovery-time weight `λ_t`. -/
theorem totalCost_mono_lamT {w lamF lamT1 lamT2 : ℝ} (hlam : lamT1 ≤ lamT2)
    (u : AvoidanceControl) (f : Bool) (tRec : ℝ) :
    totalCost w lamF lamT1 u f tRec ≤ totalCost w lamF lamT2 u f tRec := by
  rw [totalCost_def, totalCost_def]
  nlinarith [sq_nonneg tRec]

/-- Exact decomposition of the penalized avoidance objective into the unpenalized Stage 1
objective plus the weighted recovery penalty `∑_i r_i f_i`. -/
theorem avoidanceObjective_eq_unpenalized_add_penalty {ι : Type*} [Fintype ι]
    (w lamF : ℝ) (r : ι → ℝ) (u : ι → AvoidanceControl) (f : ι → Bool) :
    avoidanceObjective w lamF r u f =
      avoidanceObjective w lamF (fun _ ↦ 0) u f +
        ∑ i : ι, r i * (if f i then 1 else 0) := by
  rw [avoidanceObjective_def, avoidanceObjective_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [avoidanceAircraftCost_def, avoidanceAircraftCost_def]
  ring

/-- The penalized avoidance objective equals the unpenalized Model 1 objective at iteration 1
when `r_i = 0` (matching Section 3.1's observation that iteration 1 coincides with Exact Naive). -/
theorem firstIteration_zero_penalty_eq_naive {ι : Type*} [Fintype ι]
    (w lamF : ℝ) (u : ι → AvoidanceControl) (f : ι → Bool) :
    avoidanceObjective w lamF (fun _ ↦ 0) u f =
      ∑ i : ι, avoidanceAircraftCost w lamF (u i) (f i) := by
  rw [avoidanceObjective_def]
  simp only [add_zero]

/-- Monotonicity of the penalized avoidance objective in the recovery penalty vector `r`. -/
theorem avoidanceObjective_mono_penalty {ι : Type*} [Fintype ι] (w lamF : ℝ)
    {r1 r2 : ι → ℝ} (hr : ∀ i, r1 i ≤ r2 i)
    (u : ι → AvoidanceControl) (f : ι → Bool) :
    avoidanceObjective w lamF r1 u f ≤ avoidanceObjective w lamF r2 u f := by
  rw [avoidanceObjective_eq_unpenalized_add_penalty w lamF r1,
    avoidanceObjective_eq_unpenalized_add_penalty w lamF r2]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
  cases f i
  · simp
  · simp [hr i]

/-- Algebraic equivalence `ΔTC = ∑ TC_i^n - ∑ TC_i^{n-1}`. -/
theorem deltaTotalCost_eq_sub {ι : Type*} [Fintype ι] (tcCurr tcPrev : ι → ℝ) :
    deltaTotalCost tcCurr tcPrev = (∑ i : ι, tcCurr i) - (∑ i : ι, tcPrev i) := by
  rw [deltaTotalCost_def, Finset.sum_sub_distrib]

/-! ### Sensitivity-analysis metrics `Σ_d`, `Σ_t` and comparative statics (Section 3.3) -/

/-- Total unweighted speed-and-heading squared deviation `Σ_d = ∑_i ((1 - q_i)² + θ_i²)`. -/
def totalDeviationSq {ι : Type*} [Fintype ι] (u : ι → AvoidanceControl) : ℝ :=
  ∑ i : ι, ((1 - (u i).speedRate) ^ 2 + (u i).headingDev ^ 2)

/-- Total squared recovery time `Σ_t = ∑_i t_i²`. -/
def totalRecoveryTimeSq {ι : Type*} [Fintype ι] (tRec : ι → ℝ) : ℝ :=
  ∑ i : ι, (tRec i) ^ 2

/-- Definitional unfolding of `totalDeviationSq`. -/
theorem totalDeviationSq_def {ι : Type*} [Fintype ι] (u : ι → AvoidanceControl) :
    totalDeviationSq u = ∑ i : ι, ((1 - (u i).speedRate) ^ 2 + (u i).headingDev ^ 2) := by rfl

/-- Definitional unfolding of `totalRecoveryTimeSq`. -/
theorem totalRecoveryTimeSq_def {ι : Type*} [Fintype ι] (tRec : ι → ℝ) :
    totalRecoveryTimeSq tRec = ∑ i : ι, (tRec i) ^ 2 := by rfl

/-- At equal speed/heading trade-off weight `w = 1 / 2` (Section 3.3), `fleetTotalCost` decomposes
into `(1 / 2) Σ_d + λ_f ∑ f_i + λ_t Σ_t`. -/
theorem fleetTotalCost_half_weight {ι : Type*} [Fintype ι] (lamF lamT : ℝ)
    (u : ι → AvoidanceControl) (f : ι → Bool) (tRec : ι → ℝ) :
    fleetTotalCost (1 / 2) lamF lamT u f tRec =
      (1 / 2) * totalDeviationSq u +
        lamF * (∑ i : ι, if f i then (1 : ℝ) else 0) +
        lamT * totalRecoveryTimeSq tRec := by
  rw [fleetTotalCost_def, totalDeviationSq_def, totalRecoveryTimeSq_def, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [totalCost_def]
  ring

/-- Comparative statics in `λ_f` (Section 3.3): if `(u₁, f₁, t₁)` minimizes `fleetTotalCost` at
`λ_{f,1}` and `(u₂, f₂, t₂)` minimizes `fleetTotalCost` at `λ_{f,2}` over the same feasible
decision set with `λ_{f,1} < λ_{f,2}`, then `∑ f_{2,i} ≤ ∑ f_{1,i}`. -/
theorem minimizer_manoeuvre_count_antitone_lamF {ι : Type*} [Fintype ι]
    {w lamF1 lamF2 lamT : ℝ} (hlt : lamF1 < lamF2)
    {u1 u2 : ι → AvoidanceControl} {f1 f2 : ι → Bool} {t1 t2 : ι → ℝ}
    (hopt1 : fleetTotalCost w lamF1 lamT u1 f1 t1 ≤ fleetTotalCost w lamF1 lamT u2 f2 t2)
    (hopt2 : fleetTotalCost w lamF2 lamT u2 f2 t2 ≤ fleetTotalCost w lamF2 lamT u1 f1 t1) :
    (∑ i : ι, if f2 i then (1 : ℝ) else 0) ≤ ∑ i : ι, if f1 i then (1 : ℝ) else 0 := by
  have hdiff : ∀ (u : ι → AvoidanceControl) (f : ι → Bool) (t : ι → ℝ),
      fleetTotalCost w lamF2 lamT u f t - fleetTotalCost w lamF1 lamT u f t =
        (lamF2 - lamF1) * ∑ i : ι, if f i then (1 : ℝ) else 0 := by
    intro u f t
    rw [fleetTotalCost_def, fleetTotalCost_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [totalCost_def, totalCost_def]; ring
  have h1 := hdiff u1 f1 t1
  have h2 := hdiff u2 f2 t2
  have hprod : (lamF2 - lamF1) * (∑ i : ι, if f2 i then (1 : ℝ) else 0) ≤
      (lamF2 - lamF1) * ∑ i : ι, if f1 i then (1 : ℝ) else 0 := by linarith
  exact le_of_mul_le_mul_left hprod (sub_pos.mpr hlt)

/-- Comparative statics in `λ_t` (Section 3.3): if `(u₁, f₁, t₁)` minimizes `fleetTotalCost` at
`λ_{t,1}` and `(u₂, f₂, t₂)` minimizes `fleetTotalCost` at `λ_{t,2}` over the same feasible
decision set with `λ_{t,1} < λ_{t,2}`, then `Σ_t(t₂) ≤ Σ_t(t₁)`. -/
theorem minimizer_recoveryTimeSq_antitone_lamT {ι : Type*} [Fintype ι]
    {w lamF lamT1 lamT2 : ℝ} (hlt : lamT1 < lamT2)
    {u1 u2 : ι → AvoidanceControl} {f1 f2 : ι → Bool} {t1 t2 : ι → ℝ}
    (hopt1 : fleetTotalCost w lamF lamT1 u1 f1 t1 ≤ fleetTotalCost w lamF lamT1 u2 f2 t2)
    (hopt2 : fleetTotalCost w lamF lamT2 u2 f2 t2 ≤ fleetTotalCost w lamF lamT2 u1 f1 t1) :
    totalRecoveryTimeSq t2 ≤ totalRecoveryTimeSq t1 := by
  have hdiff : ∀ (u : ι → AvoidanceControl) (f : ι → Bool) (t : ι → ℝ),
      fleetTotalCost w lamF lamT2 u f t - fleetTotalCost w lamF lamT1 u f t =
        (lamT2 - lamT1) * totalRecoveryTimeSq t := by
    intro u f t
    rw [fleetTotalCost_def, fleetTotalCost_def, totalRecoveryTimeSq_def, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [totalCost_def, totalCost_def]; ring
  have h1 := hdiff u1 f1 t1
  have h2 := hdiff u2 f2 t2
  have hprod : (lamT2 - lamT1) * totalRecoveryTimeSq t2 ≤
      (lamT2 - lamT1) * totalRecoveryTimeSq t1 := by linarith
  exact le_of_mul_le_mul_left hprod (sub_pos.mpr hlt)

/-! ### Algorithm 1 iteration structure and full-horizon soundness invariant -/

/-- A single iteration state of Algorithm 1 combining a Stage 1 avoidance solution `(u, f, z)` and
a Stage 2 recovery solution `(rho, alpha, beta)` together with the current penalty vector `r`. -/
structure AlgorithmIteration (n K : ℕ) where
  /-- Current anticipated recovery penalty vector `r_i`. -/
  penalty : Fin n → ℝ
  /-- Stage 1 continuous avoidance controls `(q_i, θ_i)`. -/
  control : Fin n → AvoidanceControl
  /-- Stage 1 binary manoeuvre-control variables `f_i`. -/
  manoeuvre : Fin n → Bool
  /-- Stage 1 binary disjunctive separation branches `z_{ij}`. -/
  branch : Fin n → Fin n → Bool
  /-- Stage 2 one-hot recovery period assignment `ρ_{im}`. -/
  recoveryAssign : Fin n → Fin K → Bool
  /-- Stage 2 binary ordering indicator `α_{ij}` (`t_i < t_j`). -/
  orderAlpha : Fin n → Fin n → Bool
  /-- Stage 2 binary ordering indicator `β_{ij}` (`t_i > t_j`). -/
  orderBeta : Fin n → Fin n → Bool

/-- Penalty update rule of Algorithm 1: computes the next anticipated recovery penalty vector
`r_i^{next} = w θ_i² + (1 - w)(1 - q_i)² + λ_t t_i²` from `assignedRecoveryTime`. -/
def nextPenalty {n K : ℕ} (w lamT eps : ℝ) (st : AlgorithmIteration n K) : Fin n → ℝ :=
  fun i ↦ recoveryPenalty w lamT (st.control i) (assignedRecoveryTime eps (st.recoveryAssign i))

/-- Definitional unfolding of `nextPenalty`. -/
theorem nextPenalty_def {n K : ℕ} (w lamT eps : ℝ) (st : AlgorithmIteration n K) (i : Fin n) :
    nextPenalty w lamT eps st i =
      recoveryPenalty w lamT (st.control i) (assignedRecoveryTime eps (st.recoveryAssign i)) := by
  rfl

/-- Convergence predicate of Algorithm 1: `ΔTC ≤ tol`. -/
def isConverged {n : ℕ} (tcCurr tcPrev : Fin n → ℝ) (tol : ℝ) : Prop :=
  deltaTotalCost tcCurr tcPrev ≤ tol

/-- Definitional unfolding of `isConverged`. -/
theorem isConverged_def {n : ℕ} (tcCurr tcPrev : Fin n → ℝ) (tol : ℝ) :
    isConverged tcCurr tcPrev tol = (deltaTotalCost tcCurr tcPrev ≤ tol) := by rfl

@[simp, grind =]
theorem isConverged_iff {n : ℕ} (tcCurr tcPrev : Fin n → ℝ) (tol : ℝ) :
    isConverged tcCurr tcPrev tol ↔ deltaTotalCost tcCurr tcPrev ≤ tol := by rfl

/-- Whenever the fleet total cost decreases between iterations (`∑ TC^n ≤ ∑ TC^{n-1}`), the
signed difference `ΔTC = ∑ (TC_i^n - TC_i^{n-1})` is nonpositive. -/
theorem deltaTotalCost_nonpos_of_cost_decrease {ι : Type*} [Fintype ι]
    {tcCurr tcPrev : ι → ℝ} (hdec : (∑ i : ι, tcCurr i) ≤ ∑ i : ι, tcPrev i) :
    deltaTotalCost tcCurr tcPrev ≤ 0 := by
  rw [deltaTotalCost_eq_sub]
  linarith

/-- Soundness invariant of Algorithm 1: every iteration state whose Stage 1 decision satisfies
Model 1 and whose Stage 2 decision satisfies repaired Model 2 produces full piecewise linear
trajectories `fullTrajectory` that remain horizontally separated by at least `d` for all `t ≥ 0`
and all distinct pairs `i < j`. -/
theorem algorithmIteration_full_horizon_separated {n K : ℕ}
    {aircraft : Fin n → Aircraft} {bounds : Fin n → AvoidanceBounds}
    {d eps : ℝ} {st : AlgorithmIteration n K}
    (hd : 0 < d) (heps : 0 < eps)
    (hinit : ∀ i j : Fin n, i < j → d < ‖relInitialPos (aircraft i) (aircraft j)‖)
    (h1 : AvoidanceModel1Feasible aircraft bounds d st.control st.manoeuvre st.branch)
    (h2 : RecoveryModel2Feasible aircraft st.control d eps st.recoveryAssign
      st.orderAlpha st.orderBeta) :
    ∀ i j : Fin n, i < j → ∀ t : ℝ, 0 ≤ t →
      d ≤ ‖fullTrajectory (aircraft i) (st.control i)
            (assignedRecoveryTime eps (st.recoveryAssign i)) t -
          fullTrajectory (aircraft j) (st.control j)
            (assignedRecoveryTime eps (st.recoveryAssign j)) t‖ := by
  have hAA := avoidanceModel1_all_pairs_separated hd hinit h1
  exact recoveryModel2_full_horizon_separated (le_of_lt hd) heps hAA h2

/-- Intended-domain inhabitation witness for `AlgorithmIteration`: on the head-on colliding pair
of `witnessHeadOnTwoStageResolution`, the initial `r = 0` iteration state jointly satisfies
`AvoidanceModel1Feasible` and `RecoveryModel2Feasible`, yields strictly positive recovery penalty
for the manoeuvring aircraft `0` and zero recovery penalty for the nominal aircraft `1`, and
maintains full-horizon separation `≥ 5` on `[0, ∞)`. -/
theorem witnessAlgorithmIteration :
    let a0 : Aircraft := ⟨mkVec2 10 0, mkVec2 (-10) 0, 1, Real.pi⟩
    let a1 : Aircraft := ⟨mkVec2 0 0, mkVec2 20 0, 1, 0⟩
    let aircraft : Fin 2 → Aircraft := ![a0, a1]
    let b : AvoidanceBounds := ⟨1 / 2, 3 / 2, -Real.pi, Real.pi⟩
    let bounds : Fin 2 → AvoidanceBounds := fun _ ↦ b
    let st : AlgorithmIteration 2 2 :=
      { penalty := fun _ ↦ 0
        control := ![⟨1, -Real.pi / 2⟩, AvoidanceControl.nominal]
        manoeuvre := ![true, false]
        branch := fun _ _ ↦ false
        recoveryAssign := ![fun m ↦ m == 1, fun m ↦ m == 0]
        orderAlpha := fun _ _ ↦ false
        orderBeta := fun _ _ ↦ true }
    initiallyInConflict a0 a1 5 ∧
      AvoidanceModel1Feasible aircraft bounds 5 st.control st.manoeuvre st.branch ∧
      RecoveryModel2Feasible aircraft st.control 5 15 st.recoveryAssign
        st.orderAlpha st.orderBeta ∧
      0 < nextPenalty (1 / 2) (1 / 4) 15 st 0 ∧
      nextPenalty (1 / 2) (1 / 4) 15 st 1 = 0 ∧
      (∀ i j : Fin 2, i < j → ∀ t : ℝ, 0 ≤ t →
        5 ≤ ‖fullTrajectory (aircraft i) (st.control i)
              (assignedRecoveryTime 15 (st.recoveryAssign i)) t -
            fullTrajectory (aircraft j) (st.control j)
              (assignedRecoveryTime 15 (st.recoveryAssign j)) t‖) := by
  intro a0 a1 aircraft b bounds st
  rcases witnessHeadOnTwoStageResolution with ⟨hconf, hfeas1, hfeas2, _, _, hsep⟩
  refine ⟨hconf, hfeas1, hfeas2, ?_, ?_, hsep⟩
  · rw [nextPenalty_def, recoveryPenalty_def]
    have hass0 : assignedRecoveryTime 15 (st.recoveryAssign 0) = 15 := by
      rw [assignedRecoveryTime_eq_gridTime (hfeas2.assignOne 0) (m₀ := 1) (by decide)]; simp
    rw [hass0]
    have hctrl0 : st.control 0 = ⟨1, -Real.pi / 2⟩ := rfl
    rw [hctrl0]
    positivity
  · rw [nextPenalty_def]
    have hass1 : assignedRecoveryTime 15 (st.recoveryAssign 1) = 0 := by
      rw [assignedRecoveryTime_eq_gridTime (hfeas2.assignOne 1) (m₀ := 0) (by decide)]; simp
    rw [hass1]
    change recoveryPenalty (1 / 2) (1 / 4) AvoidanceControl.nominal 0 = 0
    simp

/-! ### Circle Problem (`CP-N`) Benchmark Geometry (Sections 3.1 & 3.4) -/

/-- Circle Problem (`CP-N`) aircraft configuration of radius `R` and uniform nominal speed `v̂`:
aircraft `i : Fin N` starts at `R (cos α_i, sin α_i)` where `α_i = 2 π i / N`, heads directly
toward the center (`θ̂_i = α_i + π`), and targets the diametrically opposite point
`-R (cos α_i, sin α_i)`. -/
noncomputable def circleProblemAircraft (N : ℕ) (R vHat : ℝ) (i : Fin N) : Aircraft where
  initPos :=
    mkVec2 (R * Real.cos (2 * Real.pi * (i : ℝ) / (N : ℝ)))
      (R * Real.sin (2 * Real.pi * (i : ℝ) / (N : ℝ)))
  targetPos :=
    mkVec2 (-(R * Real.cos (2 * Real.pi * (i : ℝ) / (N : ℝ))))
      (-(R * Real.sin (2 * Real.pi * (i : ℝ) / (N : ℝ))))
  initSpeed := vHat
  initHeading := 2 * Real.pi * (i : ℝ) / (N : ℝ) + Real.pi

/-- Definitional unfolding of `circleProblemAircraft`. -/
theorem circleProblemAircraft_def (N : ℕ) (R vHat : ℝ) (i : Fin N) :
    circleProblemAircraft N R vHat i =
      { initPos :=
          mkVec2 (R * Real.cos (2 * Real.pi * (i : ℝ) / (N : ℝ)))
            (R * Real.sin (2 * Real.pi * (i : ℝ) / (N : ℝ)))
        targetPos :=
          mkVec2 (-(R * Real.cos (2 * Real.pi * (i : ℝ) / (N : ℝ))))
            (-(R * Real.sin (2 * Real.pi * (i : ℝ) / (N : ℝ))))
        initSpeed := vHat
        initHeading := 2 * Real.pi * (i : ℝ) / (N : ℝ) + Real.pi } := by rfl

/-- Every aircraft in `CP-N` passes through the origin `(0, 0)` simultaneously at nominal flight
time `t = R / v̂` (assuming `v̂ ≠ 0`). -/
theorem circleProblem_reaches_origin {N : ℕ} {R vHat : ℝ} (hv : vHat ≠ 0) (i : Fin N) :
    (circleProblemAircraft N R vHat i).avoidancePosition AvoidanceControl.nominal (R / vHat) =
      0 := by
  have h0 :
      (circleProblemAircraft N R vHat i).avoidancePosition AvoidanceControl.nominal (R / vHat) 0 =
        0 := by
    rw [Aircraft.avoidancePosition_apply, Aircraft.avoidanceVelocity_x, circleProblemAircraft_def]
    simp only [AvoidanceControl.nominal_speedRate, AvoidanceControl.nominal_headingDev,
      mkVec2_apply_zero, add_zero, one_mul, Real.cos_add_pi]
    field_simp [hv]
    ring
  have h1 :
      (circleProblemAircraft N R vHat i).avoidancePosition AvoidanceControl.nominal (R / vHat) 1 =
        0 := by
    rw [Aircraft.avoidancePosition_apply, Aircraft.avoidanceVelocity_y, circleProblemAircraft_def]
    simp only [AvoidanceControl.nominal_speedRate, AvoidanceControl.nominal_headingDev,
      mkVec2_apply_one, add_zero, one_mul, Real.sin_add_pi]
    field_simp [hv]
    ring
  ext k
  fin_cases k
  · simpa using h0
  · simpa using h1

/-- In `CP-N` with `R ≥ 0`, `v̂ > 0`, and `d > 0`, every pair of aircraft `(i, j)` collides at the
origin at `t = R / v̂ ≥ 0`, hence fails nominal separation `‖p_i(t) - p_j(t)‖ ≥ d`. -/
theorem circleProblem_all_pairs_collide {N : ℕ} {R vHat d : ℝ}
    (hR : 0 ≤ R) (hv : 0 < vHat) (hd : 0 < d) (i j : Fin N) :
    ¬ ∀ t : ℝ, 0 ≤ t →
      d ≤ ‖relAvoidancePosition (circleProblemAircraft N R vHat i)
            (circleProblemAircraft N R vHat j)
            AvoidanceControl.nominal AvoidanceControl.nominal t‖ := by
  intro hsep
  have hspec := hsep (R / vHat) (div_nonneg hR (le_of_lt hv))
  rw [relAvoidancePosition_def, circleProblem_reaches_origin (ne_of_gt hv) i,
    circleProblem_reaches_origin (ne_of_gt hv) j, sub_self, norm_zero] at hspec
  linarith

/-- In `CP-N`, assuming pairwise initial separation `‖p̂_i - p̂_j‖ ≥ d > 0`, every pair `i < j` is
initially in conflict (`(i, j) ∈ P₀`), confirming that `|P₀| = N (N - 1) / 2` (Table 1). -/
theorem circleProblem_all_pairs_initiallyInConflict {N : ℕ} {R vHat d : ℝ}
    (hR : 0 ≤ R) (hv : 0 < vHat) (hd : 0 < d)
    (hinit : ∀ i j : Fin N, i < j →
      d ≤ ‖relInitialPos (circleProblemAircraft N R vHat i)
            (circleProblemAircraft N R vHat j)‖) :
    ∀ i j : Fin N, i < j →
      initiallyInConflict (circleProblemAircraft N R vHat i)
        (circleProblemAircraft N R vHat j) d := by
  intro i j hij
  rw [initiallyInConflict_iff_not_separated (le_of_lt hd) (hinit i j hij)]
  exact circleProblem_all_pairs_collide hR hv hd i j

private lemma card_strict_lt_pairs (N : ℕ) :
    (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)).card = N * (N - 1) / 2 := by
  have h1 : (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)).card =
      Nat.choose N 2 := by
    have hbij :
        (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)).card =
          (Finset.powersetCard 2 (Finset.univ : Finset (Fin N))).card := by
      refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin N))) ?_ ?_ ?_
      · intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
      · intro p1 hp1 p2 hp2 heq
        have hlt1 : p1.1 < p1.2 := (Finset.mem_filter.mp hp1).2
        have hlt2 : p2.1 < p2.2 := (Finset.mem_filter.mp hp2).2
        have hmem1 : p1.1 ∈ ({p2.1, p2.2} : Finset (Fin N)) := by rw [← heq]; simp
        have hmem2 : p1.2 ∈ ({p2.1, p2.2} : Finset (Fin N)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
        rcases hmem1 with h11 | h12 <;> rcases hmem2 with h21 | h22
        · exfalso; exact ne_of_lt hlt1 (h11.trans h21.symm)
        · exact Prod.ext h11 h22
        · exfalso; exact not_lt_of_gt hlt1 (h12 ▸ h21 ▸ hlt2)
        · exfalso; exact ne_of_lt hlt1 (h12.trans h22.symm)
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_fin]
  rw [h1, Nat.choose_two_right]

/-- In `CP-N`, under `R ≥ 0`, `v̂ > 0`, `d > 0`, and pairwise initial separation
`‖p̂_i - p̂_j‖ ≥ d`, the cardinality of the initial conflict pair set
`P₀ = {(i, j) | i < j ∧ initiallyInConflict (circleProblemAircraft N R vHat i)
  (circleProblemAircraft N R vHat j) d}` equals `N (N - 1) / 2` (Table 1 of Section 3.4). -/
theorem circleProblem_conflict_count {N : ℕ} {R vHat d : ℝ}
    (hR : 0 ≤ R) (hv : 0 < vHat) (hd : 0 < d)
    (hinit : ∀ i j : Fin N, i < j →
      d ≤ ‖relInitialPos (circleProblemAircraft N R vHat i)
            (circleProblemAircraft N R vHat j)‖) :
    Nat.card {p : Fin N × Fin N //
      p.1 < p.2 ∧ initiallyInConflict (circleProblemAircraft N R vHat p.1)
        (circleProblemAircraft N R vHat p.2) d} = N * (N - 1) / 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilt :
      Finset.univ.filter (fun p : Fin N × Fin N ↦
        p.1 < p.2 ∧ initiallyInConflict (circleProblemAircraft N R vHat p.1)
          (circleProblemAircraft N R vHat p.2) d) =
      Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.1, fun hlt ↦
      ⟨hlt, circleProblem_all_pairs_initiallyInConflict hR hv hd hinit p.1 p.2 hlt⟩⟩
  rw [hfilt, card_strict_lt_pairs]

private lemma min_manoeuvres_of_pairwise_cuts {N : ℕ} {f : Fin N → Bool}
    (hcut : ∀ i j : Fin N, i < j →
      (if f i then (1 : ℝ) else 0) + (if f j then 1 else 0) ≥ 1) :
    ((N : ℝ) - 1) ≤ ∑ i : Fin N, if f i then (1 : ℝ) else 0 := by
  have huncontrolled : (Finset.univ.filter (fun i : Fin N ↦ f i = false)).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro i j hi hj
    have hfi : f i = false := (Finset.mem_filter.mp hi).2
    have hfj : f j = false := (Finset.mem_filter.mp hj).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hc := hcut i j hlt; simp [hfi, hfj] at hc; linarith
    · have hc := hcut j i hgt; simp [hfi, hfj] at hc; linarith
  have hsum_add :
      (∑ i : Fin N, if f i then (1 : ℝ) else 0) +
        ((Finset.univ.filter (fun i : Fin N ↦ f i = false)).card : ℝ) = (N : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    rw [← Finset.sum_add_distrib]
    have h1 : (∑ i : Fin N, ((if f i = true then (1 : ℝ) else 0) +
        if f i = false then (1 : ℝ) else 0)) = ∑ _i : Fin N, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases f i <;> simp
    rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have huncR : ((Finset.univ.filter (fun i : Fin N ↦ f i = false)).card : ℝ) ≤ 1 := by
    exact_mod_cast huncontrolled
  linarith

/-- Exact manoeuvre lower bound for `CP-N` (confirming `∑ f_i ≥ N - 1` in Section 3.4 and
Table 1): for any `AvoidanceModel1Feasible` solution `(u, f, z)` of `CP-N` with `R ≥ 0`,
`v̂ > 0`, `d > 0`, and pairwise initial separation `‖p̂_i - p̂_j‖ ≥ d`, at least `N - 1` aircraft
execute an avoidance manoeuvre (`∑_{i ∈ A} f_i ≥ N - 1`). -/
theorem circleProblem_min_manoeuvres {N : ℕ} {R vHat d : ℝ}
    {bounds : Fin N → AvoidanceBounds} {u : Fin N → AvoidanceControl}
    {f : Fin N → Bool} {z : Fin N → Fin N → Bool}
    (hR : 0 ≤ R) (hv : 0 < vHat) (hd : 0 < d)
    (hinit : ∀ i j : Fin N, i < j →
      d ≤ ‖relInitialPos (circleProblemAircraft N R vHat i)
            (circleProblemAircraft N R vHat j)‖)
    (hfeas : AvoidanceModel1Feasible (circleProblemAircraft N R vHat) bounds d u f z) :
    ((N : ℝ) - 1) ≤ ∑ i : Fin N, if f i then (1 : ℝ) else 0 :=
  min_manoeuvres_of_pairwise_cuts fun i j hij ↦
    hfeas.conflictCut i j hij
      (circleProblem_all_pairs_initiallyInConflict hR hv hd hinit i j hij)

/-- Joint non-vacuity and sharpness witness on `CP-4` (`N = 4`, `R = 10`, `v̂ = 1`, `d = 5`):
every pair `i < j` is strictly initially separated (`5 < ‖p̂_i - p̂_j‖`), the initial conflict count
equals `6 = 4 · 3 / 2`, and the explicit control profile leaving aircraft `0` nominal while turning
aircraft `1, 2, 3` onto parallel westbound trajectories is `AvoidanceModel1Feasible` and attains
the minimum manoeuvre count `∑_{i = 0}^3 f_i = 3 = 4 - 1` (Table 1 of Section 3.4). -/
theorem witnessCircleProblemCP4 :
    let aircraft := circleProblemAircraft 4 10 1
    let b : AvoidanceBounds := ⟨1 / 2, 3 / 2, -Real.pi, Real.pi⟩
    let bounds : Fin 4 → AvoidanceBounds := fun _ ↦ b
    let u : Fin 4 → AvoidanceControl :=
      ![AvoidanceControl.nominal, ⟨1, -Real.pi / 2⟩, ⟨1, Real.pi⟩, ⟨1, Real.pi / 2⟩]
    let f : Fin 4 → Bool := ![false, true, true, true]
    let z : Fin 4 → Fin 4 → Bool := fun _ _ ↦ false
    (∀ i j : Fin 4, i < j → 5 < ‖relInitialPos (aircraft i) (aircraft j)‖) ∧
      Nat.card {p : Fin 4 × Fin 4 //
        p.1 < p.2 ∧ initiallyInConflict (aircraft p.1) (aircraft p.2) 5} = 6 ∧
      AvoidanceModel1Feasible aircraft bounds 5 u f z ∧
      (∑ i : Fin 4, if f i then (1 : ℝ) else 0) = 3 := by
  intro aircraft b bounds u f z
  have hsub : ∀ x1 y1 x2 y2 : ℝ, mkVec2 x1 y1 - mkVec2 x2 y2 = mkVec2 (x1 - x2) (y1 - y2) := by
    intro x1 y1 x2 y2; ext k; fin_cases k <;> simp
  have hp0 : (aircraft 0).initPos = mkVec2 10 0 := by
    simp [aircraft, circleProblemAircraft_def]
  have hp1 : (aircraft 1).initPos = mkVec2 0 10 := by
    have ha : (2 : ℝ) * Real.pi / 4 = Real.pi / 2 := by ring
    simp [aircraft, circleProblemAircraft_def, ha]
  have hp2 : (aircraft 2).initPos = mkVec2 (-10) 0 := by
    have ha : (2 : ℝ) * Real.pi * (2 : ℝ) / 4 = Real.pi := by ring
    simp [aircraft, circleProblemAircraft_def, ha]
  have hp3 : (aircraft 3).initPos = mkVec2 0 (-10) := by
    have ha : (2 : ℝ) * Real.pi * (3 : ℝ) / 4 = Real.pi / 2 + Real.pi := by ring
    simp [aircraft, circleProblemAircraft_def, ha, Real.cos_add_pi, Real.sin_add_pi]
  have hinit_strict : ∀ i j : Fin 4, i < j → 5 < ‖relInitialPos (aircraft i) (aircraft j)‖ := by
    intro i j hij
    have hsq : 25 < ‖relInitialPos (aircraft i) (aircraft j)‖ ^ 2 := by
      fin_cases i <;> fin_cases j <;> simp at hij
      · change 25 < ‖relInitialPos (aircraft 0) (aircraft 1)‖ ^ 2
        rw [relInitialPos_def, hp0, hp1, hsub, norm_sq_mkVec2]; norm_num
      · change 25 < ‖relInitialPos (aircraft 0) (aircraft 2)‖ ^ 2
        rw [relInitialPos_def, hp0, hp2, hsub, norm_sq_mkVec2]; norm_num
      · change 25 < ‖relInitialPos (aircraft 0) (aircraft 3)‖ ^ 2
        rw [relInitialPos_def, hp0, hp3, hsub, norm_sq_mkVec2]; norm_num
      · change 25 < ‖relInitialPos (aircraft 1) (aircraft 2)‖ ^ 2
        rw [relInitialPos_def, hp1, hp2, hsub, norm_sq_mkVec2]; norm_num
      · change 25 < ‖relInitialPos (aircraft 1) (aircraft 3)‖ ^ 2
        rw [relInitialPos_def, hp1, hp3, hsub, norm_sq_mkVec2]; norm_num
      · change 25 < ‖relInitialPos (aircraft 2) (aircraft 3)‖ ^ 2
        rw [relInitialPos_def, hp2, hp3, hsub, norm_sq_mkVec2]; norm_num
    nlinarith [norm_nonneg (relInitialPos (aircraft i) (aircraft j))]
  have hcard :
      Nat.card {p : Fin 4 × Fin 4 //
        p.1 < p.2 ∧ initiallyInConflict (aircraft p.1) (aircraft p.2) 5} = 6 :=
    circleProblem_conflict_count (N := 4) (R := 10) (vHat := 1) (d := 5)
      (by norm_num) (by norm_num) (by norm_num)
      (fun i j hij ↦ le_of_lt (hinit_strict i j hij))
  have hvel : ∀ i : Fin 4, (aircraft i).avoidanceVelocity (u i) = mkVec2 (-1) 0 := by
    intro i
    fin_cases i
    · ext k; fin_cases k <;> simp [aircraft, u, circleProblemAircraft_def]
    · have ha : (2 : ℝ) * Real.pi / 4 + Real.pi + -Real.pi / 2 = Real.pi := by ring
      ext k; fin_cases k <;> simp [aircraft, u, circleProblemAircraft_def, ha]
    · have ha : (2 : ℝ) * Real.pi * (2 : ℝ) / 4 + Real.pi + Real.pi =
          Real.pi + 2 * Real.pi := by ring
      ext k; fin_cases k <;>
        simp [aircraft, u, circleProblemAircraft_def, ha, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · have ha : (2 : ℝ) * Real.pi * (3 : ℝ) / 4 + Real.pi + Real.pi / 2 =
          Real.pi + 2 * Real.pi := by ring
      ext k; fin_cases k <;>
        simp [aircraft, u, circleProblemAircraft_def, ha, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hadm : ∀ i : Fin 4, u i ∈ b.admissibleSet := by
    intro i
    rw [AvoidanceBounds.mem_admissibleSet_iff]
    fin_cases i <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [b, u] <;> linarith
  refine ⟨hinit_strict, hcard, ⟨?_, ?_, hadm, ?_, ?_⟩, ?_⟩
  · intro i j _
    have hrel0 : relAvoidanceVelocity (aircraft i) (aircraft j) (u i) (u j) = 0 := by
      rw [relAvoidanceVelocity_def, hvel i, hvel j, sub_self]
    rw [pairDisjunctiveSeparated_def, hrel0]
    simp [z, isDisjunctivelySeparated_false_iff]
  · intro i j hij _
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [f]
  · intro i j _
    exact relAvoidanceVelocity_mem_pairVelocityBox (aircraft i) (aircraft j) (hadm i) (hadm j)
  · intro i
    fin_cases i
    · change ManoeuvreLinking b AvoidanceControl.nominal false; simp
    · exact (manoeuvreLinking_true_iff b (u 1)).mpr (hadm 1)
    · exact (manoeuvreLinking_true_iff b (u 2)).mpr (hadm 2)
    · exact (manoeuvreLinking_true_iff b (u 3)).mpr (hadm 3)
  · rw [Fin.sum_univ_four]
    simp [f]
    norm_num

end Papers.arxiv_2203_11990
