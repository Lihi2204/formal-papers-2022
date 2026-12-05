module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Themis Gouleakis, Konstantinos Lakis,
   Golnoosh Shahkarami, "Learning-Augmented Algorithms for Online TSP on the Line",
   arXiv:2206.00655, https://arxiv.org/abs/2206.00655. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Core Definitions for Online TSP on the Line with Predictions

This module formalizes Section 2 (*Preliminaries*) of Gouleakis, Lakis, and Shahkarami,
*"Learning-Augmented Algorithms for Online TSP on the Line"* (`arXiv:2206.00655`).

## Main definitions

* `Request`, `Instance`: online TSP requests `(pos, rel)` on `ℝ` with `0 ≤ rel` and the
  origin dummy request `q₀ = (0, 0)`.
* `LocationsPred`, `LFPred`: the `LOCATIONS` and `LF` (`LOCATIONS + FINAL`) prediction models.
* `Trajectory`: unit-speed continuous-time trajectories starting at the origin.
* `openMakespan`, `closedMakespan`, `openOpt`, `closedOpt`: algorithm makespans and offline
  optima for open and closed online TSP on the line.
* `OnlineAlg`, `LocationsAlg`, `LFAlg`: causal online algorithms (without predictions, under
  `LOCATIONS`, and under `LF`).
* `leftExt`, `rightExt`, `span`, `maxPredErr`, `eta`, `finalErr`, `delta`: instance extrema
  and prediction error measures `M`, `η`, `Δ`, `δ`.
* `outstandingSet`, `leftOut`, `rightOut`, `leftUnrelClosedGe`, `rightUnrelClosedGe`,
  `leftUnrelOpenGe`, `rightUnrelOpenGe`: outstanding and unreleased extrema at time `t`.

## Main results

* `OnlineAlg.causal_strict`, `LocationsAlg.causal_strict`, `LFAlg.causal_strict`: continuity
  lifts non-strict causality (`rel ≤ t`) to strict causality (`rel < t`).
* `openMakespan_valid`, `closedMakespan_valid`: every feasible trajectory attains its makespan.
* `lemma_LOCATIONS`: Lemma `lem:LOCATIONS` (`main.tex:325-329`).
-/

namespace Papers.arxiv_2206_00655

public section

/-! ### Requests, instances, and predictions -/

/-- A request on the real line with position `pos` and non-negative release time `rel`. -/
@[ext]
public structure Request where
  /-- Spatial position of the request on `ℝ`. -/
  pos : ℝ
  /-- Release time of the request. -/
  rel : ℝ
  /-- Release times are non-negative. -/
  rel_nonneg : 0 ≤ rel

/-- The dummy origin request `q₀ = (0, 0)` assumed present WLOG in Section 2. -/
@[expose] public def Request.origin : Request :=
  ⟨0, 0, le_rfl⟩

@[simp] public theorem Request.origin_pos : Request.origin.pos = 0 := rfl

@[simp] public theorem Request.origin_rel : Request.origin.rel = 0 := rfl

/-- An instance of online TSP on the line with `n` requests plus the origin request `q₀ = (0, 0)`.
The index `0 : Fin (n + 1)` always holds `q₀ = (0, 0)`. -/
@[ext]
public structure Instance (n : ℕ) where
  /-- Indexed family of requests. -/
  req : Fin (n + 1) → Request
  /-- The origin dummy request `q₀ = (0, 0)` at index `0`. -/
  req_zero : req 0 = Request.origin

/-- Predictions in the `LOCATIONS` model: a predicted position `pᵢ` for each request `qᵢ`,
with perfect prediction `p₀ = 0` for the origin request. -/
@[ext]
public structure LocationsPred (n : ℕ) where
  /-- Predicted position for each request index. -/
  pred : Fin (n + 1) → ℝ
  /-- The origin dummy request has exact prediction `p₀ = 0`. -/
  pred_zero : pred 0 = 0

/-- Predictions in the `LF` (`LOCATIONS + FINAL`) model: `LOCATIONS` predictions enhanced with
an index `finalIdx` predicting a request on which an optimal open tour may finish. -/
@[ext]
public structure LFPred (n : ℕ) extends LocationsPred n where
  /-- Predicted index `f'` of a final request served by `OPT`. -/
  finalIdx : Fin (n + 1)

/-! ### Trajectories, serving, makespan, and offline optima -/

/-- A valid continuous-time unit-speed trajectory starting at the origin at `t = 0`. -/
@[ext]
public structure Trajectory where
  /-- Position of the agent at time `t`. -/
  pos : ℝ → ℝ
  /-- The agent starts at the origin at `t = 0`. -/
  pos_zero : pos 0 = 0
  /-- The agent moves with at most unit speed for `t₁, t₂ ≥ 0`. -/
  unit_speed : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ → |pos t₁ - pos t₂| ≤ |t₁ - t₂|

/-- A request `q` is served by trajectory `γ` by time `t` if the agent visits `q.pos` at some
time `s` with `q.rel ≤ s ≤ t`. -/
@[expose] public def Request.ServedBy (q : Request) (γ : Trajectory) (t : ℝ) : Prop :=
  ∃ s : ℝ, q.rel ≤ s ∧ s ≤ t ∧ γ.pos s = q.pos

/-- All requests of `Q` have been served by trajectory `γ` by time `t`. -/
@[expose] public def AllServedBy {n : ℕ} (Q : Instance n) (γ : Trajectory) (t : ℝ) : Prop :=
  ∀ i : Fin (n + 1), (Q.req i).ServedBy γ t

/-- `T` is a valid open makespan witness for trajectory `γ` on instance `Q`. -/
@[expose] public def IsOpenValid {n : ℕ} (Q : Instance n) (γ : Trajectory) (T : ℝ) : Prop :=
  0 ≤ T ∧ AllServedBy Q γ T

/-- `T` is a valid closed makespan witness for trajectory `γ` on instance `Q`: all requests are
served by `T` and the agent is at the origin at time `T`. -/
@[expose] public def IsClosedValid {n : ℕ} (Q : Instance n) (γ : Trajectory) (T : ℝ) : Prop :=
  IsOpenValid Q γ T ∧ γ.pos T = 0

/-- Trajectory `γ` serves all requests of `Q` in finite time (open variant). -/
@[expose] public def IsOpenFeasible {n : ℕ} (Q : Instance n) (γ : Trajectory) : Prop :=
  ∃ T : ℝ, IsOpenValid Q γ T

/-- Trajectory `γ` serves all requests of `Q` and returns to `0` in finite time (closed). -/
@[expose] public def IsClosedFeasible {n : ℕ} (Q : Instance n) (γ : Trajectory) : Prop :=
  ∃ T : ℝ, IsClosedValid Q γ T

/-- Open makespan `|ALG|` of trajectory `γ` on instance `Q`: `t_serve`. -/
@[expose] public noncomputable def openMakespan {n : ℕ} (Q : Instance n) (γ : Trajectory) : ℝ :=
  sInf { T : ℝ | IsOpenValid Q γ T }

/-- Closed makespan `|ALG|` of trajectory `γ` on instance `Q`:
`min { t | t ≥ t_serve ∧ pos(t) = 0 }`. -/
@[expose] public noncomputable def closedMakespan {n : ℕ} (Q : Instance n) (γ : Trajectory) : ℝ :=
  sInf { T : ℝ | IsClosedValid Q γ T }

/-- Optimal offline makespan `|OPT|` for the open variant. -/
@[expose] public noncomputable def openOpt {n : ℕ} (Q : Instance n) : ℝ :=
  sInf { T : ℝ | ∃ γ : Trajectory, IsOpenValid Q γ T }

/-- Optimal offline makespan `|OPT|` for the closed variant. -/
@[expose] public noncomputable def closedOpt {n : ℕ} (Q : Instance n) : ℝ :=
  sInf { T : ℝ | ∃ γ : Trajectory, IsClosedValid Q γ T }

/-! ### Causal online algorithms -/

/-- A causal online algorithm without predictions (knowing the number of requests `n`). -/
public structure OnlineAlg where
  /-- Trajectory produced on instance `Q`. -/
  traj : ∀ {n : ℕ}, Instance n → Trajectory
  /-- Online causality: the position at time `t ≥ 0` depends only on requests released by `t`. -/
  causal : ∀ {n : ℕ} (Q₁ Q₂ : Instance n) (t : ℝ), 0 ≤ t →
    (∀ i, ((Q₁.req i).rel ≤ t ∨ (Q₂.req i).rel ≤ t) → Q₁.req i = Q₂.req i) →
    (traj Q₁).pos t = (traj Q₂).pos t

/-- A causal online algorithm in the `LOCATIONS` prediction model. -/
public structure LocationsAlg where
  /-- Trajectory produced on instance `Q` with predictions `P`. -/
  traj : ∀ {n : ℕ}, Instance n → LocationsPred n → Trajectory
  /-- Online causality given `P`: position at `t ≥ 0` depends only on requests released by `t`. -/
  causal : ∀ {n : ℕ} (Q₁ Q₂ : Instance n) (P : LocationsPred n) (t : ℝ), 0 ≤ t →
    (∀ i, ((Q₁.req i).rel ≤ t ∨ (Q₂.req i).rel ≤ t) → Q₁.req i = Q₂.req i) →
    (traj Q₁ P).pos t = (traj Q₂ P).pos t

/-- A causal online algorithm in the `LF` (`LOCATIONS + FINAL`) prediction model. -/
public structure LFAlg where
  /-- Trajectory produced on instance `Q` with `LF` predictions `P`. -/
  traj : ∀ {n : ℕ}, Instance n → LFPred n → Trajectory
  /-- Online causality given `P`: position at `t ≥ 0` depends only on requests released by `t`. -/
  causal : ∀ {n : ℕ} (Q₁ Q₂ : Instance n) (P : LFPred n) (t : ℝ), 0 ≤ t →
    (∀ i, ((Q₁.req i).rel ≤ t ∨ (Q₂.req i).rel ≤ t) → Q₁.req i = Q₂.req i) →
    (traj Q₁ P).pos t = (traj Q₂ P).pos t

/-- Feasibility of an `OnlineAlg` for all open instances. -/
@[expose] public def OnlineAlg.FeasibleOpen (A : OnlineAlg) : Prop :=
  ∀ {n : ℕ} (Q : Instance n), IsOpenFeasible Q (A.traj Q)

/-- Feasibility of an `OnlineAlg` for all closed instances. -/
@[expose] public def OnlineAlg.FeasibleClosed (A : OnlineAlg) : Prop :=
  ∀ {n : ℕ} (Q : Instance n), IsClosedFeasible Q (A.traj Q)

/-- Feasibility of a `LocationsAlg` for all open instances. -/
@[expose] public def LocationsAlg.FeasibleOpen (A : LocationsAlg) : Prop :=
  ∀ {n : ℕ} (Q : Instance n) (P : LocationsPred n), IsOpenFeasible Q (A.traj Q P)

/-- Feasibility of a `LocationsAlg` for all closed instances. -/
@[expose] public def LocationsAlg.FeasibleClosed (A : LocationsAlg) : Prop :=
  ∀ {n : ℕ} (Q : Instance n) (P : LocationsPred n), IsClosedFeasible Q (A.traj Q P)

/-- Feasibility of an `LFAlg` for all open instances. -/
@[expose] public def LFAlg.FeasibleOpen (A : LFAlg) : Prop :=
  ∀ {n : ℕ} (Q : Instance n) (P : LFPred n), IsOpenFeasible Q (A.traj Q P)

/-! ### Instance extrema and prediction error metrics -/

/-- Leftmost request position `L = min(Q) ≤ 0`. -/
@[expose] public noncomputable def leftExt {n : ℕ} (Q : Instance n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => (Q.req i).pos)

/-- Rightmost request position `R = max(Q) ≥ 0`. -/
@[expose] public noncomputable def rightExt {n : ℕ} (Q : Instance n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => (Q.req i).pos)

/-- Spatial span `|L| + |R|` of the instance `Q`. -/
@[expose] public noncomputable def span {n : ℕ} (Q : Instance n) : ℝ :=
  |leftExt Q| + |rightExt Q|

/-- Further extreme request position `Far` (`L` if `|L| > |R|`, else `R`). -/
@[expose] public noncomputable def farExt {n : ℕ} (Q : Instance n) : ℝ :=
  if |leftExt Q| > |rightExt Q| then leftExt Q else rightExt Q

/-- Nearer extreme request position `Near` (`R` if `|L| > |R|`, else `L`). -/
@[expose] public noncomputable def nearExt {n : ℕ} (Q : Instance n) : ℝ :=
  if |leftExt Q| > |rightExt Q| then rightExt Q else leftExt Q

/-- Latest release time `t_f = max_i rel(qᵢ)` of instance `Q`. -/
@[expose] public noncomputable def lastRel {n : ℕ} (Q : Instance n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => (Q.req i).rel)

/-- Leftmost predicted position `L_P = min(P) ≤ 0`. -/
@[expose] public noncomputable def predLeftExt {n : ℕ} (P : LocationsPred n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty P.pred

/-- Rightmost predicted position `R_P = max(P) ≥ 0`. -/
@[expose] public noncomputable def predRightExt {n : ℕ} (P : LocationsPred n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty P.pred

/-- Maximum absolute location prediction error `M = max_i |qᵢ - pᵢ|`. -/
@[expose] public noncomputable def maxPredErr {n : ℕ} (Q : Instance n) (P : LocationsPred n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |(Q.req i).pos - P.pred i|)

/-- Normalized `LOCATIONS` error `η[Q, P] = M / (|L| + |R|)`. -/
@[expose] public noncomputable def eta {n : ℕ} (Q : Instance n) (P : LocationsPred n) : ℝ :=
  maxPredErr Q P / span Q

/-- Request index `f` is a valid finishing request for an optimal open offline trajectory:
there exists an optimal open trajectory `γ` with `γ.pos (openOpt Q) = (Q.req f).pos` and
`(Q.req f).rel ≤ openOpt Q`. -/
@[expose] public def IsOptFinalReq {n : ℕ} (Q : Instance n) (f : Fin (n + 1)) : Prop :=
  ∃ γ : Trajectory, IsOpenValid Q γ (openOpt Q) ∧
    γ.pos (openOpt Q) = (Q.req f).pos ∧ (Q.req f).rel ≤ openOpt Q

/-- Unnormalized final-request prediction error `Δ = min { |q_{f'} - q_f| | f opt final }`. -/
@[expose] public noncomputable def finalErr {n : ℕ} (Q : Instance n) (f' : Fin (n + 1)) : ℝ :=
  sInf { d : ℝ | ∃ f : Fin (n + 1), IsOptFinalReq Q f ∧ d = |(Q.req f').pos - (Q.req f).pos| }

/-- Normalized final-request prediction error `δ[Q, q_f, q_{f'}] = Δ / (|L| + |R|)`. -/
@[expose] public noncomputable def delta {n : ℕ} (Q : Instance n) (f' : Fin (n + 1)) : ℝ :=
  finalErr Q f' / span Q

/-! ### Outstanding and unreleased extrema at time `t` -/

/-- Set of outstanding request indices `O(t)` at time `t` (not yet served by `γ` at time `t`,
whether released or not). -/
@[expose] public noncomputable def outstandingSet {n : ℕ} (Q : Instance n) (γ : Trajectory)
    (t : ℝ) : Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun i => ¬ (Q.req i).ServedBy γ t)

/-- `L_O(t) = min(O(t) ∪ {pos(t)})`. -/
@[expose] public noncomputable def leftOut {n : ℕ} (Q : Instance n) (γ : Trajectory)
    (t : ℝ) : ℝ :=
  ((outstandingSet Q γ t).image (fun i => (Q.req i).pos) ∪ {γ.pos t}).inf'
    (by simp) id

/-- `R_O(t) = max(O(t) ∪ {pos(t)})`. -/
@[expose] public noncomputable def rightOut {n : ℕ} (Q : Instance n) (γ : Trajectory)
    (t : ℝ) : ℝ :=
  ((outstandingSet Q γ t).image (fun i => (Q.req i).pos) ∪ {γ.pos t}).sup'
    (by simp) id

/-- `L(t) = min(O(t) ∪ {R})`. -/
@[expose] public noncomputable def leftOutRef {n : ℕ} (Q : Instance n) (γ : Trajectory)
    (t : ℝ) : ℝ :=
  ((outstandingSet Q γ t).image (fun i => (Q.req i).pos) ∪ {rightExt Q}).inf'
    (by simp) id

/-- `R(t) = max(O(t) ∪ {L})`. -/
@[expose] public noncomputable def rightOutRef {n : ℕ} (Q : Instance n) (γ : Trajectory)
    (t : ℝ) : ℝ :=
  ((outstandingSet Q γ t).image (fun i => (Q.req i).pos) ∪ {leftExt Q}).sup'
    (by simp) id

/-- Unreleased leftmost position `L_U[t]` with limit `lim` (`0` for closed, `R` for open),
including requests released at `rel ≥ t`. -/
@[expose] public noncomputable def leftUnrelGe {n : ℕ} (Q : Instance n) (lim : ℝ) (t : ℝ) :
    ℝ := by
  classical
  exact (((Finset.univ.filter (fun i => t ≤ (Q.req i).rel)).image
    (fun i => (Q.req i).pos)) ∪ {lim}).inf' (by simp) id

/-- Unreleased rightmost position `R_U[t]` with limit `lim` (`0` for closed, `L` for open),
including requests released at `rel ≥ t`. -/
@[expose] public noncomputable def rightUnrelGe {n : ℕ} (Q : Instance n) (lim : ℝ) (t : ℝ) :
    ℝ := by
  classical
  exact (((Finset.univ.filter (fun i => t ≤ (Q.req i).rel)).image
    (fun i => (Q.req i).pos)) ∪ {lim}).sup' (by simp) id

/-- Unreleased leftmost position `L_U(t)` with limit `lim`, strictly `rel > t`. -/
@[expose] public noncomputable def leftUnrelGt {n : ℕ} (Q : Instance n) (lim : ℝ) (t : ℝ) :
    ℝ := by
  classical
  exact (((Finset.univ.filter (fun i => t < (Q.req i).rel)).image
    (fun i => (Q.req i).pos)) ∪ {lim}).inf' (by simp) id

/-- Unreleased rightmost position `R_U(t)` with limit `lim`, strictly `rel > t`. -/
@[expose] public noncomputable def rightUnrelGt {n : ℕ} (Q : Instance n) (lim : ℝ) (t : ℝ) :
    ℝ := by
  classical
  exact (((Finset.univ.filter (fun i => t < (Q.req i).rel)).image
    (fun i => (Q.req i).pos)) ∪ {lim}).sup' (by simp) id

/-- Closed-variant `L_U[t]` (`L_lim = 0`). -/
@[expose] public noncomputable def leftUnrelClosedGe {n : ℕ} (Q : Instance n) (t : ℝ) : ℝ :=
  leftUnrelGe Q 0 t

/-- Closed-variant `R_U[t]` (`R_lim = 0`). -/
@[expose] public noncomputable def rightUnrelClosedGe {n : ℕ} (Q : Instance n) (t : ℝ) : ℝ :=
  rightUnrelGe Q 0 t

/-- Open-variant `L_U[t]` (`L_lim = R`). -/
@[expose] public noncomputable def leftUnrelOpenGe {n : ℕ} (Q : Instance n) (t : ℝ) : ℝ :=
  leftUnrelGe Q (rightExt Q) t

/-- Open-variant `R_U[t]` (`R_lim = L`). -/
@[expose] public noncomputable def rightUnrelOpenGe {n : ℕ} (Q : Instance n) (t : ℝ) : ℝ :=
  rightUnrelGe Q (leftExt Q) t

/-- Open-variant `L_U(t)` (`L_lim = R`). -/
@[expose] public noncomputable def leftUnrelOpenGt {n : ℕ} (Q : Instance n) (t : ℝ) : ℝ :=
  leftUnrelGt Q (rightExt Q) t

/-- Open-variant `R_U(t)` (`R_lim = L`). -/
@[expose] public noncomputable def rightUnrelOpenGt {n : ℕ} (Q : Instance n) (t : ℝ) : ℝ :=
  rightUnrelGt Q (leftExt Q) t

/-! ### Basic trajectory and causality lemmas -/

public theorem Trajectory.abs_pos_le (γ : Trajectory) {t : ℝ} (ht : 0 ≤ t) :
    |γ.pos t| ≤ t := by
  have h := γ.unit_speed t 0 ht le_rfl
  rw [γ.pos_zero, sub_zero, sub_zero, abs_of_nonneg ht] at h
  exact h

private theorem Trajectory.continuousOn_Ici (γ : Trajectory) :
    ContinuousOn γ.pos (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  refine ⟨ε, hε, ?_⟩
  intro s hs hst
  rw [Real.dist_eq] at hst ⊢
  exact lt_of_le_of_lt (γ.unit_speed s t hs ht) hst

private theorem eq_of_agree_on_Ico (γ₁ γ₂ : Trajectory) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s : ℝ, 0 ≤ s → s < t → γ₁.pos s = γ₂.pos s) :
    γ₁.pos t = γ₂.pos t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [γ₁.pos_zero, γ₂.pos_zero]
  · by_contra hne
    set δ : ℝ := |γ₁.pos t - γ₂.pos t|
    have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
    set s : ℝ := max 0 (t - δ / 3)
    have hs0 : 0 ≤ s := le_max_left _ _
    have hst : s < t := max_lt ht_pos (by linarith)
    have hts : t - s ≤ δ / 3 := by
      have : t - δ / 3 ≤ s := le_max_right _ _
      linarith
    have heq : γ₁.pos s = γ₂.pos s := h s hs0 hst
    have h1 : |γ₁.pos t - γ₁.pos s| ≤ t - s := by
      have hsp := γ₁.unit_speed t s ht hs0
      rwa [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hst))] at hsp
    have h2 : |γ₂.pos s - γ₂.pos t| ≤ t - s := by
      have hsp := γ₂.unit_speed s t hs0 ht
      rwa [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hst))] at hsp
    have htri : δ ≤ |γ₁.pos t - γ₁.pos s| + |γ₂.pos s - γ₂.pos t| := by
      have hsub : γ₁.pos t - γ₂.pos t = (γ₁.pos t - γ₁.pos s) + (γ₂.pos s - γ₂.pos t) := by
        rw [heq]; ring
      change |γ₁.pos t - γ₂.pos t| ≤ _
      rw [hsub]
      exact abs_add_le _ _
    linarith

/-- Strict causality for `OnlineAlg`: agreeing on requests released strictly before `t` implies
identical positions at every `u ∈ [0, t]`. -/
public theorem OnlineAlg.causal_strict (A : OnlineAlg) {n : ℕ} (Q₁ Q₂ : Instance n)
    {t : ℝ}
    (h : ∀ i, ((Q₁.req i).rel < t ∨ (Q₂.req i).rel < t) → Q₁.req i = Q₂.req i) :
    ∀ u : ℝ, 0 ≤ u → u ≤ t → (A.traj Q₁).pos u = (A.traj Q₂).pos u := by
  intro u hu hut
  refine eq_of_agree_on_Ico (A.traj Q₁) (A.traj Q₂) hu fun s hs hsu => ?_
  apply A.causal Q₁ Q₂ s hs
  intro i hi
  apply h i
  rcases hi with h1 | h2
  · exact Or.inl (lt_of_le_of_lt h1 (lt_of_lt_of_le hsu hut))
  · exact Or.inr (lt_of_le_of_lt h2 (lt_of_lt_of_le hsu hut))

/-- Strict causality for `LocationsAlg`. -/
public theorem LocationsAlg.causal_strict (A : LocationsAlg) {n : ℕ} (Q₁ Q₂ : Instance n)
    (P : LocationsPred n) {t : ℝ}
    (h : ∀ i, ((Q₁.req i).rel < t ∨ (Q₂.req i).rel < t) → Q₁.req i = Q₂.req i) :
    ∀ u : ℝ, 0 ≤ u → u ≤ t → (A.traj Q₁ P).pos u = (A.traj Q₂ P).pos u := by
  intro u hu hut
  refine eq_of_agree_on_Ico (A.traj Q₁ P) (A.traj Q₂ P) hu fun s hs hsu => ?_
  apply A.causal Q₁ Q₂ P s hs
  intro i hi
  apply h i
  rcases hi with h1 | h2
  · exact Or.inl (lt_of_le_of_lt h1 (lt_of_lt_of_le hsu hut))
  · exact Or.inr (lt_of_le_of_lt h2 (lt_of_lt_of_le hsu hut))

/-- Strict causality for `LFAlg`. -/
public theorem LFAlg.causal_strict (A : LFAlg) {n : ℕ} (Q₁ Q₂ : Instance n)
    (P : LFPred n) {t : ℝ}
    (h : ∀ i, ((Q₁.req i).rel < t ∨ (Q₂.req i).rel < t) → Q₁.req i = Q₂.req i) :
    ∀ u : ℝ, 0 ≤ u → u ≤ t → (A.traj Q₁ P).pos u = (A.traj Q₂ P).pos u := by
  intro u hu hut
  refine eq_of_agree_on_Ico (A.traj Q₁ P) (A.traj Q₂ P) hu fun s hs hsu => ?_
  apply A.causal Q₁ Q₂ P s hs
  intro i hi
  apply h i
  rcases hi with h1 | h2
  · exact Or.inl (lt_of_le_of_lt h1 (lt_of_lt_of_le hsu hut))
  · exact Or.inr (lt_of_le_of_lt h2 (lt_of_lt_of_le hsu hut))

/-! ### Serving and makespan properties -/

public theorem Request.ServedBy.mono {q : Request} {γ : Trajectory} {t₁ t₂ : ℝ}
    (h : q.ServedBy γ t₁) (hle : t₁ ≤ t₂) : q.ServedBy γ t₂ := by
  rcases h with ⟨s, hs1, hs2, hs3⟩
  exact ⟨s, hs1, hs2.trans hle, hs3⟩

public theorem Request.origin_servedBy (γ : Trajectory) {t : ℝ} (ht : 0 ≤ t) :
    Request.origin.ServedBy γ t :=
  ⟨0, le_rfl, ht, γ.pos_zero⟩

public theorem Request.ServedBy.rel_le {q : Request} {γ : Trajectory} {t : ℝ}
    (h : q.ServedBy γ t) : q.rel ≤ t := by
  rcases h with ⟨s, hs1, hs2, _⟩
  exact hs1.trans hs2

public theorem Request.ServedBy.abs_pos_le {q : Request} {γ : Trajectory} {t : ℝ}
    (h : q.ServedBy γ t) : |q.pos| ≤ t := by
  rcases h with ⟨s, hs1, hs2, hs3⟩
  rw [← hs3]
  exact (γ.abs_pos_le (q.rel_nonneg.trans hs1)).trans hs2

public theorem openMakespan_le {n : ℕ} {Q : Instance n} {γ : Trajectory} {T : ℝ}
    (h : IsOpenValid Q γ T) : openMakespan Q γ ≤ T :=
  csInf_le ⟨0, fun _ h' => h'.1⟩ h

public theorem closedMakespan_le {n : ℕ} {Q : Instance n} {γ : Trajectory} {T : ℝ}
    (h : IsClosedValid Q γ T) : closedMakespan Q γ ≤ T :=
  csInf_le ⟨0, fun _ h' => h'.1.1⟩ h

public theorem le_openMakespan {n : ℕ} {Q : Instance n} {γ : Trajectory} {c : ℝ}
    (hf : IsOpenFeasible Q γ) (h : ∀ T, IsOpenValid Q γ T → c ≤ T) :
    c ≤ openMakespan Q γ :=
  le_csInf hf h

public theorem le_closedMakespan {n : ℕ} {Q : Instance n} {γ : Trajectory} {c : ℝ}
    (hf : IsClosedFeasible Q γ) (h : ∀ T, IsClosedValid Q γ T → c ≤ T) :
    c ≤ closedMakespan Q γ :=
  le_csInf hf h

private theorem servedBy_of_forall_pos {q : Request} {γ : Trajectory} {T : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → q.ServedBy γ (T + ε)) : q.ServedBy γ T := by
  have hrel : q.rel ≤ T := by
    by_contra hlt
    push Not at hlt
    have hε : 0 < (q.rel - T) / 2 := by linarith
    have := (h _ hε).rel_le
    linarith
  have hseq : ∀ k : ℕ, ∃ s : ℝ, s ∈ Set.Icc q.rel (T + 1) ∧ s ≤ T + 1 / (k + 1 : ℝ) ∧
      γ.pos s = q.pos := by
    intro k
    have hk : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    rcases h _ hk with ⟨s, hs1, hs2, hs3⟩
    have hk1 : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.succ_pos k
    exact ⟨s, ⟨hs1, by linarith⟩, hs2, hs3⟩
  choose s hs_mem hs_le hs_eq using hseq
  rcases tendsto_subseq_of_bounded (Metric.isBounded_Icc q.rel (T + 1)) hs_mem with
    ⟨s₀, hs₀_clos, φ, hφ, hsφ⟩
  have hs₀_mem : s₀ ∈ Set.Icc q.rel (T + 1) := by
    rwa [isClosed_Icc.closure_eq] at hs₀_clos
  have hs₀_le : s₀ ≤ T := by
    have htend : Filter.Tendsto (fun k : ℕ => T + 1 / ((φ k : ℝ) + 1)) Filter.atTop (nhds T) := by
      have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      simpa using h0.const_add T
    exact le_of_tendsto_of_tendsto hsφ htend (Filter.Eventually.of_forall fun k => hs_le (φ k))
  have hs₀_nonneg : s₀ ∈ Set.Ici (0 : ℝ) := q.rel_nonneg.trans hs₀_mem.1
  have hmem_ici : ∀ k, s (φ k) ∈ Set.Ici (0 : ℝ) :=
    fun k => q.rel_nonneg.trans (hs_mem (φ k)).1
  have hwithin : Filter.Tendsto (fun k => s (φ k)) Filter.atTop (nhdsWithin s₀ (Set.Ici 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsφ
      (Filter.Eventually.of_forall hmem_ici)
  have hpos_tend : Filter.Tendsto (fun k => γ.pos (s (φ k))) Filter.atTop (nhds (γ.pos s₀)) :=
    (γ.continuousOn_Ici s₀ hs₀_nonneg).tendsto.comp hwithin
  have hconst : Filter.Tendsto (fun k => γ.pos (s (φ k))) Filter.atTop (nhds q.pos) := by
    simp_rw [hs_eq]
    exact tendsto_const_nhds
  exact ⟨s₀, hs₀_mem.1, hs₀_le, tendsto_nhds_unique hpos_tend hconst⟩

/-- Every open-feasible trajectory attains its open makespan `openMakespan Q γ`. -/
public theorem openMakespan_valid {n : ℕ} {Q : Instance n} {γ : Trajectory}
    (hf : IsOpenFeasible Q γ) : IsOpenValid Q γ (openMakespan Q γ) := by
  have h0 : 0 ≤ openMakespan Q γ := le_openMakespan hf fun _ h => h.1
  have hne : { T : ℝ | IsOpenValid Q γ T }.Nonempty := hf
  refine ⟨h0, fun i => servedBy_of_forall_pos fun ε hε => ?_⟩
  rcases Real.lt_sInf_add_pos hne hε with ⟨T, hT, hTlt⟩
  exact (hT.2 i).mono (le_of_lt hTlt)

/-- Every closed-feasible trajectory attains its closed makespan `closedMakespan Q γ`. -/
public theorem closedMakespan_valid {n : ℕ} {Q : Instance n} {γ : Trajectory}
    (hf : IsClosedFeasible Q γ) : IsClosedValid Q γ (closedMakespan Q γ) := by
  have h0 : 0 ≤ closedMakespan Q γ := le_closedMakespan hf fun _ h => h.1.1
  have hne : { T : ℝ | IsClosedValid Q γ T }.Nonempty := hf
  have hall : AllServedBy Q γ (closedMakespan Q γ) := fun i =>
    servedBy_of_forall_pos fun ε hε => by
      rcases Real.lt_sInf_add_pos hne hε with ⟨T, hT, hTlt⟩
      exact (hT.1.2 i).mono (le_of_lt hTlt)
  have hzero : γ.pos (closedMakespan Q γ) = 0 := by
    by_contra hne'
    set δ : ℝ := |γ.pos (closedMakespan Q γ)|
    have hδ : 0 < δ := abs_pos.mpr hne'
    rcases Real.lt_sInf_add_pos hne (half_pos hδ) with ⟨T, hT, hTlt⟩
    have hTge : closedMakespan Q γ ≤ T := closedMakespan_le hT
    have hTlt' : T < closedMakespan Q γ + δ / 2 := hTlt
    have h1 := γ.unit_speed (closedMakespan Q γ) T h0 hT.1.1
    rw [hT.2, sub_zero, abs_sub_comm (closedMakespan Q γ) T,
      abs_of_nonneg (sub_nonneg.mpr hTge)] at h1
    linarith
  exact ⟨⟨h0, hall⟩, hzero⟩

public theorem openMakespan_le_closedMakespan {n : ℕ} {Q : Instance n} {γ : Trajectory}
    (hf : IsClosedFeasible Q γ) :
    openMakespan Q γ ≤ closedMakespan Q γ :=
  openMakespan_le (closedMakespan_valid hf).1

/-! ### Extrema inequalities and Lemma `lem:LOCATIONS` -/

public theorem leftExt_le {n : ℕ} (Q : Instance n) (i : Fin (n + 1)) :
    leftExt Q ≤ (Q.req i).pos :=
  Finset.inf'_le _ (Finset.mem_univ i)

public theorem le_rightExt {n : ℕ} (Q : Instance n) (i : Fin (n + 1)) :
    (Q.req i).pos ≤ rightExt Q :=
  Finset.le_sup' (fun j => (Q.req j).pos) (Finset.mem_univ i)

public theorem leftExt_nonpos {n : ℕ} (Q : Instance n) : leftExt Q ≤ 0 := by
  have h := leftExt_le Q 0
  rw [Q.req_zero] at h
  exact h

public theorem rightExt_nonneg {n : ℕ} (Q : Instance n) : 0 ≤ rightExt Q := by
  have h := le_rightExt Q 0
  rw [Q.req_zero] at h
  exact h

public theorem span_eq_right_sub_left {n : ℕ} (Q : Instance n) :
    span Q = rightExt Q - leftExt Q := by
  unfold span
  rw [abs_of_nonpos (leftExt_nonpos Q), abs_of_nonneg (rightExt_nonneg Q)]
  ring

public theorem span_nonneg {n : ℕ} (Q : Instance n) : 0 ≤ span Q := by
  unfold span; positivity

public theorem exists_eq_leftExt {n : ℕ} (Q : Instance n) :
    ∃ i : Fin (n + 1), (Q.req i).pos = leftExt Q := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_min_image Finset.univ (fun j => (Q.req j).pos) Finset.univ_nonempty
  refine ⟨i, le_antisymm ?_ (leftExt_le Q i)⟩
  exact Finset.le_inf' Finset.univ_nonempty _ fun j hj => hi j hj

public theorem exists_eq_rightExt {n : ℕ} (Q : Instance n) :
    ∃ i : Fin (n + 1), (Q.req i).pos = rightExt Q := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun j => (Q.req j).pos) Finset.univ_nonempty
  refine ⟨i, le_antisymm (le_rightExt Q i) ?_⟩
  exact Finset.sup'_le Finset.univ_nonempty _ fun j hj => hi j hj

public theorem predLeftExt_le {n : ℕ} (P : LocationsPred n) (i : Fin (n + 1)) :
    predLeftExt P ≤ P.pred i :=
  Finset.inf'_le _ (Finset.mem_univ i)

public theorem le_predRightExt {n : ℕ} (P : LocationsPred n) (i : Fin (n + 1)) :
    P.pred i ≤ predRightExt P :=
  Finset.le_sup' P.pred (Finset.mem_univ i)

public theorem predLeftExt_nonpos {n : ℕ} (P : LocationsPred n) : predLeftExt P ≤ 0 := by
  have h := predLeftExt_le P 0
  rw [P.pred_zero] at h
  exact h

public theorem predRightExt_nonneg {n : ℕ} (P : LocationsPred n) : 0 ≤ predRightExt P := by
  have h := le_predRightExt P 0
  rw [P.pred_zero] at h
  exact h

public theorem exists_eq_predLeftExt {n : ℕ} (P : LocationsPred n) :
    ∃ i : Fin (n + 1), P.pred i = predLeftExt P := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_min_image Finset.univ P.pred Finset.univ_nonempty
  refine ⟨i, le_antisymm ?_ (predLeftExt_le P i)⟩
  exact Finset.le_inf' Finset.univ_nonempty _ fun j hj => hi j hj

public theorem exists_eq_predRightExt {n : ℕ} (P : LocationsPred n) :
    ∃ i : Fin (n + 1), P.pred i = predRightExt P := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_max_image Finset.univ P.pred Finset.univ_nonempty
  refine ⟨i, le_antisymm (le_predRightExt P i) ?_⟩
  exact Finset.sup'_le Finset.univ_nonempty _ fun j hj => hi j hj

public theorem abs_sub_pred_le_maxPredErr {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    (i : Fin (n + 1)) : |(Q.req i).pos - P.pred i| ≤ maxPredErr Q P :=
  Finset.le_sup' (fun j => |(Q.req j).pos - P.pred j|) (Finset.mem_univ i)

public theorem maxPredErr_nonneg {n : ℕ} (Q : Instance n) (P : LocationsPred n) :
    0 ≤ maxPredErr Q P :=
  (abs_nonneg _).trans (abs_sub_pred_le_maxPredErr Q P 0)

public theorem maxPredErr_eq_eta_mul_span {n : ℕ} {Q : Instance n} (P : LocationsPred n)
    (hspan : 0 < span Q) :
    maxPredErr Q P = eta Q P * span Q := by
  unfold eta
  rw [div_mul_cancel₀ _ hspan.ne']

public theorem finalErr_eq_delta_mul_span {n : ℕ} {Q : Instance n} (f' : Fin (n + 1))
    (hspan : 0 < span Q) :
    finalErr Q f' = delta Q f' * span Q := by
  unfold delta
  rw [div_mul_cancel₀ _ hspan.ne']

public theorem rel_le_lastRel {n : ℕ} (Q : Instance n) (i : Fin (n + 1)) :
    (Q.req i).rel ≤ lastRel Q :=
  Finset.le_sup' (fun j => (Q.req j).rel) (Finset.mem_univ i)

public theorem lastRel_nonneg {n : ℕ} (Q : Instance n) : 0 ≤ lastRel Q :=
  (Q.req 0).rel_nonneg.trans (rel_le_lastRel Q 0)

public theorem exists_eq_lastRel {n : ℕ} (Q : Instance n) :
    ∃ i : Fin (n + 1), (Q.req i).rel = lastRel Q := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun j => (Q.req j).rel) Finset.univ_nonempty
  refine ⟨i, le_antisymm (rel_le_lastRel Q i) ?_⟩
  exact Finset.sup'_le Finset.univ_nonempty _ fun j hj => hi j hj

/-- **Lemma `lem:LOCATIONS`** (`main.tex:325-329`):
`|L_P| ≥ |R_P|` implies `|L| ≥ |R| - 2M`, and `|R_P| ≥ |L_P|` implies `|R| ≥ |L| - 2M`. -/
public theorem lemma_LOCATIONS {n : ℕ} (Q : Instance n) (P : LocationsPred n) :
    (|predLeftExt P| ≥ |predRightExt P| → |leftExt Q| ≥ |rightExt Q| - 2 * maxPredErr Q P) ∧
    (|predRightExt P| ≥ |predLeftExt P| → |rightExt Q| ≥ |leftExt Q| - 2 * maxPredErr Q P) := by
  have hL : leftExt Q ≤ 0 := leftExt_nonpos Q
  have hR : 0 ≤ rightExt Q := rightExt_nonneg Q
  have hLP : predLeftExt P ≤ 0 := predLeftExt_nonpos P
  have hRP : 0 ≤ predRightExt P := predRightExt_nonneg P
  obtain ⟨iLP, hiLP⟩ := exists_eq_predLeftExt P
  obtain ⟨iRP, hiRP⟩ := exists_eq_predRightExt P
  obtain ⟨iL, hiL⟩ := exists_eq_leftExt Q
  obtain ⟨iR, hiR⟩ := exists_eq_rightExt Q
  have h1 : |leftExt Q| ≥ |predLeftExt P| - maxPredErr Q P := by
    have herr := abs_sub_pred_le_maxPredErr Q P iLP
    rw [hiLP] at herr
    have hle := leftExt_le Q iLP
    rw [abs_of_nonpos hL, abs_of_nonpos hLP]
    linarith [(abs_le.mp herr).2]
  have h2 : |rightExt Q| ≤ |predRightExt P| + maxPredErr Q P := by
    have herrR := abs_sub_pred_le_maxPredErr Q P iR
    have hpR := le_predRightExt P iR
    rw [hiR] at herrR
    rw [abs_of_nonneg hR, abs_of_nonneg hRP]
    linarith [(abs_le.mp herrR).2]
  have h3 : |rightExt Q| ≥ |predRightExt P| - maxPredErr Q P := by
    have herr := abs_sub_pred_le_maxPredErr Q P iRP
    rw [hiRP] at herr
    have hge := le_rightExt Q iRP
    rw [abs_of_nonneg hR, abs_of_nonneg hRP]
    linarith [(abs_le.mp herr).1]
  have h4 : |leftExt Q| ≤ |predLeftExt P| + maxPredErr Q P := by
    have herrL := abs_sub_pred_le_maxPredErr Q P iL
    have hpL := predLeftExt_le P iL
    rw [hiL] at herrL
    rw [abs_of_nonpos hL, abs_of_nonpos hLP]
    linarith [(abs_le.mp herrL).1]
  constructor <;> intro h <;> linarith

/-! ### Semantic API characterization lemmas -/

public theorem openMakespan_eq_sInf {n : ℕ} (Q : Instance n) (γ : Trajectory) :
    openMakespan Q γ = sInf { T : ℝ | IsOpenValid Q γ T } := rfl

public theorem closedMakespan_eq_sInf {n : ℕ} (Q : Instance n) (γ : Trajectory) :
    closedMakespan Q γ = sInf { T : ℝ | IsClosedValid Q γ T } := rfl

public theorem openOpt_eq_sInf {n : ℕ} (Q : Instance n) :
    openOpt Q = sInf { T : ℝ | ∃ γ : Trajectory, IsOpenValid Q γ T } := rfl

public theorem closedOpt_eq_sInf {n : ℕ} (Q : Instance n) :
    closedOpt Q = sInf { T : ℝ | ∃ γ : Trajectory, IsClosedValid Q γ T } := rfl

public theorem finalErr_eq_sInf {n : ℕ} (Q : Instance n) (f' : Fin (n + 1)) :
    finalErr Q f' = sInf { d : ℝ | ∃ f : Fin (n + 1),
      IsOptFinalReq Q f ∧ d = |(Q.req f').pos - (Q.req f).pos| } :=
  rfl

public theorem eta_eq_div {n : ℕ} (Q : Instance n) (P : LocationsPred n) :
    eta Q P = maxPredErr Q P / span Q := rfl

public theorem delta_eq_div {n : ℕ} (Q : Instance n) (f' : Fin (n + 1)) :
    delta Q f' = finalErr Q f' / span Q := rfl

public theorem le_leftExt_of_forall {n : ℕ} (Q : Instance n) {c : ℝ}
    (h : ∀ i : Fin (n + 1), c ≤ (Q.req i).pos) : c ≤ leftExt Q :=
  Finset.le_inf' Finset.univ_nonempty _ fun i _ => h i

public theorem rightExt_le_of_forall {n : ℕ} (Q : Instance n) {c : ℝ}
    (h : ∀ i : Fin (n + 1), (Q.req i).pos ≤ c) : rightExt Q ≤ c :=
  Finset.sup'_le Finset.univ_nonempty _ fun i _ => h i

public theorem le_predLeftExt_of_forall {n : ℕ} (P : LocationsPred n) {c : ℝ}
    (h : ∀ i : Fin (n + 1), c ≤ P.pred i) : c ≤ predLeftExt P :=
  Finset.le_inf' Finset.univ_nonempty _ fun i _ => h i

public theorem predRightExt_le_of_forall {n : ℕ} (P : LocationsPred n) {c : ℝ}
    (h : ∀ i : Fin (n + 1), P.pred i ≤ c) : predRightExt P ≤ c :=
  Finset.sup'_le Finset.univ_nonempty _ fun i _ => h i

public theorem maxPredErr_le_of_forall {n : ℕ} (Q : Instance n) (P : LocationsPred n) {c : ℝ}
    (h : ∀ i : Fin (n + 1), |(Q.req i).pos - P.pred i| ≤ c) : maxPredErr Q P ≤ c :=
  Finset.sup'_le Finset.univ_nonempty _ fun i _ => h i

public theorem lastRel_le_of_forall {n : ℕ} (Q : Instance n) {c : ℝ}
    (h : ∀ i : Fin (n + 1), (Q.req i).rel ≤ c) : lastRel Q ≤ c :=
  Finset.sup'_le Finset.univ_nonempty _ fun i _ => h i

public theorem mem_outstandingSet {n : ℕ} (Q : Instance n) (γ : Trajectory) (t : ℝ)
    (i : Fin (n + 1)) :
    i ∈ outstandingSet Q γ t ↔ ¬ (Q.req i).ServedBy γ t := by
  classical
  unfold outstandingSet
  simp

public theorem leftOut_le_pos {n : ℕ} (Q : Instance n) (γ : Trajectory) (t : ℝ) :
    leftOut Q γ t ≤ γ.pos t :=
  Finset.inf'_le id (by simp)

public theorem leftOut_le_of_not_served {n : ℕ} (Q : Instance n) (γ : Trajectory) (t : ℝ)
    {i : Fin (n + 1)} (hi : ¬ (Q.req i).ServedBy γ t) :
    leftOut Q γ t ≤ (Q.req i).pos := by
  refine Finset.inf'_le id ?_
  simp only [Finset.mem_union, Finset.mem_image, mem_outstandingSet]
  exact Or.inl ⟨i, hi, rfl⟩

public theorem le_leftOut_of_forall {n : ℕ} (Q : Instance n) (γ : Trajectory) (t : ℝ) {c : ℝ}
    (hpos : c ≤ γ.pos t)
    (hreq : ∀ i : Fin (n + 1), ¬ (Q.req i).ServedBy γ t → c ≤ (Q.req i).pos) :
    c ≤ leftOut Q γ t := by
  refine Finset.le_inf' _ id fun x hx => ?_
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, mem_outstandingSet] at hx
  rcases hx with ⟨i, hi, rfl⟩ | rfl
  · exact hreq i hi
  · exact hpos

public theorem leftUnrelOpenGe_eq_leftUnrelGe {n : ℕ} (Q : Instance n) (t : ℝ) :
    leftUnrelOpenGe Q t = leftUnrelGe Q (rightExt Q) t := rfl

public theorem leftUnrelGe_le_lim {n : ℕ} (Q : Instance n) (lim t : ℝ) :
    leftUnrelGe Q lim t ≤ lim := by
  classical
  unfold leftUnrelGe
  exact Finset.inf'_le id (by simp)

public theorem leftUnrelGe_le_of_rel_ge {n : ℕ} (Q : Instance n) (lim t : ℝ)
    {i : Fin (n + 1)} (hi : t ≤ (Q.req i).rel) :
    leftUnrelGe Q lim t ≤ (Q.req i).pos := by
  classical
  unfold leftUnrelGe
  refine Finset.inf'_le id ?_
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inl ⟨i, hi, rfl⟩

public theorem le_leftUnrelGe_of_forall {n : ℕ} (Q : Instance n) (lim t c : ℝ)
    (hlim : c ≤ lim) (hreq : ∀ i : Fin (n + 1), t ≤ (Q.req i).rel → c ≤ (Q.req i).pos) :
    c ≤ leftUnrelGe Q lim t := by
  classical
  unfold leftUnrelGe
  refine Finset.le_inf' _ id fun x hx => ?_
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hx
  rcases hx with ⟨i, hi, rfl⟩ | rfl
  · exact hreq i hi
  · exact hlim

public theorem exists_eq_leftUnrelGe {n : ℕ} (Q : Instance n) (lim t : ℝ) :
    leftUnrelGe Q lim t = lim ∨
      ∃ i : Fin (n + 1), t ≤ (Q.req i).rel ∧ leftUnrelGe Q lim t = (Q.req i).pos := by
  classical
  unfold leftUnrelGe
  rcases Finset.exists_mem_eq_inf'
    (s := ((Finset.univ.filter (fun i => t ≤ (Q.req i).rel)).image
      (fun i => (Q.req i).pos)) ∪ {lim})
    (by simp) id with ⟨x, hx, hEq⟩
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hx
  rcases hx with ⟨i, hi, rfl⟩ | rfl
  · exact Or.inr ⟨i, hi, hEq⟩
  · exact Or.inl hEq

end

end Papers.arxiv_2206_00655
