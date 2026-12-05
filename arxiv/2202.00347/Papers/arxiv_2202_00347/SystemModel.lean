module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Zhang, "Finite-time enclosing control
   for multiple moving targets: a continuous estimator approach", arXiv:2202.00347,
   https://arxiv.org/abs/2202.00347. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Multi-Agent Enclosing Problem Formulation and Planar Angular Kinematics

Formalizes Section III (`Problem formulation`) and the Section VI benchmark configuration of
Liang Zhang, *"Finite-time enclosing control for multiple moving targets: a continuous estimator
approach"* (`arXiv:2202.00347`):

1. **Planar agents and communication/observation topology**:
   follower and leader trajectories in $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), undirected
   connected follower communication graph (`UndirectedConnectedTopology`), bipartite target
   observation neighborhoods (`observedLeaders`, `observingFollowers`, `LeastObservation`),
   and bounded unknown leader velocities (`BoundedLeaderVelocity`).
2. **Leader average position (LAP) and polar enclosing coordinates**:
   `leaderAveragePos`, `relPos`, `planarAngle` ($\theta_i = \mathrm{atan2}(\Delta p_i^y,
   \Delta p_i^x)$ via `Complex.arg`), cyclic successor `cyclicNext`, wrapped included angles
   `includedAngle`, and the $2\pi$-sum identity `sum_includedAngle_eq_two_pi_of_strictMono`.
3. **Admissible spacing pattern and Section VI benchmark configuration**:
   `SpacingPattern`, `IsAdmissiblePattern`, and the explicit 4-follower, 2-leader benchmark
   configuration from Section VI (`benchmarkPattern`, `benchmarkLeaderVel`,
   `benchmark_jointly_admissible`).

## Main declarations

* `Papers.arxiv_2202_00347.Vec2`, `Papers.arxiv_2202_00347.UndirectedConnectedTopology`,
  `Papers.arxiv_2202_00347.observedLeaders`, `Papers.arxiv_2202_00347.observingFollowers`,
  `Papers.arxiv_2202_00347.LeastObservation`, `Papers.arxiv_2202_00347.BoundedLeaderVelocity`.
* `Papers.arxiv_2202_00347.IsLeaderTrajectory`, `Papers.arxiv_2202_00347.IsFollowerTrajectory`,
  `Papers.arxiv_2202_00347.leaderAveragePos`, `Papers.arxiv_2202_00347.relPos`,
  `Papers.arxiv_2202_00347.planarAngle`, `Papers.arxiv_2202_00347.cyclicNext`,
  `Papers.arxiv_2202_00347.angleWrapOffset`, `Papers.arxiv_2202_00347.includedAngle`,
  `Papers.arxiv_2202_00347.sum_includedAngle_eq_two_pi_of_strictMono`.
* `Papers.arxiv_2202_00347.SpacingPattern`, `Papers.arxiv_2202_00347.IsAdmissiblePattern`,
  `Papers.arxiv_2202_00347.benchmarkPattern`, `Papers.arxiv_2202_00347.benchmarkLeaderVel`,
  `Papers.arxiv_2202_00347.benchmark_jointly_admissible`.

## Source correspondence

* `contineous_main.tex` (`arXiv:2202.00347`):
  - , : `IsLeaderTrajectory`,
    `IsFollowerTrajectory`.
  - : `UndirectedConnectedTopology`.
  - : `LeastObservation`.
  - : `BoundedLeaderVelocity`.
  - : `leaderAveragePos` (summing over all $m$ leaders in
    $\mathcal{V}_L$).
  - Section III polar coordinates and spacing pattern $\mathbb{P} = \{w_d, \rho_d, \mathbf{a}\}$:
    `relPos`, `planarAngle`, `cyclicNext`, `angleWrapOffset`, `includedAngle`, `SpacingPattern`,
    `IsAdmissiblePattern`.
  - Section VI (`Tab. initialPositions`, `Tab. ControllerParameters`): `benchmarkPattern`,
    `benchmarkLeaderVel`, `benchmark_jointly_admissible`.

## Formalization Notes

* Equation (4) (, `contineous_main.tex:307`) prints the summation index
  as $i \in \mathcal{V}_F$ instead of $i \in \mathcal{V}_L$; `leaderAveragePos` sums over the $m$
  leaders `Fin m`, matching line 427 of the proof.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2202_00347

/-- Planar Euclidean state space $\mathbb{R}^2$ equipped with the Euclidean $2$-norm. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a planar vector `[x, y]ᵀ` in `Vec2`. -/
@[expose] noncomputable def mkVec2 (x y : ℝ) : Vec2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

theorem mkVec2_apply (x y : ℝ) (i : Fin 2) : mkVec2 x y i = ![x, y] i := rfl

@[simp]
theorem mkVec2_apply_zero (x y : ℝ) : mkVec2 x y 0 = x := rfl

@[simp]
theorem mkVec2_apply_one (x y : ℝ) : mkVec2 x y 1 = y := rfl

/-- Squared Euclidean norm of `v : Vec2` equals `v 0 ^ 2 + v 1 ^ 2`. -/
theorem norm_sq_vec2 (v : Vec2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Euclidean norm of `v : Vec2` equals `Real.sqrt (v 0 ^ 2 + v 1 ^ 2)`. -/
theorem norm_vec2_eq_sqrt (v : Vec2) : ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  rw [← norm_sq_vec2, Real.sqrt_sq (norm_nonneg v)]

/-! ### 1. Communication and Observation Topology (Assumptions 1–3) -/

/-- **Assumption 1**: the follower communication graph `G` on
`Fin n` is undirected and connected, with binary adjacency weights `adjWeight G i j ∈ {0, 1}`. -/
@[expose] def UndirectedConnectedTopology {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected

theorem undirectedConnectedTopology_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    UndirectedConnectedTopology G = G.Connected := rfl

@[simp, grind =]
theorem undirectedConnectedTopology_iff {n : ℕ} {G : SimpleGraph (Fin n)} :
    UndirectedConnectedTopology G ↔ G.Connected := Iff.rfl

/-- Binary adjacency entry $a_{ij} \in \{0, 1\}$ of a simple graph `G`. -/
@[expose] noncomputable def adjWeight {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i j : Fin n) : ℝ :=
  if G.Adj i j then 1 else 0

theorem adjWeight_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    adjWeight G i j = if G.Adj i j then 1 else 0 := rfl

@[simp]
theorem adjWeight_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {i j : Fin n}
    (h : G.Adj i j) : adjWeight G i j = 1 :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

@[simp]
theorem adjWeight_of_not_adj {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {i j : Fin n}
    (h : ¬ G.Adj i j) : adjWeight G i j = 0 :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

theorem adjWeight_symm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i j : Fin n) : adjWeight G i j = adjWeight G j i := by
  simp only [adjWeight, G.adj_comm]

theorem adjWeight_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i j : Fin n) : 0 ≤ adjWeight G i j := by
  rw [adjWeight_def]
  split_ifs <;> norm_num

/-- Set $\mathbf{N}_i^T$ of leaders observed by follower `i`. -/
@[expose] def observedLeaders {n m : ℕ} (obs : Fin n → Fin m → Prop) [DecidableRel obs]
    (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ obs i j

theorem observedLeaders_def {n m : ℕ} (obs : Fin n → Fin m → Prop) [DecidableRel obs]
    (i : Fin n) : observedLeaders obs i = Finset.univ.filter fun j ↦ obs i j := rfl

@[simp]
theorem mem_observedLeaders {n m : ℕ} (obs : Fin n → Fin m → Prop) [DecidableRel obs]
    (i : Fin n) (j : Fin m) : j ∈ observedLeaders obs i ↔ obs i j := by
  simp [observedLeaders_def]

/-- Set $\mathbf{N}_j^F$ of followers observing leader `j`. -/
@[expose] def observingFollowers {n m : ℕ} (obs : Fin n → Fin m → Prop) [DecidableRel obs]
    (j : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ obs i j

theorem observingFollowers_def {n m : ℕ} (obs : Fin n → Fin m → Prop) [DecidableRel obs]
    (j : Fin m) : observingFollowers obs j = Finset.univ.filter fun i ↦ obs i j := rfl

@[simp]
theorem mem_observingFollowers {n m : ℕ} (obs : Fin n → Fin m → Prop) [DecidableRel obs]
    (i : Fin n) (j : Fin m) : i ∈ observingFollowers obs j ↔ obs i j := by
  simp [observingFollowers_def]

theorem mem_observedLeaders_iff_mem_observingFollowers {n m : ℕ}
    (obs : Fin n → Fin m → Prop) [DecidableRel obs] (i : Fin n) (j : Fin m) :
    j ∈ observedLeaders obs i ↔ i ∈ observingFollowers obs j := by
  simp

/-- **Assumption 2**: every leader $j \in \mathcal{V}_L$ is
observed by at least one follower $i \in \mathcal{V}_F$. -/
@[expose] def LeastObservation {n m : ℕ} (obs : Fin n → Fin m → Prop) [DecidableRel obs] : Prop :=
  ∀ j : Fin m, (observingFollowers obs j).Nonempty

theorem leastObservation_def {n m : ℕ} (obs : Fin n → Fin m → Prop) [DecidableRel obs] :
    LeastObservation obs = (∀ j : Fin m, (observingFollowers obs j).Nonempty) := rfl

@[simp, grind =]
theorem leastObservation_iff {n m : ℕ} (obs : Fin n → Fin m → Prop) [DecidableRel obs] :
    LeastObservation obs ↔ ∀ j : Fin m, (observingFollowers obs j).Nonempty := Iff.rfl

/-- **Assumption 3**: there exists a known constant
$\beta > 0$ bounding the Euclidean speed $\lVert \mathbf{v}_i(t)\rVert_2 \le \beta$ of every leader
$i \in \mathcal{V}_L$ for all $t \ge 0$. -/
@[expose] def BoundedLeaderVelocity (m : ℕ) (vL : ℝ → Fin m → Vec2) (β : ℝ) : Prop :=
  0 < β ∧ ∀ i : Fin m, ∀ t ≥ 0, ‖vL t i‖ ≤ β

theorem boundedLeaderVelocity_def (m : ℕ) (vL : ℝ → Fin m → Vec2) (β : ℝ) :
    BoundedLeaderVelocity m vL β = (0 < β ∧ ∀ i : Fin m, ∀ t ≥ 0, ‖vL t i‖ ≤ β) := rfl

@[simp, grind =]
theorem boundedLeaderVelocity_iff (m : ℕ) (vL : ℝ → Fin m → Vec2) (β : ℝ) :
    BoundedLeaderVelocity m vL β ↔ 0 < β ∧ ∀ i : Fin m, ∀ t ≥ 0, ‖vL t i‖ ≤ β := Iff.rfl

/-! ### 2. Leader-Follower Dynamics and Leader Average Position (LAP) -/

/-- Leader dynamics $\dot{\mathbf{p}}_i^t(t) = \mathbf{v}_i(t)$ for $t \ge 0$. -/
@[expose] def IsLeaderTrajectory (m : ℕ) (pL vL : ℝ → Fin m → Vec2) : Prop :=
  ∀ i : Fin m, ∀ t ≥ 0, HasDerivAt (fun s ↦ pL s i) (vL t i) t

theorem isLeaderTrajectory_def (m : ℕ) (pL vL : ℝ → Fin m → Vec2) :
    IsLeaderTrajectory m pL vL =
      (∀ i : Fin m, ∀ t ≥ 0, HasDerivAt (fun s ↦ pL s i) (vL t i) t) := rfl

@[simp, grind =]
theorem isLeaderTrajectory_iff (m : ℕ) (pL vL : ℝ → Fin m → Vec2) :
    IsLeaderTrajectory m pL vL ↔
      ∀ i : Fin m, ∀ t ≥ 0, HasDerivAt (fun s ↦ pL s i) (vL t i) t := Iff.rfl

/-- Follower dynamics $\dot{\mathbf{p}}_i(t) = \mathbf{u}_i(t)$ for $t \ge 0$. -/
@[expose] def IsFollowerTrajectory (n : ℕ) (pF uF : ℝ → Fin n → Vec2) : Prop :=
  ∀ i : Fin n, ∀ t ≥ 0, HasDerivAt (fun s ↦ pF s i) (uF t i) t

theorem isFollowerTrajectory_def (n : ℕ) (pF uF : ℝ → Fin n → Vec2) :
    IsFollowerTrajectory n pF uF =
      (∀ i : Fin n, ∀ t ≥ 0, HasDerivAt (fun s ↦ pF s i) (uF t i) t) := rfl

@[simp, grind =]
theorem isFollowerTrajectory_iff (n : ℕ) (pF uF : ℝ → Fin n → Vec2) :
    IsFollowerTrajectory n pF uF ↔
      ∀ i : Fin n, ∀ t ≥ 0, HasDerivAt (fun s ↦ pF s i) (uF t i) t := Iff.rfl

/-- Leader's Average Position (LAP) $\bar{\mathbf{p}}^t = \frac{1}{m}\sum_{j=1}^m
\mathbf{p}_j^t$. -/
@[expose] noncomputable def leaderAveragePos {m : ℕ} (pL : Fin m → Vec2) : Vec2 :=
  ((m : ℝ)⁻¹) • ∑ j : Fin m, pL j

theorem leaderAveragePos_def {m : ℕ} (pL : Fin m → Vec2) :
    leaderAveragePos pL = ((m : ℝ)⁻¹) • ∑ j : Fin m, pL j := rfl

/-- Derivative of the time-varying LAP along a leader trajectory:
$\dot{\bar{\mathbf{p}}}^t(t) = \frac{1}{m}\sum_{j=1}^m \mathbf{v}_j(t)$. -/
theorem hasDerivAt_leaderAveragePos {m : ℕ} {pL vL : ℝ → Fin m → Vec2}
    (hp : IsLeaderTrajectory m pL vL) {t : ℝ} (ht : t ≥ 0) :
    HasDerivAt (fun s ↦ leaderAveragePos (pL s))
      (((m : ℝ)⁻¹) • ∑ j : Fin m, vL t j) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ j : Fin m, pL s j) (∑ j : Fin m, vL t j) t := by
    simpa using HasDerivAt.fun_sum fun j _ ↦ hp j t ht
  exact hsum.const_smul ((m : ℝ)⁻¹)

/-- Speed bound on the time-varying LAP under `BoundedLeaderVelocity`:
$\lVert \dot{\bar{\mathbf{p}}}^t(t)\rVert_2 \le \beta$ for $m > 0$ and $t \ge 0$. -/
theorem norm_leaderAverageVel_le {m : ℕ} (hm : 0 < m) {vL : ℝ → Fin m → Vec2} {β : ℝ}
    (hv : BoundedLeaderVelocity m vL β) {t : ℝ} (ht : t ≥ 0) :
    ‖((m : ℝ)⁻¹) • ∑ j : Fin m, vL t j‖ ≤ β := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
  calc (m : ℝ)⁻¹ * ‖∑ j : Fin m, vL t j‖
      ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, ‖vL t j‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm_pos.le)
    _ ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, β :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hv.2 j t ht)
          (inv_nonneg.mpr hm_pos.le)
    _ = (m : ℝ)⁻¹ * ((m : ℝ) * β) := by simp
    _ = β := inv_mul_cancel_left₀ hm_pos.ne' β

/-! ### 3. Polar Coordinates, Wrapped Included Angles, and Spacing Patterns -/

/-- Relative position vector $\Delta \mathbf{p}_i = \mathbf{p}_i - \bar{\mathbf{p}}^t$ of
follower `i` with respect to the LAP. -/
@[expose] noncomputable def relPos {n m : ℕ} (pF : Fin n → Vec2) (pL : Fin m → Vec2) (i : Fin n) :
    Vec2 :=
  pF i - leaderAveragePos pL

theorem relPos_def {n m : ℕ} (pF : Fin n → Vec2) (pL : Fin m → Vec2) (i : Fin n) :
    relPos pF pL i = pF i - leaderAveragePos pL := rfl

/-- Planar polar angle $\theta = \mathrm{atan2}(\Delta y, \Delta x) \in (-\pi, \pi]$ of a
planar vector `v : Vec2`. -/
@[expose] noncomputable def planarAngle (v : Vec2) : ℝ :=
  Complex.arg (⟨v 0, v 1⟩ : ℂ)

theorem planarAngle_def (v : Vec2) : planarAngle v = Complex.arg (⟨v 0, v 1⟩ : ℂ) := rfl

theorem neg_pi_lt_planarAngle (v : Vec2) : -Real.pi < planarAngle v :=
  Complex.neg_pi_lt_arg _

theorem planarAngle_le_pi (v : Vec2) : planarAngle v ≤ Real.pi :=
  Complex.arg_le_pi _

/-- Cartesian decomposition `v = ‖v‖ • [cos (planarAngle v), sin (planarAngle v)]ᵀ`. -/
theorem vec2_eq_norm_smul_cos_sin (v : Vec2) :
    v = ‖v‖ • mkVec2 (Real.cos (planarAngle v)) (Real.sin (planarAngle v)) := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hnorm : ‖z‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg z) (norm_nonneg v), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, norm_sq_vec2]
    dsimp [z]
    ring
  have hre : ‖z‖ * Real.cos (Complex.arg z) = v 0 := Complex.norm_mul_cos_arg z
  have him : ‖z‖ * Real.sin (Complex.arg z) = v 1 := Complex.norm_mul_sin_arg z
  ext i
  fin_cases i
  · simp [planarAngle_def, z, ← hnorm, hre]
  · simp [planarAngle_def, z, ← hnorm, him]

/-- Cyclic successor index $i_+ = i + 1 \pmod n$ on `Fin n`. -/
@[expose] def cyclicNext {n : ℕ} [NeZero n] (i : Fin n) : Fin n :=
  i + 1

@[simp]
theorem cyclicNext_apply {n : ℕ} [NeZero n] (i : Fin n) : cyclicNext i = i + 1 := rfl

/-- $2\pi$ wrap-around offset $\varsigma_i \in \{0, 2\pi\}$ for angular differences. -/
@[expose] noncomputable def angleWrapOffset (dθ : ℝ) : ℝ :=
  if 0 ≤ dθ then 0 else 2 * Real.pi

theorem angleWrapOffset_def (dθ : ℝ) :
    angleWrapOffset dθ = if 0 ≤ dθ then 0 else 2 * Real.pi := rfl

@[simp]
theorem angleWrapOffset_of_nonneg {dθ : ℝ} (hdθ : 0 ≤ dθ) : angleWrapOffset dθ = 0 :=
  ite_eq_left_iff.mpr fun hn ↦ absurd hdθ hn

@[simp]
theorem angleWrapOffset_of_neg {dθ : ℝ} (hdθ : dθ < 0) : angleWrapOffset dθ = 2 * Real.pi :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_le.mpr hdθ)

theorem angleWrapOffset_nonneg (dθ : ℝ) : 0 ≤ angleWrapOffset dθ := by
  rw [angleWrapOffset_def]
  split_ifs <;> positivity

theorem add_angleWrapOffset_nonneg {dθ : ℝ} (hdθ : -2 * Real.pi ≤ dθ) :
    0 ≤ dθ + angleWrapOffset dθ := by
  rw [angleWrapOffset_def]
  split_ifs with h <;> linarith

/-- Wrapped included angle $\bar{\theta}_i = \theta_{i_+} - \theta_i + \varsigma_i$ from follower
`i` to its cyclic successor `cyclicNext i`. -/
@[expose] noncomputable def includedAngle {n : ℕ} [NeZero n] (θ : Fin n → ℝ) (i : Fin n) : ℝ :=
  θ (cyclicNext i) - θ i + angleWrapOffset (θ (cyclicNext i) - θ i)

theorem includedAngle_def {n : ℕ} [NeZero n] (θ : Fin n → ℝ) (i : Fin n) :
    includedAngle θ i = θ (cyclicNext i) - θ i + angleWrapOffset (θ (cyclicNext i) - θ i) := rfl

/-- For any strictly increasing angular sequence $\theta_0 < \theta_1 < \dots < \theta_{n-1}$
($n \ge 2$), the wrapped included angles $\bar{\theta}_i$ sum identically to $2\pi$. -/
theorem sum_includedAngle_eq_two_pi_of_strictMono {n : ℕ} [NeZero n] (hn : 2 ≤ n) {θ : Fin n → ℝ}
    (hmono : StrictMono θ) :
    ∑ i : Fin n, includedAngle θ i = 2 * Real.pi := by
  have h_split : ∀ i : Fin n,
      includedAngle θ i = (θ (cyclicNext i) - θ i) + angleWrapOffset (θ (cyclicNext i) - θ i) :=
    fun _ ↦ rfl
  simp_rw [h_split, Finset.sum_add_distrib]
  have h_tel : ∑ i : Fin n, (θ (cyclicNext i) - θ i) = 0 := by
    have hperm : ∑ i : Fin n, θ (cyclicNext i) = ∑ i : Fin n, θ i :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin n)) θ
    rw [Finset.sum_sub_distrib, hperm, sub_self]
  have h_wrap : ∑ i : Fin n, angleWrapOffset (θ (cyclicNext i) - θ i) = 2 * Real.pi := by
    let last : Fin n := ⟨n - 1, by omega⟩
    have h1mod : (1 : Fin n).1 = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    have hlast_next : cyclicNext last = ⟨0, by omega⟩ := by
      ext
      simp only [cyclicNext, last, Fin.val_add, h1mod]
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have h_single : ∀ i : Fin n,
        angleWrapOffset (θ (cyclicNext i) - θ i) = if i = last then 2 * Real.pi else 0 := by
      intro i
      by_cases hi : i = last
      · subst hi
        have hlt : θ (cyclicNext last) < θ last := by
          rw [hlast_next]
          exact hmono (Fin.lt_def.mpr (by dsimp [last]; omega))
        rw [angleWrapOffset_of_neg (sub_neg.mpr hlt)]
        simp
      · have hi_lt : i.1 < n - 1 := by
          have hne : i.1 ≠ n - 1 := fun h ↦ hi (Fin.ext h)
          omega
        have hnext_val : (cyclicNext i).1 = i.1 + 1 := by
          simp only [cyclicNext, Fin.val_add, h1mod]
          exact Nat.mod_eq_of_lt (by omega)
        have hlt : θ i < θ (cyclicNext i) :=
          hmono (Fin.lt_def.mpr (by rw [hnext_val]; omega))
        rw [angleWrapOffset_of_nonneg (sub_nonneg.mpr hlt.le)]
        simp [hi]
    simp_rw [h_single, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  linarith

/-- Predefined enclosing spacing pattern $\mathbb{P} = \{w_d, \rho_d, \mathbf{a}\}$ consisting of
desired angular velocity $w_d$, desired encircling radius $\rho_d$, and desired included angles
$a_1, \dots, a_n$. -/
@[ext]
structure SpacingPattern (n : ℕ) where
  /-- Desired constant angular rotation speed $w_d > 0$ around the LAP. -/
  desiredAngularVel : ℝ
  /-- Desired encircling radius $\rho_d > 0$ centered at the LAP. -/
  desiredRadius : ℝ
  /-- Desired wrapped included angles $a_i > 0$ between consecutive followers. -/
  desiredAngles : Fin n → ℝ

/-- Admissibility of a spacing pattern $\mathbb{P}$ with respect to leader positions `pL`:
$w_d > 0$, $a_i > 0$ for all $i$, $\sum_{i=1}^n a_i = 2\pi$, and
$\rho_d > \max_{j \in \mathcal{V}_L} \lVert \mathbf{p}_j^t - \bar{\mathbf{p}}^t\rVert_2$. -/
@[expose] def IsAdmissiblePattern {n m : ℕ} (P : SpacingPattern n) (pL : Fin m → Vec2) : Prop :=
  0 < P.desiredAngularVel ∧
    0 < P.desiredRadius ∧
    (∀ i : Fin n, 0 < P.desiredAngles i) ∧
    (∑ i : Fin n, P.desiredAngles i = 2 * Real.pi) ∧
    ∀ j : Fin m, ‖pL j - leaderAveragePos pL‖ < P.desiredRadius

theorem isAdmissiblePattern_def {n m : ℕ} (P : SpacingPattern n) (pL : Fin m → Vec2) :
    IsAdmissiblePattern P pL =
      (0 < P.desiredAngularVel ∧
        0 < P.desiredRadius ∧
        (∀ i : Fin n, 0 < P.desiredAngles i) ∧
        (∑ i : Fin n, P.desiredAngles i = 2 * Real.pi) ∧
        ∀ j : Fin m, ‖pL j - leaderAveragePos pL‖ < P.desiredRadius) := rfl

@[simp, grind =]
theorem isAdmissiblePattern_iff {n m : ℕ} {P : SpacingPattern n} {pL : Fin m → Vec2} :
    IsAdmissiblePattern P pL ↔
      0 < P.desiredAngularVel ∧
        0 < P.desiredRadius ∧
        (∀ i : Fin n, 0 < P.desiredAngles i) ∧
        (∑ i : Fin n, P.desiredAngles i = 2 * Real.pi) ∧
        ∀ j : Fin m, ‖pL j - leaderAveragePos pL‖ < P.desiredRadius := Iff.rfl

/-! ### 4. Section V Non-Degenerate Benchmark Configuration -/

/-- Desired spacing pattern $\mathbb{P}$ from Section V: $\rho_d = 8$, $w_d = 1$, and
$\mathbf{a} = [2\pi/5, 2\pi/5, 2\pi/5, 4\pi/5]^T$. -/
@[expose] noncomputable def benchmarkPattern : SpacingPattern 4 where
  desiredAngularVel := 1
  desiredRadius := 8
  desiredAngles := ![2 * Real.pi / 5, 2 * Real.pi / 5, 2 * Real.pi / 5, 4 * Real.pi / 5]

@[simp]
theorem benchmarkPattern_desiredAngularVel : benchmarkPattern.desiredAngularVel = 1 := rfl

@[simp]
theorem benchmarkPattern_desiredRadius : benchmarkPattern.desiredRadius = 8 := rfl

@[simp]
theorem benchmarkPattern_desiredAngles :
    benchmarkPattern.desiredAngles =
      ![2 * Real.pi / 5, 2 * Real.pi / 5, 2 * Real.pi / 5, 4 * Real.pi / 5] := rfl

/-- Leader velocity profiles $\mathbf{v}_1(t) = [1, 0]^T$ and
$\mathbf{v}_2(t) = [1, \frac{1}{2}\sin(t/10 + \pi/4)]^T$ from Section V. -/
@[expose] noncomputable def benchmarkLeaderVel (t : ℝ) : Fin 2 → Vec2 :=
  ![mkVec2 1 0, mkVec2 1 ((1 / 2) * Real.sin (t / 10 + Real.pi / 4))]

theorem benchmarkLeaderVel_apply (t : ℝ) (i : Fin 2) :
    benchmarkLeaderVel t i =
      (![mkVec2 1 0, mkVec2 1 ((1 / 2) * Real.sin (t / 10 + Real.pi / 4))] : Fin 2 → Vec2) i :=
  rfl

/-- Initial leader positions $\mathbf{p}_1^t(0) = [0, 0]^T$, $\mathbf{p}_2^t(0) = [1, 1]^T$ from
Section V (`Tab. initialPositions`). -/
@[expose] noncomputable def benchmarkLeaderInitPos : Fin 2 → Vec2 :=
  ![mkVec2 0 0, mkVec2 1 1]

theorem benchmarkLeaderInitPos_apply (i : Fin 2) :
    benchmarkLeaderInitPos i = (![mkVec2 0 0, mkVec2 1 1] : Fin 2 → Vec2) i := rfl

/-- Joint admissibility and velocity bound verification for the Section V 4-follower, 2-leader
benchmark configuration with $\beta = \sqrt{5} / 2$. -/
theorem benchmark_jointly_admissible :
    IsAdmissiblePattern benchmarkPattern benchmarkLeaderInitPos ∧
      BoundedLeaderVelocity 2 benchmarkLeaderVel (Real.sqrt 5 / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨⟨zero_lt_one, by norm_num [benchmarkPattern], ?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> dsimp [benchmarkPattern] <;> positivity
  · simp [benchmarkPattern, Fin.sum_univ_four]
    ring
  · intro j
    have hlap : leaderAveragePos benchmarkLeaderInitPos = mkVec2 (1 / 2) (1 / 2) := by
      ext k
      fin_cases k <;>
        (dsimp [leaderAveragePos, benchmarkLeaderInitPos]; rw [Fin.sum_univ_two]; norm_num)
    rw [hlap, benchmarkPattern]
    fin_cases j
    · dsimp [benchmarkLeaderInitPos]
      rw [norm_vec2_eq_sqrt]
      simp only [PiLp.sub_apply, mkVec2_apply_zero, mkVec2_apply_one]
      have hsq : Real.sqrt ((0 - 1 / 2 : ℝ) ^ 2 + (0 - 1 / 2 : ℝ) ^ 2) < 8 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      exact hsq
    · dsimp [benchmarkLeaderInitPos]
      rw [norm_vec2_eq_sqrt]
      simp only [PiLp.sub_apply, mkVec2_apply_zero, mkVec2_apply_one]
      have hsq : Real.sqrt ((1 - 1 / 2 : ℝ) ^ 2 + (1 - 1 / 2 : ℝ) ^ 2) < 8 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      exact hsq
  · refine ⟨by positivity, fun i t _ ↦ ?_⟩
    fin_cases i
    · dsimp [benchmarkLeaderVel]
      rw [norm_vec2_eq_sqrt]
      simp only [mkVec2_apply_zero, mkVec2_apply_one]
      have hle : Real.sqrt (1 ^ 2 + 0 ^ 2) ≤ Real.sqrt 5 / 2 := by
        rw [show (1 : ℝ) ^ 2 + 0 ^ 2 = 1 by norm_num, Real.sqrt_one,
          le_div_iff₀ (by norm_num), one_mul]
        exact Real.le_sqrt_of_sq_le (by norm_num)
      exact hle
    · dsimp [benchmarkLeaderVel]
      rw [norm_vec2_eq_sqrt]
      simp only [mkVec2_apply_zero, mkVec2_apply_one]
      have hsin : (Real.sin (t / 10 + Real.pi / 4)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have hsum_le : 1 ^ 2 + (1 / 2 * Real.sin (t / 10 + Real.pi / 4)) ^ 2 ≤ 5 / 4 := by
        nlinarith
      calc Real.sqrt (1 ^ 2 + (1 / 2 * Real.sin (t / 10 + Real.pi / 4)) ^ 2)
          ≤ Real.sqrt (5 / 4) := Real.sqrt_le_sqrt hsum_le
        _ = Real.sqrt 5 / 2 := by
            rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

end Papers.arxiv_2202_00347
