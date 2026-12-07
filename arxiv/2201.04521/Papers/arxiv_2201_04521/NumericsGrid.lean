module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallory E. Gaspard, Alexander Vladimirsky,
   "Optimal Driving Under Traffic Signal Uncertainty", arXiv:2201.04521,
   https://arxiv.org/abs/2201.04521. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.OneDimUnimodal.Search
public import Papers.arxiv_2201_04521.PhaseG
public import Papers.arxiv_2201_04521.StateConstraints

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Driving Under Traffic Signal Uncertainty: SL Grid, CFL & Golden Section Search

Formalizes the Cartesian $(d, v, t)$ semi-Lagrangian grid `SLGrid`, `benchmarkGrid`, discrete
control constraints, exact analytic characteristic foot `slFoot`, Courant–Friedrichs–Lewy (CFL)
single-cell containment, and Golden Section Search 1D control minimization from Section 4
(`numerics.tex:12–52`) and Section 5 (`examples.tex:8`) of Mallory E. Gaspard and Alexander
Vladimirsky, *"Optimal Driving Under Traffic Signal Uncertainty"* (`arXiv:2201.04521`, CC BY 4.0).

## Main declarations

* `Papers.arxiv_2201_04521.SLGrid`, `benchmarkGrid`, `slFoot`, `slFoot_cfl_bounds`,
  `slFoot_mem_cell_of_pos`: Cartesian $(d, v, t)$ grid, discrete control sets, exact foot, and CFL.
* `Papers.arxiv_2201_04521.slControlObj`, `existsUnique_isStrictUnimodalMinOn_slControlObj`,
  `slControlObj_goldenSectionIter_converges`: strict convexity and Golden Section Search bounds.

## Source correspondence

* `numerics.tex` lines 12–52 (`eqn:deltas`).
* `examples.tex` line 8 (`benchmarkGrid`).

## Formalization Notes

None in this module. All proofs use standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2201_04521
open Filter MeasureTheory Metric PaperLib.Optimization Set Topology

/-! ### Cartesian Semi-Lagrangian Grid, Analytic Foot, and CFL Cell Containment -/

section GridAndCFL

/-- Cartesian $(d, v, t)$ discretization grid with $(N_d + 1) \times (N_v + 1) \times (N_t + 1)$
nodes for a signalized corridor `S`. -/
structure SLGrid (S : TrafficSignal) where
  /-- Number of spatial subintervals $N_d > 0$. -/
  Nd : ℕ
  /-- Number of velocity subintervals $N_v > 0$. -/
  Nv : ℕ
  /-- Number of temporal subintervals $N_t$. -/
  Nt : ℕ
  /-- Spatial grid has at least one subinterval. -/
  hNd : 0 < Nd
  /-- Velocity grid has at least one subinterval. -/
  hNv : 0 < Nv

/-- Benchmark $345 \times 181$ $(d, v)$ grid ($N_d = 344$, $N_v = 180$) with $N_t + 1$ slices. -/
def benchmarkGrid (S : TrafficSignal) (Nt : ℕ) : SLGrid S :=
  ⟨344, 180, Nt, by norm_num, by norm_num⟩
lemma benchmarkGrid_def (S : TrafficSignal) (Nt : ℕ) :
    benchmarkGrid S Nt = ⟨344, 180, Nt, by norm_num, by norm_num⟩ := by
  have _ := S; rw [benchmarkGrid]
@[simp, grind =] lemma benchmarkGrid_Nd (S : TrafficSignal) (Nt : ℕ) :
    (benchmarkGrid S Nt).Nd = 344 := by rw [benchmarkGrid]
@[simp, grind =] lemma benchmarkGrid_Nv (S : TrafficSignal) (Nt : ℕ) :
    (benchmarkGrid S Nt).Nv = 180 := by rw [benchmarkGrid]
@[simp, grind =] lemma benchmarkGrid_Nt (S : TrafficSignal) (Nt : ℕ) :
    (benchmarkGrid S Nt).Nt = Nt := by rw [benchmarkGrid]

/-- Velocity grid spacing $\Delta v = \bar{v} / N_v$. -/
def SLGrid.dv {S : TrafficSignal} (G : SLGrid S) : ℝ := S.vBar / G.Nv
/-- Time step $\Delta t = \Delta v / \max(\alpha, \beta)$ coupled to acceleration bounds. -/
def SLGrid.dt {S : TrafficSignal} (G : SLGrid S) : ℝ := G.dv / max S.alpha S.beta
/-- Spatial grid spacing $\Delta d = \bar{v} \Delta t$ coupled to the speed limit. -/
def SLGrid.dd {S : TrafficSignal} (G : SLGrid S) : ℝ := S.vBar * G.dt
lemma SLGrid.dv_def {S : TrafficSignal} (G : SLGrid S) : G.dv = S.vBar / G.Nv := by
  have _ := G; rw [SLGrid.dv]
lemma SLGrid.dt_def {S : TrafficSignal} (G : SLGrid S) :
    G.dt = G.dv / max S.alpha S.beta := by
  have _ := G; rw [SLGrid.dt]
lemma SLGrid.dd_def {S : TrafficSignal} (G : SLGrid S) : G.dd = S.vBar * G.dt := by
  have _ := G; rw [SLGrid.dd]

theorem SLGrid.dv_pos {S : TrafficSignal} (G : SLGrid S) : 0 < G.dv := by
  rw [SLGrid.dv_def]; exact div_pos S.vBar_pos (Nat.cast_pos.mpr G.hNv)
theorem SLGrid.max_accel_pos (S : TrafficSignal) : 0 < max S.alpha S.beta :=
  lt_max_of_lt_left S.alpha_pos
theorem SLGrid.dt_pos {S : TrafficSignal} (G : SLGrid S) : 0 < G.dt := by
  rw [SLGrid.dt_def]; exact div_pos G.dv_pos (SLGrid.max_accel_pos S)
theorem SLGrid.dd_pos {S : TrafficSignal} (G : SLGrid S) : 0 < G.dd := by
  rw [SLGrid.dd_def]; exact mul_pos S.vBar_pos G.dt_pos
theorem SLGrid.Nv_mul_dv {S : TrafficSignal} (G : SLGrid S) : (G.Nv : ℝ) * G.dv = S.vBar := by
  rw [SLGrid.dv_def]; exact mul_div_cancel₀ S.vBar (Nat.cast_ne_zero.mpr G.hNv.ne')
theorem SLGrid.max_accel_mul_dt {S : TrafficSignal} (G : SLGrid S) :
    max S.alpha S.beta * G.dt = G.dv := by
  rw [SLGrid.dt_def]; exact mul_div_cancel₀ G.dv (SLGrid.max_accel_pos S).ne'

/-- Physical position $d_i = d^* + i \Delta d$ at spatial index `i`. -/
def SLGrid.gridPos {S : TrafficSignal} (G : SLGrid S) (i : ℕ) : ℝ := S.dStar + (i : ℝ) * G.dd
/-- Physical velocity $v_j = j \Delta v$ at velocity index `j`. -/
def SLGrid.gridVel {S : TrafficSignal} (G : SLGrid S) (j : ℕ) : ℝ := (j : ℝ) * G.dv
/-- Physical time $t_k = t_0 + k \Delta t$ at temporal index `k` relative to origin `t₀`. -/
def SLGrid.gridTime {S : TrafficSignal} (G : SLGrid S) (t₀ : ℝ) (k : ℕ) : ℝ := t₀ + (k : ℝ) * G.dt
/-- Spatial grid node $\x_{ij} = (d_i, v_j)^T$ in `StateVec`. -/
def SLGrid.gridState {S : TrafficSignal} (G : SLGrid S) (i j : ℕ) : StateVec :=
  stateVec (G.gridPos i) (G.gridVel j)

lemma SLGrid.gridPos_def {S : TrafficSignal} (G : SLGrid S) (i : ℕ) :
    G.gridPos i = S.dStar + (i : ℝ) * G.dd := by have _ := G; rw [SLGrid.gridPos]
lemma SLGrid.gridVel_def {S : TrafficSignal} (G : SLGrid S) (j : ℕ) :
    G.gridVel j = (j : ℝ) * G.dv := by have _ := G; rw [SLGrid.gridVel]
lemma SLGrid.gridTime_def {S : TrafficSignal} (G : SLGrid S) (t₀ : ℝ) (k : ℕ) :
    G.gridTime t₀ k = t₀ + (k : ℝ) * G.dt := by have _ := G; rw [SLGrid.gridTime]
lemma SLGrid.gridState_def {S : TrafficSignal} (G : SLGrid S) (i j : ℕ) :
    G.gridState i j = stateVec (G.gridPos i) (G.gridVel j) := by
  have _ := G; rw [SLGrid.gridState]
@[simp, grind =] lemma SLGrid.gridPos_apply {S : TrafficSignal} (G : SLGrid S) (i : ℕ) :
    G.gridPos i = S.dStar + (i : ℝ) * G.dd := by rw [SLGrid.gridPos]
@[simp, grind =] lemma SLGrid.gridVel_apply {S : TrafficSignal} (G : SLGrid S) (j : ℕ) :
    G.gridVel j = (j : ℝ) * G.dv := by rw [SLGrid.gridVel]
@[simp, grind =] lemma SLGrid.gridTime_apply {S : TrafficSignal} (G : SLGrid S) (t₀ : ℝ) (k : ℕ) :
    G.gridTime t₀ k = t₀ + (k : ℝ) * G.dt := by rw [SLGrid.gridTime]
@[simp, grind =] lemma SLGrid.gridState_apply {S : TrafficSignal} (G : SLGrid S) (i j : ℕ) :
    G.gridState i j = stateVec (G.gridPos i) (G.gridVel j) := by rw [SLGrid.gridState]
lemma SLGrid.gridPos_zero {S : TrafficSignal} (G : SLGrid S) :
    G.gridPos 0 = S.dStar := by have _ := G; simp
lemma SLGrid.gridVel_zero {S : TrafficSignal} (G : SLGrid S) :
    G.gridVel 0 = 0 := by have _ := G; simp
lemma SLGrid.gridVel_Nv {S : TrafficSignal} (G : SLGrid S) :
    G.gridVel G.Nv = S.vBar := by rw [SLGrid.gridVel_def]; exact G.Nv_mul_dv

lemma SLGrid.gridPos_sub_prev {S : TrafficSignal} (G : SLGrid S) {i : ℕ} (hi : 1 ≤ i) :
    G.gridPos i - G.gridPos (i - 1) = G.dd := by
  rw [SLGrid.gridPos_def G, SLGrid.gridPos_def G, Nat.cast_sub hi]; ring
lemma SLGrid.gridPos_prev_lt {S : TrafficSignal} (G : SLGrid S) {i : ℕ} (hi : 1 ≤ i) :
    G.gridPos (i - 1) < G.gridPos i := by linarith [G.gridPos_sub_prev hi, G.dd_pos]
lemma SLGrid.gridVel_succ_sub {S : TrafficSignal} (G : SLGrid S) (j : ℕ) :
    G.gridVel (j + 1) - G.gridVel j = G.dv := by
  rw [SLGrid.gridVel_def G, SLGrid.gridVel_def G]; push_cast; ring
lemma SLGrid.gridVel_lt_succ {S : TrafficSignal} (G : SLGrid S) (j : ℕ) :
    G.gridVel j < G.gridVel (j + 1) := by linarith [G.gridVel_succ_sub j, G.dv_pos]
lemma SLGrid.gridVel_mem_Icc {S : TrafficSignal} (G : SLGrid S) {j : ℕ} (hj : j ≤ G.Nv) :
    G.gridVel j ∈ Set.Icc 0 S.vBar := by
  rw [SLGrid.gridVel_def]; refine ⟨mul_nonneg (Nat.cast_nonneg j) G.dv_pos.le, ?_⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) G.dv_pos.le).trans_eq G.Nv_mul_dv

/-- Speed-constrained discrete control set $A_{ij}$ at velocity index `j`: $[0, \beta]$ at $j = 0$,
$[-\alpha, 0]$ at $j = N_v$, and $[-\alpha, \beta]$ for $0 < j < N_v$. -/
def SLGrid.gridControlSet {S : TrafficSignal} (G : SLGrid S) (j : ℕ) : Set ℝ :=
  if j = 0 then Set.Icc 0 S.beta
  else if j = G.Nv then Set.Icc (-S.alpha) 0 else Set.Icc (-S.alpha) S.beta
/-- Phase-$G$ non-decelerating discrete control set: $[0, \beta]$ for $j < N_v$ and $\{0\}$ at
$j = N_v$. -/
def SLGrid.phaseGGridControlSet {S : TrafficSignal} (G : SLGrid S) (j : ℕ) : Set ℝ :=
  if j < G.Nv then Set.Icc 0 S.beta else {0}

lemma SLGrid.gridControlSet_def {S : TrafficSignal} (G : SLGrid S) (j : ℕ) :
    G.gridControlSet j = if j = 0 then Set.Icc 0 S.beta
      else if j = G.Nv then Set.Icc (-S.alpha) 0 else Set.Icc (-S.alpha) S.beta := by
  have _ := G; rw [SLGrid.gridControlSet]
lemma SLGrid.phaseGGridControlSet_def {S : TrafficSignal} (G : SLGrid S) (j : ℕ) :
    G.phaseGGridControlSet j = if j < G.Nv then Set.Icc 0 S.beta else {0} := by
  have _ := G; rw [SLGrid.phaseGGridControlSet]
@[simp] lemma SLGrid.gridControlSet_zero {S : TrafficSignal} (G : SLGrid S) :
    G.gridControlSet 0 = Set.Icc 0 S.beta := by
  rw [SLGrid.gridControlSet_def G, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
@[simp] lemma SLGrid.gridControlSet_Nv {S : TrafficSignal} (G : SLGrid S) :
    G.gridControlSet G.Nv = Set.Icc (-S.alpha) 0 := by
  rw [SLGrid.gridControlSet_def, ite_eq_right_iff.mpr fun h ↦ absurd h G.hNv.ne',
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
lemma SLGrid.gridControlSet_of_pos_of_lt {S : TrafficSignal} (G : SLGrid S) {j : ℕ}
    (hj0 : 0 < j) (hjN : j < G.Nv) : G.gridControlSet j = Set.Icc (-S.alpha) S.beta := by
  rw [SLGrid.gridControlSet_def G, ite_eq_right_iff.mpr fun h ↦ absurd h hj0.ne',
    ite_eq_right_iff.mpr fun h ↦ absurd h hjN.ne]

theorem SLGrid.gridControlSet_subset_controlSet {S : TrafficSignal} (G : SLGrid S) (j : ℕ) :
    G.gridControlSet j ⊆ controlSet S := by
  intro a ha; rw [SLGrid.gridControlSet_def] at ha; rw [mem_controlSet_iff]; split_ifs at ha
  · exact ⟨by linarith [S.alpha_pos, ha.1], ha.2⟩
  · exact ⟨ha.1, by linarith [S.beta_pos, ha.2]⟩
  · exact ha
theorem SLGrid.zero_mem_gridControlSet {S : TrafficSignal} (G : SLGrid S) (j : ℕ) :
    (0 : ℝ) ∈ G.gridControlSet j := by
  rw [SLGrid.gridControlSet_def]; split_ifs
  · exact ⟨le_rfl, S.beta_pos.le⟩
  · exact ⟨by linarith [S.alpha_pos], le_rfl⟩
  · exact ⟨by linarith [S.alpha_pos], S.beta_pos.le⟩
theorem SLGrid.gridControlSet_nonempty {S : TrafficSignal} (G : SLGrid S) (j : ℕ) :
    (G.gridControlSet j).Nonempty := ⟨0, G.zero_mem_gridControlSet j⟩
theorem SLGrid.isCompact_gridControlSet {S : TrafficSignal} (G : SLGrid S) (j : ℕ) :
    IsCompact (G.gridControlSet j) := by
  rw [SLGrid.gridControlSet_def G]; split_ifs <;> exact isCompact_Icc
theorem SLGrid.convex_gridControlSet {S : TrafficSignal} (G : SLGrid S) (j : ℕ) :
    Convex ℝ (G.gridControlSet j) := by
  rw [SLGrid.gridControlSet_def G]; split_ifs <;> exact convex_Icc _ _

theorem SLGrid.phaseGGridControlSet_subset_gridControlSet {S : TrafficSignal} (G : SLGrid S)
    {j : ℕ} (hj : j ≤ G.Nv) : G.phaseGGridControlSet j ⊆ G.gridControlSet j := by
  intro a ha; rw [SLGrid.phaseGGridControlSet_def] at ha
  rcases eq_or_lt_of_le hj with rfl | hlt
  · simp only [lt_irrefl, ↓reduceIte, Set.mem_singleton_iff] at ha
    exact ha ▸ G.zero_mem_gridControlSet G.Nv
  · simp only [hlt, ↓reduceIte] at ha; by_cases hj0 : j = 0
    · subst hj0; simpa using ha
    · rw [G.gridControlSet_of_pos_of_lt (Nat.pos_of_ne_zero hj0) hlt]
      exact ⟨by linarith [S.alpha_pos, ha.1], ha.2⟩

/-- Exact analytic semi-Lagrangian characteristic foot $\tilde{\x}^a = \y(\tau)$ obtained by
evolving the frictionless dynamics under constant acceleration `a` for step `τ`. -/
def slFoot (x : StateVec) (a τ : ℝ) : StateVec := odeTraj 0 x (fun _ ↦ a) τ
lemma slFoot_def (x : StateVec) (a τ : ℝ) : slFoot x a τ = odeTraj 0 x (fun _ ↦ a) τ := by
  rw [slFoot]
@[simp, grind =] lemma slFoot_apply (x : StateVec) (a τ : ℝ) :
    slFoot x a τ = stateVec (dCoord x - vCoord x * τ - (a / 2) * τ ^ 2) (vCoord x + a * τ) := by
  rw [slFoot_def, ← stateVec_eta x, odeTraj_const]; simp
lemma dCoord_slFoot (x : StateVec) (a τ : ℝ) :
    dCoord (slFoot x a τ) = dCoord x - vCoord x * τ - (a / 2) * τ ^ 2 := by simp [slFoot_apply]
lemma vCoord_slFoot (x : StateVec) (a τ : ℝ) :
    vCoord (slFoot x a τ) = vCoord x + a * τ := by simp [slFoot_apply]
lemma slFoot_zero_time (x : StateVec) (a : ℝ) : slFoot x a 0 = x := by
  rw [slFoot_def, odeTraj_self]

/-- Exact affine combination property of `a ↦ slFoot x a τ` for fixed `(x, τ)`. -/
theorem slFoot_affineComb (x : StateVec) (τ : ℝ) {a₁ a₂ w₁ w₂ : ℝ} (hw : w₁ + w₂ = 1) :
    slFoot x (w₁ * a₁ + w₂ * a₂) τ = w₁ • slFoot x a₁ τ + w₂ • slFoot x a₂ τ := by
  rw [slFoot_apply, slFoot_apply, slFoot_apply, stateVec_smul, stateVec_smul, stateVec_add]
  congr 1
  · calc dCoord x - vCoord x * τ - (w₁ * a₁ + w₂ * a₂) / 2 * τ ^ 2
        = (w₁ + w₂) * (dCoord x - vCoord x * τ) - (w₁ * a₁ + w₂ * a₂) / 2 * τ ^ 2 := by
            rw [hw, one_mul]
      _ = w₁ * (dCoord x - vCoord x * τ - a₁ / 2 * τ ^ 2) +
            w₂ * (dCoord x - vCoord x * τ - a₂ / 2 * τ ^ 2) := by ring
  · calc vCoord x + (w₁ * a₁ + w₂ * a₂) * τ
        = (w₁ + w₂) * vCoord x + (w₁ * a₁ + w₂ * a₂) * τ := by rw [hw, one_mul]
      _ = w₁ * (vCoord x + a₁ * τ) + w₂ * (vCoord x + a₂ * τ) := by ring

/-- Continuous dependence of `slFoot x a τ` on `(x, a, τ)`. -/
theorem continuous_slFoot : Continuous (fun p : StateVec × ℝ × ℝ ↦ slFoot p.1 p.2.1 p.2.2) := by
  rw [show (fun p : StateVec × ℝ × ℝ ↦ slFoot p.1 p.2.1 p.2.2) =
      fun p ↦ stateVec (dCoord p.1 - vCoord p.1 * p.2.2 - (p.2.1 / 2) * p.2.2 ^ 2)
        (vCoord p.1 + p.2.1 * p.2.2) from funext fun p ↦ slFoot_apply p.1 p.2.1 p.2.2]
  refine continuous_stateVec.comp (Continuous.prodMk ?_ ?_)
  · exact ((continuous_dCoord.comp continuous_fst).sub
      ((continuous_vCoord.comp continuous_fst).mul (continuous_snd.comp continuous_snd))).sub
      (((continuous_fst.comp continuous_snd).div_const 2).mul
        ((continuous_snd.comp continuous_snd).pow 2))
  · exact (continuous_vCoord.comp continuous_fst).add
      ((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd))

/-- **CFL Velocity and Displacement Containment Theorem**: for any grid node `(i, j)` with
`j ≤ G.Nv`, any speed-admissible discrete control `a ∈ G.gridControlSet j`, and any step
`τ ∈ [0, G.dt]`, the analytic foot stays within `[0, S.vBar]` in speed, moves by at most `G.dv` in
speed, and moves downstream by `[0, G.dd]` in position. -/
theorem slFoot_cfl_bounds {S : TrafficSignal} (G : SLGrid S) (i : ℕ) {j : ℕ} (hj : j ≤ G.Nv)
    {a : ℝ} (ha : a ∈ G.gridControlSet j) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 G.dt) :
    vCoord (slFoot (G.gridState i j) a τ) ∈ Set.Icc 0 S.vBar ∧
      |vCoord (slFoot (G.gridState i j) a τ) - G.gridVel j| ≤ G.dv ∧
      dCoord (slFoot (G.gridState i j) a τ) ∈ Set.Icc (G.gridPos i - G.dd) (G.gridPos i) := by
  have ha_abs : |a| ≤ max S.alpha S.beta := by
    simpa [Real.norm_eq_abs] using
      control_norm_bound (fun _ : ℝ ↦ G.gridControlSet_subset_controlSet j ha) 0
  have haτ_abs : |a * τ| ≤ G.dv := by
    calc |a * τ| = |a| * τ := by rw [abs_mul, abs_of_nonneg hτ.1]
      _ ≤ max S.alpha S.beta * G.dt := mul_le_mul ha_abs hτ.2 hτ.1 (SLGrid.max_accel_pos S).le
      _ = G.dv := G.max_accel_mul_dt
  have haτ_bounds := abs_le.mp haτ_abs
  have hv_foot : vCoord (slFoot (G.gridState i j) a τ) ∈ Set.Icc 0 S.vBar := by
    simp only [vCoord_slFoot, SLGrid.gridState_apply, vCoord_stateVec]
    have hdv_le_vBar : G.dv ≤ S.vBar := by
      calc G.dv = 1 * G.dv := (one_mul G.dv).symm
        _ ≤ (G.Nv : ℝ) * G.dv := mul_le_mul_of_nonneg_right (by exact_mod_cast G.hNv) G.dv_pos.le
        _ = S.vBar := G.Nv_mul_dv
    by_cases hj0 : j = 0
    · subst hj0; rw [SLGrid.gridControlSet_zero] at ha; rw [SLGrid.gridVel_zero, zero_add]
      exact ⟨mul_nonneg ha.1 hτ.1, haτ_bounds.2.trans hdv_le_vBar⟩
    · rcases eq_or_lt_of_le hj with rfl | hj_lt
      · rw [SLGrid.gridControlSet_Nv] at ha; rw [SLGrid.gridVel_Nv]
        have haτ_np : a * τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.2 hτ.1
        exact ⟨by linarith, by linarith⟩
      · have hvj_ge : G.dv ≤ G.gridVel j := by
          rw [SLGrid.gridVel_def]
          calc G.dv = 1 * G.dv := (one_mul G.dv).symm
            _ ≤ (j : ℝ) * G.dv :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pos_of_ne_zero hj0) G.dv_pos.le
        have hvj_add_le : G.gridVel j + G.dv ≤ S.vBar := by
          calc G.gridVel j + G.dv = G.gridVel (j + 1) := by linarith [G.gridVel_succ_sub j]
            _ ≤ S.vBar := (G.gridVel_mem_Icc hj_lt).2
        exact ⟨by linarith [haτ_bounds.1], by linarith [haτ_bounds.2]⟩
  refine ⟨hv_foot, by simpa [vCoord_slFoot] using haτ_abs, ?_⟩
  have hv0 := G.gridVel_mem_Icc hj
  have hv_foot' : G.gridVel j + a * τ ∈ Set.Icc 0 S.vBar := by simpa [vCoord_slFoot] using hv_foot
  simp only [dCoord_slFoot, SLGrid.gridState_apply, dCoord_stateVec, vCoord_stateVec, Set.mem_Icc]
  have hdisp_eq : G.gridVel j * τ + a / 2 * τ ^ 2 =
      ((G.gridVel j + (G.gridVel j + a * τ)) / 2) * τ := by ring
  have hdisp_nn : 0 ≤ G.gridVel j * τ + a / 2 * τ ^ 2 := by
    rw [hdisp_eq]; exact mul_nonneg (by linarith [hv0.1, hv_foot'.1]) hτ.1
  have hdisp_le : G.gridVel j * τ + a / 2 * τ ^ 2 ≤ G.dd := by
    rw [hdisp_eq, SLGrid.dd_def]
    calc ((G.gridVel j + (G.gridVel j + a * τ)) / 2) * τ
        ≤ S.vBar * τ := mul_le_mul_of_nonneg_right (by linarith [hv0.2, hv_foot'.2]) hτ.1
      _ ≤ S.vBar * G.dt := mul_le_mul_of_nonneg_left hτ.2 S.vBar_pos.le
  exact ⟨by linarith, by linarith⟩

/-- **Single-Cell CFL Localization**: for `1 ≤ i`, `j ≤ G.Nv`, `a ∈ G.gridControlSet j`, and
`τ ∈ [0, G.dt]`, the spatial foot lies in `[d_{i-1}, d_i]`; moreover, `0 ≤ a` places the velocity
foot in `[v_j, v_{j+1}]` while `a ≤ 0` (with `1 ≤ j`) places it in `[v_{j-1}, v_j]`. -/
theorem slFoot_mem_cell_of_pos {S : TrafficSignal} (G : SLGrid S) {i j : ℕ} (hi : 1 ≤ i)
    (hj : j ≤ G.Nv) {a : ℝ} (ha : a ∈ G.gridControlSet j) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 G.dt) :
    dCoord (slFoot (G.gridState i j) a τ) ∈ Set.Icc (G.gridPos (i - 1)) (G.gridPos i) ∧
      (0 ≤ a → vCoord (slFoot (G.gridState i j) a τ) ∈
        Set.Icc (G.gridVel j) (G.gridVel (j + 1))) ∧
      (a ≤ 0 → 1 ≤ j → vCoord (slFoot (G.gridState i j) a τ) ∈
        Set.Icc (G.gridVel (j - 1)) (G.gridVel j)) := by
  obtain ⟨_, hv_diff, hd_Icc⟩ := slFoot_cfl_bounds G i hj ha hτ
  have hd_prev : G.gridPos i - G.dd = G.gridPos (i - 1) := by linarith [G.gridPos_sub_prev hi]
  rw [hd_prev] at hd_Icc
  have hv_abs := abs_le.mp (by simpa [vCoord_slFoot] using hv_diff : |a * τ| ≤ G.dv)
  refine ⟨hd_Icc, fun ha_nn ↦ ?_, fun ha_np hj1 ↦ ?_⟩
  · simp only [vCoord_slFoot, SLGrid.gridState_apply, vCoord_stateVec, Set.mem_Icc]
    exact ⟨by linarith [mul_nonneg ha_nn hτ.1], by linarith [hv_abs.2, G.gridVel_succ_sub j]⟩
  · simp only [vCoord_slFoot, SLGrid.gridState_apply, vCoord_stateVec, Set.mem_Icc]
    have hprev : G.gridVel j - G.gridVel (j - 1) = G.dv := by
      simpa [Nat.sub_add_cancel hj1] using G.gridVel_succ_sub (j - 1)
    exact ⟨by linarith [hv_abs.1, hprev],
      by linarith [mul_nonpos_of_nonpos_of_nonneg ha_np hτ.1]⟩

end GridAndCFL

/-! ### Golden Section Search for 1D Control Minimization -/

section GoldenSectionControl

/-- One-dimensional semi-Lagrangian control objective
$J_{x, \tau, V}(a) = \tau K(\x, a) + V(\tilde{\x}^a)$ minimized at each grid node. -/
def slControlObj (S : TrafficSignal) (x : StateVec) (τ : ℝ) (V : StateVec → ℝ) (a : ℝ) : ℝ :=
  τ * runningCost S x a + V (slFoot x a τ)

lemma slControlObj_def (S : TrafficSignal) (x : StateVec) (τ : ℝ) (V : StateVec → ℝ) (a : ℝ) :
    slControlObj S x τ V a = τ * runningCost S x a + V (slFoot x a τ) := by
  have _ := S; rw [slControlObj]
@[simp, grind =] lemma slControlObj_apply (S : TrafficSignal) (x : StateVec) (τ : ℝ)
    (V : StateVec → ℝ) (a : ℝ) :
    slControlObj S x τ V a = τ * runningCost S x a + V (slFoot x a τ) := by rw [slControlObj]

/-- Strict convexity of `a ↦ runningCost S x a` on any convex control set whenever `0 < S.c2`. -/
theorem strictConvexOn_runningCost_control {S : TrafficSignal} (hc2 : 0 < S.c2) (x : StateVec)
    {s : Set ℝ} (hs : Convex ℝ s) : StrictConvexOn ℝ s (fun a ↦ runningCost S x a) := by
  refine ⟨hs, fun a _ b _ hab u v hu hv huv ↦ ?_⟩
  simp only [runningCost_apply, smul_eq_mul]
  have hmax : max (u * a + v * b) 0 ≤ u * max a 0 + v * max b 0 :=
    max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left a 0) hu.le)
        (mul_le_mul_of_nonneg_left (le_max_left b 0) hv.le))
      (by linarith [mul_nonneg hu.le (le_max_right a 0), mul_nonneg hv.le (le_max_right b 0)])
  have hsq : (u * a + v * b) ^ 2 < u * a ^ 2 + v * b ^ 2 := by
    have hdiff : u * a ^ 2 + v * b ^ 2 - (u * a + v * b) ^ 2 = u * v * (a - b) ^ 2 := by
      calc u * a ^ 2 + v * b ^ 2 - (u * a + v * b) ^ 2
          = (u + v) * (u * a ^ 2 + v * b ^ 2) - (u * a + v * b) ^ 2 := by rw [huv, one_mul]
        _ = u * v * (a - b) ^ 2 := by ring
    linarith [mul_pos (mul_pos hu hv) (sq_pos_of_ne_zero (sub_ne_zero.mpr hab))]
  have h3 : S.c3 = u * S.c3 + v * S.c3 := by
    calc S.c3 = (u + v) * S.c3 := by rw [huv, one_mul]
      _ = u * S.c3 + v * S.c3 := by ring
  linarith [mul_le_mul_of_nonneg_left hmax S.c1_nonneg, mul_lt_mul_of_pos_left hsq hc2]

/-- Whenever `0 < S.c2`, `0 < τ`, and `a ↦ V (slFoot x a τ)` is convex and continuous on `[l, u]`
(`l ≤ u`), `slControlObj S x τ V` is strictly convex and admits a unique strict unimodal minimizer
on `[l, u]`. -/
theorem existsUnique_isStrictUnimodalMinOn_slControlObj {S : TrafficSignal} (hc2 : 0 < S.c2)
    (x : StateVec) {τ l u : ℝ} (hτ : 0 < τ) (hlu : l ≤ u) {V : StateVec → ℝ}
    (hV_conv : ConvexOn ℝ (Set.Icc l u) (fun a ↦ V (slFoot x a τ)))
    (hV_cont : ContinuousOn (fun a ↦ V (slFoot x a τ)) (Set.Icc l u)) :
    StrictConvexOn ℝ (Set.Icc l u) (slControlObj S x τ V) ∧
      ∃! aStar : ℝ, IsStrictUnimodalMinOn (slControlObj S x τ V) l u aStar := by
  have hs_conv : StrictConvexOn ℝ (Set.Icc l u) (slControlObj S x τ V) := by
    have hrc := strictConvexOn_runningCost_control hc2 x (convex_Icc l u)
    refine ⟨convex_Icc l u, fun a ha b hb hab w₁ w₂ hw₁ hw₂ hw ↦ ?_⟩
    have h1 := mul_lt_mul_of_pos_left (hrc.2 ha hb hab hw₁ hw₂ hw) hτ
    have h2 := hV_conv.2 ha hb hw₁.le hw₂.le hw
    simp only [slControlObj_apply, smul_eq_mul] at h1 h2 ⊢; linarith
  have hs_cont : ContinuousOn (slControlObj S x τ V) (Set.Icc l u) := by
    rw [show slControlObj S x τ V = fun a ↦ τ * runningCost S x a + V (slFoot x a τ) from
      funext (slControlObj_def S x τ V)]
    exact (continuous_const.mul ((continuous_runningCost S).comp
      (continuous_const.prodMk continuous_id))).continuousOn.add hV_cont
  exact ⟨hs_conv, existsUnique_isStrictUnimodalMinOn_of_strictConvexOn hlu hs_conv hs_cont⟩

/-- Any convex continuous spatial value function `V` induces a convex continuous post-foot map
`a ↦ V (slFoot x a τ)` via the exact affine dependence of `slFoot` on `a`. -/
theorem convexOn_postFoot_of_convex {x : StateVec} {τ l u : ℝ} {V : StateVec → ℝ}
    (hV_conv : ConvexOn ℝ Set.univ V) (hV_cont : Continuous V) :
    ConvexOn ℝ (Set.Icc l u) (fun a ↦ V (slFoot x a τ)) ∧
      ContinuousOn (fun a ↦ V (slFoot x a τ)) (Set.Icc l u) := by
  refine ⟨⟨convex_Icc l u, fun a _ b _ w₁ w₂ hw₁ hw₂ hw ↦ ?_⟩, ?_⟩
  · change V (slFoot x (w₁ * a + w₂ * b) τ) ≤ w₁ * V (slFoot x a τ) + w₂ * V (slFoot x b τ)
    rw [slFoot_affineComb x τ hw]; exact hV_conv.2 trivial trivial hw₁ hw₂ hw
  · exact (hV_cont.comp (continuous_slFoot.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).continuousOn

/-- **Golden Section Search Convergence for 1D SL Control Minimization**: for any control bracket
`[l, u]` and strictly unimodal SL control objective with minimizer `aStar`, `goldenSectionIter`
encloses `aStar` inside `[l, u]` with geometric width `φ⁻ᵏ (u - l)` and midpoint converging to
`aStar` at rate `φ⁻ᵏ (u - l) / 2`. -/
theorem slControlObj_goldenSectionIter_converges {f : ℝ → ℝ} {l u aStar : ℝ}
    (huni : IsStrictUnimodalMinOn f l u aStar) :
    (∀ k : ℕ, aStar ∈ Set.Icc (goldenSectionIter f k l u).1 (goldenSectionIter f k l u).2 ∧
      Set.Icc (goldenSectionIter f k l u).1 (goldenSectionIter f k l u).2 ⊆ Set.Icc l u ∧
      (goldenSectionIter f k l u).2 - (goldenSectionIter f k l u).1 =
        (Real.goldenRatio⁻¹) ^ k * (u - l) ∧
      |midpoint ℝ (goldenSectionIter f k l u).1 (goldenSectionIter f k l u).2 - aStar| ≤
        (Real.goldenRatio⁻¹) ^ k * (u - l) / 2) ∧
      Tendsto (fun k ↦ midpoint ℝ (goldenSectionIter f k l u).1 (goldenSectionIter f k l u).2)
        atTop (𝓝 aStar) := by
  refine ⟨fun k ↦ ?_, tendsto_midpoint_goldenSectionIter huni⟩
  obtain ⟨hmem, hsub⟩ := goldenSectionIter_mem_bracket huni k
  exact ⟨hmem, hsub, goldenSectionIter_width f k l u,
    abs_midpoint_goldenSectionIter_sub_le huni k⟩

end GoldenSectionControl


end Papers.arxiv_2201_04521
