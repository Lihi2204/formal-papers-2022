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

public import PaperLib.NumericalAnalysis.SemiLagrangian.Bilinear
public import Papers.arxiv_2201_04521.NumericsGrid

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Driving Under Traffic Signal Uncertainty: Stage 1 Stationary SL & Decoupling

Formalizes the Stage-1 stationary bilinear interpolation weights `gamma1`–`gamma4`, diagonal
self-weight decoupling, the zero-velocity stagnation erratum counterexample and sharp positivity
repair, and exact zero-error evaluation along the speed-limit row $v = \bar{v}$ from Section 4.1
(`numerics.tex:53–84`) of Mallory E. Gaspard and Alexander Vladimirsky, *"Optimal Driving Under
Traffic Signal Uncertainty"* (`arXiv:2201.04521`, CC BY 4.0).

## Main declarations

* `Papers.arxiv_2201_04521.gamma1`, `gamma2`, `gamma3`, `gamma4`, `stage1FootInterp`,
  `gamma1_lt_one_iff`, `gamma1_zero_zero_eq_one`, `stage1_decoupled_iff_of_pos_vel`,
  `stage1_decoupled_zero_vel_iff_of_c3_pos`, `stage1_decoupled_counterexample_c3_zero`,
  `stage1_speedLimit_row_eq_phaseGValue`, `stage1SweepSolve`,
  `isStage1CoupledSolution_stage1SweepSolve`, `stage1CoupledSolution_unique_of_c3_pos`.

## Source correspondence

* `numerics.tex` lines 53–84 (`eqn:standard_stationary_SL`).

## Formalization Notes

* `numerics.tex` line 65 asserts $\gamma_1(a) < 1$ for all $a \in [0, \beta]$, and lines 71–78
  divide by $1 - \gamma_1(a)$ over $a \in [0, \beta]$. At $j = 0$ and $a = 0$, the exact foot
  stagnates at $\x_{i,0}$ with $\gamma_1(0) = 1$ (`gamma1_zero_zero_eq_one`), while
  `gamma1_lt_one_iff` proves $\gamma_1(a) < 1 \iff (0 < j \lor 0 < a)$. Decoupling holds over
  $[0, \beta]$ for $0 < j < N_v$ (`stage1_decoupled_iff_of_pos_vel`) and over $(0, \beta]$ at
  $j = 0$ when $c_3 > 0$ (`stage1_decoupled_zero_vel_iff_of_c3_pos`); when $c_3 = 0 < c_1$ on
  `benchmarkSignal 1 1 0`, $Q \equiv 0$ solves the coupled system whereas the decoupled ratio on
  $(0, \beta]$ has strictly positive infimum (`stage1_decoupled_counterexample_c3_zero`).

All proofs use standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2201_04521
open Filter MeasureTheory Metric NumericalAnalysis Set Topology

/-! ### Stage 1 Stationary Semi-Lagrangian System, Bilinear Weights, Decoupling & Erratum -/

section Stage1Stationary

/-- Stage-1 self-weight $\gamma_1(a)$ multiplying $Q_{i, j}$ at $(d_i, v_j)$. -/
def gamma1 {S : TrafficSignal} (G : SLGrid S) (i j : ℕ) (τ a : ℝ) : ℝ :=
  bilinearWeight10 (G.gridPos (i - 1)) (G.gridPos i) (G.gridVel j) (G.gridVel (j + 1))
    (dCoord (slFoot (G.gridState i j) a τ)) (vCoord (slFoot (G.gridState i j) a τ))
/-- Stage-1 bilinear weight $\gamma_2(a)$ multiplying $Q_{i, j+1}$ at $(d_i, v_{j+1})$. -/
def gamma2 {S : TrafficSignal} (G : SLGrid S) (i j : ℕ) (τ a : ℝ) : ℝ :=
  bilinearWeight11 (G.gridPos (i - 1)) (G.gridPos i) (G.gridVel j) (G.gridVel (j + 1))
    (dCoord (slFoot (G.gridState i j) a τ)) (vCoord (slFoot (G.gridState i j) a τ))
/-- Stage-1 bilinear weight $\gamma_3(a)$ multiplying $Q_{i-1, j+1}$ at $(d_{i-1}, v_{j+1})$. -/
def gamma3 {S : TrafficSignal} (G : SLGrid S) (i j : ℕ) (τ a : ℝ) : ℝ :=
  bilinearWeight01 (G.gridPos (i - 1)) (G.gridPos i) (G.gridVel j) (G.gridVel (j + 1))
    (dCoord (slFoot (G.gridState i j) a τ)) (vCoord (slFoot (G.gridState i j) a τ))
/-- Stage-1 bilinear weight $\gamma_4(a)$ multiplying $Q_{i-1, j}$ at $(d_{i-1}, v_j)$. -/
def gamma4 {S : TrafficSignal} (G : SLGrid S) (i j : ℕ) (τ a : ℝ) : ℝ :=
  bilinearWeight00 (G.gridPos (i - 1)) (G.gridPos i) (G.gridVel j) (G.gridVel (j + 1))
    (dCoord (slFoot (G.gridState i j) a τ)) (vCoord (slFoot (G.gridState i j) a τ))

lemma gamma1_def {S : TrafficSignal} (G : SLGrid S) (i j : ℕ) (τ a : ℝ) :
    gamma1 G i j τ a = bilinearWeight10 (G.gridPos (i - 1)) (G.gridPos i) (G.gridVel j)
      (G.gridVel (j + 1)) (dCoord (slFoot (G.gridState i j) a τ))
      (vCoord (slFoot (G.gridState i j) a τ)) := by have _ := G; rw [gamma1]
lemma gamma2_def {S : TrafficSignal} (G : SLGrid S) (i j : ℕ) (τ a : ℝ) :
    gamma2 G i j τ a = bilinearWeight11 (G.gridPos (i - 1)) (G.gridPos i) (G.gridVel j)
      (G.gridVel (j + 1)) (dCoord (slFoot (G.gridState i j) a τ))
      (vCoord (slFoot (G.gridState i j) a τ)) := by have _ := G; rw [gamma2]
lemma gamma3_def {S : TrafficSignal} (G : SLGrid S) (i j : ℕ) (τ a : ℝ) :
    gamma3 G i j τ a = bilinearWeight01 (G.gridPos (i - 1)) (G.gridPos i) (G.gridVel j)
      (G.gridVel (j + 1)) (dCoord (slFoot (G.gridState i j) a τ))
      (vCoord (slFoot (G.gridState i j) a τ)) := by have _ := G; rw [gamma3]
lemma gamma4_def {S : TrafficSignal} (G : SLGrid S) (i j : ℕ) (τ a : ℝ) :
    gamma4 G i j τ a = bilinearWeight00 (G.gridPos (i - 1)) (G.gridPos i) (G.gridVel j)
      (G.gridVel (j + 1)) (dCoord (slFoot (G.gridState i j) a τ))
      (vCoord (slFoot (G.gridState i j) a τ)) := by have _ := G; rw [gamma4]

/-- Stage-1 cell bilinear interpolant $Q(\tilde{\x}_{ij}^a)$ on
$[d_{i-1}, d_i] \times [v_j, v_{j+1}]$. -/
def stage1FootInterp {S : TrafficSignal} (G : SLGrid S) (Q : ℕ → ℕ → ℝ) (i j : ℕ) (τ a : ℝ) : ℝ :=
  bilinearCellInterp (G.gridPos (i - 1)) (G.gridPos i) (G.gridVel j) (G.gridVel (j + 1))
    (Q (i - 1) j) (Q i j) (Q (i - 1) (j + 1)) (Q i (j + 1))
    (dCoord (slFoot (G.gridState i j) a τ)) (vCoord (slFoot (G.gridState i j) a τ))

lemma stage1FootInterp_def {S : TrafficSignal} (G : SLGrid S) (Q : ℕ → ℕ → ℝ) (i j : ℕ)
    (τ a : ℝ) :
    stage1FootInterp G Q i j τ a =
      bilinearCellInterp (G.gridPos (i - 1)) (G.gridPos i) (G.gridVel j) (G.gridVel (j + 1))
        (Q (i - 1) j) (Q i j) (Q (i - 1) (j + 1)) (Q i (j + 1))
        (dCoord (slFoot (G.gridState i j) a τ)) (vCoord (slFoot (G.gridState i j) a τ)) := by
  have _ := G; rw [stage1FootInterp]

/-- Exact expansion $Q(\tilde{\x}_{ij}^a) = \gamma_1 Q_{i,j} + \gamma_2 Q_{i,j+1} +
\gamma_3 Q_{i-1,j+1} + \gamma_4 Q_{i-1,j}$. -/
theorem stage1FootInterp_eq_gamma_sum {S : TrafficSignal} (G : SLGrid S) (Q : ℕ → ℕ → ℝ)
    (i j : ℕ) (τ a : ℝ) :
    stage1FootInterp G Q i j τ a =
      gamma1 G i j τ a * Q i j + gamma2 G i j τ a * Q i (j + 1) +
        gamma3 G i j τ a * Q (i - 1) (j + 1) + gamma4 G i j τ a * Q (i - 1) j := by
  rw [stage1FootInterp_def G, bilinearCellInterp_apply, gamma1_def G, gamma2_def G,
    gamma3_def G, gamma4_def G]; ring

/-- Partition of unity $\gamma_1(a) + \gamma_2(a) + \gamma_3(a) + \gamma_4(a) = 1$. -/
theorem gamma_sum_eq_one {S : TrafficSignal} (G : SLGrid S) (i j : ℕ) (τ a : ℝ) :
    gamma1 G i j τ a + gamma2 G i j τ a + gamma3 G i j τ a + gamma4 G i j τ a = 1 := by
  have h := bilinearWeights_sum_eq_one (G.gridPos (i - 1)) (G.gridPos i)
    (G.gridVel j) (G.gridVel (j + 1))
    (dCoord (slFoot (G.gridState i j) a τ)) (vCoord (slFoot (G.gridState i j) a τ))
  rw [gamma1_def, gamma2_def, gamma3_def, gamma4_def]; linarith

/-- Explicit factored formula for $\gamma_1(a)$ when $1 \le i$. -/
theorem gamma1_eq_mul {S : TrafficSignal} (G : SLGrid S) {i : ℕ} (hi : 1 ≤ i) (j : ℕ) (τ a : ℝ) :
    gamma1 G i j τ a =
      (1 - (G.gridVel j * τ + (a / 2) * τ ^ 2) / G.dd) * (1 - (a * τ) / G.dv) := by
  rw [gamma1_def, bilinearWeight10_apply, dCoord_slFoot, vCoord_slFoot, SLGrid.gridState_apply,
    dCoord_stateVec, vCoord_stateVec, G.gridPos_sub_prev hi, G.gridVel_succ_sub j]
  have h1 : (G.gridPos i - G.gridVel j * τ - a / 2 * τ ^ 2 - G.gridPos (i - 1)) / G.dd =
      1 - (G.gridVel j * τ + a / 2 * τ ^ 2) / G.dd := by
    have hp := G.gridPos_sub_prev hi; field_simp [G.dd_pos.ne']; linarith
  have h2 : (G.gridVel j + a * τ - G.gridVel j) / G.dv = a * τ / G.dv := by ring
  rw [h1, h2]

private lemma continuous_gamma_aux {S : TrafficSignal} (G : SLGrid S) (i j : ℕ) (τ : ℝ) :
    Continuous (gamma1 G i j τ) ∧ Continuous (gamma2 G i j τ) ∧
      Continuous (gamma3 G i j τ) ∧ Continuous (gamma4 G i j τ) := by
  have hd : Continuous (fun a : ℝ ↦ dCoord (slFoot (G.gridState i j) a τ)) := by
    simp only [dCoord_slFoot]; fun_prop
  have hv : Continuous (fun a : ℝ ↦ vCoord (slFoot (G.gridState i j) a τ)) := by
    simp only [vCoord_slFoot]; fun_prop
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show gamma1 G i j τ = _ from funext (gamma1_def G i j τ)]
    simp only [bilinearWeight10_apply]; fun_prop
  · rw [show gamma2 G i j τ = _ from funext (gamma2_def G i j τ)]
    simp only [bilinearWeight11_apply]; fun_prop
  · rw [show gamma3 G i j τ = _ from funext (gamma3_def G i j τ)]
    simp only [bilinearWeight01_apply]; fun_prop
  · rw [show gamma4 G i j τ = _ from funext (gamma4_def G i j τ)]
    simp only [bilinearWeight00_apply]; fun_prop

/-- Stage-1 cell localization and `[0, 1]` bounds for all four bilinear weights when `1 ≤ i`,
`j < G.Nv`, `a ∈ [0, S.beta]`, and `τ ∈ [0, G.dt]`. -/
theorem stage1_foot_and_gamma_bounds {S : TrafficSignal} (G : SLGrid S) {i j : ℕ}
    (hi : 1 ≤ i) (hj : j < G.Nv) {a : ℝ} (ha : a ∈ Set.Icc 0 S.beta)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 G.dt) :
    dCoord (slFoot (G.gridState i j) a τ) ∈ Set.Icc (G.gridPos (i - 1)) (G.gridPos i) ∧
      vCoord (slFoot (G.gridState i j) a τ) ∈ Set.Icc (G.gridVel j) (G.gridVel (j + 1)) ∧
      gamma1 G i j τ a ∈ Set.Icc 0 1 ∧ gamma2 G i j τ a ∈ Set.Icc 0 1 ∧
      gamma3 G i j τ a ∈ Set.Icc 0 1 ∧ gamma4 G i j τ a ∈ Set.Icc 0 1 := by
  have ha_pg : a ∈ G.phaseGGridControlSet j := by
    rw [SLGrid.phaseGGridControlSet_def, ite_eq_left_iff.mpr fun h ↦ absurd hj h]; exact ha
  obtain ⟨hd, hv_nn, _⟩ := slFoot_mem_cell_of_pos G hi hj.le
    (G.phaseGGridControlSet_subset_gridControlSet hj.le ha_pg) hτ
  have hv := hv_nn ha.1; have hx01 := G.gridPos_prev_lt hi; have hy01 := G.gridVel_lt_succ j
  exact ⟨hd, hv, bilinearWeight10_mem_Icc hx01 hy01 hd hv,
    bilinearWeight11_mem_Icc hx01 hy01 hd hv, bilinearWeight01_mem_Icc hx01 hy01 hd hv,
    bilinearWeight00_mem_Icc hx01 hy01 hd hv⟩

/-- **Zero-Speed Stagnation Identity (Erratum Witness for $\gamma_1(a) < 1$)**: at $j = 0$ and
$a = 0$, the exact foot stagnates at $\x_{i, 0}$ and $\gamma_1 = 1$, while
$\gamma_2 = \gamma_3 = \gamma_4 = 0$. -/
theorem gamma1_zero_zero_eq_one {S : TrafficSignal} (G : SLGrid S) {i : ℕ} (hi : 1 ≤ i) (τ : ℝ) :
    slFoot (G.gridState i 0) 0 τ = G.gridState i 0 ∧
      gamma1 G i 0 τ 0 = 1 ∧ gamma2 G i 0 τ 0 = 0 ∧
      gamma3 G i 0 τ 0 = 0 ∧ gamma4 G i 0 τ 0 = 0 := by
  have hfoot : slFoot (G.gridState i 0) 0 τ = G.gridState i 0 := by simp [slFoot_apply]
  have hdd_ne : G.gridPos i - G.gridPos (i - 1) ≠ 0 := (G.gridPos_sub_prev hi) ▸ G.dd_pos.ne'
  refine ⟨hfoot, by rw [gamma1_eq_mul G hi 0 τ 0, SLGrid.gridVel_zero]; ring, ?_, ?_, ?_⟩
  · simp [gamma2_def, bilinearWeight11_apply]
  · simp [gamma3_def, bilinearWeight01_apply]
  · rw [gamma4_def, hfoot, SLGrid.gridState_apply, dCoord_stateVec, bilinearWeight00_apply,
      div_self hdd_ne, sub_self, zero_mul]

/-- **Sharp Characterization of $\gamma_1(a) < 1$**: for $1 \le i$, $j < N_v$, $0 < \tau \le
\Delta t$, and $a \in [0, \beta]$, $\gamma_1(a) < 1$ holds if and only if $0 < j \lor 0 < a$. -/
theorem gamma1_lt_one_iff {S : TrafficSignal} (G : SLGrid S) {i j : ℕ} (hi : 1 ≤ i)
    (hj : j < G.Nv) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 G.dt) {a : ℝ} (ha : a ∈ Set.Icc 0 S.beta) :
    gamma1 G i j τ a < 1 ↔ 0 < j ∨ 0 < a := by
  obtain ⟨hd, hv, _⟩ := stage1_foot_and_gamma_bounds G hi hj ha ⟨hτ.1.le, hτ.2⟩
  rw [gamma1_def, bilinearWeight10_lt_one_iff (G.gridPos_prev_lt hi) (G.gridVel_lt_succ j) hd hv]
  simp only [dCoord_slFoot, vCoord_slFoot, SLGrid.gridState_apply, dCoord_stateVec,
    vCoord_stateVec]
  constructor
  · intro h; by_contra hnot; push Not at hnot
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ a = 0 := ⟨Nat.le_zero.mp hnot.1, le_antisymm hnot.2 ha.1⟩
    simp only [SLGrid.gridVel_zero, zero_mul, sub_zero, zero_div, add_zero, lt_irrefl,
      or_self] at h
  · rintro (hj_pos | ha_pos)
    · left; have hvj_pos : 0 < G.gridVel j := by
        rw [SLGrid.gridVel_def]; exact mul_pos (Nat.cast_pos.mpr hj_pos) G.dv_pos
      linarith [mul_pos hvj_pos hτ.1, mul_nonneg (div_nonneg ha.1 zero_le_two) (sq_nonneg τ)]
    · right; linarith [mul_pos ha_pos hτ.1]

/-- Coupled right-hand side $\gamma_1(a) q + \tau K(\x_{ij}, a) + \gamma_2(a) Q_{i,j+1} +
\gamma_3(a) Q_{i-1,j+1} + \gamma_4(a) Q_{i-1,j}$ with unknown $q$ at $(i, j)$. -/
def stage1CoupledRHS {S : TrafficSignal} (G : SLGrid S) (Q : ℕ → ℕ → ℝ) (i j : ℕ)
    (τ q a : ℝ) : ℝ :=
  gamma1 G i j τ a * q + (τ * runningCost S (G.gridState i j) a +
    gamma2 G i j τ a * Q i (j + 1) + gamma3 G i j τ a * Q (i - 1) (j + 1) +
    gamma4 G i j τ a * Q (i - 1) j)
/-- Decoupled one-sweep quotient dividing the non-self Stage-1 terms by $1 - \gamma_1(a)$. -/
def stage1DecoupledRatio {S : TrafficSignal} (G : SLGrid S) (Q : ℕ → ℕ → ℝ) (i j : ℕ)
    (τ a : ℝ) : ℝ :=
  (τ * runningCost S (G.gridState i j) a + gamma2 G i j τ a * Q i (j + 1) +
    gamma3 G i j τ a * Q (i - 1) (j + 1) + gamma4 G i j τ a * Q (i - 1) j) /
    (1 - gamma1 G i j τ a)

lemma stage1CoupledRHS_def {S : TrafficSignal} (G : SLGrid S) (Q : ℕ → ℕ → ℝ) (i j : ℕ)
    (τ q a : ℝ) : stage1CoupledRHS G Q i j τ q a = gamma1 G i j τ a * q +
      (τ * runningCost S (G.gridState i j) a + gamma2 G i j τ a * Q i (j + 1) +
        gamma3 G i j τ a * Q (i - 1) (j + 1) + gamma4 G i j τ a * Q (i - 1) j) := by
  have _ := G; rw [stage1CoupledRHS]
lemma stage1DecoupledRatio_def {S : TrafficSignal} (G : SLGrid S) (Q : ℕ → ℕ → ℝ) (i j : ℕ)
    (τ a : ℝ) : stage1DecoupledRatio G Q i j τ a =
      (τ * runningCost S (G.gridState i j) a + gamma2 G i j τ a * Q i (j + 1) +
        gamma3 G i j τ a * Q (i - 1) (j + 1) + gamma4 G i j τ a * Q (i - 1) j) /
        (1 - gamma1 G i j τ a) := by
  have _ := G; rw [stage1DecoupledRatio]
theorem stage1CoupledRHS_self {S : TrafficSignal} (G : SLGrid S) (Q : ℕ → ℕ → ℝ) (i j : ℕ)
    (τ a : ℝ) : stage1CoupledRHS G Q i j τ (Q i j) a =
      τ * runningCost S (G.gridState i j) a + stage1FootInterp G Q i j τ a := by
  rw [stage1CoupledRHS_def G, stage1FootInterp_eq_gamma_sum G]; ring

/-- Global coupled Stage-1 stationary semi-Lagrangian grid system on $\{0, \dots, N_d\} \times
\{0, \dots, N_v\}$. -/
def IsStage1CoupledSolution {S : TrafficSignal} (G : SLGrid S) (τ : ℝ) (Q : ℕ → ℕ → ℝ) : Prop :=
  (∀ j ≤ G.Nv, Q 0 j = 0) ∧
    (∀ i, 1 ≤ i → i ≤ G.Nd → Q i G.Nv = τ * runningCost S (G.gridState i G.Nv) 0 +
      linearCellInterp (G.gridPos (i - 1)) (G.gridPos i) (Q (i - 1) G.Nv) (Q i G.Nv)
        (dCoord (slFoot (G.gridState i G.Nv) 0 τ))) ∧
    (∀ i, 1 ≤ i → i ≤ G.Nd → ∀ j < G.Nv, Q i j =
      sInf ((fun a ↦ τ * runningCost S (G.gridState i j) a +
        stage1FootInterp G Q i j τ a) '' Set.Icc 0 S.beta))

lemma isStage1CoupledSolution_def {S : TrafficSignal} (G : SLGrid S) (τ : ℝ) (Q : ℕ → ℕ → ℝ) :
    IsStage1CoupledSolution G τ Q =
      ((∀ j ≤ G.Nv, Q 0 j = 0) ∧
        (∀ i, 1 ≤ i → i ≤ G.Nd → Q i G.Nv = τ * runningCost S (G.gridState i G.Nv) 0 +
          linearCellInterp (G.gridPos (i - 1)) (G.gridPos i) (Q (i - 1) G.Nv) (Q i G.Nv)
            (dCoord (slFoot (G.gridState i G.Nv) 0 τ))) ∧
        (∀ i, 1 ≤ i → i ≤ G.Nd → ∀ j < G.Nv, Q i j =
          sInf ((fun a ↦ τ * runningCost S (G.gridState i j) a +
            stage1FootInterp G Q i j τ a) '' Set.Icc 0 S.beta))) := by
  have _ := G; rw [IsStage1CoupledSolution]
@[simp, grind =] lemma isStage1CoupledSolution_iff {S : TrafficSignal} {G : SLGrid S} {τ : ℝ}
    {Q : ℕ → ℕ → ℝ} : IsStage1CoupledSolution G τ Q ↔
      (∀ j ≤ G.Nv, Q 0 j = 0) ∧
        (∀ i, 1 ≤ i → i ≤ G.Nd → Q i G.Nv = τ * runningCost S (G.gridState i G.Nv) 0 +
          linearCellInterp (G.gridPos (i - 1)) (G.gridPos i) (Q (i - 1) G.Nv) (Q i G.Nv)
            (dCoord (slFoot (G.gridState i G.Nv) 0 τ))) ∧
        (∀ i, 1 ≤ i → i ≤ G.Nd → ∀ j < G.Nv, Q i j =
          sInf ((fun a ↦ τ * runningCost S (G.gridState i j) a +
            stage1FootInterp G Q i j τ a) '' Set.Icc 0 S.beta)) := by
  rw [isStage1CoupledSolution_def]

private lemma continuous_stage1Remainder {S : TrafficSignal} (G : SLGrid S) (Q : ℕ → ℕ → ℝ)
    (i j : ℕ) (τ : ℝ) :
    Continuous (fun a ↦ τ * runningCost S (G.gridState i j) a +
      gamma2 G i j τ a * Q i (j + 1) + gamma3 G i j τ a * Q (i - 1) (j + 1) +
      gamma4 G i j τ a * Q (i - 1) j) := by
  obtain ⟨_, hc2, hc3, hc4⟩ := continuous_gamma_aux G i j τ
  have hrc : Continuous (fun a : ℝ ↦ τ * runningCost S (G.gridState i j) a) :=
    continuous_const.mul ((continuous_runningCost S).comp (continuous_const.prodMk continuous_id))
  exact ((hrc.add (hc2.mul continuous_const)).add (hc3.mul continuous_const)).add
    (hc4.mul continuous_const)

/-- **Stage-1 Decoupling Equivalence for Positive Speeds ($0 < j < N_v$)**: when $0 < j < N_v$ and
$0 < \tau \le \Delta t$, $\gamma_1(a) < 1$ holds for all $a \in [0, \beta]$, and the coupled
Bellman equation is unconditionally equivalent to the decoupled one-sweep formula over $[0, \beta]$.
-/
theorem stage1_decoupled_iff_of_pos_vel {S : TrafficSignal} (G : SLGrid S) (Q : ℕ → ℕ → ℝ)
    {i j : ℕ} (hi : 1 ≤ i) (hj0 : 0 < j) (hjN : j < G.Nv) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 G.dt)
    (q : ℝ) :
    (∀ a ∈ Set.Icc 0 S.beta, gamma1 G i j τ a < 1) ∧
      (q = sInf ((stage1CoupledRHS G Q i j τ q) '' Set.Icc 0 S.beta) ↔
        q = sInf ((stage1DecoupledRatio G Q i j τ) '' Set.Icc 0 S.beta)) := by
  have hlt : ∀ a ∈ Set.Icc 0 S.beta, gamma1 G i j τ a < 1 := fun a ha ↦
    (gamma1_lt_one_iff G hi hjN hτ ha).mpr (Or.inl hj0)
  obtain ⟨hc1, _⟩ := continuous_gamma_aux G i j τ
  exact ⟨hlt, eq_sInf_selfWeight_iff_of_isCompact_lt_one ⟨0, left_mem_Icc.mpr S.beta_pos.le⟩
    isCompact_Icc hc1.continuousOn (continuous_stage1Remainder G Q i j τ).continuousOn hlt q⟩

/-- **Stage-1 Zero-Speed Decoupling Repair ($j = 0$ with $c_3 > 0$)**: when $c_3 > 0$ and
$0 < \tau \le \Delta t$, the decoupled ratio blows up to $+\infty$ as $a \to 0^+$, is bounded
below on $(0, \beta]$, and the coupled Bellman equation at $(i, 0)$ is equivalent to minimizing the
decoupled ratio over $a \in (0, \beta]$. -/
theorem stage1_decoupled_zero_vel_iff_of_c3_pos {S : TrafficSignal} (G : SLGrid S)
    (hc3 : 0 < S.c3) (Q : ℕ → ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 G.dt) :
    Tendsto (stage1DecoupledRatio G Q i 0 τ) (𝓝[>] 0) atTop ∧
      BddBelow ((stage1DecoupledRatio G Q i 0 τ) '' Set.Ioc 0 S.beta) ∧
      (∀ q : ℝ, q = sInf ((stage1CoupledRHS G Q i 0 τ q) '' Set.Icc 0 S.beta) ↔
        q = sInf ((stage1DecoupledRatio G Q i 0 τ) '' Set.Ioc 0 S.beta)) := by
  let R : ℝ → ℝ := fun a ↦ τ * runningCost S (G.gridState i 0) a +
    gamma2 G i 0 τ a * Q i 1 + gamma3 G i 0 τ a * Q (i - 1) 1 + gamma4 G i 0 τ a * Q (i - 1) 0
  obtain ⟨hc1, _⟩ := continuous_gamma_aux G i 0 τ
  have hcR : Continuous R := continuous_stage1Remainder G Q i 0 τ
  obtain ⟨_, hg1_0, hg2_0, hg3_0, hg4_0⟩ := gamma1_zero_zero_eq_one G hi τ
  have hR0 : R 0 = τ * S.c3 := by simp [R, hg2_0, hg3_0, hg4_0, runningCost_apply]
  have hR0_pos : 0 < R 0 := hR0 ▸ mul_pos hτ.1 hc3
  have hfilter_eq : {a ∈ Set.Icc 0 S.beta | gamma1 G i 0 τ a < 1} = Set.Ioc 0 S.beta := by
    ext a; constructor
    · rintro ⟨ha, hlt⟩
      exact ⟨((gamma1_lt_one_iff G hi G.hNv hτ ha).mp hlt).resolve_left (lt_irrefl 0), ha.2⟩
    · intro ha
      exact ⟨⟨ha.1.le, ha.2⟩, (gamma1_lt_one_iff G hi G.hNv hτ ⟨ha.1.le, ha.2⟩).mpr (Or.inr ha.1)⟩
  have hS_lt : {a ∈ Set.Icc 0 S.beta | gamma1 G i 0 τ a < 1}.Nonempty := by
    rw [hfilter_eq]; exact ⟨S.beta, S.beta_pos, le_rfl⟩
  have hγ_le : ∀ a ∈ Set.Icc 0 S.beta, gamma1 G i 0 τ a ≤ 1 := fun a ha ↦
    (stage1_foot_and_gamma_bounds G hi G.hNv ha ⟨hτ.1.le, hτ.2⟩).2.2.1.2
  have hR_pos_on_eq1 : ∀ a ∈ Set.Icc 0 S.beta, gamma1 G i 0 τ a = 1 → 0 < R a := by
    intro a ha heq1
    have ha0 : a = 0 := by
      by_contra hne
      linarith [(gamma1_lt_one_iff G hi G.hNv hτ ha).mpr
        (Or.inr (lt_of_le_of_ne ha.1 (Ne.symm hne)))]
    rwa [ha0]
  obtain ⟨hbdd, _, hiff⟩ := eq_sInf_selfWeight_iff_of_isCompact hS_lt isCompact_Icc
    hc1.continuousOn hcR.continuousOn hγ_le hR_pos_on_eq1
  rw [hfilter_eq] at hbdd hiff
  refine ⟨tendsto_div_one_sub_atTop (r₀ := R 0 / 2) (half_pos hR0_pos) ?_ ?_, hbdd, hiff⟩
  · refine tendsto_nhdsWithin_iff.mpr ⟨(hg1_0 ▸ hc1.continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT S.beta_pos] with a ha
    exact (gamma1_lt_one_iff G hi G.hNv hτ ⟨ha.1.le, ha.2.le⟩).mpr (Or.inr ha.1)
  · exact ((hcR.continuousAt.eventually
      (Ioi_mem_nhds (half_lt_self hR0_pos))).filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ h.le

/-- **General Zero-$c_3$ Decoupling Discrepancy**: whenever $c_3 = 0 < c_1$ and $0 < \tau \le
\Delta t$, $Q \equiv 0$ solves the entire coupled Stage-1 stationary SL system globally, yet at
every zero-speed node $(i, 0)$ ($1 \le i$) the decoupled ratio is bounded below by
$c_1 / (\tau / (2 \Delta d) + 1 / \Delta v) > 0$ across all $a \in (0, \beta]$. -/
theorem stage1_decoupled_discrepancy_of_c3_zero {S : TrafficSignal} (G : SLGrid S)
    (hc3 : S.c3 = 0) (hc1 : 0 < S.c1) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 G.dt) :
    let Qzero : ℕ → ℕ → ℝ := fun _ _ ↦ 0
    let cLower : ℝ := S.c1 / (τ / (2 * G.dd) + 1 / G.dv)
    IsStage1CoupledSolution G τ Qzero ∧ 0 < cLower ∧
      ∀ i, 1 ≤ i → gamma1 G i 0 τ 0 = 1 ∧
        (∀ a ∈ Set.Ioc 0 S.beta, cLower ≤ stage1DecoupledRatio G Qzero i 0 τ a) ∧
        cLower ≤ sInf ((stage1DecoupledRatio G Qzero i 0 τ) '' Set.Ioc 0 S.beta) := by
  intro Qzero cLower
  have hden_pos : 0 < τ / (2 * G.dd) + 1 / G.dv := by
    have := hτ.1; have := G.dd_pos; have := G.dv_pos; positivity
  have hcLower_pos : 0 < cLower := div_pos hc1 hden_pos
  have hsol : IsStage1CoupledSolution G τ Qzero := by
    refine ⟨fun _ _ ↦ rfl, fun i _ _ ↦ ?_, fun i _ _ j _ ↦ ?_⟩
    · simp [Qzero, runningCost_apply, hc3, linearCellInterp_apply]
    · have his : IsLeast ((fun a ↦ τ * runningCost S (G.gridState i j) a +
          stage1FootInterp G Qzero i j τ a) '' Set.Icc 0 S.beta) 0 := by
        refine ⟨⟨0, ⟨le_rfl, S.beta_pos.le⟩, ?_⟩, ?_⟩
        · simp [Qzero, stage1FootInterp_eq_gamma_sum, runningCost_apply, hc3]
        · rintro _ ⟨a, _, rfl⟩
          simp only [Qzero, stage1FootInterp_eq_gamma_sum, mul_zero, add_zero]
          exact mul_nonneg hτ.1.le (runningCost_nonneg S _ a)
      exact his.csInf_eq.symm
  refine ⟨hsol, hcLower_pos, fun i hi ↦ ?_⟩
  have hbound : ∀ a ∈ Set.Ioc 0 S.beta, cLower ≤ stage1DecoupledRatio G Qzero i 0 τ a := by
    intro a ha
    have h1_sub_pos : 0 < 1 - gamma1 G i 0 τ a := sub_pos.mpr
      ((gamma1_lt_one_iff G hi G.hNv hτ ⟨ha.1.le, ha.2⟩).mpr (Or.inr ha.1))
    have h1_sub_le : 1 - gamma1 G i 0 τ a ≤ (a * τ) * (τ / (2 * G.dd) + 1 / G.dv) := by
      rw [gamma1_eq_mul G hi 0 τ a, SLGrid.gridVel_zero, zero_mul, zero_add]
      have hu : 0 ≤ (a / 2 * τ ^ 2 / G.dd) * (a * τ / G.dv) := by
        have := ha.1; have := hτ.1; have := G.dd_pos; have := G.dv_pos; positivity
      have hid : 1 - (1 - a / 2 * τ ^ 2 / G.dd) * (1 - a * τ / G.dv) =
          (a * τ) * (τ / (2 * G.dd) + 1 / G.dv) - (a / 2 * τ ^ 2 / G.dd) * (a * τ / G.dv) := by
        ring
      linarith
    have hnum_ge : S.c1 * (a * τ) ≤ τ * runningCost S (G.gridState i 0) a +
        gamma2 G i 0 τ a * 0 + gamma3 G i 0 τ a * 0 + gamma4 G i 0 τ a * 0 := by
      simp only [runningCost_apply, hc3, max_eq_left ha.1.le, mul_zero, add_zero]
      linarith [mul_nonneg hτ.1.le (mul_nonneg S.c2_nonneg (sq_nonneg a))]
    rw [stage1DecoupledRatio_def, le_div_iff₀ h1_sub_pos]
    calc cLower * (1 - gamma1 G i 0 τ a)
        ≤ cLower * ((a * τ) * (τ / (2 * G.dd) + 1 / G.dv)) :=
          mul_le_mul_of_nonneg_left h1_sub_le hcLower_pos.le
      _ = S.c1 * (a * τ) := by
          dsimp [cLower]
          rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hden_pos.ne']
      _ ≤ _ := hnum_ge
  refine ⟨(gamma1_zero_zero_eq_one G hi τ).2.1, hbound, ?_⟩
  exact le_csInf (Set.Nonempty.image _ ⟨S.beta, S.beta_pos, le_rfl⟩)
    (by rintro _ ⟨a, ha, rfl⟩; exact hbound a ha)

/-- **Concrete Benchmark Counterexample (`stage1_decoupled_counterexample_c3_zero`)**: on
`S0 = benchmarkSignal 1 1 0` and the $345 \times 181$ `benchmarkGrid S0 1` at $\tau = \Delta t$,
$Q \equiv 0$ is an exact global solution of the coupled Stage-1 stationary SL system, whereas
$\gamma_1 = 1$ at $(i, j, a) = (1, 0, 0)$ and the decoupled infimum over $(0, \beta]$ at $(1, 0)$
is strictly positive (hence unequal to $Q_{1, 0} = 0$). -/
theorem stage1_decoupled_counterexample_c3_zero :
    let S0 := benchmarkSignal 1 1 0 (by norm_num) (by norm_num) (by norm_num)
    let G := benchmarkGrid S0 1
    let Qzero : ℕ → ℕ → ℝ := fun _ _ ↦ 0
    IsStage1CoupledSolution G G.dt Qzero ∧ gamma1 G 1 0 G.dt 0 = 1 ∧
      0 < sInf ((stage1DecoupledRatio G Qzero 1 0 G.dt) '' Set.Ioc 0 S0.beta) ∧
      Qzero 1 0 ≠ sInf ((stage1DecoupledRatio G Qzero 1 0 G.dt) '' Set.Ioc 0 S0.beta) := by
  intro S0 G Qzero
  obtain ⟨hsol, hc_pos, hnode⟩ := stage1_decoupled_discrepancy_of_c3_zero G
    (benchmarkSignal_c3 1 1 0 (by norm_num) (by norm_num) (by norm_num))
    (by simp [S0]) ⟨G.dt_pos, le_rfl⟩
  obtain ⟨hg1, _, hle_inf⟩ := hnode 1 le_rfl
  have hpos_inf := lt_of_lt_of_le hc_pos hle_inf
  exact ⟨hsol, hg1, hpos_inf, hpos_inf.ne⟩

/-- At the speed limit $j = N_v$ and full time step $\tau = \Delta t$, coasting $a = 0$ lands
exactly on the previous grid node $(i - 1, N_v)$ whenever $1 \le i$. -/
theorem slFoot_vBar_dt_eq_prev_node {S : TrafficSignal} (G : SLGrid S) {i : ℕ} (hi : 1 ≤ i) :
    slFoot (G.gridState i G.Nv) 0 G.dt = G.gridState (i - 1) G.Nv := by
  rw [slFoot_apply, SLGrid.gridState_apply, SLGrid.gridState_apply, dCoord_stateVec,
    vCoord_stateVec, SLGrid.gridVel_Nv]
  congr 1; · linarith [G.gridPos_sub_prev hi, G.dd_def]
  · ring

/-- **Exact Zero-Error Speed-Limit Row Theorem**: for any Stage-1 coupled solution `Q` with step
`0 < τ ≤ G.dt`, `Q i G.Nv = S.c3 * ((i * G.dd) / S.vBar)` for all `i ≤ G.Nd`, and equals the exact
viscosity value `phaseGValue S (G.gridState i G.Nv)` with zero discretization error whenever
`G.gridPos i ≤ S.dBar`. -/
theorem stage1_speedLimit_row_eq_phaseGValue {S : TrafficSignal} (G : SLGrid S) {τ : ℝ}
    (hτ : τ ∈ Set.Ioc 0 G.dt) {Q : ℕ → ℕ → ℝ} (hsol : IsStage1CoupledSolution G τ Q) :
    (∀ i ≤ G.Nd, Q i G.Nv = S.c3 * (((i : ℝ) * G.dd) / S.vBar)) ∧
      (∀ i ≤ G.Nd, G.gridPos i ≤ S.dBar → Q i G.Nv = phaseGValue S (G.gridState i G.Nv)) := by
  rcases hsol with ⟨hbd0, hrowNv, _⟩
  have hformula : ∀ i ≤ G.Nd, Q i G.Nv = S.c3 * (((i : ℝ) * G.dd) / S.vBar) := by
    intro i hiNd
    induction i with
    | zero => rw [hbd0 G.Nv le_rfl]; simp
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have heq := hrowNv (k + 1) hk1 hiNd; rw [Nat.succ_sub_one k] at heq
      have hcost0 : runningCost S (G.gridState (k + 1) G.Nv) 0 = S.c3 := by simp [runningCost_apply]
      have hd_foot : dCoord (slFoot (G.gridState (k + 1) G.Nv) 0 τ) =
          G.gridPos (k + 1) - S.vBar * τ := by
        rw [dCoord_slFoot, SLGrid.gridState_apply, dCoord_stateVec, vCoord_stateVec,
          SLGrid.gridVel_Nv]; ring
      have hdiff_pos : G.gridPos (k + 1) - G.gridPos k = G.dd := by
        simpa [Nat.succ_sub_one k] using G.gridPos_sub_prev hk1
      rw [hcost0, hd_foot, linearCellInterp_apply, hdiff_pos] at heq
      have hcoord : (G.gridPos (k + 1) - S.vBar * τ - G.gridPos k) / G.dd =
          1 - S.vBar * τ / G.dd := by field_simp [G.dd_pos.ne']; linarith
      rw [hcoord, ih (Nat.le_of_succ_le hiNd)] at heq
      have hfac_pos : 0 < S.vBar * τ / G.dd := div_pos (mul_pos S.vBar_pos hτ.1) G.dd_pos
      have hstep : Q (k + 1) G.Nv =
          (τ * S.c3 + (S.vBar * τ / G.dd) * (S.c3 * ((k : ℝ) * G.dd / S.vBar))) /
            (S.vBar * τ / G.dd) := by rw [eq_div_iff hfac_pos.ne']; linarith
      rw [hstep]; push_cast; field_simp [G.dd_pos.ne', S.vBar_pos.ne', hτ.1.ne']; ring
  refine ⟨hformula, fun i hiNd hiBar ↦ ?_⟩
  rw [hformula i hiNd, SLGrid.gridState_apply, SLGrid.gridVel_Nv]
  have hd_mem : G.gridPos i ∈ Set.Icc S.dStar S.dBar :=
    ⟨by rw [SLGrid.gridPos_def]; linarith [mul_nonneg (Nat.cast_nonneg i) G.dd_pos.le], hiBar⟩
  rw [phaseGValue_at_vBar hd_mem, SLGrid.gridPos_def]; ring

/-- Descending single-column sweep recursion (`k = G.Nv - j` from `j = G.Nv` down to `j = 0`)
for the decoupled Stage-1 Gauss–Seidel update at spatial index `i` given previous column
`prev`. -/
private def stage1SweepColAux {S : TrafficSignal} (G : SLGrid S) (τ : ℝ)
    (prev : ℕ → ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => prev G.Nv + S.c3 * (G.dd / S.vBar)
  | k + 1 =>
    let j := G.Nv - (k + 1)
    let qUp := stage1SweepColAux G τ prev i k
    let Qloc : ℕ → ℕ → ℝ := fun i' j' ↦ if i' = i then qUp else prev j'
    let A : Set ℝ := if j = 0 then Set.Ioc 0 S.beta else Set.Icc 0 S.beta
    sInf ((stage1DecoupledRatio G Qloc i j τ) '' A)

/-- **Stage-1 Single-Sweep Gauss–Seidel Solver (`numerics.tex:70–82`)**: computes the Stage-1 grid
function in one ascending-`i`, descending-`j` sweep (`i = 1, ..., N_d`, `j = N_v, ..., 0`) from
boundary `Q_{0, j} = 0`, using the decoupled formula over `[0, β]` for `0 < j < N_v` and the sharp
repaired domain `(0, β]` at `j = 0`. -/
def stage1SweepSolve {S : TrafficSignal} (G : SLGrid S) (τ : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | i + 1, j => stage1SweepColAux G τ (stage1SweepSolve G τ i) (i + 1) (G.Nv - j)

@[simp, grind =] lemma stage1SweepSolve_zero {S : TrafficSignal} (G : SLGrid S) (τ : ℝ) (j : ℕ) :
    stage1SweepSolve G τ 0 j = 0 := by rw [stage1SweepSolve]

lemma stage1SweepSolve_succ_Nv {S : TrafficSignal} (G : SLGrid S) (τ : ℝ) (i : ℕ) :
    stage1SweepSolve G τ (i + 1) G.Nv =
      stage1SweepSolve G τ i G.Nv + S.c3 * (G.dd / S.vBar) := by
  have _ := G; rw [stage1SweepSolve, Nat.sub_self, stage1SweepColAux]

theorem stage1SweepSolve_speedLimit {S : TrafficSignal} (G : SLGrid S) (τ : ℝ) (i : ℕ) :
    stage1SweepSolve G τ i G.Nv = S.c3 * (((i : ℝ) * G.dd) / S.vBar) := by
  induction i with
  | zero => simp
  | succ k ih => rw [stage1SweepSolve_succ_Nv, ih]; push_cast; ring

private lemma stage1SweepSolve_succ_lt_eq {S : TrafficSignal} (G : SLGrid S) (τ : ℝ) (i : ℕ)
    {j : ℕ} (hj : j < G.Nv) :
    stage1SweepSolve G τ (i + 1) j =
      sInf ((stage1DecoupledRatio G (stage1SweepSolve G τ) (i + 1) j τ) ''
        (if j = 0 then Set.Ioc 0 S.beta else Set.Icc 0 S.beta)) := by
  let k := G.Nv - (j + 1)
  have hrem : G.Nv - j = k + 1 := by omega
  have hj_eq : G.Nv - (k + 1) = j := by omega
  have hj1_eq : G.Nv - k = j + 1 := by omega
  have hup_eq : stage1SweepColAux G τ (stage1SweepSolve G τ i) (i + 1) k =
      stage1SweepSolve G τ (i + 1) (j + 1) := by
    rw [← hj1_eq, stage1SweepSolve, Nat.sub_sub_self (Nat.sub_le G.Nv (j + 1))]
  rw [stage1SweepSolve, hrem, stage1SweepColAux, hj_eq]
  congr 1; congr 1; funext a
  simp only [stage1DecoupledRatio_def, Nat.succ_sub_one, ↓reduceIte,
    show i ≠ i + 1 by omega, hup_eq]

theorem stage1SweepSolve_pos_vel_eq {S : TrafficSignal} (G : SLGrid S) (τ : ℝ) {i j : ℕ}
    (hi : 1 ≤ i) (hj0 : 0 < j) (hjN : j < G.Nv) :
    stage1SweepSolve G τ i j =
      sInf ((stage1DecoupledRatio G (stage1SweepSolve G τ) i j τ) '' Set.Icc 0 S.beta) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [stage1SweepSolve_succ_lt_eq G τ k hjN, ite_eq_right_iff.mpr fun h ↦ absurd h hj0.ne']

theorem stage1SweepSolve_zero_vel_eq {S : TrafficSignal} (G : SLGrid S) (τ : ℝ) {i : ℕ}
    (hi : 1 ≤ i) :
    stage1SweepSolve G τ i 0 =
      sInf ((stage1DecoupledRatio G (stage1SweepSolve G τ) i 0 τ) '' Set.Ioc 0 S.beta) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [stage1SweepSolve_succ_lt_eq G τ k G.hNv, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- **Stage-1 Single-Sweep Existence (`numerics.tex:70–82`)**: whenever `0 < S.c3` and
`0 < τ ≤ G.dt`, the Gauss–Seidel sweep `stage1SweepSolve G τ` solves the global coupled Stage-1
stationary semi-Lagrangian system `IsStage1CoupledSolution G τ`. -/
theorem isStage1CoupledSolution_stage1SweepSolve {S : TrafficSignal} (G : SLGrid S)
    (hc3 : 0 < S.c3) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 G.dt) :
    IsStage1CoupledSolution G τ (stage1SweepSolve G τ) := by
  rw [isStage1CoupledSolution_iff]
  refine ⟨fun j _ ↦ stage1SweepSolve_zero G τ j, fun i hi _ ↦ ?_, fun i hi _ j hjN ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have hcost0 : runningCost S (G.gridState (k + 1) G.Nv) 0 = S.c3 := by simp [runningCost_apply]
    have hd_foot : dCoord (slFoot (G.gridState (k + 1) G.Nv) 0 τ) =
        G.gridPos (k + 1) - S.vBar * τ := by
      rw [dCoord_slFoot, SLGrid.gridState_apply, dCoord_stateVec, vCoord_stateVec,
        SLGrid.gridVel_Nv]; ring
    have hdiff_pos : G.gridPos (k + 1) - G.gridPos k = G.dd := G.gridPos_sub_prev hi
    rw [Nat.succ_sub_one, hcost0, hd_foot, linearCellInterp_apply, hdiff_pos]
    have hcoord : (G.gridPos (k + 1) - S.vBar * τ - G.gridPos k) / G.dd =
        1 - S.vBar * τ / G.dd := by field_simp [G.dd_pos.ne']; linarith
    rw [hcoord, stage1SweepSolve_succ_Nv]
    field_simp [G.dd_pos.ne', S.vBar_pos.ne']; ring
  · have hstep : stage1SweepSolve G τ i j =
        sInf ((stage1CoupledRHS G (stage1SweepSolve G τ) i j τ
          (stage1SweepSolve G τ i j)) '' Set.Icc 0 S.beta) := by
      by_cases hj0 : j = 0
      · subst hj0
        exact ((stage1_decoupled_zero_vel_iff_of_c3_pos G hc3 _ hi hτ).2.2 _).mpr
          (stage1SweepSolve_zero_vel_eq G τ hi)
      · exact (stage1_decoupled_iff_of_pos_vel G _ hi (Nat.pos_of_ne_zero hj0) hjN hτ _).2.mpr
          (stage1SweepSolve_pos_vel_eq G τ hi (Nat.pos_of_ne_zero hj0) hjN)
    have hset : (stage1CoupledRHS G (stage1SweepSolve G τ) i j τ
          (stage1SweepSolve G τ i j)) '' Set.Icc 0 S.beta =
        (fun a ↦ τ * runningCost S (G.gridState i j) a +
          stage1FootInterp G (stage1SweepSolve G τ) i j τ a) '' Set.Icc 0 S.beta := by
      congr 1; funext a; exact stage1CoupledRHS_self G _ i j τ a
    rwa [hset] at hstep

/-- **Stage-1 Global Solution Uniqueness (`0 < S.c3`)**: whenever `0 < S.c3` and
`0 < τ ≤ G.dt`, any solution `Q` of `IsStage1CoupledSolution G τ Q` coincides on
`{0, ..., G.Nd} × {0, ..., G.Nv}` with the single-sweep Gauss–Seidel solution
`stage1SweepSolve G τ`. -/
theorem stage1CoupledSolution_unique_of_c3_pos {S : TrafficSignal} (G : SLGrid S)
    (hc3 : 0 < S.c3) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 G.dt) {Q : ℕ → ℕ → ℝ}
    (hsol : IsStage1CoupledSolution G τ Q) :
    ∀ i ≤ G.Nd, ∀ j ≤ G.Nv, Q i j = stage1SweepSolve G τ i j := by
  have hQ_Nv := (stage1_speedLimit_row_eq_phaseGValue G hτ hsol).1
  have hS_Nv := stage1SweepSolve_speedLimit G τ
  have hbd0 := (isStage1CoupledSolution_iff.mp hsol).1
  have hcell := (isStage1CoupledSolution_iff.mp hsol).2.2
  intro i; induction i with
  | zero => intro _ j hj; rw [hbd0 j hj, stage1SweepSolve_zero]
  | succ m ihm =>
    intro hm1 j hjNv
    have hm : m ≤ G.Nd := Nat.le_of_succ_le hm1
    have hdesc : ∀ k ≤ G.Nv, Q (m + 1) (G.Nv - k) = stage1SweepSolve G τ (m + 1) (G.Nv - k) := by
      intro k; induction k with
      | zero => intro _; rw [Nat.sub_zero, hQ_Nv (m + 1) hm1, hS_Nv (m + 1)]
      | succ r ihk =>
        intro hr1
        let j' := G.Nv - (r + 1)
        have hj'_lt : j' < G.Nv := by dsimp [j']; omega
        have hj'1_eq : j' + 1 = G.Nv - r := by dsimp [j']; omega
        have hj'1_le : j' + 1 ≤ G.Nv := hj'_lt
        have hup : Q (m + 1) (j' + 1) = stage1SweepSolve G τ (m + 1) (j' + 1) := by
          rw [hj'1_eq]; exact ihk (Nat.le_of_succ_le hr1)
        have hprev1 : Q m (j' + 1) = stage1SweepSolve G τ m (j' + 1) := ihm hm (j' + 1) hj'1_le
        have hprev0 : Q m j' = stage1SweepSolve G τ m j' := ihm hm j' hj'_lt.le
        have hratio_eq : stage1DecoupledRatio G Q (m + 1) j' τ =
            stage1DecoupledRatio G (stage1SweepSolve G τ) (m + 1) j' τ := by
          funext a; simp only [stage1DecoupledRatio_def, Nat.succ_sub_one, hup, hprev1, hprev0]
        have hcoupled : Q (m + 1) j' =
            sInf ((stage1CoupledRHS G Q (m + 1) j' τ (Q (m + 1) j')) '' Set.Icc 0 S.beta) := by
          have hset : (stage1CoupledRHS G Q (m + 1) j' τ (Q (m + 1) j')) '' Set.Icc 0 S.beta =
              (fun a ↦ τ * runningCost S (G.gridState (m + 1) j') a +
                stage1FootInterp G Q (m + 1) j' τ a) '' Set.Icc 0 S.beta := by
            congr 1; funext a; exact stage1CoupledRHS_self G Q (m + 1) j' τ a
          rw [hset]; exact hcell (m + 1) (Nat.succ_pos m) hm1 j' hj'_lt
        by_cases hj'0 : j' = 0
        · change Q (m + 1) j' = stage1SweepSolve G τ (m + 1) j'
          rw [hj'0] at hcoupled hratio_eq ⊢
          have hdec := ((stage1_decoupled_zero_vel_iff_of_c3_pos G hc3 Q (Nat.succ_pos m) hτ).2.2
            (Q (m + 1) 0)).mp hcoupled
          rw [hdec, hratio_eq, stage1SweepSolve_zero_vel_eq G τ (Nat.succ_pos m)]
        · change Q (m + 1) j' = stage1SweepSolve G τ (m + 1) j'
          have hdec := (stage1_decoupled_iff_of_pos_vel G Q (Nat.succ_pos m)
            (Nat.pos_of_ne_zero hj'0) hj'_lt hτ (Q (m + 1) j')).2.mp hcoupled
          rw [hdec, hratio_eq, stage1SweepSolve_pos_vel_eq G τ (Nat.succ_pos m)
            (Nat.pos_of_ne_zero hj'0) hj'_lt]
    simpa [Nat.sub_sub_self hjNv] using hdesc (G.Nv - j) (Nat.sub_le G.Nv j)

/-- Nonnegativity of `stage1SweepSolve G τ` across `{0, ..., N_v}` for every `i` whenever
`0 < τ ≤ G.dt`. -/
theorem stage1SweepSolve_nonneg {S : TrafficSignal} (G : SLGrid S) {τ : ℝ}
    (hτ : τ ∈ Set.Ioc 0 G.dt) : ∀ i, ∀ j ≤ G.Nv, 0 ≤ stage1SweepSolve G τ i j := by
  have hrhs_nn : ∀ {Q : ℕ → ℕ → ℝ} {i j : ℕ} (hi : 1 ≤ i) (hjN : j < G.Nv),
      (∀ i' ≤ i, ∀ j' ≤ G.Nv, (i' = i → j < j') → 0 ≤ Q i' j') →
      ∀ a ∈ Set.Icc 0 S.beta, (0 < j ∨ 0 < a) →
      0 ≤ stage1DecoupledRatio G Q i j τ a := by
    intro Q i j hi hjN hnn a ha hor
    obtain ⟨_, _, _, hg2, hg3, hg4⟩ := stage1_foot_and_gamma_bounds G hi hjN ha ⟨hτ.1.le, hτ.2⟩
    have hg1_lt := (gamma1_lt_one_iff G hi hjN hτ ha).mpr hor
    have hnum_nn : 0 ≤ τ * runningCost S (G.gridState i j) a +
        gamma2 G i j τ a * Q i (j + 1) + gamma3 G i j τ a * Q (i - 1) (j + 1) +
        gamma4 G i j τ a * Q (i - 1) j := by
      have hrc := mul_nonneg hτ.1.le (runningCost_nonneg S (G.gridState i j) a)
      have hq1 := mul_nonneg hg2.1 (hnn i le_rfl (j + 1) hjN (fun _ ↦ Nat.lt_succ_self j))
      have hq2 := mul_nonneg hg3.1 (hnn (i - 1) (Nat.sub_le i 1) (j + 1) hjN
        (fun h ↦ absurd h (by omega)))
      have hq3 := mul_nonneg hg4.1 (hnn (i - 1) (Nat.sub_le i 1) j hjN.le
        (fun h ↦ absurd h (by omega)))
      linarith
    rw [stage1DecoupledRatio_def]
    exact div_nonneg hnum_nn (sub_pos.mpr hg1_lt).le
  have hall : ∀ m, ∀ i ≤ m, ∀ j ≤ G.Nv, 0 ≤ stage1SweepSolve G τ i j := by
    intro m; induction m with
    | zero =>
      intro i hi j _; rw [Nat.le_zero.mp hi, stage1SweepSolve_zero]
    | succ m ihm =>
      intro i hi j hjNv
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact ihm i (Nat.le_of_lt_succ hlt) j hjNv
      · have hdesc : ∀ k ≤ G.Nv, 0 ≤ stage1SweepSolve G τ (m + 1) (G.Nv - k) := by
          intro k
          induction k using Nat.strongRecOn with
          | ind k ihk =>
            intro hkNv
            cases k with
            | zero =>
              rw [Nat.sub_zero, stage1SweepSolve_speedLimit]
              have := S.c3_nonneg; have := G.dd_pos; have := S.vBar_pos; positivity
            | succ r =>
              let j' := G.Nv - (r + 1)
              have hj'_lt : j' < G.Nv := by dsimp [j']; omega
              have hnn_up : ∀ i' ≤ m + 1, ∀ j₀ ≤ G.Nv, (i' = m + 1 → j' < j₀) →
                  0 ≤ stage1SweepSolve G τ i' j₀ := by
                intro i' hi' j₀ hj₀ hgt
                rcases lt_or_eq_of_le hi' with hlt' | rfl
                · exact ihm i' (Nat.le_of_lt_succ hlt') j₀ hj₀
                · have hk_lt : G.Nv - j₀ < r + 1 := by
                    have := hgt rfl; dsimp [j'] at this; omega
                  have h0 := ihk (G.Nv - j₀) hk_lt (Nat.sub_le G.Nv j₀)
                  rwa [Nat.sub_sub_self hj₀] at h0
              change 0 ≤ stage1SweepSolve G τ (m + 1) j'
              by_cases hj'0 : j' = 0
              · have hnn_up0 : ∀ i' ≤ m + 1, ∀ j₀ ≤ G.Nv, (i' = m + 1 → 0 < j₀) →
                    0 ≤ stage1SweepSolve G τ i' j₀ :=
                  fun i' hi' j₀ hj₀ hgt ↦ hnn_up i' hi' j₀ hj₀ (fun heq ↦ hj'0 ▸ hgt heq)
                rw [hj'0, stage1SweepSolve_zero_vel_eq G τ (Nat.succ_pos m)]
                exact Real.sInf_nonneg fun y ⟨a, ha, hy⟩ ↦ hy ▸
                  hrhs_nn (Q := stage1SweepSolve G τ) (Nat.succ_pos m) G.hNv hnn_up0
                    a ⟨ha.1.le, ha.2⟩ (Or.inr ha.1)
              · rw [stage1SweepSolve_pos_vel_eq G τ (Nat.succ_pos m)
                  (Nat.pos_of_ne_zero hj'0) hj'_lt]
                exact Real.sInf_nonneg fun y ⟨a, ha, hy⟩ ↦ hy ▸
                  hrhs_nn (Q := stage1SweepSolve G τ) (Nat.succ_pos m) hj'_lt hnn_up a ha
                    (Or.inl (Nat.pos_of_ne_zero hj'0))
        simpa [Nat.sub_sub_self hjNv] using hdesc (G.Nv - j) (Nat.sub_le G.Nv j)
  exact fun i j hj ↦ hall i i le_rfl j hj

end Stage1Stationary


end Papers.arxiv_2201_04521
