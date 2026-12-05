/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Zhang, Yulong Xing, Eirik Endeve,
   "Energy conserving and well-balanced discontinuous Galerkin methods for the Euler-Poisson
   equations in spherical symmetry", arXiv:2205.04448 (staged 2022-05-09 snapshot;
   arxiv_metadata.json absent), https://arxiv.org/abs/2205.04448, DOI:
   https://doi.org/10.1093/mnras/stac1257. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2205_04448.DiscretePoisson

/-!
# RKF45 Equilibrium ODE Integration and Reference Equilibrium Recovery

This module formalizes §3.4.1–§3.4.2 of Zhang, Xing, and Endeve, *Energy conserving and
well-balanced discontinuous Galerkin methods for the Euler–Poisson equations in spherical symmetry*,
`arXiv:2205.04448` (staged 2022-05-09 snapshot; `mnras_body.tex`):
1. **§3.4.1 Non-autonomous explicit Runge–Kutta & RKF45 tableau (`eq:RKF45`)**:
   `explicitRKStages`, `explicitRKStep`, compatibility with `ButcherTableau.IsStageSolution` and
   `ButcherTableau.stageOut`, Fehlberg's 6-stage `rkf45Tableau`, and the errata disproof for the
   line-379 tableau (`rkf45PaperTableau`).
2. **§3.4.2 Reference equilibrium recovery & fluctuation decomposition**:
   `centerTraceState`, `recoveredCenterDensity`, `recoveredCenterPressure`, `recoveredKappa`,
   `recoveredAlpha`, `recoveredDensity`, `recoveredPressure`, `recoveredEquilibrium`
   (`eq:reference_operator`), `polytropicLaneEmdenState`, exact center recovery,
   `equilibriumProj` (`eq:ue`), `fluctuationPart` (`eq:uf`), and Remark 3.1 cutoff
   (`cutoffEquilibriumCell`).

## Main declarations

All declarations reside in `Papers.arxiv_2205_04448`:
* **§3.4.1**: `explicitRKStages`, `explicitRKStages_apply`, `explicitRKStep`,
  `explicitRKStages_stageSol_autonomous`, `explicitRKStep_eq_stageOut_autonomous`, `rkf45Tableau`,
  `rkf45Tableau_isExplicit`, `rkf45Tableau_isNodeConsistent`, `rkf45Tableau_isOrderOne`,
  `rkf45PaperTableau`, `rkf45PaperTableau_row3_sum_ne`, `not_isNodeConsistent_rkf45PaperTableau`.
* **§3.4.2**: `centerTraceState`, `recoveredCenterDensity`, `recoveredCenterPressure`,
  `recoveredKappa`, `recoveredAlpha`, `recoveredDensity`, `recoveredPressure`,
  `recoveredEquilibrium`, `recoveredPressure_eq_polytropicPressure`, `polytropicLaneEmdenState`,
  `polytropicLaneEmdenState_satisfiesPolytropicSteadyDensity`, `vectorGaussRadauProj_congr`,
  `exact_center_recovery`, `equilibriumProj`, `fluctuationPart`,
  `isVectorBrokenPoly_equilibriumProj`, `isVectorBrokenPoly_fluctuationPart`,
  `equilibriumProj_one_eq_zero`, `equilibriumProj_of_proj_eq`, `fluctuationPart_of_proj_eq_zero`,
  `cutoffEquilibriumCell`, `cutoffEquilibriumCell_eq_recovered_of_proj`.

## Source correspondence

* §3.4.1 (`eq:RKF45`, `mnras_body.tex` ll. 363–385): `explicitRKStages`, `explicitRKStep`,
  `rkf45Tableau`, `rkf45PaperTableau`.
* §3.4.2 (`eq:reference_operator`, `eq:ue`, `eq:uf`, Remark 3.1, ll. 390–425):
  `recoveredEquilibrium`, `polytropicLaneEmdenState`, `exact_center_recovery`, `equilibriumProj`,
  `fluctuationPart`, `cutoffEquilibriumCell`.

## Formalization Notes

* In §3.4.1 (`mnras_body.tex` l. 379), the 4th row of the RKF45 Butcher tableau prints
  `a_{3,2} = 7296 / 2196` instead of Fehlberg's `7296 / 2197`, violating node consistency
  (`∑_j a_{3,j} ≠ c_3 = 12 / 13`); proved in `rkf45PaperTableau_row3_sum_ne` and
  `not_isNodeConsistent_rkf45PaperTableau`.
* In §3.4.2 (`eq:reference_operator`, l. 400), the energy density prints
  `(κ / (γ - 1)) ρ_0^γ θ_n(r / α)^{γ / (γ - 1)}` (`p^d / (γ - 1)`, where
  `p^d = κ ρ_0^γ θ_n^{γ/(γ-1)}`), matching
  `hydrostaticState γ (recoveredDensity ...) (recoveredPressure ...) r`.
-/

@[expose] public section

namespace Papers.arxiv_2205_04448

open Filter MeasureTheory Set NumericalAnalysis.DiscontinuousGalerkin
open scoped Polynomial Matrix Topology Interval

/-! ### §3.4.1 Non-autonomous explicit Runge–Kutta and RKF45 tableau -/

section RKF45

/-- Explicit non-autonomous Runge–Kutta stage slopes `k_i`. -/
noncomputable def explicitRKStages {s : ℕ} (T : ButcherTableau s)
    (F : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ) (ξ h : ℝ) (y : Fin 2 → ℝ) (i : Fin s) : Fin 2 → ℝ :=
  F (ξ + T.nodes i * h) (y + h • ∑ m : Fin s,
    if _hm : m < i then T.matrix i m • explicitRKStages T F ξ h y m else 0)
termination_by i.val

lemma explicitRKStages_def {s : ℕ} (T : ButcherTableau s) (F : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ)
    (ξ h : ℝ) (y : Fin 2 → ℝ) (i : Fin s) :
    explicitRKStages T F ξ h y i = F (ξ + T.nodes i * h)
      (y + h • ∑ m : Fin s, if m < i then T.matrix i m • explicitRKStages T F ξ h y m else 0) := by
  rw [explicitRKStages]; rfl

/-- Recursive stage formula `k_i = F(ξ + c_i h, y + h ∑_{m < i} a_{im} k_m)` for explicit RK. -/
theorem explicitRKStages_apply {s : ℕ} (T : ButcherTableau s) (F : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ)
    (ξ h : ℝ) (y : Fin 2 → ℝ) (i : Fin s) :
    explicitRKStages T F ξ h y i = F (ξ + T.nodes i * h)
      (y + h • ∑ m : Fin s, if m < i then T.matrix i m • explicitRKStages T F ξ h y m else 0) :=
  explicitRKStages_def T F ξ h y i

/-- Explicit non-autonomous Runge–Kutta step `y_{j+1} = y_j + h ∑_i b_i k_i`. -/
noncomputable def explicitRKStep {s : ℕ} (T : ButcherTableau s)
    (F : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ) (ξ h : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  y + h • ∑ i : Fin s, T.weights i • explicitRKStages T F ξ h y i

lemma explicitRKStep_def {s : ℕ} (T : ButcherTableau s) (F : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ)
    (ξ h : ℝ) (y : Fin 2 → ℝ) :
    explicitRKStep T F ξ h y =
      y + h • ∑ i : Fin s, T.weights i • explicitRKStages T F ξ h y i := rfl

/-- For an explicit Butcher tableau `T` and an autonomous vector field `f`, the stage states
`Y_i = y + h ∑_m a_{im} k_m` solve `T.IsStageSolution f h y Y`. -/
theorem explicitRKStages_stageSol_autonomous {s : ℕ} {T : ButcherTableau s} (hT : T.IsExplicit)
    (f : (Fin 2 → ℝ) → Fin 2 → ℝ) (ξ h : ℝ) (y : Fin 2 → ℝ) :
    let k := explicitRKStages T (fun _ z ↦ f z) ξ h y
    let Y := fun i : Fin s ↦ y + h • ∑ m : Fin s, T.matrix i m • k m
    T.IsStageSolution f h y Y := by
  intro k Y; rw [ButcherTableau.isStageSolution_iff_forall]; intro i; simp only [Y]; congr 2
  exact Finset.sum_congr rfl fun m _ ↦ by
    have hm : Y m = y + h • ∑ j : Fin s, if j < m then T.matrix m j • k j else 0 := by
      dsimp only [Y]; congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj; · rfl
      · rw [hT m j (not_lt.mp hj), zero_smul]
    have hkm : k m = f (Y m) := by dsimp only [k]; rw [explicitRKStages_apply, ← hm]
    rw [hkm]

/-- For an explicit Butcher tableau `T` and an autonomous vector field `f`, `explicitRKStep`
matches `ButcherTableau.stageOut`. -/
theorem explicitRKStep_eq_stageOut_autonomous {s : ℕ} {T : ButcherTableau s} (hT : T.IsExplicit)
    (f : (Fin 2 → ℝ) → Fin 2 → ℝ) (ξ h : ℝ) (y : Fin 2 → ℝ) :
    let k := explicitRKStages T (fun _ z ↦ f z) ξ h y
    let Y := fun i : Fin s ↦ y + h • ∑ m : Fin s, T.matrix i m • k m
    explicitRKStep T (fun _ z ↦ f z) ξ h y = T.stageOut f h y Y := by
  intro k Y; rw [explicitRKStep_def, ButcherTableau.stageOut_apply]; congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hY : Y i = y + h • ∑ m : Fin s, if m < i then T.matrix i m • k m else 0 := by
    dsimp only [Y]; congr 2; refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with hm; · rfl
    · rw [hT i m (not_lt.mp hm), zero_smul]
  have hki : k i = f (Y i) := by dsimp only [k]; rw [explicitRKStages_apply, ← hY]
  rw [show explicitRKStages T (fun _ z ↦ f z) ξ h y i = k i from rfl, hki]

/-- Fehlberg's genuine 6-stage 5th-order Runge–Kutta–Fehlberg (RKF45) Butcher tableau with
`a_{3,2} = 7296 / 2197`. -/
noncomputable def rkf45Tableau : ButcherTableau 6 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => 1 / 4 | 2, 0 => 3 / 32 | 2, 1 => 9 / 32
    | 3, 0 => 1932 / 2197 | 3, 1 => -7200 / 2197 | 3, 2 => 7296 / 2197
    | 4, 0 => 439 / 216 | 4, 1 => -8 | 4, 2 => 3680 / 513 | 4, 3 => -845 / 4104
    | 5, 0 => -8 / 27 | 5, 1 => 2 | 5, 2 => -3544 / 2565 | 5, 3 => 1859 / 4104
    | 5, 4 => -11 / 40 | _, _ => 0
  weights := ![16 / 135, 0, 6656 / 12825, 28561 / 56430, -9 / 50, 2 / 55]
  nodes := ![0, 1 / 4, 3 / 8, 12 / 13, 1, 1 / 2]

lemma rkf45Tableau_def : rkf45Tableau = {
    matrix := Matrix.of fun i j ↦ match i.1, j.1 with
      | 1, 0 => 1 / 4 | 2, 0 => 3 / 32 | 2, 1 => 9 / 32
      | 3, 0 => 1932 / 2197 | 3, 1 => -7200 / 2197 | 3, 2 => 7296 / 2197
      | 4, 0 => 439 / 216 | 4, 1 => -8 | 4, 2 => 3680 / 513 | 4, 3 => -845 / 4104
      | 5, 0 => -8 / 27 | 5, 1 => 2 | 5, 2 => -3544 / 2565 | 5, 3 => 1859 / 4104
      | 5, 4 => -11 / 40 | _, _ => 0
    weights := ![16 / 135, 0, 6656 / 12825, 28561 / 56430, -9 / 50, 2 / 55]
    nodes := ![0, 1 / 4, 3 / 8, 12 / 13, 1, 1 / 2] } := rfl

/-- `rkf45Tableau` is strictly lower-triangular (explicit). -/
theorem rkf45Tableau_isExplicit : rkf45Tableau.IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]; intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [rkf45Tableau_def]

/-- `rkf45Tableau` satisfies node consistency `c_i = ∑_j a_{ij}` for every stage `i : Fin 6`. -/
theorem rkf45Tableau_isNodeConsistent : rkf45Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i
  rw [Fin.sum_univ_six]; fin_cases i <;> norm_num [rkf45Tableau_def]

/-- `rkf45Tableau` satisfies the classical order-1 condition `∑_i b_i = 1`. -/
theorem rkf45Tableau_isOrderOne : rkf45Tableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_six]; norm_num [rkf45Tableau_def]

/-- Perturbed 6-stage RKF45 Butcher tableau with entry `a_{3,2} = 7296 / 2196` in place of
`7296 / 2197`. -/
noncomputable def rkf45PaperTableau : ButcherTableau 6 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => 1 / 4 | 2, 0 => 3 / 32 | 2, 1 => 9 / 32
    | 3, 0 => 1932 / 2197 | 3, 1 => -7200 / 2197 | 3, 2 => 7296 / 2196
    | 4, 0 => 439 / 216 | 4, 1 => -8 | 4, 2 => 3680 / 513 | 4, 3 => -845 / 4104
    | 5, 0 => -8 / 27 | 5, 1 => 2 | 5, 2 => -3544 / 2565 | 5, 3 => 1859 / 4104
    | 5, 4 => -11 / 40 | _, _ => 0
  weights := ![16 / 135, 0, 6656 / 12825, 28561 / 56430, -9 / 50, 2 / 55]
  nodes := ![0, 1 / 4, 3 / 8, 12 / 13, 1, 1 / 2]

lemma rkf45PaperTableau_def : rkf45PaperTableau = {
    matrix := Matrix.of fun i j ↦ match i.1, j.1 with
      | 1, 0 => 1 / 4 | 2, 0 => 3 / 32 | 2, 1 => 9 / 32
      | 3, 0 => 1932 / 2197 | 3, 1 => -7200 / 2197 | 3, 2 => 7296 / 2196
      | 4, 0 => 439 / 216 | 4, 1 => -8 | 4, 2 => 3680 / 513 | 4, 3 => -845 / 4104
      | 5, 0 => -8 / 27 | 5, 1 => 2 | 5, 2 => -3544 / 2565 | 5, 3 => 1859 / 4104
      | 5, 4 => -11 / 40 | _, _ => 0
    weights := ![16 / 135, 0, 6656 / 12825, 28561 / 56430, -9 / 50, 2 / 55]
    nodes := ![0, 1 / 4, 3 / 8, 12 / 13, 1, 1 / 2] } := rfl

/-- The 4th-row sum of `rkf45PaperTableau` fails to equal its node `12 / 13`. -/
theorem rkf45PaperTableau_row3_sum_ne :
    (∑ j : Fin 6, rkf45PaperTableau.matrix 3 j) ≠ rkf45PaperTableau.nodes 3 := by
  rw [Fin.sum_univ_six]; norm_num [rkf45PaperTableau_def]

/-- The perturbed tableau `rkf45PaperTableau` is not node-consistent. -/
theorem not_isNodeConsistent_rkf45PaperTableau : ¬ rkf45PaperTableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro h; exact rkf45PaperTableau_row3_sum_ne (h 3).symm

end RKF45

/-! ### §3.4.2 Reference equilibrium recovery, fluctuation decomposition, and Remark 3.1 cutoff -/

section ReferenceEquilibrium

/-- Center trace state `u_h(0^+)` taken from the left endpoint of cell `0` (or `0` when `N = 0`). -/
noncomputable def centerTraceState {N : ℕ} (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) : Fin 3 → ℝ :=
  if hN : 0 < N then vectorLeftTrace x uh ⟨0, hN⟩ else 0

lemma centerTraceState_def {N : ℕ} (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) :
    centerTraceState x uh = if hN : 0 < N then vectorLeftTrace x uh ⟨0, hN⟩ else 0 := rfl

@[simp, grind =]
lemma centerTraceState_of_pos {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) : centerTraceState x uh = vectorLeftTrace x uh ⟨0, hN⟩ := by
  simp [centerTraceState, hN]

/-- Recovered central density `ρ_0 = (u_h(0^+))_0`. -/
noncomputable def recoveredCenterDensity {N : ℕ} (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) : ℝ := centerTraceState x uh 0

lemma recoveredCenterDensity_def {N : ℕ} (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) :
    recoveredCenterDensity x uh = centerTraceState x uh 0 := rfl

/-- Recovered central pressure `p_0 = p(u_h(0^+))`. -/
noncomputable def recoveredCenterPressure {N : ℕ} (γ : ℝ) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) : ℝ := statePressure γ (centerTraceState x uh)

lemma recoveredCenterPressure_def {N : ℕ} (γ : ℝ) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) :
    recoveredCenterPressure γ x uh = statePressure γ (centerTraceState x uh) := rfl

/-- Recovered polytropic constant `κ = p_0 / ρ_0^γ`. -/
noncomputable def recoveredKappa {N : ℕ} (γ : ℝ) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) : ℝ :=
  recoveredCenterPressure γ x uh / (recoveredCenterDensity x uh) ^ γ

lemma recoveredKappa_def {N : ℕ} (γ : ℝ) (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) :
    recoveredKappa γ x uh =
      recoveredCenterPressure γ x uh / (recoveredCenterDensity x uh) ^ γ := rfl

/-- Recovered Lane–Emden length scale `α = laneEmdenAlphaGamma γ κ G ρ_0`. -/
noncomputable def recoveredAlpha {N : ℕ} (γ G : ℝ) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) : ℝ :=
  laneEmdenAlphaGamma γ (recoveredKappa γ x uh) G (recoveredCenterDensity x uh)

lemma recoveredAlpha_def {N : ℕ} (γ G : ℝ) (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) :
    recoveredAlpha γ G x uh =
      laneEmdenAlphaGamma γ (recoveredKappa γ x uh) G (recoveredCenterDensity x uh) := rfl

/-- Recovered reference equilibrium density `ρ^d(r) = ρ_0 θ(r / α)^{1 / (γ - 1)}`. -/
noncomputable def recoveredDensity {N : ℕ} (γ G : ℝ) (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (r : ℝ) : ℝ :=
  recoveredCenterDensity x uh * (θ (r / recoveredAlpha γ G x uh)) ^ (1 / (γ - 1))
lemma recoveredDensity_def {N : ℕ} (γ G : ℝ) (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (r : ℝ) :
    recoveredDensity γ G θ x uh r =
      recoveredCenterDensity x uh * (θ (r / recoveredAlpha γ G x uh)) ^ (1 / (γ - 1)) := rfl

/-- Recovered reference equilibrium pressure `p^d(r) = κ ρ_0^γ θ(r / α)^{γ / (γ - 1)}`. -/
noncomputable def recoveredPressure {N : ℕ} (γ G : ℝ) (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (r : ℝ) : ℝ :=
  recoveredKappa γ x uh * (recoveredCenterDensity x uh) ^ γ *
    (θ (r / recoveredAlpha γ G x uh)) ^ (γ / (γ - 1))
lemma recoveredPressure_def {N : ℕ} (γ G : ℝ) (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (r : ℝ) :
    recoveredPressure γ G θ x uh r = recoveredKappa γ x uh * (recoveredCenterDensity x uh) ^ γ *
      (θ (r / recoveredAlpha γ G x uh)) ^ (γ / (γ - 1)) := rfl

/-- Recovered reference hydrostatic equilibrium state
`u^d(r) = (ρ^d(r), 0, p^d(r) / (γ - 1))^T`. -/
noncomputable def recoveredEquilibrium {N : ℕ} (γ G : ℝ) (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (r : ℝ) : Fin 3 → ℝ :=
  hydrostaticState γ (recoveredDensity γ G θ x uh) (recoveredPressure γ G θ x uh) r
lemma recoveredEquilibrium_def {N : ℕ} (γ G : ℝ) (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (r : ℝ) :
    recoveredEquilibrium γ G θ x uh r =
      hydrostaticState γ (recoveredDensity γ G θ x uh) (recoveredPressure γ G θ x uh) r := rfl

/-- Under `0 < ρ_0` and `0 ≤ θ (r / α)`, the recovered pressure equals the polytropic pressure
`κ (ρ^d(r))^γ`. -/
theorem recoveredPressure_eq_polytropicPressure {N : ℕ} {γ G : ℝ} {θ : ℝ → ℝ}
    {x : Fin (N + 1) → ℝ} {uh : Fin 3 → Fin N → ℝ[X]} {r : ℝ}
    (hρ0 : 0 < recoveredCenterDensity x uh) (hθ : 0 ≤ θ (r / recoveredAlpha γ G x uh)) :
    recoveredPressure γ G θ x uh r =
      polytropicPressure (recoveredKappa γ x uh) γ (recoveredDensity γ G θ x uh r) := by
  have hpow : 0 ≤ (θ (r / recoveredAlpha γ G x uh)) ^ (1 / (γ - 1)) := Real.rpow_nonneg hθ _
  have h1γ : 1 / (γ - 1) * γ = γ / (γ - 1) := by ring
  rw [recoveredPressure_def, polytropicPressure_def, recoveredDensity_def,
    Real.mul_rpow hρ0.le hpow, ← Real.rpow_mul hθ, h1γ]; ring

/-- Exact polytropic Lane–Emden equilibrium state
`(λ θ(r/α)^{1/(γ-1)}, 0, κ (λ θ(r/α)^{1/(γ-1)})^γ / (γ - 1))^T`. -/
noncomputable def polytropicLaneEmdenState (γ κ G lam : ℝ) (θ : ℝ → ℝ) (r : ℝ) : Fin 3 → ℝ :=
  let α := laneEmdenAlpha (1 / (γ - 1)) κ G lam
  let ρex := fun s ↦ lam * (θ (s / α)) ^ (1 / (γ - 1))
  hydrostaticState γ ρex (fun s ↦ polytropicPressure κ γ (ρex s)) r
lemma polytropicLaneEmdenState_def (γ κ G lam : ℝ) (θ : ℝ → ℝ) (r : ℝ) :
    polytropicLaneEmdenState γ κ G lam θ r = hydrostaticState γ
      (fun s ↦ lam * (θ (s / laneEmdenAlpha (1 / (γ - 1)) κ G lam)) ^ (1 / (γ - 1)))
      (fun s ↦ polytropicPressure κ γ
        (lam * (θ (s / laneEmdenAlpha (1 / (γ - 1)) κ G lam)) ^ (1 / (γ - 1)))) r := rfl

/-- The density component of `polytropicLaneEmdenState` satisfies
`SatisfiesPolytropicSteadyDensity` at `r` iff `θ` satisfies `SatisfiesLaneEmden (1 / (γ - 1))`
at `r / α`. -/
theorem polytropicLaneEmdenState_satisfiesPolytropicSteadyDensity {γ κ G lam : ℝ} {θ : ℝ → ℝ}
    {r : ℝ} (hγ : 1 < γ) (hκ : 0 < κ) (hG : 0 < G) (hlam : 0 < lam)
    (hθ_pos : ∀ᶠ z in 𝓝 (r / laneEmdenAlpha (1 / (γ - 1)) κ G lam), 0 < θ z)
    (hθ_diff : ∀ᶠ z in 𝓝 (r / laneEmdenAlpha (1 / (γ - 1)) κ G lam), DifferentiableAt ℝ θ z) :
    let α := laneEmdenAlpha (1 / (γ - 1)) κ G lam
    SatisfiesPolytropicSteadyDensity κ γ G (fun s ↦ (polytropicLaneEmdenState γ κ G lam θ s) 0) r ↔
      SatisfiesLaneEmden (1 / (γ - 1)) θ (r / α) := by
  have hn : 0 < 1 / (γ - 1) := div_pos zero_lt_one (sub_pos.mpr hγ)
  have hγn : γ = (1 / (γ - 1) + 1) / (1 / (γ - 1)) := by
    have h1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'; field_simp; ring
  have hfun : (fun s ↦ (polytropicLaneEmdenState γ κ G lam θ s) 0) =
      fun s ↦ lam * (θ (s / laneEmdenAlpha (1 / (γ - 1)) κ G lam)) ^ (1 / (γ - 1)) := rfl
  rw [hfun]; exact satisfiesPolytropicSteadyDensity_iff_laneEmden hn hγn hκ hG hlam hθ_pos hθ_diff

private lemma polyL2Proj_congr {k : ℕ} {a b : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ}
    (huv : ∀ r ∈ Set.Icc a b, u r = v r) : polyL2Proj k a b u = polyL2Proj k a b v := by
  rw [polyL2Proj_def, polyL2Proj_def]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hint : (∫ r in a..b, u r * (scaledShiftedLegendre m a b).eval r) =
      ∫ r in a..b, v r * (scaledShiftedLegendre m a b).eval r :=
    intervalIntegral.integral_congr fun r hr ↦ by rw [uIcc_of_le hab] at hr; rw [huv r hr]
  rw [hint]

/-- `vectorGaussRadauProj` depends only on the values of `U` on `[x_0, x_N]`. -/
theorem vectorGaussRadauProj_congr {N : ℕ} (k : ℕ) {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    {U V : ℝ → Fin 3 → ℝ} (hUV : ∀ r ∈ Set.Icc (x 0) (x (Fin.last N)), U r = V r) :
    vectorGaussRadauProj k x U = vectorGaussRadauProj k x V := by
  ext i j : 2
  have hcell : ∀ r ∈ meshCell x j, U r i = V r i := fun r hr ↦
    congrArg (fun f : Fin 3 → ℝ ↦ f i) (hUV r ⟨(hx.monotone (Fin.zero_le _)).trans hr.1,
      hr.2.trans (hx.monotone (Fin.le_last _))⟩)
  change gaussRadauLeftProj k (x j.castSucc) (x j.succ) (fun r ↦ U r i) =
    gaussRadauLeftProj k (x j.castSucc) (x j.succ) (fun r ↦ V r i)
  rw [gaussRadauLeftProj_def, gaussRadauLeftPoly_def, gaussRadauLeftProj_def,
    gaussRadauLeftPoly_def, polyL2Proj_congr (hx.le_succ j) hcell,
    hcell (x j.castSucc) (Set.left_mem_Icc.mpr (hx.le_succ j))]

/-- Exact center recovery: from the left Gauss–Radau projection
`uh = vectorGaussRadauProj k x (polytropicLaneEmdenState γ κ G lam θ)` on a mesh with `x 0 = 0`
and positive parameters `1 < γ`, `0 < κ`, `0 < G`, `0 < lam`, `θ 0 = 1`, the recovered central
quantities match `lam`, `κ * lam^γ`, `κ`, and `α` with `0 < recoveredAlpha γ G x uh`, and
`recoveredEquilibrium γ G θ x uh r = uex r` at every `r` where `0 ≤ θ (r / α)`. -/
theorem exact_center_recovery {N : ℕ} (hN : 0 < N) (k : ℕ) {γ κ G lam : ℝ} {θ : ℝ → ℝ}
    {x : Fin (N + 1) → ℝ} (hx0 : x 0 = 0)
    (hγ : 1 < γ) (hκ : 0 < κ) (hG : 0 < G) (hlam : 0 < lam) (hθ0 : θ 0 = 1) :
    let uex := polytropicLaneEmdenState γ κ G lam θ
    let uh := vectorGaussRadauProj k x uex
    let α := laneEmdenAlpha (1 / (γ - 1)) κ G lam
    recoveredCenterDensity x uh = lam ∧ recoveredCenterPressure γ x uh = κ * lam ^ γ ∧
      recoveredKappa γ x uh = κ ∧ recoveredAlpha γ G x uh = α ∧
      0 < recoveredAlpha γ G x uh ∧
      (∀ r : ℝ, 0 ≤ θ (r / α) → recoveredEquilibrium γ G θ x uh r = uex r) := by
  intro uex uh α
  have hcast0 : (⟨0, hN⟩ : Fin N).castSucc = 0 := Fin.ext rfl
  have htrace : centerTraceState x uh = uex 0 := by
    rw [centerTraceState_of_pos hN, vectorLeftTrace_vectorGaussRadauProj, hcast0, hx0]
  have huex0 : uex 0 = ![lam, 0, κ * lam ^ γ / (γ - 1)] := by
    simp [uex, polytropicLaneEmdenState_def, hydrostaticState_def, eulerState_def,
      polytropicPressure_def, hθ0]
  have hρ0 : recoveredCenterDensity x uh = lam := by
    rw [recoveredCenterDensity_def, htrace, huex0]; rfl
  have hp0 : recoveredCenterPressure γ x uh = κ * lam ^ γ := by
    rw [recoveredCenterPressure_def, htrace, huex0, statePressure_zero_momentum,
      mul_div_cancel₀ _ (sub_ne_zero.mpr hγ.ne')]
  have hκ_eq : recoveredKappa γ x uh = κ := by
    rw [recoveredKappa_def, hρ0, hp0, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hlam γ).ne']
  have hn_pos : 0 < 1 / (γ - 1) := div_pos zero_lt_one (sub_pos.mpr hγ)
  have hα_eq : recoveredAlpha γ G x uh = α := by
    rw [recoveredAlpha_def, hκ_eq, hρ0]
    have hγn : γ = (1 / (γ - 1) + 1) / (1 / (γ - 1)) := by
      have h1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'; field_simp; ring
    exact laneEmdenAlphaGamma_eq_laneEmdenAlpha hn_pos.ne' hγn
  have hα_pos : 0 < recoveredAlpha γ G x uh := by
    rw [hα_eq]; exact laneEmdenAlpha_pos (by linarith) hκ hG hlam
  refine ⟨hρ0, hp0, hκ_eq, hα_eq, hα_pos, fun r hr ↦ ?_⟩
  have hdens : recoveredDensity γ G θ x uh = fun s ↦ lam * (θ (s / α)) ^ (1 / (γ - 1)) := by
    ext s; rw [recoveredDensity_def, hρ0, hα_eq]
  have hpres : recoveredPressure γ G θ x uh r =
      polytropicPressure κ γ (lam * (θ (r / α)) ^ (1 / (γ - 1))) := by
    rw [recoveredPressure_eq_polytropicPressure (hρ0.symm ▸ hlam) (hα_eq ▸ hr), hκ_eq, hdens]
  rw [recoveredEquilibrium_def, hydrostaticState_def]
  dsimp only [uex]; rw [polytropicLaneEmdenState_def, hydrostaticState_def, hdens, hpres]

/-- Projected equilibrium component `u_h^e = P u^d` in the broken vector polynomial space. -/
noncomputable def equilibriumProj {N : ℕ} (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) : Fin 3 → Fin N → ℝ[X] :=
  vectorGaussRadauProj k x (recoveredEquilibrium γ G θ x uh)
lemma equilibriumProj_def {N : ℕ} (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) :
    equilibriumProj k γ G θ x uh = vectorGaussRadauProj k x (recoveredEquilibrium γ G θ x uh) := rfl

/-- Fluctuation part `u_h^f = u_h - u_h^e` in the broken vector polynomial space. -/
noncomputable def fluctuationPart {N : ℕ} (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) : Fin 3 → Fin N → ℝ[X] :=
  uh - equilibriumProj k γ G θ x uh
lemma fluctuationPart_def {N : ℕ} (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) :
    fluctuationPart k γ G θ x uh = uh - equilibriumProj k γ G θ x uh := rfl

/-- The projected equilibrium component `equilibriumProj` lies in `IsVectorBrokenPoly k`. -/
theorem isVectorBrokenPoly_equilibriumProj {N : ℕ} (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) :
    IsVectorBrokenPoly k (equilibriumProj k γ G θ x uh) :=
  isVectorBrokenPoly_vectorGaussRadauProj k x (recoveredEquilibrium γ G θ x uh)

/-- The fluctuation part `fluctuationPart` lies in `IsVectorBrokenPoly k` whenever `uh` does. -/
theorem isVectorBrokenPoly_fluctuationPart {N k : ℕ} {γ G : ℝ} {θ : ℝ → ℝ}
    {x : Fin (N + 1) → ℝ} {uh : Fin 3 → Fin N → ℝ[X]} (huh : IsVectorBrokenPoly k uh) :
    IsVectorBrokenPoly k (fluctuationPart k γ G θ x uh) :=
  huh.sub (isVectorBrokenPoly_equilibriumProj k γ G θ x uh)

/-- The momentum component of the projected reference equilibrium `u_h^e` is identically zero. -/
@[simp, grind =]
theorem equilibriumProj_one_eq_zero {N : ℕ} (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) :
    equilibriumProj k γ G θ x uh 1 = 0 := by
  ext j : 1
  change gaussRadauLeftProj k (x j.castSucc) (x j.succ)
    (fun r ↦ recoveredEquilibrium γ G θ x uh r 1) = 0
  have hzero : (fun r ↦ recoveredEquilibrium γ G θ x uh r 1) = 0 := funext fun r ↦ rfl
  rw [hzero, gaussRadauLeftProj_zero]

/-- At the projected polytropic equilibrium `uh_0 = vectorGaussRadauProj k x u_ex` (with
`0 ≤ θ (r / α)` on `[x_0, x_N]`), `equilibriumProj k γ G θ x uh_0 = uh_0`. -/
theorem equilibriumProj_of_proj_eq {N : ℕ} (hN : 0 < N) (k : ℕ) {γ κ G lam : ℝ} {θ : ℝ → ℝ}
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0)
    (hγ : 1 < γ) (hκ : 0 < κ) (hG : 0 < G) (hlam : 0 < lam) (hθ0 : θ 0 = 1)
    (hθ_nonneg : ∀ r ∈ Set.Icc (x 0) (x (Fin.last N)),
      0 ≤ θ (r / laneEmdenAlpha (1 / (γ - 1)) κ G lam)) :
    let uh0 := vectorGaussRadauProj k x (polytropicLaneEmdenState γ κ G lam θ)
    equilibriumProj k γ G θ x uh0 = uh0 := by
  intro uh0
  obtain ⟨_, _, _, _, _, hud⟩ := exact_center_recovery hN k hx0 hγ hκ hG hlam hθ0
  rw [equilibriumProj_def]; exact vectorGaussRadauProj_congr k hx fun r hr ↦ hud r (hθ_nonneg r hr)

/-- At the projected polytropic equilibrium `uh_0`, the fluctuation part `u_h^f` vanishes. -/
theorem fluctuationPart_of_proj_eq_zero {N : ℕ} (hN : 0 < N) (k : ℕ) {γ κ G lam : ℝ}
    {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0)
    (hγ : 1 < γ) (hκ : 0 < κ) (hG : 0 < G) (hlam : 0 < lam) (hθ0 : θ 0 = 1)
    (hθ_nonneg : ∀ r ∈ Set.Icc (x 0) (x (Fin.last N)),
      0 ≤ θ (r / laneEmdenAlpha (1 / (γ - 1)) κ G lam)) :
    let uh0 := vectorGaussRadauProj k x (polytropicLaneEmdenState γ κ G lam θ)
    fluctuationPart k γ G θ x uh0 = 0 := by
  intro uh0
  rw [fluctuationPart_def,
    equilibriumProj_of_proj_eq hN k hx hx0 hγ hκ hG hlam hθ0 hθ_nonneg, sub_self]

/-- Cellwise equilibrium cutoff: given an admissible dimensionless radius range `Ω_ξ : Set ℝ`,
returns `0` on cell `j` if some `r ∈ meshCell x j` maps outside `Ω_ξ` or if the recovered density
or pressure at the left cell face exceeds twice the numerical trace (`ρ^d(x_j) > 2 ρ_{h,j}^+` or
`p^d(x_j) > 2 p_{h,j}^+`), and `u^d(r)` otherwise. -/
noncomputable def cutoffEquilibriumCell {N : ℕ} (γ G : ℝ) (θ : ℝ → ℝ) (Ω_ξ : Set ℝ)
    (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) (r : ℝ) : Fin 3 → ℝ :=
  @ite (Fin 3 → ℝ)
    ((∃ s ∈ meshCell x j, s / recoveredAlpha γ G x uh ∉ Ω_ξ) ∨
      recoveredDensity γ G θ x uh (x j.castSucc) > 2 * (vectorLeftTrace x uh j) 0 ∨
      recoveredPressure γ G θ x uh (x j.castSucc) >
        2 * statePressure γ (vectorLeftTrace x uh j))
    (Classical.propDecidable _) 0 (recoveredEquilibrium γ G θ x uh r)

lemma cutoffEquilibriumCell_def {N : ℕ} (γ G : ℝ) (θ : ℝ → ℝ) (Ω_ξ : Set ℝ)
    (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) (r : ℝ) :
    cutoffEquilibriumCell γ G θ Ω_ξ x uh j r =
      @ite (Fin 3 → ℝ)
        ((∃ s ∈ meshCell x j, s / recoveredAlpha γ G x uh ∉ Ω_ξ) ∨
          recoveredDensity γ G θ x uh (x j.castSucc) > 2 * (vectorLeftTrace x uh j) 0 ∨
          recoveredPressure γ G θ x uh (x j.castSucc) >
            2 * statePressure γ (vectorLeftTrace x uh j))
        (Classical.propDecidable _) 0 (recoveredEquilibrium γ G θ x uh r) := rfl

/-- At a projected positive equilibrium whose scaled radii on `meshCell x j` lie in `Ω_ξ`, the
cutoff is inactive and `cutoffEquilibriumCell` returns `u^d(r)`. -/
theorem cutoffEquilibriumCell_eq_recovered_of_proj {N : ℕ} (hN : 0 < N) (k : ℕ)
    {γ κ G lam : ℝ} {θ : ℝ → ℝ} {Ω_ξ : Set ℝ} {x : Fin (N + 1) → ℝ} (hx0 : x 0 = 0)
    (hγ : 1 < γ) (hκ : 0 < κ) (hG : 0 < G) (hlam : 0 < lam) (hθ0 : θ 0 = 1)
    {j : Fin N}
    (hΩ : ∀ s ∈ meshCell x j, s / laneEmdenAlpha (1 / (γ - 1)) κ G lam ∈ Ω_ξ)
    (hθ_pos : 0 < θ (x j.castSucc / laneEmdenAlpha (1 / (γ - 1)) κ G lam)) :
    let uh0 := vectorGaussRadauProj k x (polytropicLaneEmdenState γ κ G lam θ)
    ∀ r : ℝ,
      cutoffEquilibriumCell γ G θ Ω_ξ x uh0 j r = recoveredEquilibrium γ G θ x uh0 r := by
  intro uh0 r
  obtain ⟨hρ0, _, hκ_eq, hα, _, hud⟩ := exact_center_recovery hN k hx0 hγ hκ hG hlam hθ0
  have hud_j := hud (x j.castSucc) hθ_pos.le
  have htrace : vectorLeftTrace x uh0 j = polytropicLaneEmdenState γ κ G lam θ (x j.castSucc) :=
    vectorLeftTrace_vectorGaussRadauProj k x _ j
  have hρ_eq : recoveredDensity γ G θ x uh0 (x j.castSucc) = (vectorLeftTrace x uh0 j) 0 := by
    rw [htrace, ← hud_j]; rfl
  have hρ_pos : 0 < recoveredDensity γ G θ x uh0 (x j.castSucc) := by
    rw [hρ_eq, htrace]; exact mul_pos hlam (Real.rpow_pos_of_pos hθ_pos _)
  have hp_eq : recoveredPressure γ G θ x uh0 (x j.castSucc) =
      statePressure γ (vectorLeftTrace x uh0 j) := by
    rw [htrace, ← hud_j, recoveredEquilibrium_def, hydrostaticState_def, eulerState_def,
      statePressure_zero_momentum, mul_div_cancel₀ _ (sub_ne_zero.mpr hγ.ne')]
  have hp_pos : 0 < recoveredPressure γ G θ x uh0 (x j.castSucc) := by
    rw [recoveredPressure_eq_polytropicPressure (hρ0.symm ▸ hlam) (hα.symm ▸ hθ_pos.le), hκ_eq]
    exact polytropicPressure_pos hκ hρ_pos
  have hnot : ¬ ((∃ s ∈ meshCell x j, s / recoveredAlpha γ G x uh0 ∉ Ω_ξ) ∨
      recoveredDensity γ G θ x uh0 (x j.castSucc) > 2 * (vectorLeftTrace x uh0 j) 0 ∨
      recoveredPressure γ G θ x uh0 (x j.castSucc) >
        2 * statePressure γ (vectorLeftTrace x uh0 j)) := by
    rintro (⟨s, hs, hs_out⟩ | hρgt | hpgt)
    · exact hs_out (hα ▸ hΩ s hs)
    · linarith
    · linarith
  rw [cutoffEquilibriumCell_def, ite_eq_right]; exact fun h ↦ absurd h hnot

end ReferenceEquilibrium

end Papers.arxiv_2205_04448
