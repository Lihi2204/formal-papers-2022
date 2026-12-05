module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iasson Karafyllis, Dionysis Theodosis,
   Markos Papageorgiou, "Constructing Artificial Traffic Fluids by Designing Cruise
   Controllers", arXiv:2203.02788 (v1), https://arxiv.org/abs/2203.02788. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02788.NewtonianController
public import Papers.arxiv_2203_02788.RelativisticController
public import Papers.arxiv_2203_02788.Sec35Potentials

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Concrete 10-Vehicle Viscous and Inviscid Controller Benchmark (`arXiv:2203.02788`)

Formalizes the concrete 10-vehicle road geometry, repulsive/viscous potentials, initial state,
and full closed-loop viscous, inviscid, and kinematic-bicycle benchmark instantiations for both the
Pseudo-Relativistic Cruise Controller (PRCC, via Theorem 1) and the Newtonian Cruise Controller
(NCC, via Theorem 2) under standard Lean axioms.

## Main declarations

In `namespace Papers.arxiv_2203_02788`:
* `benchmarkRoad10`, `benchmarkPotentials10`, `benchmarkInitialState10`,
  `benchmarkInitialState10_mem_roadDomain`: 10-vehicle admissible parameters and state.
* `benchmark10_prcc_viscous`, `benchmark10_prcc_inviscid`, `benchmark10_prcc_kinematic_trajectory`:
  full PRCC viscous/inviscid Theorem 1 and kinematic-bicycle benchmark verification.
* `benchmark10_ncc_viscous`, `benchmark10_ncc_inviscid`, `benchmark10_ncc_kinematic_trajectory`:
  full NCC viscous/inviscid Theorem 2 and kinematic-bicycle benchmark verification.

## Source correspondence & errata

From `2-D_ACC_SCL.tex` (`arXiv:2203.02788v1`, 2022):
Section 3.5 (lines 292–315) instantiated with Section 3.4 Theorems 1 and 2 and Section 2 input
transformation (`\eqref{GrindEQ__2_1_}`–`\eqref{GrindEQ__2_2_}`). Source discrepancies: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2203_02788
open Filter Set Topology

/-! ### 1. Joint Intended-Domain Non-Vacuity on the Concrete 10-Vehicle Benchmark -/
section Benchmark10

/-- Concrete 10-vehicle lane-free road geometry (`a = 7.2`, `v_max = 35`, `v* = 30`, `φ = 0.25`,
`p = 5.11`, `L = 5.59`). -/
def benchmarkRoad10 : RoadGeometry 10 :=
  sec35RoadGeometry 10 (72 / 10) 35 30 (1 / 4) (511 / 100) (559 / 100)
lemma benchmarkRoad10_def :
    benchmarkRoad10 = sec35RoadGeometry 10 (72 / 10) 35 30 (1 / 4) (511 / 100) (559 / 100) := by
  rfl

/-- Concrete 10-vehicle repulsive potential and viscosity bundle (`λ = 25`, `c = 3 / 2`). -/
def benchmarkPotentials10 (q₁ q₂ : ℝ) : CruisePotentials 10 :=
  sec35CruisePotentials 10 (72 / 10) (559 / 100) 25 (3 / 2) q₁ q₂
lemma benchmarkPotentials10_def (q₁ q₂ : ℝ) :
    benchmarkPotentials10 q₁ q₂ =
      sec35CruisePotentials 10 (72 / 10) (559 / 100) 25 (3 / 2) q₁ q₂ := by rfl

/-- Admissibility of `benchmarkRoad10`. -/
theorem isAdmissibleRoad_benchmarkRoad10 : IsAdmissibleRoad benchmarkRoad10 := by
  rw [benchmarkRoad10_def]
  exact isAdmissibleRoad_sec35 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [Real.pi_gt_three])
    ((show (30 : ℝ) / 35 < 1 - (1 / 4 : ℝ) ^ 2 / 2 by norm_num).trans_le
      (@Real.one_sub_sq_div_two_le_cos (1 / 4))) (by norm_num) (by norm_num)

/-- Admissibility of `benchmarkPotentials10 q₁ q₂` when `0 < q₁` and `0 ≤ q₂`. -/
theorem isAdmissiblePotentials_benchmarkPotentials10 {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂) :
    IsAdmissiblePotentials benchmarkRoad10 (benchmarkPotentials10 q₁ q₂) := by
  rw [benchmarkRoad10_def, benchmarkPotentials10_def]
  exact isAdmissiblePotentials_sec35 10 35 30 (1 / 4) (511 / 100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hq₁ hq₂

/-- When `0 < q₂`, `benchmarkPotentials10 q₁ q₂` defines a genuinely viscous controller. -/
theorem not_isInviscid_benchmarkPotentials10 {q₁ q₂ : ℝ} (hq₂ : 0 < q₂) :
    ¬ IsInviscid benchmarkRoad10 (benchmarkPotentials10 q₁ q₂) := by
  rw [benchmarkRoad10_def, benchmarkPotentials10_def,
    isInviscid_sec35_iff (by omega) _ _ _ _ _ (by norm_num)]; exact hq₂.ne'

/-- When `q₂ = 0`, `benchmarkPotentials10 q₁ 0` defines an inviscid controller. -/
theorem isInviscid_benchmarkPotentials10_zero (q₁ : ℝ) :
    IsInviscid benchmarkRoad10 (benchmarkPotentials10 q₁ 0) := by
  rw [benchmarkRoad10_def, benchmarkPotentials10_def]
  exact isInviscid_sec35_zero 10 _ _ _ _ _ _ _ _ _

/-- Explicit 10-vehicle initial state spaced `10 m` apart on the centerline at speed `20 m/s`. -/
def benchmarkInitialState10 : TrafficState 10 :=
  mkTrafficState (fun i ↦ 10 * (i.val : ℝ)) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 20)
lemma benchmarkInitialState10_def :
    benchmarkInitialState10 =
      mkTrafficState (fun i ↦ 10 * (i.val : ℝ)) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 20) := by rfl

/-- The explicit 10-vehicle state `benchmarkInitialState10` lies in `roadDomain benchmarkRoad10`. -/
theorem benchmarkInitialState10_mem_roadDomain :
    benchmarkInitialState10 ∈ roadDomain benchmarkRoad10 := by
  refine (mem_roadDomain_iff benchmarkRoad10 benchmarkInitialState10).mpr ⟨?_, fun i j hij ↦ ?_⟩
  · rw [mem_stateBox_iff]; intro i
    simp only [benchmarkInitialState10_def, benchmarkRoad10_def, posY_mkTrafficState,
      heading_mkTrafficState, speed_mkTrafficState, roadHalfWidth_sec35RoadGeometry,
      phi_sec35RoadGeometry, vMax_sec35RoadGeometry]; norm_num
  · have hgap : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
      have hne : ((i.val : ℤ) - (j.val : ℤ)) ≠ 0 := by intro h; apply hij; ext; omega
      exact_mod_cast Int.one_le_abs hne
    have hx : (10 : ℝ) ≤ |posX benchmarkInitialState10 i - posX benchmarkInitialState10 j| := by
      rw [benchmarkInitialState10_def, posX_mkTrafficState, posX_mkTrafficState, ← mul_sub,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]; linarith
    have hL : benchmarkRoad10.L i j < 10 := by
      simp only [benchmarkRoad10_def, L_sec35RoadGeometry]; norm_num
    exact (hL.trans_le hx).trans_le
      (abs_posX_sub_le_ellipticalDist isAdmissibleRoad_benchmarkRoad10 benchmarkInitialState10 i j)

private lemma linear_damping_admissible {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ 1 (fun s : ℝ ↦ μ * s) ∧ (fun s : ℝ ↦ μ * s) 0 = 0 ∧ ∀ x ≠ 0, 0 < x * (μ * x) :=
  ⟨by fun_prop, mul_zero μ, fun x hx ↦ by
    rw [show x * (μ * x) = μ * x ^ 2 by ring]; exact mul_pos hμ (sq_pos_of_ne_zero hx)⟩
private lemma id_coupling_admissible :
    ContDiff ℝ 1 (fun s : ℝ ↦ s) ∧ ∀ x : ℝ, 0 < deriv (fun s : ℝ ↦ s) x :=
  ⟨contDiff_id, fun x ↦ by simp⟩

/-- Closed-loop global existence, uniqueness, velocity and control regulation, and uniform CLF
control envelopes on the concrete 10-vehicle viscous PRCC benchmark (`q₁ = 35⁻² · 10⁻³`,
`q₂ = (1 / 2) · 35⁻²`, `μ₁ = 2 / 5`, `μ₂ = 35⁻²`, `A = 1`, `b = 1`). -/
theorem benchmark10_prcc_viscous :
    let P := benchmarkPotentials10 ((35 ^ 2 : ℝ)⁻¹ * (10 ^ 3 : ℝ)⁻¹)
      ((1 / 2 : ℝ) * (35 ^ 2 : ℝ)⁻¹)
    let f₁ := fun s : ℝ ↦ (35 ^ 2 : ℝ)⁻¹ * s; let f₂ := fun s : ℝ ↦ (2 / 5 : ℝ) * s
    let g := fun s : ℝ ↦ s
    ¬ IsInviscid benchmarkRoad10 P ∧
      ∃ Q₁ Q₂ : ℝ → ℝ, Monotone Q₁ ∧ Monotone Q₂ ∧ (∀ s ≥ 0, 0 ≤ Q₁ s ∧ 0 ≤ Q₂ s) ∧
        (∀ w₀ ∈ roadDomain benchmarkRoad10, ∃ w : ℝ → TrafficState 10, w 0 = w₀ ∧
          IsBicycleTrajectoryOn benchmarkRoad10 w
            (fun t ↦ prccSteer benchmarkRoad10 P 1 1 f₁ f₂ g g (w t))
            (fun t ↦ prccAccel benchmarkRoad10 P f₁ g (w t)) (Ici 0) ∧
          (∀ w' : ℝ → TrafficState 10, w' 0 = w₀ →
            IsBicycleTrajectoryWithinOn benchmarkRoad10 w'
              (fun t ↦ prccSteer benchmarkRoad10 P 1 1 f₁ f₂ g g (w' t))
              (fun t ↦ prccAccel benchmarkRoad10 P f₁ g (w' t)) (Ici 0) → EqOn w' w (Ici 0)) ∧
          (∀ i, Tendsto (fun t ↦ speed (w t) i) atTop (𝓝 benchmarkRoad10.vStar) ∧
            Tendsto (fun t ↦ heading (w t) i) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ speed (w t) i * Real.sin (heading (w t) i)) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ prccSteer benchmarkRoad10 P 1 1 f₁ f₂ g g (w t) i) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ prccAccel benchmarkRoad10 P f₁ g (w t) i) atTop (𝓝 0))) ∧
        (∀ w : ℝ → TrafficState 10, IsBicycleTrajectoryWithinOn benchmarkRoad10 w
          (fun t ↦ prccSteer benchmarkRoad10 P 1 1 f₁ f₂ g g (w t))
          (fun t ↦ prccAccel benchmarkRoad10 P f₁ g (w t)) (Ici 0) → ∀ t ≥ 0, ∀ i,
            |prccAccel benchmarkRoad10 P f₁ g (w t) i| ≤
              Q₁ (relativisticCLF benchmarkRoad10 P 1 1 (w 0)) ∧
            |prccSteer benchmarkRoad10 P 1 1 f₁ f₂ g g (w t) i| ≤
              Q₂ (relativisticCLF benchmarkRoad10 P 1 1 (w 0))) := by
  dsimp only
  obtain ⟨hf₁, hf₁0, hf₁_pos⟩ := linear_damping_admissible (by norm_num : (0 : ℝ) < (35 ^ 2 : ℝ)⁻¹)
  obtain ⟨hf₂, hf₂0, hf₂_pos⟩ := linear_damping_admissible (by norm_num : (0 : ℝ) < 2 / 5)
  obtain ⟨hg, hg_pos⟩ := id_coupling_admissible
  have hb : 1 - benchmarkRoad10.vStar / benchmarkRoad10.vMax < 1 := by
    simp only [benchmarkRoad10_def, vStar_sec35RoadGeometry, vMax_sec35RoadGeometry]; norm_num
  exact ⟨not_isInviscid_benchmarkPotentials10 (by norm_num),
    theorem_1_prcc_closed_loop isAdmissibleRoad_benchmarkRoad10
      (isAdmissiblePotentials_benchmarkPotentials10 (by norm_num) (by norm_num))
      one_pos hb hf₁ hf₁0 hf₁_pos hf₂ hf₂0 hf₂_pos hg hg_pos hg hg_pos⟩

/-- Closed-loop global existence, uniqueness, velocity and control regulation, and uniform CLF
control envelopes on the concrete 10-vehicle inviscid PRCC benchmark (`q₁ = 35⁻² · 10⁻³`,
`q₂ = 0`, `μ₁ = 2 / 5`, `μ₂ = 35⁻²`, `A = 1`, `b = 1`). -/
theorem benchmark10_prcc_inviscid :
    let P := benchmarkPotentials10 ((35 ^ 2 : ℝ)⁻¹ * (10 ^ 3 : ℝ)⁻¹) 0
    let f₁ := fun s : ℝ ↦ (35 ^ 2 : ℝ)⁻¹ * s; let f₂ := fun s : ℝ ↦ (2 / 5 : ℝ) * s
    let g := fun s : ℝ ↦ s
    IsInviscid benchmarkRoad10 P ∧
      ∃ Q₁ Q₂ : ℝ → ℝ, Monotone Q₁ ∧ Monotone Q₂ ∧ (∀ s ≥ 0, 0 ≤ Q₁ s ∧ 0 ≤ Q₂ s) ∧
        (∀ w₀ ∈ roadDomain benchmarkRoad10, ∃ w : ℝ → TrafficState 10, w 0 = w₀ ∧
          IsBicycleTrajectoryOn benchmarkRoad10 w
            (fun t ↦ prccSteer benchmarkRoad10 P 1 1 f₁ f₂ g g (w t))
            (fun t ↦ prccAccel benchmarkRoad10 P f₁ g (w t)) (Ici 0) ∧
          (∀ w' : ℝ → TrafficState 10, w' 0 = w₀ →
            IsBicycleTrajectoryWithinOn benchmarkRoad10 w'
              (fun t ↦ prccSteer benchmarkRoad10 P 1 1 f₁ f₂ g g (w' t))
              (fun t ↦ prccAccel benchmarkRoad10 P f₁ g (w' t)) (Ici 0) → EqOn w' w (Ici 0)) ∧
          (∀ i, Tendsto (fun t ↦ speed (w t) i) atTop (𝓝 benchmarkRoad10.vStar) ∧
            Tendsto (fun t ↦ heading (w t) i) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ speed (w t) i * Real.sin (heading (w t) i)) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ prccSteer benchmarkRoad10 P 1 1 f₁ f₂ g g (w t) i) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ prccAccel benchmarkRoad10 P f₁ g (w t) i) atTop (𝓝 0))) ∧
        (∀ w : ℝ → TrafficState 10, IsBicycleTrajectoryWithinOn benchmarkRoad10 w
          (fun t ↦ prccSteer benchmarkRoad10 P 1 1 f₁ f₂ g g (w t))
          (fun t ↦ prccAccel benchmarkRoad10 P f₁ g (w t)) (Ici 0) → ∀ t ≥ 0, ∀ i,
            |prccAccel benchmarkRoad10 P f₁ g (w t) i| ≤
              Q₁ (relativisticCLF benchmarkRoad10 P 1 1 (w 0)) ∧
            |prccSteer benchmarkRoad10 P 1 1 f₁ f₂ g g (w t) i| ≤
              Q₂ (relativisticCLF benchmarkRoad10 P 1 1 (w 0))) := by
  dsimp only
  obtain ⟨hf₁, hf₁0, hf₁_pos⟩ := linear_damping_admissible (by norm_num : (0 : ℝ) < (35 ^ 2 : ℝ)⁻¹)
  obtain ⟨hf₂, hf₂0, hf₂_pos⟩ := linear_damping_admissible (by norm_num : (0 : ℝ) < 2 / 5)
  obtain ⟨hg, hg_pos⟩ := id_coupling_admissible
  have hb : 1 - benchmarkRoad10.vStar / benchmarkRoad10.vMax < 1 := by
    simp only [benchmarkRoad10_def, vStar_sec35RoadGeometry, vMax_sec35RoadGeometry]; norm_num
  exact ⟨isInviscid_benchmarkPotentials10_zero _,
    theorem_1_prcc_closed_loop isAdmissibleRoad_benchmarkRoad10
      (isAdmissiblePotentials_benchmarkPotentials10 (by norm_num) le_rfl)
      one_pos hb hf₁ hf₁0 hf₁_pos hf₂ hf₂0 hf₂_pos hg hg_pos hg hg_pos⟩

/-- Concrete closed-loop front-wheel kinematic bicycle trajectory from `benchmarkInitialState10`
under the 10-vehicle viscous PRCC benchmark, exhibiting `δ_i(t) → 0`. -/
theorem benchmark10_prcc_kinematic_trajectory {σ : Fin 10 → ℝ} (hσ : ∀ i, 0 < σ i) :
    let P := benchmarkPotentials10 ((35 ^ 2 : ℝ)⁻¹ * (10 ^ 3 : ℝ)⁻¹)
      ((1 / 2 : ℝ) * (35 ^ 2 : ℝ)⁻¹)
    let f₁ := fun s : ℝ ↦ (35 ^ 2 : ℝ)⁻¹ * s; let f₂ := fun s : ℝ ↦ (2 / 5 : ℝ) * s
    let g := fun s : ℝ ↦ s
    ∃ w : ℝ → TrafficState 10, w 0 = benchmarkInitialState10 ∧
      IsKinematicBicycleTrajectoryOn benchmarkRoad10 σ w
        (fun t i ↦ steeringAngle (σ i) (speed (w t) i)
          (prccSteer benchmarkRoad10 P 1 1 f₁ f₂ g g (w t) i))
        (fun t ↦ prccAccel benchmarkRoad10 P f₁ g (w t)) (Ici 0) ∧
      ∀ i, Tendsto (fun t ↦ speed (w t) i) atTop (𝓝 30) ∧
        Tendsto (fun t ↦ heading (w t) i) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ steeringAngle (σ i) (speed (w t) i)
          (prccSteer benchmarkRoad10 P 1 1 f₁ f₂ g g (w t) i)) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ prccAccel benchmarkRoad10 P f₁ g (w t) i) atTop (𝓝 0) := by
  dsimp only; obtain ⟨-, _, _, -, -, -, hsol, -⟩ := benchmark10_prcc_viscous
  obtain ⟨w, hw0, htraj, -, hlim⟩ :=
    hsol benchmarkInitialState10 benchmarkInitialState10_mem_roadDomain
  refine ⟨w, hw0, (isKinematicBicycleTrajectoryOn_steeringAngle_iff hσ w _ _ (Ici 0)).mpr htraj,
    fun i ↦ ?_⟩
  obtain ⟨hv, hθ, -, hu, hF⟩ := hlim i
  have hv30 : Tendsto (fun t ↦ speed (w t) i) atTop (𝓝 30) := by
    simpa [benchmarkRoad10_def] using hv
  exact ⟨hv30, hθ, tendsto_steeringAngle_zero (σ i) (by norm_num) hv30 hu, hF⟩

/-- Closed-loop global existence, uniqueness, velocity and control regulation, and uniform CLF
control envelopes on the concrete 10-vehicle viscous NCC benchmark (`q₁ = 10⁻³`, `q₂ = 1 / 2`,
`μ₁ = 2 / 5`, `μ₂ = 35⁻¹`, `ε = 1 / 5`, `A = 1`, `b = 1`). -/
theorem benchmark10_ncc_viscous :
    let P := benchmarkPotentials10 (10 ^ 3 : ℝ)⁻¹ (1 / 2)
    let r := sec35Ramp (1 / 5); let g := fun s : ℝ ↦ s
    ¬ IsInviscid benchmarkRoad10 P ∧
      ∃ Q₃ Q₄ : ℝ → ℝ, Monotone Q₃ ∧ Monotone Q₄ ∧ (∀ s ≥ 0, 0 ≤ Q₃ s ∧ 0 ≤ Q₄ s) ∧
        (∀ w₀ ∈ roadDomain benchmarkRoad10, ∃ w : ℝ → TrafficState 10, w 0 = w₀ ∧
          IsBicycleTrajectoryOn benchmarkRoad10 w
            (fun t ↦ nccSteer benchmarkRoad10 P 1 1 (2 / 5) (35 : ℝ)⁻¹ r g g (w t))
            (fun t ↦ nccAccel benchmarkRoad10 P (35 : ℝ)⁻¹ r g (w t)) (Ici 0) ∧
          (∀ w' : ℝ → TrafficState 10, w' 0 = w₀ →
            IsBicycleTrajectoryWithinOn benchmarkRoad10 w'
              (fun t ↦ nccSteer benchmarkRoad10 P 1 1 (2 / 5) (35 : ℝ)⁻¹ r g g (w' t))
              (fun t ↦ nccAccel benchmarkRoad10 P (35 : ℝ)⁻¹ r g (w' t)) (Ici 0) →
              EqOn w' w (Ici 0)) ∧
          (∀ i, Tendsto (fun t ↦ speed (w t) i) atTop (𝓝 benchmarkRoad10.vStar) ∧
            Tendsto (fun t ↦ heading (w t) i) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ speed (w t) i * Real.sin (heading (w t) i)) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ nccSteer benchmarkRoad10 P 1 1 (2 / 5) (35 : ℝ)⁻¹ r g g (w t) i)
              atTop (𝓝 0) ∧
            Tendsto (fun t ↦ nccAccel benchmarkRoad10 P (35 : ℝ)⁻¹ r g (w t) i) atTop (𝓝 0))) ∧
        (∀ w : ℝ → TrafficState 10, IsBicycleTrajectoryWithinOn benchmarkRoad10 w
          (fun t ↦ nccSteer benchmarkRoad10 P 1 1 (2 / 5) (35 : ℝ)⁻¹ r g g (w t))
          (fun t ↦ nccAccel benchmarkRoad10 P (35 : ℝ)⁻¹ r g (w t)) (Ici 0) → ∀ t ≥ 0, ∀ i,
            |nccAccel benchmarkRoad10 P (35 : ℝ)⁻¹ r g (w t) i| ≤
              Q₃ (newtonianCLF benchmarkRoad10 P 1 1 (w 0)) ∧
            |nccSteer benchmarkRoad10 P 1 1 (2 / 5) (35 : ℝ)⁻¹ r g g (w t) i| ≤
              Q₄ (newtonianCLF benchmarkRoad10 P 1 1 (w 0))) := by
  dsimp only; obtain ⟨hg, hg_pos⟩ := id_coupling_admissible
  have hb : 1 - benchmarkRoad10.vStar / benchmarkRoad10.vMax < 1 := by
    simp only [benchmarkRoad10_def, vStar_sec35RoadGeometry, vMax_sec35RoadGeometry]; norm_num
  have hε : (0 : ℝ) < 1 / 5 := by norm_num
  exact ⟨not_isInviscid_benchmarkPotentials10 (by norm_num),
    theorem_2_ncc_closed_loop isAdmissibleRoad_benchmarkRoad10
      (isAdmissiblePotentials_benchmarkPotentials10 (by norm_num) (by norm_num))
      one_pos hb (by norm_num) (by norm_num) (contDiff_sec35Ramp hε) (max_le_sec35Ramp hε)
      hg hg_pos hg hg_pos⟩

/-- Closed-loop global existence, uniqueness, velocity and control regulation, and uniform CLF
control envelopes on the concrete 10-vehicle inviscid NCC benchmark (`q₁ = 10⁻³`, `q₂ = 0`,
`μ₁ = 2 / 5`, `μ₂ = 35⁻¹`, `ε = 1 / 5`, `A = 1`, `b = 1`). -/
theorem benchmark10_ncc_inviscid :
    let P := benchmarkPotentials10 (10 ^ 3 : ℝ)⁻¹ 0
    let r := sec35Ramp (1 / 5); let g := fun s : ℝ ↦ s
    IsInviscid benchmarkRoad10 P ∧
      ∃ Q₃ Q₄ : ℝ → ℝ, Monotone Q₃ ∧ Monotone Q₄ ∧ (∀ s ≥ 0, 0 ≤ Q₃ s ∧ 0 ≤ Q₄ s) ∧
        (∀ w₀ ∈ roadDomain benchmarkRoad10, ∃ w : ℝ → TrafficState 10, w 0 = w₀ ∧
          IsBicycleTrajectoryOn benchmarkRoad10 w
            (fun t ↦ nccSteer benchmarkRoad10 P 1 1 (2 / 5) (35 : ℝ)⁻¹ r g g (w t))
            (fun t ↦ nccAccel benchmarkRoad10 P (35 : ℝ)⁻¹ r g (w t)) (Ici 0) ∧
          (∀ w' : ℝ → TrafficState 10, w' 0 = w₀ →
            IsBicycleTrajectoryWithinOn benchmarkRoad10 w'
              (fun t ↦ nccSteer benchmarkRoad10 P 1 1 (2 / 5) (35 : ℝ)⁻¹ r g g (w' t))
              (fun t ↦ nccAccel benchmarkRoad10 P (35 : ℝ)⁻¹ r g (w' t)) (Ici 0) →
              EqOn w' w (Ici 0)) ∧
          (∀ i, Tendsto (fun t ↦ speed (w t) i) atTop (𝓝 benchmarkRoad10.vStar) ∧
            Tendsto (fun t ↦ heading (w t) i) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ speed (w t) i * Real.sin (heading (w t) i)) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ nccSteer benchmarkRoad10 P 1 1 (2 / 5) (35 : ℝ)⁻¹ r g g (w t) i)
              atTop (𝓝 0) ∧
            Tendsto (fun t ↦ nccAccel benchmarkRoad10 P (35 : ℝ)⁻¹ r g (w t) i) atTop (𝓝 0))) ∧
        (∀ w : ℝ → TrafficState 10, IsBicycleTrajectoryWithinOn benchmarkRoad10 w
          (fun t ↦ nccSteer benchmarkRoad10 P 1 1 (2 / 5) (35 : ℝ)⁻¹ r g g (w t))
          (fun t ↦ nccAccel benchmarkRoad10 P (35 : ℝ)⁻¹ r g (w t)) (Ici 0) → ∀ t ≥ 0, ∀ i,
            |nccAccel benchmarkRoad10 P (35 : ℝ)⁻¹ r g (w t) i| ≤
              Q₃ (newtonianCLF benchmarkRoad10 P 1 1 (w 0)) ∧
            |nccSteer benchmarkRoad10 P 1 1 (2 / 5) (35 : ℝ)⁻¹ r g g (w t) i| ≤
              Q₄ (newtonianCLF benchmarkRoad10 P 1 1 (w 0))) := by
  dsimp only; obtain ⟨hg, hg_pos⟩ := id_coupling_admissible
  have hb : 1 - benchmarkRoad10.vStar / benchmarkRoad10.vMax < 1 := by
    simp only [benchmarkRoad10_def, vStar_sec35RoadGeometry, vMax_sec35RoadGeometry]; norm_num
  have hε : (0 : ℝ) < 1 / 5 := by norm_num
  exact ⟨isInviscid_benchmarkPotentials10_zero _,
    theorem_2_ncc_closed_loop isAdmissibleRoad_benchmarkRoad10
      (isAdmissiblePotentials_benchmarkPotentials10 (by norm_num) le_rfl)
      one_pos hb (by norm_num) (by norm_num) (contDiff_sec35Ramp hε) (max_le_sec35Ramp hε)
      hg hg_pos hg hg_pos⟩

/-- Concrete closed-loop front-wheel kinematic bicycle trajectory from `benchmarkInitialState10`
under the 10-vehicle viscous NCC benchmark, exhibiting `δ_i(t) → 0`. -/
theorem benchmark10_ncc_kinematic_trajectory {σ : Fin 10 → ℝ} (hσ : ∀ i, 0 < σ i) :
    let P := benchmarkPotentials10 (10 ^ 3 : ℝ)⁻¹ (1 / 2)
    let r := sec35Ramp (1 / 5); let g := fun s : ℝ ↦ s
    ∃ w : ℝ → TrafficState 10, w 0 = benchmarkInitialState10 ∧
      IsKinematicBicycleTrajectoryOn benchmarkRoad10 σ w
        (fun t i ↦ steeringAngle (σ i) (speed (w t) i)
          (nccSteer benchmarkRoad10 P 1 1 (2 / 5) (35 : ℝ)⁻¹ r g g (w t) i))
        (fun t ↦ nccAccel benchmarkRoad10 P (35 : ℝ)⁻¹ r g (w t)) (Ici 0) ∧
      ∀ i, Tendsto (fun t ↦ speed (w t) i) atTop (𝓝 30) ∧
        Tendsto (fun t ↦ heading (w t) i) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ steeringAngle (σ i) (speed (w t) i)
          (nccSteer benchmarkRoad10 P 1 1 (2 / 5) (35 : ℝ)⁻¹ r g g (w t) i)) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ nccAccel benchmarkRoad10 P (35 : ℝ)⁻¹ r g (w t) i) atTop (𝓝 0) := by
  dsimp only; obtain ⟨-, _, _, -, -, -, hsol, -⟩ := benchmark10_ncc_viscous
  obtain ⟨w, hw0, htraj, -, hlim⟩ :=
    hsol benchmarkInitialState10 benchmarkInitialState10_mem_roadDomain
  refine ⟨w, hw0, (isKinematicBicycleTrajectoryOn_steeringAngle_iff hσ w _ _ (Ici 0)).mpr htraj,
    fun i ↦ ?_⟩
  obtain ⟨hv, hθ, -, hu, hF⟩ := hlim i
  have hv30 : Tendsto (fun t ↦ speed (w t) i) atTop (𝓝 30) := by
    simpa [benchmarkRoad10_def] using hv
  exact ⟨hv30, hθ, tendsto_steeringAngle_zero (σ i) (by norm_num) hv30 hu, hF⟩

end Benchmark10

end Papers.arxiv_2203_02788
