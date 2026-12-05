module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaskaran Grover, Changliu Liu, Katia
   Sycara, "The Before, During, and After of Multi-Robot Deadlock", arXiv:2206.01781 (v1),
   https://arxiv.org/abs/2206.01781. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01781.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Collinear Two-Robot Setup, Critical Distances, and Phases 1–2 Before Deadlock

Formalizes Section 4.1 (`\label{tworobotdeadlock}`) and Appendix A.1
(`\label{lemma1_appendix}`–`\label{lemma3_appendix}`) of Jaskaran Grover, Changliu Liu, and Katia
Sycara, *"The Before, During and After of Multi-Robot Deadlock"* (`arXiv:2206.01781v1`), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2206.01781».twoRobotInitConfig`, `Papers.«arxiv-2206.01781».twoRobotGoalConfig`,
  `Papers.«arxiv-2206.01781».twoRobotCritDist`, `Papers.«arxiv-2206.01781».twoRobotCritDistTime`,
  `Papers.«arxiv-2206.01781».kp_lt_div_four_of_gt_twoRobotCritDist`,
  `Papers.«arxiv-2206.01781».twoRobot_lemma1_robot1`,
  `Papers.«arxiv-2206.01781».twoRobot_lemma1_robot2`: setup, critical distances, and Lemma 1.
- `Papers.«arxiv-2206.01781».twoRobotPhase1Config`, `Papers.«arxiv-2206.01781».twoRobotPhase1Dist`,
  `Papers.«arxiv-2206.01781».twoRobotCrossingTime`,
  `Papers.«arxiv-2206.01781».twoRobotPhase1EndTime`,
  `Papers.«arxiv-2206.01781».isCBFQPOptimal_twoRobotPhase1`,
  `Papers.«arxiv-2206.01781».twoRobot_lemma2`,
  `Papers.«arxiv-2206.01781».strictAntiOn_norm_relPos_twoRobotPhase1`: Phase 1 dynamics,
  optimality, and Lemma 2.
- `Papers.«arxiv-2206.01781».twoRobotActivePerpVel`,
  `Papers.«arxiv-2206.01781».twoRobotActiveParVel`,
  `Papers.«arxiv-2206.01781».twoRobot_phase2_recursive_step`,
  `Papers.«arxiv-2206.01781».twoRobotPhase2Dist`,
  `Papers.«arxiv-2206.01781».twoRobotPhase2EndTime`,
  `Papers.«arxiv-2206.01781».twoRobotPhase2Config`,
  `Papers.«arxiv-2206.01781».twoRobot_lemma3`: concrete Phase 2 ODE flow and Lemma 3.

## Source correspondence

- Section 4.1: `\label{tworobotdeadlock}`, `\label{initial_positions_two_robots}`,
  `\label{goal_positions_two_robots}`, `\label{generaldcrit}`, `\label{lemma1}`, `\label{ass2}`,
  `\label{constraints_time1}`, `\label{time_def}`, `\label{robot12inactive}`, `\label{lemma2}`,
  `\label{time_crit_robot_1}`, `\label{time_def2}`, `\label{lemma3}`, `\label{time_crit_robot_2}`.
- Appendix A.1: `\label{lemma1_appendix}`, `\label{expressionforg12_two_robot}`, `\label{dcrit1}`,
  `\label{lemma2_appendix}`, `\label{dynamics2}`, `\label{postime}`, `\label{Doft1}`,
  `\label{distancetime}`, `\label{prescribedalongalpha1}`, `\label{prescribedalongalpha2}`,
  `\label{parabola}`, `\label{time_crit_1}`, `\label{lemma3_appendix}`, `\label{pos2inactive}`,
  `\label{robot1active}`, `\label{robot1phase2}`, `\label{robot1generalform}`, `\label{Doft}`,
  `\label{uperp}`, `\label{recursive}`.
-/

public section

open Filter Finset Real Set
open scoped NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2206_01781

/-! ## 1. Collinear Two-Robot Initial and Goal Positions
(`\label{initial_positions_two_robots}`, `\label{goal_positions_two_robots}`) -/

/-- Initial position $\boldsymbol{p}_1(0) = \boldsymbol{p}_0$ of robot 1. -/
def twoRobotInitPos1 (p₀ : Vec2) : Vec2 := p₀
theorem twoRobotInitPos1_def (p₀ : Vec2) : twoRobotInitPos1 p₀ = p₀ := by rfl
/-- Initial position $\boldsymbol{p}_2(0) = \boldsymbol{p}_0 + D_{\mathrm{init}}
\hat{\boldsymbol{e}}_\alpha$ of robot 2. -/
noncomputable def twoRobotInitPos2 (p₀ : Vec2) (Dinit α : ℝ) : Vec2 := p₀ + Dinit • unitDir α
theorem twoRobotInitPos2_def (p₀ : Vec2) (Dinit α : ℝ) :
    twoRobotInitPos2 p₀ Dinit α = p₀ + Dinit • unitDir α := by rfl
/-- Joint initial configuration $(\boldsymbol{p}_1(0), \boldsymbol{p}_2(0))$. -/
noncomputable def twoRobotInitConfig (p₀ : Vec2) (Dinit α : ℝ) : Fin 2 → Vec2 :=
  ![twoRobotInitPos1 p₀, twoRobotInitPos2 p₀ Dinit α]
theorem twoRobotInitConfig_def (p₀ : Vec2) (Dinit α : ℝ) :
    twoRobotInitConfig p₀ Dinit α = ![twoRobotInitPos1 p₀, twoRobotInitPos2 p₀ Dinit α] := by rfl
@[simp] theorem twoRobotInitConfig_zero (p₀ : Vec2) (Dinit α : ℝ) :
    twoRobotInitConfig p₀ Dinit α 0 = twoRobotInitPos1 p₀ := by rfl
@[simp] theorem twoRobotInitConfig_one (p₀ : Vec2) (Dinit α : ℝ) :
    twoRobotInitConfig p₀ Dinit α 1 = twoRobotInitPos2 p₀ Dinit α := by rfl
@[simp] theorem relPos_twoRobotInitPos2_twoRobotInitPos1 (p₀ : Vec2) (Dinit α : ℝ) :
    relPos (twoRobotInitPos2 p₀ Dinit α) (twoRobotInitPos1 p₀) = Dinit • unitDir α := by
  rw [relPos_def, twoRobotInitPos2_def, twoRobotInitPos1_def, add_sub_cancel_left]
@[simp] theorem relPos_twoRobotInitPos1_twoRobotInitPos2 (p₀ : Vec2) (Dinit α : ℝ) :
    relPos (twoRobotInitPos1 p₀) (twoRobotInitPos2 p₀ Dinit α) = -(Dinit • unitDir α) := by
  rw [relPos_swap, relPos_twoRobotInitPos2_twoRobotInitPos1]
theorem norm_relPos_twoRobotInitPos (p₀ : Vec2) {Dinit : ℝ} (hD : 0 ≤ Dinit) (α : ℝ) :
    ‖relPos (twoRobotInitPos2 p₀ Dinit α) (twoRobotInitPos1 p₀)‖ = Dinit := by
  rw [relPos_twoRobotInitPos2_twoRobotInitPos1, norm_smul_unitDir, abs_of_nonneg hD]
/-- Distinctness of collinear points along $\hat{\boldsymbol{e}}_\alpha$ when $s_1 \ne s_2$. -/
theorem collinear_pos_ne (p₀ : Vec2) {s₁ s₂ : ℝ} (hs : s₁ ≠ s₂) (α : ℝ) :
    p₀ + s₁ • unitDir α ≠ p₀ + s₂ • unitDir α := fun h ↦ by
  have hsub : (s₁ - s₂) • unitDir α = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel h
  exact (smul_eq_zero.mp hsub).elim (sub_ne_zero.mpr hs) (unitDir_ne_zero α)
theorem twoRobotInitPos1_ne_twoRobotInitPos2 (p₀ : Vec2) {Dinit : ℝ} (hD : Dinit ≠ 0) (α : ℝ) :
    twoRobotInitPos1 p₀ ≠ twoRobotInitPos2 p₀ Dinit α := by
  simpa [twoRobotInitPos1_def, twoRobotInitPos2_def] using collinear_pos_ne p₀ hD.symm α

/-- Goal position $\boldsymbol{p}_{d_1} = \boldsymbol{p}_1(0) + D_{G_1}\hat{\boldsymbol{e}}_\alpha$
of robot 1. -/
noncomputable def twoRobotGoal1 (p₀ : Vec2) (DG₁ α : ℝ) : Vec2 :=
  twoRobotInitPos1 p₀ + DG₁ • unitDir α
theorem twoRobotGoal1_def (p₀ : Vec2) (DG₁ α : ℝ) :
    twoRobotGoal1 p₀ DG₁ α = twoRobotInitPos1 p₀ + DG₁ • unitDir α := by rfl

/-- Goal position $\boldsymbol{p}_{d_2} = \boldsymbol{p}_2(0) - D_{G_2}\hat{\boldsymbol{e}}_\alpha$
of robot 2. -/
noncomputable def twoRobotGoal2 (p₀ : Vec2) (Dinit DG₂ α : ℝ) : Vec2 :=
  twoRobotInitPos2 p₀ Dinit α - DG₂ • unitDir α
theorem twoRobotGoal2_def (p₀ : Vec2) (Dinit DG₂ α : ℝ) :
    twoRobotGoal2 p₀ Dinit DG₂ α = twoRobotInitPos2 p₀ Dinit α - DG₂ • unitDir α := by rfl

/-- Joint goal configuration $(\boldsymbol{p}_{d_1}, \boldsymbol{p}_{d_2})$. -/
noncomputable def twoRobotGoalConfig (p₀ : Vec2) (Dinit DG₁ DG₂ α : ℝ) : Fin 2 → Vec2 :=
  ![twoRobotGoal1 p₀ DG₁ α, twoRobotGoal2 p₀ Dinit DG₂ α]
theorem twoRobotGoalConfig_def (p₀ : Vec2) (Dinit DG₁ DG₂ α : ℝ) :
    twoRobotGoalConfig p₀ Dinit DG₁ DG₂ α =
      ![twoRobotGoal1 p₀ DG₁ α, twoRobotGoal2 p₀ Dinit DG₂ α] := by rfl
@[simp] theorem twoRobotGoalConfig_zero (p₀ : Vec2) (Dinit DG₁ DG₂ α : ℝ) :
    twoRobotGoalConfig p₀ Dinit DG₁ DG₂ α 0 = twoRobotGoal1 p₀ DG₁ α := by rfl
@[simp] theorem twoRobotGoalConfig_one (p₀ : Vec2) (Dinit DG₁ DG₂ α : ℝ) :
    twoRobotGoalConfig p₀ Dinit DG₁ DG₂ α 1 = twoRobotGoal2 p₀ Dinit DG₂ α := by rfl

/-- Relative goal identity $\Delta\boldsymbol{p}_{d_{21}} =
-(D_{G_1} + D_{G_2} - D_{\mathrm{init}})\hat{\boldsymbol{e}}_\alpha$. -/
theorem relPos_twoRobotGoal2_twoRobotGoal1 (p₀ : Vec2) (Dinit DG₁ DG₂ α : ℝ) :
    relPos (twoRobotGoal2 p₀ Dinit DG₂ α) (twoRobotGoal1 p₀ DG₁ α) =
      -(DG₁ + DG₂ - Dinit) • unitDir α := by
  rw [relPos_def, twoRobotGoal2_def, twoRobotGoal1_def, twoRobotInitPos2_def, twoRobotInitPos1_def]
  apply Vec2.ext <;> simp <;> ring

/-! ## 2. Critical Distances, Quadratic Flag, and Initial Inactivity
(`\label{generaldcrit}`, `\label{dcrit1}`, `\label{lemma1}`, `\label{lemma1_appendix}`) -/

/-- Critical distance $\beta^i_+ = \frac{2D_{G_i}k_{p_i}}{\gamma} +
\sqrt{(2D_{G_i}k_{p_i}/\gamma)^2 + D_s^2}$. -/
noncomputable def twoRobotCritDist (γ Ds DGi kpi : ℝ) : ℝ :=
  2 * DGi * kpi / γ + Real.sqrt ((2 * DGi * kpi / γ) ^ 2 + Ds ^ 2)
theorem twoRobotCritDist_def (γ Ds DGi kpi : ℝ) :
    twoRobotCritDist γ Ds DGi kpi =
      2 * DGi * kpi / γ + Real.sqrt ((2 * DGi * kpi / γ) ^ 2 + Ds ^ 2) := by rfl

/-- Negative root $\beta^i_- = \frac{2D_{G_i}k_{p_i}}{\gamma} -
\sqrt{(2D_{G_i}k_{p_i}/\gamma)^2 + D_s^2}$. -/
noncomputable def twoRobotCritDistMinus (γ Ds DGi kpi : ℝ) : ℝ :=
  2 * DGi * kpi / γ - Real.sqrt ((2 * DGi * kpi / γ) ^ 2 + Ds ^ 2)
theorem twoRobotCritDistMinus_def (γ Ds DGi kpi : ℝ) :
    twoRobotCritDistMinus γ Ds DGi kpi =
      2 * DGi * kpi / γ - Real.sqrt ((2 * DGi * kpi / γ) ^ 2 + Ds ^ 2) := by rfl

/-- Time-varying critical distance $\beta^i_+(t)$ with $D_{G_i} \mapsto D_{G_i}e^{-k_{p_i}t}$. -/
noncomputable def twoRobotCritDistTime (γ Ds DGi kpi t : ℝ) : ℝ :=
  twoRobotCritDist γ Ds (DGi * Real.exp (-kpi * t)) kpi
theorem twoRobotCritDistTime_def (γ Ds DGi kpi t : ℝ) :
    twoRobotCritDistTime γ Ds DGi kpi t =
      twoRobotCritDist γ Ds (DGi * Real.exp (-kpi * t)) kpi := by rfl
theorem twoRobotCritDistTime_eq (γ Ds DGi kpi t : ℝ) :
    twoRobotCritDistTime γ Ds DGi kpi t =
      2 * DGi * kpi * Real.exp (-kpi * t) / γ +
        Real.sqrt ((2 * DGi * kpi * Real.exp (-kpi * t) / γ) ^ 2 + Ds ^ 2) := by
  rw [twoRobotCritDistTime_def, twoRobotCritDist_def]; ring_nf
@[simp] theorem twoRobotCritDistTime_zero (γ Ds DGi kpi : ℝ) :
    twoRobotCritDistTime γ Ds DGi kpi 0 = twoRobotCritDist γ Ds DGi kpi := by
  simp [twoRobotCritDistTime_def]

/-- Quadratic feasibility polynomial $g_{ij}(D) = -\frac{\gamma}{4}D^2 + D_{G_i}k_{p_i}D +
\frac{\gamma}{4}D_s^2$. -/
noncomputable def twoRobotQuadraticFlag (γ Ds DGi kpi D : ℝ) : ℝ :=
  -(γ / 4) * D ^ 2 + DGi * kpi * D + (γ / 4) * Ds ^ 2
theorem twoRobotQuadraticFlag_def (γ Ds DGi kpi D : ℝ) :
    twoRobotQuadraticFlag γ Ds DGi kpi D =
      -(γ / 4) * D ^ 2 + DGi * kpi * D + (γ / 4) * Ds ^ 2 := by rfl

/-- Collinear nominal feasibility flag formula for robot 1. -/
theorem feasibilityFlag_collinear_robot1 (γ Ds : ℝ) (p₀ : Vec2) (DG₁ kp₁ α s₁ s₂ : ℝ) :
    feasibilityFlag γ Ds (p₀ + s₁ • unitDir α) (p₀ + s₂ • unitDir α)
        (nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (p₀ + s₁ • unitDir α)) =
      twoRobotQuadraticFlag γ Ds (DG₁ - s₁) kp₁ (s₂ - s₁) := by
  have hcbf : cbfConstraintVec (p₀ + s₁ • unitDir α) (p₀ + s₂ • unitDir α) =
      (s₂ - s₁) • unitDir α := by
    rw [cbfConstraintVec_eq_sub]; apply Vec2.ext <;> simp <;> ring
  have hu : nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (p₀ + s₁ • unitDir α) =
      (kp₁ * (DG₁ - s₁)) • unitDir α := by
    rw [nominalControl_def, twoRobotGoal1_def, twoRobotInitPos1_def]
    apply Vec2.ext <;> simp <;> ring
  have hrel : relPos (p₀ + s₁ • unitDir α) (p₀ + s₂ • unitDir α) = (s₁ - s₂) • unitDir α := by
    rw [relPos_def]; apply Vec2.ext <;> simp <;> ring
  rw [feasibilityFlag_def, hcbf, hu, cbfConstraintBound_def, safetyIndex_def, hrel,
    norm_smul_unitDir, sq_abs, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    inner_unitDir_self, twoRobotQuadraticFlag_def]; ring

/-- Collinear nominal feasibility flag formula for robot 2. -/
theorem feasibilityFlag_collinear_robot2 (γ Ds : ℝ) (p₀ : Vec2) (Dinit DG₂ kp₂ α s₁ s₂ : ℝ) :
    feasibilityFlag γ Ds (p₀ + s₂ • unitDir α) (p₀ + s₁ • unitDir α)
        (nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (p₀ + s₂ • unitDir α)) =
      twoRobotQuadraticFlag γ Ds (DG₂ - Dinit + s₂) kp₂ (s₂ - s₁) := by
  have hcbf : cbfConstraintVec (p₀ + s₂ • unitDir α) (p₀ + s₁ • unitDir α) =
      -(s₂ - s₁) • unitDir α := by
    rw [cbfConstraintVec_eq_sub]; apply Vec2.ext <;> simp <;> ring
  have hu : nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (p₀ + s₂ • unitDir α) =
      (kp₂ * (Dinit - DG₂ - s₂)) • unitDir α := by
    rw [nominalControl_def, twoRobotGoal2_def, twoRobotInitPos2_def]
    apply Vec2.ext <;> simp <;> ring
  have hrel : relPos (p₀ + s₂ • unitDir α) (p₀ + s₁ • unitDir α) = (s₂ - s₁) • unitDir α := by
    rw [relPos_def]; apply Vec2.ext <;> simp <;> ring
  rw [feasibilityFlag_def, hcbf, hu, cbfConstraintBound_def, safetyIndex_def, hrel,
    norm_smul_unitDir, sq_abs, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    inner_unitDir_self, twoRobotQuadraticFlag_def]; ring

/-- Initial feasibility flag identity for robot 1. -/
theorem feasibilityFlag_twoRobotInit1 (γ Ds : ℝ) (p₀ : Vec2) (Dinit DG₁ kp₁ α : ℝ) :
    feasibilityFlag γ Ds (twoRobotInitPos1 p₀) (twoRobotInitPos2 p₀ Dinit α)
        (nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (twoRobotInitPos1 p₀)) =
      twoRobotQuadraticFlag γ Ds DG₁ kp₁ Dinit := by
  simpa [twoRobotInitPos1_def, twoRobotInitPos2_def] using
    feasibilityFlag_collinear_robot1 γ Ds p₀ DG₁ kp₁ α 0 Dinit

/-- Initial feasibility flag identity for robot 2. -/
theorem feasibilityFlag_twoRobotInit2 (γ Ds : ℝ) (p₀ : Vec2) (Dinit DG₂ kp₂ α : ℝ) :
    feasibilityFlag γ Ds (twoRobotInitPos2 p₀ Dinit α) (twoRobotInitPos1 p₀)
        (nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (twoRobotInitPos2 p₀ Dinit α)) =
      twoRobotQuadraticFlag γ Ds DG₂ kp₂ Dinit := by
  simpa [twoRobotInitPos1_def, twoRobotInitPos2_def] using
    feasibilityFlag_collinear_robot2 γ Ds p₀ Dinit DG₂ kp₂ α 0 Dinit

/-- Factorization of $g_{ij}(D)$ in terms of its roots $\beta^i_-$ and $\beta^i_+$. -/
theorem twoRobotQuadraticFlag_eq_neg_mul_sub_roots {γ : ℝ} (hγ : γ ≠ 0) (Ds DGi kpi D : ℝ) :
    twoRobotQuadraticFlag γ Ds DGi kpi D =
      -(γ / 4) * (D - twoRobotCritDistMinus γ Ds DGi kpi) *
        (D - twoRobotCritDist γ Ds DGi kpi) := by
  rw [twoRobotQuadraticFlag_def, twoRobotCritDistMinus_def, twoRobotCritDist_def]
  set c := 2 * DGi * kpi / γ; set r := Real.sqrt (c ^ 2 + Ds ^ 2)
  have hsq : r ^ 2 = c ^ 2 + Ds ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : -(γ / 4) * (D - (c - r)) * (D - (c + r)) =
      -(γ / 4) * (D ^ 2 - 2 * c * D + (c ^ 2 - r ^ 2)) := by ring
  rw [h1, hsq]; dsimp [c]; field_simp [hγ]; ring

@[simp] theorem twoRobotQuadraticFlag_twoRobotCritDist {γ : ℝ} (hγ : γ ≠ 0) (Ds DGi kpi : ℝ) :
    twoRobotQuadraticFlag γ Ds DGi kpi (twoRobotCritDist γ Ds DGi kpi) = 0 := by
  rw [twoRobotQuadraticFlag_eq_neg_mul_sub_roots hγ, sub_self, mul_zero]
@[simp] theorem twoRobotQuadraticFlag_twoRobotCritDistMinus {γ : ℝ} (hγ : γ ≠ 0) (Ds DGi kpi : ℝ) :
    twoRobotQuadraticFlag γ Ds DGi kpi (twoRobotCritDistMinus γ Ds DGi kpi) = 0 := by
  rw [twoRobotQuadraticFlag_eq_neg_mul_sub_roots hγ, sub_self, mul_zero, zero_mul]

theorem twoRobotQuadraticFlag_eq_zero_iff {γ : ℝ} (hγ : γ ≠ 0) (Ds DGi kpi D : ℝ) :
    twoRobotQuadraticFlag γ Ds DGi kpi D = 0 ↔
      D = twoRobotCritDistMinus γ Ds DGi kpi ∨ D = twoRobotCritDist γ Ds DGi kpi := by
  have hγ4 : -(γ / 4) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hγ (by norm_num))
  rw [twoRobotQuadraticFlag_eq_neg_mul_sub_roots hγ, mul_assoc, mul_eq_zero,
    or_iff_right hγ4, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem twoRobotCritDistMinus_lt_zero {γ Ds : ℝ} (hDs : 0 < Ds) (DGi kpi : ℝ) :
    twoRobotCritDistMinus γ Ds DGi kpi < 0 := by
  rw [twoRobotCritDistMinus_def, sub_lt_zero]; set c := 2 * DGi * kpi / γ
  exact (le_abs_self c).trans_lt ((Real.sqrt_sq_eq_abs c).symm.trans_lt
    (Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith [sq_pos_of_pos hDs])))

theorem twoRobotCritDist_pos {γ Ds : ℝ} (hDs : 0 < Ds) (DGi kpi : ℝ) :
    0 < twoRobotCritDist γ Ds DGi kpi := by
  rw [twoRobotCritDist_def]; set c := 2 * DGi * kpi / γ
  have h2 : |c| < Real.sqrt (c ^ 2 + Ds ^ 2) := (Real.sqrt_sq_eq_abs c).symm.trans_lt
    (Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith [sq_pos_of_pos hDs]))
  linarith [neg_le_abs c]
theorem le_twoRobotCritDist {γ Ds DGi kpi : ℝ} (hγ : 0 < γ) (hDs : 0 ≤ Ds)
    (hDG : 0 ≤ DGi) (hkp : 0 ≤ kpi) : Ds ≤ twoRobotCritDist γ Ds DGi kpi := by
  rw [twoRobotCritDist_def]; have h1 : 0 ≤ 2 * DGi * kpi / γ := by positivity
  linarith [(Real.sqrt_sq hDs).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg (2 * DGi * kpi / γ))))]
theorem lt_twoRobotCritDist {γ Ds DGi kpi : ℝ} (hγ : 0 < γ) (hDs : 0 ≤ Ds)
    (hDG : 0 < DGi) (hkp : 0 < kpi) : Ds < twoRobotCritDist γ Ds DGi kpi := by
  rw [twoRobotCritDist_def]; have h1 : 0 < 2 * DGi * kpi / γ := by positivity
  linarith [(Real.sqrt_sq hDs).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg (2 * DGi * kpi / γ))))]
theorem twoRobotCritDistTime_gt_Ds {γ Ds DGi kpi : ℝ} (hγ : 0 < γ) (hDs : 0 ≤ Ds)
    (hDG : 0 < DGi) (hkp : 0 < kpi) (t : ℝ) : Ds < twoRobotCritDistTime γ Ds DGi kpi t :=
  lt_twoRobotCritDist hγ hDs (mul_pos hDG (Real.exp_pos _)) hkp

/-- Strict lower bound $\frac{4 D_{G_i} k_{p_i}}{\gamma} < \beta^i_+$ when $\gamma, D_s > 0$ and
$D_{G_i}, k_{p_i} \ge 0$. -/
theorem four_mul_div_lt_twoRobotCritDist {γ Ds DGi kpi : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds)
    (hDG : 0 ≤ DGi) (hkp : 0 ≤ kpi) : 4 * DGi * kpi / γ < twoRobotCritDist γ Ds DGi kpi := by
  rw [twoRobotCritDist_def]; set c := 2 * DGi * kpi / γ; have hc : 0 ≤ c := by positivity
  have hlt : c < Real.sqrt (c ^ 2 + Ds ^ 2) := (Real.sqrt_sq hc).symm.trans_lt
    (Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith [sq_pos_of_pos hDs]))
  have htwice : 4 * DGi * kpi / γ = 2 * c := by dsimp [c]; ring
  linarith

/-- Whenever $D_{\mathrm{init}} > \beta^i_+$ and $D_{G_i} \ge D_{\mathrm{init}}$ ($\gamma, D_s,
k_{p_i} > 0$), the proportional gain satisfies $k_{p_i} < \gamma / 4$. -/
theorem kp_lt_div_four_of_gt_twoRobotCritDist {γ Ds Dinit DGi kpi : ℝ}
    (hγ : 0 < γ) (hDs : 0 < Ds) (hkp : 0 < kpi) (hDG : Dinit ≤ DGi)
    (hDinit : twoRobotCritDist γ Ds DGi kpi < Dinit) : kpi < γ / 4 := by
  have hDinit_pos : 0 < Dinit := lt_trans (twoRobotCritDist_pos hDs DGi kpi) hDinit
  have hmul : 4 * DGi * kpi < Dinit * γ := (div_lt_iff₀ hγ).mp
    (lt_trans (four_mul_div_lt_twoRobotCritDist hγ hDs (hDinit_pos.le.trans hDG) hkp.le) hDinit)
  linarith [lt_of_mul_lt_mul_left (a := Dinit) (by nlinarith : Dinit * (4 * kpi) < Dinit * γ)
    hDinit_pos.le]

theorem twoRobotQuadraticFlag_lt_zero_of_gt_critDist {γ Ds DGi kpi D : ℝ} (hγ : 0 < γ)
    (hDs : 0 < Ds) (hD : twoRobotCritDist γ Ds DGi kpi < D) :
    twoRobotQuadraticFlag γ Ds DGi kpi D < 0 := by
  rw [twoRobotQuadraticFlag_eq_neg_mul_sub_roots hγ.ne']
  have hminus : twoRobotCritDistMinus γ Ds DGi kpi < twoRobotCritDist γ Ds DGi kpi := by
    rw [twoRobotCritDistMinus_def, twoRobotCritDist_def]
    linarith [Real.sqrt_pos.mpr (by positivity : 0 < (2 * DGi * kpi / γ) ^ 2 + Ds ^ 2)]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr (hminus.trans hD))) (sub_pos.mpr hD)

theorem twoRobotQuadraticFlag_pos_of_nonneg_of_lt_critDist {γ Ds DGi kpi D : ℝ} (hγ : 0 < γ)
    (hDs : 0 < Ds) (hD0 : 0 ≤ D) (hD : D < twoRobotCritDist γ Ds DGi kpi) :
    0 < twoRobotQuadraticFlag γ Ds DGi kpi D := by
  rw [twoRobotQuadraticFlag_eq_neg_mul_sub_roots hγ.ne']
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith)
    (sub_pos.mpr (lt_of_lt_of_le (twoRobotCritDistMinus_lt_zero hDs DGi kpi) hD0))) (sub_neg.mpr hD)

theorem twoRobotQuadraticFlag_nonneg_of_nonneg_of_le_critDist {γ Ds DGi kpi D : ℝ} (hγ : 0 < γ)
    (hDs : 0 < Ds) (hD0 : 0 ≤ D) (hD : D ≤ twoRobotCritDist γ Ds DGi kpi) :
    0 ≤ twoRobotQuadraticFlag γ Ds DGi kpi D := by
  rcases lt_or_eq_of_le hD with hlt | rfl <;>
    [exact (twoRobotQuadraticFlag_pos_of_nonneg_of_lt_critDist hγ hDs hD0 hlt).le;
      rw [twoRobotQuadraticFlag_twoRobotCritDist hγ.ne']]

/-- Initial inactivity and CBF-QP optimality for robot 1 when $D_{\mathrm{init}} > \beta^1_+$. -/
theorem twoRobot_lemma1_robot1 {γ Ds Dinit DG₁ kp₁ α : ℝ} (p₀ : Vec2)
    (hγ : 0 < γ) (hDs : 0 < Ds) (hDinit : twoRobotCritDist γ Ds DG₁ kp₁ < Dinit) :
    let p := twoRobotInitConfig p₀ Dinit α
    let uHat₁ := nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (p 0)
    feasibilityFlag γ Ds (p 0) (p 1) uHat₁ < 0 ∧
      singleConstraintControl γ Ds (p 0) (p 1) uHat₁ = uHat₁ ∧
      IsCBFQPOptimal γ Ds p 0 uHat₁ uHat₁ ∧ 1 ∈ inactiveConstraintSet γ Ds p 0 uHat₁ := by
  dsimp only; rw [twoRobotInitConfig_zero, twoRobotInitConfig_one]
  have hflag : feasibilityFlag γ Ds (twoRobotInitPos1 p₀) (twoRobotInitPos2 p₀ Dinit α)
      (nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (twoRobotInitPos1 p₀)) < 0 :=
    feasibilityFlag_twoRobotInit1 γ Ds p₀ Dinit DG₁ kp₁ α ▸
      twoRobotQuadraticFlag_lt_zero_of_gt_critDist hγ hDs hDinit
  have hDpos : 0 < Dinit := lt_trans (twoRobotCritDist_pos hDs DG₁ kp₁) hDinit
  have hdist : twoRobotInitConfig p₀ Dinit α 0 ≠ twoRobotInitConfig p₀ Dinit α 1 :=
    twoRobotInitPos1_ne_twoRobotInitPos2 p₀ hDpos.ne' α
  have hctrl := singleConstraintControl_of_neg hflag
  have hopt := isCBFQPOptimal_two_singleConstraint (γ := γ) (Ds := Ds) (by decide : (1 : Fin 2) ≠ 0)
    hdist (nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (twoRobotInitPos1 p₀))
  rw [twoRobotInitConfig_zero, twoRobotInitConfig_one, hctrl] at hopt
  refine ⟨hflag, hctrl, hopt, ?_⟩
  rw [mem_inactiveConstraintSet_iff, twoRobotInitConfig_zero, twoRobotInitConfig_one]
  exact ⟨by decide, (feasibilityFlag_lt_zero_iff _ _ _ _ _).mp hflag⟩

/-- Initial inactivity and CBF-QP optimality for robot 2 when $D_{\mathrm{init}} > \beta^2_+$. -/
theorem twoRobot_lemma1_robot2 {γ Ds Dinit DG₂ kp₂ α : ℝ} (p₀ : Vec2)
    (hγ : 0 < γ) (hDs : 0 < Ds) (hDinit : twoRobotCritDist γ Ds DG₂ kp₂ < Dinit) :
    let p := twoRobotInitConfig p₀ Dinit α
    let uHat₂ := nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (p 1)
    feasibilityFlag γ Ds (p 1) (p 0) uHat₂ < 0 ∧
      singleConstraintControl γ Ds (p 1) (p 0) uHat₂ = uHat₂ ∧
      IsCBFQPOptimal γ Ds p 1 uHat₂ uHat₂ ∧ 0 ∈ inactiveConstraintSet γ Ds p 1 uHat₂ := by
  dsimp only; rw [twoRobotInitConfig_zero, twoRobotInitConfig_one]
  have hflag : feasibilityFlag γ Ds (twoRobotInitPos2 p₀ Dinit α) (twoRobotInitPos1 p₀)
      (nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (twoRobotInitPos2 p₀ Dinit α)) < 0 :=
    feasibilityFlag_twoRobotInit2 γ Ds p₀ Dinit DG₂ kp₂ α ▸
      twoRobotQuadraticFlag_lt_zero_of_gt_critDist hγ hDs hDinit
  have hDpos : 0 < Dinit := lt_trans (twoRobotCritDist_pos hDs DG₂ kp₂) hDinit
  have hdist : twoRobotInitConfig p₀ Dinit α 1 ≠ twoRobotInitConfig p₀ Dinit α 0 :=
    (twoRobotInitPos1_ne_twoRobotInitPos2 p₀ hDpos.ne' α).symm
  have hctrl := singleConstraintControl_of_neg hflag
  have hopt := isCBFQPOptimal_two_singleConstraint (γ := γ) (Ds := Ds) (by decide : (0 : Fin 2) ≠ 1)
    hdist (nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (twoRobotInitPos2 p₀ Dinit α))
  rw [twoRobotInitConfig_zero, twoRobotInitConfig_one, hctrl] at hopt
  refine ⟨hflag, hctrl, hopt, ?_⟩
  rw [mem_inactiveConstraintSet_iff, twoRobotInitConfig_zero, twoRobotInitConfig_one]
  exact ⟨by decide, (feasibilityFlag_lt_zero_iff _ _ _ _ _).mp hflag⟩

/-! ## 3. Phase 1 Closed-Form Dynamics, Monotonicity, and Crossing Time
(`\label{lemma2}`, `\label{lemma2_appendix}`, `\label{time_def}`) -/

/-- Phase 1 position trajectory $\boldsymbol{p}_1(t) = \boldsymbol{p}_{d_1} -
D_{G_1}e^{-k_{p_1}t}\hat{\boldsymbol{e}}_\alpha$ of robot 1. -/
noncomputable def twoRobotPhase1Pos1 (p₀ : Vec2) (DG₁ kp₁ α t : ℝ) : Vec2 :=
  twoRobotGoal1 p₀ DG₁ α - (DG₁ * Real.exp (-kp₁ * t)) • unitDir α
theorem twoRobotPhase1Pos1_def (p₀ : Vec2) (DG₁ kp₁ α t : ℝ) :
    twoRobotPhase1Pos1 p₀ DG₁ kp₁ α t =
      twoRobotGoal1 p₀ DG₁ α - (DG₁ * Real.exp (-kp₁ * t)) • unitDir α := by rfl
@[simp] theorem twoRobotPhase1Pos1_zero (p₀ : Vec2) (DG₁ kp₁ α : ℝ) :
    twoRobotPhase1Pos1 p₀ DG₁ kp₁ α 0 = twoRobotInitPos1 p₀ := by
  simp [twoRobotPhase1Pos1_def, twoRobotGoal1_def]
theorem twoRobotPhase1Pos1_eq_add_smul (p₀ : Vec2) (DG₁ kp₁ α t : ℝ) :
    twoRobotPhase1Pos1 p₀ DG₁ kp₁ α t = p₀ + (DG₁ * (1 - Real.exp (-kp₁ * t))) • unitDir α := by
  rw [twoRobotPhase1Pos1_def, twoRobotGoal1_def, twoRobotInitPos1_def]
  apply Vec2.ext <;> simp <;> ring

/-- Phase 1 position trajectory $\boldsymbol{p}_2(t) = \boldsymbol{p}_{d_2} +
D_{G_2}e^{-k_{p_2}t}\hat{\boldsymbol{e}}_\alpha$ of robot 2. -/
noncomputable def twoRobotPhase1Pos2 (p₀ : Vec2) (Dinit DG₂ kp₂ α t : ℝ) : Vec2 :=
  twoRobotGoal2 p₀ Dinit DG₂ α + (DG₂ * Real.exp (-kp₂ * t)) • unitDir α
theorem twoRobotPhase1Pos2_def (p₀ : Vec2) (Dinit DG₂ kp₂ α t : ℝ) :
    twoRobotPhase1Pos2 p₀ Dinit DG₂ kp₂ α t =
      twoRobotGoal2 p₀ Dinit DG₂ α + (DG₂ * Real.exp (-kp₂ * t)) • unitDir α := by rfl
@[simp] theorem twoRobotPhase1Pos2_zero (p₀ : Vec2) (Dinit DG₂ kp₂ α : ℝ) :
    twoRobotPhase1Pos2 p₀ Dinit DG₂ kp₂ α 0 = twoRobotInitPos2 p₀ Dinit α := by
  simp [twoRobotPhase1Pos2_def, twoRobotGoal2_def]
theorem twoRobotPhase1Pos2_eq_add_smul (p₀ : Vec2) (Dinit DG₂ kp₂ α t : ℝ) :
    twoRobotPhase1Pos2 p₀ Dinit DG₂ kp₂ α t =
      p₀ + (Dinit - DG₂ * (1 - Real.exp (-kp₂ * t))) • unitDir α := by
  rw [twoRobotPhase1Pos2_def, twoRobotGoal2_def, twoRobotInitPos2_def]
  apply Vec2.ext <;> simp <;> ring

/-- Joint Phase 1 configuration $(\boldsymbol{p}_1(t), \boldsymbol{p}_2(t))$. -/
noncomputable def twoRobotPhase1Config (p₀ : Vec2) (Dinit DG₁ DG₂ kp₁ kp₂ α t : ℝ) : Fin 2 → Vec2 :=
  ![twoRobotPhase1Pos1 p₀ DG₁ kp₁ α t, twoRobotPhase1Pos2 p₀ Dinit DG₂ kp₂ α t]
theorem twoRobotPhase1Config_def (p₀ : Vec2) (Dinit DG₁ DG₂ kp₁ kp₂ α t : ℝ) :
    twoRobotPhase1Config p₀ Dinit DG₁ DG₂ kp₁ kp₂ α t =
      ![twoRobotPhase1Pos1 p₀ DG₁ kp₁ α t, twoRobotPhase1Pos2 p₀ Dinit DG₂ kp₂ α t] := by rfl
@[simp] theorem twoRobotPhase1Config_zero_idx (p₀ : Vec2) (Dinit DG₁ DG₂ kp₁ kp₂ α t : ℝ) :
    twoRobotPhase1Config p₀ Dinit DG₁ DG₂ kp₁ kp₂ α t 0 = twoRobotPhase1Pos1 p₀ DG₁ kp₁ α t := by
  rfl
@[simp] theorem twoRobotPhase1Config_one_idx (p₀ : Vec2) (Dinit DG₁ DG₂ kp₁ kp₂ α t : ℝ) :
    twoRobotPhase1Config p₀ Dinit DG₁ DG₂ kp₁ kp₂ α t 1 =
      twoRobotPhase1Pos2 p₀ Dinit DG₂ kp₂ α t := by rfl
@[simp] theorem twoRobotPhase1Config_at_zero (p₀ : Vec2) (Dinit DG₁ DG₂ kp₁ kp₂ α : ℝ) :
    twoRobotPhase1Config p₀ Dinit DG₁ DG₂ kp₁ kp₂ α 0 = twoRobotInitConfig p₀ Dinit α := by
  funext i; fin_cases i <;> simp

theorem nominalControl_twoRobotPhase1Pos1 (p₀ : Vec2) (DG₁ kp₁ α t : ℝ) :
    nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (twoRobotPhase1Pos1 p₀ DG₁ kp₁ α t) =
      (kp₁ * DG₁ * Real.exp (-kp₁ * t)) • unitDir α := by
  rw [nominalControl_def, twoRobotPhase1Pos1_def, sub_sub_cancel_left, smul_neg, neg_smul,
    neg_neg, smul_smul, mul_assoc]
theorem nominalControl_twoRobotPhase1Pos2 (p₀ : Vec2) (Dinit DG₂ kp₂ α t : ℝ) :
    nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (twoRobotPhase1Pos2 p₀ Dinit DG₂ kp₂ α t) =
      -(kp₂ * DG₂ * Real.exp (-kp₂ * t)) • unitDir α := by
  apply Vec2.ext <;> simp [nominalControl_def, twoRobotPhase1Pos2_def] <;> ring

/-- Robot 1's Phase 1 trajectory satisfies $\dot{\boldsymbol{p}}_1(t) =
\hat{\boldsymbol{u}}_1(\boldsymbol{p}_1(t))$. -/
theorem hasDerivAt_twoRobotPhase1Pos1 (p₀ : Vec2) (DG₁ kp₁ α t : ℝ) :
    HasDerivAt (twoRobotPhase1Pos1 p₀ DG₁ kp₁ α)
      (nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (twoRobotPhase1Pos1 p₀ DG₁ kp₁ α t)) t := by
  rw [nominalControl_twoRobotPhase1Pos1]
  have hexp := ((((hasDerivAt_id' t).const_mul (-kp₁)).congr_deriv (mul_one _)).exp.const_mul
    DG₁).congr_deriv
    (by ring : DG₁ * (Real.exp (-kp₁ * t) * -kp₁) = -(kp₁ * DG₁ * Real.exp (-kp₁ * t)))
  exact ((hasDerivAt_const t (twoRobotGoal1 p₀ DG₁ α)).sub
    (hexp.smul_const (unitDir α))).congr_deriv (by rw [zero_sub, neg_smul, neg_neg])

/-- Robot 2's Phase 1 trajectory satisfies $\dot{\boldsymbol{p}}_2(t) =
\hat{\boldsymbol{u}}_2(\boldsymbol{p}_2(t))$. -/
theorem hasDerivAt_twoRobotPhase1Pos2 (p₀ : Vec2) (Dinit DG₂ kp₂ α t : ℝ) :
    HasDerivAt (twoRobotPhase1Pos2 p₀ Dinit DG₂ kp₂ α)
      (nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α)
        (twoRobotPhase1Pos2 p₀ Dinit DG₂ kp₂ α t)) t := by
  rw [nominalControl_twoRobotPhase1Pos2]
  have hexp := ((((hasDerivAt_id' t).const_mul (-kp₂)).congr_deriv (mul_one _)).exp.const_mul
    DG₂).congr_deriv
    (by ring : DG₂ * (Real.exp (-kp₂ * t) * -kp₂) = -(kp₂ * DG₂ * Real.exp (-kp₂ * t)))
  exact ((hasDerivAt_const t (twoRobotGoal2 p₀ Dinit DG₂ α)).add
    (hexp.smul_const (unitDir α))).congr_deriv (by rw [zero_add, neg_smul])

/-- Phase 1 scalar relative coordinate $D(t) = D_{G_1}e^{-k_{p_1}t} + D_{G_2}e^{-k_{p_2}t} -
(D_{G_1} + D_{G_2} - D_{\mathrm{init}})$. -/
noncomputable def twoRobotPhase1Dist (Dinit DG₁ DG₂ kp₁ kp₂ t : ℝ) : ℝ :=
  DG₁ * Real.exp (-kp₁ * t) + DG₂ * Real.exp (-kp₂ * t) - (DG₁ + DG₂ - Dinit)
theorem twoRobotPhase1Dist_def (Dinit DG₁ DG₂ kp₁ kp₂ t : ℝ) :
    twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ t =
      DG₁ * Real.exp (-kp₁ * t) + DG₂ * Real.exp (-kp₂ * t) - (DG₁ + DG₂ - Dinit) := by rfl
@[simp] theorem twoRobotPhase1Dist_zero (Dinit DG₁ DG₂ kp₁ kp₂ : ℝ) :
    twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ 0 = Dinit := by simp [twoRobotPhase1Dist_def]

theorem hasDerivAt_twoRobotPhase1Dist (Dinit DG₁ DG₂ kp₁ kp₂ t : ℝ) :
    HasDerivAt (twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂)
      (-(kp₁ * DG₁ * Real.exp (-kp₁ * t)) - kp₂ * DG₂ * Real.exp (-kp₂ * t)) t := by
  have h1 : HasDerivAt (fun s ↦ DG₁ * Real.exp (-kp₁ * s)) (-(kp₁ * DG₁ * Real.exp (-kp₁ * t))) t :=
    (((hasDerivAt_id' t).const_mul (-kp₁)).congr_deriv (mul_one _)).exp.const_mul DG₁
      |>.congr_deriv (by ring)
  have h2 : HasDerivAt (fun s ↦ DG₂ * Real.exp (-kp₂ * s)) (-(kp₂ * DG₂ * Real.exp (-kp₂ * t))) t :=
    (((hasDerivAt_id' t).const_mul (-kp₂)).congr_deriv (mul_one _)).exp.const_mul DG₂
      |>.congr_deriv (by ring)
  exact ((h1.add h2).sub_const (DG₁ + DG₂ - Dinit)).congr_deriv (by ring)

theorem relPos_twoRobotPhase1Pos2_twoRobotPhase1Pos1 (p₀ : Vec2) (Dinit DG₁ DG₂ kp₁ kp₂ α t : ℝ) :
    relPos (twoRobotPhase1Pos2 p₀ Dinit DG₂ kp₂ α t) (twoRobotPhase1Pos1 p₀ DG₁ kp₁ α t) =
      twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ t • unitDir α := by
  rw [relPos_def, twoRobotPhase1Pos2_def, twoRobotPhase1Pos1_def, twoRobotGoal2_def,
    twoRobotGoal1_def, twoRobotInitPos2_def, twoRobotInitPos1_def, twoRobotPhase1Dist_def]
  apply Vec2.ext <;> simp <;> ring

theorem norm_relPos_twoRobotPhase1Pos (p₀ : Vec2) (Dinit DG₁ DG₂ kp₁ kp₂ α t : ℝ)
    (hD : 0 ≤ twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ t) :
    ‖relPos (twoRobotPhase1Pos2 p₀ Dinit DG₂ kp₂ α t) (twoRobotPhase1Pos1 p₀ DG₁ kp₁ α t)‖ =
      twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ t := by
  rw [relPos_twoRobotPhase1Pos2_twoRobotPhase1Pos1, norm_smul_unitDir, abs_of_nonneg hD]

theorem feasibilityFlag_twoRobotPhase1_robot1 (γ Ds : ℝ) (p₀ : Vec2)
    (Dinit DG₁ DG₂ kp₁ kp₂ α t : ℝ) :
    feasibilityFlag γ Ds (twoRobotPhase1Pos1 p₀ DG₁ kp₁ α t)
        (twoRobotPhase1Pos2 p₀ Dinit DG₂ kp₂ α t)
        (nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (twoRobotPhase1Pos1 p₀ DG₁ kp₁ α t)) =
      twoRobotQuadraticFlag γ Ds (DG₁ * Real.exp (-kp₁ * t)) kp₁
        (twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ t) := by
  rw [twoRobotPhase1Pos1_eq_add_smul, twoRobotPhase1Pos2_eq_add_smul,
    feasibilityFlag_collinear_robot1]
  congr 1 <;> [ring; (rw [twoRobotPhase1Dist_def]; ring)]

theorem feasibilityFlag_twoRobotPhase1_robot2 (γ Ds : ℝ) (p₀ : Vec2)
    (Dinit DG₁ DG₂ kp₁ kp₂ α t : ℝ) :
    feasibilityFlag γ Ds (twoRobotPhase1Pos2 p₀ Dinit DG₂ kp₂ α t)
        (twoRobotPhase1Pos1 p₀ DG₁ kp₁ α t)
        (nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α)
          (twoRobotPhase1Pos2 p₀ Dinit DG₂ kp₂ α t)) =
      twoRobotQuadraticFlag γ Ds (DG₂ * Real.exp (-kp₂ * t)) kp₂
        (twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ t) := by
  rw [twoRobotPhase1Pos1_eq_add_smul, twoRobotPhase1Pos2_eq_add_smul,
    feasibilityFlag_collinear_robot2]
  congr 1 <;> [ring; (rw [twoRobotPhase1Dist_def]; ring)]

/-- $D(t)$ is strictly decreasing in time when $D_{G_1}, D_{G_2}, k_{p_1}, k_{p_2} > 0$. -/
theorem strictAnti_twoRobotPhase1Dist (Dinit : ℝ) {DG₁ DG₂ kp₁ kp₂ : ℝ}
    (hDG₁ : 0 < DG₁) (hDG₂ : 0 < DG₂) (hkp₁ : 0 < kp₁) (hkp₂ : 0 < kp₂) :
    StrictAnti (twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂) := fun t₁ t₂ hlt ↦ by
  rw [twoRobotPhase1Dist_def, twoRobotPhase1Dist_def]
  have he₁ := Real.exp_lt_exp.mpr (by nlinarith : -kp₁ * t₂ < -kp₁ * t₁)
  have he₂ := Real.exp_lt_exp.mpr (by nlinarith : -kp₂ * t₂ < -kp₂ * t₁)
  nlinarith

/-- $\beta^i_+(t)$ is strictly decreasing in time when $\gamma, D_{G_i}, k_{p_i} > 0$. -/
theorem strictAnti_twoRobotCritDistTime {γ Ds DGi kpi : ℝ}
    (hγ : 0 < γ) (hDG : 0 < DGi) (hkp : 0 < kpi) :
    StrictAnti (twoRobotCritDistTime γ Ds DGi kpi) := fun t₁ t₂ hlt ↦ by
  rw [twoRobotCritDistTime_eq, twoRobotCritDistTime_eq]
  have hexp : Real.exp (-kpi * t₂) < Real.exp (-kpi * t₁) := Real.exp_lt_exp.mpr (by nlinarith)
  have hc2 : 0 < 2 * DGi * kpi * Real.exp (-kpi * t₂) / γ := by positivity
  have h2pos : 0 < 2 * DGi * kpi := by positivity
  have hlt1 : 2 * DGi * kpi * Real.exp (-kpi * t₂) / γ <
      2 * DGi * kpi * Real.exp (-kpi * t₁) / γ :=
    div_lt_div_of_pos_right (by nlinarith) hγ
  have hsqrt := Real.sqrt_lt_sqrt (by positivity)
    (by nlinarith : (2 * DGi * kpi * Real.exp (-kpi * t₂) / γ) ^ 2 + Ds ^ 2 <
      (2 * DGi * kpi * Real.exp (-kpi * t₁) / γ) ^ 2 + Ds ^ 2)
  linarith

private theorem hasDerivAt_twoRobotCritDistTime_ge {γ Ds DGi kpi : ℝ}
    (hγ : 0 < γ) (hDG : 0 < DGi) (hkp : 0 < kpi) (hkp_le : kpi ≤ γ / 4) (t : ℝ) :
    ∃ d : ℝ, HasDerivAt (twoRobotCritDistTime γ Ds DGi kpi) d t ∧
      -(kpi * DGi * Real.exp (-kpi * t)) ≤ d := by
  let a : ℝ → ℝ := fun s ↦ 2 * DGi * kpi * Real.exp (-kpi * s) / γ
  have ha_pos : 0 < a t := by dsimp [a]; positivity
  have ha_deriv : HasDerivAt a (-kpi * a t) t :=
    ((((hasDerivAt_id' t).const_mul (-kpi)).congr_deriv (mul_one _)).exp.const_mul
      (2 * DGi * kpi)).div_const γ |>.congr_deriv (by dsimp [a]; ring)
  have hrad_pos : 0 < a t ^ 2 + Ds ^ 2 := by positivity
  have hrad_deriv : HasDerivAt (fun s ↦ a s ^ 2 + Ds ^ 2) (2 * a t * (-kpi * a t)) t := by
    simpa using (ha_deriv.pow 2).add_const (Ds ^ 2)
  have hfn : twoRobotCritDistTime γ Ds DGi kpi = fun s ↦ a s + Real.sqrt (a s ^ 2 + Ds ^ 2) :=
    funext fun s ↦ twoRobotCritDistTime_eq γ Ds DGi kpi s
  refine ⟨-kpi * a t + 2 * a t * (-kpi * a t) / (2 * Real.sqrt (a t ^ 2 + Ds ^ 2)), ?_, ?_⟩
  · rw [hfn]; exact ha_deriv.add (hrad_deriv.sqrt hrad_pos.ne')
  · have hsqrt_pos : 0 < Real.sqrt (a t ^ 2 + Ds ^ 2) := Real.sqrt_pos.mpr hrad_pos
    have ha_le : a t ≤ Real.sqrt (a t ^ 2 + Ds ^ 2) :=
      (Real.sqrt_sq ha_pos.le).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg Ds)))
    have hmul := mul_le_mul_of_nonneg_left ha_le (by positivity : 0 ≤ 2 * kpi * a t)
    have hfrac : -kpi * a t ≤ 2 * a t * (-kpi * a t) / (2 * Real.sqrt (a t ^ 2 + Ds ^ 2)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2a : -2 * kpi * a t = -(4 * kpi / γ) * (kpi * DGi * Real.exp (-kpi * t)) := by
      dsimp [a]; ring
    have h4 : 4 * kpi / γ ≤ 1 := by rw [div_le_one hγ]; linarith
    have hexp_pos : 0 < kpi * DGi * Real.exp (-kpi * t) := by positivity
    nlinarith

/-- When $k_{p_2} \le \gamma / 4$, the gap $D(t) - \beta^2_+(t)$ is strictly decreasing. -/
theorem strictAnti_twoRobotPhase1Dist_sub_critDistTime2 (Dinit : ℝ) {γ Ds DG₁ DG₂ kp₁ kp₂ : ℝ}
    (hγ : 0 < γ) (hDG₁ : 0 < DG₁) (hDG₂ : 0 < DG₂) (hkp₁ : 0 < kp₁) (hkp₂ : 0 < kp₂)
    (hkp₂_le : kp₂ ≤ γ / 4) :
    StrictAnti (fun t ↦
      twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ t - twoRobotCritDistTime γ Ds DG₂ kp₂ t) := by
  refine strictAnti_of_deriv_neg fun t ↦ ?_
  obtain ⟨d, hd_deriv, hd_ge⟩ :=
    hasDerivAt_twoRobotCritDistTime_ge (Ds := Ds) hγ hDG₂ hkp₂ hkp₂_le t
  have hsub : HasDerivAt (fun s ↦
      twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ s - twoRobotCritDistTime γ Ds DG₂ kp₂ s)
      (-(kp₁ * DG₁ * Real.exp (-kp₁ * t)) - kp₂ * DG₂ * Real.exp (-kp₂ * t) - d) t :=
    (hasDerivAt_twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ t).sub hd_deriv
  have hexp1 : 0 < kp₁ * DG₁ * Real.exp (-kp₁ * t) := by positivity
  rw [hsub.deriv]; linarith

theorem continuous_twoRobotPhase1Dist (Dinit DG₁ DG₂ kp₁ kp₂ : ℝ) :
    Continuous (twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂) := by
  have hfn : twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ =
      fun t ↦ DG₁ * Real.exp (-kp₁ * t) + DG₂ * Real.exp (-kp₂ * t) - (DG₁ + DG₂ - Dinit) := rfl
  rw [hfn]; fun_prop
theorem continuous_twoRobotCritDistTime (γ Ds DGi kpi : ℝ) :
    Continuous (twoRobotCritDistTime γ Ds DGi kpi) := by
  have hfn : twoRobotCritDistTime γ Ds DGi kpi =
      fun t ↦ 2 * (DGi * Real.exp (-kpi * t)) * kpi / γ +
        Real.sqrt ((2 * (DGi * Real.exp (-kpi * t)) * kpi / γ) ^ 2 + Ds ^ 2) := rfl
  rw [hfn]; fun_prop
private theorem tendsto_exp_neg_mul_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t ↦ Real.exp (-k * t)) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp <|
    (Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hk)).congr fun _ ↦ by
      dsimp; ring
theorem tendsto_twoRobotPhase1Dist_atTop (Dinit DG₁ DG₂ : ℝ) {kp₁ kp₂ : ℝ}
    (hkp₁ : 0 < kp₁) (hkp₂ : 0 < kp₂) :
    Tendsto (twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂) atTop (nhds (-(DG₁ + DG₂ - Dinit))) := by
  have hsub := (((tendsto_exp_neg_mul_atTop hkp₁).const_mul DG₁).add
    ((tendsto_exp_neg_mul_atTop hkp₂).const_mul DG₂)).sub
    (tendsto_const_nhds (x := DG₁ + DG₂ - Dinit))
  rw [show DG₁ * 0 + DG₂ * 0 - (DG₁ + DG₂ - Dinit) = -(DG₁ + DG₂ - Dinit) by ring] at hsub
  exact hsub.congr fun t ↦ (twoRobotPhase1Dist_def Dinit DG₁ DG₂ kp₁ kp₂ t).symm

private lemma sInf_crossing_spec {f g : ℝ → ℝ} {t₀ : ℝ}
    (hf : Continuous f) (hg : Continuous g) (h0 : g t₀ < f t₀) (hex : ∃ T ≥ t₀, f T ≤ g T) :
    let tstar := sInf {t : ℝ | t₀ ≤ t ∧ f t ≤ g t}
    t₀ < tstar ∧ f tstar = g tstar ∧ ∀ t ∈ Ico t₀ tstar, g t < f t := by
  set S := {t : ℝ | t₀ ≤ t ∧ f t ≤ g t}
  have hS_closed : IsClosed S := isClosed_Ici.inter (isClosed_le hf hg)
  have hS_bdd : BddBelow S := ⟨t₀, fun _ ht ↦ ht.1⟩
  obtain ⟨T, hTt₀, hTle⟩ := hex
  have hmem : sInf S ∈ S := hS_closed.csInf_mem ⟨T, hTt₀, hTle⟩ hS_bdd
  have hlt_tstar : t₀ < sInf S := lt_of_le_of_ne hmem.1 (Ne.symm fun h ↦ h0.not_ge (h ▸ hmem).2)
  have hlt_before : ∀ t ∈ Ico t₀ (sInf S), g t < f t := fun t ht ↦ by
    have hnot : t ∉ S := notMem_of_lt_csInf ht.2 hS_bdd
    simp only [S, Set.mem_ofPred_eq, ht.1, true_and, not_le] at hnot; exact hnot
  refine ⟨hlt_tstar, le_antisymm hmem.2 ?_, hlt_before⟩
  by_contra hlt; push Not at hlt
  have hev := (tendsto_order.mp (hf.sub hg).continuousAt).2 0 (sub_neg.mpr hlt)
  rw [Filter.Eventually, Metric.mem_nhds_iff] at hev; obtain ⟨ε, hε, hball⟩ := hev
  set t' := max t₀ (sInf S - ε / 2)
  have ht'_lt : t' < sInf S := max_lt hlt_tstar (by linarith)
  have ht'_dist : dist t' (sInf S) < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt), neg_sub]
    linarith [le_max_right t₀ (sInf S - ε / 2)]
  have hval : f t' - g t' < 0 := hball ht'_dist; linarith [hlt_before t' ⟨le_max_left _ _, ht'_lt⟩]

private lemma sSup_inact_eq {P : ℝ → Prop} {t₀ tstar : ℝ} (hlt : t₀ < tstar)
    (hinact : ∀ t ∈ Ico t₀ tstar, P t) (hnot : ¬ P tstar) :
    tstar = sSup {t : ℝ | t₀ < t ∧ ∀ s ∈ Icc t₀ t, P s} := by
  have hset : {t : ℝ | t₀ < t ∧ ∀ s ∈ Icc t₀ t, P s} = Ioo t₀ tstar := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
    refine ⟨fun ⟨ht₀, hall⟩ ↦ ⟨ht₀, ?_⟩,
      fun ⟨ht₀, htt⟩ ↦ ⟨ht₀, fun s hs ↦ hinact s ⟨hs.1, lt_of_le_of_lt hs.2 htt⟩⟩⟩
    by_contra hge; exact hnot (hall tstar ⟨hlt.le, not_lt.mp hge⟩)
  rw [hset, csSup_Ioo hlt]

/-- First crossing time $t_i = \inf\{t \ge 0 \mid D(t) \le \beta^i_+(t)\}$ in Phase 1. -/
noncomputable def twoRobotCrossingTime (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DGi kpi : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧
    twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ t ≤ twoRobotCritDistTime γ Ds DGi kpi t}
theorem twoRobotCrossingTime_def (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DGi kpi : ℝ) :
    twoRobotCrossingTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DGi kpi =
      sInf {t : ℝ | 0 ≤ t ∧
        twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ t ≤ twoRobotCritDistTime γ Ds DGi kpi t} := by rfl

/-- Existence and characterization of the crossing time $t_i > 0$. -/
theorem twoRobotCrossingTime_spec {γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DGi kpi : ℝ}
    (hγ : 0 < γ) (hDs : 0 ≤ Ds) (hDG₁ : Dinit < DG₁) (hDG₂ : 0 < DG₂)
    (hkp₁ : 0 < kp₁) (hkp₂ : 0 < kp₂) (hDGi : 0 < DGi) (hkpi : 0 < kpi)
    (hDinit : twoRobotCritDist γ Ds DGi kpi < Dinit) :
    let ti := twoRobotCrossingTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DGi kpi
    0 < ti ∧ twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ ti = twoRobotCritDistTime γ Ds DGi kpi ti ∧
      ∀ t ∈ Ico 0 ti,
        twoRobotCritDistTime γ Ds DGi kpi t < twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ t := by
  refine sInf_crossing_spec (continuous_twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂)
    (continuous_twoRobotCritDistTime γ Ds DGi kpi) (by simpa using hDinit) ?_
  have hlim := tendsto_twoRobotPhase1Dist_atTop Dinit DG₁ DG₂ hkp₁ hkp₂
  obtain ⟨T, hT0, hTD⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((tendsto_order.mp hlim).2 0 (by linarith))).exists
  exact ⟨T, hT0, by linarith [lt_of_le_of_lt hDs (twoRobotCritDistTime_gt_Ds hγ hDs hDGi hkpi T)]⟩

/-- Phase 1 termination time $t_1 = \min(t_a, t_b)$. -/
noncomputable def twoRobotPhase1EndTime (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ : ℝ) : ℝ :=
  min (twoRobotCrossingTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DG₁ kp₁)
    (twoRobotCrossingTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DG₂ kp₂)
theorem twoRobotPhase1EndTime_def (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ : ℝ) :
    twoRobotPhase1EndTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂ =
      min (twoRobotCrossingTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DG₁ kp₁)
        (twoRobotCrossingTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DG₂ kp₂) := by rfl

/-- When $\beta^1_+(t_a) > \beta^2_+(t_a)$, strict monotonicity of $D(t) - \beta^2_+(t)$ ensures
$t_a < t_b$ and $t_1 = t_a$. -/
theorem twoRobotPhase1EndTime_eq_crossingTime1 {γ Ds Dinit DG₁ DG₂ kp₁ kp₂ : ℝ}
    (hγ : 0 < γ) (hDs : 0 < Ds) (hDG₁ : Dinit < DG₁) (hDG₂ : Dinit < DG₂)
    (hkp₁ : 0 < kp₁) (hkp₂ : 0 < kp₂) (hDinit₁ : twoRobotCritDist γ Ds DG₁ kp₁ < Dinit)
    (hDinit₂ : twoRobotCritDist γ Ds DG₂ kp₂ < Dinit)
    (hβ_ta :
      twoRobotCritDistTime γ Ds DG₂ kp₂ (twoRobotCrossingTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DG₁ kp₁) <
        twoRobotCritDistTime γ Ds DG₁ kp₁
          (twoRobotCrossingTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DG₁ kp₁)) :
    let ta := twoRobotCrossingTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DG₁ kp₁
    let tb := twoRobotCrossingTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DG₂ kp₂
    ta < tb ∧ twoRobotPhase1EndTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂ = ta := by
  have hDinit_pos : 0 < Dinit := lt_trans (twoRobotCritDist_pos hDs DG₁ kp₁) hDinit₁
  have hDG₁_pos : 0 < DG₁ := lt_trans hDinit_pos hDG₁
  have hDG₂_pos : 0 < DG₂ := lt_trans hDinit_pos hDG₂
  have hkp₂_lt := kp_lt_div_four_of_gt_twoRobotCritDist hγ hDs hkp₂ hDG₂.le hDinit₂
  obtain ⟨_, hta_eq, _⟩ :=
    twoRobotCrossingTime_spec hγ hDs.le hDG₁ hDG₂_pos hkp₁ hkp₂ hDG₁_pos hkp₁ hDinit₁
  obtain ⟨_, htb_eq, _⟩ :=
    twoRobotCrossingTime_spec hγ hDs.le hDG₁ hDG₂_pos hkp₁ hkp₂ hDG₂_pos hkp₂ hDinit₂
  set ta := twoRobotCrossingTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DG₁ kp₁
  set tb := twoRobotCrossingTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DG₂ kp₂
  have hanti := strictAnti_twoRobotPhase1Dist_sub_critDistTime2 Dinit (Ds := Ds) hγ hDG₁_pos
    hDG₂_pos hkp₁ hkp₂ hkp₂_lt.le
  have hlt : ta < tb := by
    by_contra hge; linarith [hanti.antitone (not_lt.mp hge), hta_eq, htb_eq, hβ_ta]
  exact ⟨hlt, min_eq_left hlt.le⟩

private lemma phase1_flags_spec {γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α : ℝ} (p₀ : Vec2)
    (hγ : 0 < γ) (hDs : 0 < Ds) (hDG₁ : Dinit < DG₁) (hDG₂ : Dinit < DG₂)
    (hkp₁ : 0 < kp₁) (hkp₂ : 0 < kp₂) (hDinit₁ : twoRobotCritDist γ Ds DG₁ kp₁ < Dinit)
    (hDinit₂ : twoRobotCritDist γ Ds DG₂ kp₂ < Dinit) :
    let t₁ := twoRobotPhase1EndTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂
    let p := twoRobotPhase1Config p₀ Dinit DG₁ DG₂ kp₁ kp₂ α
    let f₁ := fun t ↦
      feasibilityFlag γ Ds (p t 0) (p t 1) (nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (p t 0))
    let f₂ := fun t ↦
      feasibilityFlag γ Ds (p t 1) (p t 0)
        (nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (p t 1))
    0 < t₁ ∧ (∀ t ∈ Ico 0 t₁, f₁ t < 0 ∧ f₂ t < 0) ∧ (f₁ t₁ = 0 ∨ f₂ t₁ = 0) ∧
      (∀ t ∈ Icc 0 t₁, f₁ t ≤ 0 ∧ f₂ t ≤ 0) ∧
      Ds < twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ t₁ := by
  have hDinit_pos : 0 < Dinit := lt_trans (twoRobotCritDist_pos hDs DG₁ kp₁) hDinit₁
  have hDG₁_pos : 0 < DG₁ := lt_trans hDinit_pos hDG₁
  have hDG₂_pos : 0 < DG₂ := lt_trans hDinit_pos hDG₂
  obtain ⟨hta_pos, hta_eq, hta_lt⟩ :=
    twoRobotCrossingTime_spec hγ hDs.le hDG₁ hDG₂_pos hkp₁ hkp₂ hDG₁_pos hkp₁ hDinit₁
  obtain ⟨htb_pos, htb_eq, htb_lt⟩ :=
    twoRobotCrossingTime_spec hγ hDs.le hDG₁ hDG₂_pos hkp₁ hkp₂ hDG₂_pos hkp₂ hDinit₂
  set ta := twoRobotCrossingTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DG₁ kp₁
  set tb := twoRobotCrossingTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DG₂ kp₂
  set t₁ := twoRobotPhase1EndTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂
  dsimp only
  refine ⟨lt_min hta_pos htb_pos, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_, ?_⟩
  · rw [twoRobotPhase1Config_zero_idx, twoRobotPhase1Config_one_idx,
      feasibilityFlag_twoRobotPhase1_robot1, feasibilityFlag_twoRobotPhase1_robot2]
    exact ⟨twoRobotQuadraticFlag_lt_zero_of_gt_critDist hγ hDs
        (hta_lt t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩),
      twoRobotQuadraticFlag_lt_zero_of_gt_critDist hγ hDs
        (htb_lt t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩)⟩
  · rw [twoRobotPhase1Config_zero_idx, twoRobotPhase1Config_one_idx]
    rcases min_cases ta tb with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact Or.inl (by rw [feasibilityFlag_twoRobotPhase1_robot1, show t₁ = ta from heq, hta_eq,
        twoRobotCritDistTime_def, twoRobotQuadraticFlag_twoRobotCritDist hγ.ne'])
    · exact Or.inr (by rw [feasibilityFlag_twoRobotPhase1_robot2, show t₁ = tb from heq, htb_eq,
        twoRobotCritDistTime_def, twoRobotQuadraticFlag_twoRobotCritDist hγ.ne'])
  · rw [twoRobotPhase1Config_zero_idx, twoRobotPhase1Config_one_idx,
      feasibilityFlag_twoRobotPhase1_robot1, feasibilityFlag_twoRobotPhase1_robot2]
    refine ⟨?_, ?_⟩
    · rcases lt_or_eq_of_le (ht.2.trans (min_le_left _ _)) with hlt | heq
      · exact (twoRobotQuadraticFlag_lt_zero_of_gt_critDist hγ hDs (hta_lt t ⟨ht.1, hlt⟩)).le
      · rw [heq, hta_eq, twoRobotCritDistTime_def, twoRobotQuadraticFlag_twoRobotCritDist hγ.ne']
    · rcases lt_or_eq_of_le (ht.2.trans (min_le_right _ _)) with hlt | heq
      · exact (twoRobotQuadraticFlag_lt_zero_of_gt_critDist hγ hDs (htb_lt t ⟨ht.1, hlt⟩)).le
      · rw [heq, htb_eq, twoRobotCritDistTime_def, twoRobotQuadraticFlag_twoRobotCritDist hγ.ne']
  · rcases min_cases ta tb with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [show t₁ = ta from heq, hta_eq]
      exact twoRobotCritDistTime_gt_Ds hγ hDs.le hDG₁_pos hkp₁ ta
    · rw [show t₁ = tb from heq, htb_eq]
      exact twoRobotCritDistTime_gt_Ds hγ hDs.le hDG₂_pos hkp₂ tb

/-- Throughout Phase 1 ($t \in [0, t_1]$), both nominal controllers solve their CBF-QPs. -/
theorem isCBFQPOptimal_twoRobotPhase1 {γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α : ℝ} (p₀ : Vec2)
    (hγ : 0 < γ) (hDs : 0 < Ds) (hDG₁ : Dinit < DG₁) (hDG₂ : Dinit < DG₂)
    (hkp₁ : 0 < kp₁) (hkp₂ : 0 < kp₂) (hDinit₁ : twoRobotCritDist γ Ds DG₁ kp₁ < Dinit)
    (hDinit₂ : twoRobotCritDist γ Ds DG₂ kp₂ < Dinit)
    {t : ℝ} (ht : t ∈ Icc 0 (twoRobotPhase1EndTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂)) :
    let p := twoRobotPhase1Config p₀ Dinit DG₁ DG₂ kp₁ kp₂ α t
    let uHat₁ := nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (p 0)
    let uHat₂ := nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (p 1)
    IsCBFQPOptimal γ Ds p 0 uHat₁ uHat₁ ∧ IsCBFQPOptimal γ Ds p 1 uHat₂ uHat₂ := by
  obtain ⟨_, _, _, hle, _⟩ :=
    phase1_flags_spec (α := α) p₀ hγ hDs hDG₁ hDG₂ hkp₁ hkp₂ hDinit₁ hDinit₂
  obtain ⟨hf1_le, hf2_le⟩ := hle t ht
  refine ⟨isCBFQPOptimal_self_of_feasible (isCBFQPFeasible_iff.mpr fun j hj ↦ ?_),
    isCBFQPOptimal_self_of_feasible (isCBFQPFeasible_iff.mpr fun j hj ↦ ?_)⟩
  · fin_cases j <;> [exact absurd rfl hj; exact (feasibilityFlag_le_zero_iff _ _ _ _ _).mp hf1_le]
  · fin_cases j <;> [exact (feasibilityFlag_le_zero_iff _ _ _ _ _).mp hf2_le; exact absurd rfl hj]

/-- Phase 1 duration $t_1 = \min(t_a, t_b) > 0$, simultaneous constraint inactivity on $[0, t_1)$,
first activation at $t_1$, supremum characterization, strict distance positivity above $D_s$, and
CBF-QP optimality across $[0, t_1]$. -/
theorem twoRobot_lemma2 {γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α : ℝ} (p₀ : Vec2)
    (hγ : 0 < γ) (hDs : 0 < Ds) (hDG₁ : Dinit < DG₁) (hDG₂ : Dinit < DG₂)
    (hkp₁ : 0 < kp₁) (hkp₂ : 0 < kp₂) (hAss1_1 : twoRobotCritDist γ Ds DG₁ kp₁ < Dinit)
    (hAss1_2 : twoRobotCritDist γ Ds DG₂ kp₂ < twoRobotCritDist γ Ds DG₁ kp₁) :
    let t₁ := twoRobotPhase1EndTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂
    let p := twoRobotPhase1Config p₀ Dinit DG₁ DG₂ kp₁ kp₂ α
    let f₁ := fun t ↦
      feasibilityFlag γ Ds (p t 0) (p t 1) (nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (p t 0))
    let f₂ := fun t ↦
      feasibilityFlag γ Ds (p t 1) (p t 0)
        (nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (p t 1))
    0 < t₁ ∧ (∀ t ∈ Ico 0 t₁, f₁ t < 0 ∧ f₂ t < 0) ∧ (f₁ t₁ = 0 ∨ f₂ t₁ = 0) ∧
      t₁ = sSup {t : ℝ | 0 < t ∧ ∀ s ∈ Icc 0 t, f₁ s < 0 ∧ f₂ s < 0} ∧
      (∀ t ∈ Icc 0 t₁,
        Ds < twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ t ∧
          ‖relPos (p t 1) (p t 0)‖ = twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ t ∧
          IsCBFQPOptimal γ Ds (p t) 0
            (nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (p t 0))
            (nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (p t 0)) ∧
          IsCBFQPOptimal γ Ds (p t) 1
            (nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (p t 1))
            (nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (p t 1))) := by
  have hDinit_pos : 0 < Dinit := lt_trans (twoRobotCritDist_pos hDs DG₁ kp₁) hAss1_1
  have hDinit₂ : twoRobotCritDist γ Ds DG₂ kp₂ < Dinit := lt_trans hAss1_2 hAss1_1
  obtain ⟨ht₁_pos, hinact, hact_t₁, _, hdist_t₁⟩ :=
    phase1_flags_spec (α := α) p₀ hγ hDs hDG₁ hDG₂ hkp₁ hkp₂ hAss1_1 hDinit₂
  refine ⟨ht₁_pos, hinact, hact_t₁,
    sSup_inact_eq ht₁_pos hinact fun h ↦ hact_t₁.elim h.1.ne h.2.ne, fun t ht ↦ ?_⟩
  have hgt : Ds < twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ t :=
    lt_of_lt_of_le hdist_t₁ ((strictAnti_twoRobotPhase1Dist Dinit (lt_trans hDinit_pos hDG₁)
      (lt_trans hDinit_pos hDG₂) hkp₁ hkp₂).antitone ht.2)
  obtain ⟨hopt1, hopt2⟩ := isCBFQPOptimal_twoRobotPhase1 (α := α) p₀ hγ hDs hDG₁ hDG₂ hkp₁ hkp₂
    hAss1_1 hDinit₂ ht
  exact ⟨hgt, norm_relPos_twoRobotPhase1Pos p₀ Dinit DG₁ DG₂ kp₁ kp₂ α t (lt_trans hDs hgt).le,
    hopt1, hopt2⟩

/-- Monotonicity of inter-robot distance $\|\Delta\boldsymbol{p}_{21}(t)\|$ on $[0, t_1]$ during
Phase 1 (`\label{lemma2_appendix}`). -/
theorem strictAntiOn_norm_relPos_twoRobotPhase1 {γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α : ℝ} (p₀ : Vec2)
    (hγ : 0 < γ) (hDs : 0 < Ds) (hDG₁ : Dinit < DG₁) (hDG₂ : Dinit < DG₂)
    (hkp₁ : 0 < kp₁) (hkp₂ : 0 < kp₂) (hAss1_1 : twoRobotCritDist γ Ds DG₁ kp₁ < Dinit)
    (hAss1_2 : twoRobotCritDist γ Ds DG₂ kp₂ < twoRobotCritDist γ Ds DG₁ kp₁) :
    let t₁ := twoRobotPhase1EndTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂
    let p := twoRobotPhase1Config p₀ Dinit DG₁ DG₂ kp₁ kp₂ α
    StrictAntiOn (fun t ↦ ‖relPos (p t 1) (p t 0)‖) (Icc 0 t₁) := by
  have hDinit_pos : 0 < Dinit := lt_trans (twoRobotCritDist_pos hDs DG₁ kp₁) hAss1_1
  obtain ⟨_, _, _, _, hall⟩ :=
    twoRobot_lemma2 (α := α) p₀ hγ hDs hDG₁ hDG₂ hkp₁ hkp₂ hAss1_1 hAss1_2
  dsimp only
  intro a ha b hb hab
  dsimp only
  rw [(hall a ha).2.1, (hall b hb).2.1]
  exact strictAnti_twoRobotPhase1Dist Dinit (lt_trans hDinit_pos hDG₁)
    (lt_trans hDinit_pos hDG₂) hkp₁ hkp₂ hab

/-! ## 4. Phase 2 Concrete ODE Trajectory and Crossing Time
(`\label{lemma3}`, `\label{lemma3_appendix}`, `\label{time_def2}`) -/

/-- Perpendicular component $\boldsymbol{u}_\perp$ of robot 1's active CBF-QP control. -/
noncomputable def twoRobotActivePerpVel (p₁ p₂ uHat₁ : Vec2) : Vec2 :=
  uHat₁ - (⟪cbfConstraintVec p₁ p₂, uHat₁⟫ / ‖cbfConstraintVec p₁ p₂‖ ^ 2) • cbfConstraintVec p₁ p₂
theorem twoRobotActivePerpVel_def (p₁ p₂ uHat₁ : Vec2) :
    twoRobotActivePerpVel p₁ p₂ uHat₁ =
      uHat₁ - (⟪cbfConstraintVec p₁ p₂, uHat₁⟫ / ‖cbfConstraintVec p₁ p₂‖ ^ 2) •
        cbfConstraintVec p₁ p₂ := by rfl

/-- Parallel component $\boldsymbol{u}_\parallel$ of robot 1's active CBF-QP control. -/
noncomputable def twoRobotActiveParVel (γ Ds : ℝ) (p₁ p₂ : Vec2) : Vec2 :=
  (cbfConstraintBound γ Ds p₁ p₂ / ‖cbfConstraintVec p₁ p₂‖ ^ 2) • cbfConstraintVec p₁ p₂
theorem twoRobotActiveParVel_def (γ Ds : ℝ) (p₁ p₂ : Vec2) :
    twoRobotActiveParVel γ Ds p₁ p₂ =
      (cbfConstraintBound γ Ds p₁ p₂ / ‖cbfConstraintVec p₁ p₂‖ ^ 2) •
        cbfConstraintVec p₁ p₂ := by rfl

/-- Active-control decomposition $\boldsymbol{u}^*_1 = \boldsymbol{u}_\perp +
\boldsymbol{u}_\parallel$ when $f_{12}(\hat{\boldsymbol{u}}_1) \ge 0$. -/
theorem singleConstraintControl_eq_add_perp_par {γ Ds : ℝ} {p₁ p₂ uHat₁ : Vec2}
    (h : 0 ≤ feasibilityFlag γ Ds p₁ p₂ uHat₁) :
    singleConstraintControl γ Ds p₁ p₂ uHat₁ =
      twoRobotActivePerpVel p₁ p₂ uHat₁ + twoRobotActiveParVel γ Ds p₁ p₂ := by
  apply Vec2.ext <;> simp [singleConstraintControl_def, singleConstraintMultiplier_of_nonneg h,
    twoRobotActivePerpVel_def, twoRobotActiveParVel_def, feasibilityFlag_def] <;> ring

/-- Orthogonality $\langle\boldsymbol{a}_{12}, \boldsymbol{u}_\perp\rangle = 0$. -/
theorem inner_cbfConstraintVec_twoRobotActivePerpVel {p₁ p₂ : Vec2} (hne : p₁ ≠ p₂) (uHat₁ : Vec2) :
    ⟪cbfConstraintVec p₁ p₂, twoRobotActivePerpVel p₁ p₂ uHat₁⟫ = 0 := by
  have hnorm : ‖cbfConstraintVec p₁ p₂‖ ^ 2 ≠ 0 := by
    rw [norm_cbfConstraintVec, relPos_def]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  rw [twoRobotActivePerpVel_def, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hnorm, sub_self]

/-- Vanishing perpendicular component $\boldsymbol{u}_\perp = \boldsymbol{0}$ for collinear states.
-/
theorem twoRobotActivePerpVel_eq_zero_of_collinear (pd₁ p₁ p₂ : Vec2)
    {DG₁ kp₁ η D α : ℝ} (hD : D ≠ 0) (hp₁ : p₁ = pd₁ - (DG₁ * η) • unitDir α)
    (hrel : relPos p₂ p₁ = D • unitDir α) :
    twoRobotActivePerpVel p₁ p₂ (nominalControl kp₁ pd₁ p₁) = 0 := by
  have ha : cbfConstraintVec p₁ p₂ = D • unitDir α := by
    rw [cbfConstraintVec_eq_sub, ← relPos_def, hrel]
  have hu : nominalControl kp₁ pd₁ p₁ = (kp₁ * DG₁ * η) • unitDir α := by
    rw [nominalControl_def, hp₁, sub_sub_cancel_left, smul_neg, neg_smul, neg_neg, smul_smul,
      mul_assoc]
  rw [twoRobotActivePerpVel_def, ha, hu, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    inner_unitDir_self, norm_smul_unitDir, sq_abs, smul_smul]
  have hcoeff : D * ((kp₁ * DG₁ * η) * 1) / D ^ 2 * D = kp₁ * DG₁ * η := by field_simp [hD]
  rw [hcoeff, sub_self]

/-- Collinear parallel velocity $\boldsymbol{u}_\parallel =
\gamma\frac{D^2 - D_s^2}{4D}\hat{\boldsymbol{e}}_\alpha$. -/
theorem twoRobotActiveParVel_eq_of_collinear (γ Ds : ℝ) (p₁ p₂ : Vec2) {D α : ℝ} (hD : D ≠ 0)
    (hrel : relPos p₂ p₁ = D • unitDir α) :
    twoRobotActiveParVel γ Ds p₁ p₂ = (γ * (D ^ 2 - Ds ^ 2) / (4 * D)) • unitDir α := by
  have ha : cbfConstraintVec p₁ p₂ = D • unitDir α := by
    rw [cbfConstraintVec_eq_sub, ← relPos_def, hrel]
  rw [twoRobotActiveParVel_def, cbfConstraintBound_def, safetyIndex_def, relPos_swap, hrel,
    norm_neg, norm_smul_unitDir, sq_abs, ha, norm_smul_unitDir, sq_abs, smul_smul]
  congr 1; field_simp [hD]

/-- Recursive collinear update step preserving confinement along $\hat{\boldsymbol{e}}_\alpha$. -/
theorem twoRobot_phase2_recursive_step (γ Ds : ℝ) (pd₁ p₁ p₂ : Vec2)
    {DG₁ kp₁ η D Δt α : ℝ} (hDG₁ : DG₁ ≠ 0) (hD : D ≠ 0)
    (hp₁ : p₁ = pd₁ - (DG₁ * η) • unitDir α) (hrel : relPos p₂ p₁ = D • unitDir α) :
    p₁ + Δt • (twoRobotActivePerpVel p₁ p₂ (nominalControl kp₁ pd₁ p₁) +
        twoRobotActiveParVel γ Ds p₁ p₂) =
      pd₁ - (DG₁ * (η - Δt * γ * (D ^ 2 - Ds ^ 2) / (4 * DG₁ * D))) • unitDir α := by
  rw [twoRobotActivePerpVel_eq_zero_of_collinear pd₁ p₁ p₂ hD hp₁ hrel, zero_add,
    twoRobotActiveParVel_eq_of_collinear γ Ds p₁ p₂ hD hrel, hp₁, smul_smul]
  have hmul : DG₁ * (η - Δt * γ * (D ^ 2 - Ds ^ 2) / (4 * DG₁ * D)) =
      DG₁ * η - Δt * (γ * (D ^ 2 - Ds ^ 2) / (4 * D)) := by field_simp [hDG₁, hD]
  rw [hmul, sub_smul]; abel

/-! ### 4.1 Clamped Phase 2 Autonomous Flow via `ODE.boundedLipschitzFlow` -/

private noncomputable def phase2Lo (Ds : ℝ) : ℝ := if 0 < Ds then Ds / 2 else 1
private lemma phase2Lo_pos (Ds : ℝ) : 0 < phase2Lo Ds := by
  dsimp [phase2Lo]; split_ifs with h <;> linarith
private noncomputable def phase2Hi (Ds Dinit : ℝ) : ℝ := max (phase2Lo Ds) (max Ds Dinit + 1)
private noncomputable def phase2ClampD (Ds Dinit D : ℝ) : ℝ :=
  max (phase2Lo Ds) (min (phase2Hi Ds Dinit) D)
private lemma phase2ClampD_bounds (Ds Dinit D : ℝ) :
    phase2Lo Ds ≤ phase2ClampD Ds Dinit D ∧ phase2ClampD Ds Dinit D ≤ phase2Hi Ds Dinit :=
  ⟨le_max_left _ _, max_le (le_max_left _ _) (min_le_left _ _)⟩
private lemma phase2ClampD_eq_self {Ds Dinit D : ℝ} (hDs : 0 < Ds)
    (hlo : Ds / 2 ≤ D) (hhi : D ≤ max Ds Dinit + 1) : phase2ClampD Ds Dinit D = D := by
  have hlo_eq : phase2Lo Ds = Ds / 2 := by simp [phase2Lo, hDs]
  rw [phase2ClampD, phase2Hi, min_eq_right (hhi.trans (le_max_right _ _)), hlo_eq,
    max_eq_right hlo]
private lemma abs_phase2ClampD_sub_le (Ds Dinit D₁ D₂ : ℝ) :
    |phase2ClampD Ds Dinit D₁ - phase2ClampD Ds Dinit D₂| ≤ |D₁ - D₂| := by
  dsimp only [phase2ClampD]
  simpa [Real.dist_eq] using
    ((LipschitzWith.id.const_min (phase2Hi Ds Dinit)).const_max (phase2Lo Ds)).dist_le_mul D₁ D₂

private lemma abs_exp_min_zero_sub_le (a b : ℝ) :
    |Real.exp (min 0 a) - Real.exp (min 0 b)| ≤ |a - b| := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.exp) (f' := Real.exp) (s := Iic (0 : ℝ)) (C := 1)
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt)
    (fun u hu ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]; exact Real.exp_le_one_iff.mpr hu)
    (convex_Iic 0) (min_le_left 0 b) (min_le_left 0 a)
  simp only [Real.norm_eq_abs, one_mul] at hmv
  have hmin : |min 0 a - min 0 b| ≤ |a - b| := by
    simpa [Real.dist_eq] using (LipschitzWith.id.const_min (0 : ℝ)).dist_le_mul a b
  exact hmv.trans hmin

private noncomputable def phase2ScalarRHS (γ Ds Dinit DG₂ kp₂ τ D : ℝ) : ℝ :=
  let w := phase2ClampD Ds Dinit D;
  -γ * (w ^ 2 - Ds ^ 2) / (4 * w) - kp₂ * DG₂ * Real.exp (min 0 (-kp₂ * τ))
private lemma phase2ScalarRHS_eq (γ Ds Dinit DG₂ kp₂ τ D : ℝ) :
    phase2ScalarRHS γ Ds Dinit DG₂ kp₂ τ D =
      -(γ / 4) * phase2ClampD Ds Dinit D + (γ * Ds ^ 2 / 4) / phase2ClampD Ds Dinit D -
        kp₂ * DG₂ * Real.exp (min 0 (-kp₂ * τ)) := by
  dsimp only [phase2ScalarRHS]
  have hw := lt_of_lt_of_le (phase2Lo_pos Ds) (phase2ClampD_bounds Ds Dinit D).1
  field_simp [hw.ne']; ring
private lemma abs_add_sub_le_three (a b c : ℝ) : |a + b - c| ≤ |a| + |b| + |c| :=
  (abs_sub (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)

private lemma abs_phase2ScalarRHS_sub_le (γ Ds Dinit DG₂ kp₂ τ₁ τ₂ D₁ D₂ : ℝ) :
    |phase2ScalarRHS γ Ds Dinit DG₂ kp₂ τ₁ D₁ - phase2ScalarRHS γ Ds Dinit DG₂ kp₂ τ₂ D₂| ≤
      (|γ| / 4 + (|γ| * Ds ^ 2 / 4) / phase2Lo Ds ^ 2) * |D₁ - D₂| +
        (|kp₂ * DG₂| * |kp₂|) * |τ₁ - τ₂| := by
  rw [phase2ScalarRHS_eq, phase2ScalarRHS_eq]
  set lo := phase2Lo Ds; have hlo : 0 < lo := phase2Lo_pos Ds
  set w₁ := phase2ClampD Ds Dinit D₁; set w₂ := phase2ClampD Ds Dinit D₂
  have hw₁ : lo ≤ w₁ := (phase2ClampD_bounds Ds Dinit D₁).1
  have hw₂ : lo ≤ w₂ := (phase2ClampD_bounds Ds Dinit D₂).1
  have hw₁_pos : 0 < w₁ := lt_of_lt_of_le hlo hw₁; have hw₂_pos : 0 < w₂ := lt_of_lt_of_le hlo hw₂
  have hw_diff : |w₁ - w₂| ≤ |D₁ - D₂| := abs_phase2ClampD_sub_le Ds Dinit D₁ D₂
  have hinv : |1 / w₁ - 1 / w₂| ≤ |D₁ - D₂| / lo ^ 2 := by
    have hsub : 1 / w₁ - 1 / w₂ = (w₂ - w₁) / (w₁ * w₂) := by field_simp [hw₁_pos.ne', hw₂_pos.ne']
    rw [hsub, abs_div, abs_sub_comm, abs_of_pos (mul_pos hw₁_pos hw₂_pos)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)).trans
      (div_le_div_of_nonneg_right hw_diff (by positivity))
  have hexp_diff :
      |Real.exp (min 0 (-kp₂ * τ₁)) - Real.exp (min 0 (-kp₂ * τ₂))| ≤ |kp₂| * |τ₁ - τ₂| :=
    (abs_exp_min_zero_sub_le _ _).trans_eq (by
      rw [show -kp₂ * τ₁ - (-kp₂ * τ₂) = -kp₂ * (τ₁ - τ₂) by ring, abs_mul, abs_neg])
  have hsplit :
      (-(γ / 4) * w₁ + (γ * Ds ^ 2 / 4) / w₁ - kp₂ * DG₂ * Real.exp (min 0 (-kp₂ * τ₁))) -
        (-(γ / 4) * w₂ + (γ * Ds ^ 2 / 4) / w₂ - kp₂ * DG₂ * Real.exp (min 0 (-kp₂ * τ₂))) =
      (-(γ / 4)) * (w₁ - w₂) + (γ * Ds ^ 2 / 4) * (1 / w₁ - 1 / w₂) -
        (kp₂ * DG₂) * (Real.exp (min 0 (-kp₂ * τ₁)) - Real.exp (min 0 (-kp₂ * τ₂))) := by ring
  rw [hsplit]
  have h1 : |(-(γ / 4)) * (w₁ - w₂)| ≤ (|γ| / 4) * |D₁ - D₂| := by
    rw [abs_mul, abs_neg, abs_div, show |(4 : ℝ)| = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left hw_diff (by positivity)
  have h2 : |(γ * Ds ^ 2 / 4) * (1 / w₁ - 1 / w₂)| ≤ ((|γ| * Ds ^ 2 / 4) / lo ^ 2) * |D₁ - D₂| := by
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg Ds), show |(4 : ℝ)| = 4 by norm_num]
    exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring)
  have h3 : |(kp₂ * DG₂) * (Real.exp (min 0 (-kp₂ * τ₁)) - Real.exp (min 0 (-kp₂ * τ₂)))| ≤
      (|kp₂ * DG₂| * |kp₂|) * |τ₁ - τ₂| := by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hexp_diff (abs_nonneg _)
  have htri := abs_add_sub_le_three ((-(γ / 4)) * (w₁ - w₂)) ((γ * Ds ^ 2 / 4) * (1 / w₁ - 1 / w₂))
    ((kp₂ * DG₂) * (Real.exp (min 0 (-kp₂ * τ₁)) - Real.exp (min 0 (-kp₂ * τ₂))))
  linarith

private noncomputable def phase2VecField (γ Ds Dinit DG₂ kp₂ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![1, phase2ScalarRHS γ Ds Dinit DG₂ kp₂ (x 0) (x 1)]

private lemma phase2VecField_ball_lipschitz (γ Ds Dinit DG₂ kp₂ : ℝ) :
    ∀ x, ∃ r > 0, ∃ L : ℝ≥0,
      LipschitzOnWith L (phase2VecField γ Ds Dinit DG₂ kp₂) (Metric.ball x r) := by
  have hlo : 0 < phase2Lo Ds := phase2Lo_pos Ds
  let C_D : ℝ := |γ| / 4 + (|γ| * Ds ^ 2 / 4) / phase2Lo Ds ^ 2
  let C_t : ℝ := |kp₂ * DG₂| * |kp₂|
  let L : ℝ≥0 := ⟨C_D + C_t, by positivity⟩
  have hlip : LipschitzWith L (phase2VecField γ Ds Dinit DG₂ kp₂) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_pi_le_iff (by positivity)]; intro i; fin_cases i
    · change dist (1 : ℝ) 1 ≤ (L : ℝ) * dist x y; rw [dist_self]; positivity
    · rw [Fin.mk_one, Real.dist_eq]
      have hd0 : |x 0 - y 0| ≤ dist x y := Real.dist_eq (x 0) (y 0) ▸ dist_le_pi_dist x y 0
      have hd1 : |x 1 - y 1| ≤ dist x y := Real.dist_eq (x 1) (y 1) ▸ dist_le_pi_dist x y 1
      have hb : |phase2ScalarRHS γ Ds Dinit DG₂ kp₂ (x 0) (x 1) -
          phase2ScalarRHS γ Ds Dinit DG₂ kp₂ (y 0) (y 1)| ≤
          C_D * |x 1 - y 1| + C_t * |x 0 - y 0| :=
        abs_phase2ScalarRHS_sub_le γ Ds Dinit DG₂ kp₂ (x 0) (y 0) (x 1) (y 1)
      have hCD : 0 ≤ C_D := by positivity
      have hCt : 0 ≤ C_t := by positivity
      change |phase2ScalarRHS γ Ds Dinit DG₂ kp₂ (x 0) (x 1) -
        phase2ScalarRHS γ Ds Dinit DG₂ kp₂ (y 0) (y 1)| ≤ (C_D + C_t) * dist x y
      nlinarith
  exact fun _ ↦ ⟨1, zero_lt_one, L, hlip.lipschitzOnWith⟩

private lemma phase2VecField_bounded (γ Ds Dinit DG₂ kp₂ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖phase2VecField γ Ds Dinit DG₂ kp₂ x‖ ≤ M := by
  let lo := phase2Lo Ds; let hi := phase2Hi Ds Dinit
  have hlo : 0 < lo := phase2Lo_pos Ds; have hhi : 0 < hi := lt_of_lt_of_le hlo (le_max_left _ _)
  let M : ℝ := 1 + (|γ| / 4) * hi + (|γ| * Ds ^ 2 / 4) / lo + |kp₂ * DG₂|
  have h1_nn : 0 ≤ (|γ| / 4) * hi := by positivity
  have h2_nn : 0 ≤ (|γ| * Ds ^ 2 / 4) / lo := by positivity
  have hM0 : 0 ≤ M := by dsimp [M]; linarith [abs_nonneg (kp₂ * DG₂)]
  refine ⟨M, hM0, fun x ↦ (pi_norm_le_iff_of_nonneg hM0).mpr fun i ↦ ?_⟩
  fin_cases i
  · change ‖(1 : ℝ)‖ ≤ M; rw [Real.norm_eq_abs, abs_one]; dsimp [M]
    linarith [abs_nonneg (kp₂ * DG₂)]
  · rw [Fin.mk_one, Real.norm_eq_abs]; change |phase2ScalarRHS γ Ds Dinit DG₂ kp₂ (x 0) (x 1)| ≤ M
    rw [phase2ScalarRHS_eq]; set w := phase2ClampD Ds Dinit (x 1)
    have hw_lo : lo ≤ w := (phase2ClampD_bounds Ds Dinit (x 1)).1
    have hw_hi : w ≤ hi := (phase2ClampD_bounds Ds Dinit (x 1)).2
    have hw_pos : 0 < w := lt_of_lt_of_le hlo hw_lo
    have h1 : |-(γ / 4) * w| ≤ (|γ| / 4) * hi := by
      rw [abs_mul, abs_neg, abs_div, show |(4 : ℝ)| = 4 by norm_num, abs_of_pos hw_pos]
      exact mul_le_mul_of_nonneg_left hw_hi (by positivity)
    have h2 : |(γ * Ds ^ 2 / 4) / w| ≤ (|γ| * Ds ^ 2 / 4) / lo := by
      rw [abs_div, abs_div, abs_mul, abs_of_nonneg (sq_nonneg Ds), show |(4 : ℝ)| = 4 by norm_num,
        abs_of_pos hw_pos]
      exact div_le_div_of_nonneg_left (by positivity) hlo hw_lo
    have h3 : |kp₂ * DG₂ * Real.exp (min 0 (-kp₂ * x 0))| ≤ |kp₂ * DG₂| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (min_le_left _ _))
    have htri := abs_add_sub_le_three (-(γ / 4) * w) ((γ * Ds ^ 2 / 4) / w)
      (kp₂ * DG₂ * Real.exp (min 0 (-kp₂ * x 0)))
    dsimp [M]; linarith

private noncomputable def phase2Flow (γ Ds Dinit DG₂ kp₂ t₁ Dt₁ s : ℝ) : Fin 2 → ℝ :=
  ODE.boundedLipschitzFlow (phase2VecField γ Ds Dinit DG₂ kp₂)
    (phase2VecField_ball_lipschitz γ Ds Dinit DG₂ kp₂)
    (phase2VecField_bounded γ Ds Dinit DG₂ kp₂) ![t₁, Dt₁] s
private lemma phase2Flow_zero_coord (γ Ds Dinit DG₂ kp₂ t₁ Dt₁ s : ℝ) :
    phase2Flow γ Ds Dinit DG₂ kp₂ t₁ Dt₁ s 0 = t₁ + s := by
  let g : ℝ → ℝ := fun r ↦ phase2Flow γ Ds Dinit DG₂ kp₂ t₁ Dt₁ r 0 - (t₁ + r)
  have hg_deriv : ∀ r : ℝ, HasDerivAt g 0 r := fun r ↦ by
    have hflow := ODE.hasDerivAt_boundedLipschitzFlow (phase2VecField γ Ds Dinit DG₂ kp₂)
      (phase2VecField_ball_lipschitz γ Ds Dinit DG₂ kp₂)
      (phase2VecField_bounded γ Ds Dinit DG₂ kp₂) ![t₁, Dt₁] r
    have h0 : HasDerivAt (fun u ↦ phase2Flow γ Ds Dinit DG₂ kp₂ t₁ Dt₁ u 0) 1 r :=
      (hasDerivAt_pi.mp hflow) 0
    exact (h0.sub ((hasDerivAt_id' r).const_add t₁)).congr_deriv (sub_self 1)
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hg_deriv r).differentiableAt)
    (fun r ↦ (hg_deriv r).deriv) s 0
  have hg0 : g 0 = 0 := by simp [g, phase2Flow]
  linarith [hconst.trans hg0]

/-- Concrete Phase 2 inter-robot distance trajectory $D(t)$ via `ODE.boundedLipschitzFlow`. -/
noncomputable def twoRobotPhase2Dist (γ Ds Dinit DG₂ kp₂ t₁ Dt₁ t : ℝ) : ℝ :=
  phase2Flow γ Ds Dinit DG₂ kp₂ t₁ Dt₁ (t - t₁) 1
@[simp] theorem twoRobotPhase2Dist_self (γ Ds Dinit DG₂ kp₂ t₁ Dt₁ : ℝ) :
    twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁ t₁ = Dt₁ := by
  change phase2Flow γ Ds Dinit DG₂ kp₂ t₁ Dt₁ (t₁ - t₁) 1 = Dt₁; simp [phase2Flow]

private lemma hasDerivAt_twoRobotPhase2Dist_clamped (γ Ds Dinit DG₂ kp₂ t₁ Dt₁ t : ℝ) :
    HasDerivAt (twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁)
      (phase2ScalarRHS γ Ds Dinit DG₂ kp₂ t
        (twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁ t)) t := by
  have hflow := ODE.hasDerivAt_boundedLipschitzFlow (phase2VecField γ Ds Dinit DG₂ kp₂)
    (phase2VecField_ball_lipschitz γ Ds Dinit DG₂ kp₂)
    (phase2VecField_bounded γ Ds Dinit DG₂ kp₂) ![t₁, Dt₁] (t - t₁)
  have h1 := ((hasDerivAt_pi.mp hflow) 1).scomp t ((hasDerivAt_id' t).sub_const t₁)
  have h0_t : ODE.boundedLipschitzFlow (phase2VecField γ Ds Dinit DG₂ kp₂)
      (phase2VecField_ball_lipschitz γ Ds Dinit DG₂ kp₂)
      (phase2VecField_bounded γ Ds Dinit DG₂ kp₂) ![t₁, Dt₁] (t - t₁) 0 = t := by
    change phase2Flow γ Ds Dinit DG₂ kp₂ t₁ Dt₁ (t - t₁) 0 = t; rw [phase2Flow_zero_coord]; ring
  change HasDerivAt
    (fun x ↦ ODE.boundedLipschitzFlow (phase2VecField γ Ds Dinit DG₂ kp₂)
      (phase2VecField_ball_lipschitz γ Ds Dinit DG₂ kp₂)
      (phase2VecField_bounded γ Ds Dinit DG₂ kp₂) ![t₁, Dt₁] (x - t₁) 1) _ t
  simpa only [twoRobotPhase2Dist, phase2Flow, Function.comp_def, one_smul, phase2VecField,
    Matrix.cons_val_one, Matrix.cons_val_zero, h0_t] using h1

theorem continuous_twoRobotPhase2Dist (γ Ds Dinit DG₂ kp₂ t₁ Dt₁ : ℝ) :
    Continuous (twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_twoRobotPhase2Dist_clamped γ Ds Dinit DG₂ kp₂ t₁ Dt₁ t).continuousAt

/-- Forward upper bound $D(t) \le D_{t_1}$ for $t \ge t_1$ when $D_{t_1} \ge D_s$. -/
theorem twoRobotPhase2Dist_le_init {γ Ds Dinit DG₂ kp₂ t₁ Dt₁ : ℝ}
    (hγ : 0 < γ) (hDs : 0 < Ds) (hDG₂ : 0 ≤ DG₂) (hkp₂ : 0 ≤ kp₂) (hDt₁ : Ds ≤ Dt₁)
    {t : ℝ} (ht : t₁ ≤ t) : twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁ t ≤ Dt₁ := by
  let y : ℝ → ℝ := fun s ↦ twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁ (t₁ + s)
  let y' : ℝ → ℝ := fun s ↦ phase2ScalarRHS γ Ds Dinit DG₂ kp₂ (t₁ + s) (y s)
  have hy_deriv : ∀ s : ℝ, HasDerivAt y (y' s) s := fun s ↦ by
    simpa only [y, y', Function.comp_def, one_smul] using
      (hasDerivAt_twoRobotPhase2Dist_clamped γ Ds Dinit DG₂ kp₂ t₁ Dt₁ (t₁ + s)).scomp s
        ((hasDerivAt_id' s).const_add t₁)
  have hle := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (y := y) (y' := y') (B := Dt₁)
    (fun s _ ↦ (hy_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hy_deriv s).hasDerivWithinAt) (by simp [y])
    (fun s _ hgt ↦ by
      dsimp only [y', phase2ScalarRHS]; set w := phase2ClampD Ds Dinit (y s)
      have hw_ge_Ds : Ds ≤ w :=
        (le_min ((le_max_left Ds Dinit).trans
          ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)))
          (hDt₁.trans hgt.le)).trans (le_max_right _ _)
      have hw_pos : 0 < w := lt_of_lt_of_le hDs hw_ge_Ds
      have hsq : 0 ≤ w ^ 2 - Ds ^ 2 := sub_nonneg.mpr (sq_le_sq₀ hDs.le hw_pos.le |>.mpr hw_ge_Ds)
      have h1 : -γ * (w ^ 2 - Ds ^ 2) / (4 * w) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
      have h2 : 0 ≤ kp₂ * DG₂ * Real.exp (min 0 (-kp₂ * (t₁ + s))) := by positivity
      linarith) (t - t₁) (sub_nonneg.mpr ht)
  simpa [y] using hle

/-- Unclamped Phase 2 scalar ODE satisfied whenever $t \ge t_1 \ge 0$ and $D(t) \ge D_s$. -/
theorem hasDerivAt_twoRobotPhase2Dist {γ Ds Dinit DG₂ kp₂ t₁ Dt₁ t : ℝ}
    (hγ : 0 < γ) (hDs : 0 < Ds) (hDG₂ : 0 ≤ DG₂) (hkp₂ : 0 ≤ kp₂) (ht₁ : 0 ≤ t₁)
    (hDt₁_lo : Ds ≤ Dt₁) (hDt₁_hi : Dt₁ ≤ max Ds Dinit + 1)
    (ht : t₁ ≤ t) (hDt : Ds ≤ twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁ t) :
    let D := twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁
    HasDerivAt D (-γ * (D t ^ 2 - Ds ^ 2) / (4 * D t) - kp₂ * DG₂ * Real.exp (-kp₂ * t)) t := by
  have hhi :=
    (twoRobotPhase2Dist_le_init (Dinit := Dinit) hγ hDs hDG₂ hkp₂ hDt₁_lo ht).trans hDt₁_hi
  have hw := phase2ClampD_eq_self hDs ((by linarith : Ds / 2 ≤ Ds).trans hDt) hhi
  have hu : min 0 (-kp₂ * t) = -kp₂ * t := min_eq_right (by nlinarith)
  have hd := hasDerivAt_twoRobotPhase2Dist_clamped γ Ds Dinit DG₂ kp₂ t₁ Dt₁ t
  dsimp only [phase2ScalarRHS] at hd; rwa [hw, hu] at hd

/-- Phase 2 termination time $t_2 = \inf\{t \ge t_1 \mid D(t) \le \beta^2_+(t)\}$. -/
noncomputable def twoRobotPhase2EndTime (γ Ds Dinit DG₂ kp₂ t₁ Dt₁ : ℝ) : ℝ :=
  sInf {t : ℝ | t₁ ≤ t ∧
    twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁ t ≤ twoRobotCritDistTime γ Ds DG₂ kp₂ t}
theorem twoRobotPhase2EndTime_def (γ Ds Dinit DG₂ kp₂ t₁ Dt₁ : ℝ) :
    twoRobotPhase2EndTime γ Ds Dinit DG₂ kp₂ t₁ Dt₁ =
      sInf {t : ℝ | t₁ ≤ t ∧
        twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁ t ≤ twoRobotCritDistTime γ Ds DG₂ kp₂ t} := by
  rfl

/-- Robot 2's Phase 2 position trajectory $\boldsymbol{p}_2(t)$. -/
noncomputable def twoRobotPhase2Pos2 (p₀ : Vec2) (Dinit DG₂ kp₂ α t : ℝ) : Vec2 :=
  twoRobotPhase1Pos2 p₀ Dinit DG₂ kp₂ α t
theorem twoRobotPhase2Pos2_def (p₀ : Vec2) (Dinit DG₂ kp₂ α t : ℝ) :
    twoRobotPhase2Pos2 p₀ Dinit DG₂ kp₂ α t = twoRobotPhase1Pos2 p₀ Dinit DG₂ kp₂ α t := by rfl

/-- Robot 1's Phase 2 position trajectory $\boldsymbol{p}_1(t) = \boldsymbol{p}_2(t) -
D(t)\hat{\boldsymbol{e}}_\alpha$. -/
noncomputable def twoRobotPhase2Pos1 (p₀ : Vec2) (γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ t : ℝ) : Vec2 :=
  twoRobotPhase2Pos2 p₀ Dinit DG₂ kp₂ α t -
    twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁ t • unitDir α
theorem twoRobotPhase2Pos1_def (p₀ : Vec2) (γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ t : ℝ) :
    twoRobotPhase2Pos1 p₀ γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ t =
      twoRobotPhase2Pos2 p₀ Dinit DG₂ kp₂ α t -
        twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁ t • unitDir α := by rfl

/-- Joint Phase 2 configuration $(\boldsymbol{p}_1(t), \boldsymbol{p}_2(t))$. -/
noncomputable def twoRobotPhase2Config (p₀ : Vec2) (γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ t : ℝ) :
    Fin 2 → Vec2 :=
  ![twoRobotPhase2Pos1 p₀ γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ t, twoRobotPhase2Pos2 p₀ Dinit DG₂ kp₂ α t]
theorem twoRobotPhase2Config_def (p₀ : Vec2) (γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ t : ℝ) :
    twoRobotPhase2Config p₀ γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ t =
      ![twoRobotPhase2Pos1 p₀ γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ t,
        twoRobotPhase2Pos2 p₀ Dinit DG₂ kp₂ α t] := by rfl
@[simp] theorem twoRobotPhase2Config_zero_idx (p₀ : Vec2) (γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ t : ℝ) :
    twoRobotPhase2Config p₀ γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ t 0 =
      twoRobotPhase2Pos1 p₀ γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ t := by rfl
@[simp] theorem twoRobotPhase2Config_one_idx (p₀ : Vec2) (γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ t : ℝ) :
    twoRobotPhase2Config p₀ γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ t 1 =
      twoRobotPhase2Pos2 p₀ Dinit DG₂ kp₂ α t := by rfl
@[simp] theorem relPos_twoRobotPhase2Pos2_twoRobotPhase2Pos1 (p₀ : Vec2)
    (γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ t : ℝ) :
    relPos (twoRobotPhase2Pos2 p₀ Dinit DG₂ kp₂ α t)
        (twoRobotPhase2Pos1 p₀ γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ t) =
      twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁ t • unitDir α := by
  rw [relPos_def, twoRobotPhase2Pos1_def, sub_sub_cancel]

/-- Matching of Phase 1 and Phase 2 joint configurations at $t = t_1$. -/
theorem twoRobotPhase2Config_at_t1 (p₀ : Vec2) (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t₁ : ℝ) :
    twoRobotPhase2Config p₀ γ Ds Dinit DG₂ kp₂ α t₁
        (twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ t₁) t₁ =
      twoRobotPhase1Config p₀ Dinit DG₁ DG₂ kp₁ kp₂ α t₁ := by
  funext i; fin_cases i
  · rw [Fin.zero_eta, twoRobotPhase2Config_zero_idx, twoRobotPhase1Config_zero_idx,
      twoRobotPhase2Pos1_def, twoRobotPhase2Pos2_def, twoRobotPhase2Dist_self]
    have hrel := relPos_twoRobotPhase1Pos2_twoRobotPhase1Pos1 p₀ Dinit DG₁ DG₂ kp₁ kp₂ α t₁
    rw [relPos_def] at hrel; rw [← hrel, sub_sub_cancel]
  · rfl

private lemma twoRobotPhase2EndTime_spec {γ Ds Dinit DG₂ kp₂ t₁ Dt₁ : ℝ}
    (hγ : 0 < γ) (hDs : 0 < Ds) (hDG₂ : Dinit < DG₂) (hDG₂_pos : 0 < DG₂) (hkp₂ : 0 < kp₂)
    (ht₁ : 0 ≤ t₁) (hDt₁_gt : twoRobotCritDistTime γ Ds DG₂ kp₂ t₁ < Dt₁)
    (hDt₁_hi : Dt₁ ≤ max Ds Dinit + 1)
    (hDt₁_bound : Dt₁ ≤ Dinit - DG₂ * (1 - Real.exp (-kp₂ * t₁))) :
    let D := twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁
    let t₂ := twoRobotPhase2EndTime γ Ds Dinit DG₂ kp₂ t₁ Dt₁
    t₁ < t₂ ∧ D t₂ = twoRobotCritDistTime γ Ds DG₂ kp₂ t₂ ∧ Ds < D t₂ ∧
      (∀ t ∈ Icc t₁ t₂,
        HasDerivAt D (-γ * (D t ^ 2 - Ds ^ 2) / (4 * D t) - kp₂ * DG₂ * Real.exp (-kp₂ * t)) t) ∧
      StrictAntiOn D (Icc t₁ t₂) ∧
      (∀ t ∈ Ico t₁ t₂, twoRobotCritDistTime γ Ds DG₂ kp₂ t < D t) := by
  set D := twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁
  have hDt₁_Ds := lt_trans (twoRobotCritDistTime_gt_Ds hγ hDs.le hDG₂_pos hkp₂ t₁) hDt₁_gt
  have hD_cont : Continuous D := continuous_twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁
  have hD_ode : ∀ t ≥ t₁, Ds ≤ D t →
      HasDerivAt D (-γ * (D t ^ 2 - Ds ^ 2) / (4 * D t) - kp₂ * DG₂ * Real.exp (-kp₂ * t)) t :=
    fun _ ht hDt ↦
      hasDerivAt_twoRobotPhase2Dist hγ hDs hDG₂_pos.le hkp₂.le ht₁ hDt₁_Ds.le hDt₁_hi ht hDt
  have hex : ∃ T ≥ t₁, D T ≤ twoRobotCritDistTime γ Ds DG₂ kp₂ T := by
    by_contra hno; push Not at hno
    have hDs_all : ∀ t ≥ t₁, Ds < D t := fun t ht ↦
      lt_trans (twoRobotCritDistTime_gt_Ds hγ hDs.le hDG₂_pos hkp₂ t) (hno t ht)
    let hfun : ℝ → ℝ := fun t ↦ D t - DG₂ * Real.exp (-kp₂ * t)
    have hh_deriv : ∀ t ≥ t₁, HasDerivAt hfun (-γ * (D t ^ 2 - Ds ^ 2) / (4 * D t)) t := fun t ht ↦
      ((hD_ode t ht (hDs_all t ht).le).sub
        (((((hasDerivAt_id' t).const_mul (-kp₂)).congr_deriv (mul_one _)).exp.const_mul
          DG₂).congr_deriv (by ring : DG₂ * (Real.exp (-kp₂ * t) * -kp₂) =
            -(kp₂ * DG₂ * Real.exp (-kp₂ * t))))).congr_deriv (by ring)
    have hh_anti : AntitoneOn hfun (Ici t₁) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₁)
        (hD_cont.sub (by fun_prop)).continuousOn
        (fun t ht ↦ (hh_deriv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
      have hDt := hDs_all t (interior_subset ht); have hDt_pos : 0 < D t := lt_trans hDs hDt
      have hsq : 0 < D t ^ 2 - Ds ^ 2 := sub_pos.mpr (sq_lt_sq₀ hDs.le hDt_pos.le |>.mpr hDt)
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    have hlim : Tendsto (fun t ↦ Dinit - DG₂ + DG₂ * Real.exp (-kp₂ * t)) atTop
        (nhds (Dinit - DG₂ + DG₂ * 0)) :=
      tendsto_const_nhds.add ((tendsto_exp_neg_mul_atTop hkp₂).const_mul DG₂)
    rw [mul_zero, add_zero] at hlim
    obtain ⟨T, hTt₁, hTneg⟩ := ((eventually_ge_atTop t₁).and
      ((tendsto_order.mp hlim).2 0 (by linarith))).exists
    have hle := hh_anti (le_rfl : t₁ ∈ Ici t₁) hTt₁ hTt₁
    have hDt₁_self : D t₁ = Dt₁ := twoRobotPhase2Dist_self γ Ds Dinit DG₂ kp₂ t₁ Dt₁
    dsimp [hfun] at hle; linarith [hDs_all T hTt₁]
  obtain ⟨ht₁_lt, heq_t₂, hlt_before⟩ := sInf_crossing_spec hD_cont
    (continuous_twoRobotCritDistTime γ Ds DG₂ kp₂) (by simpa [D] using hDt₁_gt) hex
  set t₂ := twoRobotPhase2EndTime γ Ds Dinit DG₂ kp₂ t₁ Dt₁
  have hDs_t₂ : Ds < D t₂ := heq_t₂ ▸ twoRobotCritDistTime_gt_Ds hγ hDs.le hDG₂_pos hkp₂ t₂
  have hDs_Icc : ∀ t ∈ Icc t₁ t₂, Ds < D t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact hDs_t₂
    · exact lt_trans (twoRobotCritDistTime_gt_Ds hγ hDs.le hDG₂_pos hkp₂ t)
        (hlt_before t ⟨ht.1, hlt⟩)
  have hode_Icc : ∀ t ∈ Icc t₁ t₂,
      HasDerivAt D (-γ * (D t ^ 2 - Ds ^ 2) / (4 * D t) - kp₂ * DG₂ * Real.exp (-kp₂ * t)) t :=
    fun t ht ↦ hD_ode t ht.1 (hDs_Icc t ht).le
  have hanti : StrictAntiOn D (Icc t₁ t₂) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc t₁ t₂) hD_cont.continuousOn
      (fun t ht ↦ (hode_Icc t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have hDt := hDs_Icc t (interior_subset ht); have hDt_pos : 0 < D t := lt_trans hDs hDt
    have hsq : 0 < D t ^ 2 - Ds ^ 2 := sub_pos.mpr (sq_lt_sq₀ hDs.le hDt_pos.le |>.mpr hDt)
    have h1 : -γ * (D t ^ 2 - Ds ^ 2) / (4 * D t) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    have h2 : 0 < kp₂ * DG₂ * Real.exp (-kp₂ * t) := by positivity
    linarith
  exact ⟨ht₁_lt, heq_t₂, hDs_t₂, hode_Icc, hanti, hlt_before⟩

private lemma quadraticFlag_phase2_robot1_nonneg {γ Ds Dinit DG₁ DG₂ kp₁ kp₂ t₁ Dt₁ D_t t : ℝ}
    (hγ : 0 < γ) (hDs : 0 < Ds) (hkp₁ : 0 < kp₁) (hkp₁_lt : kp₁ < γ / 4)
    (hDG₂ : 0 < DG₂) (hkp₂ : 0 < kp₂) (ht : t₁ ≤ t) (hDt_pos : 0 < D_t) (hDt_le : D_t ≤ Dt₁)
    (hf1_t₁ : twoRobotQuadraticFlag γ Ds
      (DG₁ - Dinit + DG₂ * (1 - Real.exp (-kp₂ * t₁)) + Dt₁) kp₁ Dt₁ = 0) :
    0 ≤ twoRobotQuadraticFlag γ Ds
      (DG₁ - Dinit + DG₂ * (1 - Real.exp (-kp₂ * t)) + D_t) kp₁ D_t := by
  have hDt₁_pos : 0 < Dt₁ := lt_of_lt_of_le hDt_pos hDt_le
  have hq_t₁ : kp₁ * (DG₁ - Dinit + DG₂ * (1 - Real.exp (-kp₂ * t₁)) + Dt₁) -
      (γ / 4) * Dt₁ + (γ * Ds ^ 2 / 4) / Dt₁ = 0 := by
    rw [twoRobotQuadraticFlag_def] at hf1_t₁
    have hmul : Dt₁ * (kp₁ * (DG₁ - Dinit + DG₂ * (1 - Real.exp (-kp₂ * t₁)) + Dt₁) -
        (γ / 4) * Dt₁ + (γ * Ds ^ 2 / 4) / Dt₁) = 0 := by
      have hid : Dt₁ * (kp₁ * (DG₁ - Dinit + DG₂ * (1 - Real.exp (-kp₂ * t₁)) + Dt₁) -
          (γ / 4) * Dt₁ + (γ * Ds ^ 2 / 4) / Dt₁) =
          -(γ / 4) * Dt₁ ^ 2 +
            (DG₁ - Dinit + DG₂ * (1 - Real.exp (-kp₂ * t₁)) + Dt₁) * kp₁ * Dt₁ +
            (γ / 4) * Ds ^ 2 := by field_simp [hDt₁_pos.ne']; ring
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hDt₁_pos.ne'
  have hexp_le : Real.exp (-kp₂ * t) ≤ Real.exp (-kp₂ * t₁) := Real.exp_le_exp.mpr (by nlinarith)
  have hL_ge : DG₁ - Dinit + DG₂ * (1 - Real.exp (-kp₂ * t₁)) ≤
      DG₁ - Dinit + DG₂ * (1 - Real.exp (-kp₂ * t)) := by nlinarith
  have hlin_ge : kp₁ * (DG₁ - Dinit + DG₂ * (1 - Real.exp (-kp₂ * t₁)) + Dt₁) - (γ / 4) * Dt₁ ≤
      kp₁ * (DG₁ - Dinit + DG₂ * (1 - Real.exp (-kp₂ * t)) + D_t) - (γ / 4) * D_t := by nlinarith
  have hinv_ge : (γ * Ds ^ 2 / 4) / Dt₁ ≤ (γ * Ds ^ 2 / 4) / D_t :=
    div_le_div_of_nonneg_left (by positivity) hDt_pos hDt_le
  have hmul := mul_nonneg hDt_pos.le (by linarith :
    0 ≤ kp₁ * (DG₁ - Dinit + DG₂ * (1 - Real.exp (-kp₂ * t)) + D_t) -
      (γ / 4) * D_t + (γ * Ds ^ 2 / 4) / D_t)
  rw [twoRobotQuadraticFlag_def]
  have hexpand : D_t * (kp₁ * (DG₁ - Dinit + DG₂ * (1 - Real.exp (-kp₂ * t)) + D_t) -
      (γ / 4) * D_t + (γ * Ds ^ 2 / 4) / D_t) =
      -(γ / 4) * D_t ^ 2 + (DG₁ - Dinit + DG₂ * (1 - Real.exp (-kp₂ * t)) + D_t) * kp₁ * D_t +
        (γ / 4) * Ds ^ 2 := by field_simp [hDt_pos.ne']; ring
  linarith

/-- Concrete Phase 2 crossing-time and closed-loop CBF-QP analysis: starting at
$t_1 = \min(t_a, t_b) = t_a$ with $D_{t_1} = \beta^1_+(t_1) > \beta^2_+(t_1)$, the Phase 2
trajectory reaches $D(t_2) = \beta^2_+(t_2) > D_s$ at a finite time $t_2 > t_1$, satisfies the
Phase 2 ODEs, keeps robot 2's constraint inactive on $[t_1, t_2)$ and robot 1's active on
$[t_1, t_2]$, and satisfies `IsCBFQPOptimal` for both robots across $[t_1, t_2]$. -/
theorem twoRobot_lemma3 (p₀ : Vec2) {γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α : ℝ}
    (hγ : 0 < γ) (hDs : 0 < Ds) (hDG₁ : Dinit < DG₁) (hDG₂ : Dinit < DG₂)
    (hkp₁ : 0 < kp₁) (hkp₂ : 0 < kp₂) (hAss1_1 : twoRobotCritDist γ Ds DG₁ kp₁ < Dinit)
    (hAss1_2 : twoRobotCritDist γ Ds DG₂ kp₂ < twoRobotCritDist γ Ds DG₁ kp₁)
    (hβ_ta :
      twoRobotCritDistTime γ Ds DG₂ kp₂ (twoRobotCrossingTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DG₁ kp₁) <
        twoRobotCritDistTime γ Ds DG₁ kp₁
          (twoRobotCrossingTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DG₁ kp₁)) :
    let t₁ := twoRobotPhase1EndTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂
    let Dt₁ := twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ t₁
    let D := twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁
    let t₂ := twoRobotPhase2EndTime γ Ds Dinit DG₂ kp₂ t₁ Dt₁
    let p := twoRobotPhase2Config p₀ γ Ds Dinit DG₂ kp₂ α t₁ Dt₁
    let uHat₁ := fun t ↦ nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (p t 0)
    let uHat₂ := fun t ↦ nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (p t 1)
    let f₁ := fun t ↦ feasibilityFlag γ Ds (p t 0) (p t 1) (uHat₁ t)
    let f₂ := fun t ↦ feasibilityFlag γ Ds (p t 1) (p t 0) (uHat₂ t)
    t₁ < t₂ ∧ D t₂ = twoRobotCritDistTime γ Ds DG₂ kp₂ t₂ ∧ Ds < D t₂ ∧
      (∀ t ∈ Icc t₁ t₂,
        HasDerivAt D (-γ * (D t ^ 2 - Ds ^ 2) / (4 * D t) - kp₂ * DG₂ * Real.exp (-kp₂ * t)) t) ∧
      StrictAntiOn D (Icc t₁ t₂) ∧
      (∀ t ∈ Ico t₁ t₂, twoRobotCritDistTime γ Ds DG₂ kp₂ t < D t ∧ f₂ t < 0) ∧
      f₂ t₂ = 0 ∧ t₂ = sSup {t : ℝ | t₁ < t ∧ ∀ s ∈ Icc t₁ t, f₂ s < 0} ∧
      (∀ t ∈ Icc t₁ t₂,
        0 ≤ f₁ t ∧
          HasDerivAt (fun τ ↦ p τ 0)
            (singleConstraintControl γ Ds (p t 0) (p t 1) (uHat₁ t)) t ∧
          IsCBFQPOptimal γ Ds (p t) 0 (uHat₁ t)
            (singleConstraintControl γ Ds (p t 0) (p t 1) (uHat₁ t)) ∧
          HasDerivAt (fun τ ↦ p τ 1) (uHat₂ t) t ∧
          IsCBFQPOptimal γ Ds (p t) 1 (uHat₂ t) (uHat₂ t)) := by
  have hDinit_pos : 0 < Dinit := lt_trans (twoRobotCritDist_pos hDs DG₁ kp₁) hAss1_1
  have hDG₁_pos : 0 < DG₁ := lt_trans hDinit_pos hDG₁
  have hDG₂_pos : 0 < DG₂ := lt_trans hDinit_pos hDG₂
  have hDinit₂ : twoRobotCritDist γ Ds DG₂ kp₂ < Dinit := lt_trans hAss1_2 hAss1_1
  have hkp₁_lt := kp_lt_div_four_of_gt_twoRobotCritDist hγ hDs hkp₁ hDG₁.le hAss1_1
  obtain ⟨_, ht₁_eq_ta⟩ :=
    twoRobotPhase1EndTime_eq_crossingTime1 hγ hDs hDG₁ hDG₂ hkp₁ hkp₂ hAss1_1 hDinit₂ hβ_ta
  obtain ⟨hta_pos, hta_eq, _⟩ :=
    twoRobotCrossingTime_spec hγ hDs.le hDG₁ hDG₂_pos hkp₁ hkp₂ hDG₁_pos hkp₁ hAss1_1
  set t₁ := twoRobotPhase1EndTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂
  set Dt₁ := twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ t₁
  have ht₁_pos : 0 < t₁ := ht₁_eq_ta ▸ hta_pos
  have hDt₁_eq_crit1 : Dt₁ = twoRobotCritDistTime γ Ds DG₁ kp₁ t₁ := by
    dsimp [Dt₁]; rw [ht₁_eq_ta]; exact hta_eq
  have hDt₁_gt : twoRobotCritDistTime γ Ds DG₂ kp₂ t₁ < Dt₁ := by
    rw [hDt₁_eq_crit1, ht₁_eq_ta]; exact hβ_ta
  have hDt₁_hi : Dt₁ ≤ max Ds Dinit + 1 :=
    ((by simpa [Dt₁] using
      (strictAnti_twoRobotPhase1Dist Dinit hDG₁_pos hDG₂_pos hkp₁ hkp₂).antitone ht₁_pos.le :
        Dt₁ ≤ Dinit).trans (le_max_right Ds Dinit)).trans (by linarith)
  have hDt₁_bound : Dt₁ ≤ Dinit - DG₂ * (1 - Real.exp (-kp₂ * t₁)) := by
    dsimp [Dt₁]; rw [twoRobotPhase1Dist_def]
    have hexp_lt : Real.exp (-kp₁ * t₁) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    nlinarith
  obtain ⟨ht₁_lt_t₂, heq_t₂, hDs_t₂, hode_Icc, hanti, hlt_before⟩ :=
    twoRobotPhase2EndTime_spec hγ hDs hDG₂ hDG₂_pos hkp₂ ht₁_pos.le hDt₁_gt hDt₁_hi hDt₁_bound
  set D := twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁
  set t₂ := twoRobotPhase2EndTime γ Ds Dinit DG₂ kp₂ t₁ Dt₁
  let p := twoRobotPhase2Config p₀ γ Ds Dinit DG₂ kp₂ α t₁ Dt₁
  let uHat₁ := fun t ↦ nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (p t 0)
  let uHat₂ := fun t ↦ nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (p t 1)
  let f₁ := fun t ↦ feasibilityFlag γ Ds (p t 0) (p t 1) (uHat₁ t)
  let f₂ := fun t ↦ feasibilityFlag γ Ds (p t 1) (p t 0) (uHat₂ t)
  have hp1_col : ∀ t : ℝ,
      p t 0 = p₀ + (Dinit - DG₂ * (1 - Real.exp (-kp₂ * t)) - D t) • unitDir α := fun t ↦ by
    change twoRobotPhase2Pos1 p₀ γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ t = _
    rw [twoRobotPhase2Pos1_def, twoRobotPhase2Pos2_def, twoRobotPhase1Pos2_eq_add_smul]
    apply Vec2.ext <;> simp [D] <;> ring
  have hp2_col : ∀ t : ℝ,
      p t 1 = p₀ + (Dinit - DG₂ * (1 - Real.exp (-kp₂ * t))) • unitDir α := fun t ↦ by
    change twoRobotPhase2Pos2 p₀ Dinit DG₂ kp₂ α t = _
    rw [twoRobotPhase2Pos2_def, twoRobotPhase1Pos2_eq_add_smul]
  have hf1_eq : ∀ s : ℝ, f₁ s = twoRobotQuadraticFlag γ Ds
      (DG₁ - Dinit + DG₂ * (1 - Real.exp (-kp₂ * s)) + D s) kp₁ (D s) := fun s ↦ by
    dsimp only [f₁, uHat₁]; rw [hp1_col s, hp2_col s, feasibilityFlag_collinear_robot1]
    congr 1 <;> ring
  have hf2_eq : ∀ s : ℝ, f₂ s = twoRobotQuadraticFlag γ Ds
      (DG₂ * Real.exp (-kp₂ * s)) kp₂ (D s) := fun s ↦ by
    dsimp only [f₂, uHat₂]; rw [hp1_col s, hp2_col s, feasibilityFlag_collinear_robot2]
    congr 1 <;> ring
  have hinact : ∀ t ∈ Ico t₁ t₂, twoRobotCritDistTime γ Ds DG₂ kp₂ t < D t ∧ f₂ t < 0 :=
    fun t ht ↦ ⟨hlt_before t ht, by
      rw [hf2_eq t]; exact twoRobotQuadraticFlag_lt_zero_of_gt_critDist hγ hDs (hlt_before t ht)⟩
  have hact_t₂ : f₂ t₂ = 0 := by
    rw [hf2_eq t₂, heq_t₂, twoRobotCritDistTime_def, twoRobotQuadraticFlag_twoRobotCritDist hγ.ne']
  have hsup : t₂ = sSup {t : ℝ | t₁ < t ∧ ∀ s ∈ Icc t₁ t, f₂ s < 0} :=
    sSup_inact_eq ht₁_lt_t₂ (fun t ht ↦ (hinact t ht).2) (by rw [hact_t₂]; exact lt_irrefl 0)
  have hf1_t₁ : twoRobotQuadraticFlag γ Ds
      (DG₁ - Dinit + DG₂ * (1 - Real.exp (-kp₂ * t₁)) + Dt₁) kp₁ Dt₁ = 0 := by
    have hEq : DG₁ - Dinit + DG₂ * (1 - Real.exp (-kp₂ * t₁)) + Dt₁ =
        DG₁ * Real.exp (-kp₁ * t₁) := by dsimp [Dt₁]; rw [twoRobotPhase1Dist_def]; ring
    rw [hEq, hDt₁_eq_crit1, twoRobotCritDistTime_def,
      twoRobotQuadraticFlag_twoRobotCritDist hγ.ne']
  refine ⟨ht₁_lt_t₂, heq_t₂, hDs_t₂, hode_Icc, hanti, hinact, hact_t₂, hsup, fun t ht ↦ ?_⟩
  have hDt_pos : 0 < D t :=
    lt_trans hDs (lt_of_lt_of_le hDs_t₂ (hanti.antitoneOn ht ⟨ht₁_lt_t₂.le, le_rfl⟩ ht.2))
  have hDt_le : D t ≤ Dt₁ := by simpa [D] using hanti.antitoneOn ⟨le_rfl, ht₁_lt_t₂.le⟩ ht ht.1
  have hf1_nonneg : 0 ≤ f₁ t := hf1_eq t ▸
    quadraticFlag_phase2_robot1_nonneg hγ hDs hkp₁ hkp₁_lt hDG₂_pos hkp₂ ht.1 hDt_pos hDt_le hf1_t₁
  have hs_lt : Dinit - DG₂ * (1 - Real.exp (-kp₂ * t)) - D t <
      Dinit - DG₂ * (1 - Real.exp (-kp₂ * t)) := by linarith
  have hne01 : p t 0 ≠ p t 1 := by rw [hp1_col t, hp2_col t]; exact collinear_pos_ne p₀ hs_lt.ne α
  have hopt1 := isCBFQPOptimal_two_singleConstraint (γ := γ) (Ds := Ds)
    (by decide : (1 : Fin 2) ≠ 0) hne01 (uHat₁ t)
  have hctrl1 : singleConstraintControl γ Ds (p t 0) (p t 1) (uHat₁ t) =
      (γ * (D t ^ 2 - Ds ^ 2) / (4 * D t)) • unitDir α := by
    rw [singleConstraintControl_eq_add_perp_par hf1_nonneg]
    have hrel_t : relPos (p t 1) (p t 0) = D t • unitDir α :=
      relPos_twoRobotPhase2Pos2_twoRobotPhase2Pos1 p₀ γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ t
    have hp1_eta : p t 0 = twoRobotGoal1 p₀ DG₁ α -
        (DG₁ * ((DG₁ - Dinit + DG₂ * (1 - Real.exp (-kp₂ * t)) + D t) / DG₁)) • unitDir α := by
      rw [mul_div_cancel₀ _ hDG₁_pos.ne', hp1_col t, twoRobotGoal1_def, twoRobotInitPos1_def]
      apply Vec2.ext <;> simp <;> ring
    rw [twoRobotActivePerpVel_eq_zero_of_collinear (twoRobotGoal1 p₀ DG₁ α) (p t 0) (p t 1)
        hDt_pos.ne' hp1_eta hrel_t,
      zero_add, twoRobotActiveParVel_eq_of_collinear γ Ds (p t 0) (p t 1) hDt_pos.ne' hrel_t]
  have hp2_deriv : HasDerivAt (fun τ ↦ p τ 1) (uHat₂ t) t :=
    hasDerivAt_twoRobotPhase1Pos2 p₀ Dinit DG₂ kp₂ α t
  have hp1_deriv :
      HasDerivAt (fun τ ↦ p τ 0) (singleConstraintControl γ Ds (p t 0) (p t 1) (uHat₁ t)) t := by
    rw [hctrl1]
    have hu2_eq : uHat₂ t = -(kp₂ * DG₂ * Real.exp (-kp₂ * t)) • unitDir α :=
      nominalControl_twoRobotPhase1Pos2 p₀ Dinit DG₂ kp₂ α t
    exact (hp2_deriv.sub ((hode_Icc t ht).smul_const (unitDir α))).congr_deriv (by
      rw [hu2_eq]; apply Vec2.ext <;> simp <;> ring)
  have hf2_le : f₂ t ≤ 0 := by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt <;>
      [exact hact_t₂.le; exact (hinact t ⟨ht.1, hlt⟩).2.le]
  have hopt2 : IsCBFQPOptimal γ Ds (p t) 1 (uHat₂ t) (uHat₂ t) :=
    isCBFQPOptimal_self_of_feasible (isCBFQPFeasible_iff.mpr fun j hj ↦ by
      fin_cases j <;>
        [exact (feasibilityFlag_le_zero_iff _ _ _ _ _).mp hf2_le; exact absurd rfl hj])
  exact ⟨hf1_nonneg, hp1_deriv, hopt1, hp2_deriv, hopt2⟩

end Papers.arxiv_2206_01781
