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

public import PaperLib.Analysis.ODE.BoundedLipschitzFlow
public import Papers.arxiv_2206_01781.Basic
import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue

/-!
# Closed-Loop Deadlock Analysis for Three Robots

Formalizes Section 4.2 (`\label{threerobotdeadlock}`) and Appendix A.2
(`\label{lemma5_appendix}`–`\label{lemma8_appendix}`) of Grover, Liu, and Sycara, *"The Before,
During and After of Multi-Robot Deadlock"* (`arXiv:2206.01781v1`).
- Section 1: `threeRobotInitConfig`, `threeRobotCentroid`, `threeRobotGoalConfig`
  (`\label{initial_positions_three_robots}`, `\label{goal_positions_three_robots}`).
- Section 2: `threeRobotCritDist`, `threeRobotCritDistTime`, `threeRobotQuadraticFlag`,
  `threeRobot_lemma5` (`\label{crit3}`, `\label{crit3_app}`, `\label{parabola2}`, `\label{beta3}`,
  `\label{lemma5}`, `\label{lemma5_appendix}`).
- Section 3: `threeRobotPhase1Pos`, `threeRobotPhase1Dist`, `threeRobot_lemma6`,
  `threeRobotPhase1EndTime`, `threeRobot_lemma7` (`\label{threerobotpositions}`, `\label{lemma6}`,
  `\label{lemma6_appendix}`, `\label{sidelength}`, `\label{parallel}`,
  `\label{positionsasafunctionoftimethree}`, `\label{Dtilde}`, `\label{lemma7}`,
  `\label{lemma7_appendix}`).
- Section 4: `threeRobotPhase2Dist`, `threeRobotPhase2Pos`, `threeRobotDeadlockConfig`,
  `isCBFKKT_threeRobotPhase2Pos`, `isCBFQPOptimal_threeRobotPhase2Pos`, `threeRobot_lemma8`
  (`\label{threecontrolopt}`, `\label{initialpositions_attina2}`, `\label{deadlock_12_rhs1}`,
  `\label{deadlock_12_rhs2}`, `\label{dtsolution}`, `\label{lemma8}`, `\label{lemma8_appendix}`).
- Section 5: `threeRobotClosedLoopDist`, `threeRobotClosedLoopConfig`, `threeRobotClosedLoopVel`,
  `threeRobot_theorem2`, `threeRobotClosedLoopConfig_eq_twoPhase`, `threeRobot_theorem2_nonvacuous`
  (`\label{ass3}`, `\label{ass4}`, `\label{threerobottheorem}`).
Source discrepancies: None.
-/

public section

open Filter Finset Real
open scoped NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2206_01781

/-! ## 1. Equilateral Initial and Antipodal Goal Configurations
(`\label{initial_positions_three_robots}`, `\label{goal_positions_three_robots}`) -/

private noncomputable def threeRobotRayAngle (α : ℝ) (i : Fin 3) : ℝ :=
  α + (4 * (i : ℝ) + 1) * π / 6

private theorem sum_unitDir_threeRobotRayAngle (α : ℝ) :
    ∑ i : Fin 3, unitDir (threeRobotRayAngle α i) = 0 := by
  rw [Fin.sum_univ_three, show threeRobotRayAngle α 1 = threeRobotRayAngle α 0 + 2 * π / 3 by
      dsimp [threeRobotRayAngle]; ring,
    show threeRobotRayAngle α 2 = threeRobotRayAngle α 0 + 4 * π / 3 by
      dsimp [threeRobotRayAngle]; ring]
  exact unitDir_add_two_pi_div_three_add_four_pi_div_three (threeRobotRayAngle α 0)

private theorem sum_erase_unitDir_threeRobotRayAngle (α : ℝ) (i : Fin 3) :
    ∑ j ∈ univ.erase i, unitDir (threeRobotRayAngle α j) = -unitDir (threeRobotRayAngle α i) := by
  have h := Finset.add_sum_erase univ (fun j ↦ unitDir (threeRobotRayAngle α j)) (mem_univ i)
  rw [sum_unitDir_threeRobotRayAngle] at h; exact eq_neg_of_add_eq_zero_right h

private theorem unitDir_add_pi_div_six_sub_five_pi_div_six (α : ℝ) :
    unitDir (α + π / 6) - unitDir (α + 5 * π / 6) = Real.sqrt 3 • unitDir α := by
  have hc5 : Real.cos (5 * π / 6) = -(Real.sqrt 3 / 2) := by
    rw [show 5 * π / 6 = π - π / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
  have hs5 : Real.sin (5 * π / 6) = 1 / 2 := by
    rw [show 5 * π / 6 = π - π / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
  apply Vec2.ext <;> · simp [Real.cos_add, Real.sin_add, hc5, hs5]; ring

private theorem inner_unitDir_threeRobotRayAngle_of_ne (α : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    ⟪unitDir (threeRobotRayAngle α i), unitDir (threeRobotRayAngle α j)⟫ = -1 / 2 := by
  have hc2 : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hc4 : Real.cos (4 * π / 3) = -1 / 2 := by
    rw [show 4 * π / 3 = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring
  rw [inner_unitDir]; dsimp [threeRobotRayAngle]
  (rcases i with ⟨_ | _ | _ | _, _⟩ <;> rcases j with ⟨_ | _ | _ | _, _⟩) <;> try omega
  · push_cast; rw [show _ - _ = -(2 * π / 3) by ring, Real.cos_neg, hc2]
  · push_cast; rw [show _ - _ = -(4 * π / 3) by ring, Real.cos_neg, hc4]
  · push_cast; rw [show _ - _ = 2 * π / 3 by ring, hc2]
  · push_cast; rw [show _ - _ = -(2 * π / 3) by ring, Real.cos_neg, hc2]
  · push_cast; rw [show _ - _ = 4 * π / 3 by ring, hc4]
  · push_cast; rw [show _ - _ = 2 * π / 3 by ring, hc2]

private noncomputable def equiConfig (c₀ : Vec2) (D α : ℝ) (i : Fin 3) : Vec2 :=
  c₀ - (D / Real.sqrt 3) • unitDir (threeRobotRayAngle α i)
private theorem relPos_equiConfig (c₀ : Vec2) (D α : ℝ) (i j : Fin 3) :
    relPos (equiConfig c₀ D α i) (equiConfig c₀ D α j) = (D / Real.sqrt 3) •
      (unitDir (threeRobotRayAngle α j) - unitDir (threeRobotRayAngle α i)) := by
  rw [relPos_def]; dsimp [equiConfig]; rw [smul_sub]; abel
private theorem cbfConstraintVec_equiConfig (c₀ : Vec2) (D α : ℝ) (i j : Fin 3) :
    cbfConstraintVec (equiConfig c₀ D α i) (equiConfig c₀ D α j) = (D / Real.sqrt 3) •
      (unitDir (threeRobotRayAngle α i) - unitDir (threeRobotRayAngle α j)) := by
  rw [cbfConstraintVec_def, relPos_equiConfig, ← smul_neg, neg_sub]
private theorem norm_sq_relPos_equiConfig (c₀ : Vec2) (D α : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    ‖relPos (equiConfig c₀ D α i) (equiConfig c₀ D α j)‖ ^ 2 = D ^ 2 := by
  have hsq3 : ‖unitDir (threeRobotRayAngle α j) - unitDir (threeRobotRayAngle α i)‖ ^ 2 = 3 := by
    rw [norm_sub_sq_real, norm_unitDir, norm_unitDir,
      inner_unitDir_threeRobotRayAngle_of_ne α hij.symm]; norm_num
  rw [relPos_equiConfig, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hsq3, div_pow,
    Real.sq_sqrt (by norm_num)]; ring
private theorem norm_relPos_equiConfig (c₀ : Vec2) (D α : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    ‖relPos (equiConfig c₀ D α i) (equiConfig c₀ D α j)‖ = |D| := by
  have h := norm_sq_relPos_equiConfig c₀ D α hij; rw [← sq_abs D] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg D)).mp h
private theorem inner_cbfConstraintVec_equiConfig_unitDir (c₀ : Vec2) (D α : ℝ) {i j : Fin 3}
    (hij : j ≠ i) : ⟪cbfConstraintVec (equiConfig c₀ D α i) (equiConfig c₀ D α j),
      unitDir (threeRobotRayAngle α i)⟫ = (Real.sqrt 3 / 2) * D := by
  rw [cbfConstraintVec_equiConfig, real_inner_smul_left, inner_sub_left, inner_unitDir_self,
    inner_unitDir_threeRobotRayAngle_of_ne α hij]
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hne]; rw [Real.sq_sqrt (by norm_num)]; ring
private theorem sum_cbfConstraintVec_equiConfig (c₀ : Vec2) (D α : ℝ) (i : Fin 3) :
    ∑ j ∈ univ.erase i, cbfConstraintVec (equiConfig c₀ D α i) (equiConfig c₀ D α j) =
      (Real.sqrt 3 * D) • unitDir (threeRobotRayAngle α i) := by
  have hcard : (univ.erase i).card = 2 := by rw [Finset.card_erase_of_mem (mem_univ i)]; rfl
  have hsum : ∑ j ∈ univ.erase i,
      (unitDir (threeRobotRayAngle α i) - unitDir (threeRobotRayAngle α j)) =
      (3 : ℝ) • unitDir (threeRobotRayAngle α i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, sum_erase_unitDir_threeRobotRayAngle,
      sub_neg_eq_add]; apply Vec2.ext <;> · simp; ring
  have hpull : ∑ j ∈ univ.erase i, cbfConstraintVec (equiConfig c₀ D α i) (equiConfig c₀ D α j) =
      (D / Real.sqrt 3) • ∑ j ∈ univ.erase i,
        (unitDir (threeRobotRayAngle α i) - unitDir (threeRobotRayAngle α j)) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact cbfConstraintVec_equiConfig c₀ D α i j
  rw [hpull, hsum, smul_smul]; congr 1; have hne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hne]; rw [Real.sq_sqrt (by norm_num)]
private theorem equiConfig_one_eq_add (c₀ : Vec2) (D α : ℝ) :
    equiConfig c₀ D α 1 = equiConfig c₀ D α 0 + D • unitDir α := by
  dsimp [equiConfig]
  have hsub : unitDir (threeRobotRayAngle α 0) - unitDir (threeRobotRayAngle α 1) =
      Real.sqrt 3 • unitDir α := by
    rw [show threeRobotRayAngle α 0 = α + π / 6 by dsimp [threeRobotRayAngle]; ring,
      show threeRobotRayAngle α 1 = α + 5 * π / 6 by dsimp [threeRobotRayAngle]; ring]
    exact unitDir_add_pi_div_six_sub_five_pi_div_six α
  have h := congrArg ((D / Real.sqrt 3) • ·) hsub
  rw [smul_sub, smul_smul, div_mul_cancel₀ D (by positivity)] at h; rw [← h]; abel
private theorem equiConfig_two_eq_add (c₀ : Vec2) (D α : ℝ) :
    equiConfig c₀ D α 2 = equiConfig c₀ D α 1 + D • unitDir (α + 2 * π / 3) := by
  dsimp [equiConfig]
  have hsub : unitDir (threeRobotRayAngle α 1) - unitDir (threeRobotRayAngle α 2) =
      Real.sqrt 3 • unitDir (α + 2 * π / 3) := by
    rw [show threeRobotRayAngle α 1 = (α + 2 * π / 3) + π / 6 by dsimp [threeRobotRayAngle]; ring,
      show threeRobotRayAngle α 2 = (α + 2 * π / 3) + 5 * π / 6 by dsimp [threeRobotRayAngle]; ring]
    exact unitDir_add_pi_div_six_sub_five_pi_div_six (α + 2 * π / 3)
  have h := congrArg ((D / Real.sqrt 3) • ·) hsub
  rw [smul_sub, smul_smul, div_mul_cancel₀ D (by positivity)] at h; rw [← h]; abel

/-- Equilateral initial configuration with side length $D_{\mathrm{init}}$ and angle $\alpha$. -/
noncomputable def threeRobotInitConfig (p₀ : Vec2) (Dinit α : ℝ) : Fin 3 → Vec2
  | 0 => p₀
  | 1 => p₀ + Dinit • unitDir α
  | 2 => p₀ + Dinit • unitDir α + Dinit • unitDir (α + 2 * π / 3)
@[simp] theorem threeRobotInitConfig_zero (p₀ : Vec2) (Dinit α : ℝ) :
    threeRobotInitConfig p₀ Dinit α 0 = p₀ := by rfl
@[simp] theorem threeRobotInitConfig_one (p₀ : Vec2) (Dinit α : ℝ) :
    threeRobotInitConfig p₀ Dinit α 1 = p₀ + Dinit • unitDir α := by rfl
@[simp] theorem threeRobotInitConfig_two (p₀ : Vec2) (Dinit α : ℝ) :
    threeRobotInitConfig p₀ Dinit α 2 =
      p₀ + Dinit • unitDir α + Dinit • unitDir (α + 2 * π / 3) := by rfl
/-- Recursive form $\boldsymbol{p}_3(0) = \boldsymbol{p}_2(0) + D_{\mathrm{init}}
\hat{\boldsymbol{e}}_{\alpha + 2\pi/3}$. -/
theorem threeRobotInitConfig_two_eq_one_add (p₀ : Vec2) (Dinit α : ℝ) :
    threeRobotInitConfig p₀ Dinit α 2 =
      threeRobotInitConfig p₀ Dinit α 1 + Dinit • unitDir (α + 2 * π / 3) := by rfl

/-- Centroid $\boldsymbol{c} = \frac{1}{3}\sum_{i=1}^3 \boldsymbol{p}_i$ of three robots. -/
noncomputable def threeRobotCentroid (p : Fin 3 → Vec2) : Vec2 := (1 / 3 : ℝ) • ∑ i : Fin 3, p i
theorem threeRobotCentroid_def (p : Fin 3 → Vec2) :
    threeRobotCentroid p = (1 / 3 : ℝ) • ∑ i : Fin 3, p i := by rfl
private theorem threeRobotCentroid_equiConfig (c₀ : Vec2) (D α : ℝ) :
    threeRobotCentroid (equiConfig c₀ D α) = c₀ := by
  rw [threeRobotCentroid_def]
  have hsum : ∑ i : Fin 3, equiConfig c₀ D α i =
      (3 : ℝ) • c₀ - (D / Real.sqrt 3) • ∑ i : Fin 3, unitDir (threeRobotRayAngle α i) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]; dsimp [equiConfig]; apply Vec2.ext <;> · simp; ring
  rw [hsum, sum_unitDir_threeRobotRayAngle, smul_zero, sub_zero, smul_smul]; norm_num
private theorem threeRobotInitConfig_eq_equiConfig_raw (p₀ : Vec2) (Dinit α : ℝ) :
    threeRobotInitConfig p₀ Dinit α =
      equiConfig (p₀ + (Dinit / Real.sqrt 3) • unitDir (α + π / 6)) Dinit α := by
  let c₀ : Vec2 := p₀ + (Dinit / Real.sqrt 3) • unitDir (α + π / 6)
  have hz : threeRobotRayAngle α 0 = α + π / 6 := by dsimp [threeRobotRayAngle]; ring
  funext i; rcases i with ⟨_ | _ | _ | _, _⟩
  · change threeRobotInitConfig p₀ Dinit α 0 = equiConfig c₀ Dinit α 0; simp [c₀, equiConfig, hz]
  · change threeRobotInitConfig p₀ Dinit α 1 = equiConfig c₀ Dinit α 1
    rw [equiConfig_one_eq_add]; simp [c₀, equiConfig, hz]
  · change threeRobotInitConfig p₀ Dinit α 2 = equiConfig c₀ Dinit α 2
    rw [equiConfig_two_eq_add, equiConfig_one_eq_add]; simp [c₀, equiConfig, hz]
  · omega
/-- Explicit formula $\boldsymbol{c} = \boldsymbol{p}_1(0) + \frac{D_{\mathrm{init}}}{\sqrt{3}}
\hat{\boldsymbol{e}}_{\alpha + \pi/6}$ for the centroid of `threeRobotInitConfig`. -/
theorem threeRobotCentroid_threeRobotInitConfig (p₀ : Vec2) (Dinit α : ℝ) :
    threeRobotCentroid (threeRobotInitConfig p₀ Dinit α) =
      p₀ + (Dinit / Real.sqrt 3) • unitDir (α + π / 6) := by
  rw [threeRobotInitConfig_eq_equiConfig_raw, threeRobotCentroid_equiConfig]
private theorem threeRobotInitConfig_eq_equiConfig (p₀ : Vec2) (Dinit α : ℝ) :
    threeRobotInitConfig p₀ Dinit α =
      equiConfig (threeRobotCentroid (threeRobotInitConfig p₀ Dinit α)) Dinit α := by
  rw [threeRobotCentroid_threeRobotInitConfig]; exact threeRobotInitConfig_eq_equiConfig_raw _ _ _

/-- Vector $\boldsymbol{c} - \boldsymbol{p}_i(0) = \frac{D_{\mathrm{init}}}{\sqrt{3}}
\hat{\boldsymbol{e}}_{\alpha + (4i + 1)\pi/6}$ from $\boldsymbol{p}_i(0)$ to $\boldsymbol{c}$. -/
theorem threeRobotCentroid_sub_threeRobotInitConfig (p₀ : Vec2) (Dinit α : ℝ) (i : Fin 3) :
    threeRobotCentroid (threeRobotInitConfig p₀ Dinit α) - threeRobotInitConfig p₀ Dinit α i =
      (Dinit / Real.sqrt 3) • unitDir (α + (4 * (i : ℝ) + 1) * π / 6) := by
  rw [congrFun (threeRobotInitConfig_eq_equiConfig p₀ Dinit α) i]
  dsimp [equiConfig, threeRobotRayAngle]; abel

/-- Vector $\boldsymbol{p}_i(0) - \boldsymbol{c} = \frac{D_{\mathrm{init}}}{\sqrt{3}}
\hat{\boldsymbol{e}}_{\alpha + (4i - 5)\pi/6}$ from $\boldsymbol{c}$ to $\boldsymbol{p}_i(0)$. -/
theorem threeRobotInitConfig_sub_threeRobotCentroid (p₀ : Vec2) (Dinit α : ℝ) (i : Fin 3) :
    threeRobotInitConfig p₀ Dinit α i - threeRobotCentroid (threeRobotInitConfig p₀ Dinit α) =
      (Dinit / Real.sqrt 3) • unitDir (α + (4 * (i : ℝ) - 5) * π / 6) := by
  have h := neg_sub (threeRobotCentroid (threeRobotInitConfig p₀ Dinit α))
    (threeRobotInitConfig p₀ Dinit α i)
  rw [threeRobotCentroid_sub_threeRobotInitConfig] at h
  rw [← h, ← show α + (4 * (i : ℝ) - 5) * π / 6 + π = α + (4 * (i : ℝ) + 1) * π / 6 by ring,
    unitDir_add_pi, smul_neg, neg_neg]

/-- Distance $\|\boldsymbol{c} - \boldsymbol{p}_i(0)\| = D_{\mathrm{init}} / \sqrt{3}$ for
$D_{\mathrm{init}} \ge 0$. -/
theorem norm_threeRobotCentroid_sub_threeRobotInitConfig (p₀ : Vec2) {Dinit : ℝ}
    (hDinit : 0 ≤ Dinit) (α : ℝ) (i : Fin 3) :
    ‖threeRobotCentroid (threeRobotInitConfig p₀ Dinit α) -
      threeRobotInitConfig p₀ Dinit α i‖ = Dinit / Real.sqrt 3 := by
  rw [threeRobotCentroid_sub_threeRobotInitConfig, norm_smul_unitDir,
    abs_of_nonneg (div_nonneg hDinit (by positivity))]

/-- Pairwise distances $\|\Delta\boldsymbol{p}_{ij}(0)\| = D_{\mathrm{init}}$ for $i \ne j$ and
$D_{\mathrm{init}} \ge 0$. -/
theorem norm_relPos_threeRobotInitConfig (p₀ : Vec2) {Dinit : ℝ} (hDinit : 0 ≤ Dinit) (α : ℝ)
    {i j : Fin 3} (hij : i ≠ j) :
    ‖relPos (threeRobotInitConfig p₀ Dinit α i) (threeRobotInitConfig p₀ Dinit α j)‖ = Dinit := by
  rw [threeRobotInitConfig_eq_equiConfig, norm_relPos_equiConfig _ _ _ hij, abs_of_nonneg hDinit]

/-- Antipodal desired goal configuration $\boldsymbol{p}_{d_i} = \boldsymbol{p}_i(0) +
\frac{\sqrt{3}D_G}{D_{\mathrm{init}}}(\boldsymbol{c} - \boldsymbol{p}_i(0))$. -/
noncomputable def threeRobotGoalConfig (p₀ : Vec2) (Dinit DG α : ℝ) : Fin 3 → Vec2 :=
  let pInit := threeRobotInitConfig p₀ Dinit α
  fun i ↦ pInit i + (Real.sqrt 3 * DG / Dinit) • (threeRobotCentroid pInit - pInit i)
theorem threeRobotGoalConfig_def (p₀ : Vec2) (Dinit DG α : ℝ) :
    threeRobotGoalConfig p₀ Dinit DG α =
      let pInit := threeRobotInitConfig p₀ Dinit α
      fun i ↦ pInit i + (Real.sqrt 3 * DG / Dinit) • (threeRobotCentroid pInit - pInit i) := by
  rfl
@[simp] theorem threeRobotGoalConfig_apply (p₀ : Vec2) (Dinit DG α : ℝ) (i : Fin 3) :
    threeRobotGoalConfig p₀ Dinit DG α i =
      threeRobotInitConfig p₀ Dinit α i + (Real.sqrt 3 * DG / Dinit) •
        (threeRobotCentroid (threeRobotInitConfig p₀ Dinit α) -
          threeRobotInitConfig p₀ Dinit α i) := by rfl

/-- For $D_{\mathrm{init}} \ne 0$, $\boldsymbol{p}_{d_i} = \boldsymbol{p}_i(0) + D_G
\hat{\boldsymbol{e}}_{\alpha + (4i + 1)\pi/6}$. -/
theorem threeRobotGoalConfig_eq_add_unitDir (p₀ : Vec2) {Dinit : ℝ} (hDinit : Dinit ≠ 0)
    (DG α : ℝ) (i : Fin 3) :
    threeRobotGoalConfig p₀ Dinit DG α i =
      threeRobotInitConfig p₀ Dinit α i + DG • unitDir (α + (4 * (i : ℝ) + 1) * π / 6) := by
  rw [threeRobotGoalConfig_apply, threeRobotCentroid_sub_threeRobotInitConfig, smul_smul]
  congr 2; have hne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hDinit, hne]

private theorem threeRobotGoalConfig_eq_equiConfig (p₀ : Vec2) {Dinit : ℝ} (hDinit : Dinit ≠ 0)
    (DG α : ℝ) :
    threeRobotGoalConfig p₀ Dinit DG α =
      equiConfig (threeRobotCentroid (threeRobotInitConfig p₀ Dinit α))
        (Dinit - Real.sqrt 3 * DG) α := by
  funext i
  rw [threeRobotGoalConfig_eq_add_unitDir p₀ hDinit DG α i,
    congrFun (threeRobotInitConfig_eq_equiConfig p₀ Dinit α) i]
  dsimp [equiConfig, threeRobotRayAngle]
  have hcoef : -((Dinit - Real.sqrt 3 * DG) / Real.sqrt 3) = -(Dinit / Real.sqrt 3) + DG := by
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hne]; ring
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul, hcoef, add_smul, add_assoc]

/-- For $D_{\mathrm{init}} \ne 0$ and $D_G \ge 0$, $\|\boldsymbol{p}_{d_i} - \boldsymbol{p}_i(0)\|
= D_G$. -/
theorem norm_threeRobotGoalConfig_sub_init (p₀ : Vec2) {Dinit : ℝ} (hDinit : Dinit ≠ 0)
    {DG : ℝ} (hDG : 0 ≤ DG) (α : ℝ) (i : Fin 3) :
    ‖threeRobotGoalConfig p₀ Dinit DG α i - threeRobotInitConfig p₀ Dinit α i‖ = DG := by
  rw [threeRobotGoalConfig_eq_add_unitDir p₀ hDinit, add_sub_cancel_left, norm_smul_unitDir,
    abs_of_nonneg hDG]

/-- The centroid of `threeRobotGoalConfig` equals the centroid of `threeRobotInitConfig`. -/
theorem threeRobotCentroid_threeRobotGoalConfig (p₀ : Vec2) (Dinit DG α : ℝ) :
    threeRobotCentroid (threeRobotGoalConfig p₀ Dinit DG α) =
      threeRobotCentroid (threeRobotInitConfig p₀ Dinit α) := by
  rcases eq_or_ne Dinit 0 with rfl | h
  · congr 1; funext i; simp [threeRobotGoalConfig_apply]
  · rw [threeRobotGoalConfig_eq_equiConfig p₀ h, threeRobotCentroid_equiConfig]

/-- Relative goal vector $\Delta\boldsymbol{p}_{d_{12}} = (\sqrt{3}D_G - D_{\mathrm{init}})
\hat{\boldsymbol{e}}_\alpha$ for $D_{\mathrm{init}} \ne 0$. -/
theorem relPos_threeRobotGoalConfig_zero_one (p₀ : Vec2) {Dinit : ℝ} (hDinit : Dinit ≠ 0)
    (DG α : ℝ) :
    relPos (threeRobotGoalConfig p₀ Dinit DG α 0) (threeRobotGoalConfig p₀ Dinit DG α 1) =
      (Real.sqrt 3 * DG - Dinit) • unitDir α := by
  rw [threeRobotGoalConfig_eq_equiConfig p₀ hDinit DG α, equiConfig_one_eq_add, relPos_def,
    sub_add_cancel_left, ← neg_smul, neg_sub]

/-! ## 2. Critical Distance, Equilateral KKT Solution, and Initial Constraint Inactivity
(`\label{crit3}`, `\label{crit3_app}`, `\label{parabola2}`, `\label{beta3}`, `\label{lemma5}`,
`\label{lemma5_appendix}`) -/

/-- Critical inter-robot distance $\beta_+ = \frac{\sqrt{3}D_G k_p}{\gamma} +
\sqrt{\left(\frac{\sqrt{3}D_G k_p}{\gamma}\right)^2 + D_s^2}$. -/
noncomputable def threeRobotCritDist (γ Ds DG kp : ℝ) : ℝ :=
  Real.sqrt 3 * DG * kp / γ + Real.sqrt ((Real.sqrt 3 * DG * kp / γ) ^ 2 + Ds ^ 2)
theorem threeRobotCritDist_def (γ Ds DG kp : ℝ) : threeRobotCritDist γ Ds DG kp =
      Real.sqrt 3 * DG * kp / γ + Real.sqrt ((Real.sqrt 3 * DG * kp / γ) ^ 2 + Ds ^ 2) := by rfl

/-- Time-varying critical distance $\beta_+(t) = \beta_+(D_G e^{-k_p t})$ during Phase 1. -/
noncomputable def threeRobotCritDistTime (γ Ds DG kp t : ℝ) : ℝ :=
  threeRobotCritDist γ Ds (DG * Real.exp (-kp * t)) kp
theorem threeRobotCritDistTime_def (γ Ds DG kp t : ℝ) : threeRobotCritDistTime γ Ds DG kp t =
      threeRobotCritDist γ Ds (DG * Real.exp (-kp * t)) kp := by rfl
@[simp] theorem threeRobotCritDistTime_zero (γ Ds DG kp : ℝ) :
    threeRobotCritDistTime γ Ds DG kp 0 = threeRobotCritDist γ Ds DG kp := by
  rw [threeRobotCritDistTime_def, mul_zero, Real.exp_zero, mul_one]

/-- Quadratic flag $g(D) = -\frac{\gamma}{4}D^2 + \frac{\sqrt{3}D_G k_p}{2}D +
\frac{\gamma}{4}D_s^2$. -/
noncomputable def threeRobotQuadraticFlag (γ Ds DG kp D : ℝ) : ℝ :=
  -(γ / 4) * D ^ 2 + (Real.sqrt 3 * DG * kp / 2) * D + (γ / 4) * Ds ^ 2
theorem threeRobotQuadraticFlag_def (γ Ds DG kp D : ℝ) : threeRobotQuadraticFlag γ Ds DG kp D =
      -(γ / 4) * D ^ 2 + (Real.sqrt 3 * DG * kp / 2) * D + (γ / 4) * Ds ^ 2 := by rfl

/-- Strict positivity $\beta_+ > 0$ whenever $D_s > 0$. -/
theorem threeRobotCritDist_pos {γ Ds DG kp : ℝ} (hDs : 0 < Ds) :
    0 < threeRobotCritDist γ Ds DG kp := by
  rw [threeRobotCritDist_def]; set a := Real.sqrt 3 * DG * kp / γ
  have hlt : |a| < Real.sqrt (a ^ 2 + Ds ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith [sq_pos_of_pos hDs])
  linarith [neg_le_abs a]

/-- For $\gamma > 0$, $D_s \ge 0$, $D_G > 0$, and $k_p > 0$, $\beta_+ > D_s$. -/
theorem Ds_lt_threeRobotCritDist {γ Ds DG kp : ℝ} (hγ : 0 < γ) (hDs : 0 ≤ Ds) (hDG : 0 < DG)
    (hkp : 0 < kp) : Ds < threeRobotCritDist γ Ds DG kp := by
  rw [threeRobotCritDist_def]
  have ha : 0 < Real.sqrt 3 * DG * kp / γ := by positivity
  have hge : Ds ≤ Real.sqrt ((Real.sqrt 3 * DG * kp / γ) ^ 2 + Ds ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq hDs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Real.sqrt 3 * DG * kp / γ)])
  linarith

private theorem threeRobotQuadraticFlag_factor {γ : ℝ} (hγ : 0 < γ) (Ds DG kp D : ℝ) :
    let a := Real.sqrt 3 * DG * kp / γ; let r := Real.sqrt (a ^ 2 + Ds ^ 2)
    threeRobotQuadraticFlag γ Ds DG kp D = -(γ / 4) * (D - (a + r)) * (D - (a - r)) := by
  intro a r; rw [threeRobotQuadraticFlag_def]
  have hr2 : r ^ 2 = a ^ 2 + Ds ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : -(γ / 4) * (D - (a + r)) * (D - (a - r)) =
      -(γ / 4) * D ^ 2 + (γ * a / 2) * D + (γ / 4) * (r ^ 2 - a ^ 2) := by ring
  rw [h1, hr2, show γ * a / 2 = Real.sqrt 3 * DG * kp / 2 by dsimp [a]; field_simp [hγ.ne']]; ring

/-- For $\gamma > 0$, $D = \beta_+$ is a root of $g(D) = 0$. -/
theorem threeRobotQuadraticFlag_critDist {γ : ℝ} (hγ : 0 < γ) (Ds DG kp : ℝ) :
    threeRobotQuadraticFlag γ Ds DG kp (threeRobotCritDist γ Ds DG kp) = 0 := by
  rw [threeRobotQuadraticFlag_factor hγ, threeRobotCritDist_def, sub_self, mul_zero, zero_mul]

private theorem critDist_conj_root_pos {γ Ds DG kp D : ℝ} (hDs : 0 < Ds) (hD : 0 ≤ D) :
    0 < D - (Real.sqrt 3 * DG * kp / γ -
      Real.sqrt ((Real.sqrt 3 * DG * kp / γ) ^ 2 + Ds ^ 2)) := by
  set a := Real.sqrt 3 * DG * kp / γ
  have hlt : |a| < Real.sqrt (a ^ 2 + Ds ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith [sq_pos_of_pos hDs])
  linarith [le_abs_self a]

/-- For $\gamma > 0$, $D_s > 0$, and $D \ge 0$, $g(D) < 0$ iff $\beta_+ < D$. -/
theorem threeRobotQuadraticFlag_lt_zero_iff {γ Ds DG kp D : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds)
    (hD : 0 ≤ D) :
    threeRobotQuadraticFlag γ Ds DG kp D < 0 ↔ threeRobotCritDist γ Ds DG kp < D := by
  rw [threeRobotQuadraticFlag_factor hγ, threeRobotCritDist_def]
  have hpos2 := critDist_conj_root_pos (γ := γ) (DG := DG) (kp := kp) hDs hD
  have hnegγ : -(γ / 4) < 0 := by linarith
  refine ⟨fun hlt ↦ by have := neg_of_mul_neg_left hlt hpos2.le; nlinarith, fun hgt ↦
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hnegγ (sub_pos.mpr hgt)) hpos2⟩

/-- For $\gamma > 0$, $D_s > 0$, and $D \ge 0$, $g(D) = 0$ iff $D = \beta_+$. -/
theorem threeRobotQuadraticFlag_eq_zero_iff {γ Ds DG kp D : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds)
    (hD : 0 ≤ D) :
    threeRobotQuadraticFlag γ Ds DG kp D = 0 ↔ D = threeRobotCritDist γ Ds DG kp := by
  rw [threeRobotQuadraticFlag_factor hγ, threeRobotCritDist_def]
  have hpos2 := critDist_conj_root_pos (γ := γ) (DG := DG) (kp := kp) hDs hD
  rw [mul_eq_zero, mul_eq_zero, or_iff_right (by linarith : -(γ / 4) ≠ 0),
    or_iff_left hpos2.ne', sub_eq_zero]

private theorem nominalControl_equiConfig (p₀ : Vec2) {Dinit : ℝ} (hDinit : Dinit ≠ 0)
    (DG kp α D : ℝ) (i : Fin 3) :
    nominalControl kp (threeRobotGoalConfig p₀ Dinit DG α i)
      (equiConfig (threeRobotCentroid (threeRobotInitConfig p₀ Dinit α)) D α i) =
      (kp * (Real.sqrt 3 * DG - Dinit + D) / Real.sqrt 3) • unitDir (threeRobotRayAngle α i) := by
  rw [threeRobotGoalConfig_eq_equiConfig p₀ hDinit DG α, nominalControl_def]
  dsimp [equiConfig]; apply Vec2.ext <;> · simp; ring

private theorem feasibilityFlag_equiConfig_nominalControl (p₀ : Vec2) {Dinit : ℝ}
    (hDinit : Dinit ≠ 0) (γ Ds DG kp α D : ℝ) {i j : Fin 3} (hij : j ≠ i) :
    let q := equiConfig (threeRobotCentroid (threeRobotInitConfig p₀ Dinit α)) D α
    feasibilityFlag γ Ds (q i) (q j)
      (nominalControl kp (threeRobotGoalConfig p₀ Dinit DG α i) (q i)) =
      (kp / 2) * (Real.sqrt 3 * DG - Dinit + D) * D - (γ / 4) * (D ^ 2 - Ds ^ 2) := by
  dsimp only
  rw [feasibilityFlag_def, nominalControl_equiConfig p₀ hDinit DG kp α D i, inner_smul_right,
    inner_cbfConstraintVec_equiConfig_unitDir _ D α hij, cbfConstraintBound_def, safetyIndex_def,
    norm_sq_relPos_equiConfig _ D α hij.symm]
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hne]

private theorem isCBFKKT_equiConfig (p₀ : Vec2) {Dinit : ℝ} (hDinit : Dinit ≠ 0)
    (γ Ds DG kp α : ℝ) {D : ℝ} (hD : 0 < D) (i : Fin 3) :
    let q := equiConfig (threeRobotCentroid (threeRobotInitConfig p₀ Dinit α)) D α
    let g₁ := kp * (Real.sqrt 3 * DG - Dinit + D); let g₂ := γ * (D ^ 2 - Ds ^ 2) / (2 * D)
    IsCBFKKT γ Ds q i (nominalControl kp (threeRobotGoalConfig p₀ Dinit DG α i) (q i))
      ((min g₁ g₂ / Real.sqrt 3) • unitDir (threeRobotRayAngle α i))
      (fun j ↦ if j = i then 0 else (2 / (3 * D)) * max 0 (g₁ - g₂)) := by
  dsimp only; set c₀ := threeRobotCentroid (threeRobotInitConfig p₀ Dinit α)
  set q := equiConfig c₀ D α; set g₁ := kp * (Real.sqrt 3 * DG - Dinit + D)
  set g₂ := γ * (D ^ 2 - Ds ^ 2) / (2 * D); set μSym := (2 / (3 * D)) * max 0 (g₁ - g₂)
  have hmin_eq : g₁ - max 0 (g₁ - g₂) = min g₁ g₂ := by
    rcases le_total g₁ g₂ with hle | hge
    · rw [max_eq_left (sub_nonpos.mpr hle), min_eq_left hle, sub_zero]
    · rw [max_eq_right (sub_nonneg.mpr hge), min_eq_right hge]; ring
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  have hinner_u : ∀ j : Fin 3, j ≠ i → ⟪cbfConstraintVec (q i) (q j),
      (min g₁ g₂ / Real.sqrt 3) • unitDir (threeRobotRayAngle α i)⟫ = (D / 2) * min g₁ g₂ :=
    fun j hj ↦ by
      rw [inner_smul_right, inner_cbfConstraintVec_equiConfig_unitDir c₀ D α hj]; field_simp [hne]
  have hb_eq : ∀ j : Fin 3, j ≠ i → cbfConstraintBound γ Ds (q i) (q j) = (D / 2) * g₂ :=
    fun j hj ↦ by
      rw [cbfConstraintBound_def, safetyIndex_def, norm_sq_relPos_equiConfig c₀ D α hj.symm]
      dsimp [g₂]; field_simp [hD.ne']; ring
  refine ⟨?_, isCBFQPFeasible_iff.mpr fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hsum : ∑ j ∈ univ.erase i, (if j = i then 0 else μSym) • cbfConstraintVec (q i) (q j) =
        μSym • ∑ j ∈ univ.erase i, cbfConstraintVec (q i) (q j) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [(mem_erase.mp hj).1, ↓reduceIte]
    rw [hsum, sum_cbfConstraintVec_equiConfig, nominalControl_equiConfig p₀ hDinit DG kp α D i,
      smul_smul, smul_smul, ← sub_smul]
    congr 1; dsimp [μSym, g₁]; rw [← hmin_eq]
    field_simp [hD.ne', hne]; rw [Real.sq_sqrt (by norm_num)]; ring
  · rw [hinner_u j hj, hb_eq j hj]
    exact mul_le_mul_of_nonneg_left (min_le_right g₁ g₂) (by positivity)
  · simp only [hj, ↓reduceIte]; positivity
  · dsimp only [μSym]; simp only [hj, ↓reduceIte, feasibilityFlag_def, hinner_u j hj, hb_eq j hj]
    rcases le_total g₁ g₂ with hle | hge
    · rw [max_eq_left (sub_nonpos.mpr hle), mul_zero, zero_mul]
    · rw [min_eq_right hge, sub_self, mul_zero]

/-- At $t = 0$, $f_{ij}(\hat{\boldsymbol{u}}_i(0))$ equals `threeRobotQuadraticFlag γ Ds DG kp
Dinit` for every $j \ne i$ when $D_{\mathrm{init}} \ne 0$. -/
theorem feasibilityFlag_threeRobotInitConfig (p₀ : Vec2) {Dinit : ℝ} (hDinit : Dinit ≠ 0)
    (γ Ds DG kp α : ℝ) {i j : Fin 3} (hij : j ≠ i) :
    let pInit := threeRobotInitConfig p₀ Dinit α
    let pd := threeRobotGoalConfig p₀ Dinit DG α
    feasibilityFlag γ Ds (pInit i) (pInit j) (nominalControl kp (pd i) (pInit i)) =
      threeRobotQuadraticFlag γ Ds DG kp Dinit := by
  dsimp only; conv_lhs => rw [threeRobotInitConfig_eq_equiConfig p₀ Dinit α]
  rw [feasibilityFlag_equiConfig_nominalControl p₀ hDinit γ Ds DG kp α Dinit hij,
    threeRobotQuadraticFlag_def]; ring

/-- If $\beta_+ < D_{\mathrm{init}}$ with $\gamma > 0$ and $D_s > 0$, then at $t = 0$ all
constraints are strictly inactive ($f_{ij} < 0$), all active sets are empty, and
$\hat{\boldsymbol{u}}_i(0)$ is CBF-QP optimal for all $i \in \mathrm{Fin}\,3$. -/
theorem threeRobot_lemma5 (p₀ : Vec2) {γ Ds Dinit DG kp α : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds)
    (hDinit : threeRobotCritDist γ Ds DG kp < Dinit) :
    let pInit := threeRobotInitConfig p₀ Dinit α; let pd := threeRobotGoalConfig p₀ Dinit DG α
    let uHat := fun i ↦ nominalControl kp (pd i) (pInit i)
    (∀ i j : Fin 3, j ≠ i → feasibilityFlag γ Ds (pInit i) (pInit j) (uHat i) < 0) ∧
      (∀ i : Fin 3, activeConstraintSet γ Ds pInit i (uHat i) = ∅) ∧
      (∀ i : Fin 3, IsCBFQPOptimal γ Ds pInit i (uHat i) (uHat i)) := by
  dsimp only; have hDinit_pos : 0 < Dinit := lt_trans (threeRobotCritDist_pos hDs) hDinit
  let pInit := threeRobotInitConfig p₀ Dinit α; let pd := threeRobotGoalConfig p₀ Dinit DG α
  have hflag : ∀ i j : Fin 3, j ≠ i →
      feasibilityFlag γ Ds (pInit i) (pInit j) (nominalControl kp (pd i) (pInit i)) < 0 :=
    fun i j hij ↦ by
      rw [feasibilityFlag_threeRobotInitConfig p₀ hDinit_pos.ne' γ Ds DG kp α hij,
        threeRobotQuadraticFlag_lt_zero_iff hγ hDs hDinit_pos.le]; exact hDinit
  refine ⟨hflag, fun i ↦ Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_, fun i ↦
    isCBFQPOptimal_self_of_feasible (isCBFQPFeasible_iff.mpr fun j hj ↦
      ((feasibilityFlag_lt_zero_iff _ _ _ _ _).mp (hflag i j hj)).le)⟩
  rw [mem_activeConstraintSet_iff] at hj
  exact ((feasibilityFlag_lt_zero_iff _ _ _ _ _).mp (hflag i j hj.1)).ne hj.2

/-- Combining $\beta_+ < D_{\mathrm{init}}$ and $D_{\mathrm{init}} < \sqrt{3} D_G$ for $\gamma >
0$, $D_s > 0$, and $k_p > 0$ implies $k_p < \gamma / 2$. -/
theorem kp_lt_half_gamma_of_threeRobotCritDist_lt {γ Ds Dinit DG kp : ℝ} (hγ : 0 < γ)
    (hDs : 0 < Ds) (hkp : 0 < kp) (hcrit : threeRobotCritDist γ Ds DG kp < Dinit)
    (hAss3 : Dinit < Real.sqrt 3 * DG) : kp < γ / 2 := by
  have hsDG_pos : 0 < Real.sqrt 3 * DG :=
    lt_trans (lt_trans (threeRobotCritDist_pos hDs) hcrit) hAss3
  set a := Real.sqrt 3 * DG * kp / γ; have ha_pos : 0 < a := div_pos (mul_pos hsDG_pos hkp) hγ
  have hsqrt_gt : a < Real.sqrt (a ^ 2 + Ds ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq ha_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith [sq_pos_of_pos hDs])
  have h2a_lt : 2 * a < Real.sqrt 3 * DG := by
    have : 2 * a < threeRobotCritDist γ Ds DG kp := by rw [threeRobotCritDist_def]; linarith
    linarith
  dsimp [a] at h2a_lt; rw [mul_div_assoc', div_lt_iff₀ hγ] at h2a_lt; nlinarith

/-! ## 3. Phase 1 Equilateral Motion and Simultaneous Crossing Time
(`\label{threerobotpositions}`, `\label{lemma6}`, `\label{lemma6_appendix}`, `\label{sidelength}`,
`\label{parallel}`, `\label{positionsasafunctionoftimethree}`, `\label{Dtilde}`, `\label{lemma7}`,
`\label{lemma7_appendix}`) -/

/-- Phase 1 nominal trajectory $\boldsymbol{p}_i(t) = e^{-k_p t}\boldsymbol{p}_i(0) + (1 - e^{-k_p
t})\boldsymbol{p}_{d_i}$ of robot $i \in \mathrm{Fin}\,3$. -/
noncomputable def threeRobotPhase1Pos (p₀ : Vec2) (Dinit DG kp α t : ℝ) (i : Fin 3) : Vec2 :=
  Real.exp (-kp * t) • threeRobotInitConfig p₀ Dinit α i +
    (1 - Real.exp (-kp * t)) • threeRobotGoalConfig p₀ Dinit DG α i
theorem threeRobotPhase1Pos_def (p₀ : Vec2) (Dinit DG kp α t : ℝ) (i : Fin 3) :
    threeRobotPhase1Pos p₀ Dinit DG kp α t i =
      Real.exp (-kp * t) • threeRobotInitConfig p₀ Dinit α i +
        (1 - Real.exp (-kp * t)) • threeRobotGoalConfig p₀ Dinit DG α i := by rfl
@[simp] theorem threeRobotPhase1Pos_zero (p₀ : Vec2) (Dinit DG kp α : ℝ) (i : Fin 3) :
    threeRobotPhase1Pos p₀ Dinit DG kp α 0 i = threeRobotInitConfig p₀ Dinit α i := by
  simp [threeRobotPhase1Pos_def]

/-- Signed Phase 1 inter-robot side length $\tilde{D}(t) = (D_{\mathrm{init}} - \sqrt{3}D_G) +
\sqrt{3}D_G e^{-k_p t}$. -/
noncomputable def threeRobotPhase1Dist (Dinit DG kp t : ℝ) : ℝ :=
  (Dinit - Real.sqrt 3 * DG) + Real.sqrt 3 * DG * Real.exp (-kp * t)
theorem threeRobotPhase1Dist_def (Dinit DG kp t : ℝ) : threeRobotPhase1Dist Dinit DG kp t =
      (Dinit - Real.sqrt 3 * DG) + Real.sqrt 3 * DG * Real.exp (-kp * t) := by rfl
@[simp] theorem threeRobotPhase1Dist_zero (Dinit DG kp : ℝ) :
    threeRobotPhase1Dist Dinit DG kp 0 = Dinit := by rw [threeRobotPhase1Dist_def]; simp

/-- Time derivative $\dot{\boldsymbol{p}}_i(t) = \hat{\boldsymbol{u}}_i(\boldsymbol{p}_i(t))$ of
`threeRobotPhase1Pos`. -/
theorem hasDerivAt_threeRobotPhase1Pos (p₀ : Vec2) (Dinit DG kp α t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s ↦ threeRobotPhase1Pos p₀ Dinit DG kp α s i)
      (nominalControl kp (threeRobotGoalConfig p₀ Dinit DG α i)
        (threeRobotPhase1Pos p₀ Dinit DG kp α t i)) t := by
  let pInit := threeRobotInitConfig p₀ Dinit α i; let pGoal := threeRobotGoalConfig p₀ Dinit DG α i
  have hexp : HasDerivAt (fun s ↦ Real.exp (-kp * s)) (-kp * Real.exp (-kp * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-kp)).exp
  refine ((hexp.smul_const pInit).add
    (((hasDerivAt_const t (1 : ℝ)).sub hexp).smul_const pGoal)).congr_deriv ?_
  rw [nominalControl_def, threeRobotPhase1Pos_def]
  change (-kp * Real.exp (-kp * t)) • pInit + (0 - -kp * Real.exp (-kp * t)) • pGoal =
    -kp • (Real.exp (-kp * t) • pInit + (1 - Real.exp (-kp * t)) • pGoal - pGoal)
  apply Vec2.ext <;> · simp; ring

/-- Time derivative $\dot{\tilde{D}}(t) = -k_p(\sqrt{3}D_G - D_{\mathrm{init}} + \tilde{D}(t))$ of
`threeRobotPhase1Dist`. -/
theorem hasDerivAt_threeRobotPhase1Dist (Dinit DG kp t : ℝ) :
    HasDerivAt (threeRobotPhase1Dist Dinit DG kp)
      (-kp * (Real.sqrt 3 * DG - Dinit + threeRobotPhase1Dist Dinit DG kp t)) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (-kp * s)) (-kp * Real.exp (-kp * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-kp)).exp
  exact ((hasDerivAt_const t (Dinit - Real.sqrt 3 * DG)).add
    (hexp.const_mul (Real.sqrt 3 * DG))).congr_deriv (by rw [threeRobotPhase1Dist_def]; ring)

private theorem threeRobotPhase1Pos_eq_equiConfig (p₀ : Vec2) {Dinit : ℝ} (hDinit : Dinit ≠ 0)
    (DG kp α t : ℝ) : threeRobotPhase1Pos p₀ Dinit DG kp α t =
      equiConfig (threeRobotCentroid (threeRobotInitConfig p₀ Dinit α))
        (threeRobotPhase1Dist Dinit DG kp t) α := by
  funext i; rw [threeRobotPhase1Pos_def, threeRobotGoalConfig_eq_equiConfig p₀ hDinit DG α,
    congrFun (threeRobotInitConfig_eq_equiConfig p₀ Dinit α) i]
  dsimp [equiConfig]; rw [threeRobotPhase1Dist_def]; apply Vec2.ext <;> · simp; ring

/-- Inner-product representation $\tilde{D}(t) = \langle\hat{\boldsymbol{e}}_\alpha,
\Delta\boldsymbol{p}_{21}(t)\rangle$ during Phase 1 for $D_{\mathrm{init}} \ne 0$. -/
theorem inner_unitDir_relPos_threeRobotPhase1Pos (p₀ : Vec2) {Dinit : ℝ} (hDinit : Dinit ≠ 0)
    (DG kp α t : ℝ) : ⟪unitDir α, relPos (threeRobotPhase1Pos p₀ Dinit DG kp α t 1)
      (threeRobotPhase1Pos p₀ Dinit DG kp α t 0)⟫ = threeRobotPhase1Dist Dinit DG kp t := by
  rw [threeRobotPhase1Pos_eq_equiConfig p₀ hDinit, equiConfig_one_eq_add, relPos_def,
    add_sub_cancel_left, inner_smul_right, inner_unitDir_self, mul_one]

/-- During Phase 1, all three robots move on the vertices of an equilateral triangle with fixed
centroid, equal pairwise side lengths $|\tilde{D}(t)|$, and invariant edge orientations. -/
theorem threeRobot_lemma6 (p₀ : Vec2) {Dinit : ℝ} (hDinit : Dinit ≠ 0) (DG kp α t : ℝ) :
    let pInit := threeRobotInitConfig p₀ Dinit α; let p := threeRobotPhase1Pos p₀ Dinit DG kp α t
    let Dtilde := threeRobotPhase1Dist Dinit DG kp t
    threeRobotCentroid p = threeRobotCentroid pInit ∧
      (∀ i j : Fin 3, i ≠ j → ‖relPos (p i) (p j)‖ = |Dtilde|) ∧
      (∀ i j : Fin 3, cross2D (relPos (p i) (p j)) (relPos (pInit i) (pInit j)) = 0) ∧
      p 1 = p 0 + Dtilde • unitDir α ∧ p 2 = p 1 + Dtilde • unitDir (α + 2 * π / 3) := by
  dsimp only; have heq := threeRobotPhase1Pos_eq_equiConfig p₀ hDinit DG kp α t
  refine ⟨by rw [heq, threeRobotCentroid_equiConfig],
    fun i j hij ↦ by rw [heq, norm_relPos_equiConfig _ _ _ hij],
    fun i j ↦ ?_, by rw [heq, equiConfig_one_eq_add], by rw [heq, equiConfig_two_eq_add]⟩
  rw [heq]; conv_lhs => arg 2; rw [threeRobotInitConfig_eq_equiConfig p₀ Dinit α]
  rw [relPos_equiConfig, relPos_equiConfig, cross2D_smul_left, cross2D_smul_right, cross2D_self,
    mul_zero, mul_zero]

/-- When $\tilde{D}(t) \ge 0$ and $D_{\mathrm{init}} \ne 0$, every pairwise distance in Phase 1
equals $\tilde{D}(t)$. -/
theorem norm_relPos_threeRobotPhase1Pos_of_nonneg (p₀ : Vec2) {Dinit : ℝ} (hDinit : Dinit ≠ 0)
    (DG kp α t : ℝ) (hD : 0 ≤ threeRobotPhase1Dist Dinit DG kp t) {i j : Fin 3} (hij : i ≠ j) :
    ‖relPos (threeRobotPhase1Pos p₀ Dinit DG kp α t i)
      (threeRobotPhase1Pos p₀ Dinit DG kp α t j)‖ = threeRobotPhase1Dist Dinit DG kp t := by
  rw [(threeRobot_lemma6 p₀ hDinit DG kp α t).2.1 i j hij, abs_of_nonneg hD]

/-- Along `threeRobotPhase1Pos`, $f_{ij}(\hat{\boldsymbol{u}}_i(t))$ is identical for all $j \ne i$
and equals `threeRobotQuadraticFlag γ Ds (DG * exp (-kp * t)) kp (threeRobotPhase1Dist ... t)`. -/
theorem feasibilityFlag_threeRobotPhase1Pos (p₀ : Vec2) {Dinit : ℝ} (hDinit : Dinit ≠ 0)
    (γ Ds DG kp α t : ℝ) {i j : Fin 3} (hij : j ≠ i) :
    let pd := threeRobotGoalConfig p₀ Dinit DG α; let p := threeRobotPhase1Pos p₀ Dinit DG kp α t
    feasibilityFlag γ Ds (p i) (p j) (nominalControl kp (pd i) (p i)) =
      threeRobotQuadraticFlag γ Ds (DG * Real.exp (-kp * t)) kp
        (threeRobotPhase1Dist Dinit DG kp t) := by
  dsimp only
  rw [congrFun (threeRobotPhase1Pos_eq_equiConfig p₀ hDinit DG kp α t) i,
    congrFun (threeRobotPhase1Pos_eq_equiConfig p₀ hDinit DG kp α t) j,
    feasibilityFlag_equiConfig_nominalControl p₀ hDinit γ Ds DG kp α _ hij,
    threeRobotQuadraticFlag_def, show Real.sqrt 3 * DG - Dinit +
      threeRobotPhase1Dist Dinit DG kp t = Real.sqrt 3 * DG * Real.exp (-kp * t) by
        rw [threeRobotPhase1Dist_def]; ring]
  ring

/-- Phase 1 crossing time $t_1 = \inf\{t \ge 0 \mid \tilde{D}(t) \le \beta_+(t)\}$. -/
noncomputable def threeRobotPhase1EndTime (γ Ds Dinit DG kp : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ threeRobotPhase1Dist Dinit DG kp t ≤ threeRobotCritDistTime γ Ds DG kp t}
theorem threeRobotPhase1EndTime_def (γ Ds Dinit DG kp : ℝ) :
    threeRobotPhase1EndTime γ Ds Dinit DG kp = sInf {t : ℝ | 0 ≤ t ∧
      threeRobotPhase1Dist Dinit DG kp t ≤ threeRobotCritDistTime γ Ds DG kp t} := by rfl

private theorem strictAnti_threeRobotPhase1Dist_sub_critDistTime {γ Ds Dinit DG kp : ℝ}
    (hγ : 0 < γ) (hDs : 0 < Ds) (hDG : 0 < DG) (hkp : 0 < kp) (hkp_lt : kp < γ / 2) :
    StrictAnti (fun t ↦
      threeRobotPhase1Dist Dinit DG kp t - threeRobotCritDistTime γ Ds DG kp t) := by
  intro s t hst; set r := kp / γ; have hr_pos : 0 < r := div_pos hkp hγ
  have h2r_lt : 2 * r < 1 := by dsimp [r]; rw [mul_div_assoc', div_lt_one hγ]; linarith
  set x₂ := Real.sqrt 3 * DG * Real.exp (-kp * s); set x₁ := Real.sqrt 3 * DG * Real.exp (-kp * t)
  have hx₁_pos : 0 < x₁ := by dsimp [x₁]; positivity
  have hx₁_lt_x₂ : x₁ < x₂ :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) (by positivity)
  set S₂ := Real.sqrt ((r * x₂) ^ 2 + Ds ^ 2); set S₁ := Real.sqrt ((r * x₁) ^ 2 + Ds ^ 2)
  have hrx₂_pos : 0 < r * x₂ := mul_pos hr_pos (lt_trans hx₁_pos hx₁_lt_x₂)
  have hrx₁_pos : 0 < r * x₁ := mul_pos hr_pos hx₁_pos
  have hS₂_gt : r * x₂ < S₂ := by
    dsimp [S₂]; conv_lhs => rw [← Real.sqrt_sq hrx₂_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos hDs])
  have hS₁_gt : r * x₁ < S₁ := by
    dsimp [S₁]; conv_lhs => rw [← Real.sqrt_sq hrx₁_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos hDs])
  have hS_diff_lt : S₂ - S₁ < r * (x₂ - x₁) := by
    refine lt_of_mul_lt_mul_right ?_ (by linarith : 0 ≤ S₂ + S₁)
    rw [show (S₂ - S₁) * (S₂ + S₁) = S₂ ^ 2 - S₁ ^ 2 by ring]; dsimp [S₂, S₁]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      show ((r * x₂) ^ 2 + Ds ^ 2) - ((r * x₁) ^ 2 + Ds ^ 2) =
        r * (x₂ - x₁) * (r * (x₂ + x₁)) by ring]
    exact mul_lt_mul_of_pos_left (by linarith) (mul_pos hr_pos (sub_pos.mpr hx₁_lt_x₂))
  have hβ : ∀ τ : ℝ, threeRobotCritDistTime γ Ds DG kp τ =
      r * (Real.sqrt 3 * DG * Real.exp (-kp * τ)) +
        Real.sqrt ((r * (Real.sqrt 3 * DG * Real.exp (-kp * τ))) ^ 2 + Ds ^ 2) := fun τ ↦ by
    rw [threeRobotCritDistTime_def, threeRobotCritDist_def,
      show Real.sqrt 3 * (DG * Real.exp (-kp * τ)) * kp / γ =
        r * (Real.sqrt 3 * DG * Real.exp (-kp * τ)) by dsimp [r]; ring]
  dsimp only; rw [threeRobotPhase1Dist_def, threeRobotPhase1Dist_def, hβ t, hβ s]
  change (Dinit - Real.sqrt 3 * DG + x₁) - (r * x₁ + S₁) <
    (Dinit - Real.sqrt 3 * DG + x₂) - (r * x₂ + S₂)
  nlinarith

/-- Under $\gamma > 0$, $D_s > 0$, $k_p > 0$, $D_{\mathrm{init}} < \sqrt{3}D_G$, and $\beta_+ <
D_{\mathrm{init}}$, $t_1 > 0$ satisfies $\tilde{D}(t_1) = \beta_+(t_1) > D_s$, and for every $j
\ne i$, $t_1$ is the unique root of $\tilde{D}(t) = \beta_+(t)$ and of
$f_{ij}(\hat{\boldsymbol{u}}_i(t)) = 0$ on $\{t \ge 0 \mid \tilde{D}(t) \ge 0\}$, with $f_{ij} <
0$ on $[0, t_1)$ and CBF-QP optimality of $\hat{\boldsymbol{u}}_i(t)$ on $[0, t_1]$. -/
theorem threeRobot_lemma7 (p₀ : Vec2) {γ Ds Dinit DG kp α : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds)
    (hkp : 0 < kp) (hAss3 : Dinit < Real.sqrt 3 * DG)
    (hAss4 : threeRobotCritDist γ Ds DG kp < Dinit) :
    let t₁ := threeRobotPhase1EndTime γ Ds Dinit DG kp
    let pd := threeRobotGoalConfig p₀ Dinit DG α; let p := threeRobotPhase1Pos p₀ Dinit DG kp α
    let uHat := fun t i ↦ nominalControl kp (pd i) (p t i)
    0 < t₁ ∧ Ds < threeRobotPhase1Dist Dinit DG kp t₁ ∧
      threeRobotPhase1Dist Dinit DG kp t₁ = threeRobotCritDistTime γ Ds DG kp t₁ ∧
      (∀ t : ℝ,
        threeRobotPhase1Dist Dinit DG kp t = threeRobotCritDistTime γ Ds DG kp t ↔ t = t₁) ∧
      (∀ i j : Fin 3, j ≠ i →
        (∀ t ∈ Set.Ico 0 t₁, feasibilityFlag γ Ds (p t i) (p t j) (uHat t i) < 0) ∧
        feasibilityFlag γ Ds (p t₁ i) (p t₁ j) (uHat t₁ i) = 0 ∧
        (∀ t ≥ 0, 0 ≤ threeRobotPhase1Dist Dinit DG kp t →
          (feasibilityFlag γ Ds (p t i) (p t j) (uHat t i) = 0 ↔ t = t₁)) ∧
        sInf {t : ℝ | 0 ≤ t ∧ feasibilityFlag γ Ds (p t i) (p t j) (uHat t i) = 0} = t₁) ∧
      (∀ t ∈ Set.Icc 0 t₁, ∀ i : Fin 3, IsCBFQPOptimal γ Ds (p t) i (uHat t i) (uHat t i)) := by
  dsimp only; have hDinit_pos : 0 < Dinit := lt_trans (threeRobotCritDist_pos hDs) hAss4
  have hsDG_pos : 0 < Real.sqrt 3 * DG := lt_trans hDinit_pos hAss3
  have hDG_pos : 0 < DG := pos_of_mul_pos_right hsDG_pos (by positivity)
  have hkp_lt : kp < γ / 2 := kp_lt_half_gamma_of_threeRobotCritDist_lt hγ hDs hkp hAss4 hAss3
  let φ : ℝ → ℝ := fun t ↦
    threeRobotPhase1Dist Dinit DG kp t - threeRobotCritDistTime γ Ds DG kp t
  have hφ_anti := strictAnti_threeRobotPhase1Dist_sub_critDistTime
    (Dinit := Dinit) hγ hDs hDG_pos hkp hkp_lt
  have hφ_cont : Continuous φ := by
    have : φ = fun t ↦ ((Dinit - Real.sqrt 3 * DG) + Real.sqrt 3 * DG * Real.exp (-kp * t)) -
        (Real.sqrt 3 * (DG * Real.exp (-kp * t)) * kp / γ +
          Real.sqrt ((Real.sqrt 3 * (DG * Real.exp (-kp * t)) * kp / γ) ^ 2 + Ds ^ 2)) := rfl
    rw [this]; fun_prop
  have hφ0 : 0 < φ 0 := by
    dsimp [φ]; rw [threeRobotPhase1Dist_zero, threeRobotCritDistTime_zero]; linarith
  let t_hi : ℝ := Real.log (Real.sqrt 3 * DG / (Real.sqrt 3 * DG - Dinit)) / kp
  have ht_hi_pos : 0 < t_hi :=
    div_pos (Real.log_pos ((one_lt_div (sub_pos.mpr hAss3)).mpr (by linarith))) hkp
  have hD_thi : threeRobotPhase1Dist Dinit DG kp t_hi = 0 := by
    rw [threeRobotPhase1Dist_def]
    have hexp : Real.exp (-kp * t_hi) = (Real.sqrt 3 * DG - Dinit) / (Real.sqrt 3 * DG) := by
      dsimp [t_hi]
      rw [show -kp * (Real.log (Real.sqrt 3 * DG / (Real.sqrt 3 * DG - Dinit)) / kp) =
          -Real.log (Real.sqrt 3 * DG / (Real.sqrt 3 * DG - Dinit)) by field_simp [hkp.ne'],
        Real.exp_neg, Real.exp_log (div_pos hsDG_pos (sub_pos.mpr hAss3)), inv_div]
    rw [hexp, mul_div_cancel₀ _ hsDG_pos.ne']; ring
  have hφ_thi : φ t_hi < 0 := by
    dsimp [φ]; rw [hD_thi, zero_sub, neg_lt_zero]; exact threeRobotCritDist_pos hDs
  obtain ⟨t₀, ht₀_Icc, hφ_t₀⟩ := intermediate_value_Icc' ht_hi_pos.le hφ_cont.continuousOn
    ⟨hφ_thi.le, hφ0.le⟩
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_Icc.1 fun h ↦ by rw [← h] at hφ_t₀; linarith
  have hset_eq : {t : ℝ | 0 ≤ t ∧
      threeRobotPhase1Dist Dinit DG kp t ≤ threeRobotCritDistTime γ Ds DG kp t} = Set.Ici t₀ := by
    ext t; simp only [Set.mem_Ici, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hle⟩ ↦ hφ_anti.le_iff_ge.mp ?_, fun hge ↦ ⟨le_trans ht₀_pos.le hge, ?_⟩⟩
    · change φ t ≤ φ t₀; dsimp only [φ]; linarith
    · have hle : φ t ≤ φ t₀ := hφ_anti.antitone hge; dsimp only [φ] at hle; linarith [hφ_t₀]
  rw [show threeRobotPhase1EndTime γ Ds Dinit DG kp = t₀ by
    rw [threeRobotPhase1EndTime_def, hset_eq, csInf_Ici]]
  have hDt₀_eq : threeRobotPhase1Dist Dinit DG kp t₀ = threeRobotCritDistTime γ Ds DG kp t₀ :=
    sub_eq_zero.mp hφ_t₀
  have hDt₀_gt_Ds : Ds < threeRobotPhase1Dist Dinit DG kp t₀ := by
    rw [hDt₀_eq]; exact Ds_lt_threeRobotCritDist hγ hDs.le (mul_pos hDG_pos (Real.exp_pos _)) hkp
  have hroot_iff : ∀ t : ℝ,
      threeRobotPhase1Dist Dinit DG kp t = threeRobotCritDistTime γ Ds DG kp t ↔ t = t₀ :=
    fun t ↦ by rw [← sub_eq_zero, ← hφ_t₀]; exact hφ_anti.injective.eq_iff
  have hD_pos_on_Icc : ∀ t ≤ t₀, 0 < threeRobotPhase1Dist Dinit DG kp t := fun t ht ↦ by
    have hexp : Real.exp (-kp * t₀) ≤ Real.exp (-kp * t) := Real.exp_le_exp.mpr (by nlinarith)
    exact lt_of_lt_of_le (lt_trans hDs hDt₀_gt_Ds)
      (by rw [threeRobotPhase1Dist_def, threeRobotPhase1Dist_def]; nlinarith)
  let pd := threeRobotGoalConfig p₀ Dinit DG α; let p := threeRobotPhase1Pos p₀ Dinit DG kp α
  have hflag_lt : ∀ i j : Fin 3, j ≠ i → ∀ t ∈ Set.Ico 0 t₀,
      feasibilityFlag γ Ds (p t i) (p t j) (nominalControl kp (pd i) (p t i)) < 0 :=
    fun i j hij t ht ↦ by
      rw [feasibilityFlag_threeRobotPhase1Pos p₀ hDinit_pos.ne' γ Ds DG kp α t hij,
        threeRobotQuadraticFlag_lt_zero_iff hγ hDs (hD_pos_on_Icc t ht.2.le).le,
        ← threeRobotCritDistTime_def]
      exact sub_pos.mp (hφ_t₀ ▸ hφ_anti ht.2)
  have hflag_eq_t₀ : ∀ i j : Fin 3, j ≠ i →
      feasibilityFlag γ Ds (p t₀ i) (p t₀ j) (nominalControl kp (pd i) (p t₀ i)) = 0 :=
    fun i j hij ↦ by
      rw [feasibilityFlag_threeRobotPhase1Pos p₀ hDinit_pos.ne' γ Ds DG kp α t₀ hij,
        threeRobotQuadraticFlag_eq_zero_iff hγ hDs (hD_pos_on_Icc t₀ le_rfl).le,
        ← threeRobotCritDistTime_def]
      exact hDt₀_eq
  refine ⟨ht₀_pos, hDt₀_gt_Ds, hDt₀_eq, hroot_iff, fun i j hij ↦ ?_, fun t ht i ↦ ?_⟩
  · refine ⟨hflag_lt i j hij, hflag_eq_t₀ i j hij, fun t _ hDt_nn ↦ ?_, ?_⟩
    · rw [feasibilityFlag_threeRobotPhase1Pos p₀ hDinit_pos.ne' γ Ds DG kp α t hij,
        threeRobotQuadraticFlag_eq_zero_iff hγ hDs hDt_nn, ← threeRobotCritDistTime_def]
      exact hroot_iff t
    · exact le_antisymm (csInf_le ⟨0, fun _ hs ↦ hs.1⟩ ⟨ht₀_pos.le, hflag_eq_t₀ i j hij⟩)
        (le_csInf ⟨t₀, ht₀_pos.le, hflag_eq_t₀ i j hij⟩ fun s hs ↦ by
          by_contra hlt; exact (hflag_lt i j hij s ⟨hs.1, not_le.mp hlt⟩).ne hs.2)
  · refine isCBFQPOptimal_self_of_feasible (isCBFQPFeasible_iff.mpr fun j hj ↦ ?_)
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact ((feasibilityFlag_eq_zero_iff _ _ _ _ _).mp (hflag_eq_t₀ i j hj)).le
    · exact ((feasibilityFlag_lt_zero_iff _ _ _ _ _).mp (hflag_lt i j hj t ⟨ht.1, hlt⟩)).le

/-! ## 4. Phase 2 Closed-Form Dynamics, KKT Optimality, and Asymptotic Deadlock
(`\label{threecontrolopt}`, `\label{initialpositions_attina2}`, `\label{deadlock_12_rhs1}`,
`\label{deadlock_12_rhs2}`, `\label{dtsolution}`, `\label{lemma8}`, `\label{lemma8_appendix}`) -/

/-- Phase 2 closed-form inter-robot distance $D(t) = \sqrt{(D(t_1)^2 - D_s^2)e^{-\gamma(t - t_1)}
+ D_s^2}$. -/
noncomputable def threeRobotPhase2Dist (γ Ds t₁ Dt₁ t : ℝ) : ℝ :=
  Real.sqrt ((Dt₁ ^ 2 - Ds ^ 2) * Real.exp (-γ * (t - t₁)) + Ds ^ 2)
theorem threeRobotPhase2Dist_def (γ Ds t₁ Dt₁ t : ℝ) : threeRobotPhase2Dist γ Ds t₁ Dt₁ t =
      Real.sqrt ((Dt₁ ^ 2 - Ds ^ 2) * Real.exp (-γ * (t - t₁)) + Ds ^ 2) := by rfl
@[simp] theorem threeRobotPhase2Dist_self (γ Ds t₁ : ℝ) {Dt₁ : ℝ} (hDt₁ : 0 ≤ Dt₁) :
    threeRobotPhase2Dist γ Ds t₁ Dt₁ t₁ = Dt₁ := by
  rw [threeRobotPhase2Dist_def, sub_self, mul_zero, Real.exp_zero, mul_one, sub_add_cancel,
    Real.sqrt_sq hDt₁]

/-- For $D_s \ge 0$ and $D_s < D(t_1)$, `threeRobotPhase2Dist` strictly exceeds $D_s$. -/
theorem Ds_lt_threeRobotPhase2Dist (γ : ℝ) {Ds : ℝ} (hDs : 0 ≤ Ds) (t₁ : ℝ) {Dt₁ : ℝ}
    (hDt₁ : Ds < Dt₁) (t : ℝ) : Ds < threeRobotPhase2Dist γ Ds t₁ Dt₁ t := by
  rw [threeRobotPhase2Dist_def]; conv_lhs => rw [← Real.sqrt_sq hDs]
  have hdiff : 0 < Dt₁ ^ 2 - Ds ^ 2 :=
    sub_pos.mpr ((sq_lt_sq₀ hDs (lt_of_le_of_lt hDs hDt₁).le).mpr hDt₁)
  have hexp : 0 < Real.exp (-γ * (t - t₁)) := Real.exp_pos _
  exact Real.sqrt_lt_sqrt (sq_nonneg Ds) (by linarith [mul_pos hdiff hexp])

/-- For $\gamma \ge 0$, $0 \le D_s \le D(t_1)$, and $t \ge t_1$, $D(t) \le D(t_1)$. -/
theorem threeRobotPhase2Dist_le_init {γ : ℝ} (hγ : 0 ≤ γ) {Ds : ℝ} (hDs : 0 ≤ Ds) {t₁ Dt₁ t : ℝ}
    (hDt₁ : Ds ≤ Dt₁) (ht : t₁ ≤ t) : threeRobotPhase2Dist γ Ds t₁ Dt₁ t ≤ Dt₁ := by
  rw [threeRobotPhase2Dist_def]; conv_rhs => rw [← Real.sqrt_sq (le_trans hDs hDt₁)]
  have hdiff := sub_nonneg.mpr ((sq_le_sq₀ hDs (le_trans hDs hDt₁)).mpr hDt₁)
  have hexp := Real.exp_le_one_iff.mpr (by nlinarith : -γ * (t - t₁) ≤ 0)
  exact Real.sqrt_le_sqrt (by nlinarith)

private theorem threeRobotPhase2Dist_sq (γ : ℝ) {Ds : ℝ} (hDs : 0 ≤ Ds) (t₁ : ℝ) {Dt₁ : ℝ}
    (hDt₁ : Ds ≤ Dt₁) (t : ℝ) : threeRobotPhase2Dist γ Ds t₁ Dt₁ t ^ 2 =
      (Dt₁ ^ 2 - Ds ^ 2) * Real.exp (-γ * (t - t₁)) + Ds ^ 2 := by
  rw [threeRobotPhase2Dist_def]
  have hdiff := sub_nonneg.mpr ((sq_le_sq₀ hDs (le_trans hDs hDt₁)).mpr hDt₁)
  exact Real.sq_sqrt (by positivity)

/-- Time derivative $\dot{D}(t) = -\gamma\frac{D(t)^2 - D_s^2}{2D(t)}$ of `threeRobotPhase2Dist`. -/
theorem hasDerivAt_threeRobotPhase2Dist (γ : ℝ) {Ds : ℝ} (hDs : 0 < Ds) (t₁ : ℝ) {Dt₁ : ℝ}
    (hDt₁ : Ds < Dt₁) (t : ℝ) : HasDerivAt (threeRobotPhase2Dist γ Ds t₁ Dt₁)
      (-γ * (threeRobotPhase2Dist γ Ds t₁ Dt₁ t ^ 2 - Ds ^ 2) /
        (2 * threeRobotPhase2Dist γ Ds t₁ Dt₁ t)) t := by
  have hlin : HasDerivAt (fun s ↦ -γ * (s - t₁)) (-γ) t := by
    simpa using ((hasDerivAt_id t).sub_const t₁).const_mul (-γ)
  have hexp : HasDerivAt (fun s ↦ (Dt₁ ^ 2 - Ds ^ 2) * Real.exp (-γ * (s - t₁)) + Ds ^ 2)
      (-γ * (Dt₁ ^ 2 - Ds ^ 2) * Real.exp (-γ * (t - t₁))) t :=
    ((hlin.exp.const_mul (Dt₁ ^ 2 - Ds ^ 2)).add_const (Ds ^ 2)).congr_deriv (by ring)
  have hdiff := sub_pos.mpr ((sq_lt_sq₀ hDs.le (lt_trans hDs hDt₁).le).mpr hDt₁)
  rw [threeRobotPhase2Dist_def]
  exact (hexp.sqrt (by positivity)).congr_deriv
    (by rw [← threeRobotPhase2Dist_def, threeRobotPhase2Dist_sq γ hDs.le t₁ hDt₁.le t]; ring)

/-- Phase 2 closed-form position $\boldsymbol{p}_i(t) = \boldsymbol{c} -
\frac{D(t)}{\sqrt{3}}\hat{\boldsymbol{e}}_{\alpha + (4i + 1)\pi/6}$. -/
noncomputable def threeRobotPhase2Pos (p₀ : Vec2) (γ Ds Dinit α t₁ Dt₁ t : ℝ) (i : Fin 3) :
    Vec2 := threeRobotCentroid (threeRobotInitConfig p₀ Dinit α) -
    (threeRobotPhase2Dist γ Ds t₁ Dt₁ t / Real.sqrt 3) • unitDir (α + (4 * (i : ℝ) + 1) * π / 6)
theorem threeRobotPhase2Pos_def (p₀ : Vec2) (γ Ds Dinit α t₁ Dt₁ t : ℝ) (i : Fin 3) :
    threeRobotPhase2Pos p₀ γ Ds Dinit α t₁ Dt₁ t i =
      threeRobotCentroid (threeRobotInitConfig p₀ Dinit α) -
        (threeRobotPhase2Dist γ Ds t₁ Dt₁ t / Real.sqrt 3) •
          unitDir (α + (4 * (i : ℝ) + 1) * π / 6) := by rfl

/-- Equilateral vertex representation and fixed centroid $\boldsymbol{c}$ during Phase 2. -/
theorem threeRobotPhase2Pos_vertices (p₀ : Vec2) (γ Ds Dinit α t₁ Dt₁ t : ℝ) :
    let p := threeRobotPhase2Pos p₀ γ Ds Dinit α t₁ Dt₁ t
    let D := threeRobotPhase2Dist γ Ds t₁ Dt₁ t
    threeRobotCentroid p = threeRobotCentroid (threeRobotInitConfig p₀ Dinit α) ∧
      p 1 = p 0 + D • unitDir α ∧ p 2 = p 1 + D • unitDir (α + 2 * π / 3) :=
  ⟨threeRobotCentroid_equiConfig _ _ _, equiConfig_one_eq_add _ _ _, equiConfig_two_eq_add _ _ _⟩

/-- Time derivative $\dot{\boldsymbol{p}}_i(t) = \sqrt{3}\gamma\frac{D(t)^2 - D_s^2}{6D(t)}
\hat{\boldsymbol{e}}_{\alpha + (4i + 1)\pi/6}$ of robot $i$'s Phase 2 trajectory. -/
theorem hasDerivAt_threeRobotPhase2Pos (p₀ : Vec2) (γ : ℝ) {Ds : ℝ} (hDs : 0 < Ds)
    (Dinit α t₁ : ℝ) {Dt₁ : ℝ} (hDt₁ : Ds < Dt₁) (t : ℝ) (i : Fin 3) :
    let D := threeRobotPhase2Dist γ Ds t₁ Dt₁
    HasDerivAt (fun s ↦ threeRobotPhase2Pos p₀ γ Ds Dinit α t₁ Dt₁ s i)
      ((Real.sqrt 3 * γ * (D t ^ 2 - Ds ^ 2) / (6 * D t)) •
        unitDir (α + (4 * (i : ℝ) + 1) * π / 6)) t := by
  dsimp only; have hD := hasDerivAt_threeRobotPhase2Dist γ hDs t₁ hDt₁ t
  have hDt_pos := lt_trans hDs (Ds_lt_threeRobotPhase2Dist γ hDs.le t₁ hDt₁ t)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  refine ((hasDerivAt_const t _).sub ((hD.div_const (Real.sqrt 3)).smul_const _)).congr_deriv ?_
  rw [zero_sub, ← neg_smul]; congr 1; field_simp [hDt_pos.ne', hne]
  rw [Real.sq_sqrt (by norm_num)]; ring

/-- Time derivative $\dot{\Delta\boldsymbol{p}}_{12}(t) = \gamma\frac{D(t)^2 - D_s^2}{2D(t)}
\hat{\boldsymbol{e}}_\alpha$ of $\Delta\boldsymbol{p}_{12}$ in Phase 2. -/
theorem hasDerivAt_relPos_threeRobotPhase2Pos (p₀ : Vec2) (γ : ℝ) {Ds : ℝ} (hDs : 0 < Ds)
    (Dinit α t₁ : ℝ) {Dt₁ : ℝ} (hDt₁ : Ds < Dt₁) (t : ℝ) :
    let p := threeRobotPhase2Pos p₀ γ Ds Dinit α t₁ Dt₁; let D := threeRobotPhase2Dist γ Ds t₁ Dt₁
    HasDerivAt (fun s ↦ relPos (p s 0) (p s 1))
      ((γ * (D t ^ 2 - Ds ^ 2) / (2 * D t)) • unitDir α) t := by
  dsimp only
  have heq : (fun s ↦ relPos (threeRobotPhase2Pos p₀ γ Ds Dinit α t₁ Dt₁ s 0)
      (threeRobotPhase2Pos p₀ γ Ds Dinit α t₁ Dt₁ s 1)) =
      fun s ↦ -threeRobotPhase2Dist γ Ds t₁ Dt₁ s • unitDir α := funext fun s ↦ by
    rw [(threeRobotPhase2Pos_vertices p₀ γ Ds Dinit α t₁ Dt₁ s).2.1, relPos_def,
      sub_add_cancel_left, neg_smul]
  rw [heq]; exact ((hasDerivAt_threeRobotPhase2Dist γ hDs t₁ hDt₁ t).neg.smul_const _).congr_deriv
    (by congr 1; ring)

private theorem half_mul_rate_sub {γ Ds Dinit DG kp D : ℝ} (hD : D ≠ 0) :
    (D / 2) * (kp * (Real.sqrt 3 * DG - Dinit + D) - γ * (D ^ 2 - Ds ^ 2) / (2 * D)) =
      (kp / 2) * (Real.sqrt 3 * DG - Dinit + D) * D - (γ / 4) * (D ^ 2 - Ds ^ 2) := by
  field_simp [hD]; ring

private theorem phase2_active_rate_le_nominal {γ Ds Dinit DG kp Dt₁ D : ℝ} (hDs : 0 < Ds)
    (hkp : 0 < kp) (hAss3 : Dinit < Real.sqrt 3 * DG) (hkp_lt : kp ≤ γ / 2) (hDs_lt : Ds < Dt₁)
    (hD_lo : Ds ≤ D) (hD_hi : D ≤ Dt₁)
    (hF_Dt₁ : 0 ≤ (kp / 2) * (Real.sqrt 3 * DG - Dinit + Dt₁) * Dt₁ -
      (γ / 4) * (Dt₁ ^ 2 - Ds ^ 2)) :
    γ * (D ^ 2 - Ds ^ 2) / (2 * D) ≤ kp * (Real.sqrt 3 * DG - Dinit + D) := by
  let F : ℝ → ℝ := fun x ↦
    (kp / 2) * (Real.sqrt 3 * DG - Dinit + x) * x - (γ / 4) * (x ^ 2 - Ds ^ 2)
  change 0 ≤ F Dt₁ at hF_Dt₁
  have hF_Ds : 0 < F Ds := by
    dsimp [F]; rw [sub_self, mul_zero, sub_zero]
    exact mul_pos (mul_pos (by positivity) (by linarith)) hDs
  have hident : (Dt₁ - Ds) * F D = (Dt₁ - D) * F Ds + (D - Ds) * F Dt₁ +
      ((γ - 2 * kp) / 4) * (Dt₁ - D) * (D - Ds) * (Dt₁ - Ds) := by dsimp [F]; ring
  have h3 := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : 0 ≤ (γ - 2 * kp) / 4)
    (sub_nonneg.mpr hD_hi)) (sub_nonneg.mpr hD_lo)) (sub_nonneg.mpr hDs_lt.le)
  have hFD_nn : 0 ≤ F D := nonneg_of_mul_nonneg_right
    (by rw [hident]; linarith [mul_nonneg (sub_nonneg.mpr hD_hi) hF_Ds.le,
      mul_nonneg (sub_nonneg.mpr hD_lo) hF_Dt₁]) (sub_pos.mpr hDs_lt)
  dsimp [F] at hFD_nn; rw [← half_mul_rate_sub (lt_of_lt_of_le hDs hD_lo).ne'] at hFD_nn
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hFD_nn (by linarith))

private theorem phase1_end_flag_eq_zero {γ Ds Dinit DG kp : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds)
    (hkp : 0 < kp) (hAss3 : Dinit < Real.sqrt 3 * DG)
    (hAss4 : threeRobotCritDist γ Ds DG kp < Dinit) :
    let Dt₁ := threeRobotPhase1Dist Dinit DG kp (threeRobotPhase1EndTime γ Ds Dinit DG kp)
    (kp / 2) * (Real.sqrt 3 * DG - Dinit + Dt₁) * Dt₁ - (γ / 4) * (Dt₁ ^ 2 - Ds ^ 2) = 0 := by
  dsimp only; have hDinit_pos : 0 < Dinit := lt_trans (threeRobotCritDist_pos hDs) hAss4
  obtain ⟨_, _, _, _, hpair, _⟩ := threeRobot_lemma7 (α := 0) 0 hγ hDs hkp hAss3 hAss4
  have hij : (1 : Fin 3) ≠ 0 := by decide
  have h0 := (hpair 0 1 hij).2.1; dsimp only at h0
  rwa [congrFun (threeRobotPhase1Pos_eq_equiConfig 0 hDinit_pos.ne' DG kp 0 _) 0,
    congrFun (threeRobotPhase1Pos_eq_equiConfig 0 hDinit_pos.ne' DG kp 0 _) 1,
    feasibilityFlag_equiConfig_nominalControl 0 hDinit_pos.ne' γ Ds DG kp 0 _ hij] at h0

/-- Symmetric Phase 2 KKT multiplier $\mu_{ij}(t)$ on `threeRobotPhase2Pos`. -/
noncomputable def threeRobotPhase2Multiplier (γ Ds Dinit DG kp t₁ Dt₁ t : ℝ) (i j : Fin 3) : ℝ :=
  let D := threeRobotPhase2Dist γ Ds t₁ Dt₁ t
  if j = i then 0
  else (2 / (3 * D)) * max 0 (kp * (Real.sqrt 3 * DG - Dinit + D) - γ * (D ^ 2 - Ds ^ 2) / (2 * D))

/-- Throughout Phase 2 ($t \ge t_1$), the Phase 2 velocity and `threeRobotPhase2Multiplier`
satisfy `IsCBFKKT` for every robot $i \in \mathrm{Fin}\,3$. -/
theorem isCBFKKT_threeRobotPhase2Pos (p₀ : Vec2) {γ Ds Dinit DG kp α : ℝ} (hγ : 0 < γ)
    (hDs : 0 < Ds) (hkp : 0 < kp) (hAss3 : Dinit < Real.sqrt 3 * DG)
    (hAss4 : threeRobotCritDist γ Ds DG kp < Dinit) {t : ℝ}
    (ht : threeRobotPhase1EndTime γ Ds Dinit DG kp ≤ t) (i : Fin 3) :
    let t₁ := threeRobotPhase1EndTime γ Ds Dinit DG kp
    let Dt₁ := threeRobotPhase1Dist Dinit DG kp t₁
    let p := threeRobotPhase2Pos p₀ γ Ds Dinit α t₁ Dt₁ t
    let D := threeRobotPhase2Dist γ Ds t₁ Dt₁ t
    IsCBFKKT γ Ds p i (nominalControl kp (threeRobotGoalConfig p₀ Dinit DG α i) (p i))
      ((Real.sqrt 3 * γ * (D ^ 2 - Ds ^ 2) / (6 * D)) • unitDir (α + (4 * (i : ℝ) + 1) * π / 6))
      (threeRobotPhase2Multiplier γ Ds Dinit DG kp t₁ Dt₁ t i) := by
  dsimp only; set t₁ := threeRobotPhase1EndTime γ Ds Dinit DG kp
  set Dt₁ := threeRobotPhase1Dist Dinit DG kp t₁
  have hDinit_pos : 0 < Dinit := lt_trans (threeRobotCritDist_pos hDs) hAss4
  have hkp_lt : kp < γ / 2 := kp_lt_half_gamma_of_threeRobotCritDist_lt hγ hDs hkp hAss4 hAss3
  obtain ⟨_, hDt₁_gt_Ds, _, _, _, _⟩ := threeRobot_lemma7 (α := α) p₀ hγ hDs hkp hAss3 hAss4
  set D := threeRobotPhase2Dist γ Ds t₁ Dt₁ t
  have hD_gt_Ds : Ds < D := Ds_lt_threeRobotPhase2Dist γ hDs.le t₁ hDt₁_gt_Ds t
  have hD_pos : 0 < D := lt_trans hDs hD_gt_Ds
  have hrate_le := phase2_active_rate_le_nominal hDs hkp hAss3 hkp_lt.le hDt₁_gt_Ds hD_gt_Ds.le
    (threeRobotPhase2Dist_le_init hγ.le hDs.le hDt₁_gt_Ds.le ht)
    (phase1_end_flag_eq_zero hγ hDs hkp hAss3 hAss4).ge
  have hkkt := isCBFKKT_equiConfig p₀ hDinit_pos.ne' γ Ds DG kp α hD_pos i; dsimp only at hkkt
  have hu_eq : (min (kp * (Real.sqrt 3 * DG - Dinit + D)) (γ * (D ^ 2 - Ds ^ 2) / (2 * D)) /
      Real.sqrt 3) • unitDir (threeRobotRayAngle α i) =
      (Real.sqrt 3 * γ * (D ^ 2 - Ds ^ 2) / (6 * D)) •
        unitDir (α + (4 * (i : ℝ) + 1) * π / 6) := by
    rw [min_eq_right hrate_le]; dsimp [threeRobotRayAngle]; congr 1
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hD_pos.ne', hne]; rw [Real.sq_sqrt (by norm_num)]; ring
  rwa [hu_eq] at hkkt

/-- Throughout Phase 2 ($t \ge t_1$), the Phase 2 velocity is the unique global optimal control of
robot $i$'s CBF-QP. -/
theorem isCBFQPOptimal_threeRobotPhase2Pos (p₀ : Vec2) {γ Ds Dinit DG kp α : ℝ} (hγ : 0 < γ)
    (hDs : 0 < Ds) (hkp : 0 < kp) (hAss3 : Dinit < Real.sqrt 3 * DG)
    (hAss4 : threeRobotCritDist γ Ds DG kp < Dinit) {t : ℝ}
    (ht : threeRobotPhase1EndTime γ Ds Dinit DG kp ≤ t) (i : Fin 3) :
    let t₁ := threeRobotPhase1EndTime γ Ds Dinit DG kp
    let Dt₁ := threeRobotPhase1Dist Dinit DG kp t₁
    let p := threeRobotPhase2Pos p₀ γ Ds Dinit α t₁ Dt₁ t
    let D := threeRobotPhase2Dist γ Ds t₁ Dt₁ t
    IsCBFQPOptimal γ Ds p i (nominalControl kp (threeRobotGoalConfig p₀ Dinit DG α i) (p i))
      ((Real.sqrt 3 * γ * (D ^ 2 - Ds ^ 2) / (6 * D)) •
        unitDir (α + (4 * (i : ℝ) + 1) * π / 6)) :=
  isCBFQPOptimal_of_isCBFKKT (isCBFKKT_threeRobotPhase2Pos p₀ hγ hDs hkp hAss3 hAss4 ht i)

/-- Asymptotic equilateral deadlock configuration $\boldsymbol{p}_{\infty, i} = \boldsymbol{c} -
\frac{D_s}{\sqrt{3}}\hat{\boldsymbol{e}}_{\alpha + (4i + 1)\pi/6}$. -/
noncomputable def threeRobotDeadlockConfig (p₀ : Vec2) (Ds Dinit α : ℝ) (i : Fin 3) : Vec2 :=
  threeRobotCentroid (threeRobotInitConfig p₀ Dinit α) -
    (Ds / Real.sqrt 3) • unitDir (α + (4 * (i : ℝ) + 1) * π / 6)
theorem threeRobotDeadlockConfig_def (p₀ : Vec2) (Ds Dinit α : ℝ) (i : Fin 3) :
    threeRobotDeadlockConfig p₀ Ds Dinit α i =
      threeRobotCentroid (threeRobotInitConfig p₀ Dinit α) -
        (Ds / Real.sqrt 3) • unitDir (α + (4 * (i : ℝ) + 1) * π / 6) := by rfl

/-- Under $\gamma > 0$, $D_s > 0$, $D_{\mathrm{init}} \ne 0$, $D_{\mathrm{init}} < \sqrt{3}D_G$,
and $k_p > 0$, `threeRobotDeadlockConfig` belongs to `systemDeadlockSet`. -/
theorem threeRobotDeadlockConfig_mem_systemDeadlockSet (p₀ : Vec2) {γ Ds Dinit DG kp α : ℝ}
    (hγ : 0 < γ) (hDs : 0 < Ds) (hDinit : Dinit ≠ 0) (hAss3 : Dinit < Real.sqrt 3 * DG)
    (hkp : 0 < kp) : threeRobotDeadlockConfig p₀ Ds Dinit α ∈
      systemDeadlockSet γ Ds (fun _ ↦ kp) (threeRobotGoalConfig p₀ Dinit DG α) := by
  rw [mem_systemDeadlockSet_iff_forall_isRobotInDeadlock hγ hDs.le]
  intro i; rw [isRobotInDeadlock_def]
  have hp_eq : threeRobotDeadlockConfig p₀ Ds Dinit α =
      equiConfig (threeRobotCentroid (threeRobotInitConfig p₀ Dinit α)) Ds α := rfl
  refine ⟨?_, fun heq ↦ ?_⟩
  · rw [hp_eq]; have hkkt := isCBFKKT_equiConfig p₀ hDinit γ Ds DG kp α hDs i; dsimp only at hkkt
    rw [sub_self, mul_zero, zero_div, min_eq_right (mul_pos hkp (by linarith)).le, zero_div,
      zero_smul] at hkkt
    exact isCBFQPOptimal_of_isCBFKKT hkkt
  · have hnom := congrArg (fun v ↦ ‖nominalControl kp (threeRobotGoalConfig p₀ Dinit DG α i) v‖) heq
    rw [nominalControl_self, hp_eq, nominalControl_equiConfig p₀ hDinit DG kp α Ds i,
      norm_smul_unitDir, norm_zero] at hnom
    have hpos : 0 < kp * (Real.sqrt 3 * DG - Dinit + Ds) / Real.sqrt 3 :=
      div_pos (mul_pos hkp (by linarith)) (by positivity)
    rw [abs_of_pos hpos] at hnom; linarith

private theorem tendsto_active_rate_zero {D : ℝ → ℝ} {Ds : ℝ} (hDs : 0 < Ds)
    (hD : Tendsto D atTop (𝓝 Ds)) (c k : ℝ) (hk : 0 < k) :
    Tendsto (fun t ↦ c * (D t ^ 2 - Ds ^ 2) / (k * D t)) atTop (𝓝 0) := by
  have hnum := Tendsto.const_mul c ((hD.pow 2).sub (tendsto_const_nhds (x := Ds ^ 2)))
  rw [sub_self, mul_zero] at hnum
  have hdiv := hnum.div (Tendsto.const_mul k hD) (mul_pos hk hDs).ne'
  rw [zero_div] at hdiv; exact hdiv

/-- In Phase 2 (for $\gamma > 0$, $D_s > 0$, $D_{\mathrm{init}} \ne 0$, $D_{\mathrm{init}} <
\sqrt{3}D_G$, $k_p > 0$, and $D_s < D(t_1)$), as $t \to \infty$, every pairwise distance converges
to $D_s$, every velocity converges to $\boldsymbol{0}$, $\Delta\boldsymbol{p}_{12}(t) \to
-D_s\hat{\boldsymbol{e}}_\alpha \ne \Delta\boldsymbol{p}_{d_{12}}$, and $\boldsymbol{p}(t)$
converges to `threeRobotDeadlockConfig` in `systemDeadlockSet`. -/
theorem threeRobot_lemma8 (p₀ : Vec2) {γ Ds Dinit DG kp α t₁ Dt₁ : ℝ} (hγ : 0 < γ)
    (hDs : 0 < Ds) (hDinit : Dinit ≠ 0) (hAss3 : Dinit < Real.sqrt 3 * DG) (hkp : 0 < kp)
    (hDt₁ : Ds < Dt₁) :
    let D := threeRobotPhase2Dist γ Ds t₁ Dt₁; let pd := threeRobotGoalConfig p₀ Dinit DG α
    let p := threeRobotPhase2Pos p₀ γ Ds Dinit α t₁ Dt₁
    let pInf := threeRobotDeadlockConfig p₀ Ds Dinit α
    Tendsto D atTop (𝓝 Ds) ∧
      (∀ i j : Fin 3, i ≠ j → Tendsto (fun t ↦ ‖relPos (p t i) (p t j)‖) atTop (𝓝 Ds)) ∧
      (∀ i : Fin 3, Tendsto (fun t ↦ (Real.sqrt 3 * γ * (D t ^ 2 - Ds ^ 2) / (6 * D t)) •
        unitDir (α + (4 * (i : ℝ) + 1) * π / 6)) atTop (𝓝 0)) ∧
      Tendsto (fun t ↦ relPos (p t 0) (p t 1)) atTop (𝓝 (-Ds • unitDir α)) ∧
      -Ds • unitDir α ≠ relPos (pd 0) (pd 1) ∧ Tendsto p atTop (𝓝 pInf) ∧
      pInf ∈ systemDeadlockSet γ Ds (fun _ ↦ kp) pd := by
  dsimp only
  let D := threeRobotPhase2Dist γ Ds t₁ Dt₁; let p := threeRobotPhase2Pos p₀ γ Ds Dinit α t₁ Dt₁
  have hexp : Tendsto (fun t ↦ (Dt₁ ^ 2 - Ds ^ 2) * Real.exp (-γ * (t - t₁))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ t - t₁) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-t₁) tendsto_id
    have h2 : Tendsto (fun t ↦ -γ * (t - t₁)) atTop atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop hγ)).congr fun _ ↦ by dsimp; ring
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul (Dt₁ ^ 2 - Ds ^ 2)
  have hD_tendsto : Tendsto D atTop (𝓝 Ds) := by
    have hsqrt := (hexp.add (tendsto_const_nhds (x := Ds ^ 2))).sqrt
    rwa [zero_add, Real.sqrt_sq hDs.le] at hsqrt
  have hrel_tendsto : Tendsto (fun t ↦ relPos (p t 0) (p t 1)) atTop (𝓝 (-Ds • unitDir α)) := by
    refine (by simpa [neg_smul] using hD_tendsto.neg.smul_const (unitDir α) :
      Tendsto (fun t ↦ -D t • unitDir α) _ _).congr fun t ↦ ?_
    dsimp only [p]
    rw [(threeRobotPhase2Pos_vertices p₀ γ Ds Dinit α t₁ Dt₁ t).2.1, relPos_def,
      sub_add_cancel_left, neg_smul]
  have hne_goal : -Ds • unitDir α ≠
      relPos (threeRobotGoalConfig p₀ Dinit DG α 0) (threeRobotGoalConfig p₀ Dinit DG α 1) := by
    rw [relPos_threeRobotGoalConfig_zero_one p₀ hDinit DG α]; intro h
    have hinner := congrArg (fun v ↦ ⟪v, unitDir α⟫) h
    rw [real_inner_smul_left, real_inner_smul_left, inner_unitDir_self, mul_one, mul_one] at hinner
    linarith
  refine ⟨hD_tendsto, fun i j hij ↦ hD_tendsto.congr fun t ↦ ?_, fun i ↦ ?_, hrel_tendsto,
    hne_goal, tendsto_pi_nhds.mpr fun i ↦ tendsto_const_nhds.sub
      ((hD_tendsto.div_const (Real.sqrt 3)).smul_const (unitDir (α + (4 * (i : ℝ) + 1) * π / 6))),
    threeRobotDeadlockConfig_mem_systemDeadlockSet p₀ hγ hDs hDinit hAss3 hkp⟩
  · symm; change ‖relPos (equiConfig _ _ α i) (equiConfig _ _ α j)‖ = _
    rw [norm_relPos_equiConfig _ _ _ hij,
      abs_of_pos (lt_trans hDs (Ds_lt_threeRobotPhase2Dist γ hDs.le t₁ hDt₁ t))]
  · simpa using (tendsto_active_rate_zero hDs hD_tendsto (Real.sqrt 3 * γ) 6
      (by norm_num)).smul_const (unitDir (α + (4 * (i : ℝ) + 1) * π / 6))

/-! ## 5. Unconditional Closed-Loop Trajectory, Global Deadlock Theorem, Stitching, and
Non-Vacuity (`\label{ass3}`, `\label{threerobottheorem}`, `\label{ass4}`) -/

private noncomputable def threeRobotSideODEVec (γ Ds Dinit DG kp x : ℝ) : ℝ :=
  let z := max (min x (max Ds Dinit)) Ds
  if 0 < Ds then -min (kp * (Real.sqrt 3 * DG - Dinit + z)) (γ * (z ^ 2 - Ds ^ 2) / (2 * z)) else 0

private lemma lipschitzWith_threeRobotSideODEVec (γ Ds Dinit DG kp : ℝ) :
    LipschitzWith ⟨|kp| + |γ|, by positivity⟩ (threeRobotSideODEVec γ Ds Dinit DG kp) := by
  have hclamp : LipschitzWith 1 (fun x : ℝ ↦ max (min x (max Ds Dinit)) Ds) := by
    simpa only [id_eq] using (LipschitzWith.id.min_const (max Ds Dinit)).max_const Ds
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  change |threeRobotSideODEVec γ Ds Dinit DG kp x -
      threeRobotSideODEVec γ Ds Dinit DG kp y| ≤ (|kp| + |γ|) * |x - y|
  dsimp [threeRobotSideODEVec]; split_ifs with hDs
  · set u := max (min x (max Ds Dinit)) Ds; set w := max (min y (max Ds Dinit)) Ds
    have hu : Ds ≤ u := le_max_right _ _; have hw : Ds ≤ w := le_max_right _ _
    have hu_pos : 0 < u := lt_of_lt_of_le hDs hu; have hw_pos : 0 < w := lt_of_lt_of_le hDs hw
    have huw_le : |u - w| ≤ |x - y| := by simpa [Real.dist_eq, u, w] using hclamp.dist_le_mul x y
    have hg₁ : |kp * (Real.sqrt 3 * DG - Dinit + u) - kp * (Real.sqrt 3 * DG - Dinit + w)| =
        |kp| * |u - w| := by
      rw [show kp * (Real.sqrt 3 * DG - Dinit + u) - kp * (Real.sqrt 3 * DG - Dinit + w) =
        kp * (u - w) by ring, abs_mul]
    have hg₂ : |γ * (u ^ 2 - Ds ^ 2) / (2 * u) - γ * (w ^ 2 - Ds ^ 2) / (2 * w)| ≤
        |γ| * |u - w| := by
      have hident : γ * (u ^ 2 - Ds ^ 2) / (2 * u) - γ * (w ^ 2 - Ds ^ 2) / (2 * w) =
          (γ / 2) * (1 + Ds ^ 2 / (u * w)) * (u - w) := by field_simp [hu_pos.ne', hw_pos.ne']; ring
      have hdiv : Ds ^ 2 / (u * w) ≤ 1 := (div_le_one (mul_pos hu_pos hw_pos)).mpr (by nlinarith)
      have hpos_rat : 0 ≤ 1 + Ds ^ 2 / (u * w) := by positivity
      calc |γ * (u ^ 2 - Ds ^ 2) / (2 * u) - γ * (w ^ 2 - Ds ^ 2) / (2 * w)|
        _ = (|γ| / 2) * (1 + Ds ^ 2 / (u * w)) * |u - w| := by
          rw [hident, abs_mul, abs_mul, abs_div, abs_of_pos (zero_lt_two' ℝ)]
          rw [abs_of_nonneg hpos_rat]
        _ ≤ (|γ| / 2) * 2 * |u - w| := by gcongr; linarith
        _ = |γ| * |u - w| := by ring
    rw [neg_sub_neg, abs_sub_comm]
    have hmax := abs_min_sub_min_le_max
      (kp * (Real.sqrt 3 * DG - Dinit + u)) (γ * (u ^ 2 - Ds ^ 2) / (2 * u))
      (kp * (Real.sqrt 3 * DG - Dinit + w)) (γ * (w ^ 2 - Ds ^ 2) / (2 * w))
    exact le_trans (le_trans hmax (max_le
      (by rw [hg₁]; nlinarith [abs_nonneg γ, abs_nonneg (u - w)])
      (le_trans hg₂ (by nlinarith [abs_nonneg kp, abs_nonneg (u - w)]))))
      (mul_le_mul_of_nonneg_left huw_le (by positivity))
  · simp only [sub_self, abs_zero]; positivity

private lemma locallyLipschitz_threeRobotSideODEVec (γ Ds Dinit DG kp : ℝ) :
    ∀ x : ℝ, ∃ r > 0, ∃ L : ℝ≥0,
      LipschitzOnWith L (threeRobotSideODEVec γ Ds Dinit DG kp) (Metric.ball x r) :=
  fun _ ↦ ⟨1, zero_lt_one, _,
    (lipschitzWith_threeRobotSideODEVec γ Ds Dinit DG kp).lipschitzOnWith⟩

private lemma bounded_threeRobotSideODEVec (γ Ds Dinit DG kp : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖threeRobotSideODEVec γ Ds Dinit DG kp x‖ ≤ M := by
  let B : ℝ := max (max Ds Dinit) 0; have hB_nn : 0 ≤ B := le_max_right _ _
  refine ⟨|kp| * (|Real.sqrt 3 * DG - Dinit| + B) + |γ| * B, by positivity, fun x ↦ ?_⟩
  rw [Real.norm_eq_abs]; dsimp [threeRobotSideODEVec]; split_ifs with hDs
  · set z := max (min x (max Ds Dinit)) Ds
    have hz_lo : Ds ≤ z := le_max_right _ _; have hz_pos : 0 < z := lt_of_lt_of_le hDs hz_lo
    have hz_hi : z ≤ B := le_trans (max_le (min_le_right _ _) (le_max_left _ _)) (le_max_left _ _)
    have ha : |kp * (Real.sqrt 3 * DG - Dinit + z)| ≤ |kp| * (|Real.sqrt 3 * DG - Dinit| + B) := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg kp)
      linarith [abs_add_le (Real.sqrt 3 * DG - Dinit) z, abs_of_pos hz_pos]
    have hb : |γ * (z ^ 2 - Ds ^ 2) / (2 * z)| ≤ |γ| * B := by
      have hfrac_nn : 0 ≤ (z ^ 2 - Ds ^ 2) / (2 * z) :=
        div_nonneg (sub_nonneg.mpr ((sq_le_sq₀ hDs.le hz_pos.le).mpr hz_lo)) (by positivity)
      rw [mul_div_assoc, abs_mul, abs_of_nonneg hfrac_nn]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
        (abs_nonneg γ)
    rw [abs_neg]
    rcases le_total (kp * (Real.sqrt 3 * DG - Dinit + z)) (γ * (z ^ 2 - Ds ^ 2) / (2 * z))
      with hpq | hqp
    · rw [min_eq_left hpq]; linarith [abs_nonneg (γ * (z ^ 2 - Ds ^ 2) / (2 * z))]
    · rw [min_eq_right hqp]; linarith [abs_nonneg (kp * (Real.sqrt 3 * DG - Dinit + z))]
  · rw [abs_zero]; positivity

/-- Unconditional closed-loop inter-robot side length $D(t)$ solving the reduced equilateral
CBF-QP ODE from $D(0) = D_{\mathrm{init}}$. -/
noncomputable def threeRobotClosedLoopDist (γ Ds Dinit DG kp t : ℝ) : ℝ :=
  ODE.boundedLipschitzFlow (threeRobotSideODEVec γ Ds Dinit DG kp)
    (locallyLipschitz_threeRobotSideODEVec γ Ds Dinit DG kp)
    (bounded_threeRobotSideODEVec γ Ds Dinit DG kp) Dinit t
@[simp] theorem threeRobotClosedLoopDist_zero (γ Ds Dinit DG kp : ℝ) :
    threeRobotClosedLoopDist γ Ds Dinit DG kp 0 = Dinit :=
  ODE.boundedLipschitzFlow_zero _ _ _ Dinit

/-- Unconditional closed-loop three-robot trajectory $\boldsymbol{p}_i(t) = \boldsymbol{c} -
\frac{D(t)}{\sqrt{3}}\hat{\boldsymbol{e}}_{\alpha + (4i + 1)\pi/6}$. -/
noncomputable def threeRobotClosedLoopConfig (p₀ : Vec2) (γ Ds Dinit DG kp α t : ℝ)
    (i : Fin 3) : Vec2 := threeRobotCentroid (threeRobotInitConfig p₀ Dinit α) -
    (threeRobotClosedLoopDist γ Ds Dinit DG kp t / Real.sqrt 3) •
      unitDir (α + (4 * (i : ℝ) + 1) * π / 6)
theorem threeRobotClosedLoopConfig_def (p₀ : Vec2) (γ Ds Dinit DG kp α t : ℝ) (i : Fin 3) :
    threeRobotClosedLoopConfig p₀ γ Ds Dinit DG kp α t i =
      threeRobotCentroid (threeRobotInitConfig p₀ Dinit α) -
        (threeRobotClosedLoopDist γ Ds Dinit DG kp t / Real.sqrt 3) •
          unitDir (α + (4 * (i : ℝ) + 1) * π / 6) := by rfl
@[simp] theorem threeRobotClosedLoopConfig_zero (p₀ : Vec2) (γ Ds Dinit DG kp α : ℝ) :
    threeRobotClosedLoopConfig p₀ γ Ds Dinit DG kp α 0 = threeRobotInitConfig p₀ Dinit α := by
  funext i; rw [threeRobotClosedLoopConfig_def, threeRobotClosedLoopDist_zero,
    congrFun (threeRobotInitConfig_eq_equiConfig p₀ Dinit α) i]; rfl

/-- Closed-loop CBF-QP velocity vector $\boldsymbol{u}^*_i(t)$ along `threeRobotClosedLoopConfig`.
-/
noncomputable def threeRobotClosedLoopVel (γ Ds Dinit DG kp α t : ℝ) (i : Fin 3) : Vec2 :=
  let D := threeRobotClosedLoopDist γ Ds Dinit DG kp t
  (min (kp * (Real.sqrt 3 * DG - Dinit + D)) (γ * (D ^ 2 - Ds ^ 2) / (2 * D)) / Real.sqrt 3) •
    unitDir (α + (4 * (i : ℝ) + 1) * π / 6)
theorem threeRobotClosedLoopVel_def (γ Ds Dinit DG kp α t : ℝ) (i : Fin 3) :
    threeRobotClosedLoopVel γ Ds Dinit DG kp α t i =
      let D := threeRobotClosedLoopDist γ Ds Dinit DG kp t
      (min (kp * (Real.sqrt 3 * DG - Dinit + D)) (γ * (D ^ 2 - Ds ^ 2) / (2 * D)) /
        Real.sqrt 3) • unitDir (α + (4 * (i : ℝ) + 1) * π / 6) := by rfl

private theorem threeRobotSideODEVec_of_mem_Icc {γ Ds Dinit DG kp x : ℝ} (hDs : 0 < Ds)
    (hDs_le : Ds ≤ Dinit) (hx : x ∈ Set.Icc Ds Dinit) :
    threeRobotSideODEVec γ Ds Dinit DG kp x =
      -min (kp * (Real.sqrt 3 * DG - Dinit + x)) (γ * (x ^ 2 - Ds ^ 2) / (2 * x)) := by
  dsimp [threeRobotSideODEVec]; split_ifs
  rw [max_eq_right hDs_le, min_eq_left hx.2, max_eq_left hx.1]

private theorem threeRobotClosedLoopDist_bounds_and_deriv {γ Ds Dinit DG kp : ℝ} (hγ : 0 < γ)
    (hDs : 0 < Ds) (hDs_le : Ds ≤ Dinit) (hAss3 : Dinit < Real.sqrt 3 * DG) (hkp : 0 < kp) :
    let D := threeRobotClosedLoopDist γ Ds Dinit DG kp
    Antitone D ∧ (∀ t ≥ 0, Ds ≤ D t ∧ D t ≤ Dinit ∧ HasDerivAt D
      (-min (kp * (Real.sqrt 3 * DG - Dinit + D t)) (γ * (D t ^ 2 - Ds ^ 2) / (2 * D t))) t) ∧
      Tendsto D atTop (𝓝 Ds) := by
  dsimp only; let v := threeRobotSideODEVec γ Ds Dinit DG kp
  let D := threeRobotClosedLoopDist γ Ds Dinit DG kp
  have hD_deriv_v : ∀ t : ℝ, HasDerivAt D (v (D t)) t :=
    ODE.hasDerivAt_boundedLipschitzFlow v _ _ Dinit
  have hv_nonpos : ∀ x : ℝ, v x ≤ 0 := fun x ↦ by
    dsimp [v, threeRobotSideODEVec]; split_ifs; set z := max (min x (max Ds Dinit)) Ds
    have hz_lo : Ds ≤ z := le_max_right _ _; have hz_pos : 0 < z := lt_of_lt_of_le hDs hz_lo
    exact neg_nonpos.mpr (le_min (mul_nonneg hkp.le (by linarith))
      (div_nonneg (mul_nonneg hγ.le
        (sub_nonneg.mpr ((sq_le_sq₀ hDs.le hz_pos.le).mpr hz_lo))) (by positivity)))
  have hD_anti : Antitone D := antitone_of_deriv_nonpos (fun t ↦ (hD_deriv_v t).differentiableAt)
    fun t ↦ by rw [(hD_deriv_v t).deriv]; exact hv_nonpos (D t)
  have hv_eq_zero_of_le : ∀ x ≤ Ds, v x = 0 := fun x hx ↦ by
    dsimp [v, threeRobotSideODEVec]; split_ifs
    rw [max_eq_right hDs_le, min_eq_left (le_trans hx hDs_le), max_eq_right hx,
      sub_self, mul_zero, zero_div, min_eq_right (mul_nonneg hkp.le (by linarith)), neg_zero]
  have hDs_le_D : ∀ t ≥ 0, Ds ≤ D t := by
    have hbar := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (y := fun s ↦ -D s)
      (y' := fun s ↦ -v (D s)) (B := -Ds)
      (continuous_iff_continuousAt.mpr fun s ↦ (hD_deriv_v s).continuousAt).neg.continuousOn
      (fun s _ ↦ (hD_deriv_v s).neg.hasDerivWithinAt) (by simp [D, hDs_le])
      (fun s _ hgt ↦ by rw [hv_eq_zero_of_le (D s) (by linarith), neg_zero])
    exact fun t ht ↦ neg_le_neg_iff.mp (hbar t ht)
  have hD_le_Dinit : ∀ t ≥ 0, D t ≤ Dinit := fun t ht ↦ by simpa [D] using hD_anti ht
  have hD_ode : ∀ t ≥ 0, HasDerivAt D (-min (kp * (Real.sqrt 3 * DG - Dinit + D t))
      (γ * (D t ^ 2 - Ds ^ 2) / (2 * D t))) t := fun t ht ↦ by
    rw [← threeRobotSideODEVec_of_mem_Icc hDs hDs_le ⟨hDs_le_D t ht, hD_le_Dinit t ht⟩]
    exact hD_deriv_v t
  have hD_tendsto : Tendsto D atTop (𝓝 Ds) := by
    let S : Set ℝ := D '' Set.Ici 0; have hS_ne : S.Nonempty := ⟨D 0, 0, le_rfl, rfl⟩
    have hS_bdd : BddBelow S := ⟨Ds, by rintro _ ⟨t, ht, rfl⟩; exact hDs_le_D t ht⟩
    let L : ℝ := sInf S
    have hDs_le_L : Ds ≤ L := le_csInf hS_ne (by rintro _ ⟨t, ht, rfl⟩; exact hDs_le_D t ht)
    have hL_le_D : ∀ t ≥ 0, L ≤ D t := fun t ht ↦ csInf_le hS_bdd ⟨t, ht, rfl⟩
    have htend_L : Tendsto D atTop (𝓝 L) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : L < L + ε)
      exact ⟨t₀, fun t ht ↦ by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hL_le_D t (le_trans ht₀ ht)))]
        linarith [hD_anti ht]⟩
    have hL_eq : L = Ds := by
      by_contra hne; have hDs_lt_L : Ds < L := lt_of_le_of_ne hDs_le_L (Ne.symm hne)
      have hDinit_pos : 0 < Dinit := lt_of_lt_of_le hDs hDs_le
      let δ : ℝ := min (kp * (Real.sqrt 3 * DG - Dinit + Ds)) (γ * (L ^ 2 - Ds ^ 2) / (2 * Dinit))
      have hL2_gt : 0 < L ^ 2 - Ds ^ 2 :=
        sub_pos.mpr ((sq_lt_sq₀ hDs.le (lt_trans hDs hDs_lt_L).le).mpr hDs_lt_L)
      have hδ_pos : 0 < δ := lt_min (mul_pos hkp (by linarith)) (by positivity)
      have hderiv_le : ∀ s ≥ 0, -min (kp * (Real.sqrt 3 * DG - Dinit + D s))
          (γ * (D s ^ 2 - Ds ^ 2) / (2 * D s)) + δ ≤ 0 := fun s hs ↦ by
        have hDs_s := hDs_le_D s hs; have hLs := hL_le_D s hs; have hhis := hD_le_Dinit s hs
        have hDs_pos : 0 < D s := lt_of_lt_of_le hDs hDs_s
        have hL_le_Ds2 : L ^ 2 - Ds ^ 2 ≤ D s ^ 2 - Ds ^ 2 := by
          linarith [(sq_le_sq₀ (lt_trans hDs hDs_lt_L).le hDs_pos.le).mpr hLs]
        have h1 : δ ≤ kp * (Real.sqrt 3 * DG - Dinit + D s) :=
          le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left (by linarith) hkp.le)
        have h2 : δ ≤ γ * (D s ^ 2 - Ds ^ 2) / (2 * D s) :=
          le_trans (min_le_right _ _) (div_le_div₀ (mul_nonneg hγ.le (by linarith))
            (mul_le_mul_of_nonneg_left hL_le_Ds2 hγ.le) (by positivity) (by linarith))
        linarith [le_min h1 h2]
      let T : ℝ := (Dinit - Ds + 1) / δ; have hT_pos : 0 < T := div_pos (by linarith) hδ_pos
      have hanti_aux : AntitoneOn (fun s ↦ D s + δ * s) (Set.Icc 0 T) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
          (f' := fun s ↦ -min (kp * (Real.sqrt 3 * DG - Dinit + D s))
            (γ * (D s ^ 2 - Ds ^ 2) / (2 * D s)) + δ)
          (fun s hs ↦ ((hD_ode s hs.1).add
            ((hasDerivAt_id s).const_mul δ)).continuousAt.continuousWithinAt)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            exact (((hD_ode s hs.1.le).add ((hasDerivAt_id s).const_mul δ)).congr_deriv
              (by ring)).hasDerivWithinAt)
          (fun s hs ↦ by rw [interior_Icc] at hs; exact hderiv_le s hs.1.le)
      have hle_T := hanti_aux ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
      have hmul_T : δ * T = Dinit - Ds + 1 := mul_div_cancel₀ _ hδ_pos.ne'
      have hD0 : D 0 = Dinit := threeRobotClosedLoopDist_zero γ Ds Dinit DG kp
      linarith [hDs_le_D T hT_pos.le]
    rwa [hL_eq] at htend_L
  exact ⟨hD_anti, fun t ht ↦ ⟨hDs_le_D t ht, hD_le_Dinit t ht, hD_ode t ht⟩, hD_tendsto⟩

/-- Given equilateral initial positions (`threeRobotInitConfig`) and antipodal desired goals
(`threeRobotGoalConfig`) under $\gamma > 0$, $D_s > 0$, $D_s \le D_{\mathrm{init}}$,
$D_{\mathrm{init}} < \sqrt{3}D_G$, and $k_p > 0$, `threeRobotClosedLoopConfig` solves the
closed-loop CBF-QP dynamics for all $t \ge 0$, maintains safety and fixed centroid, and converges
as $t \to \infty$ to `threeRobotDeadlockConfig` in `systemDeadlockSet`. -/
theorem threeRobot_theorem2 (p₀ : Vec2) {γ Ds Dinit DG kp α : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds)
    (hDs_le : Ds ≤ Dinit) (hAss3 : Dinit < Real.sqrt 3 * DG) (hkp : 0 < kp) :
    let pd := threeRobotGoalConfig p₀ Dinit DG α
    let p := threeRobotClosedLoopConfig p₀ γ Ds Dinit DG kp α
    let u := threeRobotClosedLoopVel γ Ds Dinit DG kp α
    let pInf := threeRobotDeadlockConfig p₀ Ds Dinit α
    p 0 = threeRobotInitConfig p₀ Dinit α ∧
      (∀ t ≥ 0, ∀ i : Fin 3, HasDerivAt (fun s ↦ p s i) (u t i) t ∧
        IsCBFQPOptimal γ Ds (p t) i (nominalControl kp (pd i) (p t i)) (u t i)) ∧
      (∀ t ≥ 0, threeRobotCentroid (p t) = threeRobotCentroid (p 0) ∧
        ∀ i j : Fin 3, i ≠ j → Ds ≤ ‖relPos (p t i) (p t j)‖) ∧
      (∀ i j : Fin 3, i ≠ j → Tendsto (fun t ↦ ‖relPos (p t i) (p t j)‖) atTop (𝓝 Ds)) ∧
      (∀ i : Fin 3, Tendsto (fun t ↦ u t i) atTop (𝓝 0)) ∧
      Tendsto p atTop (𝓝 pInf) ∧ pInf ∈ systemDeadlockSet γ Ds (fun _ ↦ kp) pd := by
  dsimp only; have hDinit_pos : 0 < Dinit := lt_of_lt_of_le hDs hDs_le
  obtain ⟨_, hD_prop, hD_tendsto⟩ :=
    threeRobotClosedLoopDist_bounds_and_deriv hγ hDs hDs_le hAss3 hkp
  set D := threeRobotClosedLoopDist γ Ds Dinit DG kp
  have hp_equi : ∀ t : ℝ, threeRobotClosedLoopConfig p₀ γ Ds Dinit DG kp α t =
      equiConfig (threeRobotCentroid (threeRobotInitConfig p₀ Dinit α)) (D t) α := fun _ ↦ rfl
  refine ⟨threeRobotClosedLoopConfig_zero p₀ γ Ds Dinit DG kp α, ?_, ?_, ?_, ?_, ?_,
    threeRobotDeadlockConfig_mem_systemDeadlockSet p₀ hγ hDs hDinit_pos.ne' hAss3 hkp⟩
  · intro t ht i; obtain ⟨hlo, _, hd⟩ := hD_prop t ht
    refine ⟨((hasDerivAt_const t _).sub ((hd.div_const (Real.sqrt 3)).smul_const _)).congr_deriv
      (by rw [threeRobotClosedLoopVel_def, zero_sub, neg_div, neg_smul, neg_neg]), ?_⟩
    rw [hp_equi t, threeRobotClosedLoopVel_def]
    exact isCBFQPOptimal_of_isCBFKKT
      (isCBFKKT_equiConfig p₀ hDinit_pos.ne' γ Ds DG kp α (lt_of_lt_of_le hDs hlo) i)
  · intro t ht; obtain ⟨hlo, _, _⟩ := hD_prop t ht
    rw [threeRobotClosedLoopConfig_zero, hp_equi t, threeRobotCentroid_equiConfig]
    exact ⟨rfl, fun i j hij ↦ by
      rw [norm_relPos_equiConfig _ _ _ hij, abs_of_pos (lt_of_lt_of_le hDs hlo)]; exact hlo⟩
  · intro i j hij; refine hD_tendsto.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hp_equi t, norm_relPos_equiConfig _ _ _ hij,
      abs_of_pos (lt_of_lt_of_le hDs (hD_prop t ht).1)]
  · intro i
    have hmin : Tendsto (fun t ↦
        min (kp * (Real.sqrt 3 * DG - Dinit + D t)) (γ * (D t ^ 2 - Ds ^ 2) / (2 * D t)))
        atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_active_rate_zero hDs hD_tendsto γ 2 zero_lt_two)
        (by
          filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
          have hlo := (hD_prop t ht).1; have hDt_pos : 0 < D t := lt_of_lt_of_le hDs hlo
          exact le_min (mul_nonneg hkp.le (by linarith))
            (div_nonneg (mul_nonneg hγ.le
              (sub_nonneg.mpr ((sq_le_sq₀ hDs.le hDt_pos.le).mpr hlo))) (by positivity)))
        (Filter.Eventually.of_forall fun _ ↦ min_le_right _ _)
    have hsc : Tendsto (fun t ↦
        min (kp * (Real.sqrt 3 * DG - Dinit + D t)) (γ * (D t ^ 2 - Ds ^ 2) / (2 * D t)) /
          Real.sqrt 3) atTop (𝓝 0) := by simpa using hmin.div_const (Real.sqrt 3)
    simpa [threeRobotClosedLoopVel_def] using
      hsc.smul_const (unitDir (α + (4 * (i : ℝ) + 1) * π / 6))
  · exact tendsto_pi_nhds.mpr fun i ↦ tendsto_const_nhds.sub
      ((hD_tendsto.div_const (Real.sqrt 3)).smul_const (unitDir (α + (4 * (i : ℝ) + 1) * π / 6)))

/-- Two-phase stitching equivalence: when $\beta_+ < D_{\mathrm{init}}$,
`threeRobotClosedLoopConfig` coincides with `threeRobotPhase1Pos` on $[0, t_1]$ and with
`threeRobotPhase2Pos` on $[t_1, \infty)$. -/
theorem threeRobotClosedLoopConfig_eq_twoPhase (p₀ : Vec2) {γ Ds Dinit DG kp α : ℝ}
    (hγ : 0 < γ) (hDs : 0 < Ds) (hkp : 0 < kp) (hAss3 : Dinit < Real.sqrt 3 * DG)
    (hAss4 : threeRobotCritDist γ Ds DG kp < Dinit) :
    let t₁ := threeRobotPhase1EndTime γ Ds Dinit DG kp
    let Dt₁ := threeRobotPhase1Dist Dinit DG kp t₁
    (∀ t ∈ Set.Icc 0 t₁, threeRobotClosedLoopConfig p₀ γ Ds Dinit DG kp α t =
      threeRobotPhase1Pos p₀ Dinit DG kp α t) ∧
      (∀ t ≥ t₁, threeRobotClosedLoopConfig p₀ γ Ds Dinit DG kp α t =
        threeRobotPhase2Pos p₀ γ Ds Dinit α t₁ Dt₁ t) := by
  dsimp only; set t₁ := threeRobotPhase1EndTime γ Ds Dinit DG kp
  set Dt₁ := threeRobotPhase1Dist Dinit DG kp t₁
  have hDinit_pos : 0 < Dinit := lt_trans (threeRobotCritDist_pos hDs) hAss4
  have hkp_lt : kp < γ / 2 := kp_lt_half_gamma_of_threeRobotCritDist_lt hγ hDs hkp hAss4 hAss3
  obtain ⟨ht₁_pos, hDt₁_gt_Ds, _, _, hpair, _⟩ :=
    threeRobot_lemma7 (α := α) p₀ hγ hDs hkp hAss3 hAss4
  have hDG_pos : 0 < DG := pos_of_mul_pos_right (lt_trans hDinit_pos hAss3) (by positivity)
  have hDs_lt_Dinit : Ds < Dinit := lt_trans (Ds_lt_threeRobotCritDist hγ hDs.le hDG_pos hkp) hAss4
  let D_two : ℝ → ℝ := fun t ↦
    if t ≤ t₁ then threeRobotPhase1Dist Dinit DG kp t else threeRobotPhase2Dist γ Ds t₁ Dt₁ t
  let v := threeRobotSideODEVec γ Ds Dinit DG kp
  have hF_Dt₁_zero := phase1_end_flag_eq_zero hγ hDs hkp hAss3 hAss4
  have hDt₁_pos : 0 < Dt₁ := lt_trans hDs hDt₁_gt_Ds
  have hrate_eq_t₁ : kp * (Real.sqrt 3 * DG - Dinit + Dt₁) =
      γ * (Dt₁ ^ 2 - Ds ^ 2) / (2 * Dt₁) := by
    have hmul : (Dt₁ / 2) * (kp * (Real.sqrt 3 * DG - Dinit + Dt₁) -
        γ * (Dt₁ ^ 2 - Ds ^ 2) / (2 * Dt₁)) = 0 := by
      rw [half_mul_rate_sub hDt₁_pos.ne', hF_Dt₁_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by positivity))
  have hD_two_eq_p1 : ∀ s ≤ t₁, D_two s = threeRobotPhase1Dist Dinit DG kp s := fun s hs ↦ by
    dsimp [D_two]; split_ifs; rfl
  have hD_two_eq_p2 : ∀ s ≥ t₁, D_two s = threeRobotPhase2Dist γ Ds t₁ Dt₁ s := fun s hs ↦ by
    dsimp [D_two]; split_ifs with h
    · rw [le_antisymm h hs, threeRobotPhase2Dist_self γ Ds t₁ hDt₁_pos.le]
    · rfl
  have hD1_deriv : ∀ t ∈ Set.Icc 0 t₁,
      HasDerivWithinAt D_two (v (D_two t)) (Set.Icc 0 t₁) t := fun t ht ↦ by
    have hanti1 : Antitone (threeRobotPhase1Dist Dinit DG kp) := fun a b hab ↦ by
      rw [threeRobotPhase1Dist_def, threeRobotPhase1Dist_def]
      nlinarith [Real.exp_le_exp.mpr (by nlinarith : -kp * b ≤ -kp * a)]
    have hD1_lo : Ds ≤ threeRobotPhase1Dist Dinit DG kp t := le_trans hDt₁_gt_Ds.le (hanti1 ht.2)
    have hD1_hi : threeRobotPhase1Dist Dinit DG kp t ≤ Dinit := by simpa using hanti1 ht.1
    have hle_rate : kp * (Real.sqrt 3 * DG - Dinit + threeRobotPhase1Dist Dinit DG kp t) ≤
        γ * (threeRobotPhase1Dist Dinit DG kp t ^ 2 - Ds ^ 2) /
          (2 * threeRobotPhase1Dist Dinit DG kp t) := by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact hrate_eq_t₁.le
      · have hij : (1 : Fin 3) ≠ 0 := by decide
        have hneg := (hpair 0 1 hij).1 t ⟨ht.1, hlt⟩; dsimp only at hneg
        rw [congrFun (threeRobotPhase1Pos_eq_equiConfig p₀ hDinit_pos.ne' DG kp α t) 0,
          congrFun (threeRobotPhase1Pos_eq_equiConfig p₀ hDinit_pos.ne' DG kp α t) 1,
          feasibilityFlag_equiConfig_nominalControl p₀ hDinit_pos.ne' γ Ds DG kp α _ hij,
          ← half_mul_rate_sub (lt_of_lt_of_le hDs hD1_lo).ne'] at hneg
        by_contra hgt
        exact not_le_of_gt hneg (mul_nonneg (by linarith) (sub_nonneg.mpr (not_le.mp hgt).le))
    have hv_eq : v (D_two t) =
        -kp * (Real.sqrt 3 * DG - Dinit + threeRobotPhase1Dist Dinit DG kp t) := by
      dsimp [v]
      rw [hD_two_eq_p1 t ht.2, threeRobotSideODEVec_of_mem_Icc hDs hDs_lt_Dinit.le ⟨hD1_lo, hD1_hi⟩,
        min_eq_left hle_rate, neg_mul]
    rw [hv_eq]
    exact (hasDerivAt_threeRobotPhase1Dist Dinit DG kp t).hasDerivWithinAt.congr
      (fun s hs ↦ hD_two_eq_p1 s hs.2) (hD_two_eq_p1 t ht.2)
  have hD2_deriv : ∀ t ∈ Set.Ici t₁,
      HasDerivWithinAt D_two (v (D_two t)) (Set.Ici t₁) t := fun t ht ↦ by
    have hD2_lo : Ds ≤ threeRobotPhase2Dist γ Ds t₁ Dt₁ t :=
      (Ds_lt_threeRobotPhase2Dist γ hDs.le t₁ hDt₁_gt_Ds t).le
    have hD2_hi : threeRobotPhase2Dist γ Ds t₁ Dt₁ t ≤ Dt₁ :=
      threeRobotPhase2Dist_le_init hγ.le hDs.le hDt₁_gt_Ds.le ht
    have hDt₁_le_Dinit : Dt₁ ≤ Dinit := by
      dsimp [Dt₁]; rw [threeRobotPhase1Dist_def]
      nlinarith [Real.exp_le_one_iff.mpr (by nlinarith : -kp * t₁ ≤ 0), lt_trans hDinit_pos hAss3]
    have hle_rate := phase2_active_rate_le_nominal hDs hkp hAss3 hkp_lt.le hDt₁_gt_Ds hD2_lo
      hD2_hi hF_Dt₁_zero.ge
    have hv_eq : v (D_two t) =
        -γ * (threeRobotPhase2Dist γ Ds t₁ Dt₁ t ^ 2 - Ds ^ 2) /
          (2 * threeRobotPhase2Dist γ Ds t₁ Dt₁ t) := by
      dsimp [v]
      rw [hD_two_eq_p2 t ht, threeRobotSideODEVec_of_mem_Icc hDs hDs_lt_Dinit.le
        ⟨hD2_lo, le_trans hD2_hi hDt₁_le_Dinit⟩, min_eq_right hle_rate]; ring
    rw [hv_eq]
    exact (hasDerivAt_threeRobotPhase2Dist γ hDs t₁ hDt₁_gt_Ds t).hasDerivWithinAt.congr
      (fun s hs ↦ hD_two_eq_p2 s hs) (hD_two_eq_p2 t ht)
  have hD_two_right : ∀ t ≥ 0, HasDerivWithinAt D_two (v (D_two t)) (Set.Ici t) t := fun t ht ↦ by
    rcases lt_or_ge t t₁ with hlt | hge
    · exact (hD1_deriv t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem_nhdsWithin (Set.Ici t) (Iio_mem_nhds hlt))
          fun _ hs ↦ ⟨le_trans ht hs.1, hs.2.le⟩)
    · exact (hD2_deriv t hge).mono (Set.Ici_subset_Ici.mpr hge)
  have hcont_two : Continuous D_two := by
    have hcont1 : Continuous (threeRobotPhase1Dist Dinit DG kp) := by
      have : threeRobotPhase1Dist Dinit DG kp =
          fun s ↦ (Dinit - Real.sqrt 3 * DG) + Real.sqrt 3 * DG * Real.exp (-kp * s) := rfl
      rw [this]; fun_prop
    have hcont2 : Continuous (threeRobotPhase2Dist γ Ds t₁ Dt₁) := by
      have : threeRobotPhase2Dist γ Ds t₁ Dt₁ =
          fun s ↦ Real.sqrt ((Dt₁ ^ 2 - Ds ^ 2) * Real.exp (-γ * (s - t₁)) + Ds ^ 2) := rfl
      rw [this]; fun_prop
    refine Continuous.if_le hcont1 hcont2 continuous_id continuous_const fun s hs ↦ ?_
    subst hs; exact (threeRobotPhase2Dist_self γ Ds t₁ hDt₁_pos.le).symm
  have hD_eq : ∀ t ≥ 0, threeRobotClosedLoopDist γ Ds Dinit DG kp t = D_two t := fun t ht ↦ by
    let D_cl := threeRobotClosedLoopDist γ Ds Dinit DG kp
    have hD_cl_deriv : ∀ s : ℝ, HasDerivAt D_cl (v (D_cl s)) s :=
      ODE.hasDerivAt_boundedLipschitzFlow v _ _ Dinit
    have h0_eq : D_cl 0 = D_two 0 := by
      dsimp [D_cl]
      rw [threeRobotClosedLoopDist_zero, hD_two_eq_p1 0 ht₁_pos.le, threeRobotPhase1Dist_zero]
    exact ODE_solution_unique (v := fun _ y ↦ v y)
      (fun _ ↦ lipschitzWith_threeRobotSideODEVec γ Ds Dinit DG kp)
      (continuous_iff_continuousAt.mpr fun s ↦ (hD_cl_deriv s).continuousAt).continuousOn
      (fun s _ ↦ (hD_cl_deriv s).hasDerivWithinAt)
      hcont_two.continuousOn (fun s hs ↦ hD_two_right s hs.1) h0_eq ⟨ht, le_rfl⟩
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [threeRobotPhase1Pos_eq_equiConfig p₀ hDinit_pos.ne']
    change equiConfig _ (threeRobotClosedLoopDist γ Ds Dinit DG kp t) α = _
    rw [hD_eq t ht.1, hD_two_eq_p1 t ht.2]
  · change equiConfig _ (threeRobotClosedLoopDist γ Ds Dinit DG kp t) α = equiConfig _ _ α
    rw [hD_eq t (le_trans ht₁_pos.le ht), hD_two_eq_p2 t ht]

/-- Concrete numerical non-vacuity witness on $(\gamma, D_s, D_{\mathrm{init}}, D_G, k_p, \alpha)
= (8, 1, 20, 25, 1, \pi / 3)$ starting from $\boldsymbol{p}_0 = \boldsymbol{0}$. -/
theorem threeRobot_theorem2_nonvacuous :
    let pd := threeRobotGoalConfig 0 20 25 (π / 3)
    let p := threeRobotClosedLoopConfig 0 8 1 20 25 1 (π / 3)
    let u := threeRobotClosedLoopVel 8 1 20 25 1 (π / 3)
    let t₁ := threeRobotPhase1EndTime 8 1 20 25 1
    let pInf := threeRobotDeadlockConfig 0 1 20 (π / 3)
    threeRobotCritDist 8 1 25 1 < 20 ∧ (20 : ℝ) < Real.sqrt 3 * 25 ∧ 0 < t₁ ∧
      (∀ t ∈ Set.Icc 0 t₁, p t = threeRobotPhase1Pos 0 20 25 1 (π / 3) t) ∧
      (∀ t ≥ 0, ∀ i : Fin 3, HasDerivAt (fun s ↦ p s i) (u t i) t ∧
        IsCBFQPOptimal 8 1 (p t) i (nominalControl 1 (pd i) (p t i)) (u t i)) ∧
      Tendsto p atTop (𝓝 pInf) ∧ pInf ∈ systemDeadlockSet 8 1 (fun _ ↦ 1) pd := by
  dsimp only
  have hsqrt3_lt : Real.sqrt 3 < 2 := by
    have hsq : Real.sqrt 3 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hAss3 : (20 : ℝ) < Real.sqrt 3 * 25 := by
    have hsq : (20 : ℝ) ^ 2 < (Real.sqrt 3 * 25) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hAss4 : threeRobotCritDist 8 1 25 1 < 20 := by
    rw [threeRobotCritDist_def]
    have hrad : (Real.sqrt 3 * 25 * 1 / 8) ^ 2 + 1 ^ 2 < 7 ^ 2 := by
      rw [show Real.sqrt 3 * 25 * 1 / 8 = Real.sqrt 3 * (25 / 8) by ring, mul_pow,
        Real.sq_sqrt (by norm_num)]; norm_num
    have hsqrt_lt : Real.sqrt ((Real.sqrt 3 * 25 * 1 / 8) ^ 2 + 1 ^ 2) < 7 := by
      conv_rhs => rw [show (7 : ℝ) = Real.sqrt (7 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by positivity) hrad
    linarith
  have h8 : (0 : ℝ) < 8 := by norm_num
  have h1 : (0 : ℝ) < 1 := by norm_num
  obtain ⟨ht₁_pos, _, _, _, _, _⟩ := threeRobot_lemma7 (α := π / 3) 0 h8 h1 h1 hAss3 hAss4
  obtain ⟨hstitch1, _⟩ :=
    threeRobotClosedLoopConfig_eq_twoPhase (α := π / 3) 0 h8 h1 h1 hAss3 hAss4
  obtain ⟨_, hode, _, _, _, htend, hdead⟩ :=
    threeRobot_theorem2 (α := π / 3) 0 h8 h1 (by norm_num) hAss3 h1
  exact ⟨hAss4, hAss3, ht₁_pos, hstitch1, hode, htend, hdead⟩

end Papers.arxiv_2206_01781
