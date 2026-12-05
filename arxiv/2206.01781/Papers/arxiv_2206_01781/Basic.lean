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

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Control Barrier Function Quadratic Programs, KKT Duality, and Multi-Robot Deadlock

This module formalizes Section 3 (`\label{CBFReview}`), the general $N$-robot KKT duality analysis
of Section 4 (`\label{before deadlock}`), and the general $N$-robot deadlock KKT reformulation and
mechanics interpretation of Section 5.1 (`\label{in deadlock}`) and Lemma 10 (`\label{symm}`) from
Jaskaran Grover, Changliu Liu, and Katia Sycara, *"The Before, During and After of Multi-Robot
Deadlock"* (`arXiv:2206.01781v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2206.01781».Vec2`, `Papers.«arxiv-2206.01781».vec2`,
  `Papers.«arxiv-2206.01781».cross2D`, `Papers.«arxiv-2206.01781».unitDir`,
  `Papers.«arxiv-2206.01781».rot2D`:
  planar Euclidean state space $\mathbb{R}^2 = \text{`EuclideanSpace ℝ (Fin 2)`}$, coordinate
  constructor, 2D scalar cross product, unit orientation vector
  $\hat{\boldsymbol{e}}_\alpha = (\cos\alpha, \sin\alpha)$, and planar rotation map $R_\beta$.
- `Papers.«arxiv-2206.01781».relPos`, `Papers.«arxiv-2206.01781».nominalControl`,
  `Papers.«arxiv-2206.01781».safetyIndex`, `Papers.«arxiv-2206.01781».pairwiseSafeSet`,
  `Papers.«arxiv-2206.01781».pairwiseSafeBoundary`,
  `Papers.«arxiv-2206.01781».frontier_pairwiseSafeSet`:
  relative position $\Delta\boldsymbol{p}_{ij} = \boldsymbol{p}_i - \boldsymbol{p}_j$, nominal
  proportional goal controller $\hat{\boldsymbol{u}}_i(\boldsymbol{p}_i) =
  -k_{p_i}(\boldsymbol{p}_i - \boldsymbol{p}_{d_i})$, pairwise safety index
  $h_{ij}(\boldsymbol{p}_i, \boldsymbol{p}_j) = \|\Delta\boldsymbol{p}_{ij}\|^2 - D_s^2$, pairwise
  safe set $\mathcal{C}_{ij}$, safe-set boundary $\partial\mathcal{C}_{ij}$, and identification
  with the topological `frontier`.
- `Papers.«arxiv-2206.01781».cbfConstraintVec`, `Papers.«arxiv-2206.01781».cbfConstraintBound`,
  `Papers.«arxiv-2206.01781».feasibilityFlag`, `Papers.«arxiv-2206.01781».hasDerivAt_safetyIndex`,
  `Papers.«arxiv-2206.01781».cbf_joint_inequality_of_decentralized`,
  `Papers.«arxiv-2206.01781».safetyIndex_nonneg_of_decentralized`:
  decentralized CBF constraint coefficients $\boldsymbol{a}_{ij} = -\Delta\boldsymbol{p}_{ij}$ and
  $b_{ij} = \frac{\gamma}{4}h_{ij}$, feasibility check flag $f_{ij}(\tilde{\boldsymbol{u}}_i)$,
  time derivative of $h_{ij}$, and forward invariance $h_{ij}(t) \ge e^{-\gamma t} h_{ij}(0) \ge 0$
  under the distributed CBF constraints.
- `Papers.«arxiv-2206.01781».IsCBFQPFeasible`, `Papers.«arxiv-2206.01781».cbfQPCost`,
  `Papers.«arxiv-2206.01781».IsCBFQPOptimal`, `Papers.«arxiv-2206.01781».cbfLagrangian`,
  `Papers.«arxiv-2206.01781».IsCBFKKT`,
  `Papers.«arxiv-2206.01781».isCBFQPOptimal_iff_isQPPrimalOpt`,
  `Papers.«arxiv-2206.01781».isCBFQPOptimal_iff_exists_isCBFKKT`,
  `Papers.«arxiv-2206.01781».existsUnique_isCBFQPOptimal`:
  the decentralized CBF-QP, equivalence with `Optimization.IsQPPrimalOpt` and
  `Optimization.IsQPKKT`, necessary and sufficient KKT conditions, and existence and uniqueness of
  the global minimizer.
- `Papers.«arxiv-2206.01781».activeConstraintSet`,
  `Papers.«arxiv-2206.01781».inactiveConstraintSet`,
  `Papers.«arxiv-2206.01781».multiplier_eq_zero_of_mem_inactiveConstraintSet`,
  `Papers.«arxiv-2206.01781».stationarity_activeConstraintSet`:
  active and inactive constraint sets $\mathcal{A}(\boldsymbol{u}^*_i)$ and
  $\mathcal{IA}(\boldsymbol{u}^*_i)$, vanishing of inactive multipliers, and active-restricted
  stationarity.
- `Papers.«arxiv-2206.01781».IsRobotInDeadlock`,
  `Papers.«arxiv-2206.01781».IsRobotInDeadlockKKT`,
  `Papers.«arxiv-2206.01781».isRobotInDeadlock_iff_isRobotInDeadlockKKT`,
  `Papers.«arxiv-2206.01781».robotDeadlockSet`,
  `Papers.«arxiv-2206.01781».systemDeadlockSet`,
  `Papers.«arxiv-2206.01781».activeConstraintSet_zero_nonempty`,
  `Papers.«arxiv-2206.01781».activeConstraintSet_zero_nonempty_of_isRobotInDeadlock`,
  `Papers.«arxiv-2206.01781».mem_activeConstraintSet_zero_comm`:
  primal and KKT deadlock predicates and their equivalence, set-theoretic deadlock sets
  $\mathcal{D}_i$ and $\mathcal{D}_{\mathrm{system}}$, nonemptiness of the active constraint set
  in deadlock, and symmetry of active constraints between deadlocked robots.

## Source correspondence

- `\label{CBFReview}`, `\label{hdef}`, `\label{safetysetdef}`, `\label{constraint}`,
  `\label{decentralizedconstraints}`, `\label{optimization_formulation_2}`, `\label{abdefs}`,
  `\label{def:deadlock_definition}`: Section 3 review of CBF-QP avoidance control and Definition 1.
- `\label{before deadlock}`, `\label{stationarity1}`, `\label{primal_feasibility1}`,
  `\label{dual_feasibility1}`, `\label{complimentarty slackness1}`, `\label{activeinactive}`,
  `\label{cs3}`, `\label{kkt_general}`, `\label{generalu2robot}`: Section 4 KKT duality analysis.
- `\label{in deadlock}`, `\label{deadlock_definition2}`, `\label{primal_feasibility}`,
  `\label{primal_feasibility2}`, `\label{dual_feasibility}`, `\label{complimentarty slackness}`,
  `\label{activeinactive1}`, `\label{activesetisnonempty}`, `\label{stationarity}`,
  `\label{deadlock_def3}`, `\label{deadlock_def4}`, `\label{sysdeadlockdefN}`, `\label{symm}`:
  Section 5.1 and Lemma 5.2 of Section 5.2.
-/

public section

open Finset Matrix Optimization Real Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2206_01781

/-! ## 1. Planar Euclidean State Space, Unit Orientation Vectors, and Rotations -/

/-- The planar Euclidean workspace $\mathbb{R}^2$ equipped with the Euclidean $L^2$ norm and inner
product. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Constructs a planar vector $(x, y) \in \mathbb{R}^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def vec2 (x y : ℝ) : Vec2 := !₂[x, y]

theorem vec2_def (x y : ℝ) : vec2 x y = !₂[x, y] := by rfl

@[simp] theorem vec2_apply_zero (x y : ℝ) : (vec2 x y) 0 = x := by rfl

@[simp] theorem vec2_apply_one (x y : ℝ) : (vec2 x y) 1 = y := by rfl

/-- Two-coordinate extensionality for planar vectors in `EuclideanSpace ℝ (Fin 2)`. -/
theorem Vec2.ext {u v : Vec2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

@[simp] theorem vec2_eta (u : Vec2) : vec2 (u 0) (u 1) = u := by apply Vec2.ext <;> simp

@[simp] theorem vec2_zero_zero : vec2 0 0 = (0 : Vec2) := by apply Vec2.ext <;> simp

@[simp]
theorem vec2_add (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by apply Vec2.ext <;> simp

@[simp]
theorem vec2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by apply Vec2.ext <;> simp

@[simp] theorem vec2_neg (x y : ℝ) : -vec2 x y = vec2 (-x) (-y) := by apply Vec2.ext <;> simp

@[simp] theorem vec2_smul (c x y : ℝ) : c • vec2 x y = vec2 (c * x) (c * y) := by
  apply Vec2.ext <;> simp

/-- Euclidean inner product on $\mathbb{R}^2$ in coordinates:
$\langle u, v\rangle = u_0 v_0 + u_1 v_1$. -/
theorem inner_vec2 (u v : Vec2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

@[simp]
theorem inner_vec2_mk (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪vec2 x₁ y₁, vec2 x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  rw [inner_vec2, vec2_apply_zero, vec2_apply_one, vec2_apply_zero, vec2_apply_one]

/-- Squared Euclidean norm on $\mathbb{R}^2$ in coordinates:
$\|u\|^2 = u_0^2 + u_1^2$. -/
theorem norm_sq_vec2 (u : Vec2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec2, sq, sq]

@[simp]
theorem norm_sq_vec2_mk (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_vec2, vec2_apply_zero, vec2_apply_one]

/-- The 2D scalar cross product (determinant) $u_0 v_1 - u_1 v_0$ measuring collinearity of planar
vectors. -/
def cross2D (u v : Vec2) : ℝ := u 0 * v 1 - u 1 * v 0

theorem cross2D_def (u v : Vec2) : cross2D u v = u 0 * v 1 - u 1 * v 0 := by rfl

@[simp] theorem cross2D_self (u : Vec2) : cross2D u u = 0 := by simp [cross2D, mul_comm]

@[simp] theorem cross2D_zero_left (v : Vec2) : cross2D 0 v = 0 := by simp [cross2D]

@[simp] theorem cross2D_zero_right (u : Vec2) : cross2D u 0 = 0 := by simp [cross2D]

@[simp]
theorem cross2D_smul_left (c : ℝ) (u v : Vec2) : cross2D (c • u) v = c * cross2D u v := by
  simp [cross2D]; ring

@[simp]
theorem cross2D_smul_right (c : ℝ) (u v : Vec2) : cross2D u (c • v) = c * cross2D u v := by
  simp [cross2D]; ring

@[simp]
theorem cross2D_neg_left (u v : Vec2) : cross2D (-u) v = -cross2D u v := by simp [cross2D]; ring

@[simp]
theorem cross2D_neg_right (u v : Vec2) : cross2D u (-v) = -cross2D u v := by simp [cross2D]; ring

@[simp]
theorem cross2D_add_left (u₁ u₂ v : Vec2) :
    cross2D (u₁ + u₂) v = cross2D u₁ v + cross2D u₂ v := by simp [cross2D]; ring

@[simp]
theorem cross2D_sub_left (u₁ u₂ v : Vec2) :
    cross2D (u₁ - u₂) v = cross2D u₁ v - cross2D u₂ v := by simp [cross2D]; ring

/-- The unit direction vector $\hat{\boldsymbol{e}}_\alpha = (\cos\alpha, \sin\alpha) \in
\mathbb{R}^2$ oriented at angle $\alpha$ relative to the world horizontal axis. -/
noncomputable def unitDir (α : ℝ) : Vec2 := vec2 (Real.cos α) (Real.sin α)

theorem unitDir_def (α : ℝ) : unitDir α = vec2 (Real.cos α) (Real.sin α) := by rfl

@[simp] theorem unitDir_apply_zero (α : ℝ) : (unitDir α) 0 = Real.cos α := by rfl

@[simp] theorem unitDir_apply_one (α : ℝ) : (unitDir α) 1 = Real.sin α := by rfl

@[simp]
theorem inner_unitDir (α β : ℝ) : ⟪unitDir α, unitDir β⟫ = Real.cos (α - β) := by
  rw [unitDir_def, unitDir_def, inner_vec2_mk, ← Real.cos_sub]

theorem inner_unitDir_self (α : ℝ) : ⟪unitDir α, unitDir α⟫ = 1 := by
  rw [inner_unitDir, sub_self, Real.cos_zero]

@[simp]
theorem norm_unitDir (α : ℝ) : ‖unitDir α‖ = 1 := by
  have hsq : ‖unitDir α‖ ^ 2 = 1 := by
    rw [unitDir_def, norm_sq_vec2_mk, Real.cos_sq_add_sin_sq]
  have hnn : 0 ≤ ‖unitDir α‖ := norm_nonneg _
  nlinarith

@[simp]
theorem norm_smul_unitDir (c α : ℝ) : ‖c • unitDir α‖ = |c| := by
  rw [norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs]

/-- Every unit direction vector $\hat{\boldsymbol{e}}_\alpha$ is nonzero. -/
theorem unitDir_ne_zero (α : ℝ) : unitDir α ≠ 0 := by
  intro h
  have h1 : ‖unitDir α‖ = 1 := norm_unitDir α
  rw [h, norm_zero] at h1
  norm_num at h1

@[simp]
theorem unitDir_add_pi (α : ℝ) : unitDir (α + π) = -unitDir α := by
  apply Vec2.ext <;> simp [Real.cos_add_pi, Real.sin_add_pi]

@[simp] theorem unitDir_pi : unitDir π = vec2 (-1) 0 := by apply Vec2.ext <;> simp

@[simp] theorem unitDir_zero : unitDir 0 = vec2 1 0 := by apply Vec2.ext <;> simp

/-- Derivative of the unit direction map $\alpha \mapsto \hat{\boldsymbol{e}}_\alpha$:
$\frac{d}{d\alpha}\hat{\boldsymbol{e}}_\alpha = \hat{\boldsymbol{e}}_{\alpha + \pi/2}$. -/
theorem hasDerivAt_unitDir (α : ℝ) :
    HasDerivAt unitDir (unitDir (α + π / 2)) α := by
  have hfn : unitDir = fun θ ↦ Real.cos θ • vec2 1 0 + Real.sin θ • vec2 0 1 := by
    funext θ; apply Vec2.ext <;> simp [unitDir]
  have hd : unitDir (α + π / 2) = -Real.sin α • vec2 1 0 + Real.cos α • vec2 0 1 := by
    apply Vec2.ext <;> simp [unitDir, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  rw [hd, hfn]
  exact ((Real.hasDerivAt_cos α).smul_const (vec2 1 0)).add
    ((Real.hasDerivAt_sin α).smul_const (vec2 0 1))

/-- The three cube-root unit vectors $\hat{\boldsymbol{e}}_\alpha$,
$\hat{\boldsymbol{e}}_{\alpha + 2\pi/3}$, and $\hat{\boldsymbol{e}}_{\alpha + 4\pi/3}$ sum to
zero. -/
theorem unitDir_add_two_pi_div_three_add_four_pi_div_three (α : ℝ) :
    unitDir α + unitDir (α + 2 * π / 3) + unitDir (α + 4 * π / 3) = 0 := by
  have hcos2 : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hsin2 : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos4 : Real.cos (4 * π / 3) = -1 / 2 := by
    rw [show 4 * π / 3 = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring
  have hsin4 : Real.sin (4 * π / 3) = -Real.sqrt 3 / 2 := by
    rw [show 4 * π / 3 = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]; ring
  apply Vec2.ext
  · simp only [PiLp.add_apply, PiLp.zero_apply, unitDir_apply_zero, Real.cos_add, hcos2, hsin2,
      hcos4, hsin4]; ring
  · simp only [PiLp.add_apply, PiLp.zero_apply, unitDir_apply_one, Real.sin_add, hcos2, hsin2,
      hcos4, hsin4]; ring

/-- Planar rotation $R_\beta$ by angle $\beta$. -/
noncomputable def rot2D (β : ℝ) (v : Vec2) : Vec2 :=
  vec2 (Real.cos β * v 0 - Real.sin β * v 1) (Real.sin β * v 0 + Real.cos β * v 1)

theorem rot2D_def (β : ℝ) (v : Vec2) :
    rot2D β v =
      vec2 (Real.cos β * v 0 - Real.sin β * v 1) (Real.sin β * v 0 + Real.cos β * v 1) := by
  rfl

@[simp]
theorem rot2D_apply_zero (β : ℝ) (v : Vec2) :
    rot2D β v 0 = Real.cos β * v 0 - Real.sin β * v 1 := by rfl

@[simp]
theorem rot2D_apply_one (β : ℝ) (v : Vec2) :
    rot2D β v 1 = Real.sin β * v 0 + Real.cos β * v 1 := by rfl

@[simp] theorem rot2D_zero_vec (β : ℝ) : rot2D β 0 = 0 := by apply Vec2.ext <;> simp [rot2D]

@[simp]
theorem rot2D_add (β : ℝ) (u v : Vec2) : rot2D β (u + v) = rot2D β u + rot2D β v := by
  apply Vec2.ext <;> simp [rot2D] <;> ring

@[simp]
theorem rot2D_smul (β c : ℝ) (v : Vec2) : rot2D β (c • v) = c • rot2D β v := by
  apply Vec2.ext <;> simp [rot2D] <;> ring

@[simp]
theorem rot2D_sub (β : ℝ) (u v : Vec2) : rot2D β (u - v) = rot2D β u - rot2D β v := by
  apply Vec2.ext <;> simp [rot2D] <;> ring

@[simp]
theorem rot2D_unitDir (β α : ℝ) : rot2D β (unitDir α) = unitDir (α + β) := by
  apply Vec2.ext
  · simp only [rot2D_apply_zero, unitDir_apply_zero, unitDir_apply_one, Real.cos_add]; ring
  · simp only [rot2D_apply_one, unitDir_apply_zero, unitDir_apply_one, Real.sin_add]; ring

theorem rot2D_neg_self_unitDir (β : ℝ) : rot2D (-β) (unitDir β) = vec2 1 0 := by
  rw [rot2D_unitDir, add_neg_cancel, unitDir_zero]

@[simp]
theorem norm_rot2D (β : ℝ) (v : Vec2) : ‖rot2D β v‖ = ‖v‖ := by
  have hsq : ‖rot2D β v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [rot2D_def, norm_sq_vec2_mk, norm_sq_vec2]
    have hcs := Real.cos_sq_add_sin_sq β
    calc (Real.cos β * v 0 - Real.sin β * v 1) ^ 2 + (Real.sin β * v 0 + Real.cos β * v 1) ^ 2
      _ = (Real.cos β ^ 2 + Real.sin β ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
      _ = v 0 ^ 2 + v 1 ^ 2 := by rw [hcs, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-! ## 2. CBF Safety Index, Safe Sets, and Forward Invariance (`\label{CBFReview}`) -/

/-- Relative position $\Delta\boldsymbol{p}_{ij} = \boldsymbol{p}_i - \boldsymbol{p}_j$ of robot $i$
with respect to robot $j$. -/
def relPos (pi pj : Vec2) : Vec2 := pi - pj

theorem relPos_def (pi pj : Vec2) : relPos pi pj = pi - pj := by rfl

@[simp] theorem relPos_apply (pi pj : Vec2) (d : Fin 2) : relPos pi pj d = pi d - pj d := by rfl

@[simp] theorem relPos_self (p : Vec2) : relPos p p = 0 := sub_self p

/-- Antisymmetry $\Delta\boldsymbol{p}_{ij} = -\Delta\boldsymbol{p}_{ji}$ of relative position. -/
theorem relPos_swap (pi pj : Vec2) : relPos pi pj = -relPos pj pi := (neg_sub pj pi).symm

theorem norm_relPos_comm (pi pj : Vec2) : ‖relPos pi pj‖ = ‖relPos pj pi‖ := norm_sub_rev pi pj

/-- User-prescribed proportional nominal goal controller
$\hat{\boldsymbol{u}}_i(\boldsymbol{p}_i) = -k_{p_i}(\boldsymbol{p}_i - \boldsymbol{p}_{d_i})$. -/
def nominalControl (kpi : ℝ) (pdi pi : Vec2) : Vec2 := -kpi • (pi - pdi)

theorem nominalControl_def (kpi : ℝ) (pdi pi : Vec2) :
    nominalControl kpi pdi pi = -kpi • (pi - pdi) := by rfl

@[simp]
theorem nominalControl_self (kpi : ℝ) (pdi : Vec2) : nominalControl kpi pdi pdi = 0 := by
  simp [nominalControl]

@[simp]
theorem nominalControl_eq_zero_iff {kpi : ℝ} (hk : kpi ≠ 0) {pdi pi : Vec2} :
    nominalControl kpi pdi pi = 0 ↔ pi = pdi := by simp [nominalControl, hk, sub_eq_zero]

/-- For nonzero proportional gain $k_{p_i} \ne 0$, the nominal control vanishes if and only if
robot $i$ is at its goal $\boldsymbol{p}_{d_i}$. -/
theorem nominalControl_ne_zero_iff {kpi : ℝ} (hk : kpi ≠ 0) {pdi pi : Vec2} :
    nominalControl kpi pdi pi ≠ 0 ↔ pi ≠ pdi :=
  (nominalControl_eq_zero_iff hk).not

/-- Pairwise collision-avoidance safety index
$h_{ij}(\boldsymbol{p}_i, \boldsymbol{p}_j) = \|\Delta\boldsymbol{p}_{ij}\|^2 - D_s^2$. -/
noncomputable def safetyIndex (Ds : ℝ) (pi pj : Vec2) : ℝ := ‖relPos pi pj‖ ^ 2 - Ds ^ 2

theorem safetyIndex_def (Ds : ℝ) (pi pj : Vec2) :
    safetyIndex Ds pi pj = ‖relPos pi pj‖ ^ 2 - Ds ^ 2 := by rfl

/-- Symmetry $h_{ij}(\boldsymbol{p}_i, \boldsymbol{p}_j) =
h_{ji}(\boldsymbol{p}_j, \boldsymbol{p}_i)$ of the pairwise safety index. -/
theorem safetyIndex_comm (Ds : ℝ) (pi pj : Vec2) :
    safetyIndex Ds pi pj = safetyIndex Ds pj pi := by
  rw [safetyIndex_def, safetyIndex_def, norm_relPos_comm]

/-- For $D_s \ge 0$, $h_{ij} \ge 0$ holds if and only if $\|\Delta\boldsymbol{p}_{ij}\| \ge D_s$. -/
theorem safetyIndex_nonneg_iff {Ds : ℝ} (hDs : 0 ≤ Ds) {pi pj : Vec2} :
    0 ≤ safetyIndex Ds pi pj ↔ Ds ≤ ‖relPos pi pj‖ := by
  rw [safetyIndex_def, sub_nonneg, sq_le_sq₀ hDs (norm_nonneg _)]

/-- For $D_s \ge 0$, $h_{ij} = 0$ holds if and only if $\|\Delta\boldsymbol{p}_{ij}\| = D_s$. -/
theorem safetyIndex_eq_zero_iff {Ds : ℝ} (hDs : 0 ≤ Ds) {pi pj : Vec2} :
    safetyIndex Ds pi pj = 0 ↔ ‖relPos pi pj‖ = Ds := by
  rw [safetyIndex_def, sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) hDs]

/-- For $D_s \ge 0$, $h_{ij} > 0$ holds if and only if $\|\Delta\boldsymbol{p}_{ij}\| > D_s$. -/
theorem safetyIndex_pos_iff {Ds : ℝ} (hDs : 0 ≤ Ds) {pi pj : Vec2} :
    0 < safetyIndex Ds pi pj ↔ Ds < ‖relPos pi pj‖ := by
  rw [safetyIndex_def, sub_pos, sq_lt_sq₀ hDs (norm_nonneg _)]

/-- The pairwise safe set $\mathcal{C}_{ij} = \{(\boldsymbol{p}_i, \boldsymbol{p}_j) \in
\mathbb{R}^2 \times \mathbb{R}^2 \mid h_{ij}(\boldsymbol{p}_i, \boldsymbol{p}_j) \ge 0\}$. -/
def pairwiseSafeSet (Ds : ℝ) : Set (Vec2 × Vec2) := {p | 0 ≤ safetyIndex Ds p.1 p.2}

theorem pairwiseSafeSet_def (Ds : ℝ) :
    pairwiseSafeSet Ds = {p | 0 ≤ safetyIndex Ds p.1 p.2} := by rfl

@[simp]
theorem mem_pairwiseSafeSet_iff (Ds : ℝ) (p : Vec2 × Vec2) :
    p ∈ pairwiseSafeSet Ds ↔ 0 ≤ safetyIndex Ds p.1 p.2 := by rfl

/-- The zero-level boundary $\partial\mathcal{C}_{ij} = \{(\boldsymbol{p}_i, \boldsymbol{p}_j) \in
\mathbb{R}^2 \times \mathbb{R}^2 \mid h_{ij}(\boldsymbol{p}_i, \boldsymbol{p}_j) = 0\}$ of the
pairwise safe set. -/
def pairwiseSafeBoundary (Ds : ℝ) : Set (Vec2 × Vec2) := {p | safetyIndex Ds p.1 p.2 = 0}

theorem pairwiseSafeBoundary_def (Ds : ℝ) :
    pairwiseSafeBoundary Ds = {p | safetyIndex Ds p.1 p.2 = 0} := by rfl

@[simp]
theorem mem_pairwiseSafeBoundary_iff (Ds : ℝ) (p : Vec2 × Vec2) :
    p ∈ pairwiseSafeBoundary Ds ↔ safetyIndex Ds p.1 p.2 = 0 := by rfl

/-- Every state on `pairwiseSafeBoundary Ds` belongs to `pairwiseSafeSet Ds`. -/
theorem pairwiseSafeBoundary_subset_pairwiseSafeSet (Ds : ℝ) :
    pairwiseSafeBoundary Ds ⊆ pairwiseSafeSet Ds := fun _ hp ↦ le_of_eq hp.symm

/-- For $D_s > 0$, `pairwiseSafeBoundary Ds` coincides with the topological `frontier` of
`pairwiseSafeSet Ds` in $\mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem frontier_pairwiseSafeSet {Ds : ℝ} (hDs : 0 < Ds) :
    frontier (pairwiseSafeSet Ds) = pairwiseSafeBoundary Ds := by
  have hcont : Continuous (fun p : Vec2 × Vec2 ↦ safetyIndex Ds p.1 p.2) := by
    have : (fun p : Vec2 × Vec2 ↦ safetyIndex Ds p.1 p.2) =
        fun p ↦ ‖p.1 - p.2‖ ^ 2 - Ds ^ 2 := rfl
    rw [this]; fun_prop
  have hclosed : IsClosed (pairwiseSafeSet Ds) := isClosed_le continuous_const hcont
  have hopen_pos : IsOpen {p : Vec2 × Vec2 | 0 < safetyIndex Ds p.1 p.2} :=
    isOpen_lt continuous_const hcont
  ext p
  rw [hclosed.frontier_eq, Set.mem_sdiff, mem_pairwiseSafeSet_iff, mem_pairwiseSafeBoundary_iff]
  constructor
  · rintro ⟨hge, hnot_int⟩
    rcases lt_or_eq_of_le hge with hgt | heq
    · exact False.elim (hnot_int (hopen_pos.subset_interior_iff.mpr
        (fun q hq ↦ (mem_pairwiseSafeSet_iff Ds q).mpr (le_of_lt hq)) hgt))
    · exact heq.symm
  · intro heq
    refine ⟨le_of_eq heq.symm, fun hint ↦ ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    obtain ⟨ε, hε, hball⟩ := hint
    have hnorm : ‖p.1 - p.2‖ = Ds := by
      simpa [relPos_def] using (safetyIndex_eq_zero_iff hDs.le).mp heq
    set δ := min (1 / 2 : ℝ) (ε / (2 * Ds))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let q : Vec2 × Vec2 := (p.1 - δ • (p.1 - p.2), p.2)
    have hdist : dist q p < ε := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
      have hsub : p.1 - δ • (p.1 - p.2) - p.1 = -(δ • (p.1 - p.2)) := by abel
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, hnorm]
      have hle : δ ≤ ε / (2 * Ds) := min_le_right _ _
      calc δ * Ds ≤ ε / (2 * Ds) * Ds := mul_le_mul_of_nonneg_right hle hDs.le
        _ = ε / 2 := by field_simp [hDs.ne']
        _ < ε := by linarith
    have hq_mem : 0 ≤ safetyIndex Ds q.1 q.2 := (mem_pairwiseSafeSet_iff Ds q).mp (hball hdist)
    have hq_rel : relPos q.1 q.2 = (1 - δ) • (p.1 - p.2) := by
      dsimp [q]; rw [relPos_def]; apply Vec2.ext <;> (simp; ring)
    rw [safetyIndex_nonneg_iff hDs.le, hq_rel, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith), hnorm] at hq_mem
    nlinarith

/-- Linear CBF constraint normal vector $\boldsymbol{a}_{ij} \coloneqq -\Delta\boldsymbol{p}_{ij} =
\boldsymbol{p}_j - \boldsymbol{p}_i$. -/
def cbfConstraintVec (pi pj : Vec2) : Vec2 := -relPos pi pj

theorem cbfConstraintVec_def (pi pj : Vec2) : cbfConstraintVec pi pj = -relPos pi pj := by rfl

/-- Explicit difference representation $\boldsymbol{a}_{ij} =
\boldsymbol{p}_j - \boldsymbol{p}_i$. -/
theorem cbfConstraintVec_eq_sub (pi pj : Vec2) : cbfConstraintVec pi pj = pj - pi := neg_sub pi pj

/-- Antisymmetry $\boldsymbol{a}_{ij} = -\boldsymbol{a}_{ji}$. -/
theorem cbfConstraintVec_swap (pi pj : Vec2) :
    cbfConstraintVec pi pj = -cbfConstraintVec pj pi := by
  rw [cbfConstraintVec_def, cbfConstraintVec_def, relPos_swap pi pj, neg_neg]

@[simp]
theorem norm_cbfConstraintVec (pi pj : Vec2) :
    ‖cbfConstraintVec pi pj‖ = ‖relPos pi pj‖ := norm_neg (relPos pi pj)

/-- Linear CBF constraint scalar bound
$b_{ij} \coloneqq \frac{\gamma}{4}h_{ij} = \frac{\gamma}{4}(\|\Delta\boldsymbol{p}_{ij}\|^2 -
D_s^2)$. -/
noncomputable def cbfConstraintBound (γ Ds : ℝ) (pi pj : Vec2) : ℝ :=
  (γ / 4) * safetyIndex Ds pi pj

theorem cbfConstraintBound_def (γ Ds : ℝ) (pi pj : Vec2) :
    cbfConstraintBound γ Ds pi pj = (γ / 4) * safetyIndex Ds pi pj := by rfl

/-- Symmetry $b_{ij} = b_{ji}$ of the CBF scalar constraint bound. -/
theorem cbfConstraintBound_comm (γ Ds : ℝ) (pi pj : Vec2) :
    cbfConstraintBound γ Ds pi pj = cbfConstraintBound γ Ds pj pi := by
  rw [cbfConstraintBound_def, cbfConstraintBound_def, safetyIndex_comm]

/-- For $\gamma > 0$ and $D_s \ge 0$, $b_{ij} \ge 0$ holds if and only if
$\|\Delta\boldsymbol{p}_{ij}\| \ge D_s$. -/
theorem cbfConstraintBound_nonneg_iff {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 ≤ Ds) {pi pj : Vec2} :
    0 ≤ cbfConstraintBound γ Ds pi pj ↔ Ds ≤ ‖relPos pi pj‖ := by
  rw [cbfConstraintBound_def, mul_nonneg_iff_of_pos_left (by linarith),
    safetyIndex_nonneg_iff hDs]

/-- For $\gamma > 0$ and $D_s \ge 0$, $b_{ij} = 0$ holds if and only if
$\|\Delta\boldsymbol{p}_{ij}\| = D_s$. -/
theorem cbfConstraintBound_eq_zero_iff {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 ≤ Ds) {pi pj : Vec2} :
    cbfConstraintBound γ Ds pi pj = 0 ↔ ‖relPos pi pj‖ = Ds := by
  rw [cbfConstraintBound_def, mul_eq_zero, or_iff_right (by linarith),
    safetyIndex_eq_zero_iff hDs]

/-- Time derivative of the pairwise safety index along single-integrator trajectories
$\dot{\boldsymbol{p}}_i = \boldsymbol{u}_i$ and $\dot{\boldsymbol{p}}_j = \boldsymbol{u}_j$:
$\frac{d}{dt} h_{ij}(\boldsymbol{p}_i(t), \boldsymbol{p}_j(t)) =
2\langle\Delta\boldsymbol{p}_{ij}(t), \boldsymbol{u}_i - \boldsymbol{u}_j\rangle$. -/
theorem hasDerivAt_safetyIndex (Ds : ℝ) {pi pj : ℝ → Vec2} {ui uj : Vec2} {t : ℝ}
    (hpi : HasDerivAt pi ui t) (hpj : HasDerivAt pj uj t) :
    HasDerivAt (fun s ↦ safetyIndex Ds (pi s) (pj s))
      (2 * ⟪relPos (pi t) (pj t), ui - uj⟫) t := by
  have hrel : HasDerivAt (fun s ↦ relPos (pi s) (pj s)) (ui - uj) t := hpi.sub hpj
  have hinner := (hrel.inner (𝕜 := ℝ) hrel).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (real_inner_self_eq_norm_sq (relPos (pi s) (pj s))).symm)
  exact (hinner.sub_const (Ds ^ 2)).congr_deriv (by rw [real_inner_comm (ui - uj)]; ring)

/-- Within-set time derivative of the pairwise safety index along single-integrator trajectories. -/
theorem hasDerivWithinAt_safetyIndex (Ds : ℝ) {pi pj : ℝ → Vec2} {ui uj : Vec2} {s : Set ℝ}
    {t : ℝ} (hpi : HasDerivWithinAt pi ui s t) (hpj : HasDerivWithinAt pj uj s t) :
    HasDerivWithinAt (fun τ ↦ safetyIndex Ds (pi τ) (pj τ))
      (2 * ⟪relPos (pi t) (pj t), ui - uj⟫) s t := by
  have hrel : HasDerivWithinAt (fun τ ↦ relPos (pi τ) (pj τ)) (ui - uj) s t := hpi.sub hpj
  have hinner := (hrel.inner (𝕜 := ℝ) hrel).congr
    (fun τ _ ↦ (real_inner_self_eq_norm_sq (relPos (pi τ) (pj τ))).symm)
    (real_inner_self_eq_norm_sq (relPos (pi t) (pj t))).symm
  exact (hinner.sub_const (Ds ^ 2)).congr_deriv (by rw [real_inner_comm (ui - uj)]; ring)

/-- If the distributed constraints $\langle\boldsymbol{a}_{ij}, \boldsymbol{u}_i\rangle \le b_{ij}$
and $\langle\boldsymbol{a}_{ji}, \boldsymbol{u}_j\rangle \le b_{ji}$ hold, then the joint CBF
inequality $2\langle\Delta\boldsymbol{p}_{ij}, \boldsymbol{u}_i - \boldsymbol{u}_j\rangle \ge
-\gamma h_{ij}$ holds. -/
theorem cbf_joint_inequality_of_decentralized {γ Ds : ℝ} {pi pj ui uj : Vec2}
    (hi : ⟪cbfConstraintVec pi pj, ui⟫ ≤ cbfConstraintBound γ Ds pi pj)
    (hj : ⟪cbfConstraintVec pj pi, uj⟫ ≤ cbfConstraintBound γ Ds pj pi) :
    -γ * safetyIndex Ds pi pj ≤ 2 * ⟪relPos pi pj, ui - uj⟫ := by
  have hi' : -⟪relPos pi pj, ui⟫ ≤ (γ / 4) * safetyIndex Ds pi pj := by
    rwa [cbfConstraintVec_def, inner_neg_left, cbfConstraintBound_def] at hi
  have hj' : ⟪relPos pi pj, uj⟫ ≤ (γ / 4) * safetyIndex Ds pi pj := by
    have h1 : -⟪relPos pj pi, uj⟫ ≤ (γ / 4) * safetyIndex Ds pj pi := by
      rwa [cbfConstraintVec_def, inner_neg_left, cbfConstraintBound_def] at hj
    rwa [relPos_swap pj pi, inner_neg_left, neg_neg, safetyIndex_comm] at h1
  rw [inner_sub_right]
  linarith

/-- Forward invariance of the pairwise safe set $\mathcal{C}_{ij}$ on $[0, T]$: if single-integrator
trajectories $\boldsymbol{p}_i, \boldsymbol{p}_j$ start collision-free ($h_{ij}(0) \ge 0$) and
satisfy the distributed CBF constraints on $[0, T]$, then
$h_{ij}(\boldsymbol{p}_i(t), \boldsymbol{p}_j(t)) \ge e^{-\gamma t} h_{ij}(0) \ge 0$ for all
$t \in [0, T]$. -/
theorem safetyIndex_nonneg_of_decentralized {γ Ds T : ℝ} {pi pj ui uj : ℝ → Vec2}
    (hT : 0 ≤ T)
    (hpi_cont : ContinuousOn pi (Icc 0 T)) (hpj_cont : ContinuousOn pj (Icc 0 T))
    (hpi : ∀ t ∈ Ioo 0 T, HasDerivWithinAt pi (ui t) (Ioo 0 T) t)
    (hpj : ∀ t ∈ Ioo 0 T, HasDerivWithinAt pj (uj t) (Ioo 0 T) t)
    (hi : ∀ t ∈ Ioo 0 T,
      ⟪cbfConstraintVec (pi t) (pj t), ui t⟫ ≤ cbfConstraintBound γ Ds (pi t) (pj t))
    (hj : ∀ t ∈ Ioo 0 T,
      ⟪cbfConstraintVec (pj t) (pi t), uj t⟫ ≤ cbfConstraintBound γ Ds (pj t) (pi t))
    (h0 : 0 ≤ safetyIndex Ds (pi 0) (pj 0)) :
    ∀ t ∈ Icc 0 T,
      Real.exp (-γ * t) * safetyIndex Ds (pi 0) (pj 0) ≤ safetyIndex Ds (pi t) (pj t) ∧
        0 ≤ safetyIndex Ds (pi t) (pj t) := by
  let h : ℝ → ℝ := fun t ↦ safetyIndex Ds (pi t) (pj t)
  let Φ : ℝ → ℝ := fun t ↦ Real.exp (γ * t) * h t
  let Φ' : ℝ → ℝ :=
    fun t ↦ Real.exp (γ * t) * (γ * h t + 2 * ⟪relPos (pi t) (pj t), ui t - uj t⟫)
  have h_cont : ContinuousOn h (Icc 0 T) := by
    have : h = fun t ↦ ‖pi t - pj t‖ ^ 2 - Ds ^ 2 := rfl
    rw [this]
    exact (((hpi_cont.sub hpj_cont).norm).pow 2).sub continuousOn_const
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul h_cont
  have hΦ_mono : MonotoneOn Φ (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := Φ') (convex_Icc 0 T) hΦ_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (γ * τ))
          (γ * Real.exp (γ * t)) (Ioo 0 T) t := by
        have hlin : HasDerivAt (fun τ ↦ γ * τ) γ t := by
          simpa using (hasDerivAt_id t).const_mul γ
        exact (hlin.exp.congr_deriv (by ring)).hasDerivWithinAt
      have hh : HasDerivWithinAt h (2 * ⟪relPos (pi t) (pj t), ui t - uj t⟫) (Ioo 0 T) t :=
        hasDerivWithinAt_safetyIndex Ds (hpi t ht) (hpj t ht)
      rw [interior_Icc]
      exact (hexp.mul hh).congr_deriv (by dsimp [Φ']; ring)
    · intro t ht
      rw [interior_Icc] at ht
      have hjoint := cbf_joint_inequality_of_decentralized (hi t ht) (hj t ht)
      have hexp_pos : 0 < Real.exp (γ * t) := Real.exp_pos _
      dsimp [Φ', h]
      nlinarith
  intro t ht
  have hle : Φ 0 ≤ Φ t := hΦ_mono ⟨le_rfl, hT⟩ ht ht.1
  dsimp [Φ, h] at hle
  rw [mul_zero, Real.exp_zero, one_mul] at hle
  have hbound : Real.exp (-γ * t) * safetyIndex Ds (pi 0) (pj 0) ≤
      safetyIndex Ds (pi t) (pj t) := by
    calc Real.exp (-γ * t) * safetyIndex Ds (pi 0) (pj 0)
      _ ≤ Real.exp (-γ * t) * (Real.exp (γ * t) * safetyIndex Ds (pi t) (pj t)) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = (Real.exp (-γ * t) * Real.exp (γ * t)) * safetyIndex Ds (pi t) (pj t) := by ring
      _ = safetyIndex Ds (pi t) (pj t) := by
          rw [← Real.exp_add, show -γ * t + γ * t = 0 by ring, Real.exp_zero, one_mul]
  exact ⟨hbound, le_trans (mul_nonneg (Real.exp_pos _).le h0) hbound⟩

/-- Feasibility check flag $f_{ij}(\tilde{\boldsymbol{u}}_i) = \langle\boldsymbol{a}_{ij},
\tilde{\boldsymbol{u}}_i\rangle - b_{ij}$ for evaluating whether a candidate control
$\tilde{\boldsymbol{u}}_i$ satisfies robot $i$'s CBF constraint with robot $j$. -/
noncomputable def feasibilityFlag (γ Ds : ℝ) (pi pj ui : Vec2) : ℝ :=
  ⟪cbfConstraintVec pi pj, ui⟫ - cbfConstraintBound γ Ds pi pj

theorem feasibilityFlag_def (γ Ds : ℝ) (pi pj ui : Vec2) :
    feasibilityFlag γ Ds pi pj ui =
      ⟪cbfConstraintVec pi pj, ui⟫ - cbfConstraintBound γ Ds pi pj := by rfl

@[simp]
theorem feasibilityFlag_le_zero_iff (γ Ds : ℝ) (pi pj ui : Vec2) :
    feasibilityFlag γ Ds pi pj ui ≤ 0 ↔
      ⟪cbfConstraintVec pi pj, ui⟫ ≤ cbfConstraintBound γ Ds pi pj := by
  rw [feasibilityFlag_def]; exact sub_nonpos

@[simp]
theorem feasibilityFlag_lt_zero_iff (γ Ds : ℝ) (pi pj ui : Vec2) :
    feasibilityFlag γ Ds pi pj ui < 0 ↔
      ⟪cbfConstraintVec pi pj, ui⟫ < cbfConstraintBound γ Ds pi pj := by
  rw [feasibilityFlag_def]; exact sub_neg

@[simp]
theorem feasibilityFlag_eq_zero_iff (γ Ds : ℝ) (pi pj ui : Vec2) :
    feasibilityFlag γ Ds pi pj ui = 0 ↔
      ⟪cbfConstraintVec pi pj, ui⟫ = cbfConstraintBound γ Ds pi pj := by
  rw [feasibilityFlag_def]; exact sub_eq_zero

@[simp]
theorem feasibilityFlag_zero_control (γ Ds : ℝ) (pi pj : Vec2) :
    feasibilityFlag γ Ds pi pj 0 = -cbfConstraintBound γ Ds pi pj := by
  rw [feasibilityFlag_def, inner_zero_right, zero_sub]

/-! ## 3. Decentralized CBF-QP Formulation and KKT Duality (`\label{before deadlock}`) -/

section NRobotQP

variable {N : ℕ}

/-- Primal feasibility of a control vector $\boldsymbol{u}_i \in \mathbb{R}^2$ for robot $i$'s
decentralized CBF-QP: $\langle\boldsymbol{a}_{ij}, \boldsymbol{u}_i\rangle \le b_{ij}$ for all
$j \ne i$. -/
def IsCBFQPFeasible (γ Ds : ℝ) (p : Fin N → Vec2) (i : Fin N) (ui : Vec2) : Prop :=
  ∀ j : Fin N, j ≠ i → ⟪cbfConstraintVec (p i) (p j), ui⟫ ≤ cbfConstraintBound γ Ds (p i) (p j)

theorem isCBFQPFeasible_def (γ Ds : ℝ) (p : Fin N → Vec2) (i : Fin N) (ui : Vec2) :
    IsCBFQPFeasible γ Ds p i ui =
      (∀ j : Fin N, j ≠ i →
        ⟪cbfConstraintVec (p i) (p j), ui⟫ ≤ cbfConstraintBound γ Ds (p i) (p j)) := by rfl

@[simp, grind =]
theorem isCBFQPFeasible_iff {γ Ds : ℝ} {p : Fin N → Vec2} {i : Fin N} {ui : Vec2} :
    IsCBFQPFeasible γ Ds p i ui ↔
      ∀ j : Fin N, j ≠ i →
        ⟪cbfConstraintVec (p i) (p j), ui⟫ ≤ cbfConstraintBound γ Ds (p i) (p j) := by rfl

/-- Objective cost $\|\boldsymbol{u}_i - \hat{\boldsymbol{u}}_i(\boldsymbol{p}_i)\|^2$ of robot
$i$'s CBF-QP. -/
noncomputable def cbfQPCost (uHat ui : Vec2) : ℝ := ‖ui - uHat‖ ^ 2

theorem cbfQPCost_def (uHat ui : Vec2) : cbfQPCost uHat ui = ‖ui - uHat‖ ^ 2 := by rfl

@[simp]
theorem cbfQPCost_self (uHat : Vec2) : cbfQPCost uHat uHat = 0 := by simp [cbfQPCost_def]

/-- Global optimality of $\boldsymbol{u}^*_i$ for robot $i$'s CBF-QP. -/
def IsCBFQPOptimal (γ Ds : ℝ) (p : Fin N → Vec2) (i : Fin N) (uHat uStar : Vec2) : Prop :=
  IsCBFQPFeasible γ Ds p i uStar ∧
    ∀ ui : Vec2, IsCBFQPFeasible γ Ds p i ui → cbfQPCost uHat uStar ≤ cbfQPCost uHat ui

theorem isCBFQPOptimal_def (γ Ds : ℝ) (p : Fin N → Vec2) (i : Fin N) (uHat uStar : Vec2) :
    IsCBFQPOptimal γ Ds p i uHat uStar =
      (IsCBFQPFeasible γ Ds p i uStar ∧
        ∀ ui : Vec2, IsCBFQPFeasible γ Ds p i ui → cbfQPCost uHat uStar ≤ cbfQPCost uHat ui) := by
  rfl

@[simp]
theorem isCBFQPOptimal_iff {γ Ds : ℝ} {p : Fin N → Vec2} {i : Fin N} {uHat uStar : Vec2} :
    IsCBFQPOptimal γ Ds p i uHat uStar ↔
      IsCBFQPFeasible γ Ds p i uStar ∧
        ∀ ui : Vec2, IsCBFQPFeasible γ Ds p i ui → cbfQPCost uHat uStar ≤ cbfQPCost uHat ui := by
  rfl

/-- If the nominal control $\hat{\boldsymbol{u}}_i$ is already primal feasible, then
$\boldsymbol{u}^*_i = \hat{\boldsymbol{u}}_i$ is optimal with zero cost. -/
theorem isCBFQPOptimal_self_of_feasible {γ Ds : ℝ} {p : Fin N → Vec2} {i : Fin N} {uHat : Vec2}
    (hfeas : IsCBFQPFeasible γ Ds p i uHat) :
    IsCBFQPOptimal γ Ds p i uHat uHat := by
  refine ⟨hfeas, fun ui _ ↦ ?_⟩
  rw [cbfQPCost_self, cbfQPCost_def]
  exact sq_nonneg _

/-- Any global minimizer of the strictly convex CBF-QP objective is unique. -/
theorem eq_of_isCBFQPOptimal {γ Ds : ℝ} {p : Fin N → Vec2} {i : Fin N} {uHat u₁ u₂ : Vec2}
    (h₁ : IsCBFQPOptimal γ Ds p i uHat u₁) (h₂ : IsCBFQPOptimal γ Ds p i uHat u₂) :
    u₁ = u₂ := by
  have hmid_feas : IsCBFQPFeasible γ Ds p i ((1 / 2 : ℝ) • (u₁ + u₂)) := by
    intro j hj
    rw [inner_smul_right, inner_add_right]
    linarith [h₁.1 j hj, h₂.1 j hj]
  have hle1 : ‖u₁ - uHat‖ ^ 2 ≤ ‖(1 / 2 : ℝ) • (u₁ + u₂) - uHat‖ ^ 2 := by
    simpa [cbfQPCost_def] using h₁.2 _ hmid_feas
  have hle2 : ‖u₂ - uHat‖ ^ 2 ≤ ‖(1 / 2 : ℝ) • (u₁ + u₂) - uHat‖ ^ 2 := by
    simpa [cbfQPCost_def] using h₂.2 _ hmid_feas
  have hpara :
      ‖(1 / 2 : ℝ) • (u₁ + u₂) - uHat‖ ^ 2 + ‖(1 / 2 : ℝ) • (u₁ - u₂)‖ ^ 2 =
        (‖u₁ - uHat‖ ^ 2 + ‖u₂ - uHat‖ ^ 2) / 2 := by
    have h1 : (1 / 2 : ℝ) • (u₁ + u₂) - uHat = (1 / 2 : ℝ) • ((u₁ - uHat) + (u₂ - uHat)) := by
      apply Vec2.ext <;> simp <;> ring
    have h2 : (1 / 2 : ℝ) • (u₁ - u₂) = (1 / 2 : ℝ) • ((u₁ - uHat) - (u₂ - uHat)) := by
      apply Vec2.ext <;> simp
    rw [h1, h2]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    linarith [parallelogram_law_with_norm ℝ (u₁ - uHat) (u₂ - uHat)]
  have hdiff_zero : ‖(1 / 2 : ℝ) • (u₁ - u₂)‖ ^ 2 ≤ 0 := by linarith
  have hnorm_zero : ‖(1 / 2 : ℝ) • (u₁ - u₂)‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hdiff_zero (sq_nonneg _))
  rcases smul_eq_zero.mp (norm_eq_zero.mp hnorm_zero) with hnum | heq
  · norm_num at hnum
  · exact sub_eq_zero.mp heq

/-- The Lagrangian
$L(\boldsymbol{u}_i, \boldsymbol{\mu}_i) = \|\boldsymbol{u}_i - \hat{\boldsymbol{u}}_i\|^2 +
\sum_{j \ne i} \mu_{ij}(\langle\boldsymbol{a}_{ij}, \boldsymbol{u}_i\rangle - b_{ij})$
of robot $i$'s CBF-QP. -/
noncomputable def cbfLagrangian (γ Ds : ℝ) (p : Fin N → Vec2) (i : Fin N) (uHat ui : Vec2)
    (μi : Fin N → ℝ) : ℝ :=
  ‖ui - uHat‖ ^ 2 + ∑ j ∈ univ.erase i, μi j * feasibilityFlag γ Ds (p i) (p j) ui

theorem cbfLagrangian_def (γ Ds : ℝ) (p : Fin N → Vec2) (i : Fin N) (uHat ui : Vec2)
    (μi : Fin N → ℝ) :
    cbfLagrangian γ Ds p i uHat ui μi =
      ‖ui - uHat‖ ^ 2 + ∑ j ∈ univ.erase i, μi j * feasibilityFlag γ Ds (p i) (p j) ui := by
  rfl

/-- The Karush–Kuhn–Tucker (KKT) conditions for a primal-dual pair $(\boldsymbol{u}^*_i,
\boldsymbol{\mu}^*_i)$ of robot $i$'s CBF-QP. -/
structure IsCBFKKT (γ Ds : ℝ) (p : Fin N → Vec2) (i : Fin N) (uHat uStar : Vec2)
    (μStar : Fin N → ℝ) : Prop where
  /-- Stationarity:
  $\boldsymbol{u}^*_i = \hat{\boldsymbol{u}}_i - \frac{1}{2}\sum_{j \ne i} \mu^*_{ij}
  \boldsymbol{a}_{ij}$. -/
  stationarity :
    uStar = uHat - (1 / 2 : ℝ) • ∑ j ∈ univ.erase i, μStar j • cbfConstraintVec (p i) (p j)
  /-- Primal feasibility:
  $\langle\boldsymbol{a}_{ij}, \boldsymbol{u}^*_i\rangle \le b_{ij}$ for all $j \ne i$. -/
  primal_feasible : IsCBFQPFeasible γ Ds p i uStar
  /-- Dual feasibility: $\mu^*_{ij} \ge 0$ for all $j \ne i$. -/
  dual_feasible : ∀ j : Fin N, j ≠ i → 0 ≤ μStar j
  /-- Complementary slackness:
  $\mu^*_{ij}(\langle\boldsymbol{a}_{ij}, \boldsymbol{u}^*_i\rangle - b_{ij}) = 0$ for all
  $j \ne i$. -/
  complementary_slackness :
    ∀ j : Fin N, j ≠ i → μStar j * feasibilityFlag γ Ds (p i) (p j) uStar = 0

/-! ### 3.1 Bridge to `Optimization.IsQPPrimalOpt` and `Optimization.IsQPKKT` -/

/-- Hessian matrix $H = 2 I_2$ of robot $i$'s CBF-QP objective. -/
def cbfQPHessian : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem cbfQPHessian_def : cbfQPHessian = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Positive definiteness of `cbfQPHessian = 2 I₂`. -/
theorem cbfQPHessian_posDef : cbfQPHessian.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext r s; fin_cases r <;> fin_cases s <;> simp [cbfQPHessian, Matrix.conjTranspose]
  · have hquad : star x ⬝ᵥ (cbfQPHessian *ᵥ x) = 2 * (x 0 ^ 2 + x 1 ^ 2) := by
      simp [cbfQPHessian, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun d ↦ by fin_cases d <;> simp [h.1, h.2])
    rcases hne with h0 | h1
    · nlinarith [sq_nonneg (x 1), sq_pos_of_ne_zero h0]
    · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1]

/-- Linear objective vector $\boldsymbol{g} = -2\hat{\boldsymbol{u}}_i$ of robot $i$'s CBF-QP. -/
def cbfQPGrad (uHat : Vec2) : Fin 2 → ℝ := fun d ↦ -2 * uHat d

theorem cbfQPGrad_def (uHat : Vec2) : cbfQPGrad uHat = fun d ↦ -2 * uHat d := by rfl

/-- Constraint matrix $A$ of robot $i$'s CBF-QP indexed by `{j : Fin N // j ≠ i}`. -/
def cbfQPMatrix (p : Fin N → Vec2) (i : Fin N) :
    Matrix {j : Fin N // j ≠ i} (Fin 2) ℝ :=
  Matrix.of fun j d ↦ cbfConstraintVec (p i) (p j.1) d

theorem cbfQPMatrix_def (p : Fin N → Vec2) (i : Fin N) :
    cbfQPMatrix p i = Matrix.of fun j d ↦ cbfConstraintVec (p i) (p j.1) d := by rfl

/-- Constraint right-hand side vector $b$ of robot $i$'s CBF-QP indexed by
`{j : Fin N // j ≠ i}`. -/
noncomputable def cbfQPBound (γ Ds : ℝ) (p : Fin N → Vec2) (i : Fin N) :
    {j : Fin N // j ≠ i} → ℝ :=
  fun j ↦ cbfConstraintBound γ Ds (p i) (p j.1)

theorem cbfQPBound_def (γ Ds : ℝ) (p : Fin N → Vec2) (i : Fin N) :
    cbfQPBound γ Ds p i = fun j ↦ cbfConstraintBound γ Ds (p i) (p j.1) := by rfl

private theorem cbfQPMatrix_mulVec_apply (p : Fin N → Vec2) (i : Fin N) (ui : Vec2)
    (j : {j : Fin N // j ≠ i}) :
    (cbfQPMatrix p i *ᵥ fun d ↦ ui d) j = ⟪cbfConstraintVec (p i) (p j.1), ui⟫ := by
  rw [cbfQPMatrix_def, mulVec, dotProduct, Fin.sum_univ_two, inner_vec2]; rfl

private theorem qpObj_cbfQP_eq (uHat ui : Vec2) :
    Optimization.qpObj cbfQPHessian (cbfQPGrad uHat) (fun d ↦ ui d) =
      cbfQPCost uHat ui - ‖uHat‖ ^ 2 := by
  rw [Optimization.qpObj_def, cbfQPCost_def, norm_sq_vec2, norm_sq_vec2]
  simp [cbfQPHessian_def, cbfQPGrad_def, dotProduct, mulVec, Fin.sum_univ_two]; ring

private theorem sum_vec2_apply {α : Type*} (s : Finset α) (f : α → Vec2) (d : Fin 2) :
    (∑ a ∈ s, f a) d = ∑ a ∈ s, f a d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Equivalence between `IsCBFQPFeasible` and `Optimization.IsQPFeasible`. -/
theorem isCBFQPFeasible_iff_isQPFeasible {γ Ds : ℝ} {p : Fin N → Vec2} {i : Fin N} {ui : Vec2} :
    IsCBFQPFeasible γ Ds p i ui ↔
      Optimization.IsQPFeasible (cbfQPMatrix p i) (cbfQPBound γ Ds p i) (fun d ↦ ui d) := by
  rw [isCBFQPFeasible_iff, Optimization.isQPFeasible_iff]
  constructor
  · intro h ⟨j, hj⟩
    rw [cbfQPMatrix_mulVec_apply, cbfQPBound_def]
    exact h j hj
  · intro h j hj
    have hj' := h ⟨j, hj⟩
    rwa [cbfQPMatrix_mulVec_apply, cbfQPBound_def] at hj'

/-- Equivalence between `IsCBFQPOptimal` and `Optimization.IsQPPrimalOpt` on `EuclideanSpace ℝ
(Fin 2)`. -/
theorem isCBFQPOptimal_iff_isQPPrimalOpt {γ Ds : ℝ} {p : Fin N → Vec2} {i : Fin N}
    {uHat uStar : Vec2} :
    IsCBFQPOptimal γ Ds p i uHat uStar ↔
      Optimization.IsQPPrimalOpt cbfQPHessian (cbfQPGrad uHat) (cbfQPMatrix p i)
        (cbfQPBound γ Ds p i) (fun d ↦ uStar d) := by
  rw [isCBFQPOptimal_iff, Optimization.isQPPrimalOpt_iff, isCBFQPFeasible_iff_isQPFeasible]
  refine and_congr_right fun _ ↦ ⟨fun h q hq ↦ ?_, fun h ui hui ↦ ?_⟩
  · let uq : Vec2 := vec2 (q 0) (q 1)
    have hq_eq : (fun d ↦ uq d) = q := by funext d; fin_cases d <;> simp [uq]
    have huq : IsCBFQPFeasible γ Ds p i uq :=
      isCBFQPFeasible_iff_isQPFeasible.mpr (hq_eq.symm ▸ hq)
    have hle := h uq huq
    rw [← hq_eq, qpObj_cbfQP_eq, qpObj_cbfQP_eq]
    linarith
  · have hle := h (fun d ↦ ui d) (isCBFQPFeasible_iff_isQPFeasible.mp hui)
    rw [qpObj_cbfQP_eq, qpObj_cbfQP_eq] at hle
    linarith

/-- Sufficiency of KKT conditions for the CBF-QP: any primal-dual pair satisfying `IsCBFKKT` is
the unique global minimizer of robot $i$'s CBF-QP. -/
theorem isCBFQPOptimal_of_isCBFKKT {γ Ds : ℝ} {p : Fin N → Vec2} {i : Fin N} {uHat uStar : Vec2}
    {μStar : Fin N → ℝ} (hkkt : IsCBFKKT γ Ds p i uHat uStar μStar) :
    IsCBFQPOptimal γ Ds p i uHat uStar := by
  refine ⟨hkkt.primal_feasible, fun ui hui ↦ ?_⟩
  rw [cbfQPCost_def, cbfQPCost_def]
  have hexpand :
      ‖ui - uHat‖ ^ 2 =
        ‖ui - uStar‖ ^ 2 + ‖uStar - uHat‖ ^ 2 + 2 * ⟪uStar - uHat, ui - uStar⟫ := by
    have hsplit : ui - uHat = (ui - uStar) + (uStar - uHat) := by abel
    rw [hsplit, norm_add_sq_real, real_inner_comm]; ring
  have hstat : uStar - uHat =
      -((1 / 2 : ℝ) • ∑ j ∈ univ.erase i, μStar j • cbfConstraintVec (p i) (p j)) := by
    rw [hkkt.stationarity, sub_sub_cancel_left]
  have hinner : 0 ≤ 2 * ⟪uStar - uHat, ui - uStar⟫ := by
    rw [hstat, inner_neg_left, inner_smul_left, RCLike.conj_to_real, sum_inner]
    have hsum :
        2 * -((1 / 2 : ℝ) * ∑ j ∈ univ.erase i,
          ⟪μStar j • cbfConstraintVec (p i) (p j), ui - uStar⟫) =
        ∑ j ∈ univ.erase i,
          -(μStar j * ⟪cbfConstraintVec (p i) (p j), ui - uStar⟫) := by
      rw [mul_neg, ← mul_assoc, (by norm_num : 2 * (1 / 2 : ℝ) = 1), one_mul,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real]
    rw [hsum]
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hjne : j ≠ i := (mem_erase.mp hj).1
    have hcs := hkkt.complementary_slackness j hjne
    have hμ := hkkt.dual_feasible j hjne
    have hfeas := hui j hjne
    rw [inner_sub_right, mul_sub]
    have hcs' :
        μStar j * ⟪cbfConstraintVec (p i) (p j), uStar⟫ =
          μStar j * cbfConstraintBound γ Ds (p i) (p j) := by
      rw [feasibilityFlag_def, mul_sub, sub_eq_zero] at hcs; exact hcs
    linarith [mul_le_mul_of_nonneg_left hfeas hμ]
  linarith [sq_nonneg ‖ui - uStar‖]

/-- Necessity of KKT conditions for the CBF-QP via polyhedral quadratic programming duality
(`Optimization.exists_isQPKKT_of_isQPPrimalOpt`). -/
theorem exists_isCBFKKT_of_isCBFQPOptimal {γ Ds : ℝ} {p : Fin N → Vec2} {i : Fin N}
    {uHat uStar : Vec2} (hopt : IsCBFQPOptimal γ Ds p i uHat uStar) :
    ∃ μStar : Fin N → ℝ, IsCBFKKT γ Ds p i uHat uStar μStar := by
  have hqp := isCBFQPOptimal_iff_isQPPrimalOpt.mp hopt
  have hsymm : cbfQPHessian.IsSymm := cbfQPHessian_posDef.isHermitian
  obtain ⟨lam, hkkt⟩ := Optimization.exists_isQPKKT_of_isQPPrimalOpt hsymm hqp
  let μStar : Fin N → ℝ := fun j ↦ if hj : j ≠ i then lam ⟨j, hj⟩ else 0
  have hcoord : ∀ d : Fin 2,
      uStar d =
        (uHat - (1 / 2 : ℝ) • ∑ j ∈ univ.erase i, μStar j • cbfConstraintVec (p i) (p j)) d := by
    intro d
    have hd := congrFun hkkt.stationarity d
    simp only [Pi.add_apply, Pi.zero_apply, cbfQPGrad_def, cbfQPHessian_def, smul_mulVec,
      one_mulVec, Pi.smul_apply, smul_eq_mul] at hd
    have hAt :
        ((cbfQPMatrix p i)ᵀ *ᵥ lam) d =
          ∑ j ∈ univ.erase i, μStar j * cbfConstraintVec (p i) (p j) d := by
      rw [mulVec, dotProduct, ← Finset.sum_attach (univ.erase i)]
      refine Fintype.sum_equiv
        { toFun := fun j ↦ ⟨j.1, mem_erase.mpr ⟨j.2, mem_univ j.1⟩⟩
          invFun := fun j ↦ ⟨j.1, (mem_erase.mp j.2).1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl } _ _ fun j ↦ ?_
      simp [cbfQPMatrix_def, μStar, j.2, mul_comm]
    rw [hAt] at hd
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sum_vec2_apply]
    linarith
  refine ⟨μStar, Vec2.ext (hcoord 0) (hcoord 1), hopt.1, ?_, ?_⟩
  · intro j hj
    dsimp only [μStar]
    split_ifs
    exact hkkt.lam_nonneg ⟨j, hj⟩
  · intro j hj
    dsimp only [μStar]
    split_ifs
    have hcs := hkkt.comp_slack ⟨j, hj⟩
    rwa [cbfQPMatrix_mulVec_apply, cbfQPBound_def, ← feasibilityFlag_def] at hcs

/-- The KKT conditions `IsCBFKKT` are both necessary and sufficient for global optimality
`IsCBFQPOptimal` of robot $i$'s CBF-QP. -/
theorem isCBFQPOptimal_iff_exists_isCBFKKT {γ Ds : ℝ} {p : Fin N → Vec2} {i : Fin N}
    {uHat uStar : Vec2} :
    IsCBFQPOptimal γ Ds p i uHat uStar ↔
      ∃ μStar : Fin N → ℝ, IsCBFKKT γ Ds p i uHat uStar μStar :=
  ⟨exists_isCBFKKT_of_isCBFQPOptimal, fun ⟨_, hkkt⟩ ↦ isCBFQPOptimal_of_isCBFKKT hkkt⟩

/-- Whenever robot $i$'s CBF-QP is feasible, there exists a unique optimal control
$\boldsymbol{u}^*_i$. -/
theorem existsUnique_isCBFQPOptimal {γ Ds : ℝ} {p : Fin N → Vec2} {i : Fin N} (uHat : Vec2)
    (hfeas : ∃ u₀ : Vec2, IsCBFQPFeasible γ Ds p i u₀) :
    ∃! uStar : Vec2, IsCBFQPOptimal γ Ds p i uHat uStar := by
  obtain ⟨u₀, hu₀⟩ := hfeas
  obtain ⟨q, hq, _⟩ := Optimization.existsUnique_isQPPrimalOpt_of_posDef cbfQPHessian_posDef
    (cbfQPGrad uHat) (cbfQPMatrix p i) (cbfQPBound γ Ds p i)
    ⟨fun d ↦ u₀ d, isCBFQPFeasible_iff_isQPFeasible.mp hu₀⟩
  let uStar : Vec2 := vec2 (q 0) (q 1)
  have hq_eq : (fun d ↦ uStar d) = q := by funext d; fin_cases d <;> simp [uStar]
  have hopt : IsCBFQPOptimal γ Ds p i uHat uStar :=
    isCBFQPOptimal_iff_isQPPrimalOpt.mpr (hq_eq.symm ▸ hq)
  exact ⟨uStar, hopt, fun u' hu' ↦ eq_of_isCBFQPOptimal hu' hopt⟩

/-- The set of active collision-avoidance constraints
$\mathcal{A}(\boldsymbol{u}^*_i) = \{j \ne i \mid \langle\boldsymbol{a}_{ij},
\boldsymbol{u}^*_i\rangle = b_{ij}\}$. -/
noncomputable def activeConstraintSet (γ Ds : ℝ) (p : Fin N → Vec2) (i : Fin N)
    (uStar : Vec2) : Finset (Fin N) :=
  (univ.erase i).filter fun j ↦
    ⟪cbfConstraintVec (p i) (p j), uStar⟫ = cbfConstraintBound γ Ds (p i) (p j)

theorem activeConstraintSet_def (γ Ds : ℝ) (p : Fin N → Vec2) (i : Fin N) (uStar : Vec2) :
    activeConstraintSet γ Ds p i uStar =
      (univ.erase i).filter fun j ↦
        ⟪cbfConstraintVec (p i) (p j), uStar⟫ = cbfConstraintBound γ Ds (p i) (p j) := by rfl

@[simp]
theorem mem_activeConstraintSet_iff {γ Ds : ℝ} {p : Fin N → Vec2} {i j : Fin N} {uStar : Vec2} :
    j ∈ activeConstraintSet γ Ds p i uStar ↔
      j ≠ i ∧ ⟪cbfConstraintVec (p i) (p j), uStar⟫ = cbfConstraintBound γ Ds (p i) (p j) := by
  rw [activeConstraintSet_def, mem_filter, mem_erase]
  exact and_congr_left' (and_iff_left (Finset.mem_univ j))

/-- The set of inactive collision-avoidance constraints
$\mathcal{IA}(\boldsymbol{u}^*_i) = \{j \ne i \mid \langle\boldsymbol{a}_{ij},
\boldsymbol{u}^*_i\rangle < b_{ij}\}$. -/
noncomputable def inactiveConstraintSet (γ Ds : ℝ) (p : Fin N → Vec2) (i : Fin N)
    (uStar : Vec2) : Finset (Fin N) :=
  (univ.erase i).filter fun j ↦
    ⟪cbfConstraintVec (p i) (p j), uStar⟫ < cbfConstraintBound γ Ds (p i) (p j)

theorem inactiveConstraintSet_def (γ Ds : ℝ) (p : Fin N → Vec2) (i : Fin N) (uStar : Vec2) :
    inactiveConstraintSet γ Ds p i uStar =
      (univ.erase i).filter fun j ↦
        ⟪cbfConstraintVec (p i) (p j), uStar⟫ < cbfConstraintBound γ Ds (p i) (p j) := by rfl

@[simp]
theorem mem_inactiveConstraintSet_iff {γ Ds : ℝ} {p : Fin N → Vec2} {i j : Fin N} {uStar : Vec2} :
    j ∈ inactiveConstraintSet γ Ds p i uStar ↔
      j ≠ i ∧ ⟪cbfConstraintVec (p i) (p j), uStar⟫ < cbfConstraintBound γ Ds (p i) (p j) := by
  rw [inactiveConstraintSet_def, mem_filter, mem_erase]
  exact and_congr_left' (and_iff_left (Finset.mem_univ j))

/-- Disjointness of $\mathcal{A}(\boldsymbol{u}^*_i)$ and $\mathcal{IA}(\boldsymbol{u}^*_i)$. -/
theorem disjoint_activeConstraintSet_inactiveConstraintSet (γ Ds : ℝ) (p : Fin N → Vec2)
    (i : Fin N) (uStar : Vec2) :
    Disjoint (activeConstraintSet γ Ds p i uStar) (inactiveConstraintSet γ Ds p i uStar) := by
  rw [Finset.disjoint_left]
  intro j hja hji
  rw [mem_activeConstraintSet_iff] at hja
  rw [mem_inactiveConstraintSet_iff] at hji
  exact hji.2.ne hja.2

/-- Under primal feasibility, $\mathcal{A}(\boldsymbol{u}^*_i)$ and
$\mathcal{IA}(\boldsymbol{u}^*_i)$ partition `univ.erase i`. -/
theorem activeConstraintSet_union_inactiveConstraintSet {γ Ds : ℝ} {p : Fin N → Vec2} {i : Fin N}
    {uStar : Vec2} (hfeas : IsCBFQPFeasible γ Ds p i uStar) :
    activeConstraintSet γ Ds p i uStar ∪ inactiveConstraintSet γ Ds p i uStar = univ.erase i := by
  ext j
  rw [Finset.mem_union, mem_activeConstraintSet_iff, mem_inactiveConstraintSet_iff, mem_erase]
  constructor
  · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact ⟨hne, Finset.mem_univ j⟩
  · rintro ⟨hne, _⟩
    rcases lt_or_eq_of_le (hfeas j hne) with hlt | heq
    · exact Or.inr ⟨hne, hlt⟩
    · exact Or.inl ⟨hne, heq⟩

/-- Complementary slackness forces $\mu^*_{ij} = 0$ for every inactive constraint
$j \in \mathcal{IA}(\boldsymbol{u}^*_i)$. -/
theorem multiplier_eq_zero_of_mem_inactiveConstraintSet {γ Ds : ℝ} {p : Fin N → Vec2} {i j : Fin N}
    {uHat uStar : Vec2} {μStar : Fin N → ℝ} (hkkt : IsCBFKKT γ Ds p i uHat uStar μStar)
    (hj : j ∈ inactiveConstraintSet γ Ds p i uStar) :
    μStar j = 0 := by
  rw [mem_inactiveConstraintSet_iff] at hj
  have hcs := hkkt.complementary_slackness j hj.1
  have hflag : feasibilityFlag γ Ds (p i) (p j) uStar ≠ 0 :=
    ((feasibilityFlag_lt_zero_iff γ Ds (p i) (p j) uStar).mpr hj.2).ne
  exact (mul_eq_zero.mp hcs).resolve_right hflag

/-- Active-restricted stationarity:
$\boldsymbol{u}^*_i = \hat{\boldsymbol{u}}_i -
\frac{1}{2}\sum_{j \in \mathcal{A}(\boldsymbol{u}^*_i)} \mu^*_{ij}\boldsymbol{a}_{ij}$. -/
theorem stationarity_activeConstraintSet {γ Ds : ℝ} {p : Fin N → Vec2} {i : Fin N}
    {uHat uStar : Vec2} {μStar : Fin N → ℝ} (hkkt : IsCBFKKT γ Ds p i uHat uStar μStar) :
    uStar =
      uHat -
        (1 / 2 : ℝ) •
          ∑ j ∈ activeConstraintSet γ Ds p i uStar, μStar j • cbfConstraintVec (p i) (p j) := by
  have hsum :
      ∑ j ∈ univ.erase i, μStar j • cbfConstraintVec (p i) (p j) =
        ∑ j ∈ activeConstraintSet γ Ds p i uStar, μStar j • cbfConstraintVec (p i) (p j) := by
    rw [← activeConstraintSet_union_inactiveConstraintSet hkkt.primal_feasible,
      Finset.sum_union (disjoint_activeConstraintSet_inactiveConstraintSet γ Ds p i uStar)]
    have hinact :
        ∑ j ∈ inactiveConstraintSet γ Ds p i uStar, μStar j • cbfConstraintVec (p i) (p j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [multiplier_eq_zero_of_mem_inactiveConstraintSet hkkt hj, zero_smul]
    rw [hinact, add_zero]
  rw [← hsum, ← hkkt.stationarity]

/-! ## 4. Closed-Form Single-Constraint (Two-Robot) CBF-QP Solution -/

/-- Closed-form Lagrange multiplier $\mu^*_{ij} = \max\left(0, 2\frac{\langle\boldsymbol{a}_{ij},
\hat{\boldsymbol{u}}_i\rangle - b_{ij}}{\|\boldsymbol{a}_{ij}\|^2}\right)$ for a two-robot
single-constraint CBF-QP. -/
noncomputable def singleConstraintMultiplier (γ Ds : ℝ) (pi pj uHat : Vec2) : ℝ :=
  if feasibilityFlag γ Ds pi pj uHat < 0 then 0
  else 2 * feasibilityFlag γ Ds pi pj uHat / ‖cbfConstraintVec pi pj‖ ^ 2

theorem singleConstraintMultiplier_def (γ Ds : ℝ) (pi pj uHat : Vec2) :
    singleConstraintMultiplier γ Ds pi pj uHat =
      if feasibilityFlag γ Ds pi pj uHat < 0 then 0
      else 2 * feasibilityFlag γ Ds pi pj uHat / ‖cbfConstraintVec pi pj‖ ^ 2 := by rfl

/-- Closed-form optimal control $\boldsymbol{u}^*_i = \hat{\boldsymbol{u}}_i -
\frac{1}{2}\mu^*_{ij}\boldsymbol{a}_{ij}$ for a two-robot single-constraint CBF-QP. -/
noncomputable def singleConstraintControl (γ Ds : ℝ) (pi pj uHat : Vec2) : Vec2 :=
  uHat - (1 / 2 : ℝ) • (singleConstraintMultiplier γ Ds pi pj uHat • cbfConstraintVec pi pj)

theorem singleConstraintControl_def (γ Ds : ℝ) (pi pj uHat : Vec2) :
    singleConstraintControl γ Ds pi pj uHat =
      uHat -
        (1 / 2 : ℝ) • (singleConstraintMultiplier γ Ds pi pj uHat • cbfConstraintVec pi pj) := by
  rfl

/-- When the feasibility flag is strictly negative ($f_{ij}(\hat{\boldsymbol{u}}_i) < 0$), the
single-constraint Lagrange multiplier vanishes. -/
theorem singleConstraintMultiplier_of_neg {γ Ds : ℝ} {pi pj uHat : Vec2}
    (h : feasibilityFlag γ Ds pi pj uHat < 0) :
    singleConstraintMultiplier γ Ds pi pj uHat = 0 := by
  rw [singleConstraintMultiplier_def]; split_ifs; rfl

/-- When the feasibility flag is strictly negative ($f_{ij}(\hat{\boldsymbol{u}}_i) < 0$), the
single-constraint optimal control equals $\hat{\boldsymbol{u}}_i$. -/
theorem singleConstraintControl_of_neg {γ Ds : ℝ} {pi pj uHat : Vec2}
    (h : feasibilityFlag γ Ds pi pj uHat < 0) :
    singleConstraintControl γ Ds pi pj uHat = uHat := by
  rw [singleConstraintControl_def, singleConstraintMultiplier_of_neg h, zero_smul, smul_zero,
    sub_zero]

/-- When the feasibility flag is nonnegative ($f_{ij}(\hat{\boldsymbol{u}}_i) \ge 0$), the
single-constraint Lagrange multiplier equals
$2 f_{ij}(\hat{\boldsymbol{u}}_i) / \|\boldsymbol{a}_{ij}\|^2$. -/
theorem singleConstraintMultiplier_of_nonneg {γ Ds : ℝ} {pi pj uHat : Vec2}
    (h : 0 ≤ feasibilityFlag γ Ds pi pj uHat) :
    singleConstraintMultiplier γ Ds pi pj uHat =
      2 * feasibilityFlag γ Ds pi pj uHat / ‖cbfConstraintVec pi pj‖ ^ 2 := by
  rw [singleConstraintMultiplier_def]
  have hnot : ¬feasibilityFlag γ Ds pi pj uHat < 0 := not_lt.mpr h
  split_ifs; rfl

/-- Nonnegativity of `singleConstraintMultiplier`. -/
theorem singleConstraintMultiplier_nonneg (γ Ds : ℝ) (pi pj uHat : Vec2) :
    0 ≤ singleConstraintMultiplier γ Ds pi pj uHat := by
  rw [singleConstraintMultiplier_def]
  split_ifs with h
  · exact le_rfl
  · have hnn : 0 ≤ feasibilityFlag γ Ds pi pj uHat := not_lt.mp h
    positivity

/-- When $f_{ij}(\hat{\boldsymbol{u}}_i) \ge 0$ and $\boldsymbol{p}_i \ne \boldsymbol{p}_j$, the
single-constraint optimal control projects onto the active boundary
$\langle\boldsymbol{a}_{ij}, \boldsymbol{u}^*_i\rangle = b_{ij}$. -/
theorem inner_singleConstraintControl_of_nonneg {γ Ds : ℝ} {pi pj uHat : Vec2} (hne : pi ≠ pj)
    (h : 0 ≤ feasibilityFlag γ Ds pi pj uHat) :
    ⟪cbfConstraintVec pi pj, singleConstraintControl γ Ds pi pj uHat⟫ =
      cbfConstraintBound γ Ds pi pj := by
  have hnorm : ‖cbfConstraintVec pi pj‖ ^ 2 ≠ 0 := by
    rw [norm_cbfConstraintVec]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  rw [singleConstraintControl_def, singleConstraintMultiplier_of_nonneg h, inner_sub_right,
    inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, feasibilityFlag_def]
  have hmul :
      2 * (⟪cbfConstraintVec pi pj, uHat⟫ - cbfConstraintBound γ Ds pi pj) /
          ‖cbfConstraintVec pi pj‖ ^ 2 * ‖cbfConstraintVec pi pj‖ ^ 2 =
        2 * (⟪cbfConstraintVec pi pj, uHat⟫ - cbfConstraintBound γ Ds pi pj) :=
    div_mul_cancel₀ _ hnorm
  rw [hmul]; ring

/-- In a two-robot system (`N = 2`), `singleConstraintControl` and `singleConstraintMultiplier`
satisfy the KKT conditions `IsCBFKKT` whenever $\boldsymbol{p}_i \ne \boldsymbol{p}_j$. -/
theorem isCBFKKT_two_singleConstraint {γ Ds : ℝ} {p : Fin 2 → Vec2} {i j : Fin 2} (hij : j ≠ i)
    (hdist : p i ≠ p j) (uHat : Vec2) :
    IsCBFKKT γ Ds p i uHat (singleConstraintControl γ Ds (p i) (p j) uHat)
      (fun k ↦ if k = j then singleConstraintMultiplier γ Ds (p i) (p j) uHat else 0) := by
  have herase : (univ.erase i : Finset (Fin 2)) = {j} := by
    ext k
    rw [mem_erase, Finset.mem_singleton, and_iff_left (Finset.mem_univ k)]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | contradiction | decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [herase, sum_singleton]; simp [singleConstraintControl_def]
  · intro k hk
    have hkj : k = j := Finset.mem_singleton.mp (herase ▸ mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    subst hkj
    rcases lt_or_ge (feasibilityFlag γ Ds (p i) (p k) uHat) 0 with hlt | hge
    · rw [singleConstraintControl_of_neg hlt]
      exact ((feasibilityFlag_lt_zero_iff γ Ds (p i) (p k) uHat).mp hlt).le
    · exact (inner_singleConstraintControl_of_nonneg hdist hge).le
  · intro k _
    split_ifs
    · exact singleConstraintMultiplier_nonneg γ Ds (p i) (p j) uHat
    · exact le_rfl
  · intro k hk
    have hkj : k = j := Finset.mem_singleton.mp (herase ▸ mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    subst hkj
    simp only [↓reduceIte]
    rcases lt_or_ge (feasibilityFlag γ Ds (p i) (p k) uHat) 0 with hlt | hge
    · rw [singleConstraintMultiplier_of_neg hlt, zero_mul]
    · rw [feasibilityFlag_def, inner_singleConstraintControl_of_nonneg hdist hge, sub_self,
        mul_zero]

/-- In a two-robot system (`N = 2`), `singleConstraintControl` is the unique global optimal control
of the CBF-QP whenever $\boldsymbol{p}_i \ne \boldsymbol{p}_j$. -/
theorem isCBFQPOptimal_two_singleConstraint {γ Ds : ℝ} {p : Fin 2 → Vec2} {i j : Fin 2}
    (hij : j ≠ i) (hdist : p i ≠ p j) (uHat : Vec2) :
    IsCBFQPOptimal γ Ds p i uHat (singleConstraintControl γ Ds (p i) (p j) uHat) :=
  isCBFQPOptimal_of_isCBFKKT (isCBFKKT_two_singleConstraint hij hdist uHat)

/-! ## 5. Deadlock Definitions, Reformulated KKT Conditions, and Active-Set Properties -/

/-- Robot $i$ is in deadlock at configuration `p` if $\boldsymbol{u}^*_i = \boldsymbol{0}$ is the
optimal control of robot $i$'s CBF-QP while $\boldsymbol{p}_i \ne \boldsymbol{p}_{d_i}$
(equivalently $\hat{\boldsymbol{u}}_i(\boldsymbol{p}_i) \ne \boldsymbol{0}$ when
$k_{p_i} \ne 0$). -/
def IsRobotInDeadlock (γ Ds : ℝ) (kp : Fin N → ℝ) (pd p : Fin N → Vec2) (i : Fin N) : Prop :=
  IsCBFQPOptimal γ Ds p i (nominalControl (kp i) (pd i) (p i)) 0 ∧ p i ≠ pd i

theorem isRobotInDeadlock_def (γ Ds : ℝ) (kp : Fin N → ℝ) (pd p : Fin N → Vec2) (i : Fin N) :
    IsRobotInDeadlock γ Ds kp pd p i =
      (IsCBFQPOptimal γ Ds p i (nominalControl (kp i) (pd i) (p i)) 0 ∧ p i ≠ pd i) := by rfl

/-- Equivalence of the $\boldsymbol{p}_i \ne \boldsymbol{p}_{d_i}$ and
$\hat{\boldsymbol{u}}_i(\boldsymbol{p}_i) \ne \boldsymbol{0}$ formulations of deadlock when
$k_{p_i} \ne 0$. -/
theorem isRobotInDeadlock_iff_nominalControl_ne_zero {γ Ds : ℝ} {kp : Fin N → ℝ}
    {pd p : Fin N → Vec2} {i : Fin N} (hkp : kp i ≠ 0) :
    IsRobotInDeadlock γ Ds kp pd p i ↔
      IsCBFQPOptimal γ Ds p i (nominalControl (kp i) (pd i) (p i)) 0 ∧
        nominalControl (kp i) (pd i) (p i) ≠ 0 := by
  rw [isRobotInDeadlock_def]
  exact and_congr_right' (nominalControl_ne_zero_iff hkp).symm

/-- Primal feasibility of $\boldsymbol{u}^*_i = \boldsymbol{0}$ in deadlock is equivalent to
$0 \le b_{ij} \iff D_s \le \|\Delta\boldsymbol{p}_{ij}\|$ for all $j \ne i$. -/
theorem isCBFQPFeasible_zero_iff {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 ≤ Ds) {p : Fin N → Vec2}
    {i : Fin N} :
    IsCBFQPFeasible γ Ds p i 0 ↔ ∀ j : Fin N, j ≠ i → Ds ≤ ‖relPos (p i) (p j)‖ := by
  simp only [isCBFQPFeasible_iff, inner_zero_right, cbfConstraintBound_nonneg_iff hγ hDs]

/-- Complementary slackness at $\boldsymbol{u}^*_i = \boldsymbol{0}$ reduces to
$\mu^*_{ij}(\|\Delta\boldsymbol{p}_{ij}\|^2 - D_s^2) = 0$. -/
theorem complementary_slackness_zero_iff {γ Ds : ℝ} (hγ : 0 < γ) {pi pj : Vec2} {μij : ℝ} :
    μij * feasibilityFlag γ Ds pi pj 0 = 0 ↔ μij * (‖relPos pi pj‖ ^ 2 - Ds ^ 2) = 0 := by
  rw [feasibilityFlag_zero_control, cbfConstraintBound_def, safetyIndex_def]
  constructor <;> intro h
  · have hγ4 : γ / 4 ≠ 0 := by linarith
    have : (-(γ / 4)) * (μij * (‖relPos pi pj‖ ^ 2 - Ds ^ 2)) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hγ4)
  · linear_combination -(γ / 4) * h

/-- At zero control $\boldsymbol{u}^*_i = \boldsymbol{0}$, the active constraint set is precisely
the set of robots at distance $D_s$ from robot $i$:
$\mathcal{A}(\boldsymbol{0}) = \{j \ne i \mid \|\Delta\boldsymbol{p}_{ij}\| = D_s\}$. -/
theorem mem_activeConstraintSet_zero_iff {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 ≤ Ds)
    {p : Fin N → Vec2} {i j : Fin N} :
    j ∈ activeConstraintSet γ Ds p i 0 ↔ j ≠ i ∧ ‖relPos (p i) (p j)‖ = Ds := by
  rw [mem_activeConstraintSet_iff, inner_zero_right, eq_comm,
    cbfConstraintBound_eq_zero_iff hγ hDs]

/-- At zero control $\boldsymbol{u}^*_i = \boldsymbol{0}$, the inactive constraint set is precisely
the set of robots at distance strictly greater than $D_s$ from robot $i$. -/
theorem mem_inactiveConstraintSet_zero_iff {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 ≤ Ds)
    {p : Fin N → Vec2} {i j : Fin N} :
    j ∈ inactiveConstraintSet γ Ds p i 0 ↔ j ≠ i ∧ Ds < ‖relPos (p i) (p j)‖ := by
  rw [mem_inactiveConstraintSet_iff, inner_zero_right, cbfConstraintBound_def,
    mul_pos_iff_of_pos_left (by linarith), safetyIndex_pos_iff hDs]

/-- If robot $i$ is in deadlock ($\boldsymbol{u}^*_i = \boldsymbol{0}$ satisfies KKT and
$\boldsymbol{p}_i \ne \boldsymbol{p}_{d_i}$ with $k_{p_i} \ne 0$), then its active constraint set
$\mathcal{A}(\boldsymbol{0})$ is non-empty. -/
theorem activeConstraintSet_zero_nonempty {γ Ds : ℝ} {kp : Fin N → ℝ} {pd p : Fin N → Vec2}
    {i : Fin N} {μStar : Fin N → ℝ} (hkp : kp i ≠ 0) (hp : p i ≠ pd i)
    (hkkt : IsCBFKKT γ Ds p i (nominalControl (kp i) (pd i) (p i)) 0 μStar) :
    (activeConstraintSet γ Ds p i 0).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hstat := stationarity_activeConstraintSet hkkt
  rw [hempty, sum_empty, smul_zero, sub_zero] at hstat
  exact (nominalControl_ne_zero_iff hkp).mpr hp hstat.symm

/-- Lemma 9 (`\label{activesetisnonempty}`): if robot $i$ is in deadlock (`IsRobotInDeadlock`)
with $k_{p_i} \ne 0$, then its active constraint set $\mathcal{A}(\boldsymbol{0})$ is
non-empty. -/
theorem activeConstraintSet_zero_nonempty_of_isRobotInDeadlock {γ Ds : ℝ} {kp : Fin N → ℝ}
    {pd p : Fin N → Vec2} {i : Fin N} (hkp : kp i ≠ 0)
    (hdead : IsRobotInDeadlock γ Ds kp pd p i) :
    (activeConstraintSet γ Ds p i 0).Nonempty := by
  obtain ⟨μStar, hkkt⟩ := exists_isCBFKKT_of_isCBFQPOptimal hdead.1
  exact activeConstraintSet_zero_nonempty hkp hdead.2 hkkt

/-- Force-equilibrium form of stationarity in deadlock:
$\hat{\boldsymbol{u}}_i(\boldsymbol{p}_i) = \frac{1}{2}\sum_{j \in \mathcal{A}(\boldsymbol{0})}
\mu^*_{ij}\boldsymbol{a}_{ij}$ holds if and only if
$-k_{p_i}(\boldsymbol{p}_i - \boldsymbol{p}_{d_i}) + \frac{1}{2}\sum_{j \in
\mathcal{A}(\boldsymbol{0})} \mu^*_{ij}\Delta\boldsymbol{p}_{ij} = \boldsymbol{0}$. -/
theorem force_equilibrium_iff {γ Ds : ℝ} {kp : Fin N → ℝ} {pd p : Fin N → Vec2} {i : Fin N}
    {μStar : Fin N → ℝ} :
    nominalControl (kp i) (pd i) (p i) =
      (1 / 2 : ℝ) •
        ∑ j ∈ activeConstraintSet γ Ds p i 0, μStar j • cbfConstraintVec (p i) (p j) ↔
      -kp i • (p i - pd i) +
        (1 / 2 : ℝ) • ∑ j ∈ activeConstraintSet γ Ds p i 0, μStar j • relPos (p i) (p j) = 0 := by
  have hsum :
      (∑ j ∈ activeConstraintSet γ Ds p i 0, μStar j • cbfConstraintVec (p i) (p j)) =
        -∑ j ∈ activeConstraintSet γ Ds p i 0, μStar j • relPos (p i) (p j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cbfConstraintVec_def, smul_neg]
  rw [nominalControl_def, hsum, smul_neg, ← sub_eq_zero, sub_neg_eq_add]

/-- The reformulated KKT characterization of deadlock for robot $i$. -/
def IsRobotInDeadlockKKT (γ Ds : ℝ) (kp : Fin N → ℝ) (pd p : Fin N → Vec2) (i : Fin N) : Prop :=
  (∀ j : Fin N, j ≠ i → Ds ≤ ‖relPos (p i) (p j)‖) ∧
    (∃ μStar : Fin N → ℝ,
      (∀ j : Fin N, j ≠ i → 0 ≤ μStar j) ∧
      (∀ j ∈ inactiveConstraintSet γ Ds p i 0, μStar j = 0) ∧
      nominalControl (kp i) (pd i) (p i) =
        (1 / 2 : ℝ) •
          ∑ j ∈ activeConstraintSet γ Ds p i 0, μStar j • cbfConstraintVec (p i) (p j)) ∧
    p i ≠ pd i

theorem isRobotInDeadlockKKT_def (γ Ds : ℝ) (kp : Fin N → ℝ) (pd p : Fin N → Vec2) (i : Fin N) :
    IsRobotInDeadlockKKT γ Ds kp pd p i =
      ((∀ j : Fin N, j ≠ i → Ds ≤ ‖relPos (p i) (p j)‖) ∧
        (∃ μStar : Fin N → ℝ,
          (∀ j : Fin N, j ≠ i → 0 ≤ μStar j) ∧
          (∀ j ∈ inactiveConstraintSet γ Ds p i 0, μStar j = 0) ∧
          nominalControl (kp i) (pd i) (p i) =
            (1 / 2 : ℝ) •
              ∑ j ∈ activeConstraintSet γ Ds p i 0, μStar j • cbfConstraintVec (p i) (p j)) ∧
        p i ≠ pd i) := by rfl

/-- Equivalence between `IsRobotInDeadlockKKT` and existence of KKT multipliers at
$\boldsymbol{u}^*_i = \boldsymbol{0}$ together with $\boldsymbol{p}_i \ne \boldsymbol{p}_{d_i}$. -/
theorem isRobotInDeadlockKKT_iff_exists_isCBFKKT {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 ≤ Ds)
    {kp : Fin N → ℝ} {pd p : Fin N → Vec2} {i : Fin N} :
    IsRobotInDeadlockKKT γ Ds kp pd p i ↔
      (∃ μStar : Fin N → ℝ,
        IsCBFKKT γ Ds p i (nominalControl (kp i) (pd i) (p i)) 0 μStar) ∧ p i ≠ pd i := by
  rw [isRobotInDeadlockKKT_def]
  constructor
  · rintro ⟨hdist, ⟨μStar, hμ_nn, hμ_inact, hstat⟩, hp⟩
    have hfeas : IsCBFQPFeasible γ Ds p i 0 := (isCBFQPFeasible_zero_iff hγ hDs).mpr hdist
    refine ⟨⟨μStar, ?_, hfeas, hμ_nn, ?_⟩, hp⟩
    · rw [← activeConstraintSet_union_inactiveConstraintSet hfeas,
        Finset.sum_union (disjoint_activeConstraintSet_inactiveConstraintSet γ Ds p i 0)]
      have hin :
          ∑ j ∈ inactiveConstraintSet γ Ds p i 0, μStar j • cbfConstraintVec (p i) (p j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hμ_inact j hj, zero_smul]
      rw [hin, add_zero, ← hstat, sub_self]
    · intro j hj
      have hj_mem : j ∈ activeConstraintSet γ Ds p i 0 ∪ inactiveConstraintSet γ Ds p i 0 := by
        rw [activeConstraintSet_union_inactiveConstraintSet hfeas]
        exact mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      rcases mem_union.mp hj_mem with hact | hinact
      · rw [mem_activeConstraintSet_iff] at hact
        rw [feasibilityFlag_def, hact.2, sub_self, mul_zero]
      · rw [hμ_inact j hinact, zero_mul]
  · rintro ⟨⟨μStar, hkkt⟩, hp⟩
    have hμ_inact : ∀ j ∈ inactiveConstraintSet γ Ds p i 0, μStar j = 0 := fun j hj ↦
      multiplier_eq_zero_of_mem_inactiveConstraintSet hkkt hj
    refine ⟨(isCBFQPFeasible_zero_iff hγ hDs).mp hkkt.primal_feasible,
      ⟨μStar, hkkt.dual_feasible, hμ_inact, ?_⟩, hp⟩
    exact sub_eq_zero.mp (stationarity_activeConstraintSet hkkt).symm

/-- Exact equivalence between the primal deadlock definition `IsRobotInDeadlock` and the
reformulated KKT characterization `IsRobotInDeadlockKKT` for $\gamma > 0$ and $D_s \ge 0$. -/
theorem isRobotInDeadlock_iff_isRobotInDeadlockKKT {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 ≤ Ds)
    {kp : Fin N → ℝ} {pd p : Fin N → Vec2} {i : Fin N} :
    IsRobotInDeadlock γ Ds kp pd p i ↔ IsRobotInDeadlockKKT γ Ds kp pd p i := by
  rw [isRobotInDeadlock_def, isCBFQPOptimal_iff_exists_isCBFKKT,
    isRobotInDeadlockKKT_iff_exists_isCBFKKT hγ hDs]

/-- Sufficiency direction from `IsRobotInDeadlockKKT` to `IsRobotInDeadlock`. -/
theorem isRobotInDeadlock_of_isRobotInDeadlockKKT {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 ≤ Ds)
    {kp : Fin N → ℝ} {pd p : Fin N → Vec2} {i : Fin N}
    (h : IsRobotInDeadlockKKT γ Ds kp pd p i) :
    IsRobotInDeadlock γ Ds kp pd p i :=
  (isRobotInDeadlock_iff_isRobotInDeadlockKKT hγ hDs).mpr h

/-- The ego-robot deadlock set $\mathcal{D}_i \subseteq \mathbb{R}^2$ as a subset of robot $i$'s
position space given a joint configuration `p`. -/
def robotDeadlockSet (γ Ds : ℝ) (kp : Fin N → ℝ) (pd p : Fin N → Vec2) (i : Fin N) : Set Vec2 :=
  {pi : Vec2 | IsRobotInDeadlockKKT γ Ds kp pd (Function.update p i pi) i}

theorem robotDeadlockSet_def (γ Ds : ℝ) (kp : Fin N → ℝ) (pd p : Fin N → Vec2) (i : Fin N) :
    robotDeadlockSet γ Ds kp pd p i =
      {pi : Vec2 | IsRobotInDeadlockKKT γ Ds kp pd (Function.update p i pi) i} := by rfl

@[simp]
theorem mem_robotDeadlockSet_iff (γ Ds : ℝ) (kp : Fin N → ℝ) (pd p : Fin N → Vec2) (i : Fin N)
    (pi : Vec2) :
    pi ∈ robotDeadlockSet γ Ds kp pd p i ↔
      IsRobotInDeadlockKKT γ Ds kp pd (Function.update p i pi) i := by rfl

theorem self_mem_robotDeadlockSet_iff (γ Ds : ℝ) (kp : Fin N → ℝ) (pd p : Fin N → Vec2)
    (i : Fin N) :
    p i ∈ robotDeadlockSet γ Ds kp pd p i ↔ IsRobotInDeadlockKKT γ Ds kp pd p i := by
  rw [mem_robotDeadlockSet_iff, Function.update_eq_self]

/-- Equivalence between membership in `robotDeadlockSet` and the primal deadlock condition
`IsRobotInDeadlock` for $\gamma > 0$ and $D_s \ge 0$. -/
theorem mem_robotDeadlockSet_iff_isRobotInDeadlock {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 ≤ Ds)
    (kp : Fin N → ℝ) (pd p : Fin N → Vec2) (i : Fin N) (pi : Vec2) :
    pi ∈ robotDeadlockSet γ Ds kp pd p i ↔
      IsRobotInDeadlock γ Ds kp pd (Function.update p i pi) i :=
  (isRobotInDeadlock_iff_isRobotInDeadlockKKT hγ hDs).symm

/-- The system deadlock set $\mathcal{D}_{\mathrm{system}} \subseteq (\mathbb{R}^2)^N$ consisting
of all joint robot configurations in which every robot $i \in \{1, \dots, N\}$ is in deadlock. -/
def systemDeadlockSet (γ Ds : ℝ) (kp : Fin N → ℝ) (pd : Fin N → Vec2) : Set (Fin N → Vec2) :=
  {p : Fin N → Vec2 | ∀ i : Fin N, IsRobotInDeadlockKKT γ Ds kp pd p i}

theorem systemDeadlockSet_def (γ Ds : ℝ) (kp : Fin N → ℝ) (pd : Fin N → Vec2) :
    systemDeadlockSet γ Ds kp pd =
      {p : Fin N → Vec2 | ∀ i : Fin N, IsRobotInDeadlockKKT γ Ds kp pd p i} := by rfl

@[simp, grind =]
theorem mem_systemDeadlockSet_iff (γ Ds : ℝ) (kp : Fin N → ℝ) (pd p : Fin N → Vec2) :
    p ∈ systemDeadlockSet γ Ds kp pd ↔ ∀ i : Fin N, IsRobotInDeadlockKKT γ Ds kp pd p i := by rfl

/-- Equivalence between `p ∈ systemDeadlockSet` and `∀ i, IsRobotInDeadlock` for $\gamma > 0$ and
$D_s \ge 0$. -/
theorem mem_systemDeadlockSet_iff_forall_isRobotInDeadlock {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 ≤ Ds)
    (kp : Fin N → ℝ) (pd p : Fin N → Vec2) :
    p ∈ systemDeadlockSet γ Ds kp pd ↔ ∀ i : Fin N, IsRobotInDeadlock γ Ds kp pd p i := by
  rw [mem_systemDeadlockSet_iff]
  exact forall_congr' fun _ ↦ (isRobotInDeadlock_iff_isRobotInDeadlockKKT hγ hDs).symm

/-- Product-set characterization of $\mathcal{D}_{\mathrm{system}}$: a joint configuration `p`
belongs to `systemDeadlockSet` if and only if `p i ∈ robotDeadlockSet γ Ds kp pd p i` for all
$i$. -/
theorem mem_systemDeadlockSet_iff_forall_mem_robotDeadlockSet (γ Ds : ℝ) (kp : Fin N → ℝ)
    (pd p : Fin N → Vec2) :
    p ∈ systemDeadlockSet γ Ds kp pd ↔ ∀ i : Fin N, p i ∈ robotDeadlockSet γ Ds kp pd p i := by
  simp

/-- Symmetry of active constraints at zero control: robot $i$'s constraint with robot $j$ is active
at $\boldsymbol{u}^*_i = \boldsymbol{0}$ if and only if robot $j$'s constraint with robot $i$ is
active at $\boldsymbol{u}^*_j = \boldsymbol{0}$. -/
theorem mem_activeConstraintSet_zero_comm (γ Ds : ℝ) (p : Fin N → Vec2) (i j : Fin N) :
    j ∈ activeConstraintSet γ Ds p i 0 ↔ i ∈ activeConstraintSet γ Ds p j 0 := by
  simp only [mem_activeConstraintSet_iff, inner_zero_right]
  rw [ne_comm, cbfConstraintBound_comm]

/-- Symmetry of inactive constraints at zero control: robot $i$'s constraint with robot $j$ is
inactive at $\boldsymbol{u}^*_i = \boldsymbol{0}$ if and only if robot $j$'s constraint with robot
$i$ is inactive at $\boldsymbol{u}^*_j = \boldsymbol{0}$. -/
theorem mem_inactiveConstraintSet_zero_comm (γ Ds : ℝ) (p : Fin N → Vec2) (i j : Fin N) :
    j ∈ inactiveConstraintSet γ Ds p i 0 ↔ i ∈ inactiveConstraintSet γ Ds p j 0 := by
  simp only [mem_inactiveConstraintSet_iff, inner_zero_right]
  rw [ne_comm, cbfConstraintBound_comm]

end NRobotQP

end Papers.arxiv_2206_01781
