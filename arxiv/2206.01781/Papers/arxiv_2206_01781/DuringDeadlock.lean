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

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2206_01781.DeadlockGraphs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Module

/-!
# Multi-Robot System Deadlock: Two-Robot and Three-Robot Geometric Analysis

This module formalizes Section 5.3 (`\label{two_robot_analysis}`) and Section 5.4
(`\label{three_robot_analysis}`) from Jaskaran Grover, Changliu Liu, and Katia Sycara, *"The
Before, During and After of Multi-Robot Deadlock"* (`arXiv:2206.01781v1`), under standard Lean
axioms, building on `Papers.«arxiv-2206.01781».DeadlockGraphs` (Section 5.2).

## Main declarations

- `twoRobot_safety_margin_apart`, `mem_twoRobot_systemDeadlockSet_iff`,
  `twoRobot_deadlock_multiplier_eq`, `twoRobotDeadlockCandidate`,
  `twoRobotDeadlockCandidate_mem_systemDeadlockSet`, `twoRobot_systemDeadlockSet_nonempty`,
  `twoRobot_deadlock_collinear`, `twoRobot_deadlock_collinear_and_dist_eq`,
  `twoRobot_deadlock_dist_abs_sub_eq`, `twoRobot_deadlock_dist_sum_erratum_counterexample`,
  `measurableSet_twoRobot_systemDeadlockSet`, `twoRobot_systemDeadlockSet_volume_zero`:
  safety-margin separation (Theorem 3, `\label{touching}`), unconditional collinear family and
  nonemptiness for arbitrary desired goals (Theorem 4, `\label{nonempty}`), collinearity,
  unconditional distance-difference identity and conditional distance-sum equality, counterexample
  for $0 < D_G < D_s$, Borel measurability, and zero Lebesgue measure of
  $\mathcal{D}_{\mathrm{system}}$ (Theorem 5).
- `threeRobot_safety_margin_apart`, `threeRobotSymmetricGoals`, `threeRobotCategoryACandidate`,
  `threeRobotCategoryBCandidate`, `threeRobotCategoryACandidate_mem_systemDeadlockSet`,
  `threeRobotCategoryBCandidate_mem_systemDeadlockSet`, `threeRobot_systemDeadlockSet_nonempty`:
  Category A / Category B classification (Theorem 6, `\label{touching3}`) and nonemptiness
  witnesses for both categories (Theorem 7, `\label{nonempty3}`).

## Source correspondence

- `\label{two_robot_analysis}`, `\label{touching}`, `\label{nonempty}`, Theorem 5 (zero
  measure): Section 5.3 two-robot system deadlock geometry, nonemptiness, and null measure.
- `\label{three_robot_analysis}`, `\label{touching3}`, `\label{nonempty3}`: Section 5.4
  three-robot Category A / Category B deadlock geometry and nonemptiness.
-/

public section

open Finset MeasureTheory Real Set SimpleGraph
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2206_01781

/-! ## 1. Section 5.3: Characteristics of Two-Robot Deadlock (`\label{two_robot_analysis}`)

This section formalizes Theorem 3 (`\label{touching}`), Theorem 4 (`\label{nonempty}`), and
Theorem 5 (collinearity, distance-sum identity and erratum repair, measurability, and zero Lebesgue
measure of $\mathcal{D}_{\mathrm{system}}$). -/

section TwoRobotAnalysis

private theorem univ_erase_fin_two_zero : (univ.erase 0 : Finset (Fin 2)) = {1} := by decide
private theorem univ_erase_fin_two_one : (univ.erase 1 : Finset (Fin 2)) = {0} := by decide

/-- In two-robot system deadlock, each robot's sole collision-avoidance constraint is active, the
robots are separated by the exact safety distance $\|\Delta\boldsymbol{p}_{12}\| = D_s$
($h_{12} = 0$), and $(\boldsymbol{p}_1, \boldsymbol{p}_2)$ lies on
`pairwiseSafeBoundary Ds = frontier (pairwiseSafeSet Ds)`. -/
theorem twoRobot_safety_margin_apart {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds)
    {kp : Fin 2 → ℝ} {pd p : Fin 2 → Vec2} (hkp : ∀ i : Fin 2, kp i ≠ 0)
    (hp : p ∈ systemDeadlockSet γ Ds kp pd) :
    activeConstraintSet γ Ds p 0 0 = {1} ∧ activeConstraintSet γ Ds p 1 0 = {0} ∧
      ‖relPos (p 0) (p 1)‖ = Ds ∧ safetyIndex Ds (p 0) (p 1) = 0 ∧
      (p 0, p 1) ∈ pairwiseSafeBoundary Ds ∧ (p 0, p 1) ∈ frontier (pairwiseSafeSet Ds) := by
  obtain ⟨⟨_, hkkt₀⟩, hne₀⟩ := (isRobotInDeadlockKKT_iff_exists_isCBFKKT hγ hDs.le).mp
    ((mem_systemDeadlockSet_iff γ Ds kp pd p).mp hp 0)
  obtain ⟨⟨_, hkkt₁⟩, hne₁⟩ := (isRobotInDeadlockKKT_iff_exists_isCBFKKT hγ hDs.le).mp
    ((mem_systemDeadlockSet_iff γ Ds kp pd p).mp hp 1)
  have hact0 : activeConstraintSet γ Ds p 0 0 = {1} := (Finset.subset_singleton_iff.mp (by
    rw [activeConstraintSet_def, ← univ_erase_fin_two_zero]; exact Finset.filter_subset _ _))
    |>.resolve_left (Finset.nonempty_iff_ne_empty.mp
      (activeConstraintSet_zero_nonempty (hkp 0) hne₀ hkkt₀))
  have hact1 : activeConstraintSet γ Ds p 1 0 = {0} := (Finset.subset_singleton_iff.mp (by
    rw [activeConstraintSet_def, ← univ_erase_fin_two_one]; exact Finset.filter_subset _ _))
    |>.resolve_left (Finset.nonempty_iff_ne_empty.mp
      (activeConstraintSet_zero_nonempty (hkp 1) hne₁ hkkt₁))
  have hdist : ‖relPos (p 0) (p 1)‖ = Ds :=
    ((mem_activeConstraintSet_zero_iff hγ hDs.le).mp (by rw [hact0]; simp)).2
  have hsafety : safetyIndex Ds (p 0) (p 1) = 0 := (safetyIndex_eq_zero_iff hDs.le).mpr hdist
  have hbdry : (p 0, p 1) ∈ pairwiseSafeBoundary Ds :=
    (mem_pairwiseSafeBoundary_iff Ds (p 0, p 1)).mpr hsafety
  exact ⟨hact0, hact1, hdist, hsafety, hbdry, (frontier_pairwiseSafeSet hDs).symm ▸ hbdry⟩

/-- Explicit two-robot characterization of `systemDeadlockSet`: for $\gamma, D_s > 0$ and nonzero
gains, `p` is in system deadlock if and only if $\|\Delta\boldsymbol{p}_{12}\| = D_s$, neither
robot is at its goal, and nonnegative multipliers $\mu^*_{12}, \mu^*_{21} \ge 0$ balance the
nominal controls along $\boldsymbol{a}_{12}$ and $\boldsymbol{a}_{21}$. -/
theorem mem_twoRobot_systemDeadlockSet_iff {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds)
    {kp : Fin 2 → ℝ} (hkp : ∀ i : Fin 2, kp i ≠ 0) {pd p : Fin 2 → Vec2} :
    p ∈ systemDeadlockSet γ Ds kp pd ↔
      ‖relPos (p 0) (p 1)‖ = Ds ∧
        (∃ μ₁₂ : ℝ, 0 ≤ μ₁₂ ∧
          nominalControl (kp 0) (pd 0) (p 0) = (1 / 2 : ℝ) • (μ₁₂ • cbfConstraintVec (p 0) (p 1))) ∧
        (∃ μ₂₁ : ℝ, 0 ≤ μ₂₁ ∧
          nominalControl (kp 1) (pd 1) (p 1) = (1 / 2 : ℝ) • (μ₂₁ • cbfConstraintVec (p 1) (p 0))) ∧
        p 0 ≠ pd 0 ∧ p 1 ≠ pd 1 := by
  constructor
  · intro hp; obtain ⟨hact0, hact1, hdist, _, _, _⟩ := twoRobot_safety_margin_apart hγ hDs hkp hp
    obtain ⟨_, ⟨μ₀, hμ₀_nn, _, hstat₀⟩, hne₀⟩ :=
      isRobotInDeadlockKKT_def _ _ _ _ _ _ |>.mp ((mem_systemDeadlockSet_iff γ Ds kp pd p).mp hp 0)
    obtain ⟨_, ⟨μ₁, hμ₁_nn, _, hstat₁⟩, hne₁⟩ :=
      isRobotInDeadlockKKT_def _ _ _ _ _ _ |>.mp ((mem_systemDeadlockSet_iff γ Ds kp pd p).mp hp 1)
    rw [hact0, Finset.sum_singleton] at hstat₀; rw [hact1, Finset.sum_singleton] at hstat₁
    exact ⟨hdist, ⟨μ₀ 1, hμ₀_nn 1 (by decide), hstat₀⟩,
      ⟨μ₁ 0, hμ₁_nn 0 (by decide), hstat₁⟩, hne₀, hne₁⟩
  · rintro ⟨hdist, ⟨μ₁₂, hμ₁₂, hstat₀⟩, ⟨μ₂₁, hμ₂₁, hstat₁⟩, hne₀, hne₁⟩
    have hdist' : ‖relPos (p 1) (p 0)‖ = Ds := by rwa [norm_relPos_comm]
    rw [mem_systemDeadlockSet_iff]; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [isRobotInDeadlockKKT_iff_exists_isCBFKKT hγ hDs.le]
      exact ⟨⟨fun j ↦ if j = 1 then μ₁₂ else 0,
        by rw [univ_erase_fin_two_zero, Finset.sum_singleton, hstat₀]; simp,
        (isCBFQPFeasible_zero_iff hγ hDs.le).mpr
          (Fin.forall_fin_two.mpr ⟨fun h ↦ False.elim (h rfl), fun _ ↦ hdist.ge⟩),
        fun j _ ↦ by split_ifs <;> [exact hμ₁₂; exact le_rfl],
        Fin.forall_fin_two.mpr ⟨fun h ↦ False.elim (h rfl), fun _ ↦ by
          rw [feasibilityFlag_zero_control,
            (cbfConstraintBound_eq_zero_iff hγ hDs.le).mpr hdist, neg_zero, mul_zero]⟩⟩, hne₀⟩
    · rw [isRobotInDeadlockKKT_iff_exists_isCBFKKT hγ hDs.le]
      exact ⟨⟨fun j ↦ if j = 0 then μ₂₁ else 0,
        by rw [univ_erase_fin_two_one, Finset.sum_singleton, hstat₁]; simp,
        (isCBFQPFeasible_zero_iff hγ hDs.le).mpr
          (Fin.forall_fin_two.mpr ⟨fun _ ↦ hdist'.ge, fun h ↦ False.elim (h rfl)⟩),
        fun j _ ↦ by split_ifs <;> [exact hμ₂₁; exact le_rfl],
        Fin.forall_fin_two.mpr ⟨fun _ ↦ by rw [feasibilityFlag_zero_control,
          (cbfConstraintBound_eq_zero_iff hγ hDs.le).mpr hdist', neg_zero, mul_zero],
          fun h ↦ False.elim (h rfl)⟩⟩, hne₁⟩

/-- Closed-form expression $\mu^*_{ij} = 2\langle\boldsymbol{a}_{ij},
\hat{\boldsymbol{u}}_i\rangle / \|\boldsymbol{a}_{ij}\|^2$ for the Lagrange multiplier in two-robot
deadlock whenever $\boldsymbol{a}_{ij} \ne \boldsymbol{0}$. -/
theorem twoRobot_deadlock_multiplier_eq {pi pj uHat : Vec2} {μij : ℝ}
    (ha : cbfConstraintVec pi pj ≠ 0)
    (hstat : uHat = (1 / 2 : ℝ) • (μij • cbfConstraintVec pi pj)) :
    μij = 2 * ⟪cbfConstraintVec pi pj, uHat⟫ / ‖cbfConstraintVec pi pj‖ ^ 2 := by
  have hnorm_sq : ‖cbfConstraintVec pi pj‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  rw [hstat, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hnorm_sq]

/-- Candidate collinear two-robot configuration parameterized by $\alpha \in \mathbb{R}$ for
distinct desired goals $\boldsymbol{p}_{d_1} \ne \boldsymbol{p}_{d_2}$. -/
noncomputable def twoRobotDeadlockCandidate (Ds : ℝ) (pd : Fin 2 → Vec2) (α : ℝ) : Fin 2 → Vec2 :=
  ![α • pd 0 + (1 - α) • pd 1, α • pd 0 + (1 - α) • pd 1 - (Ds / ‖pd 1 - pd 0‖) • (pd 1 - pd 0)]

theorem twoRobotDeadlockCandidate_def (Ds : ℝ) (pd : Fin 2 → Vec2) (α : ℝ) :
    twoRobotDeadlockCandidate Ds pd α =
      ![α • pd 0 + (1 - α) • pd 1,
        α • pd 0 + (1 - α) • pd 1 - (Ds / ‖pd 1 - pd 0‖) • (pd 1 - pd 0)] := by rfl

@[simp] theorem twoRobotDeadlockCandidate_apply_zero (Ds : ℝ) (pd : Fin 2 → Vec2) (α : ℝ) :
    twoRobotDeadlockCandidate Ds pd α 0 = α • pd 0 + (1 - α) • pd 1 := by rfl

@[simp] theorem twoRobotDeadlockCandidate_apply_one (Ds : ℝ) (pd : Fin 2 → Vec2) (α : ℝ) :
    twoRobotDeadlockCandidate Ds pd α 1 =
      α • pd 0 + (1 - α) • pd 1 - (Ds / ‖pd 1 - pd 0‖) • (pd 1 - pd 0) := by rfl

/-- Unit-direction form of `twoRobotDeadlockCandidate`: when $\boldsymbol{p}_{d_2} -
\boldsymbol{p}_{d_1} = D_G \hat{\boldsymbol{e}}_\beta$ with $D_G > 0$,
$\boldsymbol{p}^*_2 = \boldsymbol{p}^*_1 - D_s \hat{\boldsymbol{e}}_\beta$. -/
theorem twoRobotDeadlockCandidate_of_unitDir (Ds : ℝ) {pd : Fin 2 → Vec2} {DG β : ℝ}
    (hDG : 0 < DG) (hdir : pd 1 - pd 0 = DG • unitDir β) (α : ℝ) :
    twoRobotDeadlockCandidate Ds pd α 1 =
      twoRobotDeadlockCandidate Ds pd α 0 - Ds • unitDir β := by
  have hnorm : ‖pd 1 - pd 0‖ = DG := by rw [hdir, norm_smul_unitDir, abs_of_pos hDG]
  rw [twoRobotDeadlockCandidate_apply_one, twoRobotDeadlockCandidate_apply_zero, hnorm, hdir,
    smul_smul, div_mul_cancel₀ _ hDG.ne']

/-- Every parameter $\alpha \in (0, 1)$ yields a collinear configuration
`twoRobotDeadlockCandidate Ds pd α ∈ systemDeadlockSet γ Ds kp pd` with strictly positive KKT
multipliers $\mu^*_{12} = 2 k_{p_1}(1 - \alpha) D_G / D_s > 0$ and
$\mu^*_{21} = 2 k_{p_2}(\alpha D_G + D_s) / D_s > 0$. -/
theorem twoRobotDeadlockCandidate_mem_systemDeadlockSet {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds)
    {kp : Fin 2 → ℝ} (hkp0 : 0 < kp 0) (hkp1 : 0 < kp 1) {pd : Fin 2 → Vec2}
    (hpd : pd 0 ≠ pd 1) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    let pStar := twoRobotDeadlockCandidate Ds pd α
    let DG := ‖pd 1 - pd 0‖
    let μ₁₂ := 2 * kp 0 * (1 - α) * DG / Ds
    let μ₂₁ := 2 * kp 1 * (α * DG + Ds) / Ds
    pStar ∈ systemDeadlockSet γ Ds kp pd ∧ 0 < μ₁₂ ∧ 0 < μ₂₁ ∧
      nominalControl (kp 0) (pd 0) (pStar 0) =
        (1 / 2 : ℝ) • (μ₁₂ • cbfConstraintVec (pStar 0) (pStar 1)) ∧
      nominalControl (kp 1) (pd 1) (pStar 1) =
        (1 / 2 : ℝ) • (μ₂₁ • cbfConstraintVec (pStar 1) (pStar 0)) ∧
      (∀ i : Fin 2, cross2D (pStar i - pd 0) (pd 1 - pd 0) = 0) := by
  dsimp only
  let pStar := twoRobotDeadlockCandidate Ds pd α; let v := pd 1 - pd 0; let DG := ‖v‖
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hpd.symm
  have hDG_pos : 0 < DG := norm_pos_iff.mpr hv_ne
  have hα0 : 0 < α := hα.1; have hα1 : 0 < 1 - α := sub_pos.mpr hα.2
  let μ₁₂ := 2 * kp 0 * (1 - α) * DG / Ds; let μ₂₁ := 2 * kp 1 * (α * DG + Ds) / Ds
  have hμ₁₂_pos : 0 < μ₁₂ := by positivity
  have hμ₂₁_pos : 0 < μ₂₁ := by positivity
  have hrel : relPos (pStar 0) (pStar 1) = (Ds / DG) • v := by
    dsimp only [pStar, DG, v]; rw [relPos_def, twoRobotDeadlockCandidate_apply_zero,
      twoRobotDeadlockCandidate_apply_one]; module
  have hdist : ‖relPos (pStar 0) (pStar 1)‖ = Ds := by
    rw [hrel, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hDs hDG_pos),
      div_mul_cancel₀ _ hDG_pos.ne']
  have ha01 : cbfConstraintVec (pStar 0) (pStar 1) = -(Ds / DG) • v := by
    rw [cbfConstraintVec_def, hrel, neg_smul]
  have ha10 : cbfConstraintVec (pStar 1) (pStar 0) = (Ds / DG) • v := by
    rw [cbfConstraintVec_swap (pStar 1) (pStar 0), ha01, neg_smul, neg_neg]
  have hdiff0 : pStar 0 - pd 0 = (1 - α) • v := by
    dsimp only [pStar, v]; rw [twoRobotDeadlockCandidate_apply_zero]; module
  have hdiff1 : pStar 1 - pd 1 = -(α + Ds / DG) • v := by
    dsimp only [pStar, DG, v]; rw [twoRobotDeadlockCandidate_apply_one]; module
  have hne0 : pStar 0 ≠ pd 0 := fun h ↦
    hv_ne ((smul_eq_zero.mp (hdiff0.symm.trans (sub_eq_zero.mpr h))).resolve_left hα1.ne')
  have hne1 : pStar 1 ≠ pd 1 := fun h ↦ hv_ne ((smul_eq_zero.mp
    (hdiff1.symm.trans (sub_eq_zero.mpr h))).resolve_left (neg_lt_zero.mpr (by positivity)).ne)
  have hstat0 : nominalControl (kp 0) (pd 0) (pStar 0) =
      (1 / 2 : ℝ) • (μ₁₂ • cbfConstraintVec (pStar 0) (pStar 1)) := by
    rw [nominalControl_def, hdiff0, ha01, smul_smul, smul_smul, smul_smul]
    congr 1; dsimp only [μ₁₂]; field_simp [hDs.ne', hDG_pos.ne']
  have hstat1 : nominalControl (kp 1) (pd 1) (pStar 1) =
      (1 / 2 : ℝ) • (μ₂₁ • cbfConstraintVec (pStar 1) (pStar 0)) := by
    rw [nominalControl_def, hdiff1, ha10, smul_smul, smul_smul, smul_smul]
    congr 1; dsimp only [μ₂₁]; field_simp [hDs.ne', hDG_pos.ne']
  refine ⟨(mem_twoRobot_systemDeadlockSet_iff hγ hDs
      (Fin.forall_fin_two.mpr ⟨hkp0.ne', hkp1.ne'⟩)).mpr
      ⟨hdist, ⟨μ₁₂, hμ₁₂_pos.le, hstat0⟩, ⟨μ₂₁, hμ₂₁_pos.le, hstat1⟩, hne0, hne1⟩,
    hμ₁₂_pos, hμ₂₁_pos, hstat0, hstat1, Fin.forall_fin_two.mpr ⟨
      by rw [hdiff0, cross2D_smul_left, cross2D_self, mul_zero], by
        rw [show pStar 1 - pd 0 = (1 - α - Ds / DG) • v by
          dsimp only [pStar, DG, v]; rw [twoRobotDeadlockCandidate_apply_one]; module,
          cross2D_smul_left, cross2D_self, mul_zero]⟩⟩

/-- Nonemptiness of `systemDeadlockSet` for two robots: for all $\gamma, D_s > 0$, positive gains
$k_{p_1}, k_{p_2} > 0$, and arbitrary desired goals $\boldsymbol{p}_{d_1}, \boldsymbol{p}_{d_2}$,
there exists an injective one-parameter family `pFam : ℝ → Fin 2 → Vec2` (given by
`twoRobotDeadlockCandidate Ds pd` when $\boldsymbol{p}_{d_1} \ne \boldsymbol{p}_{d_2}$) such that
for every $\alpha \in (0, 1)$, `pFam α ∈ systemDeadlockSet γ Ds kp pd` and the robots and their
goals are collinear along a nonzero direction `v`, and `(systemDeadlockSet γ Ds kp pd).Nonempty`
holds unconditionally. -/
theorem twoRobot_systemDeadlockSet_nonempty {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds)
    {kp : Fin 2 → ℝ} (hkp0 : 0 < kp 0) (hkp1 : 0 < kp 1) (pd : Fin 2 → Vec2) :
    (∃ pFam : ℝ → Fin 2 → Vec2, Function.Injective pFam ∧
      ∀ α ∈ Ioo (0 : ℝ) 1,
        pFam α ∈ systemDeadlockSet γ Ds kp pd ∧
          ∃ v : Vec2, v ≠ 0 ∧ (∀ i : Fin 2, ∃ c : ℝ, pFam α i - pd 0 = c • v) ∧
            ∃ c : ℝ, pd 1 - pd 0 = c • v) ∧
      (systemDeadlockSet γ Ds kp pd).Nonempty := by
  obtain ⟨pFam, hinj, hmem⟩ : ∃ pFam : ℝ → Fin 2 → Vec2, Function.Injective pFam ∧
      ∀ α ∈ Ioo (0 : ℝ) 1,
        pFam α ∈ systemDeadlockSet γ Ds kp pd ∧
          ∃ v : Vec2, v ≠ 0 ∧ (∀ i : Fin 2, ∃ c : ℝ, pFam α i - pd 0 = c • v) ∧
            ∃ c : ℝ, pd 1 - pd 0 = c • v := by
    by_cases hpd : pd 0 = pd 1
    · refine ⟨fun α ↦ ![pd 0 + (α * Ds) • unitDir 0, pd 0 - ((1 - α) * Ds) • unitDir 0],
        fun α₁ α₂ h ↦ ?_, fun α hα ↦ ?_⟩
      · have h0 := congrArg (· 0) h
        simp only [Matrix.cons_val_zero] at h0
        have hsub : ((α₁ - α₂) * Ds) • unitDir 0 = 0 := by
          rw [sub_mul, sub_smul, sub_eq_zero]; exact add_left_cancel h0
        have hmul : (α₁ - α₂) * Ds = 0 := (smul_eq_zero.mp hsub).resolve_right (unitDir_ne_zero 0)
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hDs.ne')
      · let pStar : Fin 2 → Vec2 :=
          ![pd 0 + (α * Ds) • unitDir 0, pd 0 - ((1 - α) * Ds) • unitDir 0]
        have hrel : relPos (pStar 0) (pStar 1) = Ds • unitDir 0 := by
          simp only [pStar, relPos_def, Matrix.cons_val_zero, Matrix.cons_val_one]; module
        have hdist : ‖relPos (pStar 0) (pStar 1)‖ = Ds := by
          rw [hrel, norm_smul_unitDir, abs_of_pos hDs]
        have ha01 : cbfConstraintVec (pStar 0) (pStar 1) = -(Ds • unitDir 0) := by
          rw [cbfConstraintVec_def, hrel]
        have ha10 : cbfConstraintVec (pStar 1) (pStar 0) = Ds • unitDir 0 := by
          rw [cbfConstraintVec_swap (pStar 1) (pStar 0), ha01, neg_neg]
        have hdiff0 : pStar 0 - pd 0 = (α * Ds) • unitDir 0 := by simp [pStar]
        have hdiff1 : pStar 1 - pd 1 = -((1 - α) * Ds) • unitDir 0 := by
          simp [pStar, ← hpd]
        have hα0 : 0 < α := hα.1
        have hα1 : 0 < 1 - α := sub_pos.mpr hα.2
        have hne0 : pStar 0 ≠ pd 0 := fun h ↦ unitDir_ne_zero 0
          ((smul_eq_zero.mp (hdiff0.symm.trans (sub_eq_zero.mpr h))).resolve_left (by positivity))
        have hne1 : pStar 1 ≠ pd 1 := fun h ↦ unitDir_ne_zero 0
          ((smul_eq_zero.mp (hdiff1.symm.trans (sub_eq_zero.mpr h))).resolve_left
            (neg_lt_zero.mpr (by positivity)).ne)
        have hstat0 : nominalControl (kp 0) (pd 0) (pStar 0) =
            (1 / 2 : ℝ) • ((2 * kp 0 * α) • cbfConstraintVec (pStar 0) (pStar 1)) := by
          rw [nominalControl_def, hdiff0, ha01]; apply Vec2.ext <;> simp; ring
        have hstat1 : nominalControl (kp 1) (pd 1) (pStar 1) =
            (1 / 2 : ℝ) • ((2 * kp 1 * (1 - α)) • cbfConstraintVec (pStar 1) (pStar 0)) := by
          rw [nominalControl_def, hdiff1, ha10]; apply Vec2.ext <;> simp; ring
        refine ⟨(mem_twoRobot_systemDeadlockSet_iff hγ hDs
            (Fin.forall_fin_two.mpr ⟨hkp0.ne', hkp1.ne'⟩)).mpr ⟨hdist,
            ⟨2 * kp 0 * α, by positivity, hstat0⟩,
            ⟨2 * kp 1 * (1 - α), by positivity, hstat1⟩, hne0, hne1⟩,
          unitDir 0, unitDir_ne_zero 0, Fin.forall_fin_two.mpr
            ⟨⟨α * Ds, hdiff0⟩, ⟨-((1 - α) * Ds), by rwa [← hpd] at hdiff1⟩⟩,
          ⟨0, by simp [hpd]⟩⟩
    · refine ⟨twoRobotDeadlockCandidate Ds pd, fun α₁ α₂ h ↦ ?_, fun α hα ↦ ?_⟩
      · have h0 := congrArg (· 0) h
        simp only [twoRobotDeadlockCandidate_apply_zero] at h0
        have hsub : (α₁ - α₂) • (pd 0 - pd 1) = 0 := by
          have h0' : α₁ • pd 0 + (1 - α₁) • pd 1 - (α₂ • pd 0 + (1 - α₂) • pd 1) = 0 :=
            sub_eq_zero.mpr h0
          rw [← h0']; module
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hpd))
      · obtain ⟨hmem, _, _, _, _, _⟩ :=
          twoRobotDeadlockCandidate_mem_systemDeadlockSet hγ hDs hkp0 hkp1 hpd hα
        refine ⟨hmem, pd 1 - pd 0, sub_ne_zero.mpr (Ne.symm hpd), Fin.forall_fin_two.mpr
          ⟨⟨1 - α, by rw [twoRobotDeadlockCandidate_apply_zero]; module⟩,
            ⟨1 - α - Ds / ‖pd 1 - pd 0‖, by rw [twoRobotDeadlockCandidate_apply_one]; module⟩⟩,
          ⟨1, (one_smul ℝ _).symm⟩⟩
  exact ⟨⟨pFam, hinj, hmem⟩, ⟨pFam (1 / 2), (hmem (1 / 2) ⟨by norm_num, by norm_num⟩).1⟩⟩

/-! ### 1.1 Collinearity, Distance-Sum Identity, Counterexample, and Zero Measure -/

/-- Every two-robot system deadlock state `p ∈ systemDeadlockSet γ Ds kp pd` with positive gains is
collinear with its desired goals: $\boldsymbol{p}_1 - \boldsymbol{p}_{d_1} =
c_0(\boldsymbol{p}_1 - \boldsymbol{p}_2)$ and $\boldsymbol{p}_2 - \boldsymbol{p}_{d_2} =
-c_1(\boldsymbol{p}_1 - \boldsymbol{p}_2)$ with $c_0, c_1 > 0$. -/
theorem twoRobot_deadlock_collinear {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds)
    {kp : Fin 2 → ℝ} (hkp0 : 0 < kp 0) (hkp1 : 0 < kp 1) {pd p : Fin 2 → Vec2}
    (hp : p ∈ systemDeadlockSet γ Ds kp pd) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧
      p 0 - pd 0 = c₀ • (p 0 - p 1) ∧ p 1 - pd 1 = -c₁ • (p 0 - p 1) ∧
      pd 1 - pd 0 = (c₀ + c₁ - 1) • (p 0 - p 1) := by
  obtain ⟨_, ⟨μ₁₂, hμ₁₂, hstat₀⟩, ⟨μ₂₁, hμ₂₁, hstat₁⟩, hne₀, hne₁⟩ :=
    (mem_twoRobot_systemDeadlockSet_iff hγ hDs (Fin.forall_fin_two.mpr ⟨hkp0.ne', hkp1.ne'⟩)).mp hp
  let c₀ : ℝ := μ₁₂ / (2 * kp 0); let c₁ : ℝ := μ₂₁ / (2 * kp 1)
  have heq₀ : p 0 - pd 0 = c₀ • (p 0 - p 1) := by
    rw [nominalControl_def, cbfConstraintVec_def, relPos_def] at hstat₀
    have hsmul := congrArg (fun v : Vec2 ↦ (-(kp 0)⁻¹) • v) hstat₀
    rw [smul_smul, smul_smul, smul_smul, show -(kp 0)⁻¹ * -kp 0 = 1 by field_simp [hkp0.ne'],
      one_smul] at hsmul
    rw [hsmul, smul_neg, ← neg_smul]; congr 1; dsimp only [c₀]; field_simp [hkp0.ne']
  have heq₁ : p 1 - pd 1 = -c₁ • (p 0 - p 1) := by
    rw [nominalControl_def, cbfConstraintVec_eq_sub] at hstat₁
    have hsmul := congrArg (fun v : Vec2 ↦ (-(kp 1)⁻¹) • v) hstat₁
    rw [smul_smul, smul_smul, smul_smul, show -(kp 1)⁻¹ * -kp 1 = 1 by field_simp [hkp1.ne'],
      one_smul] at hsmul
    rw [hsmul]; congr 1; dsimp only [c₁]; field_simp [hkp1.ne']
  refine ⟨c₀, lt_of_le_of_ne (by positivity) fun h0 ↦ hne₀ (sub_eq_zero.mp
    (by rwa [← h0, zero_smul] at heq₀)), c₁, lt_of_le_of_ne (by positivity) fun h0 ↦ hne₁
    (sub_eq_zero.mp (by rwa [← h0, neg_zero, zero_smul] at heq₁)), heq₀, heq₁, ?_⟩
  rw [show pd 1 - pd 0 = (p 0 - pd 0) - (p 1 - pd 1) - (p 0 - p 1) by abel, heq₀, heq₁]; module

/-- When $D_s \le \|\boldsymbol{p}_{d_2} - \boldsymbol{p}_{d_1}\|$, every two-robot deadlock
configuration `p ∈ systemDeadlockSet γ Ds kp pd` satisfies $\boldsymbol{p}_2 - \boldsymbol{p}_1 =
-\frac{D_s}{\|\boldsymbol{p}_{d_2} - \boldsymbol{p}_{d_1}\|}(\boldsymbol{p}_{d_2} -
\boldsymbol{p}_{d_1})$ and $\|\boldsymbol{p}_1 - \boldsymbol{p}_{d_1}\| +
\|\boldsymbol{p}_2 - \boldsymbol{p}_{d_2}\| = D_s + \|\boldsymbol{p}_{d_2} -
\boldsymbol{p}_{d_1}\|$. -/
theorem twoRobot_deadlock_collinear_and_dist_eq {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds)
    {kp : Fin 2 → ℝ} (hkp0 : 0 < kp 0) (hkp1 : 0 < kp 1) {pd p : Fin 2 → Vec2}
    (hDG : Ds ≤ ‖pd 1 - pd 0‖) (hp : p ∈ systemDeadlockSet γ Ds kp pd) :
    p 1 - p 0 = -(Ds / ‖pd 1 - pd 0‖) • (pd 1 - pd 0) ∧
      ‖p 0 - pd 0‖ + ‖p 1 - pd 1‖ = Ds + ‖pd 1 - pd 0‖ := by
  obtain ⟨_, _, hdist_rel, _, _, _⟩ :=
    twoRobot_safety_margin_apart hγ hDs (Fin.forall_fin_two.mpr ⟨hkp0.ne', hkp1.ne'⟩) hp
  have hdist : ‖p 0 - p 1‖ = Ds := by rwa [relPos_def] at hdist_rel
  obtain ⟨c₀, hc₀, c₁, hc₁, heq₀, heq₁, hgoal⟩ := twoRobot_deadlock_collinear hγ hDs hkp0 hkp1 hp
  have habs_ge_one : 1 ≤ |c₀ + c₁ - 1| := by
    have hmul : 1 * Ds ≤ |c₀ + c₁ - 1| * Ds := by
      rw [one_mul]; rwa [hgoal, norm_smul, Real.norm_eq_abs, hdist] at hDG
    exact le_of_mul_le_mul_right hmul hDs
  have hc_pos : 0 < c₀ + c₁ - 1 := by rcases le_abs.mp habs_ge_one with h | h <;> linarith
  have hgoal_norm' : ‖pd 1 - pd 0‖ = (c₀ + c₁ - 1) * Ds := by
    rw [hgoal, norm_smul, Real.norm_eq_abs, hdist, abs_of_pos hc_pos]
  refine ⟨?_, ?_⟩
  · rw [hgoal_norm', hgoal, smul_smul,
      show -(Ds / ((c₀ + c₁ - 1) * Ds)) * (c₀ + c₁ - 1) = -1 by field_simp [hDs.ne', hc_pos.ne']]
    module
  · rw [heq₀, heq₁, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc₀,
      abs_neg, abs_of_pos hc₁, hdist, hgoal_norm']; ring

/-- Unconditional distance identity in two-robot system deadlock: for any $\gamma, D_s > 0$,
positive gains, and any `p ∈ systemDeadlockSet γ Ds kp pd`, the distance sum satisfies
$|\|\boldsymbol{p}_1 - \boldsymbol{p}_{d_1}\| + \|\boldsymbol{p}_2 - \boldsymbol{p}_{d_2}\|
- D_s| = \|\boldsymbol{p}_{d_2} - \boldsymbol{p}_{d_1}\|$, equaling $D_s +
\|\boldsymbol{p}_{d_2} - \boldsymbol{p}_{d_1}\|$ when $\langle\boldsymbol{p}_1 -
\boldsymbol{p}_2, \boldsymbol{p}_{d_2} - \boldsymbol{p}_{d_1}\rangle \ge 0$ (automatic whenever
$D_s \le \|\boldsymbol{p}_{d_2} - \boldsymbol{p}_{d_1}\|$) and $D_s - \|\boldsymbol{p}_{d_2} -
\boldsymbol{p}_{d_1}\|$ when $\langle\boldsymbol{p}_1 - \boldsymbol{p}_2, \boldsymbol{p}_{d_2} -
\boldsymbol{p}_{d_1}\rangle \le 0$. -/
theorem twoRobot_deadlock_dist_abs_sub_eq {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds)
    {kp : Fin 2 → ℝ} (hkp0 : 0 < kp 0) (hkp1 : 0 < kp 1) {pd p : Fin 2 → Vec2}
    (hp : p ∈ systemDeadlockSet γ Ds kp pd) :
    |‖p 0 - pd 0‖ + ‖p 1 - pd 1‖ - Ds| = ‖pd 1 - pd 0‖ ∧
      (0 ≤ ⟪p 0 - p 1, pd 1 - pd 0⟫ → ‖p 0 - pd 0‖ + ‖p 1 - pd 1‖ = Ds + ‖pd 1 - pd 0‖) ∧
      (⟪p 0 - p 1, pd 1 - pd 0⟫ ≤ 0 → ‖p 0 - pd 0‖ + ‖p 1 - pd 1‖ = Ds - ‖pd 1 - pd 0‖) := by
  obtain ⟨_, _, hdist_rel, _, _, _⟩ :=
    twoRobot_safety_margin_apart hγ hDs (Fin.forall_fin_two.mpr ⟨hkp0.ne', hkp1.ne'⟩) hp
  have hdist : ‖p 0 - p 1‖ = Ds := by rwa [relPos_def] at hdist_rel
  obtain ⟨c₀, hc₀, c₁, hc₁, heq₀, heq₁, hgoal⟩ := twoRobot_deadlock_collinear hγ hDs hkp0 hkp1 hp
  have hsum : ‖p 0 - pd 0‖ + ‖p 1 - pd 1‖ = (c₀ + c₁) * Ds := by
    rw [heq₀, heq₁, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc₀,
      abs_neg, abs_of_pos hc₁, hdist]; ring
  have hDG : ‖pd 1 - pd 0‖ = |c₀ + c₁ - 1| * Ds := by
    rw [hgoal, norm_smul, Real.norm_eq_abs, hdist]
  have hinner : ⟪p 0 - p 1, pd 1 - pd 0⟫ = (c₀ + c₁ - 1) * Ds ^ 2 := by
    rw [hgoal, inner_smul_right, real_inner_self_eq_norm_sq, hdist]
  have hDs2 : 0 < Ds ^ 2 := sq_pos_of_pos hDs
  refine ⟨?_, fun hge ↦ ?_, fun hle ↦ ?_⟩
  · rw [hsum, hDG, show (c₀ + c₁) * Ds - Ds = (c₀ + c₁ - 1) * Ds by ring, abs_mul, abs_of_pos hDs]
  · have hc_nn : 0 ≤ c₀ + c₁ - 1 := nonneg_of_mul_nonneg_left (hinner ▸ hge) hDs2
    rw [hDG, abs_of_nonneg hc_nn] at *; linarith
  · have hc_np : c₀ + c₁ - 1 ≤ 0 := nonpos_of_mul_nonpos_left (hinner ▸ hle) hDs2
    rw [hDG, abs_of_nonpos hc_np] at *; linarith

/-- Counterexample showing that the two-robot deadlock distance-sum equality
$\|\boldsymbol{p}_1 - \boldsymbol{p}_{d_1}\| + \|\boldsymbol{p}_2 - \boldsymbol{p}_{d_2}\| =
D_s + D_G$ fails when $0 < D_G < D_s$: at $\gamma = 1$, $D_s = 2$, $k_p = (1, 1)$,
$\boldsymbol{p}_{d_1} = (0, 0)$, $\boldsymbol{p}_{d_2} = (1/2, 0)$ ($D_G = 1/2$),
$\boldsymbol{p}_1 = (-1/2, 0)$, and $\boldsymbol{p}_2 = (3/2, 0)$, the system lies in
`systemDeadlockSet γ Ds kp pd` while the distance sum equals $3/2 = D_s - D_G \ne 5/2 =
D_s + D_G$. -/
theorem twoRobot_deadlock_dist_sum_erratum_counterexample :
    let γ : ℝ := 1
    let Ds : ℝ := 2
    let kp : Fin 2 → ℝ := ![1, 1]
    let pd : Fin 2 → Vec2 := ![vec2 0 0, vec2 (1 / 2) 0]
    let p : Fin 2 → Vec2 := ![vec2 (-1 / 2) 0, vec2 (3 / 2) 0]
    0 < γ ∧ 0 < Ds ∧ (∀ i : Fin 2, 0 < kp i) ∧
      0 < ‖pd 1 - pd 0‖ ∧ ‖pd 1 - pd 0‖ < Ds ∧
      p ∈ systemDeadlockSet γ Ds kp pd ∧
      ‖p 0 - pd 0‖ + ‖p 1 - pd 1‖ = Ds - ‖pd 1 - pd 0‖ ∧
      ‖p 0 - pd 0‖ + ‖p 1 - pd 1‖ ≠ Ds + ‖pd 1 - pd 0‖ := by
  let γ : ℝ := 1
  let Ds : ℝ := 2
  let kp : Fin 2 → ℝ := ![1, 1]
  let pd : Fin 2 → Vec2 := ![vec2 0 0, vec2 (1 / 2) 0]
  let p : Fin 2 → Vec2 := ![vec2 (-1 / 2) 0, vec2 (3 / 2) 0]
  change 0 < γ ∧ 0 < Ds ∧ (∀ i : Fin 2, 0 < kp i) ∧
    0 < ‖pd 1 - pd 0‖ ∧ ‖pd 1 - pd 0‖ < Ds ∧
    p ∈ systemDeadlockSet γ Ds kp pd ∧
    ‖p 0 - pd 0‖ + ‖p 1 - pd 1‖ = Ds - ‖pd 1 - pd 0‖ ∧
    ‖p 0 - pd 0‖ + ‖p 1 - pd 1‖ ≠ Ds + ‖pd 1 - pd 0‖
  have hkp_ne : ∀ i : Fin 2, kp i ≠ 0 := by intro i; fin_cases i <;> simp [kp]
  have hdist_p : ‖relPos (p 0) (p 1)‖ = 2 := by
    have hrel : relPos (p 0) (p 1) = (-2 : ℝ) • unitDir 0 := by
      apply Vec2.ext <;> simp [p, relPos_def]; norm_num
    rw [hrel, norm_smul_unitDir]; norm_num
  have hdist_pd : ‖pd 1 - pd 0‖ = 1 / 2 := by
    have hrel : pd 1 - pd 0 = (1 / 2 : ℝ) • unitDir 0 := by apply Vec2.ext <;> simp [pd]
    rw [hrel, norm_smul_unitDir]; norm_num
  have hstat0 : nominalControl (kp 0) (pd 0) (p 0) =
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • cbfConstraintVec (p 0) (p 1)) := by
    apply Vec2.ext <;> simp [kp, pd, p, nominalControl_def, cbfConstraintVec_eq_sub]; norm_num
  have hstat1 : nominalControl (kp 1) (pd 1) (p 1) =
      (1 / 2 : ℝ) • ((1 : ℝ) • cbfConstraintVec (p 1) (p 0)) := by
    apply Vec2.ext <;> simp [kp, pd, p, nominalControl_def, cbfConstraintVec_eq_sub]; norm_num
  have hne0 : p 0 ≠ pd 0 := fun h ↦ by have h0 := congrArg (· 0) h; simp [p, pd] at h0
  have hne1 : p 1 ≠ pd 1 := fun h ↦ by
    have h0 := congrArg (· 0) h; simp [p, pd] at h0; norm_num at h0
  have hmem : p ∈ systemDeadlockSet γ Ds kp pd :=
    (mem_twoRobot_systemDeadlockSet_iff zero_lt_one (by norm_num) hkp_ne).mpr
      ⟨hdist_p, ⟨1 / 2, by norm_num, hstat0⟩, ⟨1, zero_le_one, hstat1⟩, hne0, hne1⟩
  have hnorm0 : ‖p 0 - pd 0‖ = 1 / 2 := by
    have hrel : p 0 - pd 0 = (-1 / 2 : ℝ) • unitDir 0 := by apply Vec2.ext <;> simp [p, pd]
    rw [hrel, norm_smul_unitDir]; norm_num
  have hnorm1 : ‖p 1 - pd 1‖ = 1 := by
    have hrel : p 1 - pd 1 = (1 : ℝ) • unitDir 0 := by apply Vec2.ext <;> simp [p, pd]; norm_num
    rw [hrel, norm_smul_unitDir]; norm_num
  refine ⟨zero_lt_one, by norm_num, fun i ↦ by fin_cases i <;> simp [kp],
    hdist_pd ▸ by norm_num, hdist_pd ▸ by norm_num, hmem, ?_, ?_⟩ <;> linarith

private theorem exists_nonneg_half_smul_iff {Ds : ℝ} (hDs : 0 < Ds) {u v : Vec2}
    (hv : ‖v‖ = Ds) :
    (∃ μ : ℝ, 0 ≤ μ ∧ u = (1 / 2 : ℝ) • (μ • v)) ↔ u = (⟪v, u⟫ / Ds ^ 2) • v ∧ 0 ≤ ⟪v, u⟫ := by
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    have hinner : ⟪v, (1 / 2 : ℝ) • (μ • v)⟫ = (1 / 2) * μ * Ds ^ 2 := by
      rw [inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hv]; ring
    refine ⟨?_, by rw [hinner]; positivity⟩; rw [hinner, smul_smul]; congr 1; field_simp [hDs.ne']
  · rintro ⟨hu, hnn⟩; refine ⟨2 * ⟪v, u⟫ / Ds ^ 2, by positivity, ?_⟩
    rw [smul_smul]; conv_lhs => rw [hu]
    congr 1; field_simp [hDs.ne']

/-- Borel measurability of the two-robot system deadlock set
`systemDeadlockSet γ Ds kp pd ⊆ (Fin 2 → Vec2)`. -/
theorem measurableSet_twoRobot_systemDeadlockSet {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds)
    {kp : Fin 2 → ℝ} (hkp0 : 0 < kp 0) (hkp1 : 0 < kp 1) (pd : Fin 2 → Vec2) :
    MeasurableSet (systemDeadlockSet γ Ds kp pd) := by
  let S₁ : Set (Fin 2 → Vec2) := {p | ‖p 0 - p 1‖ = Ds}
  let S₂ : Set (Fin 2 → Vec2) := {p | p 0 ≠ pd 0}; let S₃ : Set (Fin 2 → Vec2) := {p | p 1 ≠ pd 1}
  let S₄ : Set (Fin 2 → Vec2) :=
    {p | -kp 0 • (p 0 - pd 0) = (⟪p 1 - p 0, -kp 0 • (p 0 - pd 0)⟫ / Ds ^ 2) • (p 1 - p 0)}
  let S₅ : Set (Fin 2 → Vec2) := {p | 0 ≤ ⟪p 1 - p 0, -kp 0 • (p 0 - pd 0)⟫}
  let S₆ : Set (Fin 2 → Vec2) :=
    {p | -kp 1 • (p 1 - pd 1) = (⟪p 0 - p 1, -kp 1 • (p 1 - pd 1)⟫ / Ds ^ 2) • (p 0 - p 1)}
  let S₇ : Set (Fin 2 → Vec2) := {p | 0 ≤ ⟪p 0 - p 1, -kp 1 • (p 1 - pd 1)⟫}
  have heq_set : systemDeadlockSet γ Ds kp pd = S₁ ∩ S₂ ∩ S₃ ∩ S₄ ∩ S₅ ∩ S₆ ∩ S₇ := by
    ext p; rw [mem_twoRobot_systemDeadlockSet_iff hγ hDs
      (Fin.forall_fin_two.mpr ⟨hkp0.ne', hkp1.ne'⟩)]
    simp only [Set.mem_inter_iff, Set.mem_ofPred, S₁, S₂, S₃, S₄, S₅, S₆, S₇,
      relPos_def, nominalControl_def, cbfConstraintVec_eq_sub]
    refine ⟨fun ⟨hd, h0, h1, hn0, hn1⟩ ↦ ?_, fun ⟨⟨⟨⟨⟨⟨hd, hn0⟩, hn1⟩, e0⟩, n0⟩, e1⟩, n1⟩ ↦ ?_⟩
    · obtain ⟨e0, n0⟩ := (exists_nonneg_half_smul_iff hDs (by rwa [norm_sub_rev])).mp h0
      obtain ⟨e1, n1⟩ := (exists_nonneg_half_smul_iff hDs hd).mp h1
      exact ⟨⟨⟨⟨⟨⟨hd, hn0⟩, hn1⟩, e0⟩, n0⟩, e1⟩, n1⟩
    · exact ⟨hd, (exists_nonneg_half_smul_iff hDs (by rwa [norm_sub_rev])).mpr ⟨e0, n0⟩,
        (exists_nonneg_half_smul_iff hDs hd).mpr ⟨e1, n1⟩, hn0, hn1⟩
  rw [heq_set]
  exact ((((((isClosed_eq (by fun_prop) continuous_const).measurableSet.inter
    (isOpen_ne.preimage (continuous_apply 0)).measurableSet).inter
    (isOpen_ne.preimage (continuous_apply 1)).measurableSet).inter
    (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet).inter
    (isClosed_le continuous_const (by fun_prop)).measurableSet).inter
    (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet).inter
    (isClosed_le continuous_const (by fun_prop)).measurableSet

/-- The two-robot system deadlock set `systemDeadlockSet γ Ds kp pd` is Borel measurable and has
Lebesgue measure zero in $(\mathbb{R}^2)^2$. -/
theorem twoRobot_systemDeadlockSet_volume_zero {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds)
    {kp : Fin 2 → ℝ} (hkp0 : 0 < kp 0) (hkp1 : 0 < kp 1) (pd : Fin 2 → Vec2) :
    MeasurableSet (systemDeadlockSet γ Ds kp pd) ∧
      MeasureTheory.volume (systemDeadlockSet γ Ds kp pd) = 0 := by
  refine ⟨measurableSet_twoRobot_systemDeadlockSet hγ hDs hkp0 hkp1 pd, ?_⟩
  let S : Set (Fin 2 → Vec2) := {p | ‖p 0 - p 1‖ = Ds}
  let T : Set (Vec2 × Vec2) := {q | ‖q.1 - q.2‖ = Ds}
  have hsub : systemDeadlockSet γ Ds kp pd ⊆ S := fun p hp ↦ by
    obtain ⟨_, _, hdist, _, _, _⟩ :=
      twoRobot_safety_margin_apart hγ hDs (Fin.forall_fin_two.mpr ⟨hkp0.ne', hkp1.ne'⟩) hp
    rwa [relPos_def] at hdist
  have hT_meas : MeasurableSet T := (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have hT_vol : MeasureTheory.volume T = 0 := by
    change ((MeasureTheory.volume : Measure Vec2).prod MeasureTheory.volume) T = 0
    rw [MeasureTheory.Measure.prod_apply hT_meas]
    have : Nontrivial Vec2 := ⟨⟨unitDir 0, 0, unitDir_ne_zero 0⟩⟩
    have hslice : ∀ x : Vec2, MeasureTheory.volume (Prod.mk x ⁻¹' T) = 0 := fun x ↦ by
      rw [show Prod.mk x ⁻¹' T = Metric.sphere x Ds by ext y; simp [norm_sub_rev, T]]
      exact MeasureTheory.Measure.addHaar_sphere MeasureTheory.volume x Ds
    simp [hslice]
  have hS_vol : MeasureTheory.volume S = 0 := by
    change MeasureTheory.volume (MeasurableEquiv.finTwoArrow ⁻¹' T) = 0
    rw [(MeasureTheory.volume_preserving_finTwoArrow Vec2).measure_preimage
      hT_meas.nullMeasurableSet, hT_vol]
  exact MeasureTheory.measure_mono_null hsub hS_vol

end TwoRobotAnalysis

/-! ## 2. Section 5.4: Characteristics of Three-Robot Deadlock (`\label{three_robot_analysis}`)

This section formalizes Theorem 6 (`\label{touching3}`) and Theorem 7 (`\label{nonempty3}`). -/

section ThreeRobotAnalysis

/-- In three-robot system deadlock, every geometric configuration falls into either:
- **Category A**: all $3$ pairwise constraints are active (`edgeFinset.card = 3`) and all three
  robots are pairwise at distance $D_s$; or
- **Category B**: exactly $2$ pairwise constraints are active (`edgeFinset.card = 2`) and there is
  a unique hub robot $i$ at distance $D_s$ from both remaining robots while the remaining pair is
  strictly separated by $> D_s$. -/
theorem threeRobot_safety_margin_apart {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds)
    {kp : Fin 3 → ℝ} {pd p : Fin 3 → Vec2} (hkp : ∀ i : Fin 3, kp i ≠ 0)
    (hp : p ∈ systemDeadlockSet γ Ds kp pd) :
    ((deadlockActiveGraph γ Ds p).edgeFinset.card = 3 ∧
        ∀ i j : Fin 3, i ≠ j → ‖relPos (p i) (p j)‖ = Ds) ∨
      ((deadlockActiveGraph γ Ds p).edgeFinset.card = 2 ∧
        ∃! i : Fin 3,
          (∀ j : Fin 3, j ≠ i → ‖relPos (p i) (p j)‖ = Ds) ∧
            (∀ j k : Fin 3, j ≠ i → k ≠ i → j ≠ k → Ds < ‖relPos (p j) (p k)‖)) := by
  classical
  let G := deadlockActiveGraph γ Ds p
  have hadm := mem_admissibleDeadlockGraphs_iff.mp
    (deadlockActiveGraph_mem_admissibleDeadlockGraphs hγ hDs.le hkp hp)
  have hdist_ge : ∀ i j : Fin 3, i ≠ j → Ds ≤ ‖relPos (p i) (p j)‖ := fun i j hij ↦
    (isRobotInDeadlockKKT_def _ _ _ _ _ _ |>.mp
      ((mem_systemDeadlockSet_iff γ Ds kp pd p).mp hp i)).1 j hij.symm
  have hdeg_pos : ∀ i : Fin 3, 1 ≤ G.degree i := fun i ↦
    let ⟨j, hj⟩ := hadm i; Finset.card_pos.mpr ⟨j, (G.mem_neighborFinset i j).mpr hj⟩
  have hdeg_le : ∀ i : Fin 3, G.degree i ≤ 2 := fun i ↦ by
    have hlt := G.degree_lt_card_verts i; rw [Fintype.card_fin] at hlt; omega
  have hsum_deg : ∑ i : Fin 3, G.degree i = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hsum_ge : 3 ≤ ∑ i : Fin 3, G.degree i :=
    (by simp : 3 = ∑ _ : Fin 3, 1).trans_le (Finset.sum_le_sum fun i _ ↦ hdeg_pos i)
  have htop_card : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
  have hedge_le : G.edgeFinset.card ≤ 3 :=
    (Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)).trans_eq htop_card
  rcases (by omega : G.edgeFinset.card = 3 ∨ G.edgeFinset.card = 2) with hcard3 | hcard2
  · left; refine ⟨hcard3, fun i j hij ↦ ?_⟩
    have hG_top : G = ⊤ := SimpleGraph.edgeFinset_inj.mp
      (Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono le_top) (by omega))
    exact ((deadlockActiveGraph_adj_iff_norm_relPos_eq hγ hDs.le).mp
      (show G.Adj i j by rw [hG_top]; exact hij)).2
  · right; refine ⟨hcard2, ?_⟩; rw [hcard2, Fin.sum_univ_three] at hsum_deg
    have hd0 := hdeg_pos 0; have hd0' := hdeg_le 0; have hd1 := hdeg_pos 1
    have hd1' := hdeg_le 1; have hd2 := hdeg_pos 2; have hd2' := hdeg_le 2
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> decide
    have hex_deg2 : ∃! i : Fin 3, G.degree i = 2 := by
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, G.degree i = 2 := by
        by_contra hall; push Not at hall; have := hall 0; have := hall 1; have := hall 2; omega
      refine ⟨i, hi, fun j hj ↦ ?_⟩
      rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
        first | rfl | omega
    obtain ⟨i₀, hi₀_deg, hi₀_uniq⟩ := hex_deg2
    have hhub_iff : ∀ i : Fin 3, G.degree i = 2 ↔
        (∀ j : Fin 3, j ≠ i → ‖relPos (p i) (p j)‖ = Ds) ∧
          (∀ j k : Fin 3, j ≠ i → k ≠ i → j ≠ k → Ds < ‖relPos (p j) (p k)‖) := fun i ↦ by
      have herase_card : (univ.erase i).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      constructor
      · intro hdeg2
        have hnei_eq : G.neighborFinset i = univ.erase i := Finset.eq_of_subset_of_card_le
          (fun j hj ↦ Finset.mem_erase.mpr
            ⟨((G.mem_neighborFinset i j).mp hj).ne', Finset.mem_univ _⟩)
          (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2, herase_card])
        have hall_adj : ∀ j : Fin 3, j ≠ i → G.Adj i j := fun j hj ↦
          (G.mem_neighborFinset i j).mp (hnei_eq ▸ Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
        refine ⟨fun j hj ↦
          ((deadlockActiveGraph_adj_iff_norm_relPos_eq hγ hDs.le).mp (hall_adj j hj)).2,
          fun j k hji hki hjk ↦ lt_of_le_of_ne (hdist_ge j k hjk) fun heq ↦ ?_⟩
        have hpair_sub : ({i, k} : Finset (Fin 3)) ⊆ G.neighborFinset j := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with hxi | hx'
          · rw [hxi]; exact (G.mem_neighborFinset j i).mpr (hall_adj j hji).symm
          · rw [Finset.mem_singleton.mp hx']; exact (G.mem_neighborFinset j k).mpr
              ((deadlockActiveGraph_adj_iff_norm_relPos_eq hγ hDs.le).mpr ⟨hjk, heq.symm⟩)
        have hj_deg2 : G.degree j = 2 := by
          have := hdeg_le j; have := (Finset.card_le_card hpair_sub).trans_eq
            (SimpleGraph.card_neighborFinset_eq_degree G j); rw [Finset.card_pair hki.symm] at this
          omega
        exact hji ((hi₀_uniq j hj_deg2).trans (hi₀_uniq i hdeg2).symm)
      · rintro ⟨hall_eq, _⟩
        have herase_sub : univ.erase i ⊆ G.neighborFinset i := fun j hj ↦
          let hji := (Finset.mem_erase.mp hj).1
          (G.mem_neighborFinset i j).mpr
            ((deadlockActiveGraph_adj_iff_norm_relPos_eq hγ hDs.le).mpr ⟨hji.symm, hall_eq j hji⟩)
        have := hdeg_le i; have := (Finset.card_le_card herase_sub).trans_eq
          (SimpleGraph.card_neighborFinset_eq_degree G i); rw [herase_card] at this; omega
    exact ⟨i₀, (hhub_iff i₀).mp hi₀_deg, fun i hi ↦ hi₀_uniq i ((hhub_iff i).mpr hi)⟩

/-- Symmetric three-robot desired goal configuration
$\boldsymbol{p}_{d_i} = R\hat{\boldsymbol{e}}_{2\pi i / 3}$ for $i \in \mathrm{Fin}\,3$. -/
noncomputable def threeRobotSymmetricGoals (R : ℝ) : Fin 3 → Vec2 :=
  fun i : Fin 3 ↦ R • unitDir (2 * π * ((i : ℕ) : ℝ) / 3)

theorem threeRobotSymmetricGoals_def (R : ℝ) :
    threeRobotSymmetricGoals R =
      fun i : Fin 3 ↦ R • unitDir (2 * π * ((i : ℕ) : ℝ) / 3) := by rfl

@[simp] theorem threeRobotSymmetricGoals_apply (R : ℝ) (i : Fin 3) :
    threeRobotSymmetricGoals R i = R • unitDir (2 * π * ((i : ℕ) : ℝ) / 3) := by rfl

/-- Category A equilateral three-robot deadlock candidate:
$\boldsymbol{p}^*_i = \frac{D_s}{\sqrt{3}}\hat{\boldsymbol{e}}_{2\pi i / 3 + \pi}$ for
$i \in \mathrm{Fin}\,3$. -/
noncomputable def threeRobotCategoryACandidate (Ds : ℝ) : Fin 3 → Vec2 :=
  fun i : Fin 3 ↦ (Ds / Real.sqrt 3) • unitDir (2 * π * ((i : ℕ) : ℝ) / 3 + π)

theorem threeRobotCategoryACandidate_def (Ds : ℝ) :
    threeRobotCategoryACandidate Ds =
      fun i : Fin 3 ↦ (Ds / Real.sqrt 3) • unitDir (2 * π * ((i : ℕ) : ℝ) / 3 + π) := by rfl

@[simp] theorem threeRobotCategoryACandidate_apply (Ds : ℝ) (i : Fin 3) :
    threeRobotCategoryACandidate Ds i =
      (Ds / Real.sqrt 3) • unitDir (2 * π * ((i : ℕ) : ℝ) / 3 + π) := by rfl

/-- Category B non-equilateral three-robot deadlock candidate with robot `1` (1-indexed robot `2`)
at the origin having both constraints active:
$\boldsymbol{p}^*_0 = D_s\hat{\boldsymbol{e}}_\pi$, $\boldsymbol{p}^*_1 = \boldsymbol{0}$, and
$\boldsymbol{p}^*_2 = D_s\hat{\boldsymbol{e}}_{\pi/3}$. -/
noncomputable def threeRobotCategoryBCandidate (Ds : ℝ) : Fin 3 → Vec2 :=
  ![Ds • unitDir π, 0, Ds • unitDir (π / 3)]

theorem threeRobotCategoryBCandidate_def (Ds : ℝ) :
    threeRobotCategoryBCandidate Ds = ![Ds • unitDir π, 0, Ds • unitDir (π / 3)] := by rfl

@[simp] theorem threeRobotCategoryBCandidate_apply_zero (Ds : ℝ) :
    threeRobotCategoryBCandidate Ds 0 = Ds • unitDir π := by rfl

@[simp] theorem threeRobotCategoryBCandidate_apply_one (Ds : ℝ) :
    threeRobotCategoryBCandidate Ds 1 = 0 := by rfl

@[simp] theorem threeRobotCategoryBCandidate_apply_two (Ds : ℝ) :
    threeRobotCategoryBCandidate Ds 2 = Ds • unitDir (π / 3) := by rfl

/-- For all $\gamma, k_p, D_s, R > 0$, `threeRobotCategoryACandidate Ds` belongs to
`systemDeadlockSet γ Ds (fun _ ↦ kp) (threeRobotSymmetricGoals R)` with all $3$ pairwise distances
equal to $D_s$ and `(deadlockActiveGraph γ Ds pA).edgeFinset.card = 3`. -/
theorem threeRobotCategoryACandidate_mem_systemDeadlockSet {γ kp Ds R : ℝ} (hγ : 0 < γ)
    (hkp : 0 < kp) (hDs : 0 < Ds) (hR : 0 < R) :
    let pd := threeRobotSymmetricGoals R
    let pA := threeRobotCategoryACandidate Ds
    pA ∈ systemDeadlockSet γ Ds (fun _ ↦ kp) pd ∧
      (∀ i j : Fin 3, i ≠ j → ‖relPos (pA i) (pA j)‖ = Ds) ∧
      (deadlockActiveGraph γ Ds pA).edgeFinset.card = 3 := by
  dsimp only; let pd := threeRobotSymmetricGoals R; let pA := threeRobotCategoryACandidate Ds
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hdist_eq : ∀ i j : Fin 3, i ≠ j → ‖relPos (pA i) (pA j)‖ = Ds := fun i j hij ↦ by
    obtain ⟨_, hsin_eq⟩ := regularPolygon_sin_cmp (N := 3) (by omega) hij
    have hcycle : (SimpleGraph.cycleGraph 3).Adj i j := by
      fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | decide
    have hsin_val : |Real.sin (π * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / (3 : ℕ))| =
        Real.sqrt 3 / 2 := (hsin_eq.mpr hcycle).trans (by simp [Real.sin_pi_div_three])
    dsimp only [pA]
    rw [relPos_def, threeRobotCategoryACandidate_apply, threeRobotCategoryACandidate_apply,
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hDs hsqrt3_pos),
      norm_unitDir_sub,
      show ((2 * π * ((i : ℕ) : ℝ) / 3 + π) - (2 * π * ((j : ℕ) : ℝ) / 3 + π)) / 2 =
        π * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / (3 : ℕ) by push_cast; ring, hsin_val]
    field_simp [hsqrt3_pos.ne']
  have hsum_pA : ∑ j : Fin 3, pA j = 0 := by
    rw [Fin.sum_univ_three]
    simp only [pA, threeRobotCategoryACandidate_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [← smul_add, ← smul_add, show 2 * π * 0 / 3 + π = π by ring,
      show 2 * π * 1 / 3 + π = π + 2 * π / 3 by ring,
      show 2 * π * 2 / 3 + π = π + 4 * π / 3 by ring,
      unitDir_add_two_pi_div_three_add_four_pi_div_three, smul_zero]
  let μVal : ℝ := 2 * kp * (R + Ds / Real.sqrt 3) / (Real.sqrt 3 * Ds)
  have hμ_pos : 0 < μVal := by positivity
  have hmem : pA ∈ systemDeadlockSet γ Ds (fun _ ↦ kp) pd := by
    rw [mem_systemDeadlockSet_iff]; intro i; rw [isRobotInDeadlockKKT_iff_exists_isCBFKKT hγ hDs.le]
    let θi : ℝ := 2 * π * ((i : ℕ) : ℝ) / 3
    have hpA_i : pA i = -(Ds / Real.sqrt 3) • unitDir θi := by
      simp only [pA, threeRobotCategoryACandidate_apply, θi, unitDir_add_pi, smul_neg, neg_smul]
    have hpd_i : pd i = R • unitDir θi := rfl
    have hsum_vec : ∑ j ∈ univ.erase i, cbfConstraintVec (pA i) (pA j) =
        (Real.sqrt 3 * Ds) • unitDir θi := by
      have herase_sum : ∑ j ∈ univ.erase i, pA j = -pA i :=
        eq_neg_of_add_eq_zero_right (hsum_pA ▸ Finset.add_sum_erase univ pA (Finset.mem_univ i))
      have hcard_erase : (univ.erase i).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      have hsub_sum : ∑ j ∈ univ.erase i, cbfConstraintVec (pA i) (pA j) = (-3 : ℝ) • pA i := by
        simp only [cbfConstraintVec_eq_sub, Finset.sum_sub_distrib, herase_sum, Finset.sum_const,
          hcard_erase]; apply Vec2.ext <;> simp <;> ring
      rw [hsub_sum, hpA_i, smul_smul]; congr 1
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      field_simp [hsqrt3_pos.ne']; linarith
    refine ⟨⟨fun _ ↦ μVal, ?_,
      (isCBFQPFeasible_zero_iff hγ hDs.le).mpr fun j hj ↦ (hdist_eq i j hj.symm).ge,
      fun _ _ ↦ hμ_pos.le, fun j hj ↦ by rw [feasibilityFlag_zero_control,
        (cbfConstraintBound_eq_zero_iff hγ hDs.le).mpr (hdist_eq i j hj.symm),
        neg_zero, mul_zero]⟩, fun heq ↦ ?_⟩
    · rw [← Finset.smul_sum, hsum_vec, nominalControl_def, hpA_i, hpd_i,
        show -(Ds / Real.sqrt 3) • unitDir θi - R • unitDir θi =
          -(R + Ds / Real.sqrt 3) • unitDir θi by module,
        smul_smul, smul_smul, smul_smul, eq_comm, sub_eq_zero]
      congr 1; dsimp only [μVal]; field_simp [hDs.ne', hsqrt3_pos.ne']
    · have h0 : -(R + Ds / Real.sqrt 3) • unitDir θi = 0 :=
        (by module : -(R + Ds / Real.sqrt 3) • unitDir θi =
          -(Ds / Real.sqrt 3) • unitDir θi - R • unitDir θi).trans
          (hpA_i ▸ hpd_i ▸ sub_eq_zero.mpr heq)
      exact unitDir_ne_zero θi
        ((smul_eq_zero.mp h0).resolve_left (neg_lt_zero.mpr (by positivity)).ne)
  have hcard3 : (deadlockActiveGraph γ Ds pA).edgeFinset.card = 3 := by
    classical
    have heq_edges : (deadlockActiveGraph γ Ds pA).edgeFinset =
        (⊤ : SimpleGraph (Fin 3)).edgeFinset := by
      ext e; induction e using Sym2.ind with | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, deadlockActiveGraph_adj_iff_norm_relPos_eq hγ hDs.le,
          SimpleGraph.top_adj]
        exact ⟨fun h ↦ h.1, fun hab ↦ ⟨hab, hdist_eq a b hab⟩⟩
    rw [heq_edges, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
  exact ⟨hmem, hdist_eq, hcard3⟩

/-- For all $\gamma, k_p, D_s, R > 0$, `threeRobotCategoryBCandidate Ds` belongs to
`systemDeadlockSet γ Ds (fun _ ↦ kp) (threeRobotSymmetricGoals R)` with robot `1` having both
constraints `{0, 2}` active, `‖relPos (pB 0) (pB 2)‖ = Real.sqrt 3 * Ds > Ds`, and
`(deadlockActiveGraph γ Ds pB).edgeFinset.card = 2`. -/
theorem threeRobotCategoryBCandidate_mem_systemDeadlockSet {γ kp Ds R : ℝ} (hγ : 0 < γ)
    (hkp : 0 < kp) (hDs : 0 < Ds) (hR : 0 < R) :
    let pd := threeRobotSymmetricGoals R
    let pB := threeRobotCategoryBCandidate Ds
    pB ∈ systemDeadlockSet γ Ds (fun _ ↦ kp) pd ∧
      activeConstraintSet γ Ds pB 1 0 = {0, 2} ∧ ‖relPos (pB 0) (pB 2)‖ = Real.sqrt 3 * Ds ∧
      Ds < ‖relPos (pB 0) (pB 2)‖ ∧ (deadlockActiveGraph γ Ds pB).edgeFinset.card = 2 := by
  dsimp only; let pd := threeRobotSymmetricGoals R; let pB := threeRobotCategoryBCandidate Ds
  have hd01 : ‖relPos (pB 0) (pB 1)‖ = Ds := by
    dsimp only [pB]; rw [relPos_def, threeRobotCategoryBCandidate_apply_zero,
      threeRobotCategoryBCandidate_apply_one, sub_zero, norm_smul_unitDir, abs_of_pos hDs]
  have hd12 : ‖relPos (pB 1) (pB 2)‖ = Ds := by
    dsimp only [pB]; rw [norm_relPos_comm, relPos_def, threeRobotCategoryBCandidate_apply_two,
      threeRobotCategoryBCandidate_apply_one, sub_zero, norm_smul_unitDir, abs_of_pos hDs]
  have hd02 : ‖relPos (pB 0) (pB 2)‖ = Real.sqrt 3 * Ds := by
    dsimp only [pB]; rw [relPos_def, threeRobotCategoryBCandidate_apply_zero,
      threeRobotCategoryBCandidate_apply_two, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hDs, norm_unitDir_sub, show (π - π / 3) / 2 = π / 3 by ring,
      Real.sin_pi_div_three, abs_of_pos (by positivity)]; ring
  have hd02_gt : Ds < ‖relPos (pB 0) (pB 2)‖ := by
    have : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hd02]; nlinarith
  have hd10 : ‖relPos (pB 1) (pB 0)‖ = Ds := by rwa [norm_relPos_comm]
  have hd20 : ‖relPos (pB 2) (pB 0)‖ = Real.sqrt 3 * Ds := by rwa [norm_relPos_comm]
  have hd21 : ‖relPos (pB 2) (pB 1)‖ = Ds := by rwa [norm_relPos_comm]
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> decide
  have hdist_ge : ∀ i j : Fin 3, i ≠ j → Ds ≤ ‖relPos (pB i) (pB j)‖ := fun i j hij ↦ by
    rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
      first | exact False.elim (hij rfl) | exact hd01.ge | exact hd10.ge | exact hd12.ge |
        exact hd21.ge | exact hd02_gt.le | (rw [hd20]; exact (hd02 ▸ hd02_gt).le)
  have hleaf_kkt : ∀ (i : Fin 3) (θ : ℝ), pB i = Ds • unitDir θ → pd i = (-R) • unitDir θ →
      ‖relPos (pB i) (pB 1)‖ = Ds → IsRobotInDeadlockKKT γ Ds (fun _ ↦ kp) pd pB i := by
    intro i θ hpBi hpdi hdi1; rw [isRobotInDeadlockKKT_iff_exists_isCBFKKT hγ hDs.le]
    let μi : Fin 3 → ℝ := fun j ↦ if j = 1 then 2 * kp * (Ds + R) / Ds else 0
    have hpB1 : pB 1 = 0 := rfl
    have hi_ne1 : (1 : Fin 3) ∈ univ.erase i := Finset.mem_erase.mpr ⟨fun h ↦ by
      have hn := congrArg norm (h ▸ hpBi)
      rw [hpB1, norm_zero, norm_smul_unitDir, abs_of_pos hDs] at hn; linarith, Finset.mem_univ _⟩
    refine ⟨⟨μi, ?_,
      (isCBFQPFeasible_zero_iff hγ hDs.le).mpr fun j hj ↦ hdist_ge i j hj.symm,
      fun j _ ↦ by dsimp [μi]; split_ifs <;> positivity, fun j hj ↦ ?_⟩, fun heq ↦ ?_⟩
    · have hsum1 : ∑ j ∈ univ.erase i, μi j • cbfConstraintVec (pB i) (pB j) =
          (2 * kp * (Ds + R) / Ds) • cbfConstraintVec (pB i) (pB 1) :=
        (Finset.sum_eq_single 1 (fun j _ hj1 ↦ by simp [μi, hj1])
          (fun h ↦ False.elim (h hi_ne1))).trans (by simp [μi])
      rw [hsum1, nominalControl_def, cbfConstraintVec_eq_sub, hpB1, hpBi, hpdi, zero_sub,
        show Ds • unitDir θ - (-R) • unitDir θ = (Ds + R) • unitDir θ by module,
        neg_smul, smul_neg, smul_smul, smul_neg, smul_smul, smul_smul, eq_comm, sub_eq_zero]
      congr 1; field_simp [hDs.ne']
    · dsimp [μi]; split_ifs with hj1
      · rw [hj1, feasibilityFlag_zero_control,
          (cbfConstraintBound_eq_zero_iff hγ hDs.le).mpr hdi1, neg_zero, mul_zero]
      · simp
    · exact unitDir_ne_zero θ ((smul_eq_zero.mp ((by module : (Ds + R) • unitDir θ =
        Ds • unitDir θ - (-R) • unitDir θ).trans
        (hpBi ▸ hpdi ▸ sub_eq_zero.mpr heq))).resolve_left (by positivity))
  have hmem : pB ∈ systemDeadlockSet γ Ds (fun _ ↦ kp) pd := by
    rw [mem_systemDeadlockSet_iff]; intro i; rcases hfin3 i with rfl | rfl | rfl
    · refine hleaf_kkt 0 π rfl ?_ hd01
      have : unitDir 0 = -unitDir π := by apply Vec2.ext <;> simp
      simp [pd, threeRobotSymmetricGoals_apply, this, neg_smul]
    · rw [isRobotInDeadlockKKT_iff_exists_isCBFKKT hγ hDs.le]
      let μ₁ : Fin 3 → ℝ := ![2 * kp * R / Ds, 0, 2 * kp * R / Ds]
      have hpd1 : pd 1 = R • vec2 (-1 / 2) (Real.sqrt 3 / 2) := by
        have hcos2 : Real.cos (2 * π / 3) = -1 / 2 := by
          rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
        have hsin2 : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
          rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
        simp [pd, threeRobotSymmetricGoals_apply, unitDir_def, hcos2, hsin2]
      refine ⟨⟨μ₁, ?_, (isCBFQPFeasible_zero_iff hγ hDs.le).mpr fun j hj ↦ hdist_ge 1 j hj.symm,
        fun j _ ↦ by rcases hfin3 j with rfl | rfl | rfl <;>
          first | exact le_rfl | exact div_nonneg (by positivity) hDs.le, fun j hj ↦ ?_⟩,
        fun heq ↦ ?_⟩
      · have herase : (univ.erase 1 : Finset (Fin 3)) = {0, 2} := by decide
        dsimp only [pB]; rw [herase, Finset.sum_pair (by decide),
          show μ₁ 0 = 2 * kp * R / Ds from rfl, show μ₁ 2 = 2 * kp * R / Ds from rfl,
          ← smul_add, nominalControl_def, cbfConstraintVec_eq_sub, cbfConstraintVec_eq_sub,
          threeRobotCategoryBCandidate_apply_one, sub_zero, sub_zero, hpd1,
          threeRobotCategoryBCandidate_apply_zero, threeRobotCategoryBCandidate_apply_two]
        apply Vec2.ext <;> simp [unitDir_apply_zero, unitDir_apply_one, Real.cos_pi_div_three,
          Real.sin_pi_div_three] <;> field_simp [hDs.ne'] <;> ring
      · rcases hfin3 j with rfl | rfl | rfl
        · rw [feasibilityFlag_zero_control, (cbfConstraintBound_eq_zero_iff hγ hDs.le).mpr hd10,
            neg_zero, mul_zero]
        · exact False.elim (hj rfl)
        · rw [feasibilityFlag_zero_control, (cbfConstraintBound_eq_zero_iff hγ hDs.le).mpr hd12,
            neg_zero, mul_zero]
      · have h0 := congrArg (· 0) heq; dsimp only [pB] at h0
        rw [threeRobotCategoryBCandidate_apply_one, hpd1] at h0; simp at h0; linarith
    · refine hleaf_kkt 2 (π / 3) rfl ?_ hd21
      have hang : 2 * π * ((2 : ℕ) : ℝ) / 3 = π / 3 + π := by push_cast; ring
      simp only [pd, threeRobotSymmetricGoals_apply, Fin.val_two, hang, unitDir_add_pi,
        smul_neg, neg_smul]
  have hact1 : activeConstraintSet γ Ds pB 1 0 = {0, 2} := by
    ext j; rw [mem_activeConstraintSet_zero_iff hγ hDs.le]
    rcases hfin3 j with rfl | rfl | rfl <;> simp [hd10, hd12]
  have hcard2 : (deadlockActiveGraph γ Ds pB).edgeFinset.card = 2 := by
    have hedges : (deadlockActiveGraph γ Ds pB).edgeFinset = {s(0, 1), s(1, 2)} := by
      ext e; induction e using Sym2.ind with | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          deadlockActiveGraph_adj_iff_norm_relPos_eq hγ hDs.le]
        rcases hfin3 a with rfl | rfl | rfl <;> rcases hfin3 b with rfl | rfl | rfl <;>
          simp [hd01, hd10, hd12, hd21, hd02_gt.ne',
            show ‖relPos (pB 2) (pB 0)‖ ≠ Ds by rw [hd20, ← hd02]; exact hd02_gt.ne']
    rw [hedges, Finset.card_pair (by decide)]
  exact ⟨hmem, hact1, hd02, hd02_gt, hcard2⟩

/-- Nonemptiness of three-robot `systemDeadlockSet` for both Category A and Category B: for all
$\gamma, k_p, D_s, R > 0$ and symmetric goals `threeRobotSymmetricGoals R`, both
`threeRobotCategoryACandidate Ds` ($3$ active edges) and `threeRobotCategoryBCandidate Ds` ($2$
active edges with robot `1` active with `{0, 2}`) belong to
`systemDeadlockSet γ Ds (fun _ ↦ kp) (threeRobotSymmetricGoals R)`. -/
theorem threeRobot_systemDeadlockSet_nonempty {γ kp Ds R : ℝ} (hγ : 0 < γ) (hkp : 0 < kp)
    (hDs : 0 < Ds) (hR : 0 < R) :
    let pd := threeRobotSymmetricGoals R
    (threeRobotCategoryACandidate Ds ∈ systemDeadlockSet γ Ds (fun _ ↦ kp) pd ∧
      ∀ i j : Fin 3, i ≠ j →
        ‖relPos (threeRobotCategoryACandidate Ds i) (threeRobotCategoryACandidate Ds j)‖ = Ds) ∧
    (threeRobotCategoryBCandidate Ds ∈ systemDeadlockSet γ Ds (fun _ ↦ kp) pd ∧
      activeConstraintSet γ Ds (threeRobotCategoryBCandidate Ds) 1 0 = {0, 2} ∧
      (deadlockActiveGraph γ Ds (threeRobotCategoryBCandidate Ds)).edgeFinset.card = 2) ∧
    (systemDeadlockSet γ Ds (fun _ ↦ kp) pd).Nonempty :=
  let ⟨hA_mem, hA_dist, _⟩ := threeRobotCategoryACandidate_mem_systemDeadlockSet hγ hkp hDs hR
  let ⟨hB_mem, hB_act, _, _, hB_card⟩ :=
    threeRobotCategoryBCandidate_mem_systemDeadlockSet hγ hkp hDs hR
  ⟨⟨hA_mem, hA_dist⟩, ⟨hB_mem, hB_act, hB_card⟩, ⟨threeRobotCategoryACandidate Ds, hA_mem⟩⟩

end ThreeRobotAnalysis
end Papers.arxiv_2206_01781
