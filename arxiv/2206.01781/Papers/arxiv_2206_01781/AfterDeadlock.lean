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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2206_01781.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# After Deadlock: Alignment, Safe Rotation, and Phase 3 Goal Convergence

This module formalizes the Phase 1–3 building blocks for Section 6 (`\label{deadlock resolution}`)
and Appendix A.3 (`\label{finalthm_appendix}`, `\label{intergoal}`) of Jaskaran Grover, Changliu
Liu, and Katia Sycara, *"The Before, During and After of Multi-Robot Deadlock"*
(`arXiv:2206.01781v1`), under standard Lean axioms. Stitched two-robot and three-robot Category A
deadlock resolution theorems reside in `Papers.«arxiv-2206.01781».DeadlockResolution`.

## Main declarations

- `Papers.«arxiv-2206.01781».twoRobot_deadlock_norm_eq_Ds`,
  `Papers.«arxiv-2206.01781».twoRobot_deadlock_relPos_eq`,
  `Papers.«arxiv-2206.01781».not_mem_systemDeadlockSet_of_aligned`:
  Phase 1 to Phase 2 deadlock boundary alignment showing that under inter-goal separation
  $D_s < D_G$ (`\label{intergoal}`), every two-robot system deadlock state satisfies
  $\|\Delta\boldsymbol{p}_{12}\| = D_s$ and
  $\Delta\boldsymbol{p}_{21} = D_s \hat{\boldsymbol{e}}_{\beta + \pi} =
  -D_s \hat{\boldsymbol{e}}_\beta$, whereas the post-swap orientation
  $\Delta\boldsymbol{p}_{21} = D_s \hat{\boldsymbol{e}}_\beta$ lies outside
  $\mathcal{D}_{\mathrm{system}}$.
- `Papers.«arxiv-2206.01781».twoRobotRotConfig`,
  `Papers.«arxiv-2206.01781».twoRobotRotVel`,
  `Papers.«arxiv-2206.01781».threeRobotRotConfig`,
  `Papers.«arxiv-2206.01781».threeRobotRotVel`,
  `Papers.«arxiv-2206.01781».expRotAngle`,
  `Papers.«arxiv-2206.01781».swapRotAngle`,
  `Papers.«arxiv-2206.01781».swapRotAngleDeriv`:
  Phase 2 feedback-linearization safe rotation templates for two robots and for three robots in
  Category A, equipped with both the exponential angle schedule
  $\dot{\theta} = -k_p(\theta - \beta)$ (Section 6 items 2a–2b) and the finite-time
  rest-to-rest $C^1$ swapping schedule on $[t_1, t_2]$ (Appendix A.3), maintaining static centroid,
  zero sum of velocities, orthogonality $\langle\Delta\boldsymbol{p}_{ij},
  \Delta\boldsymbol{v}_{ij}\rangle = 0$, and exact safety boundary invariance $h_{ij} = 0$.
- `Papers.«arxiv-2206.01781».resPhase3Config`,
  `Papers.«arxiv-2206.01781».resPhase3RotRelPos`,
  `Papers.«arxiv-2206.01781».hasDerivAt_resPhase3Config`,
  `Papers.«arxiv-2206.01781».hasDerivAt_resPhase3RotRelPos`,
  `Papers.«arxiv-2206.01781».resPhase3RotRelPos_eq`,
  `Papers.«arxiv-2206.01781».resPhase3Config_norm_relPos`,
  `Papers.«arxiv-2206.01781».hasDerivAt_resPhase3Config_norm_relPos`,
  `Papers.«arxiv-2206.01781».resPhase3Config_norm_relPos_strictMonoOn`,
  `Papers.«arxiv-2206.01781».resPhase3Config_not_mem_systemDeadlockSet`,
  `Papers.«arxiv-2206.01781».tendsto_resPhase3Config`:
  Phase 3 proportional-control trajectories, rotated coordinate dynamics
  $\Delta\tilde{\boldsymbol{p}}_{21} = R_{-\beta}\Delta\boldsymbol{p}_{21}$, closed-form
  distance evolution with strictly positive derivative
  $-k_p(D_s - D_G)e^{-k_p(t - t_2)} > 0$, non-relapse outside
  $\mathcal{D}_{\mathrm{system}}$ for all $t \ge t_2$, and exponential goal convergence.

## Source correspondence

- `\label{deadlock resolution}`, `\label{fig:drestwo}`: Section 6
  three-phase deadlock resolution strategy for two and three robots.
- `\label{finalthm_appendix}`, `\label{intergoal}`: Assumption 4 ($D_G > D_s$) and Phases 1–3
  in Appendix A.3.
-/

public section

open Filter Finset Real Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2206_01781

/-! ## 1. Phase 1 to Phase 2: Two-Robot Deadlock Alignment (`\label{intergoal}`) -/

private theorem fin2_erase_zero : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide

private theorem fin2_erase_one : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide

private theorem hasDerivAt_rot2D (α : ℝ) {f : ℝ → Vec2} {f' : Vec2} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ rot2D α (f s)) (rot2D α f') t := by
  have h0 : HasDerivAt (fun s ↦ f s 0) (f' 0) t := by
    simpa [Function.comp_def, PiLp.proj_apply] using
      (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hf
  have h1 : HasDerivAt (fun s ↦ f s 1) (f' 1) t := by
    simpa [Function.comp_def, PiLp.proj_apply] using
      (EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hf
  have hfn : (fun s ↦ rot2D α (f s)) =
      fun s ↦ (Real.cos α * f s 0 - Real.sin α * f s 1) • vec2 1 0 +
        (Real.sin α * f s 0 + Real.cos α * f s 1) • vec2 0 1 := by
    funext s; apply Vec2.ext <;> simp [rot2D_apply_zero, rot2D_apply_one]
  have hd : rot2D α f' =
      (Real.cos α * f' 0 - Real.sin α * f' 1) • vec2 1 0 +
        (Real.sin α * f' 0 + Real.cos α * f' 1) • vec2 0 1 := by
    apply Vec2.ext <;> simp [rot2D_apply_zero, rot2D_apply_one]
  rw [hfn, hd]
  exact (((h0.const_mul (Real.cos α)).sub (h1.const_mul (Real.sin α))).smul_const (vec2 1 0)).add
    (((h0.const_mul (Real.sin α)).add (h1.const_mul (Real.cos α))).smul_const (vec2 0 1))

private theorem twoRobot_activeSet_eq_singleton_zero {γ Ds : ℝ} {kp : Fin 2 → ℝ}
    {pd p : Fin 2 → Vec2} (hkp0 : kp 0 ≠ 0) (h0 : IsRobotInDeadlockKKT γ Ds kp pd p 0) :
    activeConstraintSet γ Ds p 0 0 = {1} := by
  rw [isRobotInDeadlockKKT_def] at h0
  rcases h0 with ⟨_, ⟨μ0, _, _, hstat0⟩, hp0⟩
  have hne : (activeConstraintSet γ Ds p 0 0).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, sum_empty, smul_zero] at hstat0
    exact (nominalControl_ne_zero_iff hkp0).mpr hp0 hstat0
  have hsub : activeConstraintSet γ Ds p 0 0 ⊆ {1} := by
    intro j hj
    rw [← fin2_erase_zero, mem_erase]
    exact ⟨(mem_activeConstraintSet_iff.mp hj).1, mem_univ j⟩
  obtain ⟨j, hj⟩ := hne
  have hj1 : j = 1 := mem_singleton.mp (hsub hj)
  subst hj1
  exact Finset.Subset.antisymm hsub (singleton_subset_iff.mpr hj)

private theorem twoRobot_activeSet_eq_singleton_one {γ Ds : ℝ} {kp : Fin 2 → ℝ}
    {pd p : Fin 2 → Vec2} (hkp1 : kp 1 ≠ 0) (h1 : IsRobotInDeadlockKKT γ Ds kp pd p 1) :
    activeConstraintSet γ Ds p 1 0 = {0} := by
  rw [isRobotInDeadlockKKT_def] at h1
  rcases h1 with ⟨_, ⟨μ1, _, _, hstat1⟩, hp1⟩
  have hne : (activeConstraintSet γ Ds p 1 0).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, sum_empty, smul_zero] at hstat1
    exact (nominalControl_ne_zero_iff hkp1).mpr hp1 hstat1
  have hsub : activeConstraintSet γ Ds p 1 0 ⊆ {0} := by
    intro j hj
    rw [← fin2_erase_one, mem_erase]
    exact ⟨(mem_activeConstraintSet_iff.mp hj).1, mem_univ j⟩
  obtain ⟨j, hj⟩ := hne
  have hj0 : j = 0 := mem_singleton.mp (hsub hj)
  subst hj0
  exact Finset.Subset.antisymm hsub (singleton_subset_iff.mpr hj)

/-- In any two-robot system deadlock state with $\gamma > 0$, $D_s \ge 0$, and $k_{p_0} \ne 0$, the
two robots sit on the safety boundary at exact distance $D_s$. -/
theorem twoRobot_deadlock_norm_eq_Ds {γ Ds : ℝ} {kp : Fin 2 → ℝ} {pd p : Fin 2 → Vec2}
    (hγ : 0 < γ) (hDs : 0 ≤ Ds) (hkp0 : kp 0 ≠ 0) (hdead : p ∈ systemDeadlockSet γ Ds kp pd) :
    ‖relPos (p 0) (p 1)‖ = Ds ∧ ‖relPos (p 1) (p 0)‖ = Ds := by
  rw [mem_systemDeadlockSet_iff] at hdead
  have hact0 := twoRobot_activeSet_eq_singleton_zero hkp0 (hdead 0)
  have h1mem : (1 : Fin 2) ∈ activeConstraintSet γ Ds p 0 0 := by rw [hact0]; simp
  have hnorm := ((mem_activeConstraintSet_zero_iff hγ hDs).mp h1mem).2
  exact ⟨hnorm, by rw [norm_relPos_comm]; exact hnorm⟩

/-- Under inter-goal separation $D_s < D_G$ with $\Delta\boldsymbol{p}_{d,21} =
D_G\hat{\boldsymbol{e}}_\beta$, every two-robot system deadlock state with positive gains
$k_{p_0}, k_{p_1} > 0$ satisfies $\Delta\boldsymbol{p}_{21} = D_s\hat{\boldsymbol{e}}_{\beta + \pi}
= -D_s\hat{\boldsymbol{e}}_\beta$. -/
theorem twoRobot_deadlock_relPos_eq {γ Ds DG β : ℝ} {kp : Fin 2 → ℝ} {pd p : Fin 2 → Vec2}
    (hγ : 0 < γ) (hDs : 0 < Ds) (hkp0 : 0 < kp 0) (hkp1 : 0 < kp 1) (hsep : Ds < DG)
    (hpd : relPos (pd 1) (pd 0) = DG • unitDir β)
    (hdead : p ∈ systemDeadlockSet γ Ds kp pd) :
    relPos (p 1) (p 0) = Ds • unitDir (β + π) := by
  have hnorm : ‖relPos (p 0) (p 1)‖ = Ds :=
    (twoRobot_deadlock_norm_eq_Ds hγ hDs.le hkp0.ne' hdead).1
  rw [mem_systemDeadlockSet_iff] at hdead
  have hact0 := twoRobot_activeSet_eq_singleton_zero hkp0.ne' (hdead 0)
  have hact1 := twoRobot_activeSet_eq_singleton_one hkp1.ne' (hdead 1)
  have h0 := hdead 0
  have h1 := hdead 1
  rw [isRobotInDeadlockKKT_def] at h0 h1
  rcases h0 with ⟨_, ⟨μ0, hμ0_nn, _, hstat0⟩, hp0⟩
  rcases h1 with ⟨_, ⟨μ1, hμ1_nn, _, hstat1⟩, hp1⟩
  rw [hact0, sum_singleton, nominalControl_def, cbfConstraintVec_def] at hstat0
  rw [hact1, sum_singleton, nominalControl_def, cbfConstraintVec_def] at hstat1
  set c0 : ℝ := μ0 1 / (2 * kp 0)
  set c1 : ℝ := μ1 0 / (2 * kp 1)
  have hc0_eq : p 0 - pd 0 = c0 • relPos (p 0) (p 1) := by
    have hmul : kp 0 • (p 0 - pd 0) = (μ0 1 / 2) • relPos (p 0) (p 1) := by
      have hneg := congrArg Neg.neg hstat0
      simp only [neg_smul, neg_neg, smul_neg, smul_smul] at hneg
      simpa [div_eq_mul_inv, mul_comm] using hneg
    calc p 0 - pd 0 = (kp 0)⁻¹ • (kp 0 • (p 0 - pd 0)) := by
          rw [smul_smul, inv_mul_cancel₀ hkp0.ne', one_smul]
      _ = (kp 0)⁻¹ • ((μ0 1 / 2) • relPos (p 0) (p 1)) := by rw [hmul]
      _ = c0 • relPos (p 0) (p 1) := by
          rw [smul_smul]; congr 1; simp only [c0]; field_simp [hkp0.ne']
  have hc1_eq : p 1 - pd 1 = -c1 • relPos (p 0) (p 1) := by
    have hmul : kp 1 • (p 1 - pd 1) = -(μ1 0 / 2) • relPos (p 0) (p 1) := by
      have hneg := congrArg Neg.neg hstat1
      rw [relPos_swap (p 1) (p 0)] at hneg
      simp only [neg_smul, neg_neg, smul_smul] at hneg
      simpa [div_eq_mul_inv, mul_comm] using hneg
    calc p 1 - pd 1 = (kp 1)⁻¹ • (kp 1 • (p 1 - pd 1)) := by
          rw [smul_smul, inv_mul_cancel₀ hkp1.ne', one_smul]
      _ = (kp 1)⁻¹ • (-(μ1 0 / 2) • relPos (p 0) (p 1)) := by rw [hmul]
      _ = -c1 • relPos (p 0) (p 1) := by
          rw [smul_smul]; congr 1; simp only [c1]; field_simp [hkp1.ne']
  have hc0_pos : 0 < c0 := by
    have hnn : 0 ≤ c0 := div_nonneg (hμ0_nn 1 (by decide)) (by linarith)
    refine lt_of_le_of_ne hnn fun hzero ↦ hp0 ?_
    rw [← hzero, zero_smul, sub_eq_zero] at hc0_eq
    exact hc0_eq
  have hc1_pos : 0 < c1 := by
    have hnn : 0 ≤ c1 := div_nonneg (hμ1_nn 0 (by decide)) (by linarith)
    refine lt_of_le_of_ne hnn fun hzero ↦ hp1 ?_
    rw [← hzero, neg_zero, zero_smul, sub_eq_zero] at hc1_eq
    exact hc1_eq
  have hgoal_eq : DG • unitDir β = (c0 + c1 - 1) • relPos (p 0) (p 1) := by
    have hident : relPos (pd 1) (pd 0) = (p 0 - pd 0) - (p 1 - pd 1) - relPos (p 0) (p 1) := by
      rw [relPos_def, relPos_def]; abel
    rw [← hpd, hident, hc0_eq, hc1_eq]
    apply Vec2.ext <;> (simp; ring)
  have hDG_pos : 0 < DG := lt_trans hDs hsep
  have hnorm_eq : DG = |c0 + c1 - 1| * Ds := by
    have h := congrArg norm hgoal_eq
    rw [norm_smul_unitDir, abs_of_pos hDG_pos, norm_smul, Real.norm_eq_abs, hnorm] at h
    exact h
  have hc_pos : 0 < c0 + c1 - 1 := by
    by_contra hle
    push Not at hle
    rw [abs_of_nonpos hle] at hnorm_eq
    nlinarith
  rw [abs_of_pos hc_pos] at hnorm_eq
  have hc_val : c0 + c1 - 1 = DG / Ds := by
    field_simp [hDs.ne']; linarith
  have hrel01 : relPos (p 0) (p 1) = Ds • unitDir β := by
    rw [hc_val] at hgoal_eq
    have hscaled := congrArg (fun v : Vec2 ↦ (Ds / DG) • v) hgoal_eq
    simp only [smul_smul] at hscaled
    have h1 : Ds / DG * DG = Ds := by field_simp [hDG_pos.ne']
    have h2 : Ds / DG * (DG / Ds) = 1 := by field_simp [hDG_pos.ne', hDs.ne']
    rw [h1, h2, one_smul] at hscaled
    exact hscaled.symm
  rw [relPos_swap (p 1) (p 0), hrel01, unitDir_add_pi, smul_neg]

/-- Under inter-goal separation $D_s < D_G$, a two-robot configuration whose relative vector is
aligned with the goal vector ($\Delta\boldsymbol{p}_{21} = D_s\hat{\boldsymbol{e}}_\beta$) cannot
lie in `systemDeadlockSet`. -/
theorem not_mem_systemDeadlockSet_of_aligned {γ Ds DG β : ℝ} {kp : Fin 2 → ℝ} {pd p : Fin 2 → Vec2}
    (hγ : 0 < γ) (hDs : 0 < Ds) (hkp0 : 0 < kp 0) (hkp1 : 0 < kp 1) (hsep : Ds < DG)
    (hpd : relPos (pd 1) (pd 0) = DG • unitDir β)
    (halign : relPos (p 1) (p 0) = Ds • unitDir β) :
    p ∉ systemDeadlockSet γ Ds kp pd := by
  intro hdead
  have hopp := twoRobot_deadlock_relPos_eq hγ hDs hkp0 hkp1 hsep hpd hdead
  rw [unitDir_add_pi, smul_neg] at hopp
  have heq : Ds • unitDir β = -(Ds • unitDir β) := halign.symm.trans hopp
  have hzero : (2 * Ds) • unitDir β = 0 := by
    have hadd : Ds • unitDir β + Ds • unitDir β = 0 := by
      nth_rw 1 [heq]; rw [neg_add_cancel]
    rwa [← add_smul, ← two_mul] at hadd
  rcases smul_eq_zero.mp hzero with h2Ds | hu
  · linarith
  · exact unitDir_ne_zero β hu

/-! ## 2. Phase 2: Feedback-Linearization Safe Rotation (`\label{deadlock resolution}`) -/

/-- Two-robot rotating configuration about a static centroid `c` at constant inter-robot separation
`Ds` along angle schedule `θ`. -/
noncomputable def twoRobotRotConfig (c : Vec2) (Ds : ℝ) (θ : ℝ → ℝ) (t : ℝ) : Fin 2 → Vec2 :=
  ![c - (Ds / 2) • unitDir (θ t), c + (Ds / 2) • unitDir (θ t)]

theorem twoRobotRotConfig_def (c : Vec2) (Ds : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    twoRobotRotConfig c Ds θ t =
      ![c - (Ds / 2) • unitDir (θ t), c + (Ds / 2) • unitDir (θ t)] := by rfl

@[simp]
theorem twoRobotRotConfig_zero (c : Vec2) (Ds : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    twoRobotRotConfig c Ds θ t 0 = c - (Ds / 2) • unitDir (θ t) := by rfl

@[simp]
theorem twoRobotRotConfig_one (c : Vec2) (Ds : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    twoRobotRotConfig c Ds θ t 1 = c + (Ds / 2) • unitDir (θ t) := by rfl

/-- Feedback-linearization velocity field for two-robot safe rotation along angle schedule `θ` with
angular velocity `θ'`. -/
noncomputable def twoRobotRotVel (Ds : ℝ) (θ θ' : ℝ → ℝ) (t : ℝ) : Fin 2 → Vec2 :=
  ![(-(Ds / 2) * θ' t) • unitDir (θ t + π / 2), ((Ds / 2) * θ' t) • unitDir (θ t + π / 2)]

theorem twoRobotRotVel_def (Ds : ℝ) (θ θ' : ℝ → ℝ) (t : ℝ) :
    twoRobotRotVel Ds θ θ' t =
      ![(-(Ds / 2) * θ' t) • unitDir (θ t + π / 2),
        ((Ds / 2) * θ' t) • unitDir (θ t + π / 2)] := by rfl

@[simp]
theorem twoRobotRotVel_zero (Ds : ℝ) (θ θ' : ℝ → ℝ) (t : ℝ) :
    twoRobotRotVel Ds θ θ' t 0 = (-(Ds / 2) * θ' t) • unitDir (θ t + π / 2) := by rfl

@[simp]
theorem twoRobotRotVel_one (Ds : ℝ) (θ θ' : ℝ → ℝ) (t : ℝ) :
    twoRobotRotVel Ds θ θ' t 1 = ((Ds / 2) * θ' t) • unitDir (θ t + π / 2) := by rfl

/-- Relative position $\Delta\boldsymbol{p}_{21}(t) = D_s\hat{\boldsymbol{e}}_{\theta(t)}$ during
two-robot Phase 2 rotation. -/
theorem twoRobotRotConfig_relPos_one_zero (c : Vec2) (Ds : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    relPos (twoRobotRotConfig c Ds θ t 1) (twoRobotRotConfig c Ds θ t 0) =
      Ds • unitDir (θ t) := by
  rw [relPos_def, twoRobotRotConfig_one, twoRobotRotConfig_zero]
  apply Vec2.ext <;> (simp; ring)

/-- Relative position $\Delta\boldsymbol{p}_{12}(t) = -D_s\hat{\boldsymbol{e}}_{\theta(t)}$ during
two-robot Phase 2 rotation. -/
theorem twoRobotRotConfig_relPos_zero_one (c : Vec2) (Ds : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    relPos (twoRobotRotConfig c Ds θ t 0) (twoRobotRotConfig c Ds θ t 1) =
      -(Ds • unitDir (θ t)) := by
  rw [relPos_swap, twoRobotRotConfig_relPos_one_zero]

/-- Constant inter-robot separation $\|\Delta\boldsymbol{p}_{12}(t)\| = D_s$ during two-robot
Phase 2 rotation. -/
theorem twoRobotRotConfig_norm_relPos (c : Vec2) {Ds : ℝ} (hDs : 0 ≤ Ds) (θ : ℝ → ℝ) (t : ℝ) :
    ‖relPos (twoRobotRotConfig c Ds θ t 0) (twoRobotRotConfig c Ds θ t 1)‖ = Ds := by
  rw [twoRobotRotConfig_relPos_zero_one, norm_neg, norm_smul_unitDir, abs_of_nonneg hDs]

/-- Exact safety boundary invariance $h_{12}(t) = 0$ during two-robot Phase 2 rotation. -/
theorem twoRobotRotConfig_safetyIndex (c : Vec2) {Ds : ℝ} (hDs : 0 ≤ Ds) (θ : ℝ → ℝ) (t : ℝ) :
    safetyIndex Ds (twoRobotRotConfig c Ds θ t 0) (twoRobotRotConfig c Ds θ t 1) = 0 :=
  (safetyIndex_eq_zero_iff hDs).mpr (twoRobotRotConfig_norm_relPos c hDs θ t)

/-- Static centroid $\frac{1}{2}(\boldsymbol{p}_1(t) + \boldsymbol{p}_2(t)) = \boldsymbol{c}$
during two-robot Phase 2 rotation. -/
theorem twoRobotRotConfig_centroid (c : Vec2) (Ds : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    (1 / 2 : ℝ) • (twoRobotRotConfig c Ds θ t 0 + twoRobotRotConfig c Ds θ t 1) = c := by
  rw [twoRobotRotConfig_zero, twoRobotRotConfig_one]
  apply Vec2.ext <;> (simp; ring)

/-- Matching a two-robot configuration `q` from its centroid and relative vector
$\Delta\boldsymbol{p}_{21} = D_s\hat{\boldsymbol{e}}_{\theta(t)}$. -/
theorem twoRobotRotConfig_eq_of_centroid_relPos {Ds : ℝ} {θ : ℝ → ℝ} {t : ℝ} {q : Fin 2 → Vec2}
    (hrel : relPos (q 1) (q 0) = Ds • unitDir (θ t)) :
    twoRobotRotConfig ((1 / 2 : ℝ) • (q 0 + q 1)) Ds θ t = q := by
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, twoRobotRotConfig_zero]
    rw [show (Ds / 2) • unitDir (θ t) = (1 / 2 : ℝ) • (Ds • unitDir (θ t)) by
      rw [smul_smul]; ring_nf, ← hrel, relPos_def]
    apply Vec2.ext <;> (simp; ring)
  · simp only [Fin.mk_one, twoRobotRotConfig_one]
    rw [show (Ds / 2) • unitDir (θ t) = (1 / 2 : ℝ) • (Ds • unitDir (θ t)) by
      rw [smul_smul]; ring_nf, ← hrel, relPos_def]
    apply Vec2.ext <;> (simp; ring)

/-- Single-integrator kinematics of two-robot Phase 2 safe rotation along any differentiable angle
schedule `θ`. -/
theorem hasDerivAt_twoRobotRotConfig (c : Vec2) (Ds : ℝ) {θ θ' : ℝ → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (θ' t) t) (i : Fin 2) :
    HasDerivAt (fun s ↦ twoRobotRotConfig c Ds θ s i) (twoRobotRotVel Ds θ θ' t i) t := by
  have hu : HasDerivAt (fun s ↦ unitDir (θ s)) (θ' t • unitDir (θ t + π / 2)) t := by
    simpa [Function.comp_def] using (hasDerivAt_unitDir (θ t)).scomp t hθ
  fin_cases i
  · simp only [Fin.zero_eta, twoRobotRotConfig_zero, twoRobotRotVel_zero]
    have hfn : (fun s ↦ c - (Ds / 2) • unitDir (θ s)) =
        (fun s ↦ c) - (Ds / 2) • fun s ↦ unitDir (θ s) := rfl
    rw [hfn]
    exact ((hasDerivAt_const t c).sub (hu.const_smul (Ds / 2))).congr_deriv (by
      rw [zero_sub, smul_smul, ← neg_smul]; congr 1; ring)
  · simp only [Fin.mk_one, twoRobotRotConfig_one, twoRobotRotVel_one]
    have hfn : (fun s ↦ c + (Ds / 2) • unitDir (θ s)) =
        (fun s ↦ c) + (Ds / 2) • fun s ↦ unitDir (θ s) := rfl
    rw [hfn]
    exact ((hasDerivAt_const t c).add (hu.const_smul (Ds / 2))).congr_deriv (by
      rw [zero_add, smul_smul])

/-- Zero velocity sum $\boldsymbol{u}^1_{\mathrm{fl}} + \boldsymbol{u}^2_{\mathrm{fl}} =
\boldsymbol{0}$ guaranteeing a static centroid during two-robot Phase 2 rotation. -/
theorem twoRobotRotVel_sum_zero (Ds : ℝ) (θ θ' : ℝ → ℝ) (t : ℝ) :
    twoRobotRotVel Ds θ θ' t 0 + twoRobotRotVel Ds θ θ' t 1 = 0 := by
  rw [twoRobotRotVel_zero, twoRobotRotVel_one, ← add_smul]
  simp

/-- Orthogonality $\langle\Delta\boldsymbol{p}_{12}, \Delta\boldsymbol{v}_{12}\rangle = 0$ between
relative position and relative velocity during two-robot Phase 2 rotation. -/
theorem twoRobotRotConfig_vel_orthogonal (c : Vec2) (Ds : ℝ) (θ θ' : ℝ → ℝ) (t : ℝ) :
    ⟪relPos (twoRobotRotConfig c Ds θ t 0) (twoRobotRotConfig c Ds θ t 1),
      twoRobotRotVel Ds θ θ' t 0 - twoRobotRotVel Ds θ θ' t 1⟫ = 0 := by
  rw [twoRobotRotConfig_relPos_zero_one, twoRobotRotVel_zero, twoRobotRotVel_one, ← sub_smul,
    inner_neg_left, inner_smul_left, inner_smul_right, inner_unitDir]
  have hcos : Real.cos (θ t - (θ t + π / 2)) = 0 := by
    rw [show θ t - (θ t + π / 2) = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  rw [hcos]; simp

/-- Three-robot Category A equilateral rotating configuration about static centroid `c` with side
length `Ds` along angle schedule `θ`. -/
noncomputable def threeRobotRotConfig (c : Vec2) (Ds : ℝ) (θ : ℝ → ℝ) (t : ℝ) (i : Fin 3) : Vec2 :=
  c + (Ds / Real.sqrt 3) • unitDir (θ t + 2 * π * (i : ℝ) / 3)

theorem threeRobotRotConfig_def (c : Vec2) (Ds : ℝ) (θ : ℝ → ℝ) (t : ℝ) (i : Fin 3) :
    threeRobotRotConfig c Ds θ t i =
      c + (Ds / Real.sqrt 3) • unitDir (θ t + 2 * π * (i : ℝ) / 3) := by rfl

/-- Feedback-linearization velocity field for three-robot Category A safe rotation along angle
schedule `θ` with angular velocity `θ'`. -/
noncomputable def threeRobotRotVel (Ds : ℝ) (θ θ' : ℝ → ℝ) (t : ℝ) (i : Fin 3) : Vec2 :=
  ((Ds / Real.sqrt 3) * θ' t) • unitDir (θ t + 2 * π * (i : ℝ) / 3 + π / 2)

theorem threeRobotRotVel_def (Ds : ℝ) (θ θ' : ℝ → ℝ) (t : ℝ) (i : Fin 3) :
    threeRobotRotVel Ds θ θ' t i =
      ((Ds / Real.sqrt 3) * θ' t) • unitDir (θ t + 2 * π * (i : ℝ) / 3 + π / 2) := by rfl

theorem cos_three_sub_eq_neg_half {α : ℝ} {i j : Fin 3} (hij : i ≠ j) :
    Real.cos (α + 2 * π * (i : ℝ) / 3 - (α + 2 * π * (j : ℝ) / 3)) = -1 / 2 := by
  have hcos2 : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hcos4 : Real.cos (4 * π / 3) = -1 / 2 := by
    rw [show 4 * π / 3 = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring
  rw [show α + 2 * π * (i : ℝ) / 3 - (α + 2 * π * (j : ℝ) / 3) =
    (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * (2 * π / 3) by ring]
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  · dsimp only [Fin.val_zero, Fin.val_one]
    rw [show ((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) = -1 by norm_num, neg_one_mul, Real.cos_neg, hcos2]
  · dsimp only [Fin.val_zero, Fin.val_two]
    rw [show ((0 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) = -2 by norm_num,
      show (-2 : ℝ) * (2 * π / 3) = -(4 * π / 3) by ring, Real.cos_neg, hcos4]
  · dsimp only [Fin.val_one, Fin.val_zero]
    rw [show ((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 1 by norm_num, one_mul, hcos2]
  · dsimp only [Fin.val_one, Fin.val_two]
    rw [show ((1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) = -1 by norm_num, neg_one_mul, Real.cos_neg, hcos2]
  · dsimp only [Fin.val_two, Fin.val_zero]
    rw [show ((2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 2 by norm_num,
      show (2 : ℝ) * (2 * π / 3) = 4 * π / 3 by ring, hcos4]
  · dsimp only [Fin.val_two, Fin.val_one]
    rw [show ((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) = 1 by norm_num, one_mul, hcos2]

theorem norm_unitDir_sub_three {α : ℝ} {i j : Fin 3} (hij : i ≠ j) :
    ‖unitDir (α + 2 * π * (i : ℝ) / 3) - unitDir (α + 2 * π * (j : ℝ) / 3)‖ = Real.sqrt 3 := by
  have hsq : ‖unitDir (α + 2 * π * (i : ℝ) / 3) - unitDir (α + 2 * π * (j : ℝ) / 3)‖ ^ 2 = 3 := by
    rw [norm_sub_sq_real, norm_unitDir, norm_unitDir, inner_unitDir, cos_three_sub_eq_neg_half hij]
    ring
  have hsq' : ‖unitDir (α + 2 * π * (i : ℝ) / 3) - unitDir (α + 2 * π * (j : ℝ) / 3)‖ ^ 2 =
      (Real.sqrt 3) ^ 2 := by
    rw [hsq, Real.sq_sqrt (by norm_num)]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 3)).mp hsq'

/-- Static centroid $\frac{1}{3}\sum_{i=1}^3 \boldsymbol{p}_i(t) = \boldsymbol{c}$ during
three-robot Category A safe rotation. -/
theorem threeRobotRotConfig_centroid (c : Vec2) (Ds : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    (1 / 3 : ℝ) • ∑ i : Fin 3, threeRobotRotConfig c Ds θ t i = c := by
  rw [Fin.sum_univ_three]
  simp only [threeRobotRotConfig_def, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div, add_zero, mul_one]
  have h4 : θ t + 2 * π * 2 / 3 = θ t + 4 * π / 3 := by ring
  rw [h4]
  have hsum :
      (c + (Ds / Real.sqrt 3) • unitDir (θ t)) +
        (c + (Ds / Real.sqrt 3) • unitDir (θ t + 2 * π / 3)) +
        (c + (Ds / Real.sqrt 3) • unitDir (θ t + 4 * π / 3)) =
      (3 : ℝ) • c +
        (Ds / Real.sqrt 3) •
          (unitDir (θ t) + unitDir (θ t + 2 * π / 3) + unitDir (θ t + 4 * π / 3)) := by
    apply Vec2.ext <;> (simp; ring)
  rw [hsum, unitDir_add_two_pi_div_three_add_four_pi_div_three, smul_zero, add_zero, smul_smul]
  norm_num

/-- Constant pairwise inter-robot separation $\|\Delta\boldsymbol{p}_{ij}(t)\| = D_s$ for all
$i \ne j$ during three-robot Category A safe rotation. -/
theorem threeRobotRotConfig_norm_relPos (c : Vec2) {Ds : ℝ} (hDs : 0 ≤ Ds) (θ : ℝ → ℝ) (t : ℝ)
    {i j : Fin 3} (hij : i ≠ j) :
    ‖relPos (threeRobotRotConfig c Ds θ t i) (threeRobotRotConfig c Ds θ t j)‖ = Ds := by
  have hrel : relPos (threeRobotRotConfig c Ds θ t i) (threeRobotRotConfig c Ds θ t j) =
      (Ds / Real.sqrt 3) •
        (unitDir (θ t + 2 * π * (i : ℝ) / 3) - unitDir (θ t + 2 * π * (j : ℝ) / 3)) := by
    rw [relPos_def, threeRobotRotConfig_def, threeRobotRotConfig_def]
    apply Vec2.ext <;> (simp; ring)
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [hrel, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hDs hsqrt3.le),
    norm_unitDir_sub_three hij, div_mul_cancel₀ Ds hsqrt3.ne']

/-- Exact pairwise safety boundary invariance $h_{ij}(t) = 0$ for all $i \ne j$ during three-robot
Category A safe rotation. -/
theorem threeRobotRotConfig_safetyIndex (c : Vec2) {Ds : ℝ} (hDs : 0 ≤ Ds) (θ : ℝ → ℝ) (t : ℝ)
    {i j : Fin 3} (hij : i ≠ j) :
    safetyIndex Ds (threeRobotRotConfig c Ds θ t i) (threeRobotRotConfig c Ds θ t j) = 0 :=
  (safetyIndex_eq_zero_iff hDs).mpr (threeRobotRotConfig_norm_relPos c hDs θ t hij)

/-- Single-integrator kinematics of three-robot Category A safe rotation along any differentiable
angle schedule `θ`. -/
theorem hasDerivAt_threeRobotRotConfig (c : Vec2) (Ds : ℝ) {θ θ' : ℝ → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (θ' t) t) (i : Fin 3) :
    HasDerivAt (fun s ↦ threeRobotRotConfig c Ds θ s i) (threeRobotRotVel Ds θ θ' t i) t := by
  have hshift : HasDerivAt (fun s ↦ θ s + 2 * π * (i : ℝ) / 3) (θ' t) t :=
    hθ.add_const (2 * π * (i : ℝ) / 3)
  have hu : HasDerivAt (fun s ↦ unitDir (θ s + 2 * π * (i : ℝ) / 3))
      (θ' t • unitDir (θ t + 2 * π * (i : ℝ) / 3 + π / 2)) t := by
    simpa [Function.comp_def] using (hasDerivAt_unitDir (θ t + 2 * π * (i : ℝ) / 3)).scomp t hshift
  have hfn : (fun s ↦ threeRobotRotConfig c Ds θ s i) =
      (fun _ ↦ c) + (Ds / Real.sqrt 3) • fun s ↦ unitDir (θ s + 2 * π * (i : ℝ) / 3) := by
    funext s; rw [threeRobotRotConfig_def]; rfl
  rw [hfn, threeRobotRotVel_def]
  exact ((hasDerivAt_const t c).add (hu.const_smul (Ds / Real.sqrt 3))).congr_deriv (by
    rw [zero_add, smul_smul])

/-- Zero velocity sum $\sum_{i=1}^3 \boldsymbol{u}^i_{\mathrm{fl}} = \boldsymbol{0}$ guaranteeing a
static centroid during three-robot Category A safe rotation. -/
theorem threeRobotRotVel_sum_zero (Ds : ℝ) (θ θ' : ℝ → ℝ) (t : ℝ) :
    ∑ i : Fin 3, threeRobotRotVel Ds θ θ' t i = 0 := by
  rw [Fin.sum_univ_three]
  simp only [threeRobotRotVel_def, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div, add_zero, mul_one]
  have h1 : θ t + 2 * π / 3 + π / 2 = (θ t + π / 2) + 2 * π / 3 := by ring
  have h2 : θ t + 2 * π * 2 / 3 + π / 2 = (θ t + π / 2) + 4 * π / 3 := by ring
  rw [h1, h2, ← smul_add, ← smul_add, unitDir_add_two_pi_div_three_add_four_pi_div_three,
    smul_zero]

/-- Orthogonality $\langle\Delta\boldsymbol{p}_{ij}, \Delta\boldsymbol{v}_{ij}\rangle = 0$ for all
robot pairs $i, j$ during three-robot Category A safe rotation. -/
theorem threeRobotRotConfig_vel_orthogonal (c : Vec2) (Ds : ℝ) (θ θ' : ℝ → ℝ) (t : ℝ)
    (i j : Fin 3) :
    ⟪relPos (threeRobotRotConfig c Ds θ t i) (threeRobotRotConfig c Ds θ t j),
      threeRobotRotVel Ds θ θ' t i - threeRobotRotVel Ds θ θ' t j⟫ = 0 := by
  set αi := θ t + 2 * π * (i : ℝ) / 3
  set αj := θ t + 2 * π * (j : ℝ) / 3
  have hrel : relPos (threeRobotRotConfig c Ds θ t i) (threeRobotRotConfig c Ds θ t j) =
      (Ds / Real.sqrt 3) • (unitDir αi - unitDir αj) := by
    rw [relPos_def, threeRobotRotConfig_def, threeRobotRotConfig_def]
    apply Vec2.ext <;> (simp [αi, αj]; ring)
  have hvel : threeRobotRotVel Ds θ θ' t i - threeRobotRotVel Ds θ θ' t j =
      ((Ds / Real.sqrt 3) * θ' t) • (unitDir (αi + π / 2) - unitDir (αj + π / 2)) := by
    rw [threeRobotRotVel_def, threeRobotRotVel_def, ← smul_sub]
  rw [hrel, hvel, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    inner_sub_right, inner_unitDir, inner_unitDir, inner_unitDir, inner_unitDir]
  have hdiag1 : Real.cos (αi - (αi + π / 2)) = 0 := by
    rw [show αi - (αi + π / 2) = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  have hdiag2 : Real.cos (αj - (αj + π / 2)) = 0 := by
    rw [show αj - (αj + π / 2) = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  have hcross : Real.cos (αi - (αj + π / 2)) + Real.cos (αj - (αi + π / 2)) = 0 := by
    rw [show αi - (αj + π / 2) = (αi - αj) - π / 2 by ring,
      show αj - (αi + π / 2) = (αj - αi) - π / 2 by ring,
      Real.cos_sub_pi_div_two, Real.cos_sub_pi_div_two,
      show αj - αi = -(αi - αj) by ring, Real.sin_neg]
    ring
  simp only [starRingEnd_apply, star_trivial]
  linear_combination -((Ds / Real.sqrt 3) * ((Ds / Real.sqrt 3) * θ' t)) * hcross +
    ((Ds / Real.sqrt 3) * ((Ds / Real.sqrt 3) * θ' t)) * hdiag1 +
    ((Ds / Real.sqrt 3) * ((Ds / Real.sqrt 3) * θ' t)) * hdiag2

/-! ### 2a. Exponential Angle Schedule $\dot{\theta} = -k_p(\theta - \beta)$ -/

/-- Exponential rotation angle schedule $\theta(t) = \beta + \pi e^{-k_p(t - t_1)}$ solving
$\dot{\theta} = -k_p(\theta - \beta)$ with $\theta(t_1) = \beta + \pi$. -/
noncomputable def expRotAngle (kp β t₁ t : ℝ) : ℝ :=
  β + π * Real.exp (-kp * (t - t₁))

theorem expRotAngle_def (kp β t₁ t : ℝ) :
    expRotAngle kp β t₁ t = β + π * Real.exp (-kp * (t - t₁)) := by rfl

@[simp]
theorem expRotAngle_at_start (kp β t₁ : ℝ) : expRotAngle kp β t₁ t₁ = β + π := by
  simp [expRotAngle]

/-- Differential equation $\dot{\theta}(t) = -k_p(\theta(t) - \beta)$ for `expRotAngle`. -/
theorem hasDerivAt_expRotAngle (kp β t₁ t : ℝ) :
    HasDerivAt (expRotAngle kp β t₁) (-kp * (expRotAngle kp β t₁ t - β)) t := by
  have hlin : HasDerivAt (fun s ↦ -kp * (s - t₁)) (-kp) t := by
    simpa using ((hasDerivAt_id t).sub_const t₁).const_mul (-kp)
  have hexp : HasDerivAt (fun s ↦ Real.exp (-kp * (s - t₁)))
      (Real.exp (-kp * (t - t₁)) * (-kp)) t := hlin.exp
  have hfn : expRotAngle kp β t₁ = fun s ↦ β + π * Real.exp (-kp * (s - t₁)) := rfl
  rw [hfn]
  exact ((hasDerivAt_const t β).add (hexp.const_mul π)).congr_deriv (by ring)

/-- Exponential convergence $\theta(t) \to \beta$ as $t \to \infty$ for $k_p > 0$. -/
theorem tendsto_expRotAngle {kp : ℝ} (hkp : 0 < kp) (β t₁ : ℝ) :
    Tendsto (expRotAngle kp β t₁) atTop (nhds β) := by
  have harg : Tendsto (fun t ↦ -kp * (t - t₁)) atTop atBot := by
    have hsub : Tendsto (fun t ↦ t - t₁) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hkp) hsub
  have hexp : Tendsto (fun t ↦ Real.exp (-kp * (t - t₁))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp harg
  have hfn : expRotAngle kp β t₁ = fun t ↦ β + π * Real.exp (-kp * (t - t₁)) := rfl
  rw [hfn]
  simpa using tendsto_const_nhds.add (hexp.const_mul π)

/-- Under the exponential angle schedule with $k_p > 0$, the two-robot relative vector converges
to the post-swap alignment $D_s\hat{\boldsymbol{e}}_\beta$ while preserving $h_{12}(t) = 0$. -/
theorem tendsto_twoRobotRotConfig_expRotAngle (c : Vec2) (Ds : ℝ) {kp : ℝ} (hkp : 0 < kp)
    (β t₁ : ℝ) :
    Tendsto
      (fun t ↦ relPos (twoRobotRotConfig c Ds (expRotAngle kp β t₁) t 1)
        (twoRobotRotConfig c Ds (expRotAngle kp β t₁) t 0))
      atTop (nhds (Ds • unitDir β)) := by
  have hcont_unit : Continuous unitDir := by
    have hfn : unitDir = fun α ↦ Real.cos α • vec2 1 0 + Real.sin α • vec2 0 1 := by
      funext α; rw [unitDir_def]; apply Vec2.ext <;> simp
    rw [hfn]
    fun_prop
  have hrew :
      (fun t ↦ relPos (twoRobotRotConfig c Ds (expRotAngle kp β t₁) t 1)
        (twoRobotRotConfig c Ds (expRotAngle kp β t₁) t 0)) =
      fun t ↦ Ds • unitDir (expRotAngle kp β t₁ t) := by
    funext t; exact twoRobotRotConfig_relPos_one_zero c Ds _ t
  rw [hrew]
  exact ((hcont_unit.continuousAt.tendsto).comp (tendsto_expRotAngle hkp β t₁)).const_smul Ds

/-- Under the exponential angle schedule with $k_p > 0$, the three-robot Category A rotating
configuration converges to the aligned equilateral triangle at angle $\beta$. -/
theorem tendsto_threeRobotRotConfig_expRotAngle (c : Vec2) (Ds : ℝ) {kp : ℝ} (hkp : 0 < kp)
    (β t₁ : ℝ) (i : Fin 3) :
    Tendsto (fun t ↦ threeRobotRotConfig c Ds (expRotAngle kp β t₁) t i) atTop
      (nhds (c + (Ds / Real.sqrt 3) • unitDir (β + 2 * π * (i : ℝ) / 3))) := by
  have hcont_unit : Continuous unitDir := by
    have hfn : unitDir = fun α ↦ Real.cos α • vec2 1 0 + Real.sin α • vec2 0 1 := by
      funext α; rw [unitDir_def]; apply Vec2.ext <;> simp
    rw [hfn]
    fun_prop
  have hshift : Tendsto (fun t ↦ expRotAngle kp β t₁ t + 2 * π * (i : ℝ) / 3) atTop
      (nhds (β + 2 * π * (i : ℝ) / 3)) :=
    (tendsto_expRotAngle hkp β t₁).add tendsto_const_nhds
  have hfn : (fun t ↦ threeRobotRotConfig c Ds (expRotAngle kp β t₁) t i) =
      fun t ↦ c + (Ds / Real.sqrt 3) • unitDir (expRotAngle kp β t₁ t + 2 * π * (i : ℝ) / 3) :=
    funext fun _ ↦ threeRobotRotConfig_def _ _ _ _ _
  rw [hfn]
  exact tendsto_const_nhds.add (((hcont_unit.continuousAt.tendsto).comp hshift).const_smul _)

/-! ### 2b. Finite-Time Rest-to-Rest $C^1$ Swapping Schedule on $[t_1, t_2]$ -/

/-- Smooth finite-time rest-to-rest rotation angle schedule on $[t_1, t_2]$ rotating from
$\beta + \pi$ at $t_1$ to $\beta$ at $t_2$ with zero angular velocity at both endpoints. -/
noncomputable def swapRotAngle (t₁ t₂ β t : ℝ) : ℝ :=
  β + (π / 2) * (1 + Real.cos (π * (t - t₁) / (t₂ - t₁)))

theorem swapRotAngle_def (t₁ t₂ β t : ℝ) :
    swapRotAngle t₁ t₂ β t = β + (π / 2) * (1 + Real.cos (π * (t - t₁) / (t₂ - t₁))) := by rfl

/-- Angular velocity of `swapRotAngle` on $[t_1, t_2]$. -/
noncomputable def swapRotAngleDeriv (t₁ t₂ t : ℝ) : ℝ :=
  -(π ^ 2 / (2 * (t₂ - t₁))) * Real.sin (π * (t - t₁) / (t₂ - t₁))

theorem swapRotAngleDeriv_def (t₁ t₂ t : ℝ) :
    swapRotAngleDeriv t₁ t₂ t =
      -(π ^ 2 / (2 * (t₂ - t₁))) * Real.sin (π * (t - t₁) / (t₂ - t₁)) := by rfl

@[simp]
theorem swapRotAngle_at_start (t₁ t₂ β : ℝ) : swapRotAngle t₁ t₂ β t₁ = β + π := by
  rw [swapRotAngle_def, sub_self, mul_zero, zero_div, Real.cos_zero]; ring

theorem swapRotAngle_at_end {t₁ t₂ : ℝ} (ht : t₁ < t₂) (β : ℝ) :
    swapRotAngle t₁ t₂ β t₂ = β := by
  have hne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr ht.ne'
  rw [swapRotAngle_def, mul_div_cancel_right₀ π hne, Real.cos_pi]; ring

@[simp]
theorem swapRotAngleDeriv_at_start (t₁ t₂ : ℝ) : swapRotAngleDeriv t₁ t₂ t₁ = 0 := by
  simp [swapRotAngleDeriv]

theorem swapRotAngleDeriv_at_end {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    swapRotAngleDeriv t₁ t₂ t₂ = 0 := by
  have hne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr ht.ne'
  rw [swapRotAngleDeriv_def, mul_div_cancel_right₀ π hne, Real.sin_pi, mul_zero]

/-- Exact derivative of the finite-time swapping angle `swapRotAngle`. -/
theorem hasDerivAt_swapRotAngle (t₁ t₂ β t : ℝ) :
    HasDerivAt (swapRotAngle t₁ t₂ β) (swapRotAngleDeriv t₁ t₂ t) t := by
  have hlin : HasDerivAt (fun s ↦ π * (s - t₁) / (t₂ - t₁)) (π / (t₂ - t₁)) t := by
    have h1 : HasDerivAt (fun s ↦ π * (s - t₁)) π t := by
      simpa using ((hasDerivAt_id t).sub_const t₁).const_mul π
    exact h1.div_const (t₂ - t₁)
  have hcos : HasDerivAt (fun s ↦ Real.cos (π * (s - t₁) / (t₂ - t₁)))
      (-Real.sin (π * (t - t₁) / (t₂ - t₁)) * (π / (t₂ - t₁))) t := hlin.cos
  have hfn : swapRotAngle t₁ t₂ β =
      fun s ↦ β + (π / 2) * (1 + Real.cos (π * (s - t₁) / (t₂ - t₁))) := rfl
  rw [hfn]
  exact ((hasDerivAt_const t β).add
    (((hasDerivAt_const t (1 : ℝ)).add hcos).const_mul (π / 2))).congr_deriv (by
      simp only [swapRotAngleDeriv_def]
      by_cases h : t₂ - t₁ = 0
      · simp [h]
      · field_simp [h]; ring)

/-- Continuity of `swapRotAngle` on $\mathbb{R}$. -/
theorem continuous_swapRotAngle (t₁ t₂ β : ℝ) : Continuous (swapRotAngle t₁ t₂ β) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_swapRotAngle t₁ t₂ β t).continuousAt

/-- At both endpoints $t_1$ and $t_2$ of the finite-time swap, the two-robot Phase 2 velocity
vanishes identically (robots start and finish at rest). -/
theorem twoRobotRotVel_swap_endpoints (Ds : ℝ) {t₁ t₂ : ℝ} (ht : t₁ < t₂) (β : ℝ) (i : Fin 2) :
    twoRobotRotVel Ds (swapRotAngle t₁ t₂ β) (swapRotAngleDeriv t₁ t₂) t₁ i = 0 ∧
      twoRobotRotVel Ds (swapRotAngle t₁ t₂ β) (swapRotAngleDeriv t₁ t₂) t₂ i = 0 := by
  fin_cases i <;>
    simp [twoRobotRotVel, swapRotAngleDeriv_at_start, swapRotAngleDeriv_at_end ht]

/-- At both endpoints $t_1$ and $t_2$ of the finite-time swap, the three-robot Category A Phase 2
velocity vanishes identically. -/
theorem threeRobotRotVel_swap_endpoints (Ds : ℝ) {t₁ t₂ : ℝ} (ht : t₁ < t₂) (β : ℝ) (i : Fin 3) :
    threeRobotRotVel Ds (swapRotAngle t₁ t₂ β) (swapRotAngleDeriv t₁ t₂) t₁ i = 0 ∧
      threeRobotRotVel Ds (swapRotAngle t₁ t₂ β) (swapRotAngleDeriv t₁ t₂) t₂ i = 0 := by
  simp [threeRobotRotVel, swapRotAngleDeriv_at_start, swapRotAngleDeriv_at_end ht]

/-- At the end of the finite-time two-robot swap ($t = t_2$), the robots have swapped their exact
initial positions whenever $\Delta\boldsymbol{p}_{21}(t_1) = D_s\hat{\boldsymbol{e}}_{\beta + \pi}$.
-/
theorem twoRobotRotConfig_swap_end_eq_swapped {Ds t₁ t₂ β : ℝ} (ht : t₁ < t₂) {q : Fin 2 → Vec2}
    (hrel : relPos (q 1) (q 0) = Ds • unitDir (β + π)) :
    twoRobotRotConfig ((1 / 2 : ℝ) • (q 0 + q 1)) Ds (swapRotAngle t₁ t₂ β) t₂ 0 = q 1 ∧
      twoRobotRotConfig ((1 / 2 : ℝ) • (q 0 + q 1)) Ds (swapRotAngle t₁ t₂ β) t₂ 1 = q 0 := by
  rw [unitDir_add_pi, smul_neg] at hrel
  have hrel' : Ds • unitDir β = -(q 1 - q 0) := by
    rw [← relPos_def, hrel, neg_neg]
  have hhalf : (Ds / 2) • unitDir β = (1 / 2 : ℝ) • (q 0 - q 1) := by
    rw [show (Ds / 2) • unitDir β = (1 / 2 : ℝ) • (Ds • unitDir β) by
      rw [smul_smul]; ring_nf, hrel', neg_sub]
  constructor
  · rw [twoRobotRotConfig_zero, swapRotAngle_at_end ht, hhalf]
    apply Vec2.ext <;> (simp; ring)
  · rw [twoRobotRotConfig_one, swapRotAngle_at_end ht, hhalf]
    apply Vec2.ext <;> (simp; ring)

/-! ## 3. Phase 3: Proportional Goal Convergence and Rotated Coordinates
(`\label{finalthm_appendix}`) -/

/-- Phase 3 closed-loop trajectory under proportional nominal control
$\dot{\boldsymbol{p}}_i = -k_p(\boldsymbol{p}_i - \boldsymbol{p}_{d_i})$ initialized at
$\boldsymbol{p}(t_2) = \boldsymbol{p}_{t_2}$. -/
noncomputable def resPhase3Config {N : ℕ} (kp : ℝ) (pd p_t₂ : Fin N → Vec2) (t₂ t : ℝ)
    (i : Fin N) : Vec2 :=
  pd i + Real.exp (-kp * (t - t₂)) • (p_t₂ i - pd i)

theorem resPhase3Config_def {N : ℕ} (kp : ℝ) (pd p_t₂ : Fin N → Vec2) (t₂ t : ℝ) (i : Fin N) :
    resPhase3Config kp pd p_t₂ t₂ t i =
      pd i + Real.exp (-kp * (t - t₂)) • (p_t₂ i - pd i) := by rfl

@[simp]
theorem resPhase3Config_at_start {N : ℕ} (kp : ℝ) (pd p_t₂ : Fin N → Vec2) (t₂ : ℝ) (i : Fin N) :
    resPhase3Config kp pd p_t₂ t₂ t₂ i = p_t₂ i := by
  simp [resPhase3Config]

theorem resPhase3Config_sub_goal {N : ℕ} (kp : ℝ) (pd p_t₂ : Fin N → Vec2) (t₂ t : ℝ)
    (i : Fin N) :
    resPhase3Config kp pd p_t₂ t₂ t i - pd i =
      Real.exp (-kp * (t - t₂)) • (p_t₂ i - pd i) := by
  rw [resPhase3Config_def]; abel

/-- Exponential decay of individual goal tracking error in Phase 3:
$\|\boldsymbol{p}_i(t) - \boldsymbol{p}_{d_i}\| =
e^{-k_p(t - t_2)}\|\boldsymbol{p}_i(t_2) - \boldsymbol{p}_{d_i}\|$. -/
theorem norm_resPhase3Config_sub_goal {N : ℕ} (kp : ℝ) (pd p_t₂ : Fin N → Vec2) (t₂ t : ℝ)
    (i : Fin N) :
    ‖resPhase3Config kp pd p_t₂ t₂ t i - pd i‖ =
      Real.exp (-kp * (t - t₂)) * ‖p_t₂ i - pd i‖ := by
  rw [resPhase3Config_sub_goal, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- Phase 3 individual single-integrator ODE
$\dot{\boldsymbol{p}}_i(t) = \hat{\boldsymbol{u}}_i(\boldsymbol{p}_i(t)) =
-k_p(\boldsymbol{p}_i(t) - \boldsymbol{p}_{d_i})$. -/
theorem hasDerivAt_resPhase3Config {N : ℕ} (kp : ℝ) (pd p_t₂ : Fin N → Vec2) (t₂ t : ℝ)
    (i : Fin N) :
    HasDerivAt (fun s ↦ resPhase3Config kp pd p_t₂ t₂ s i)
      (nominalControl kp (pd i) (resPhase3Config kp pd p_t₂ t₂ t i)) t := by
  have hlin : HasDerivAt (fun s ↦ -kp * (s - t₂)) (-kp) t := by
    simpa using ((hasDerivAt_id t).sub_const t₂).const_mul (-kp)
  have hexp : HasDerivAt (fun s ↦ Real.exp (-kp * (s - t₂)))
      (Real.exp (-kp * (t - t₂)) * (-kp)) t := hlin.exp
  have hfn : (fun s ↦ resPhase3Config kp pd p_t₂ t₂ s i) =
      fun s ↦ pd i + Real.exp (-kp * (s - t₂)) • (p_t₂ i - pd i) := rfl
  rw [hfn]
  exact ((hasDerivAt_const t (pd i)).add (hexp.smul_const (p_t₂ i - pd i))).congr_deriv (by
    rw [zero_add, nominalControl_def, resPhase3Config_sub_goal, smul_smul, mul_comm])

/-- Continuity of Phase 3 trajectories on $\mathbb{R}$. -/
theorem continuous_resPhase3Config {N : ℕ} (kp : ℝ) (pd p_t₂ : Fin N → Vec2) (t₂ : ℝ)
    (i : Fin N) :
    Continuous (fun s ↦ resPhase3Config kp pd p_t₂ t₂ s i) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_resPhase3Config kp pd p_t₂ t₂ t i).continuousAt

/-- Closed-form pairwise relative position evolution in Phase 3. -/
theorem resPhase3Config_relPos {N : ℕ} (kp : ℝ) (pd p_t₂ : Fin N → Vec2) (t₂ t : ℝ)
    (i j : Fin N) :
    relPos (resPhase3Config kp pd p_t₂ t₂ t i) (resPhase3Config kp pd p_t₂ t₂ t j) =
      relPos (pd i) (pd j) +
        Real.exp (-kp * (t - t₂)) • (relPos (p_t₂ i) (p_t₂ j) - relPos (pd i) (pd j)) := by
  rw [relPos_def, relPos_def, relPos_def, resPhase3Config_def, resPhase3Config_def]
  apply Vec2.ext <;> (simp; ring)

/-- Phase 3 relative position ODE
$\Delta\dot{\boldsymbol{p}}_{ij}(t) = -k_p(\Delta\boldsymbol{p}_{ij}(t) -
\Delta\boldsymbol{p}_{d,ij})$. -/
theorem hasDerivAt_resPhase3Config_relPos {N : ℕ} (kp : ℝ) (pd p_t₂ : Fin N → Vec2) (t₂ t : ℝ)
    (i j : Fin N) :
    HasDerivAt
      (fun s ↦ relPos (resPhase3Config kp pd p_t₂ t₂ s i) (resPhase3Config kp pd p_t₂ t₂ s j))
      (-kp • (relPos (resPhase3Config kp pd p_t₂ t₂ t i) (resPhase3Config kp pd p_t₂ t₂ t j) -
        relPos (pd i) (pd j))) t := by
  have hi := hasDerivAt_resPhase3Config kp pd p_t₂ t₂ t i
  have hj := hasDerivAt_resPhase3Config kp pd p_t₂ t₂ t j
  have hfn :
      (fun s ↦ relPos (resPhase3Config kp pd p_t₂ t₂ s i) (resPhase3Config kp pd p_t₂ t₂ s j)) =
      fun s ↦ resPhase3Config kp pd p_t₂ t₂ s i - resPhase3Config kp pd p_t₂ t₂ s j :=
    funext fun _ ↦ relPos_def _ _
  rw [hfn]
  exact (hi.sub hj).congr_deriv (by
    rw [nominalControl_def, nominalControl_def, relPos_def, relPos_def]
    apply Vec2.ext <;> (simp; ring))

/-- Exponential convergence $\boldsymbol{p}_i(t) \to \boldsymbol{p}_{d_i}$ as $t \to \infty$ in
Phase 3 for any positive proportional gain $k_p > 0$. -/
theorem tendsto_resPhase3Config {N : ℕ} {kp : ℝ} (hkp : 0 < kp) (pd p_t₂ : Fin N → Vec2)
    (t₂ : ℝ) (i : Fin N) :
    Tendsto (fun t ↦ resPhase3Config kp pd p_t₂ t₂ t i) atTop (nhds (pd i)) := by
  have harg : Tendsto (fun t ↦ -kp * (t - t₂)) atTop atBot := by
    have hsub : Tendsto (fun t ↦ t - t₂) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hkp) hsub
  have hexp : Tendsto (fun t ↦ Real.exp (-kp * (t - t₂))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp harg
  simpa only [resPhase3Config_def, zero_smul, add_zero] using
    tendsto_const_nhds.add (hexp.smul_const (p_t₂ i - pd i))

/-- Rotated Phase 3 relative position vector
$\Delta\tilde{\boldsymbol{p}}_{21}(t) = R_{-\beta}\Delta\boldsymbol{p}_{21}(t)$. -/
noncomputable def resPhase3RotRelPos (kp β : ℝ) (pd p_t₂ : Fin 2 → Vec2) (t₂ t : ℝ) : Vec2 :=
  rot2D (-β) (relPos (resPhase3Config kp pd p_t₂ t₂ t 1) (resPhase3Config kp pd p_t₂ t₂ t 0))

theorem resPhase3RotRelPos_def (kp β : ℝ) (pd p_t₂ : Fin 2 → Vec2) (t₂ t : ℝ) :
    resPhase3RotRelPos kp β pd p_t₂ t₂ t =
      rot2D (-β) (relPos (resPhase3Config kp pd p_t₂ t₂ t 1)
        (resPhase3Config kp pd p_t₂ t₂ t 0)) := by rfl

/-- Rotated goal relative position $R_{-\beta}\Delta\boldsymbol{p}_{d,21} = (D_G, 0)$. -/
theorem rot2D_neg_goal_relPos {DG β : ℝ} {pd : Fin 2 → Vec2}
    (hpd : relPos (pd 1) (pd 0) = DG • unitDir β) :
    rot2D (-β) (relPos (pd 1) (pd 0)) = vec2 DG 0 := by
  rw [hpd, rot2D_smul, rot2D_neg_self_unitDir, vec2_smul, mul_one, mul_zero]

/-- Initial condition in rotated coordinates:
$\Delta\tilde{\boldsymbol{p}}_{21}(t_2) = (D_s, 0)$. -/
theorem resPhase3RotRelPos_at_start (kp : ℝ) {Ds β : ℝ} {pd p_t₂ : Fin 2 → Vec2} (t₂ : ℝ)
    (hpt2 : relPos (p_t₂ 1) (p_t₂ 0) = Ds • unitDir β) :
    resPhase3RotRelPos kp β pd p_t₂ t₂ t₂ = vec2 Ds 0 := by
  rw [resPhase3RotRelPos_def, resPhase3Config_at_start, resPhase3Config_at_start, hpt2,
    rot2D_smul, rot2D_neg_self_unitDir, vec2_smul, mul_one, mul_zero]

/-- Rotated coordinate ODE
$\Delta\dot{\tilde{\boldsymbol{p}}}_{21} = -k_p(\Delta\tilde{\boldsymbol{p}}_{21} - (D_G, 0))$. -/
theorem hasDerivAt_resPhase3RotRelPos (kp : ℝ) {DG β : ℝ} {pd p_t₂ : Fin 2 → Vec2} (t₂ t : ℝ)
    (hpd : relPos (pd 1) (pd 0) = DG • unitDir β) :
    HasDerivAt (resPhase3RotRelPos kp β pd p_t₂ t₂)
      (-kp • (resPhase3RotRelPos kp β pd p_t₂ t₂ t - vec2 DG 0)) t := by
  have hrel := hasDerivAt_resPhase3Config_relPos kp pd p_t₂ t₂ t 1 0
  have hrot := hasDerivAt_rot2D (-β) hrel
  refine hrot.congr_deriv ?_
  rw [rot2D_smul, rot2D_sub, rot2D_neg_goal_relPos hpd, resPhase3RotRelPos_def]

/-- Uniqueness of the zero solution for the scalar homogeneous ODE $\dot{y}(t) = -k_p y(t)$ with
$y(t_2) = 0$. -/
theorem eq_zero_of_hasDerivAt_neg_mul {kp t₂ : ℝ} {y : ℝ → ℝ} (hy0 : y t₂ = 0)
    (hdy : ∀ t : ℝ, HasDerivAt y (-kp * y t) t) (t : ℝ) : y t = 0 := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (kp * s) * y s
  have hdg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun u ↦ Real.exp (kp * u)) (Real.exp (kp * s) * kp) s :=
      (by simpa using (hasDerivAt_id s).const_mul kp : HasDerivAt (fun u ↦ kp * u) kp s).exp
    exact (hexp.mul (hdy s)).congr_deriv (by ring)
  have hg_const : g t = g t₂ := is_const_of_deriv_eq_zero
    (fun s ↦ (hdg s).differentiableAt) (fun s ↦ (hdg s).deriv) t t₂
  dsimp [g] at hg_const
  rw [hy0, mul_zero] at hg_const
  exact (mul_eq_zero.mp hg_const).resolve_left (Real.exp_pos _).ne'

/-- Closed-form rotated Phase 3 relative position
$\Delta\tilde{\boldsymbol{p}}_{21}(t) = (D_G + (D_s - D_G)e^{-k_p(t - t_2)}, 0)$. -/
theorem resPhase3RotRelPos_eq (kp : ℝ) {Ds DG β : ℝ} {pd p_t₂ : Fin 2 → Vec2} (t₂ t : ℝ)
    (hpd : relPos (pd 1) (pd 0) = DG • unitDir β)
    (hpt2 : relPos (p_t₂ 1) (p_t₂ 0) = Ds • unitDir β) :
    resPhase3RotRelPos kp β pd p_t₂ t₂ t =
      vec2 (DG + (Ds - DG) * Real.exp (-kp * (t - t₂))) 0 := by
  rw [resPhase3RotRelPos_def, resPhase3Config_relPos, rot2D_add, rot2D_smul, rot2D_sub,
    rot2D_neg_goal_relPos hpd, hpt2, rot2D_smul, rot2D_neg_self_unitDir]
  apply Vec2.ext <;> simp; ring

/-- Explicit horizontal coordinate of $\Delta\tilde{\boldsymbol{p}}_{21}(t)$ in Phase 3:
$\Delta\tilde{p}_{21}^x(t) = D_G + (D_s - D_G)e^{-k_p(t - t_2)}$. -/
theorem resPhase3RotRelPos_apply_zero (kp : ℝ) {Ds DG β : ℝ} {pd p_t₂ : Fin 2 → Vec2} (t₂ t : ℝ)
    (hpd : relPos (pd 1) (pd 0) = DG • unitDir β)
    (hpt2 : relPos (p_t₂ 1) (p_t₂ 0) = Ds • unitDir β) :
    resPhase3RotRelPos kp β pd p_t₂ t₂ t 0 = DG + (Ds - DG) * Real.exp (-kp * (t - t₂)) := by
  rw [resPhase3RotRelPos_eq kp t₂ t hpd hpt2, vec2_apply_zero]

/-- Vanishing transverse coordinate of $\Delta\tilde{\boldsymbol{p}}_{21}(t)$ in Phase 3:
$\Delta\tilde{p}_{21}^y(t) = 0$ for all $t$. -/
theorem resPhase3RotRelPos_apply_one (kp : ℝ) {Ds DG β : ℝ} {pd p_t₂ : Fin 2 → Vec2} (t₂ t : ℝ)
    (hpd : relPos (pd 1) (pd 0) = DG • unitDir β)
    (hpt2 : relPos (p_t₂ 1) (p_t₂ 0) = Ds • unitDir β) :
    resPhase3RotRelPos kp β pd p_t₂ t₂ t 1 = 0 := by
  rw [resPhase3RotRelPos_eq kp t₂ t hpd hpt2, vec2_apply_one]

theorem norm_vec2_zero_y (x : ℝ) : ‖vec2 x 0‖ = |x| := by
  have hsq : ‖vec2 x 0‖ ^ 2 = |x| ^ 2 := by
    rw [norm_sq_vec2_mk, sq_abs]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg x)).mp hsq

/-- Closed-form Phase 3 inter-robot distance formula
$\|\Delta\boldsymbol{p}_{12}(t)\| = D_G + (D_s - D_G)e^{-k_p(t - t_2)}$ for all $t \ge t_2$. -/
theorem resPhase3Config_norm_relPos {kp Ds DG β : ℝ} {pd p_t₂ : Fin 2 → Vec2} {t₂ t : ℝ}
    (hkp : 0 ≤ kp) (hDs : 0 ≤ Ds) (hsep : Ds ≤ DG)
    (hpd : relPos (pd 1) (pd 0) = DG • unitDir β)
    (hpt2 : relPos (p_t₂ 1) (p_t₂ 0) = Ds • unitDir β) (ht : t₂ ≤ t) :
    ‖relPos (resPhase3Config kp pd p_t₂ t₂ t 0) (resPhase3Config kp pd p_t₂ t₂ t 1)‖ =
      DG + (Ds - DG) * Real.exp (-kp * (t - t₂)) := by
  have hexp_le : Real.exp (-kp * (t - t₂)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hx_nonneg : 0 ≤ DG + (Ds - DG) * Real.exp (-kp * (t - t₂)) := by nlinarith
  calc ‖relPos (resPhase3Config kp pd p_t₂ t₂ t 0) (resPhase3Config kp pd p_t₂ t₂ t 1)‖
      = ‖relPos (resPhase3Config kp pd p_t₂ t₂ t 1) (resPhase3Config kp pd p_t₂ t₂ t 0)‖ :=
        norm_relPos_comm _ _
    _ = ‖resPhase3RotRelPos kp β pd p_t₂ t₂ t‖ := by
        rw [resPhase3RotRelPos_def, norm_rot2D]
    _ = ‖vec2 (DG + (Ds - DG) * Real.exp (-kp * (t - t₂))) 0‖ := by
        rw [resPhase3RotRelPos_eq kp t₂ t hpd hpt2]
    _ = |DG + (Ds - DG) * Real.exp (-kp * (t - t₂))| := norm_vec2_zero_y _
    _ = DG + (Ds - DG) * Real.exp (-kp * (t - t₂)) := abs_of_nonneg hx_nonneg

/-- Exact positive time derivative of the inter-robot distance in Phase 3:
$\frac{d}{dt}\|\Delta\boldsymbol{p}_{12}(t)\| = -k_p(D_s - D_G)e^{-k_p(t - t_2)} > 0$ for all
$t \ge t_2$ when $D_s < D_G$ and $k_p > 0$. -/
theorem hasDerivAt_resPhase3Config_norm_relPos {kp Ds DG β : ℝ} {pd p_t₂ : Fin 2 → Vec2}
    {t₂ t : ℝ} (hkp : 0 < kp) (hDs : 0 < Ds) (hsep : Ds < DG)
    (hpd : relPos (pd 1) (pd 0) = DG • unitDir β)
    (hpt2 : relPos (p_t₂ 1) (p_t₂ 0) = Ds • unitDir β) (ht : t₂ ≤ t) :
    HasDerivAt
      (fun s ↦ ‖relPos (resPhase3Config kp pd p_t₂ t₂ s 0)
        (resPhase3Config kp pd p_t₂ t₂ s 1)‖)
      (-kp * (Ds - DG) * Real.exp (-kp * (t - t₂))) t ∧
      0 < -kp * (Ds - DG) * Real.exp (-kp * (t - t₂)) := by
  let x : ℝ → ℝ := fun s ↦ DG + (Ds - DG) * Real.exp (-kp * (s - t₂))
  have hx_deriv : HasDerivAt x (-kp * (Ds - DG) * Real.exp (-kp * (t - t₂))) t := by
    have hlin : HasDerivAt (fun s ↦ -kp * (s - t₂)) (-kp) t := by
      simpa using ((hasDerivAt_id t).sub_const t₂).const_mul (-kp)
    have hexp : HasDerivAt (fun s ↦ Real.exp (-kp * (s - t₂)))
        (Real.exp (-kp * (t - t₂)) * (-kp)) t := hlin.exp
    exact ((hasDerivAt_const t DG).add (hexp.const_mul (Ds - DG))).congr_deriv (by ring)
  have hx_pos_t : 0 < x t := by
    have hexp_le : Real.exp (-kp * (t - t₂)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    dsimp [x]; nlinarith
  have hev_pos : ∀ᶠ s in 𝓝 t, 0 < x s :=
    hx_deriv.continuousAt.eventually (lt_mem_nhds hx_pos_t)
  have hev_eq :
      (fun s ↦ ‖relPos (resPhase3Config kp pd p_t₂ t₂ s 0)
        (resPhase3Config kp pd p_t₂ t₂ s 1)‖) =ᶠ[𝓝 t] x := by
    filter_upwards [hev_pos] with s hs
    calc ‖relPos (resPhase3Config kp pd p_t₂ t₂ s 0) (resPhase3Config kp pd p_t₂ t₂ s 1)‖
        = ‖relPos (resPhase3Config kp pd p_t₂ t₂ s 1) (resPhase3Config kp pd p_t₂ t₂ s 0)‖ :=
          norm_relPos_comm _ _
      _ = ‖resPhase3RotRelPos kp β pd p_t₂ t₂ s‖ := by
          rw [resPhase3RotRelPos_def, norm_rot2D]
      _ = |x s| := by rw [resPhase3RotRelPos_eq kp t₂ s hpd hpt2, norm_vec2_zero_y]
      _ = x s := abs_of_pos hs
  refine ⟨hx_deriv.congr_of_eventuallyEq hev_eq, ?_⟩
  have hexp_pos : 0 < Real.exp (-kp * (t - t₂)) := Real.exp_pos _
  have hneg : 0 < -kp * (Ds - DG) := by nlinarith
  exact mul_pos hneg hexp_pos

/-- Strict monotonicity of the inter-robot distance $\|\Delta\boldsymbol{p}_{12}(t)\|$ on
$[t_2, \infty)$ during Phase 3 under $D_s < D_G$ and $k_p > 0$. -/
theorem resPhase3Config_norm_relPos_strictMonoOn {kp Ds DG β : ℝ} {pd p_t₂ : Fin 2 → Vec2}
    (t₂ : ℝ) (hkp : 0 < kp) (hDs : 0 ≤ Ds) (hsep : Ds < DG)
    (hpd : relPos (pd 1) (pd 0) = DG • unitDir β)
    (hpt2 : relPos (p_t₂ 1) (p_t₂ 0) = Ds • unitDir β) :
    StrictMonoOn
      (fun t ↦ ‖relPos (resPhase3Config kp pd p_t₂ t₂ t 0)
        (resPhase3Config kp pd p_t₂ t₂ t 1)‖)
      (Ici t₂) := by
  intro a ha b hb hab
  dsimp only
  rw [resPhase3Config_norm_relPos hkp.le hDs hsep.le hpd hpt2 ha,
    resPhase3Config_norm_relPos hkp.le hDs hsep.le hpd hpt2 hb]
  have hexp : Real.exp (-kp * (b - t₂)) < Real.exp (-kp * (a - t₂)) := by
    rw [Real.exp_lt_exp]; nlinarith
  nlinarith

/-- Forward safety in Phase 3: $h_{12}(t) \ge 0$ for all $t \ge t_2$, and strictly $h_{12}(t) > 0$
for all $t > t_2$. -/
theorem resPhase3Config_safetyIndex_nonneg {kp Ds DG β : ℝ} {pd p_t₂ : Fin 2 → Vec2} {t₂ t : ℝ}
    (hkp : 0 < kp) (hDs : 0 ≤ Ds) (hsep : Ds < DG)
    (hpd : relPos (pd 1) (pd 0) = DG • unitDir β)
    (hpt2 : relPos (p_t₂ 1) (p_t₂ 0) = Ds • unitDir β) (ht : t₂ ≤ t) :
    0 ≤ safetyIndex Ds (resPhase3Config kp pd p_t₂ t₂ t 0)
      (resPhase3Config kp pd p_t₂ t₂ t 1) := by
  rw [safetyIndex_nonneg_iff hDs, resPhase3Config_norm_relPos hkp.le hDs hsep.le hpd hpt2 ht]
  have hexp_le : Real.exp (-kp * (t - t₂)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  nlinarith

/-- Strict safety margin in Phase 3 for all $t > t_2$: $h_{12}(t) > 0$ and
$\|\Delta\boldsymbol{p}_{12}(t)\| > D_s$. -/
theorem resPhase3Config_safetyIndex_pos {kp Ds DG β : ℝ} {pd p_t₂ : Fin 2 → Vec2} {t₂ t : ℝ}
    (hkp : 0 < kp) (hDs : 0 ≤ Ds) (hsep : Ds < DG)
    (hpd : relPos (pd 1) (pd 0) = DG • unitDir β)
    (hpt2 : relPos (p_t₂ 1) (p_t₂ 0) = Ds • unitDir β) (ht : t₂ < t) :
    0 < safetyIndex Ds (resPhase3Config kp pd p_t₂ t₂ t 0)
      (resPhase3Config kp pd p_t₂ t₂ t 1) := by
  rw [safetyIndex_pos_iff hDs, resPhase3Config_norm_relPos hkp.le hDs hsep.le hpd hpt2 ht.le]
  have hexp_lt : Real.exp (-kp * (t - t₂)) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith
  nlinarith

/-- No deadlock relapse in Phase 3: for every $t \ge t_2$ (including the switching instant
$t = t_2$), the Phase 3 configuration lies strictly outside `systemDeadlockSet`. -/
theorem resPhase3Config_not_mem_systemDeadlockSet {γ kp Ds DG β : ℝ} {pd p_t₂ : Fin 2 → Vec2}
    {t₂ t : ℝ} (hγ : 0 < γ) (hkp : 0 < kp) (hDs : 0 < Ds) (hsep : Ds < DG)
    (hpd : relPos (pd 1) (pd 0) = DG • unitDir β)
    (hpt2 : relPos (p_t₂ 1) (p_t₂ 0) = Ds • unitDir β) (ht : t₂ ≤ t) :
    resPhase3Config kp pd p_t₂ t₂ t ∉ systemDeadlockSet γ Ds ![kp, kp] pd := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have hfn : resPhase3Config kp pd p_t₂ t₂ t₂ = p_t₂ := by
      funext i; exact resPhase3Config_at_start kp pd p_t₂ t₂ i
    rw [hfn]
    exact not_mem_systemDeadlockSet_of_aligned hγ hDs (by simpa using hkp) (by simpa using hkp)
      hsep hpd hpt2
  · intro hdead
    have hnorm_eq :=
      (twoRobot_deadlock_norm_eq_Ds hγ hDs.le (by simpa using hkp.ne') hdead).1
    have hnorm_gt : Ds < ‖relPos (resPhase3Config kp pd p_t₂ t₂ t 0)
        (resPhase3Config kp pd p_t₂ t₂ t 1)‖ :=
      (safetyIndex_pos_iff hDs.le).mp
        (resPhase3Config_safetyIndex_pos hkp hDs.le hsep hpd hpt2 hlt)
    linarith

end Papers.arxiv_2206_01781
