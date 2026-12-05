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

public import Papers.arxiv_2206_01781.TwoRobotPhases
import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Two-Robot Phase 3 Dynamics, Global Closed-Loop Flow, and Deadlock Theorem

Formalizes Phase 3 and Theorem 1 (`\label{tworobottheorem}`, `\label{phasethreedynamics}`,
`\label{relativedynamicsphase3}`, `\label{lemma4}`, `\label{lemma4_appendix}`,
`\label{dtsolution2}`) of Jaskaran Grover, Changliu Liu, and Katia Sycara, *"The Before, During
and After of Multi-Robot Deadlock"* (`arXiv:2206.01781v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2206.01781».singleConstraintControl_collinear_robot1`,
  `Papers.«arxiv-2206.01781».singleConstraintControl_collinear_robot2`,
  `Papers.«arxiv-2206.01781».collinearConfig_mem_systemDeadlockSet`: closed-form 1D collinear
  single-constraint CBF-QP laws and system-deadlock membership.
- `Papers.«arxiv-2206.01781».twoRobotPhase3Dist`, `Papers.«arxiv-2206.01781».twoRobotPhase3Pos1`,
  `Papers.«arxiv-2206.01781».twoRobotPhase3Pos2`, `Papers.«arxiv-2206.01781».twoRobotPhase3Config`,
  `Papers.«arxiv-2206.01781».isCBFQPOptimal_twoRobotPhase3`,
  `Papers.«arxiv-2206.01781».twoRobotPhase3_deadlock_limit`,
  `Papers.«arxiv-2206.01781».twoRobot_lemma4`: Phase 3 trajectories, CBF-QP optimality, and
  asymptotic convergence to `systemDeadlockSet`.
- `Papers.«arxiv-2206.01781».twoRobotClosedLoopPos1`,
  `Papers.«arxiv-2206.01781».twoRobotClosedLoopPos2`,
  `Papers.«arxiv-2206.01781».twoRobotClosedLoopConfig`,
  `Papers.«arxiv-2206.01781».twoRobot_theorem1`,
  `Papers.«arxiv-2206.01781».twoRobot_theorem1_nonvacuous`: unconditional global closed-loop
  collinear CBF-QP flow, global convergence to `systemDeadlockSet` under the standing assumptions
  of Theorem 1 alone, and a concrete numerical non-vacuity witness.

## Source correspondence

- Section 4.1: `\label{tworobottheorem}`, `\label{phasethreedynamics}`,
  `\label{relativedynamicsphase3}`, `\label{lemma4}`, `\label{ass2}`.
- Appendix A.1: `\label{lemma4_appendix}`, `\label{dtsolution2}`.
-/

public section

open Filter Finset Real Set
open scoped NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2206_01781

/-! ## 1. Collinear Single-Constraint Control and Deadlock Membership -/

/-- Closed-form collinear single-constraint CBF-QP control for robot 1 when $s_1 < s_2$. -/
theorem singleConstraintControl_collinear_robot1 (γ Ds : ℝ) (p₀ : Vec2)
    {DG₁ kp₁ α s₁ s₂ : ℝ} (hs : s₁ < s₂) :
    singleConstraintControl γ Ds (p₀ + s₁ • unitDir α) (p₀ + s₂ • unitDir α)
        (nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (p₀ + s₁ • unitDir α)) =
      (min (kp₁ * (DG₁ - s₁)) (γ * ((s₂ - s₁) ^ 2 - Ds ^ 2) / (4 * (s₂ - s₁)))) •
        unitDir α := by
  have hD : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr hs.ne'
  have hu : nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (p₀ + s₁ • unitDir α) =
      (kp₁ * (DG₁ - s₁)) • unitDir α := by
    rw [nominalControl_def, twoRobotGoal1_def, twoRobotInitPos1_def]
    apply Vec2.ext <;> simp <;> ring
  have hrel : relPos (p₀ + s₂ • unitDir α) (p₀ + s₁ • unitDir α) = (s₂ - s₁) • unitDir α := by
    rw [relPos_def]; apply Vec2.ext <;> simp <;> ring
  have hcbf : cbfConstraintVec (p₀ + s₁ • unitDir α) (p₀ + s₂ • unitDir α) =
      (s₂ - s₁) • unitDir α := by rw [cbfConstraintVec_eq_sub, ← relPos_def, hrel]
  have hflag : feasibilityFlag γ Ds (p₀ + s₁ • unitDir α) (p₀ + s₂ • unitDir α)
      (nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (p₀ + s₁ • unitDir α)) =
      (s₂ - s₁) * (kp₁ * (DG₁ - s₁) - γ * ((s₂ - s₁) ^ 2 - Ds ^ 2) / (4 * (s₂ - s₁))) := by
    rw [feasibilityFlag_collinear_robot1, twoRobotQuadraticFlag_def]; field_simp [hD]; ring
  rcases lt_or_ge (feasibilityFlag γ Ds (p₀ + s₁ • unitDir α) (p₀ + s₂ • unitDir α)
      (nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (p₀ + s₁ • unitDir α))) 0 with hlt | hge
  · have hmul : (s₂ - s₁) * (kp₁ * (DG₁ - s₁) -
        γ * ((s₂ - s₁) ^ 2 - Ds ^ 2) / (4 * (s₂ - s₁))) < 0 := hflag ▸ hlt
    have hdiff : kp₁ * (DG₁ - s₁) - γ * ((s₂ - s₁) ^ 2 - Ds ^ 2) / (4 * (s₂ - s₁)) < 0 := by
      by_contra hnn; exact hmul.not_ge (mul_nonneg (sub_pos.mpr hs).le (not_lt.mp hnn))
    rw [singleConstraintControl_of_neg hlt, hu, min_eq_left (sub_lt_zero.mp hdiff).le]
  · have hmul : 0 ≤ (s₂ - s₁) * (kp₁ * (DG₁ - s₁) -
        γ * ((s₂ - s₁) ^ 2 - Ds ^ 2) / (4 * (s₂ - s₁))) := hflag ▸ hge
    have hdiff : 0 ≤ kp₁ * (DG₁ - s₁) - γ * ((s₂ - s₁) ^ 2 - Ds ^ 2) / (4 * (s₂ - s₁)) := by
      by_contra hlt; exact hmul.not_gt (mul_neg_of_pos_of_neg (sub_pos.mpr hs) (not_le.mp hlt))
    rw [singleConstraintControl_eq_add_perp_par hge]
    by_cases hDG₁ : DG₁ = 0
    · subst hDG₁
      have hperp : twoRobotActivePerpVel (p₀ + s₁ • unitDir α) (p₀ + s₂ • unitDir α)
          (nominalControl kp₁ (twoRobotGoal1 p₀ 0 α) (p₀ + s₁ • unitDir α)) = 0 := by
        rw [twoRobotActivePerpVel_def, hcbf, hu, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, inner_unitDir_self, norm_smul_unitDir, sq_abs, smul_smul]
        have hc : (s₂ - s₁) * ((kp₁ * (0 - s₁)) * 1) / (s₂ - s₁) ^ 2 * (s₂ - s₁) =
            kp₁ * (0 - s₁) := by field_simp [hD]
        rw [hc, sub_self]
      rw [hperp, zero_add, twoRobotActiveParVel_eq_of_collinear γ Ds _ _ hD hrel,
        min_eq_right (sub_nonneg.mp hdiff)]
    · have hp1 : p₀ + s₁ • unitDir α =
          twoRobotGoal1 p₀ DG₁ α - (DG₁ * ((DG₁ - s₁) / DG₁)) • unitDir α := by
        rw [mul_div_cancel₀ _ hDG₁, twoRobotGoal1_def, twoRobotInitPos1_def]
        apply Vec2.ext <;> simp <;> ring
      rw [twoRobotActivePerpVel_eq_zero_of_collinear (twoRobotGoal1 p₀ DG₁ α) _ _ hD hp1 hrel,
        zero_add, twoRobotActiveParVel_eq_of_collinear γ Ds _ _ hD hrel,
        min_eq_right (sub_nonneg.mp hdiff)]

/-- Closed-form collinear single-constraint CBF-QP control for robot 2 when $s_1 < s_2$. -/
theorem singleConstraintControl_collinear_robot2 (γ Ds : ℝ) (p₀ : Vec2)
    {Dinit DG₂ kp₂ α s₁ s₂ : ℝ} (hs : s₁ < s₂) :
    singleConstraintControl γ Ds (p₀ + s₂ • unitDir α) (p₀ + s₁ • unitDir α)
        (nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (p₀ + s₂ • unitDir α)) =
      (max (kp₂ * (Dinit - DG₂ - s₂)) (-γ * ((s₂ - s₁) ^ 2 - Ds ^ 2) / (4 * (s₂ - s₁)))) •
        unitDir α := by
  have hD : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr hs.ne'
  have hu : nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (p₀ + s₂ • unitDir α) =
      (kp₂ * (Dinit - DG₂ - s₂)) • unitDir α := by
    rw [nominalControl_def, twoRobotGoal2_def, twoRobotInitPos2_def]
    apply Vec2.ext <;> simp <;> ring
  have hcbf : cbfConstraintVec (p₀ + s₂ • unitDir α) (p₀ + s₁ • unitDir α) =
      -(s₂ - s₁) • unitDir α := by
    rw [cbfConstraintVec_eq_sub]; apply Vec2.ext <;> simp <;> ring
  have hrel : relPos (p₀ + s₂ • unitDir α) (p₀ + s₁ • unitDir α) = (s₂ - s₁) • unitDir α := by
    rw [relPos_def]; apply Vec2.ext <;> simp <;> ring
  have hflag : feasibilityFlag γ Ds (p₀ + s₂ • unitDir α) (p₀ + s₁ • unitDir α)
      (nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (p₀ + s₂ • unitDir α)) =
      (s₂ - s₁) * (-kp₂ * (Dinit - DG₂ - s₂) - γ * ((s₂ - s₁) ^ 2 - Ds ^ 2) / (4 * (s₂ - s₁))) := by
    rw [feasibilityFlag_collinear_robot2, twoRobotQuadraticFlag_def]; field_simp [hD]; ring
  rcases lt_or_ge (feasibilityFlag γ Ds (p₀ + s₂ • unitDir α) (p₀ + s₁ • unitDir α)
      (nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (p₀ + s₂ • unitDir α))) 0 with hlt | hge
  · have hmul : (s₂ - s₁) * (-kp₂ * (Dinit - DG₂ - s₂) -
        γ * ((s₂ - s₁) ^ 2 - Ds ^ 2) / (4 * (s₂ - s₁))) < 0 := hflag ▸ hlt
    have hdiff : -kp₂ * (Dinit - DG₂ - s₂) -
        γ * ((s₂ - s₁) ^ 2 - Ds ^ 2) / (4 * (s₂ - s₁)) < 0 := by
      by_contra hnn; exact hmul.not_ge (mul_nonneg (sub_pos.mpr hs).le (not_lt.mp hnn))
    have hle : -γ * ((s₂ - s₁) ^ 2 - Ds ^ 2) / (4 * (s₂ - s₁)) ≤ kp₂ * (Dinit - DG₂ - s₂) := by
      rw [neg_mul, neg_div]; linarith
    rw [singleConstraintControl_of_neg hlt, hu, max_eq_left hle]
  · have hmul : 0 ≤ (s₂ - s₁) * (-kp₂ * (Dinit - DG₂ - s₂) -
        γ * ((s₂ - s₁) ^ 2 - Ds ^ 2) / (4 * (s₂ - s₁))) := hflag ▸ hge
    have hdiff : 0 ≤ -kp₂ * (Dinit - DG₂ - s₂) -
        γ * ((s₂ - s₁) ^ 2 - Ds ^ 2) / (4 * (s₂ - s₁)) := by
      by_contra hlt; exact hmul.not_gt (mul_neg_of_pos_of_neg (sub_pos.mpr hs) (not_le.mp hlt))
    have hle : kp₂ * (Dinit - DG₂ - s₂) ≤ -γ * ((s₂ - s₁) ^ 2 - Ds ^ 2) / (4 * (s₂ - s₁)) := by
      rw [neg_mul, neg_div]; linarith
    rw [singleConstraintControl_eq_add_perp_par hge, max_eq_right hle]
    have hperp : twoRobotActivePerpVel (p₀ + s₂ • unitDir α) (p₀ + s₁ • unitDir α)
        (nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (p₀ + s₂ • unitDir α)) = 0 := by
      rw [twoRobotActivePerpVel_def, hcbf, hu, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, inner_unitDir_self, norm_smul_unitDir, sq_abs, smul_smul]
      have hc : -(s₂ - s₁) * ((kp₂ * (Dinit - DG₂ - s₂)) * 1) / (-(s₂ - s₁)) ^ 2 *
          (-(s₂ - s₁)) = kp₂ * (Dinit - DG₂ - s₂) := by field_simp [hD]
      rw [hc, sub_self]
    rw [hperp, zero_add, twoRobotActiveParVel_def, hcbf, cbfConstraintBound_def, safetyIndex_def,
      hrel, norm_smul_unitDir, sq_abs, norm_smul_unitDir, sq_abs, smul_smul]
    congr 1; field_simp [hD]

/-- Collinear two-robot deadlock membership: whenever $s_2 - s_1 = D_s$, $0 < D_s$, $\gamma > 0$,
$k_{p_1}, k_{p_2} > 0$, $s_1 < D_{G_1}$, and $D_{\mathrm{init}} - D_{G_2} < s_2$, the
configuration belongs to `systemDeadlockSet`. -/
theorem collinearConfig_mem_systemDeadlockSet (p₀ : Vec2) {γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α s₁ s₂ : ℝ}
    (hγ : 0 < γ) (hDs : 0 < Ds) (hkp₁ : 0 < kp₁) (hkp₂ : 0 < kp₂) (hdist : s₂ - s₁ = Ds)
    (hs₁ : s₁ < DG₁) (hs₂ : Dinit - DG₂ < s₂) :
    (![p₀ + s₁ • unitDir α, p₀ + s₂ • unitDir α] : Fin 2 → Vec2) ∈
      systemDeadlockSet γ Ds ![kp₁, kp₂] (twoRobotGoalConfig p₀ Dinit DG₁ DG₂ α) := by
  rw [mem_systemDeadlockSet_iff_forall_isRobotInDeadlock hγ hDs.le]
  have hs_lt : s₁ < s₂ := by linarith
  have hctrl1 : singleConstraintControl γ Ds (p₀ + s₁ • unitDir α) (p₀ + s₂ • unitDir α)
      (nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (p₀ + s₁ • unitDir α)) = 0 := by
    rw [singleConstraintControl_collinear_robot1 γ Ds p₀ hs_lt, hdist, sub_self, mul_zero,
      zero_div, min_eq_right (mul_pos hkp₁ (sub_pos.mpr hs₁)).le, zero_smul]
  have hctrl2 : singleConstraintControl γ Ds (p₀ + s₂ • unitDir α) (p₀ + s₁ • unitDir α)
      (nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (p₀ + s₂ • unitDir α)) = 0 := by
    rw [singleConstraintControl_collinear_robot2 γ Ds p₀ hs_lt, hdist, sub_self, mul_zero,
      zero_div, max_eq_right (mul_neg_of_pos_of_neg hkp₂ (sub_neg.mpr hs₂)).le, zero_smul]
  have hne01 : p₀ + s₁ • unitDir α ≠ p₀ + s₂ • unitDir α := collinear_pos_ne p₀ hs_lt.ne α
  intro i; rw [isRobotInDeadlock_def]; fin_cases i
  · refine ⟨?_, ?_⟩
    · have hopt := isCBFQPOptimal_two_singleConstraint (γ := γ) (Ds := Ds)
        (p := ![p₀ + s₁ • unitDir α, p₀ + s₂ • unitDir α]) (by decide : (1 : Fin 2) ≠ 0) hne01
        (nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (p₀ + s₁ • unitDir α))
      simpa [hctrl1] using hopt
    · rw [Fin.zero_eta, Matrix.cons_val_zero, twoRobotGoalConfig_zero, twoRobotGoal1_def,
        twoRobotInitPos1_def]
      exact collinear_pos_ne p₀ hs₁.ne α
  · refine ⟨?_, ?_⟩
    · have hopt := isCBFQPOptimal_two_singleConstraint (γ := γ) (Ds := Ds)
        (p := ![p₀ + s₁ • unitDir α, p₀ + s₂ • unitDir α]) (by decide : (0 : Fin 2) ≠ 1)
        hne01.symm (nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (p₀ + s₂ • unitDir α))
      simpa [hctrl2] using hopt
    · rw [Fin.mk_one, Matrix.cons_val_one, twoRobotGoalConfig_one, twoRobotGoal2_def,
        twoRobotInitPos2_def, add_sub_assoc, ← sub_smul]
      exact collinear_pos_ne p₀ (by linarith) α

/-! ## 2. Phase 3 Closed-Form Dynamics, Optimality, and Lemma 4
(`\label{phasethreedynamics}`, `\label{relativedynamicsphase3}`, `\label{lemma4}`,
`\label{lemma4_appendix}`, `\label{dtsolution2}`) -/

/-- Closed-form Phase 3 inter-robot distance solution
$D(t) = \sqrt{(D(t_2)^2 - D_s^2)e^{-\gamma(t - t_2)} + D_s^2}$. -/
noncomputable def twoRobotPhase3Dist (γ Ds t₂ Dt₂ t : ℝ) : ℝ :=
  Real.sqrt ((Dt₂ ^ 2 - Ds ^ 2) * Real.exp (-γ * (t - t₂)) + Ds ^ 2)
theorem twoRobotPhase3Dist_def (γ Ds t₂ Dt₂ t : ℝ) :
    twoRobotPhase3Dist γ Ds t₂ Dt₂ t =
      Real.sqrt ((Dt₂ ^ 2 - Ds ^ 2) * Real.exp (-γ * (t - t₂)) + Ds ^ 2) := by rfl
@[simp] theorem twoRobotPhase3Dist_self (γ Ds t₂ : ℝ) {Dt₂ : ℝ} (hDt₂ : 0 ≤ Dt₂) :
    twoRobotPhase3Dist γ Ds t₂ Dt₂ t₂ = Dt₂ := by
  rw [twoRobotPhase3Dist_def, sub_self, mul_zero, Real.exp_zero, mul_one, sub_add_cancel,
    Real.sqrt_sq hDt₂]
theorem twoRobotPhase3Dist_gt_Ds (γ : ℝ) {Ds : ℝ} (hDs : 0 ≤ Ds) (t₂ : ℝ)
    {Dt₂ : ℝ} (hDt₂ : Ds < Dt₂) (t : ℝ) : Ds < twoRobotPhase3Dist γ Ds t₂ Dt₂ t := by
  rw [twoRobotPhase3Dist_def]
  have hsq : 0 < Dt₂ ^ 2 - Ds ^ 2 :=
    sub_pos.mpr (sq_lt_sq₀ hDs (lt_of_le_of_lt hDs hDt₂).le |>.mpr hDt₂)
  have hexp : 0 < (Dt₂ ^ 2 - Ds ^ 2) * Real.exp (-γ * (t - t₂)) := mul_pos hsq (Real.exp_pos _)
  calc Ds = Real.sqrt (Ds ^ 2) := (Real.sqrt_sq hDs).symm
    _ < Real.sqrt ((Dt₂ ^ 2 - Ds ^ 2) * Real.exp (-γ * (t - t₂)) + Ds ^ 2) :=
      Real.sqrt_lt_sqrt (sq_nonneg Ds) (by linarith)
theorem twoRobotPhase3Dist_pos (γ : ℝ) {Ds : ℝ} (hDs : 0 < Ds) (t₂ : ℝ)
    {Dt₂ : ℝ} (hDt₂ : Ds < Dt₂) (t : ℝ) : 0 < twoRobotPhase3Dist γ Ds t₂ Dt₂ t :=
  lt_trans hDs (twoRobotPhase3Dist_gt_Ds γ hDs.le t₂ hDt₂ t)
theorem twoRobotPhase3Dist_sq_sub_Ds_sq (γ : ℝ) {Ds : ℝ} (hDs : 0 ≤ Ds) (t₂ : ℝ)
    {Dt₂ : ℝ} (hDt₂ : Ds < Dt₂) (t : ℝ) :
    twoRobotPhase3Dist γ Ds t₂ Dt₂ t ^ 2 - Ds ^ 2 =
      (Dt₂ ^ 2 - Ds ^ 2) * Real.exp (-γ * (t - t₂)) := by
  rw [twoRobotPhase3Dist_def]
  have hsq : 0 < Dt₂ ^ 2 - Ds ^ 2 :=
    sub_pos.mpr (sq_lt_sq₀ hDs (lt_of_le_of_lt hDs hDt₂).le |>.mpr hDt₂)
  have hnn : 0 ≤ (Dt₂ ^ 2 - Ds ^ 2) * Real.exp (-γ * (t - t₂)) + Ds ^ 2 := by positivity
  rw [Real.sq_sqrt hnn, add_sub_cancel_right]

theorem twoRobotPhase3Dist_antitone {γ Ds t₂ Dt₂ : ℝ} (hγ : 0 ≤ γ) (hDs : 0 ≤ Ds)
    (hDt₂ : Ds < Dt₂) :
    Antitone (twoRobotPhase3Dist γ Ds t₂ Dt₂) := fun a b hab ↦ by
  rw [twoRobotPhase3Dist_def, twoRobotPhase3Dist_def]
  have hsq : 0 < Dt₂ ^ 2 - Ds ^ 2 :=
    sub_pos.mpr (sq_lt_sq₀ hDs (lt_of_le_of_lt hDs hDt₂).le |>.mpr hDt₂)
  have hexp : Real.exp (-γ * (b - t₂)) ≤ Real.exp (-γ * (a - t₂)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Phase 3 position trajectory $\boldsymbol{p}_1(t) = \boldsymbol{p}_1(t_2) +
\frac{D(t_2) - D(t)}{2}\hat{\boldsymbol{e}}_\alpha$ of robot 1. -/
noncomputable def twoRobotPhase3Pos1 (p₁_t₂ : Vec2) (γ Ds α t₂ Dt₂ t : ℝ) : Vec2 :=
  p₁_t₂ + ((Dt₂ - twoRobotPhase3Dist γ Ds t₂ Dt₂ t) / 2) • unitDir α
theorem twoRobotPhase3Pos1_def (p₁_t₂ : Vec2) (γ Ds α t₂ Dt₂ t : ℝ) :
    twoRobotPhase3Pos1 p₁_t₂ γ Ds α t₂ Dt₂ t =
      p₁_t₂ + ((Dt₂ - twoRobotPhase3Dist γ Ds t₂ Dt₂ t) / 2) • unitDir α := by rfl
@[simp] theorem twoRobotPhase3Pos1_self (p₁_t₂ : Vec2) (γ Ds α t₂ : ℝ)
    {Dt₂ : ℝ} (hDt₂ : 0 ≤ Dt₂) : twoRobotPhase3Pos1 p₁_t₂ γ Ds α t₂ Dt₂ t₂ = p₁_t₂ := by
  simp [twoRobotPhase3Pos1_def, twoRobotPhase3Dist_self γ Ds t₂ hDt₂]

/-- Phase 3 position trajectory $\boldsymbol{p}_2(t) = \boldsymbol{p}_2(t_2) -
\frac{D(t_2) - D(t)}{2}\hat{\boldsymbol{e}}_\alpha$ of robot 2. -/
noncomputable def twoRobotPhase3Pos2 (p₂_t₂ : Vec2) (γ Ds α t₂ Dt₂ t : ℝ) : Vec2 :=
  p₂_t₂ - ((Dt₂ - twoRobotPhase3Dist γ Ds t₂ Dt₂ t) / 2) • unitDir α
theorem twoRobotPhase3Pos2_def (p₂_t₂ : Vec2) (γ Ds α t₂ Dt₂ t : ℝ) :
    twoRobotPhase3Pos2 p₂_t₂ γ Ds α t₂ Dt₂ t =
      p₂_t₂ - ((Dt₂ - twoRobotPhase3Dist γ Ds t₂ Dt₂ t) / 2) • unitDir α := by rfl
@[simp] theorem twoRobotPhase3Pos2_self (p₂_t₂ : Vec2) (γ Ds α t₂ : ℝ)
    {Dt₂ : ℝ} (hDt₂ : 0 ≤ Dt₂) : twoRobotPhase3Pos2 p₂_t₂ γ Ds α t₂ Dt₂ t₂ = p₂_t₂ := by
  simp [twoRobotPhase3Pos2_def, twoRobotPhase3Dist_self γ Ds t₂ hDt₂]

/-- Joint Phase 3 configuration $(\boldsymbol{p}_1(t), \boldsymbol{p}_2(t))$. -/
noncomputable def twoRobotPhase3Config (p₁_t₂ p₂_t₂ : Vec2) (γ Ds α t₂ Dt₂ t : ℝ) : Fin 2 → Vec2 :=
  ![twoRobotPhase3Pos1 p₁_t₂ γ Ds α t₂ Dt₂ t, twoRobotPhase3Pos2 p₂_t₂ γ Ds α t₂ Dt₂ t]
theorem twoRobotPhase3Config_def (p₁_t₂ p₂_t₂ : Vec2) (γ Ds α t₂ Dt₂ t : ℝ) :
    twoRobotPhase3Config p₁_t₂ p₂_t₂ γ Ds α t₂ Dt₂ t =
      ![twoRobotPhase3Pos1 p₁_t₂ γ Ds α t₂ Dt₂ t,
        twoRobotPhase3Pos2 p₂_t₂ γ Ds α t₂ Dt₂ t] := by rfl
@[simp] theorem twoRobotPhase3Config_zero_idx (p₁_t₂ p₂_t₂ : Vec2) (γ Ds α t₂ Dt₂ t : ℝ) :
    twoRobotPhase3Config p₁_t₂ p₂_t₂ γ Ds α t₂ Dt₂ t 0 =
      twoRobotPhase3Pos1 p₁_t₂ γ Ds α t₂ Dt₂ t := by rfl
@[simp] theorem twoRobotPhase3Config_one_idx (p₁_t₂ p₂_t₂ : Vec2) (γ Ds α t₂ Dt₂ t : ℝ) :
    twoRobotPhase3Config p₁_t₂ p₂_t₂ γ Ds α t₂ Dt₂ t 1 =
      twoRobotPhase3Pos2 p₂_t₂ γ Ds α t₂ Dt₂ t := by rfl
@[simp] theorem twoRobotPhase3Config_self (p₁_t₂ p₂_t₂ : Vec2) (γ Ds α t₂ : ℝ)
    {Dt₂ : ℝ} (hDt₂ : 0 ≤ Dt₂) :
    twoRobotPhase3Config p₁_t₂ p₂_t₂ γ Ds α t₂ Dt₂ t₂ = ![p₁_t₂, p₂_t₂] := by
  funext i; fin_cases i <;> simp [hDt₂]

/-- Phase 3 relative position identity $\Delta\boldsymbol{p}_{21}(t) =
D(t)\hat{\boldsymbol{e}}_\alpha$. -/
theorem relPos_twoRobotPhase3Pos2_twoRobotPhase3Pos1 {p₁_t₂ p₂_t₂ : Vec2}
    {γ Ds α t₂ Dt₂ : ℝ} (hrel_t₂ : relPos p₂_t₂ p₁_t₂ = Dt₂ • unitDir α) (t : ℝ) :
    relPos (twoRobotPhase3Pos2 p₂_t₂ γ Ds α t₂ Dt₂ t)
        (twoRobotPhase3Pos1 p₁_t₂ γ Ds α t₂ Dt₂ t) =
      twoRobotPhase3Dist γ Ds t₂ Dt₂ t • unitDir α := by
  rw [relPos_def] at hrel_t₂
  have hp₂ : p₂_t₂ = p₁_t₂ + Dt₂ • unitDir α := eq_add_of_sub_eq' hrel_t₂
  rw [relPos_def, twoRobotPhase3Pos2_def, twoRobotPhase3Pos1_def, hp₂]
  apply Vec2.ext <;> simp <;> ring

/-- Scalar Phase 3 ODE $\dot{D}(t) = -\gamma\frac{D(t)^2 - D_s^2}{2D(t)}$. -/
theorem hasDerivAt_twoRobotPhase3Dist (γ : ℝ) {Ds : ℝ} (hDs : 0 < Ds) (t₂ : ℝ)
    {Dt₂ : ℝ} (hDt₂ : Ds < Dt₂) (t : ℝ) :
    HasDerivAt (twoRobotPhase3Dist γ Ds t₂ Dt₂)
      (-γ * (twoRobotPhase3Dist γ Ds t₂ Dt₂ t ^ 2 - Ds ^ 2) /
        (2 * twoRobotPhase3Dist γ Ds t₂ Dt₂ t)) t := by
  have hlin : HasDerivAt (fun s ↦ -γ * (s - t₂)) (-γ) t := by
    simpa using ((hasDerivAt_id t).sub_const t₂).const_mul (-γ)
  have hexp := (hlin.exp.const_mul (Dt₂ ^ 2 - Ds ^ 2)).add_const (Ds ^ 2)
  have hpos : 0 < (Dt₂ ^ 2 - Ds ^ 2) * Real.exp (-γ * (t - t₂)) + Ds ^ 2 := by
    have hsq : 0 < Dt₂ ^ 2 - Ds ^ 2 :=
      sub_pos.mpr (sq_lt_sq₀ hDs.le (lt_trans hDs hDt₂).le |>.mpr hDt₂)
    positivity
  exact (hexp.sqrt hpos.ne').congr_deriv (by
    rw [twoRobotPhase3Dist_sq_sub_Ds_sq γ hDs.le t₂ hDt₂ t, twoRobotPhase3Dist_def]; ring)

/-- Robot 1's Phase 3 position trajectory satisfies $\dot{\boldsymbol{p}}_1(t) =
\gamma\frac{\|\Delta\boldsymbol{p}_{21}(t)\|^2 - D_s^2}{4\|\Delta\boldsymbol{p}_{21}(t)\|^2}
\Delta\boldsymbol{p}_{21}(t)$. -/
theorem hasDerivAt_twoRobotPhase3Pos1 {p₁_t₂ p₂_t₂ : Vec2} (γ : ℝ) {Ds : ℝ} (hDs : 0 < Ds)
    (α t₂ : ℝ) {Dt₂ : ℝ} (hDt₂ : Ds < Dt₂)
    (hrel_t₂ : relPos p₂_t₂ p₁_t₂ = Dt₂ • unitDir α) (t : ℝ) :
    let p₁ := twoRobotPhase3Pos1 p₁_t₂ γ Ds α t₂ Dt₂
    let p₂ := twoRobotPhase3Pos2 p₂_t₂ γ Ds α t₂ Dt₂
    HasDerivAt p₁ ((γ * (‖relPos (p₂ t) (p₁ t)‖ ^ 2 - Ds ^ 2) /
      (4 * ‖relPos (p₂ t) (p₁ t)‖ ^ 2)) • relPos (p₂ t) (p₁ t)) t := by
  dsimp only
  have hD := hasDerivAt_twoRobotPhase3Dist γ hDs t₂ hDt₂ t
  have hcoeff : HasDerivAt (fun s ↦ (Dt₂ - twoRobotPhase3Dist γ Ds t₂ Dt₂ s) / 2)
      (γ * (twoRobotPhase3Dist γ Ds t₂ Dt₂ t ^ 2 - Ds ^ 2) /
        (4 * twoRobotPhase3Dist γ Ds t₂ Dt₂ t)) t :=
    (((hasDerivAt_const t Dt₂).sub hD).div_const 2).congr_deriv (by ring)
  have hDpos : 0 < twoRobotPhase3Dist γ Ds t₂ Dt₂ t := twoRobotPhase3Dist_pos γ hDs t₂ hDt₂ t
  exact ((hasDerivAt_const t p₁_t₂).add (hcoeff.smul_const (unitDir α))).congr_deriv (by
    rw [zero_add, relPos_twoRobotPhase3Pos2_twoRobotPhase3Pos1 hrel_t₂ t, norm_smul_unitDir,
      abs_of_pos hDpos, smul_smul]; congr 1; field_simp [hDpos.ne'])

/-- Robot 2's Phase 3 position trajectory satisfies $\dot{\boldsymbol{p}}_2(t) =
-\gamma\frac{\|\Delta\boldsymbol{p}_{21}(t)\|^2 - D_s^2}{4\|\Delta\boldsymbol{p}_{21}(t)\|^2}
\Delta\boldsymbol{p}_{21}(t)$. -/
theorem hasDerivAt_twoRobotPhase3Pos2 {p₁_t₂ p₂_t₂ : Vec2} (γ : ℝ) {Ds : ℝ} (hDs : 0 < Ds)
    (α t₂ : ℝ) {Dt₂ : ℝ} (hDt₂ : Ds < Dt₂)
    (hrel_t₂ : relPos p₂_t₂ p₁_t₂ = Dt₂ • unitDir α) (t : ℝ) :
    let p₁ := twoRobotPhase3Pos1 p₁_t₂ γ Ds α t₂ Dt₂
    let p₂ := twoRobotPhase3Pos2 p₂_t₂ γ Ds α t₂ Dt₂
    HasDerivAt p₂ (-(γ * (‖relPos (p₂ t) (p₁ t)‖ ^ 2 - Ds ^ 2) /
      (4 * ‖relPos (p₂ t) (p₁ t)‖ ^ 2)) • relPos (p₂ t) (p₁ t)) t := by
  dsimp only
  have hD := hasDerivAt_twoRobotPhase3Dist γ hDs t₂ hDt₂ t
  have hcoeff : HasDerivAt (fun s ↦ (Dt₂ - twoRobotPhase3Dist γ Ds t₂ Dt₂ s) / 2)
      (γ * (twoRobotPhase3Dist γ Ds t₂ Dt₂ t ^ 2 - Ds ^ 2) /
        (4 * twoRobotPhase3Dist γ Ds t₂ Dt₂ t)) t :=
    (((hasDerivAt_const t Dt₂).sub hD).div_const 2).congr_deriv (by ring)
  have hDpos : 0 < twoRobotPhase3Dist γ Ds t₂ Dt₂ t := twoRobotPhase3Dist_pos γ hDs t₂ hDt₂ t
  exact ((hasDerivAt_const t p₂_t₂).sub (hcoeff.smul_const (unitDir α))).congr_deriv (by
    rw [zero_sub, relPos_twoRobotPhase3Pos2_twoRobotPhase3Pos1 hrel_t₂ t, norm_smul_unitDir,
      abs_of_pos hDpos, ← neg_smul, smul_smul]; congr 1; field_simp [hDpos.ne'])

/-- Phase 3 relative position satisfies $\dot{\Delta\boldsymbol{p}}_{21}(t) =
-\gamma\frac{\|\Delta\boldsymbol{p}_{21}(t)\|^2 - D_s^2}{2\|\Delta\boldsymbol{p}_{21}(t)\|^2}
\Delta\boldsymbol{p}_{21}(t)$. -/
theorem hasDerivAt_relPos_twoRobotPhase3 {p₁_t₂ p₂_t₂ : Vec2} (γ : ℝ) {Ds : ℝ} (hDs : 0 < Ds)
    (α t₂ : ℝ) {Dt₂ : ℝ} (hDt₂ : Ds < Dt₂)
    (hrel_t₂ : relPos p₂_t₂ p₁_t₂ = Dt₂ • unitDir α) (t : ℝ) :
    let p₁ := twoRobotPhase3Pos1 p₁_t₂ γ Ds α t₂ Dt₂
    let p₂ := twoRobotPhase3Pos2 p₂_t₂ γ Ds α t₂ Dt₂
    HasDerivAt (fun s ↦ relPos (p₂ s) (p₁ s)) (-(γ * (‖relPos (p₂ t) (p₁ t)‖ ^ 2 - Ds ^ 2) /
      (2 * ‖relPos (p₂ t) (p₁ t)‖ ^ 2)) • relPos (p₂ t) (p₁ t)) t := by
  dsimp only
  have hfn : (fun s ↦ relPos (twoRobotPhase3Pos2 p₂_t₂ γ Ds α t₂ Dt₂ s)
      (twoRobotPhase3Pos1 p₁_t₂ γ Ds α t₂ Dt₂ s)) =
      fun s ↦ twoRobotPhase3Pos2 p₂_t₂ γ Ds α t₂ Dt₂ s -
        twoRobotPhase3Pos1 p₁_t₂ γ Ds α t₂ Dt₂ s := funext fun _ ↦ relPos_def _ _
  rw [hfn]
  exact ((hasDerivAt_twoRobotPhase3Pos2 γ hDs α t₂ hDt₂ hrel_t₂ t).sub
    (hasDerivAt_twoRobotPhase3Pos1 γ hDs α t₂ hDt₂ hrel_t₂ t)).congr_deriv
    (by rw [← sub_smul]; congr 1; ring)

private lemma phase3_flag_nonneg_of_decreasing {γ Ds L k : ℝ} (hγ : 0 < γ)
    (hk_le : k ≤ γ / 2) {D_t₂ D_t : ℝ} (hDt_pos : 0 < D_t) (hDt_le : D_t ≤ D_t₂)
    (h0 : 0 ≤ twoRobotQuadraticFlag γ Ds L k D_t₂) :
    0 ≤ twoRobotQuadraticFlag γ Ds (L - (D_t₂ - D_t) / 2) k D_t := by
  have hDt₂_pos : 0 < D_t₂ := lt_of_lt_of_le hDt_pos hDt_le
  have hq0 : k * L - (γ / 4) * D_t₂ + (γ * Ds ^ 2 / 4) / D_t₂ ≥ 0 := by
    rw [twoRobotQuadraticFlag_def] at h0
    have hid : D_t₂ * (k * L - (γ / 4) * D_t₂ + (γ * Ds ^ 2 / 4) / D_t₂) =
        -(γ / 4) * D_t₂ ^ 2 + L * k * D_t₂ + (γ / 4) * Ds ^ 2 := by
      field_simp [hDt₂_pos.ne']; ring
    have hmul_nn : 0 ≤ D_t₂ * (k * L - (γ / 4) * D_t₂ + (γ * Ds ^ 2 / 4) / D_t₂) := by linarith
    exact nonneg_of_mul_nonneg_right hmul_nn hDt₂_pos
  have hlin : k * L - (γ / 4) * D_t₂ ≤ k * (L - (D_t₂ - D_t) / 2) - (γ / 4) * D_t := by
    nlinarith
  have hinv : (γ * Ds ^ 2 / 4) / D_t₂ ≤ (γ * Ds ^ 2 / 4) / D_t :=
    div_le_div_of_nonneg_left (by positivity) hDt_pos hDt_le
  have hmul := mul_nonneg hDt_pos.le (by linarith :
    0 ≤ k * (L - (D_t₂ - D_t) / 2) - (γ / 4) * D_t + (γ * Ds ^ 2 / 4) / D_t)
  rw [twoRobotQuadraticFlag_def]
  have hid : D_t * (k * (L - (D_t₂ - D_t) / 2) - (γ / 4) * D_t + (γ * Ds ^ 2 / 4) / D_t) =
      -(γ / 4) * D_t ^ 2 + (L - (D_t₂ - D_t) / 2) * k * D_t + (γ / 4) * Ds ^ 2 := by
    field_simp [hDt_pos.ne']; ring
  linarith

/-- Throughout Phase 3 ($t \ge t_2$), whenever both feasibility flags are nonnegative at $t_2$
with $k_{p_1}, k_{p_2} \le \gamma / 2$, both constraints stay active and `IsCBFQPOptimal` holds
for both robots on $[t_2, \infty)$. -/
theorem isCBFQPOptimal_twoRobotPhase3 (p₀ : Vec2) {γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t₂ Dt₂ s₁_t₂ : ℝ}
    (hγ : 0 < γ) (hDs : 0 < Ds) (hkp₁_le : kp₁ ≤ γ / 2) (hkp₂_le : kp₂ ≤ γ / 2)
    (hDt₂ : Ds < Dt₂) (hf1_t₂ : 0 ≤ twoRobotQuadraticFlag γ Ds (DG₁ - s₁_t₂) kp₁ Dt₂)
    (hf2_t₂ : 0 ≤ twoRobotQuadraticFlag γ Ds (DG₂ - Dinit + (s₁_t₂ + Dt₂)) kp₂ Dt₂)
    {t : ℝ} (ht : t₂ ≤ t) :
    let p₁_t₂ := p₀ + s₁_t₂ • unitDir α
    let p₂_t₂ := p₀ + (s₁_t₂ + Dt₂) • unitDir α
    let p := twoRobotPhase3Config p₁_t₂ p₂_t₂ γ Ds α t₂ Dt₂ t
    let D := twoRobotPhase3Dist γ Ds t₂ Dt₂ t
    let uHat₁ := nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (p 0)
    let uHat₂ := nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (p 1)
    let uStar₁ := (γ * (D ^ 2 - Ds ^ 2) / (4 * D)) • unitDir α
    let uStar₂ := -(γ * (D ^ 2 - Ds ^ 2) / (4 * D)) • unitDir α
    0 ≤ feasibilityFlag γ Ds (p 0) (p 1) uHat₁ ∧
      0 ≤ feasibilityFlag γ Ds (p 1) (p 0) uHat₂ ∧
      HasDerivAt (fun τ ↦ twoRobotPhase3Config p₁_t₂ p₂_t₂ γ Ds α t₂ Dt₂ τ 0) uStar₁ t ∧
      IsCBFQPOptimal γ Ds p 0 uHat₁ uStar₁ ∧
      HasDerivAt (fun τ ↦ twoRobotPhase3Config p₁_t₂ p₂_t₂ γ Ds α t₂ Dt₂ τ 1) uStar₂ t ∧
      IsCBFQPOptimal γ Ds p 1 uHat₂ uStar₂ := by
  dsimp only
  set D_fun := twoRobotPhase3Dist γ Ds t₂ Dt₂
  set D := D_fun t
  have hD_pos : 0 < D := twoRobotPhase3Dist_pos γ hDs t₂ hDt₂ t
  have hD_le : D ≤ Dt₂ := by
    simpa [D, D_fun, twoRobotPhase3Dist_self γ Ds t₂ (lt_trans hDs hDt₂).le] using
      twoRobotPhase3Dist_antitone (t₂ := t₂) hγ.le hDs.le hDt₂ ht
  let s₁ : ℝ := s₁_t₂ + (Dt₂ - D) / 2
  let s₂ : ℝ := s₁_t₂ + (Dt₂ + D) / 2
  have hs₁_lt : s₁ < s₂ := by dsimp [s₁, s₂]; linarith
  have hp0_eq : twoRobotPhase3Pos1 (p₀ + s₁_t₂ • unitDir α) γ Ds α t₂ Dt₂ t =
      p₀ + s₁ • unitDir α := by
    rw [twoRobotPhase3Pos1_def, add_assoc, ← add_smul]
  have hp1_eq : twoRobotPhase3Pos2 (p₀ + (s₁_t₂ + Dt₂) • unitDir α) γ Ds α t₂ Dt₂ t =
      p₀ + s₂ • unitDir α := by
    rw [twoRobotPhase3Pos2_def, sub_eq_add_neg, ← neg_smul, add_assoc, ← add_smul]
    congr 2; dsimp [s₂]; ring
  have hf1_nn : 0 ≤ feasibilityFlag γ Ds (p₀ + s₁ • unitDir α) (p₀ + s₂ • unitDir α)
      (nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (p₀ + s₁ • unitDir α)) := by
    rw [feasibilityFlag_collinear_robot1]
    have hs_eq : DG₁ - s₁ = (DG₁ - s₁_t₂) - (Dt₂ - D) / 2 := by dsimp [s₁]; ring
    have hs_sub : s₂ - s₁ = D := by dsimp [s₁, s₂]; ring
    rw [hs_eq, hs_sub]
    exact phase3_flag_nonneg_of_decreasing hγ hkp₁_le hD_pos hD_le hf1_t₂
  have hf2_nn : 0 ≤ feasibilityFlag γ Ds (p₀ + s₂ • unitDir α) (p₀ + s₁ • unitDir α)
      (nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (p₀ + s₂ • unitDir α)) := by
    rw [feasibilityFlag_collinear_robot2]
    have hs_eq : DG₂ - Dinit + s₂ = (DG₂ - Dinit + (s₁_t₂ + Dt₂)) - (Dt₂ - D) / 2 := by
      dsimp [s₂]; ring
    have hs_sub : s₂ - s₁ = D := by dsimp [s₁, s₂]; ring
    rw [hs_eq, hs_sub]
    exact phase3_flag_nonneg_of_decreasing hγ hkp₂_le hD_pos hD_le hf2_t₂
  have hrel_t₂ : relPos (p₀ + (s₁_t₂ + Dt₂) • unitDir α) (p₀ + s₁_t₂ • unitDir α) =
      Dt₂ • unitDir α := by rw [relPos_def]; apply Vec2.ext <;> simp <;> ring
  have hrel_t : relPos (p₀ + s₂ • unitDir α) (p₀ + s₁ • unitDir α) = D • unitDir α := by
    rw [relPos_def]; apply Vec2.ext <;> simp [s₁, s₂] <;> ring
  have hd1 := hasDerivAt_twoRobotPhase3Pos1 γ hDs α t₂ hDt₂ hrel_t₂ t
  have hd2 := hasDerivAt_twoRobotPhase3Pos2 γ hDs α t₂ hDt₂ hrel_t₂ t
  dsimp only at hd1 hd2
  rw [show relPos (twoRobotPhase3Pos2 (p₀ + (s₁_t₂ + Dt₂) • unitDir α) γ Ds α t₂ Dt₂ t)
      (twoRobotPhase3Pos1 (p₀ + s₁_t₂ • unitDir α) γ Ds α t₂ Dt₂ t) = D • unitDir α from
    relPos_twoRobotPhase3Pos2_twoRobotPhase3Pos1 hrel_t₂ t, norm_smul_unitDir, abs_of_pos hD_pos,
    smul_smul, show γ * (D ^ 2 - Ds ^ 2) / (4 * D ^ 2) * D =
      γ * (D ^ 2 - Ds ^ 2) / (4 * D) by field_simp [hD_pos.ne']] at hd1
  rw [show relPos (twoRobotPhase3Pos2 (p₀ + (s₁_t₂ + Dt₂) • unitDir α) γ Ds α t₂ Dt₂ t)
      (twoRobotPhase3Pos1 (p₀ + s₁_t₂ • unitDir α) γ Ds α t₂ Dt₂ t) = D • unitDir α from
    relPos_twoRobotPhase3Pos2_twoRobotPhase3Pos1 hrel_t₂ t, norm_smul_unitDir, abs_of_pos hD_pos,
    neg_smul, smul_smul, show γ * (D ^ 2 - Ds ^ 2) / (4 * D ^ 2) * D =
      γ * (D ^ 2 - Ds ^ 2) / (4 * D) by field_simp [hD_pos.ne']] at hd2
  have hd2' : HasDerivAt (fun τ ↦ twoRobotPhase3Pos2 (p₀ + (s₁_t₂ + Dt₂) • unitDir α)
      γ Ds α t₂ Dt₂ τ) (-(γ * (D ^ 2 - Ds ^ 2) / (4 * D)) • unitDir α) t := by
    simpa only [← neg_smul] using hd2
  have hne01 : p₀ + s₁ • unitDir α ≠ p₀ + s₂ • unitDir α := collinear_pos_ne p₀ hs₁_lt.ne α
  have hdiff1 : kp₁ * (DG₁ - s₁) ≥ γ * (D ^ 2 - Ds ^ 2) / (4 * D) := by
    rw [feasibilityFlag_collinear_robot1, twoRobotQuadraticFlag_def] at hf1_nn
    have hs_sub : s₂ - s₁ = D := by dsimp [s₁, s₂]; ring
    rw [hs_sub] at hf1_nn
    have hmul : 0 ≤ D * (kp₁ * (DG₁ - s₁) - γ * (D ^ 2 - Ds ^ 2) / (4 * D)) := by
      have hid : D * (kp₁ * (DG₁ - s₁) - γ * (D ^ 2 - Ds ^ 2) / (4 * D)) =
          -(γ / 4) * D ^ 2 + (DG₁ - s₁) * kp₁ * D + (γ / 4) * Ds ^ 2 := by
        field_simp [hD_pos.ne']; ring
      linarith
    linarith [nonneg_of_mul_nonneg_right hmul hD_pos]
  have hdiff2 : kp₂ * (Dinit - DG₂ - s₂) ≤ -(γ * (D ^ 2 - Ds ^ 2) / (4 * D)) := by
    rw [feasibilityFlag_collinear_robot2, twoRobotQuadraticFlag_def] at hf2_nn
    have hs_sub : s₂ - s₁ = D := by dsimp [s₁, s₂]; ring
    rw [hs_sub] at hf2_nn
    have hmul : 0 ≤ D * (-(kp₂ * (Dinit - DG₂ - s₂)) - γ * (D ^ 2 - Ds ^ 2) / (4 * D)) := by
      have hid : D * (-(kp₂ * (Dinit - DG₂ - s₂)) - γ * (D ^ 2 - Ds ^ 2) / (4 * D)) =
          -(γ / 4) * D ^ 2 + (DG₂ - Dinit + s₂) * kp₂ * D + (γ / 4) * Ds ^ 2 := by
        field_simp [hD_pos.ne']; ring
      linarith
    linarith [nonneg_of_mul_nonneg_right hmul hD_pos]
  have hctrl1 : singleConstraintControl γ Ds (p₀ + s₁ • unitDir α) (p₀ + s₂ • unitDir α)
      (nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (p₀ + s₁ • unitDir α)) =
      (γ * (D ^ 2 - Ds ^ 2) / (4 * D)) • unitDir α := by
    rw [singleConstraintControl_collinear_robot1 γ Ds p₀ hs₁_lt,
      show s₂ - s₁ = D by dsimp [s₁, s₂]; ring, min_eq_right hdiff1]
  have hctrl2 : singleConstraintControl γ Ds (p₀ + s₂ • unitDir α) (p₀ + s₁ • unitDir α)
      (nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (p₀ + s₂ • unitDir α)) =
      -(γ * (D ^ 2 - Ds ^ 2) / (4 * D)) • unitDir α := by
    rw [singleConstraintControl_collinear_robot2 γ Ds p₀ hs₁_lt,
      show s₂ - s₁ = D by dsimp [s₁, s₂]; ring, neg_mul, neg_div, max_eq_right hdiff2, neg_smul]
  have hopt1 := isCBFQPOptimal_two_singleConstraint (γ := γ) (Ds := Ds)
    (p := ![p₀ + s₁ • unitDir α, p₀ + s₂ • unitDir α]) (by decide : (1 : Fin 2) ≠ 0) hne01
    (nominalControl kp₁ (twoRobotGoal1 p₀ DG₁ α) (p₀ + s₁ • unitDir α))
  have hopt2 := isCBFQPOptimal_two_singleConstraint (γ := γ) (Ds := Ds)
    (p := ![p₀ + s₁ • unitDir α, p₀ + s₂ • unitDir α]) (by decide : (0 : Fin 2) ≠ 1) hne01.symm
    (nominalControl kp₂ (twoRobotGoal2 p₀ Dinit DG₂ α) (p₀ + s₂ • unitDir α))
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hopt1 hopt2
  rw [hctrl1] at hopt1
  rw [hctrl2] at hopt2
  have hp_eq : twoRobotPhase3Config (p₀ + s₁_t₂ • unitDir α) (p₀ + (s₁_t₂ + Dt₂) • unitDir α)
      γ Ds α t₂ Dt₂ t = ![p₀ + s₁ • unitDir α, p₀ + s₂ • unitDir α] := by
    funext i; fin_cases i <;> [exact hp0_eq; exact hp1_eq]
  rw [hp_eq]
  exact ⟨hf1_nn, hf2_nn, hd1, hopt1, hd2', hopt2⟩

/-- Asymptotic convergence of `twoRobotPhase3Config` to `systemDeadlockSet` and strict Phase 3
safety $D(t) > D_s$. -/
theorem twoRobotPhase3_deadlock_limit (p₀ : Vec2) {γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t₂ Dt₂ s₁_t₂ : ℝ}
    (hγ : 0 < γ) (hDs : 0 < Ds) (hkp₁ : 0 < kp₁) (hkp₂ : 0 < kp₂) (hDt₂ : Ds < Dt₂)
    (hs₁_lt : s₁_t₂ + (Dt₂ - Ds) / 2 < DG₁) (hs₂_gt : Dinit - DG₂ < s₁_t₂ + (Dt₂ + Ds) / 2) :
    let p₁_t₂ := p₀ + s₁_t₂ • unitDir α
    let p₂_t₂ := p₀ + (s₁_t₂ + Dt₂) • unitDir α
    let pInf : Fin 2 → Vec2 :=
      ![p₁_t₂ + ((Dt₂ - Ds) / 2) • unitDir α, p₂_t₂ - ((Dt₂ - Ds) / 2) • unitDir α]
    Tendsto (twoRobotPhase3Config p₁_t₂ p₂_t₂ γ Ds α t₂ Dt₂) atTop (nhds pInf) ∧
      pInf ∈ systemDeadlockSet γ Ds ![kp₁, kp₂] (twoRobotGoalConfig p₀ Dinit DG₁ DG₂ α) ∧
      (∀ t : ℝ, Ds < twoRobotPhase3Dist γ Ds t₂ Dt₂ t) := by
  dsimp only
  have hexp : Tendsto (fun t ↦ (Dt₂ ^ 2 - Ds ^ 2) * Real.exp (-γ * (t - t₂))) atTop (nhds 0) := by
    have h1 : Tendsto (fun t ↦ t - t₂) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-t₂) tendsto_id
    have h2 : Tendsto (fun t ↦ -γ * (t - t₂)) atTop atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop hγ)).congr fun _ ↦ by
        dsimp; ring
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul (Dt₂ ^ 2 - Ds ^ 2)
  have hD_tendsto : Tendsto (twoRobotPhase3Dist γ Ds t₂ Dt₂) atTop (nhds Ds) := by
    have hsqrt := (hexp.add (tendsto_const_nhds (x := Ds ^ 2))).sqrt
    rwa [zero_add, Real.sqrt_sq hDs.le] at hsqrt
  have hdisp : Tendsto (fun t ↦ (Dt₂ - twoRobotPhase3Dist γ Ds t₂ Dt₂ t) / 2) atTop
      (nhds ((Dt₂ - Ds) / 2)) :=
    ((tendsto_const_nhds.sub hD_tendsto).div_const 2)
  have hconv : Tendsto (twoRobotPhase3Config (p₀ + s₁_t₂ • unitDir α)
      (p₀ + (s₁_t₂ + Dt₂) • unitDir α) γ Ds α t₂ Dt₂) atTop
      (nhds ![p₀ + s₁_t₂ • unitDir α + ((Dt₂ - Ds) / 2) • unitDir α,
        p₀ + (s₁_t₂ + Dt₂) • unitDir α - ((Dt₂ - Ds) / 2) • unitDir α]) := by
    rw [tendsto_pi_nhds]; intro i; fin_cases i
    · exact tendsto_const_nhds.add (hdisp.smul_const (unitDir α))
    · exact tendsto_const_nhds.sub (hdisp.smul_const (unitDir α))
  have hpInf_eq :
      (![p₀ + s₁_t₂ • unitDir α + ((Dt₂ - Ds) / 2) • unitDir α,
        p₀ + (s₁_t₂ + Dt₂) • unitDir α - ((Dt₂ - Ds) / 2) • unitDir α] : Fin 2 → Vec2) =
      ![p₀ + (s₁_t₂ + (Dt₂ - Ds) / 2) • unitDir α,
        p₀ + (s₁_t₂ + (Dt₂ + Ds) / 2) • unitDir α] := by
    funext i; fin_cases i <;> apply Vec2.ext <;> simp <;> ring
  refine ⟨hconv, ?_, fun t ↦ twoRobotPhase3Dist_gt_Ds γ hDs.le t₂ hDt₂ t⟩
  rw [hpInf_eq]
  exact collinearConfig_mem_systemDeadlockSet p₀ hγ hDs hkp₁ hkp₂ (by ring) hs₁_lt hs₂_gt

/-- Phase 3 asymptotic convergence: as $t \to \infty$, $D(t) \to D_s$,
$\|\Delta\boldsymbol{p}_{12}(t)\| \to D_s$, both velocities converge to $\boldsymbol{0}$, and
$\Delta\boldsymbol{p}_{21}(t) \to D_s\hat{\boldsymbol{e}}_\alpha \ne
\Delta\boldsymbol{p}_{d_{21}}$. -/
theorem twoRobot_lemma4 {p₀ p₁_t₂ p₂_t₂ : Vec2} {γ Ds Dinit DG₁ DG₂ α t₂ Dt₂ : ℝ}
    (hγ : 0 < γ) (hDs : 0 < Ds) (hDinit : 0 < Dinit) (hDG₁ : Dinit < DG₁) (hDG₂ : Dinit < DG₂)
    (hDt₂ : Ds < Dt₂) (hrel_t₂ : relPos p₂_t₂ p₁_t₂ = Dt₂ • unitDir α) :
    let D := twoRobotPhase3Dist γ Ds t₂ Dt₂
    let p₁ := twoRobotPhase3Pos1 p₁_t₂ γ Ds α t₂ Dt₂
    let p₂ := twoRobotPhase3Pos2 p₂_t₂ γ Ds α t₂ Dt₂
    Tendsto D atTop (nhds Ds) ∧
      Tendsto (fun t ↦ ‖relPos (p₁ t) (p₂ t)‖) atTop (nhds Ds) ∧
      Tendsto (fun t ↦ (γ * (D t ^ 2 - Ds ^ 2) / (4 * D t)) • unitDir α) atTop (nhds 0) ∧
      Tendsto (fun t ↦ -(γ * (D t ^ 2 - Ds ^ 2) / (4 * D t)) • unitDir α) atTop (nhds 0) ∧
      Tendsto (fun t ↦ relPos (p₂ t) (p₁ t)) atTop (nhds (Ds • unitDir α)) ∧
      Ds • unitDir α ≠ relPos (twoRobotGoal2 p₀ Dinit DG₂ α) (twoRobotGoal1 p₀ DG₁ α) := by
  dsimp only
  have hexp : Tendsto (fun t ↦ (Dt₂ ^ 2 - Ds ^ 2) * Real.exp (-γ * (t - t₂))) atTop (nhds 0) := by
    have h1 : Tendsto (fun t ↦ t - t₂) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-t₂) tendsto_id
    have h2 : Tendsto (fun t ↦ -γ * (t - t₂)) atTop atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop hγ)).congr fun _ ↦ by
        dsimp; ring
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul (Dt₂ ^ 2 - Ds ^ 2)
  have hD_tendsto : Tendsto (twoRobotPhase3Dist γ Ds t₂ Dt₂) atTop (nhds Ds) := by
    have hsqrt := (hexp.add (tendsto_const_nhds (x := Ds ^ 2))).sqrt
    rwa [zero_add, Real.sqrt_sq hDs.le] at hsqrt
  have hnorm_tendsto :
      Tendsto (fun t ↦ ‖relPos (twoRobotPhase3Pos1 p₁_t₂ γ Ds α t₂ Dt₂ t)
        (twoRobotPhase3Pos2 p₂_t₂ γ Ds α t₂ Dt₂ t)‖) atTop (nhds Ds) := by
    have heq : (fun t ↦ ‖relPos (twoRobotPhase3Pos1 p₁_t₂ γ Ds α t₂ Dt₂ t)
        (twoRobotPhase3Pos2 p₂_t₂ γ Ds α t₂ Dt₂ t)‖) = twoRobotPhase3Dist γ Ds t₂ Dt₂ := by
      funext t
      rw [norm_relPos_comm, relPos_twoRobotPhase3Pos2_twoRobotPhase3Pos1 hrel_t₂ t,
        norm_smul_unitDir, abs_of_pos (twoRobotPhase3Dist_pos γ hDs t₂ hDt₂ t)]
    rw [heq]; exact hD_tendsto
  have hvel_scalar :
      Tendsto (fun t ↦ γ * (twoRobotPhase3Dist γ Ds t₂ Dt₂ t ^ 2 - Ds ^ 2) /
        (4 * twoRobotPhase3Dist γ Ds t₂ Dt₂ t)) atTop (nhds 0) := by
    have hnum : Tendsto (fun t ↦ γ * (twoRobotPhase3Dist γ Ds t₂ Dt₂ t ^ 2 - Ds ^ 2)) atTop
        (nhds (γ * (Ds ^ 2 - Ds ^ 2))) :=
      Tendsto.const_mul γ ((hD_tendsto.pow 2).sub tendsto_const_nhds)
    rw [sub_self, mul_zero] at hnum
    have hden := Tendsto.const_mul 4 hD_tendsto
    have hdiv := hnum.div hden (by positivity)
    rw [zero_div] at hdiv; exact hdiv
  have hvel1 : Tendsto (fun t ↦ (γ * (twoRobotPhase3Dist γ Ds t₂ Dt₂ t ^ 2 - Ds ^ 2) /
      (4 * twoRobotPhase3Dist γ Ds t₂ Dt₂ t)) • unitDir α) atTop (nhds 0) := by
    simpa using hvel_scalar.smul_const (unitDir α)
  have hvel2 : Tendsto (fun t ↦ -(γ * (twoRobotPhase3Dist γ Ds t₂ Dt₂ t ^ 2 - Ds ^ 2) /
      (4 * twoRobotPhase3Dist γ Ds t₂ Dt₂ t)) • unitDir α) atTop (nhds 0) := by
    simpa using hvel_scalar.neg.smul_const (unitDir α)
  have hrel_tendsto :
      Tendsto (fun t ↦ relPos (twoRobotPhase3Pos2 p₂_t₂ γ Ds α t₂ Dt₂ t)
        (twoRobotPhase3Pos1 p₁_t₂ γ Ds α t₂ Dt₂ t)) atTop (nhds (Ds • unitDir α)) := by
    have heq : (fun t ↦ relPos (twoRobotPhase3Pos2 p₂_t₂ γ Ds α t₂ Dt₂ t)
        (twoRobotPhase3Pos1 p₁_t₂ γ Ds α t₂ Dt₂ t)) =
        fun t ↦ twoRobotPhase3Dist γ Ds t₂ Dt₂ t • unitDir α := by
      funext t; exact relPos_twoRobotPhase3Pos2_twoRobotPhase3Pos1 hrel_t₂ t
    rw [heq]; exact hD_tendsto.smul_const (unitDir α)
  have hne_goal :
      Ds • unitDir α ≠ relPos (twoRobotGoal2 p₀ Dinit DG₂ α) (twoRobotGoal1 p₀ DG₁ α) := by
    rw [relPos_twoRobotGoal2_twoRobotGoal1]; intro h
    have hinner := congrArg (fun v ↦ ⟪v, unitDir α⟫) h
    simp only [inner_smul_left, RCLike.conj_to_real, inner_unitDir_self, mul_one] at hinner
    linarith
  exact ⟨hD_tendsto, hnorm_tendsto, hvel1, hvel2, hrel_tendsto, hne_goal⟩

/-! ## 3. Global Closed-Loop Collinear CBF-QP Flow and Unconditional Deadlock Theorem
(`\label{tworobottheorem}`) -/

private noncomputable def clLo (Ds : ℝ) : ℝ := if 0 < Ds then Ds / 2 else 1
private lemma clLo_pos (Ds : ℝ) : 0 < clLo Ds := by dsimp [clLo]; split_ifs <;> linarith
private noncomputable def clHi (Ds Dinit : ℝ) : ℝ := max (clLo Ds) (max Ds Dinit + 1)
private lemma clLo_le_clHi (Ds Dinit : ℝ) : clLo Ds ≤ clHi Ds Dinit := le_max_left _ _
private noncomputable def clClamp (a b x : ℝ) : ℝ := max a (min (max a b) x)
private lemma clClamp_bounds (a b x : ℝ) : a ≤ clClamp a b x ∧ clClamp a b x ≤ max a b :=
  ⟨le_max_left _ _, max_le (le_max_left _ _) (min_le_left _ _)⟩
private lemma clClamp_eq_self {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) : clClamp a b x = x := by
  rw [clClamp, min_eq_right (hb.trans (le_max_right a b)), max_eq_right ha]
private lemma abs_clClamp_sub_le (a b x y : ℝ) : |clClamp a b x - clClamp a b y| ≤ |x - y| := by
  dsimp only [clClamp]
  simpa [Real.dist_eq] using ((LipschitzWith.id.const_min (max a b)).const_max a).dist_le_mul x y
private lemma abs_clClamp_le (a b x : ℝ) : |clClamp a b x| ≤ max |a| |max a b| := by
  have hb := clClamp_bounds a b x
  have h1 : -max |a| |max a b| ≤ a := by linarith [neg_abs_le a, le_max_left |a| |max a b|]
  have h2 : max a b ≤ max |a| |max a b| := le_trans (le_abs_self _) (le_max_right _ _)
  rw [abs_le]; exact ⟨by linarith, by linarith⟩
private noncomputable def clClampD (Ds Dinit D : ℝ) : ℝ := clClamp (clLo Ds) (clHi Ds Dinit) D
private lemma clClampD_bounds (Ds Dinit D : ℝ) :
    clLo Ds ≤ clClampD Ds Dinit D ∧ clClampD Ds Dinit D ≤ clHi Ds Dinit := by
  have h := clClamp_bounds (clLo Ds) (clHi Ds Dinit) D
  rw [max_eq_right (clLo_le_clHi Ds Dinit)] at h
  exact h
private lemma clClampD_eq_self {Ds Dinit D : ℝ} (hDs : 0 < Ds) (hlo : Ds ≤ D)
    (hhi : D ≤ Dinit) : clClampD Ds Dinit D = D := by
  have hlo_eq : clLo Ds = Ds / 2 := by simp [clLo, hDs]
  exact clClamp_eq_self (by linarith) ((hhi.trans (le_max_right Ds Dinit)).trans
    ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)))

private noncomputable def clCBFSpeed (γ Ds Dinit D : ℝ) : ℝ :=
  let w := clClampD Ds Dinit D; γ * (w ^ 2 - Ds ^ 2) / (4 * w)
private lemma clCBFSpeed_eq (γ Ds Dinit D : ℝ) :
    clCBFSpeed γ Ds Dinit D =
      (γ / 4) * clClampD Ds Dinit D - (γ * Ds ^ 2 / 4) / clClampD Ds Dinit D := by
  dsimp only [clCBFSpeed]
  have hw := lt_of_lt_of_le (clLo_pos Ds) (clClampD_bounds Ds Dinit D).1
  field_simp [hw.ne']

private lemma abs_clCBFSpeed_sub_le (γ Ds Dinit D₁ D₂ : ℝ) :
    |clCBFSpeed γ Ds Dinit D₁ - clCBFSpeed γ Ds Dinit D₂| ≤
      (|γ| / 4 + (|γ| * Ds ^ 2 / 4) / clLo Ds ^ 2) * |D₁ - D₂| := by
  rw [clCBFSpeed_eq, clCBFSpeed_eq]; set lo := clLo Ds; have hlo : 0 < lo := clLo_pos Ds
  set w₁ := clClampD Ds Dinit D₁; set w₂ := clClampD Ds Dinit D₂
  have hw₁ : lo ≤ w₁ := (clClampD_bounds Ds Dinit D₁).1
  have hw₂ : lo ≤ w₂ := (clClampD_bounds Ds Dinit D₂).1
  have hw₁_pos : 0 < w₁ := lt_of_lt_of_le hlo hw₁; have hw₂_pos : 0 < w₂ := lt_of_lt_of_le hlo hw₂
  have hw_diff : |w₁ - w₂| ≤ |D₁ - D₂| := abs_clClamp_sub_le _ _ D₁ D₂
  have hinv : |1 / w₁ - 1 / w₂| ≤ |D₁ - D₂| / lo ^ 2 := by
    have hsub : 1 / w₁ - 1 / w₂ = (w₂ - w₁) / (w₁ * w₂) := by field_simp [hw₁_pos.ne', hw₂_pos.ne']
    rw [hsub, abs_div, abs_sub_comm, abs_of_pos (mul_pos hw₁_pos hw₂_pos)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)).trans
      (div_le_div_of_nonneg_right hw_diff (by positivity))
  rw [show ((γ / 4) * w₁ - (γ * Ds ^ 2 / 4) / w₁) - ((γ / 4) * w₂ - (γ * Ds ^ 2 / 4) / w₂) =
    (γ / 4) * (w₁ - w₂) - (γ * Ds ^ 2 / 4) * (1 / w₁ - 1 / w₂) by ring]
  have h1 : |(γ / 4) * (w₁ - w₂)| ≤ (|γ| / 4) * |D₁ - D₂| := by
    rw [abs_mul, abs_div, show |(4 : ℝ)| = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left hw_diff (by positivity)
  have h2 : |(γ * Ds ^ 2 / 4) * (1 / w₁ - 1 / w₂)| ≤ ((|γ| * Ds ^ 2 / 4) / lo ^ 2) * |D₁ - D₂| := by
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg Ds), show |(4 : ℝ)| = 4 by norm_num]
    exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring)
  exact (abs_sub _ _).trans (by linarith)

/-- Clamped bounded Lipschitz vector field for the two-robot collinear closed-loop coordinate ODE
in `(x 0, x 1) = (s₁, s₂)`. -/
noncomputable def clVecField (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ : ℝ)
    (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let c₀ := clClamp (-1) (DG₁ + 1) (x 0)
  let c₁ := clClamp (Dinit - DG₂ - 1) (Dinit + 1) (x 1)
  let cbf := clCBFSpeed γ Ds Dinit (x 1 - x 0)
  ![min (kp₁ * (DG₁ - c₀)) cbf, max (kp₂ * (Dinit - DG₂ - c₁)) (-cbf)]

theorem clVecField_eq_of_bounds {γ Ds Dinit DG₁ DG₂ kp₁ kp₂ : ℝ} (hDs : 0 < Ds)
    (hDG₁ : Dinit < DG₁) (hDG₂ : Dinit < DG₂) {x : Fin 2 → ℝ} (hD_lo : Ds ≤ x 1 - x 0)
    (hx0 : 0 ≤ x 0) (hx1 : x 1 ≤ Dinit) :
    clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ x =
      ![min (kp₁ * (DG₁ - x 0)) (γ * ((x 1 - x 0) ^ 2 - Ds ^ 2) / (4 * (x 1 - x 0))),
        max (kp₂ * (Dinit - DG₂ - x 1))
          (-γ * ((x 1 - x 0) ^ 2 - Ds ^ 2) / (4 * (x 1 - x 0)))] := by
  have hc0 : clClamp (-1) (DG₁ + 1) (x 0) = x 0 :=
    clClamp_eq_self (by linarith) (by linarith)
  have hc1 : clClamp (Dinit - DG₂ - 1) (Dinit + 1) (x 1) = x 1 :=
    clClamp_eq_self (by linarith) (by linarith)
  have hw : clClampD Ds Dinit (x 1 - x 0) = x 1 - x 0 :=
    clClampD_eq_self hDs hD_lo (by linarith)
  have hcbf : clCBFSpeed γ Ds Dinit (x 1 - x 0) =
      γ * ((x 1 - x 0) ^ 2 - Ds ^ 2) / (4 * (x 1 - x 0)) := by
    dsimp [clCBFSpeed]; rw [hw]
  dsimp [clVecField]; rw [hc0, hc1, hcbf]
  funext i; fin_cases i <;> simp [neg_mul, neg_div]

private lemma abs_min_sub_min_le {a₁ a₂ b₁ b₂ : ℝ} :
    |min a₁ b₁ - min a₂ b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  rcases le_total a₁ b₁ with h1 | h1 <;> rcases le_total a₂ b₂ with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, h1, h2] <;>
    (rw [abs_le]; constructor <;>
      linarith [le_abs_self (a₁ - a₂), neg_le_abs (a₁ - a₂),
        le_abs_self (b₁ - b₂), neg_le_abs (b₁ - b₂)])

private lemma abs_max_sub_max_le {a₁ a₂ b₁ b₂ : ℝ} :
    |max a₁ b₁ - max a₂ b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  rcases le_total a₁ b₁ with h1 | h1 <;> rcases le_total a₂ b₂ with h2 | h2 <;>
    simp only [max_eq_left, max_eq_right, h1, h2] <;>
    (rw [abs_le]; constructor <;>
      linarith [le_abs_self (a₁ - a₂), neg_le_abs (a₁ - a₂),
        le_abs_self (b₁ - b₂), neg_le_abs (b₁ - b₂)])

private lemma abs_min_le_max_abs (a b : ℝ) : |min a b| ≤ max |a| |b| := by
  rcases le_total a b with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;>
    [exact le_max_left _ _; exact le_max_right _ _]

private lemma abs_max_le_max_abs (a b : ℝ) : |max a b| ≤ max |a| |b| := by
  rcases le_total a b with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
    [exact le_max_right _ _; exact le_max_left _ _]

theorem clVecField_lipschitz (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ : ℝ) :
    ∃ L : ℝ≥0, LipschitzWith L (clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂) := by
  let C_cbf : ℝ := |γ| / 4 + (|γ| * Ds ^ 2 / 4) / clLo Ds ^ 2
  let K : ℝ := max |kp₁| |kp₂| + 2 * C_cbf
  have hK0 : 0 ≤ K := by dsimp [K, C_cbf]; positivity
  let L : ℝ≥0 := ⟨K, hK0⟩
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_pi_le_iff (mul_nonneg (show 0 ≤ (L : ℝ) from hK0) dist_nonneg)]; intro i
  have hd0 : |x 0 - y 0| ≤ dist x y := Real.dist_eq (x 0) (y 0) ▸ dist_le_pi_dist x y 0
  have hd1 : |x 1 - y 1| ≤ dist x y := Real.dist_eq (x 1) (y 1) ▸ dist_le_pi_dist x y 1
  have hdiffD : |(x 1 - x 0) - (y 1 - y 0)| ≤ 2 * dist x y := by
    rw [show (x 1 - x 0) - (y 1 - y 0) = (x 1 - y 1) - (x 0 - y 0) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hcbf : |clCBFSpeed γ Ds Dinit (x 1 - x 0) - clCBFSpeed γ Ds Dinit (y 1 - y 0)| ≤
      2 * C_cbf * dist x y := by
    have hC0 : 0 ≤ C_cbf := by dsimp [C_cbf]; positivity
    exact (abs_clCBFSpeed_sub_le γ Ds Dinit _ _).trans (by
      change C_cbf * _ ≤ _; nlinarith [mul_le_mul_of_nonneg_left hdiffD hC0])
  fin_cases i
  · rw [Fin.zero_eta, Real.dist_eq]
    have hnom : |kp₁ * (DG₁ - clClamp (-1) (DG₁ + 1) (x 0)) -
        kp₁ * (DG₁ - clClamp (-1) (DG₁ + 1) (y 0))| ≤ |kp₁| * dist x y := by
      rw [show kp₁ * (DG₁ - clClamp (-1) (DG₁ + 1) (x 0)) -
        kp₁ * (DG₁ - clClamp (-1) (DG₁ + 1) (y 0)) =
        kp₁ * (clClamp (-1) (DG₁ + 1) (y 0) - clClamp (-1) (DG₁ + 1) (x 0)) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_clClamp_sub_le _ _ (y 0) (x 0)).trans
        (by rw [abs_sub_comm]; exact hd0)) (abs_nonneg kp₁)
    dsimp [clVecField]
    exact abs_min_sub_min_le.trans (by
      have hle : |kp₁| ≤ max |kp₁| |kp₂| := le_max_left _ _
      change _ ≤ K * dist x y
      nlinarith [dist_nonneg (x := x) (y := y)])
  · rw [Fin.mk_one, Real.dist_eq]
    have hnom : |kp₂ * (Dinit - DG₂ - clClamp (Dinit - DG₂ - 1) (Dinit + 1) (x 1)) -
        kp₂ * (Dinit - DG₂ - clClamp (Dinit - DG₂ - 1) (Dinit + 1) (y 1))| ≤
        |kp₂| * dist x y := by
      rw [show kp₂ * (Dinit - DG₂ - clClamp (Dinit - DG₂ - 1) (Dinit + 1) (x 1)) -
        kp₂ * (Dinit - DG₂ - clClamp (Dinit - DG₂ - 1) (Dinit + 1) (y 1)) =
        kp₂ * (clClamp (Dinit - DG₂ - 1) (Dinit + 1) (y 1) -
          clClamp (Dinit - DG₂ - 1) (Dinit + 1) (x 1)) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_clClamp_sub_le _ _ (y 1) (x 1)).trans
        (by rw [abs_sub_comm]; exact hd1)) (abs_nonneg kp₂)
    dsimp [clVecField]
    refine abs_max_sub_max_le.trans ?_
    rw [neg_sub_neg, abs_sub_comm (clCBFSpeed γ Ds Dinit (y 1 - y 0))]
    have hle : |kp₂| ≤ max |kp₁| |kp₂| := le_max_right _ _
    change _ ≤ K * dist x y
    nlinarith [dist_nonneg (x := x) (y := y)]

private lemma clVecField_ball_lipschitz (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ : ℝ) :
    ∀ x, ∃ r > 0, ∃ L : ℝ≥0,
      LipschitzOnWith L (clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂) (Metric.ball x r) := by
  obtain ⟨L, hL⟩ := clVecField_lipschitz γ Ds Dinit DG₁ DG₂ kp₁ kp₂
  exact fun _ ↦ ⟨1, zero_lt_one, L, hL.lipschitzOnWith⟩

private lemma clVecField_bounded (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ x‖ ≤ M := by
  let lo := clLo Ds; let hi := clHi Ds Dinit
  have hlo : 0 < lo := clLo_pos Ds; have hhi : 0 < hi := lt_of_lt_of_le hlo (le_max_left _ _)
  let B₀ : ℝ := max |(-1 : ℝ)| |max (-1 : ℝ) (DG₁ + 1)|
  let B₁ : ℝ := max |Dinit - DG₂ - 1| |max (Dinit - DG₂ - 1) (Dinit + 1)|
  let C : ℝ := (|γ| / 4) * hi + (|γ| * Ds ^ 2 / 4) / lo
  let M : ℝ := max (|kp₁| * (|DG₁| + B₀) + C) (|kp₂| * (|Dinit - DG₂| + B₁) + C)
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hM_left : |kp₁| * (|DG₁| + B₀) + C ≤ M := le_max_left _ _
  have hM_right : |kp₂| * (|Dinit - DG₂| + B₁) + C ≤ M := le_max_right _ _
  have hcbf_bdd : ∀ D : ℝ, |clCBFSpeed γ Ds Dinit D| ≤ C := fun D ↦ by
    rw [clCBFSpeed_eq]; set w := clClampD Ds Dinit D
    have hw_lo : lo ≤ w := (clClampD_bounds Ds Dinit D).1
    have hw_hi : w ≤ hi := (clClampD_bounds Ds Dinit D).2
    have hw_pos : 0 < w := lt_of_lt_of_le hlo hw_lo
    have h1 : |(γ / 4) * w| ≤ (|γ| / 4) * hi := by
      rw [abs_mul, abs_div, show |(4 : ℝ)| = 4 by norm_num, abs_of_pos hw_pos]
      exact mul_le_mul_of_nonneg_left hw_hi (by positivity)
    have h2 : |(γ * Ds ^ 2 / 4) / w| ≤ (|γ| * Ds ^ 2 / 4) / lo := by
      rw [abs_div, abs_div, abs_mul, abs_of_nonneg (sq_nonneg Ds), show |(4 : ℝ)| = 4 by norm_num,
        abs_of_pos hw_pos]
      exact div_le_div_of_nonneg_left (by positivity) hlo hw_lo
    exact (abs_sub _ _).trans (by dsimp [C]; linarith)
  refine ⟨M, hM0, fun x ↦ (pi_norm_le_iff_of_nonneg hM0).mpr fun i ↦ ?_⟩
  have hc0_b : |clClamp (-1) (DG₁ + 1) (x 0)| ≤ B₀ := abs_clClamp_le (-1) (DG₁ + 1) (x 0)
  have hc1_b : |clClamp (Dinit - DG₂ - 1) (Dinit + 1) (x 1)| ≤ B₁ :=
    abs_clClamp_le (Dinit - DG₂ - 1) (Dinit + 1) (x 1)
  fin_cases i
  · rw [Fin.zero_eta, Real.norm_eq_abs]; dsimp [clVecField]
    have h1 : |kp₁ * (DG₁ - clClamp (-1) (DG₁ + 1) (x 0))| ≤ |kp₁| * (|DG₁| + B₀) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (abs_nonneg kp₁)
    have h2 : |clCBFSpeed γ Ds Dinit (x 1 - x 0)| ≤ C := hcbf_bdd (x 1 - x 0)
    have h1M : |kp₁ * (DG₁ - clClamp (-1) (DG₁ + 1) (x 0))| ≤ M := h1.trans (by linarith)
    have h2M : |clCBFSpeed γ Ds Dinit (x 1 - x 0)| ≤ M :=
      h2.trans (by linarith [show 0 ≤ |kp₁| * (|DG₁| + B₀) by positivity])
    exact (abs_min_le_max_abs _ _).trans (max_le h1M h2M)
  · rw [Fin.mk_one, Real.norm_eq_abs]; dsimp [clVecField]
    have h1 : |kp₂ * (Dinit - DG₂ - clClamp (Dinit - DG₂ - 1) (Dinit + 1) (x 1))| ≤
        |kp₂| * (|Dinit - DG₂| + B₁) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (abs_nonneg kp₂)
    have h2 : |-clCBFSpeed γ Ds Dinit (x 1 - x 0)| ≤ C := by
      rw [abs_neg]; exact hcbf_bdd (x 1 - x 0)
    have h1M : |kp₂ * (Dinit - DG₂ - clClamp (Dinit - DG₂ - 1) (Dinit + 1) (x 1))| ≤ M :=
      h1.trans (by linarith)
    have h2M : |-clCBFSpeed γ Ds Dinit (x 1 - x 0)| ≤ M :=
      h2.trans (by linarith [show 0 ≤ |kp₂| * (|Dinit - DG₂| + B₁) by positivity])
    exact (abs_max_le_max_abs _ _).trans (max_le h1M h2M)

/-- Global bounded Lipschitz flow for the two-robot collinear closed-loop coordinate ODE
starting from `(0, Dinit)`. -/
noncomputable def clCoordFlow (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ t : ℝ) : Fin 2 → ℝ :=
  ODE.boundedLipschitzFlow (clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂)
    (clVecField_ball_lipschitz γ Ds Dinit DG₁ DG₂ kp₁ kp₂)
    (clVecField_bounded γ Ds Dinit DG₁ DG₂ kp₁ kp₂) ![0, Dinit] t

@[simp] theorem clCoordFlow_zero (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ : ℝ) :
    clCoordFlow γ Ds Dinit DG₁ DG₂ kp₁ kp₂ 0 = ![0, Dinit] := by
  simp [clCoordFlow]

theorem hasDerivAt_clCoordFlow (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ t : ℝ) :
    HasDerivAt (clCoordFlow γ Ds Dinit DG₁ DG₂ kp₁ kp₂)
      (clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ (clCoordFlow γ Ds Dinit DG₁ DG₂ kp₁ kp₂ t)) t :=
  ODE.hasDerivAt_boundedLipschitzFlow _ _ _ ![0, Dinit] t

/-- Unconditional global closed-loop trajectory $\boldsymbol{p}_1(t)$ along
$\hat{\boldsymbol{e}}_\alpha$ generated by the collinear two-robot CBF-QP. -/
noncomputable def twoRobotClosedLoopPos1 (p₀ : Vec2) (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t : ℝ) : Vec2 :=
  p₀ + clCoordFlow γ Ds Dinit DG₁ DG₂ kp₁ kp₂ t 0 • unitDir α
theorem twoRobotClosedLoopPos1_def (p₀ : Vec2) (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t : ℝ) :
    twoRobotClosedLoopPos1 p₀ γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t =
      p₀ + clCoordFlow γ Ds Dinit DG₁ DG₂ kp₁ kp₂ t 0 • unitDir α := by rfl

/-- Unconditional global closed-loop trajectory $\boldsymbol{p}_2(t)$ along
$\hat{\boldsymbol{e}}_\alpha$ generated by the collinear two-robot CBF-QP. -/
noncomputable def twoRobotClosedLoopPos2 (p₀ : Vec2) (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t : ℝ) : Vec2 :=
  p₀ + clCoordFlow γ Ds Dinit DG₁ DG₂ kp₁ kp₂ t 1 • unitDir α
theorem twoRobotClosedLoopPos2_def (p₀ : Vec2) (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t : ℝ) :
    twoRobotClosedLoopPos2 p₀ γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t =
      p₀ + clCoordFlow γ Ds Dinit DG₁ DG₂ kp₁ kp₂ t 1 • unitDir α := by rfl

/-- Joint unconditional closed-loop two-robot CBF-QP configuration
$(\boldsymbol{p}_1(t), \boldsymbol{p}_2(t))$. -/
noncomputable def twoRobotClosedLoopConfig (p₀ : Vec2) (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t : ℝ) :
    Fin 2 → Vec2 :=
  ![twoRobotClosedLoopPos1 p₀ γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t,
    twoRobotClosedLoopPos2 p₀ γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t]
theorem twoRobotClosedLoopConfig_def (p₀ : Vec2) (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t : ℝ) :
    twoRobotClosedLoopConfig p₀ γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t =
      ![twoRobotClosedLoopPos1 p₀ γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t,
        twoRobotClosedLoopPos2 p₀ γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t] := by rfl
@[simp] theorem twoRobotClosedLoopConfig_zero_idx (p₀ : Vec2)
    (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t : ℝ) :
    twoRobotClosedLoopConfig p₀ γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t 0 =
      twoRobotClosedLoopPos1 p₀ γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t := by rfl
@[simp] theorem twoRobotClosedLoopConfig_one_idx (p₀ : Vec2)
    (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t : ℝ) :
    twoRobotClosedLoopConfig p₀ γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t 1 =
      twoRobotClosedLoopPos2 p₀ γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t := by rfl
@[simp] theorem twoRobotClosedLoopConfig_at_zero (p₀ : Vec2)
    (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α : ℝ) :
    twoRobotClosedLoopConfig p₀ γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α 0 =
      twoRobotInitConfig p₀ Dinit α := by
  funext i; fin_cases i
  · rw [Fin.zero_eta, twoRobotClosedLoopConfig_zero_idx, twoRobotClosedLoopPos1_def, clCoordFlow]
    simp [twoRobotInitPos1_def]
  · rw [Fin.mk_one, twoRobotClosedLoopConfig_one_idx, twoRobotClosedLoopPos2_def, clCoordFlow]
    simp [twoRobotInitPos2_def]

private lemma clCoordFlow_invariants_and_deriv {γ Ds Dinit DG₁ DG₂ kp₁ kp₂ : ℝ} (hγ : 0 < γ)
    (hDs : 0 < Ds) (hDs_le : Ds ≤ Dinit) (hDG₁ : Dinit < DG₁) (hDG₂ : Dinit < DG₂)
    (hkp₁ : 0 < kp₁) (hkp₂ : 0 < kp₂) :
    let s := clCoordFlow γ Ds Dinit DG₁ DG₂ kp₁ kp₂
    (∀ t ≥ 0, Ds ≤ s t 1 - s t 0 ∧ 0 ≤ s t 0 ∧ s t 1 ≤ Dinit ∧
      HasDerivAt (fun τ ↦ s τ 0)
        (min (kp₁ * (DG₁ - s t 0)) (γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0)))) t ∧
      HasDerivAt (fun τ ↦ s τ 1)
        (max (kp₂ * (Dinit - DG₂ - s t 1))
          (-γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0)))) t) ∧
    (∃ T ≥ 0, ∃ D_T : ℝ, Ds ≤ D_T ∧ D_T ≤ Dinit ∧
      (∀ t ≥ T, (s t 1 - s t 0 = if D_T = Ds then Ds else twoRobotPhase3Dist γ Ds T D_T t) ∧
        s t 0 + s t 1 = s T 0 + s T 1) ∧
      Tendsto (fun t ↦ s t 1 - s t 0) atTop (nhds Ds)) := by
  dsimp only
  set s := clCoordFlow γ Ds Dinit DG₁ DG₂ kp₁ kp₂
  have hflow_d : ∀ t : ℝ, HasDerivAt s (clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ (s t)) t :=
    ODE.hasDerivAt_boundedLipschitzFlow _ _ _ ![0, Dinit]
  have hd0 : ∀ t : ℝ, HasDerivAt (fun τ ↦ s τ 0)
      (clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ (s t) 0) t := fun t ↦ (hasDerivAt_pi.mp (hflow_d t)) 0
  have hd1 : ∀ t : ℝ, HasDerivAt (fun τ ↦ s τ 1)
      (clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ (s t) 1) t := fun t ↦ (hasDerivAt_pi.mp (hflow_d t)) 1
  have hD_invar : ∀ t ≥ 0, Ds ≤ s t 1 - s t 0 := by
    let y : ℝ → ℝ := fun τ ↦ Ds - (s τ 1 - s τ 0)
    let y' : ℝ → ℝ := fun τ ↦ clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ (s τ) 0 -
      clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ (s τ) 1
    have hyd : ∀ τ : ℝ, HasDerivAt y (y' τ) τ := fun τ ↦
      ((hasDerivAt_const τ Ds).sub ((hd1 τ).sub (hd0 τ))).congr_deriv (by ring)
    have hle := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (y := y) (y' := y') (B := 0)
      (continuous_iff_continuousAt.mpr fun τ ↦ (hyd τ).continuousAt).continuousOn
      (fun τ _ ↦ (hyd τ).hasDerivWithinAt) (by simp [y, s, clCoordFlow]; linarith)
      (fun τ _ hgt ↦ by
        have hlt_Ds : s τ 1 - s τ 0 < Ds := by dsimp [y] at hgt; linarith
        set w := clClampD Ds Dinit (s τ 1 - s τ 0)
        have hw_lo : clLo Ds ≤ w := (clClampD_bounds Ds Dinit _).1
        have hw_pos : 0 < w := lt_of_lt_of_le (clLo_pos Ds) hw_lo
        have hw_le_Ds : w < Ds := by
          have hlo_eq : clLo Ds = Ds / 2 := by simp [clLo, hDs]
          have hhi_gt : Ds < clHi Ds Dinit := lt_of_lt_of_le (by linarith [le_max_left Ds Dinit])
            (le_max_right _ _)
          dsimp [w, clClampD, clClamp]
          rw [max_eq_right (clLo_le_clHi Ds Dinit)]
          exact max_lt (by linarith) (min_lt_iff.mpr (Or.inr hlt_Ds))
        have hcbf_neg : clCBFSpeed γ Ds Dinit (s τ 1 - s τ 0) < 0 := by
          dsimp [clCBFSpeed]
          exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hγ (sub_neg.mpr
            ((sq_lt_sq₀ hw_pos.le hDs.le).mpr hw_le_Ds))) (by positivity)
        dsimp [y', clVecField]
        have hmin : min (kp₁ * (DG₁ - clClamp (-1) (DG₁ + 1) (s τ 0)))
            (clCBFSpeed γ Ds Dinit (s τ 1 - s τ 0)) ≤ clCBFSpeed γ Ds Dinit (s τ 1 - s τ 0) :=
          min_le_right _ _
        have hmax : -clCBFSpeed γ Ds Dinit (s τ 1 - s τ 0) ≤
            max (kp₂ * (Dinit - DG₂ - clClamp (Dinit - DG₂ - 1) (Dinit + 1) (s τ 1)))
              (-clCBFSpeed γ Ds Dinit (s τ 1 - s τ 0)) := le_max_right _ _
        linarith)
    exact fun t ht ↦ by have h := hle t ht; dsimp [y] at h; linarith
  have hcbf_nn : ∀ t ≥ 0, 0 ≤ clCBFSpeed γ Ds Dinit (s t 1 - s t 0) := fun t ht ↦ by
    have hDs_t := hD_invar t ht
    set w := clClampD Ds Dinit (s t 1 - s t 0)
    have hlo_eq : clLo Ds = Ds / 2 := by simp [clLo, hDs]
    have hw_ge : Ds ≤ w := by
      dsimp [w, clClampD, clClamp]
      rw [max_eq_right (clLo_le_clHi Ds Dinit)]
      exact le_trans (le_min ((le_max_left Ds Dinit).trans
        ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))) hDs_t) (le_max_right _ _)
    have hw_pos : 0 < w := lt_of_lt_of_le hDs hw_ge
    dsimp [clCBFSpeed]
    exact div_nonneg (mul_nonneg hγ.le (sub_nonneg.mpr ((sq_le_sq₀ hDs.le hw_pos.le).mpr hw_ge)))
      (by positivity)
  have hs0_nn : ∀ t ≥ 0, 0 ≤ s t 0 := fun t ht ↦ by
    have hbar := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (y := fun τ ↦ -s τ 0) (y' := fun τ ↦ -clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ (s τ) 0)
      (B := 0) (continuous_iff_continuousAt.mpr fun τ ↦ (hd0 τ).neg.continuousAt).continuousOn
      (fun τ _ ↦ (hd0 τ).neg.hasDerivWithinAt) (by simp [s])
      (fun τ hτ hgt ↦ by
        have hs_neg : s τ 0 < 0 := by linarith
        have hc_le : clClamp (-1) (DG₁ + 1) (s τ 0) ≤ 0 := by
          dsimp [clClamp]
          exact max_le (by norm_num) ((min_le_right _ _).trans hs_neg.le)
        have hnom_pos : 0 ≤ kp₁ * (DG₁ - clClamp (-1) (DG₁ + 1) (s τ 0)) :=
          mul_nonneg hkp₁.le (by linarith [lt_of_lt_of_le hDs hDs_le])
        dsimp [clVecField]
        have := le_min hnom_pos (hcbf_nn τ hτ)
        linarith) t ht
    linarith
  have hs1_le : ∀ t ≥ 0, s t 1 ≤ Dinit := fun t ht ↦
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (y := fun τ ↦ s τ 1) (y' := fun τ ↦ clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ (s τ) 1)
      (B := Dinit) (continuous_iff_continuousAt.mpr fun τ ↦ (hd1 τ).continuousAt).continuousOn
      (fun τ _ ↦ (hd1 τ).hasDerivWithinAt) (by simp [s])
      (fun τ hτ hgt ↦ by
        have hc_ge : Dinit ≤ clClamp (Dinit - DG₂ - 1) (Dinit + 1) (s τ 1) := by
          dsimp [clClamp]
          exact le_trans (le_min (by linarith [le_max_right (Dinit - DG₂ - 1) (Dinit + 1)])
            hgt.le) (le_max_right _ _)
        have hnom_le : kp₂ * (Dinit - DG₂ - clClamp (Dinit - DG₂ - 1) (Dinit + 1) (s τ 1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hkp₂.le (by linarith)
        dsimp [clVecField]
        exact max_le hnom_le (neg_nonpos.mpr (hcbf_nn τ hτ))) t ht
  have hunclamped : ∀ t ≥ 0,
      clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ (s t) 0 =
        min (kp₁ * (DG₁ - s t 0)) (γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0))) ∧
      clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ (s t) 1 =
        max (kp₂ * (Dinit - DG₂ - s t 1))
          (-γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0))) := fun t ht ↦ by
    have hDs_t := hD_invar t ht; have hs0_t := hs0_nn t ht; have hs1_t := hs1_le t ht
    have hD_hi : s t 1 - s t 0 ≤ Dinit := by linarith
    have hc0 : clClamp (-1) (DG₁ + 1) (s t 0) = s t 0 :=
      clClamp_eq_self (by linarith) (by linarith)
    have hc1 : clClamp (Dinit - DG₂ - 1) (Dinit + 1) (s t 1) = s t 1 :=
      clClamp_eq_self (by linarith) (by linarith)
    have hw : clClampD Ds Dinit (s t 1 - s t 0) = s t 1 - s t 0 :=
      clClampD_eq_self hDs hDs_t hD_hi
    have hcbf_eq : clCBFSpeed γ Ds Dinit (s t 1 - s t 0) =
        γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0)) := by
      dsimp [clCBFSpeed]; rw [hw]
    dsimp [clVecField]; rw [hc0, hc1, hcbf_eq]; exact ⟨rfl, by ring_nf⟩
  have hinv_all : ∀ t ≥ 0, Ds ≤ s t 1 - s t 0 ∧ 0 ≤ s t 0 ∧ s t 1 ≤ Dinit ∧
      HasDerivAt (fun τ ↦ s τ 0)
        (min (kp₁ * (DG₁ - s t 0)) (γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0)))) t ∧
      HasDerivAt (fun τ ↦ s τ 1)
        (max (kp₂ * (Dinit - DG₂ - s t 1))
          (-γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0)))) t := fun t ht ↦
    ⟨hD_invar t ht, hs0_nn t ht, hs1_le t ht,
      (hunclamped t ht).1 ▸ hd0 t, (hunclamped t ht).2 ▸ hd1 t⟩
  have hs0_mono : MonotoneOn (fun t ↦ s t 0) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t ↦ (hd0 t).continuousAt).continuousOn
      (fun t _ ↦ (hd0 t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    have hmem := interior_subset ht
    rw [(hinv_all t hmem).2.2.2.1.deriv]
    have hs0_t := (hinv_all t hmem).2.1; have hs1_t := (hinv_all t hmem).2.2.1
    have hD_t := (hinv_all t hmem).1
    have hD_pos : 0 < s t 1 - s t 0 := lt_of_lt_of_le hDs hD_t
    have h1 : 0 ≤ kp₁ * (DG₁ - s t 0) := mul_nonneg hkp₁.le (by linarith)
    have h2 : 0 ≤ γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0)) :=
      div_nonneg (mul_nonneg hγ.le (sub_nonneg.mpr ((sq_le_sq₀ hDs.le hD_pos.le).mpr hD_t)))
        (by positivity)
    exact le_min h1 h2
  have hs1_anti : AntitoneOn (fun t ↦ s t 1) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t ↦ (hd1 t).continuousAt).continuousOn
      (fun t _ ↦ (hd1 t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    have hmem := interior_subset ht
    rw [(hinv_all t hmem).2.2.2.2.deriv]
    have hs0_t := (hinv_all t hmem).2.1
    have hs1_t := (hinv_all t hmem).2.2.1; have hD_t := (hinv_all t hmem).1
    have hD_pos : 0 < s t 1 - s t 0 := lt_of_lt_of_le hDs hD_t
    have h1 : kp₂ * (Dinit - DG₂ - s t 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hkp₂.le (by linarith)
    have h2 : -γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [(sq_le_sq₀ hDs.le hD_pos.le).mpr hD_t])
        (by positivity)
    exact max_le h1 h2
  have hD_anti : AntitoneOn (fun t ↦ s t 1 - s t 0) (Ici 0) := fun a ha b hb hab ↦
    sub_le_sub (hs1_anti ha hb hab) (hs0_mono ha hb hab)
  let m : ℝ := min (kp₁ * (DG₁ - Dinit + Ds)) (kp₂ * (DG₂ - Dinit + Ds))
  have hm_pos : 0 < m := lt_min (mul_pos hkp₁ (by linarith)) (mul_pos hkp₂ (by linarith))
  have hnom_ge : ∀ t ≥ 0, m ≤ kp₁ * (DG₁ - s t 0) ∧ m ≤ kp₂ * (s t 1 - Dinit + DG₂) := fun t ht ↦ by
    obtain ⟨hDt, hs0_t, hs1_t, _, _⟩ := hinv_all t ht
    refine ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left (by linarith) hkp₁.le),
      le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_left (by linarith) hkp₂.le)⟩
  have hT_ex : ∃ T ≥ 0, γ * ((s T 1 - s T 0) ^ 2 - Ds ^ 2) / (4 * (s T 1 - s T 0)) ≤ m := by
    by_contra hno; push Not at hno
    let T₀ : ℝ := (Dinit - Ds) / m + 1
    have hT₀_pos : 0 < T₀ := by positivity
    have hderiv_le : ∀ t ∈ Ico 0 T₀,
        HasDerivAt (fun τ ↦ s τ 1 - s τ 0 + m * τ)
          (clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ (s t) 1 -
            clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ (s t) 0 + m) t ∧
          clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ (s t) 1 -
            clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ (s t) 0 + m < 0 := fun t ht ↦ by
      obtain ⟨_, _, _, hd0_t, hd1_t⟩ := hinv_all t ht.1
      have hgt_m := hno t ht.1
      have hnom := hnom_ge t ht.1
      have hmin : min (kp₁ * (DG₁ - s t 0))
          (γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0))) ≥ m :=
        le_min hnom.1 hgt_m.le
      have hmax : max (kp₂ * (Dinit - DG₂ - s t 1))
          (-γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0))) ≤ -m := by
        rw [neg_mul, neg_div]
        exact max_le (by linarith [hnom.2, show kp₂ * (Dinit - DG₂ - s t 1) =
          -(kp₂ * (s t 1 - Dinit + DG₂)) by ring]) (by linarith)
      have hc0 : clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ (s t) 0 =
          min (kp₁ * (DG₁ - s t 0))
            (γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0))) := (hunclamped t ht.1).1
      have hc1 : clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ (s t) 1 =
          max (kp₂ * (Dinit - DG₂ - s t 1))
            (-γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0))) := (hunclamped t ht.1).2
      refine ⟨((hd1 t).sub (hd0 t)).add ((hasDerivAt_id' t).const_mul m |>.congr_deriv (mul_one m)),
        ?_⟩
      rw [hc0, hc1]; linarith
    have hanti_aux : AntitoneOn (fun τ ↦ s τ 1 - s τ 0 + m * τ) (Icc 0 T₀) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T₀)
        (continuous_iff_continuousAt.mpr fun t ↦
          (((hd1 t).sub (hd0 t)).add ((hasDerivAt_id' t).const_mul m)).continuousAt).continuousOn
        (fun t ht ↦ (hderiv_le t ⟨(interior_Icc (a := (0 : ℝ)) (b := T₀) ▸ ht).1.le,
          (interior_Icc (a := (0 : ℝ)) (b := T₀) ▸ ht).2⟩).1.hasDerivWithinAt)
        fun t ht ↦ (hderiv_le t ⟨(interior_Icc (a := (0 : ℝ)) (b := T₀) ▸ ht).1.le,
          (interior_Icc (a := (0 : ℝ)) (b := T₀) ▸ ht).2⟩).2.le
    have hle_T₀ := hanti_aux ⟨le_rfl, hT₀_pos.le⟩ ⟨hT₀_pos.le, le_rfl⟩ hT₀_pos.le
    have hs0_0 : s 0 0 = 0 := by simp [s]
    have hs1_0 : s 0 1 = Dinit := by simp [s]
    have hmul_T₀ : m * T₀ = Dinit - Ds + m := by dsimp [T₀]; field_simp [hm_pos.ne']
    linarith [hD_invar T₀ hT₀_pos.le]
  obtain ⟨T, hT0, hT_cbf⟩ := hT_ex
  set D_T := s T 1 - s T 0
  have hD_T_bounds : Ds ≤ D_T ∧ D_T ≤ Dinit :=
    ⟨(hinv_all T hT0).1, by linarith [(hinv_all T hT0).2.1, (hinv_all T hT0).2.2.1]⟩
  have hboth_active : ∀ t ≥ T,
      HasDerivAt (fun τ ↦ s τ 1 - s τ 0)
        (-γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (2 * (s t 1 - s t 0))) t ∧
      HasDerivAt (fun τ ↦ s τ 0 + s τ 1) 0 t := fun t ht ↦ by
    have ht0 : 0 ≤ t := hT0.trans ht
    obtain ⟨hDt, _, _, hd0_t, hd1_t⟩ := hinv_all t ht0
    have hDt_pos : 0 < s t 1 - s t 0 := lt_of_lt_of_le hDs hDt
    have hDT_pos : 0 < D_T := lt_of_lt_of_le hDs hD_T_bounds.1
    have hDt_le_DT : s t 1 - s t 0 ≤ D_T := hD_anti hT0 ht0 ht
    have hcbf_le : γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0)) ≤ m := by
      have hsub_le : ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (s t 1 - s t 0) ≤
          (D_T ^ 2 - Ds ^ 2) / D_T := by
        have hid : (D_T ^ 2 - Ds ^ 2) / D_T - ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (s t 1 - s t 0) =
            (D_T - (s t 1 - s t 0)) * (1 + Ds ^ 2 / (D_T * (s t 1 - s t 0))) := by
          field_simp [hDT_pos.ne', hDt_pos.ne']; ring
        have hnn : 0 ≤ (D_T - (s t 1 - s t 0)) * (1 + Ds ^ 2 / (D_T * (s t 1 - s t 0))) :=
          mul_nonneg (sub_nonneg.mpr hDt_le_DT) (by positivity)
        linarith
      calc γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0))
        _ = (γ / 4) * (((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (s t 1 - s t 0)) := by
          field_simp [hDt_pos.ne']
        _ ≤ (γ / 4) * ((D_T ^ 2 - Ds ^ 2) / D_T) :=
          mul_le_mul_of_nonneg_left hsub_le (by positivity)
        _ = γ * (D_T ^ 2 - Ds ^ 2) / (4 * D_T) := by field_simp [hDT_pos.ne']
        _ ≤ m := hT_cbf
    have hnom := hnom_ge t ht0
    have hmin : min (kp₁ * (DG₁ - s t 0))
        (γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0))) =
        γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0)) :=
      min_eq_right (hcbf_le.trans hnom.1)
    have hmax : max (kp₂ * (Dinit - DG₂ - s t 1))
        (-γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0))) =
        -γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0)) := by
      rw [neg_mul, neg_div]
      exact max_eq_right (by linarith [hnom.2, show kp₂ * (Dinit - DG₂ - s t 1) =
        -(kp₂ * (s t 1 - Dinit + DG₂)) by ring])
    rw [hmin] at hd0_t; rw [hmax] at hd1_t
    exact ⟨(hd1_t.sub hd0_t).congr_deriv (by field_simp [hDt_pos.ne']; ring),
      (hd0_t.add hd1_t).congr_deriv (by ring)⟩
  have hsum_const : ∀ t ≥ T, s t 0 + s t 1 = s T 0 + s T 1 := fun t ht ↦ by
    have hg_anti : AntitoneOn (fun τ ↦ s τ 0 + s τ 1) (Ici T) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
        (continuous_iff_continuousAt.mpr fun τ ↦ ((hd0 τ).add (hd1 τ)).continuousAt).continuousOn
        (fun τ hτ ↦ (hboth_active τ (interior_subset hτ)).2.hasDerivWithinAt)
        fun _ _ ↦ le_rfl
    have hg_mono : MonotoneOn (fun τ ↦ s τ 0 + s τ 1) (Ici T) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
        (continuous_iff_continuousAt.mpr fun τ ↦ ((hd0 τ).add (hd1 τ)).continuousAt).continuousOn
        (fun τ hτ ↦ (hboth_active τ (interior_subset hτ)).2.hasDerivWithinAt)
        fun _ _ ↦ le_rfl
    exact le_antisymm (hg_anti (le_rfl : T ∈ Ici T) ht ht) (hg_mono (le_rfl : T ∈ Ici T) ht ht)
  have hD_after : ∀ t ≥ T, s t 1 - s t 0 =
      if D_T = Ds then Ds else twoRobotPhase3Dist γ Ds T D_T t := fun t ht ↦ by
    split_ifs with hEq
    · exact le_antisymm (hEq ▸ hD_anti hT0 (hT0.trans ht) ht) (hinv_all t (hT0.trans ht)).1
    · have hDT_gt : Ds < D_T := lt_of_le_of_ne hD_T_bounds.1 (Ne.symm hEq)
      let v₃ : ℝ → ℝ → ℝ := fun _ z ↦
        if Ds ≤ z then -γ * (z ^ 2 - Ds ^ 2) / (2 * z) else 0
      let K : ℝ≥0 := ⟨γ, hγ.le⟩
      have hv₃_lip : ∀ τ ∈ Ico T t,
          LipschitzOnWith K (v₃ τ) (Ici Ds) := fun τ _ ↦
        LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
          have ha' : Ds ≤ a := ha; have hb' : Ds ≤ b := hb
          have ha_pos : 0 < a := lt_of_lt_of_le hDs ha'
          have hb_pos : 0 < b := lt_of_lt_of_le hDs hb'
          rw [Real.dist_eq, Real.dist_eq]
          dsimp only [v₃]; simp only [ha', hb', ↓reduceIte]
          have hid : -γ * (a ^ 2 - Ds ^ 2) / (2 * a) - -γ * (b ^ 2 - Ds ^ 2) / (2 * b) =
              -(γ / 2) * (1 + Ds ^ 2 / (a * b)) * (a - b) := by
            field_simp [ha_pos.ne', hb_pos.ne']; ring
          have hdiv : Ds ^ 2 / (a * b) ≤ 1 :=
            (div_le_one (mul_pos ha_pos hb_pos)).mpr (by nlinarith)
          rw [hid, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < γ / 2),
            abs_of_pos (by positivity : 0 < 1 + Ds ^ 2 / (a * b))]
          change (γ / 2) * (1 + Ds ^ 2 / (a * b)) * |a - b| ≤ γ * |a - b|
          have h1 : (γ / 2) * (1 + Ds ^ 2 / (a * b)) ≤ γ := by nlinarith
          exact mul_le_mul_of_nonneg_right h1 (abs_nonneg (a - b))
      exact ODE_solution_unique_of_mem_Icc_right (f := fun τ ↦ s τ 1 - s τ 0)
        (g := twoRobotPhase3Dist γ Ds T D_T) (v := v₃) (s := fun _ ↦ Ici Ds) hv₃_lip
        (continuous_iff_continuousAt.mpr fun τ ↦ ((hd1 τ).sub (hd0 τ)).continuousAt).continuousOn
        (fun τ hτ ↦ by
          have hDs_τ : Ds ≤ s τ 1 - s τ 0 := (hinv_all τ (hT0.trans hτ.1)).1
          have hd_τ : HasDerivWithinAt (fun x ↦ s x 1 - s x 0)
              (-γ * ((s τ 1 - s τ 0) ^ 2 - Ds ^ 2) / (2 * (s τ 1 - s τ 0))) (Ici τ) τ :=
            (hboth_active τ hτ.1).1.hasDerivWithinAt
          dsimp only [v₃]; split_ifs; exact hd_τ)
        (fun τ hτ ↦ (hinv_all τ (hT0.trans hτ.1)).1)
        (continuous_iff_continuousAt.mpr fun τ ↦
          (hasDerivAt_twoRobotPhase3Dist γ hDs T hDT_gt τ).continuousAt).continuousOn
        (fun τ _ ↦ by
          have hDs_τ : Ds ≤ twoRobotPhase3Dist γ Ds T D_T τ :=
            (twoRobotPhase3Dist_gt_Ds γ hDs.le T hDT_gt τ).le
          have hd_τ : HasDerivWithinAt (twoRobotPhase3Dist γ Ds T D_T)
              (-γ * (twoRobotPhase3Dist γ Ds T D_T τ ^ 2 - Ds ^ 2) /
                (2 * twoRobotPhase3Dist γ Ds T D_T τ)) (Ici τ) τ :=
            (hasDerivAt_twoRobotPhase3Dist γ hDs T hDT_gt τ).hasDerivWithinAt
          dsimp only [v₃]; split_ifs; exact hd_τ)
        (fun τ _ ↦ (twoRobotPhase3Dist_gt_Ds γ hDs.le T hDT_gt τ).le)
        (by simp [D_T, twoRobotPhase3Dist_self γ Ds T (lt_trans hDs hDT_gt).le]) ⟨ht, le_rfl⟩
  have hD_tendsto : Tendsto (fun t ↦ s t 1 - s t 0) atTop (nhds Ds) := by
    by_cases hEq : D_T = Ds
    · exact tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop T] with t ht
        symm; simpa [hEq] using hD_after t ht)
    · have hDT_gt : Ds < D_T := lt_of_le_of_ne hD_T_bounds.1 (Ne.symm hEq)
      have hexp :
          Tendsto (fun t ↦ (D_T ^ 2 - Ds ^ 2) * Real.exp (-γ * (t - T))) atTop (nhds 0) := by
        have h1 : Tendsto (fun t ↦ t - T) atTop atTop :=
          tendsto_atTop_add_const_right atTop (-T) tendsto_id
        have h2 : Tendsto (fun t ↦ -γ * (t - T)) atTop atBot :=
          (Filter.tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop hγ)).congr fun _ ↦ by
            dsimp; ring
        simpa using (Real.tendsto_exp_atBot.comp h2).const_mul (D_T ^ 2 - Ds ^ 2)
      have h3 : Tendsto (twoRobotPhase3Dist γ Ds T D_T) atTop (nhds Ds) := by
        have hsqrt := (hexp.add (tendsto_const_nhds (x := Ds ^ 2))).sqrt
        rwa [zero_add, Real.sqrt_sq hDs.le] at hsqrt
      exact h3.congr' (by
        filter_upwards [eventually_ge_atTop T] with t ht
        symm; simpa [hEq] using hD_after t ht)
  exact ⟨hinv_all, ⟨T, hT0, D_T, hD_T_bounds.1, hD_T_bounds.2, fun t ht ↦
    ⟨hD_after t ht, hsum_const t ht⟩, hD_tendsto⟩⟩

/-- **Global Collinear Two-Robot Deadlock Result** (`\label{tworobottheorem}`): under ONLY the
collinear two-robot standing assumptions ($\gamma > 0$, $D_s > 0$, $D_s \le D_{\mathrm{init}}$,
$D_{G_1} > D_{\mathrm{init}}$, $D_{G_2} > D_{\mathrm{init}}$, $k_{p_1} > 0$, $k_{p_2} > 0$), the
closed-loop trajectory `twoRobotClosedLoopConfig` starts at `twoRobotInitConfig`, satisfies the
exact CBF-QP ODE for both robots at all $t \ge 0$, maintains collision safety
$\|\Delta\boldsymbol{p}_{21}(t)\| \ge D_s$ for all $t \ge 0$, drives
$\|\Delta\boldsymbol{p}_{21}(t)\| \to D_s$ and both velocities $\boldsymbol{u}^*_i(t) \to
\boldsymbol{0}$, and converges to a finite deadlock configuration $\boldsymbol{p}_\infty \in
\mathcal{D}_{\mathrm{system}}$. -/
theorem twoRobot_theorem1 (p₀ : Vec2) {γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α : ℝ}
    (hγ : 0 < γ) (hDs : 0 < Ds) (hDs_le : Ds ≤ Dinit) (hDG₁ : Dinit < DG₁) (hDG₂ : Dinit < DG₂)
    (hkp₁ : 0 < kp₁) (hkp₂ : 0 < kp₂) :
    let pd := twoRobotGoalConfig p₀ Dinit DG₁ DG₂ α
    let p := twoRobotClosedLoopConfig p₀ γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α
    let uHat := fun t (i : Fin 2) ↦ nominalControl (![kp₁, kp₂] i) (pd i) (p t i)
    let uStar := fun t (i : Fin 2) ↦
      singleConstraintControl γ Ds (p t i) (p t (1 - i)) (uHat t i)
    p 0 = twoRobotInitConfig p₀ Dinit α ∧
      (∀ t ≥ 0, (∀ i : Fin 2, HasDerivAt (fun τ ↦ p τ i) (uStar t i) t ∧
        IsCBFQPOptimal γ Ds (p t) i (uHat t i) (uStar t i)) ∧
        Ds ≤ ‖relPos (p t 1) (p t 0)‖) ∧
      ∃ pInf : Fin 2 → Vec2,
        Tendsto p atTop (nhds pInf) ∧
        Tendsto (fun t ↦ ‖relPos (p t 1) (p t 0)‖) atTop (nhds Ds) ∧
        (∀ i : Fin 2, Tendsto (fun t ↦ uStar t i) atTop (nhds 0)) ∧
        pInf ∈ systemDeadlockSet γ Ds ![kp₁, kp₂] pd := by
  dsimp only
  obtain ⟨hinv, ⟨T, hT0, D_T, hDT_lo, hDT_hi, htail, hD_lim⟩⟩ :=
    clCoordFlow_invariants_and_deriv hγ hDs hDs_le hDG₁ hDG₂ hkp₁ hkp₂
  set s := clCoordFlow γ Ds Dinit DG₁ DG₂ kp₁ kp₂
  set p := twoRobotClosedLoopConfig p₀ γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α
  let uHat : ℝ → Fin 2 → Vec2 := fun t i ↦
    nominalControl (![kp₁, kp₂] i) (twoRobotGoalConfig p₀ Dinit DG₁ DG₂ α i) (p t i)
  let uStar : ℝ → Fin 2 → Vec2 := fun t i ↦
    singleConstraintControl γ Ds (p t i) (p t (1 - i)) (uHat t i)
  refine ⟨twoRobotClosedLoopConfig_at_zero p₀ γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α, fun t ht ↦ ⟨?_, ?_⟩, ?_⟩
  · intro i; obtain ⟨hDt, _, _, hd0, hd1⟩ := hinv t ht
    have hs_lt : s t 0 < s t 1 := by linarith
    have hne : p t i ≠ p t (1 - i) := by
      fin_cases i
      · simpa [p, twoRobotClosedLoopPos1_def, twoRobotClosedLoopPos2_def] using
          collinear_pos_ne p₀ hs_lt.ne α
      · simpa [p, twoRobotClosedLoopPos1_def, twoRobotClosedLoopPos2_def] using
          collinear_pos_ne p₀ hs_lt.ne' α
    have hopt := isCBFQPOptimal_two_singleConstraint (γ := γ) (Ds := Ds) (p := p t)
      (by fin_cases i <;> decide : 1 - i ≠ i) hne (uHat t i)
    fin_cases i
    · have hc0 : uStar t 0 = (min (kp₁ * (DG₁ - s t 0))
          (γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0)))) • unitDir α := by
        simpa [uStar, uHat, p, twoRobotClosedLoopPos1_def, twoRobotClosedLoopPos2_def] using
          singleConstraintControl_collinear_robot1 γ Ds p₀ hs_lt (DG₁ := DG₁) (kp₁ := kp₁) (α := α)
      change HasDerivAt (fun τ ↦ p τ 0) (uStar t 0) t ∧ IsCBFQPOptimal γ Ds (p t) 0 (uHat t 0)
        (uStar t 0)
      refine ⟨?_, hopt⟩
      rw [hc0]
      have hfn0 : (fun τ ↦ p τ 0) = fun τ ↦ p₀ + s τ 0 • unitDir α := rfl
      rw [hfn0]
      exact (hd0.smul_const (unitDir α)).const_add p₀
    · have hc1 : uStar t 1 = (max (kp₂ * (Dinit - DG₂ - s t 1))
          (-γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0)))) • unitDir α := by
        simpa [uStar, uHat, p, twoRobotClosedLoopPos1_def, twoRobotClosedLoopPos2_def] using
          singleConstraintControl_collinear_robot2 γ Ds p₀ hs_lt (Dinit := Dinit) (DG₂ := DG₂)
            (kp₂ := kp₂) (α := α)
      change HasDerivAt (fun τ ↦ p τ 1) (uStar t 1) t ∧ IsCBFQPOptimal γ Ds (p t) 1 (uHat t 1)
        (uStar t 1)
      refine ⟨?_, hopt⟩
      rw [hc1]
      have hfn1 : (fun τ ↦ p τ 1) = fun τ ↦ p₀ + s τ 1 • unitDir α := rfl
      rw [hfn1]
      exact (hd1.smul_const (unitDir α)).const_add p₀
  · have hDt := (hinv t ht).1
    have hrel : relPos (p t 1) (p t 0) = (s t 1 - s t 0) • unitDir α := by
      simp only [p, twoRobotClosedLoopConfig_one_idx, twoRobotClosedLoopConfig_zero_idx,
        twoRobotClosedLoopPos1_def, twoRobotClosedLoopPos2_def, relPos_def, sub_smul]
      abel
    rw [hrel, norm_smul_unitDir, abs_of_pos (lt_of_lt_of_le hDs hDt)]; exact hDt
  · let cT := s T 0 + s T 1
    let sInf₀ := (cT - Ds) / 2
    let sInf₁ := (cT + Ds) / 2
    let pInf : Fin 2 → Vec2 := ![p₀ + sInf₀ • unitDir α, p₀ + sInf₁ • unitDir α]
    have hsInf_diff : sInf₁ - sInf₀ = Ds := by dsimp [sInf₀, sInf₁]; ring
    have hs0_lim : Tendsto (fun t ↦ s t 0) atTop (nhds sInf₀) := by
      have hsub : Tendsto (fun t ↦ (cT - (s t 1 - s t 0)) / 2) atTop (nhds sInf₀) :=
        (tendsto_const_nhds.sub hD_lim).div_const 2
      exact hsub.congr' (by
        filter_upwards [eventually_ge_atTop T] with t ht
        have hsum := (htail t ht).2; dsimp [cT]; linarith)
    have hs1_lim : Tendsto (fun t ↦ s t 1) atTop (nhds sInf₁) := by
      have hadd : Tendsto (fun t ↦ (cT + (s t 1 - s t 0)) / 2) atTop (nhds sInf₁) :=
        (tendsto_const_nhds.add hD_lim).div_const 2
      exact hadd.congr' (by
        filter_upwards [eventually_ge_atTop T] with t ht
        have hsum := (htail t ht).2; dsimp [cT]; linarith)
    have hp_lim : Tendsto p atTop (nhds pInf) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · exact tendsto_const_nhds.add (hs0_lim.smul_const (unitDir α))
      · exact tendsto_const_nhds.add (hs1_lim.smul_const (unitDir α))
    have hnorm_lim : Tendsto (fun t ↦ ‖relPos (p t 1) (p t 0)‖) atTop (nhds Ds) :=
      hD_lim.congr' (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hrel : relPos (p t 1) (p t 0) = (s t 1 - s t 0) • unitDir α := by
          simp only [p, twoRobotClosedLoopConfig_one_idx, twoRobotClosedLoopConfig_zero_idx,
            twoRobotClosedLoopPos1_def, twoRobotClosedLoopPos2_def, relPos_def, sub_smul]
          abel
        rw [hrel, norm_smul_unitDir, abs_of_pos (lt_of_lt_of_le hDs (hinv t ht).1)])
    have hcbf_lim : Tendsto (fun t ↦ γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0)))
        atTop (nhds 0) := by
      have hnum := Tendsto.const_mul γ ((hD_lim.pow 2).sub (tendsto_const_nhds (x := Ds ^ 2)))
      rw [sub_self, mul_zero] at hnum
      have hdiv := hnum.div (Tendsto.const_mul 4 hD_lim) (by positivity)
      rwa [zero_div] at hdiv
    have hu_lim : ∀ i : Fin 2, Tendsto (fun t ↦ uStar t i) atTop (nhds 0) := fun i ↦ by
      have hm_pos : 0 < min (kp₁ * (DG₁ - Dinit + Ds)) (kp₂ * (DG₂ - Dinit + Ds)) :=
        lt_min (mul_pos hkp₁ (by linarith)) (mul_pos hkp₂ (by linarith))
      have hcb_ev : ∀ᶠ t in atTop,
          γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0)) ≤
            min (kp₁ * (DG₁ - Dinit + Ds)) (kp₂ * (DG₂ - Dinit + Ds)) :=
        (hcbf_lim.eventually (gt_mem_nhds hm_pos)).mono fun _ h ↦ h.le
      have htail_u : ∀ᶠ t in atTop,
          uStar t 0 = (γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0))) • unitDir α ∧
          uStar t 1 =
            -(γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0))) • unitDir α := by
        filter_upwards [eventually_ge_atTop (0 : ℝ), hcb_ev] with t ht0 hcb_le_m
        have hDt := (hinv t ht0).1; have hs_lt : s t 0 < s t 1 := by linarith
        have hc0 : uStar t 0 = (min (kp₁ * (DG₁ - s t 0))
            (γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0)))) • unitDir α := by
          simpa [uStar, uHat, p, twoRobotClosedLoopPos1_def, twoRobotClosedLoopPos2_def] using
            singleConstraintControl_collinear_robot1 γ Ds p₀ hs_lt
              (DG₁ := DG₁) (kp₁ := kp₁) (α := α)
        have hc1 : uStar t 1 = (max (kp₂ * (Dinit - DG₂ - s t 1))
            (-γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0)))) • unitDir α := by
          simpa [uStar, uHat, p, twoRobotClosedLoopPos1_def, twoRobotClosedLoopPos2_def] using
            singleConstraintControl_collinear_robot2 γ Ds p₀ hs_lt
              (Dinit := Dinit) (DG₂ := DG₂) (kp₂ := kp₂) (α := α)
        constructor
        · rw [hc0, min_eq_right (hcb_le_m.trans (le_trans (min_le_left _ _)
            (mul_le_mul_of_nonneg_left (by linarith [(hinv t ht0).2.2.1]) hkp₁.le)))]
        · have hle2 : kp₂ * (Dinit - DG₂ - s t 1) ≤
              -(γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0))) := by
            have hcb_r : γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) / (4 * (s t 1 - s t 0)) ≤
                kp₂ * (DG₂ - Dinit + Ds) := hcb_le_m.trans (min_le_right _ _)
            have hs1_ge : Ds ≤ s t 1 := by linarith [(hinv t ht0).1, (hinv t ht0).2.1]
            have hnom_le : kp₂ * (DG₂ - Dinit + Ds) ≤ kp₂ * (s t 1 - Dinit + DG₂) :=
              mul_le_mul_of_nonneg_left (by linarith) hkp₂.le
            linarith [show kp₂ * (Dinit - DG₂ - s t 1) = -(kp₂ * (s t 1 - Dinit + DG₂)) by ring]
          rw [hc1, neg_mul, neg_div, max_eq_right hle2, neg_smul]
      have h0 : Tendsto (fun t ↦ (γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) /
          (4 * (s t 1 - s t 0))) • unitDir α) atTop (nhds 0) := by
        simpa using hcbf_lim.smul_const (unitDir α)
      have h1 : Tendsto (fun t ↦ -(γ * ((s t 1 - s t 0) ^ 2 - Ds ^ 2) /
          (4 * (s t 1 - s t 0))) • unitDir α) atTop (nhds 0) := by
        simpa using hcbf_lim.neg.smul_const (unitDir α)
      fin_cases i
      · exact h0.congr' (htail_u.mono fun t ht ↦ ht.1.symm)
      · exact h1.congr' (htail_u.mono fun t ht ↦ ht.2.symm)
    refine ⟨pInf, hp_lim, hnorm_lim, hu_lim, ?_⟩
    have hsT_bounds := hinv T hT0
    have hsInf₀_lt : sInf₀ < DG₁ := by
      have : sInf₀ ≤ Dinit - Ds := by dsimp [sInf₀, cT]; linarith [hsT_bounds.2.2.1]
      linarith [show 0 < DG₁ - Dinit + Ds by linarith]
    have hsInf₁_gt : Dinit - DG₂ < sInf₁ := by
      have : Ds ≤ sInf₁ := by dsimp [sInf₁, cT]; linarith [hsT_bounds.2.1]
      linarith [show 0 < DG₂ - Dinit + Ds by linarith]
    exact collinearConfig_mem_systemDeadlockSet p₀ hγ hDs hkp₁ hkp₂ hsInf_diff hsInf₀_lt hsInf₁_gt

/-- Concrete numerical non-vacuity witness for `twoRobot_theorem1` on
$(\gamma, D_s, D_{\mathrm{init}}, D_{G_1}, D_{G_2}, k_{p_1}, k_{p_2}, \alpha) =
(8, 1, 20, 25, 22, 1, 1, 0)$ starting at $\boldsymbol{p}_0 = \boldsymbol{0}$. -/
theorem twoRobot_theorem1_nonvacuous :
    let pd := twoRobotGoalConfig 0 20 25 22 0
    let p := twoRobotClosedLoopConfig 0 8 1 20 25 22 1 1 0
    let uHat := fun t (i : Fin 2) ↦ nominalControl (![1, 1] i) (pd i) (p t i)
    let uStar := fun t (i : Fin 2) ↦
      singleConstraintControl 8 1 (p t i) (p t (1 - i)) (uHat t i)
    p 0 = twoRobotInitConfig 0 20 0 ∧
      (∀ t ≥ 0, (∀ i : Fin 2, HasDerivAt (fun τ ↦ p τ i) (uStar t i) t ∧
        IsCBFQPOptimal 8 1 (p t) i (uHat t i) (uStar t i)) ∧
        1 ≤ ‖relPos (p t 1) (p t 0)‖) ∧
      ∃ pInf : Fin 2 → Vec2,
        Tendsto p atTop (nhds pInf) ∧
        Tendsto (fun t ↦ ‖relPos (p t 1) (p t 0)‖) atTop (nhds 1) ∧
        (∀ i : Fin 2, Tendsto (fun t ↦ uStar t i) atTop (nhds 0)) ∧
        pInf ∈ systemDeadlockSet 8 1 ![1, 1] pd :=
  twoRobot_theorem1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end Papers.arxiv_2206_01781
