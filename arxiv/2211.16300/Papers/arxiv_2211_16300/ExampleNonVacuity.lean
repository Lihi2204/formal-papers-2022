module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Anilkumar Parsi, Diyou Liu, Andrea Iannelli, Roy S. Smith,
  "Dual adaptive MPC using an exact set-membership reformulation",
  arXiv:2211.16300 (v1), https://arxiv.org/abs/2211.16300.
Original paper copyright (c) 2022 the author(s), licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2211_16300.ExampleSystem
public import Papers.arxiv_2211_16300.DualAdaptiveMPC
public import Papers.arxiv_2211_16300.FlexibleDualMPC
public import Papers.arxiv_2211_16300.FlexibleDualMPCApprox
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 6: Intended-Domain Non-Vacuity Suite (HT, FT, FT-Approx, and Nontrivial LMS Adaptation)

This module formalizes an unconditional, zero-hypothesis, standard-Lean-axioms-only non-vacuity
suite on the concrete two-dimensional uncertain linear system `exampleSystem` from Section 6
(Equation (47), `eq:ExampleSystem`, horizon lengths $N = 8$, $N_p = 5$, window $\tau = 1$) of
Anilkumar Parsi, Diyou Liu, Andrea Iannelli, and Roy S. Smith,
*"Dual adaptive MPC using an exact set-membership reformulation"* (`arXiv:2211.16300v1`).

## Main declarations

* `Papers.arxiv_2211_16300.exampleX0`, `Papers.arxiv_2211_16300.exampleWSeq`,
  `Papers.arxiv_2211_16300.exampleRefSeq`, `Papers.arxiv_2211_16300.exampleXPre`,
  `Papers.arxiv_2211_16300.exampleUPre`: nonzero initial state $x_0 = [1/4, -1/4]^\top$,
  nonzero non-constant admissible disturbance sequence $w_k \in \mathbb{W}$, nonzero constant
  reference trajectory $r_k = [1/100, -1/100]^\top$, and pre-initial histories.
* `Papers.arxiv_2211_16300.exampleLMSGain`,
  `Papers.arxiv_2211_16300.example_lmsUpdate_step0`: explicit step-0 projected LMS update
  via `Optimization.metricProj` showing nontrivial adaptation $\bar{\theta}_1 \ne \bar{\theta}_0$
  and **Lemma 1** ($\theta^* \in \Theta_1$).
* `Papers.arxiv_2211_16300.exampleHTInitCand`,
  `Papers.arxiv_2211_16300.isFeasibleHTOptProblem_exampleSystem`,
  `Papers.arxiv_2211_16300.ht_dual_adaptive_mpc_exampleSystem_nonvacuity`: concrete initial
  feasibility and closed-loop **Theorem 1** trajectory for the homothetic tube (HT) controller.
* `Papers.arxiv_2211_16300.exampleFTInitCand`,
  `Papers.arxiv_2211_16300.isFeasibleFTOptProblem_exampleSystem`,
  `Papers.arxiv_2211_16300.ft_dual_adaptive_mpc_exampleSystem_nonvacuity`: concrete initial
  feasibility and closed-loop **Theorem 1** trajectory for the flexible tube (FT) controller.
* `Papers.arxiv_2211_16300.isFeasibleFTOptProblemApprox_exampleSystem`,
  `Papers.arxiv_2211_16300.ft_approx_dual_adaptive_mpc_exampleSystem_nonvacuity`: concrete initial
  feasibility and closed-loop **Theorem 1** trajectory for the Remark 3 approximate flexible tube
  (FT-approx) controller.
* `Papers.arxiv_2211_16300.example_dual_adaptive_mpc_joint_nonvacuity`: master unconditional
  non-vacuity theorem bundling all standing assumptions, nonzero inputs/states/disturbances,
  nontrivial parameter adaptation, Lemma 1, and closed-loop Theorem 1 guarantees for HT, FT, and
  FT-approx under standard Lean axioms.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2211_16300

/-! ### Nonzero Initial State, Disturbance Sequence, Reference Trajectory, and Pre-History -/

/-- Nonzero initial state $x_0 = [1/4, -1/4]^\top$ for the Section 6 non-vacuity suite. -/
noncomputable def exampleX0 : Fin 2 → ℝ := ![1 / 4, -1 / 4]

theorem exampleX0_def : exampleX0 = ![1 / 4, -1 / 4] := by rfl

theorem exampleX0_ne_zero : exampleX0 ≠ 0 := by
  intro h
  have h0 : exampleX0 0 = (0 : Fin 2 → ℝ) 0 := congrFun h 0
  rw [exampleX0_def] at h0
  norm_num at h0

/-- Nonzero alternating disturbance sequence $w_k \in \mathbb{W}$ for all $k \in \mathbb{N}$:
$w_{2j} = [1/20, -1/40]^\top$ and $w_{2j+1} = [-1/40, 1/20]^\top$. -/
noncomputable def exampleWSeq (k : ℕ) : Fin 2 → ℝ :=
  if Even k then ![1 / 20, -1 / 40] else ![-1 / 40, 1 / 20]

theorem exampleWSeq_def (k : ℕ) :
    exampleWSeq k = if Even k then ![1 / 20, -1 / 40] else ![-1 / 40, 1 / 20] := by
  rfl

theorem exampleWSeq_mem (k : ℕ) : exampleWSeq k ∈ exampleW := by
  rw [mem_exampleW_iff, vecInfNorm_fin2_le_iff, exampleWSeq_def]
  split_ifs <;> norm_num

theorem exampleWSeq_ne_zero (k : ℕ) : exampleWSeq k ≠ 0 := by
  intro h
  have h0 : exampleWSeq k 0 = (0 : Fin 2 → ℝ) 0 := congrFun h 0
  rw [exampleWSeq_def] at h0
  split_ifs at h0 <;> norm_num at h0

/-- Nonzero constant reference trajectory $r_k = [1/100, -1/100]^\top$ for all
$k \in \mathbb{N}$. -/
noncomputable def exampleRefSeq : ℕ → Fin 2 → ℝ := fun _ ↦ ![1 / 100, -1 / 100]

theorem exampleRefSeq_def :
    exampleRefSeq = fun _ ↦ ![1 / 100, -1 / 100] := by
  rfl

theorem exampleRefSeq_ne_zero (k : ℕ) : exampleRefSeq k ≠ 0 := by
  intro h
  have h0 : exampleRefSeq k 0 = (0 : Fin 2 → ℝ) 0 := congrFun h 0
  rw [exampleRefSeq_def] at h0
  norm_num at h0

/-- Pre-initial state history ($t < 0$) initialized at zero (vacuously indexed for $\tau = 1$). -/
def exampleXPre : ℤ → Fin 2 → ℝ := fun _ ↦ 0

theorem exampleXPre_def : exampleXPre = fun _ ↦ 0 := by rfl

/-- Pre-initial input history ($t < 0$) initialized at zero (vacuously indexed for $\tau = 1$). -/
def exampleUPre : ℤ → Fin 2 → ℝ := fun _ ↦ 0

theorem exampleUPre_def : exampleUPre = fun _ ↦ 0 := by rfl

private theorem example_hdyn_pre :
    ∀ i : ℤ, 1 - ((1 : ℕ) : ℤ) ≤ i → i < 0 →
      ∃ w_i ∈ exampleHW.halfspacePolyhedron examplehW,
        (if i + 1 = 0 then exampleX0 else exampleXPre (i + 1)) =
          exampleSystem.step exampleThetaStar (exampleXPre i) (exampleUPre i) w_i := by
  intro i hi0 hi1
  omega

/-! ### Explicit Step-0 `lmsUpdate` (`Optimization.metricProj`) and Lemma 1 -/

/-- LMS step-size gain $\mu_{\mathrm{lms}} = 1/10$ for Equation (10). -/
noncomputable def exampleLMSGain : ℝ := 1 / 10

theorem exampleLMSGain_def : exampleLMSGain = 1 / 10 := by rfl

/-- Step-0 feedback input $u_0 = K(x_0 - r_0)$ shared by HT, FT, and FT-approx at $k = 0$. -/
noncomputable def exampleU0 : Fin 2 → ℝ :=
  exampleFeedbackK *ᵥ (exampleX0 - exampleRefSeq 0)

theorem exampleU0_def :
    exampleU0 = exampleFeedbackK *ᵥ (exampleX0 - exampleRefSeq 0) := by
  rfl

/-- Step-1 true state $x_1 = A(\theta^*) x_0 + B(\theta^*) u_0 + w_0$. -/
noncomputable def exampleX1 : Fin 2 → ℝ :=
  exampleSystem.step exampleThetaStar exampleX0 exampleU0 (exampleWSeq 0)

theorem exampleX1_def :
    exampleX1 = exampleSystem.step exampleThetaStar exampleX0 exampleU0 (exampleWSeq 0) := by
  rfl

/-- Closed-form value of step-0 control input $u_0 = [-27/125, 6/25]^\top$. -/
theorem exampleU0_eq : exampleU0 = ![-27 / 125, 6 / 25] := by
  ext i
  fin_cases i <;>
  · simp [exampleU0_def, exampleX0_def, exampleRefSeq_def, exampleFeedbackK_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num

theorem exampleU0_ne_zero : exampleU0 ≠ 0 := by
  intro h
  have h0 : exampleU0 0 = (0 : Fin 2 → ℝ) 0 := congrFun h 0
  rw [exampleU0_eq] at h0
  norm_num at h0

/-- Closed-form value of step-1 state $x_1 = [1777/25000, 2661/25000]^\top$. -/
theorem exampleX1_eq : exampleX1 = ![1777 / 25000, 2661 / 25000] := by
  ext i
  fin_cases i <;>
  · simp [exampleX1_def, exampleU0_eq, exampleX0_def, exampleWSeq_def, exampleThetaStar_def,
      exampleA0_apply, exampleA1_apply, exampleA2_def, exampleB0_apply, exampleB1_def,
      exampleB2_apply, UncertainLinearSystem.step_apply, UncertainLinearSystem.systemA_def,
      UncertainLinearSystem.systemB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num

theorem exampleX1_ne_zero : exampleX1 ≠ 0 := by
  intro h
  have h0 : exampleX1 0 = (0 : Fin 2 → ℝ) 0 := congrFun h 0
  rw [exampleX1_eq] at h0
  norm_num at h0

/-- Canonical step-0 state trajectory splice agreeing with $(x_0, x_1)$ on $\{0, 1\}$. -/
noncomputable def exampleStep0StateHist : ℤ → Fin 2 → ℝ :=
  closedLoopStateTrajectory exampleXPre (fun k ↦ if k = 0 then exampleX0 else exampleX1)

theorem exampleStep0StateHist_def :
    exampleStep0StateHist =
      closedLoopStateTrajectory exampleXPre (fun k ↦ if k = 0 then exampleX0 else exampleX1) := by
  rfl

/-- Canonical step-0 input trajectory splice agreeing with $u_0$ at $0$. -/
noncomputable def exampleStep0InputHist : ℤ → Fin 2 → ℝ :=
  closedLoopInputTrajectory exampleUPre (fun _ ↦ exampleU0)

theorem exampleStep0InputHist_def :
    exampleStep0InputHist = closedLoopInputTrajectory exampleUPre (fun _ ↦ exampleU0) := by
  rfl

/-- Step-0 row-wise set-membership LP bound vector $h_{\theta_1}$ at $k = 0$, $\tau = 1$. -/
noncomputable def examplehTheta1 : Fin 4 → ℝ :=
  smRowwiseLPUpdate exampleSystem exampleW exampleHTheta examplehTheta0
    exampleStep0StateHist exampleStep0InputHist 1 0

theorem examplehTheta1_def :
    examplehTheta1 =
      smRowwiseLPUpdate exampleSystem exampleW exampleHTheta examplehTheta0
        exampleStep0StateHist exampleStep0InputHist 1 0 := by
  rfl

/-- Step-0 projected LMS parameter estimate $\bar{\theta}_1$ onto $\Theta_1$. -/
noncomputable def exampleThetaBar1 : Fin 2 → ℝ :=
  lmsUpdate exampleSystem exampleLMSGain (exampleHTheta.halfspacePolyhedron examplehTheta1)
    exampleThetaBar0 exampleX0 exampleU0 exampleX1

theorem exampleThetaBar1_def :
    exampleThetaBar1 =
      lmsUpdate exampleSystem exampleLMSGain (exampleHTheta.halfspacePolyhedron examplehTheta1)
        exampleThetaBar0 exampleX0 exampleU0 exampleX1 := by
  rfl

private theorem mem_step0_nonFalsifiedSet {θ : Fin 2 → ℝ}
    (hw : exampleX1 - exampleSystem.systemA θ *ᵥ exampleX0 -
      exampleSystem.systemB θ *ᵥ exampleU0 ∈ exampleW) :
    θ ∈ nonFalsifiedSet exampleSystem exampleW
      exampleStep0StateHist exampleStep0InputHist 1 ((0 : ℕ) + 1) := by
  rw [mem_nonFalsifiedSet_iff]
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hi0 : i = 0 := by omega
  subst hi0
  have hx0 : exampleStep0StateHist 0 = exampleX0 := by
    rw [exampleStep0StateHist_def]
    exact closedLoopStateTrajectory_nat _ _ 0
  have hx1 : exampleStep0StateHist (0 + 1) = exampleX1 := by
    rw [exampleStep0StateHist_def]
    exact closedLoopStateTrajectory_nat _ _ 1
  have hu0 : exampleStep0InputHist 0 = exampleU0 := by
    rw [exampleStep0InputHist_def]
    exact closedLoopInputTrajectory_nat _ _ 0
  rwa [hx0, hx1, hu0]

private theorem exampleThetaStar_mem_step0_nonFalsifiedSet :
    exampleThetaStar ∈ nonFalsifiedSet exampleSystem exampleW
      exampleStep0StateHist exampleStep0InputHist 1 ((0 : ℕ) + 1) := by
  refine mem_step0_nonFalsifiedSet ?_
  have h_eq : exampleX1 - exampleSystem.systemA exampleThetaStar *ᵥ exampleX0 -
      exampleSystem.systemB exampleThetaStar *ᵥ exampleU0 = exampleWSeq 0 := by
    rw [exampleX1_def, UncertainLinearSystem.step_def]
    ext row
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [h_eq]
  exact exampleWSeq_mem 0

private theorem exampleThetaCornerPos_mem_inter :
    (![6 / 5, 6 / 5] : Fin 2 → ℝ) ∈
      exampleHTheta.halfspacePolyhedron examplehTheta0 ∩
        nonFalsifiedSet exampleSystem exampleW
          exampleStep0StateHist exampleStep0InputHist 1 ((0 : ℕ) + 1) := by
  refine ⟨?_, mem_step0_nonFalsifiedSet ?_⟩
  · rw [← exampleTheta0_def, mem_exampleTheta0_iff, vecInfNorm_fin2_le_iff]
    norm_num
  · rw [mem_exampleW_iff, vecInfNorm_fin2_le_iff]
    simp only [exampleX1_eq, exampleX0_def, exampleU0_eq, UncertainLinearSystem.systemA_def,
      UncertainLinearSystem.systemB_def, exampleSystem_A₀, exampleSystem_A, exampleSystem_B₀,
      exampleSystem_B, exampleA2_def, exampleB1_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, exampleA0_apply,
      exampleA1_apply, exampleB0_apply, exampleB2_apply, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, Fin.val_zero, Fin.val_one,
      ↓reduceIte, Nat.one_ne_zero, Matrix.zero_apply, mul_zero, add_zero]
    norm_num

private theorem exampleThetaCornerNeg_mem_inter :
    (![-6 / 5, 0] : Fin 2 → ℝ) ∈
      exampleHTheta.halfspacePolyhedron examplehTheta0 ∩
        nonFalsifiedSet exampleSystem exampleW
          exampleStep0StateHist exampleStep0InputHist 1 ((0 : ℕ) + 1) := by
  refine ⟨?_, mem_step0_nonFalsifiedSet ?_⟩
  · rw [← exampleTheta0_def, mem_exampleTheta0_iff, vecInfNorm_fin2_le_iff]
    norm_num
  · rw [mem_exampleW_iff, vecInfNorm_fin2_le_iff]
    simp only [exampleX1_eq, exampleX0_def, exampleU0_eq, UncertainLinearSystem.systemA_def,
      UncertainLinearSystem.systemB_def, exampleSystem_A₀, exampleSystem_A, exampleSystem_B₀,
      exampleSystem_B, exampleA2_def, exampleB1_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, exampleA0_apply,
      exampleA1_apply, exampleB0_apply, exampleB2_apply, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, Fin.val_zero, Fin.val_one,
      ↓reduceIte, Nat.one_ne_zero, Matrix.zero_apply, mul_zero, zero_mul, add_zero]
    norm_num

private theorem example_lmsUnprojected_eq :
    lmsUnprojected exampleSystem exampleLMSGain exampleThetaBar0 exampleX0 exampleU0 exampleX1 =
      ![398393 / 4000000, 632581 / 6250000] := by
  ext i
  fin_cases i <;>
  · simp only [lmsUnprojected_def, exampleLMSGain_def, exampleThetaBar0_def, exampleX0_def,
      exampleU0_eq, exampleX1_eq, UncertainLinearSystem.regressorD_apply,
      UncertainLinearSystem.systemA_def, UncertainLinearSystem.systemB_def,
      exampleSystem_A₀, exampleSystem_A, exampleSystem_B₀, exampleSystem_B, exampleA2_def,
      exampleB1_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, exampleA0_apply, exampleA1_apply,
      exampleB0_apply, exampleB2_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue,
      Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero, Matrix.zero_apply, mul_zero,
      zero_mul, add_zero]
    norm_num

/-- **Explicit Step-0 Projected LMS Update and Lemma 1**:
At $k = 0$ on `exampleSystem` with $u_0 = K(x_0 - r_0)$, $x_1 = \mathrm{step}(\theta^*, x_0, u_0,
w_0)$, and row-wise LP set-membership update $h_{\theta_1}$:
1. `examplehTheta1` satisfies `IsRowwiseSetMembershipLPUpdate` and $h_{\theta_1} \le h_{\theta_0}$;
2. the unprojected LMS step lies inside $\Theta_1 = H_\theta.\mathrm{halfspacePolyhedron}\
   h_{\theta_1}$, so `euclideanProj_eq_self` evaluates `exampleThetaBar1` explicitly;
3. $\bar{\theta}_1 \in \Theta_1$ and $\bar{\theta}_1 \ne \bar{\theta}_0$ (nontrivial parameter
   adaptation); and
4. $\theta^* \in \Theta_1$ (**Lemma 1**). -/
theorem example_lmsUpdate_step0 :
    IsRowwiseSetMembershipLPUpdate exampleSystem exampleW exampleHTheta examplehTheta0
      exampleStep0StateHist exampleStep0InputHist 1 0 examplehTheta1 ∧
    examplehTheta1 ≤ examplehTheta0 ∧
    exampleThetaBar1 =
      lmsUnprojected exampleSystem exampleLMSGain exampleThetaBar0 exampleX0 exampleU0 exampleX1 ∧
    exampleThetaBar1 ∈ exampleHTheta.halfspacePolyhedron examplehTheta1 ∧
    exampleThetaBar1 ≠ exampleThetaBar0 ∧
    exampleThetaStar ∈ exampleHTheta.halfspacePolyhedron examplehTheta1 := by
  have hθStar₀ : exampleThetaStar ∈ exampleHTheta.halfspacePolyhedron examplehTheta0 := by
    rw [← exampleTheta0_def]
    exact exampleThetaStar_mem_exampleTheta0
  have hne :
      (exampleHTheta.halfspacePolyhedron examplehTheta0 ∩
        nonFalsifiedSet exampleSystem exampleW
          exampleStep0StateHist exampleStep0InputHist 1 ((0 : ℕ) + 1)).Nonempty :=
    ⟨exampleThetaStar, hθStar₀, exampleThetaStar_mem_step0_nonFalsifiedSet⟩
  have hrow :
      IsRowwiseSetMembershipLPUpdate exampleSystem exampleW exampleHTheta examplehTheta0
        exampleStep0StateHist exampleStep0InputHist 1 0 examplehTheta1 :=
    smRowwiseLPUpdate_isRowwise hne
  have hsub := rowwiseLPUpdate_subset_of_isRowwise hrow
  have hθStar_mem : exampleThetaStar ∈ exampleHTheta.halfspacePolyhedron examplehTheta1 :=
    hsub.1 ⟨hθStar₀, exampleThetaStar_mem_step0_nonFalsifiedSet⟩
  have hpos_mem :
      (![6 / 5, 6 / 5] : Fin 2 → ℝ) ∈ exampleHTheta.halfspacePolyhedron examplehTheta1 :=
    hsub.1 exampleThetaCornerPos_mem_inter
  have hneg_mem :
      (![-6 / 5, 0] : Fin 2 → ℝ) ∈ exampleHTheta.halfspacePolyhedron examplehTheta1 :=
    hsub.1 exampleThetaCornerNeg_mem_inter
  have hunproj_mem :
      lmsUnprojected exampleSystem exampleLMSGain exampleThetaBar0 exampleX0 exampleU0 exampleX1 ∈
        exampleHTheta.halfspacePolyhedron examplehTheta1 := by
    rw [Matrix.mem_halfspacePolyhedron_iff] at hpos_mem hneg_mem ⊢
    rw [example_lmsUnprojected_eq]
    intro i
    fin_cases i
    · have hp0 := hpos_mem 0
      change (exampleHTheta *ᵥ ![398393 / 4000000, 632581 / 6250000]) 0 ≤ examplehTheta1 0
      simp only [exampleHTheta_def, boxMatrix2_mulVec_zero, Matrix.cons_val_zero] at hp0 ⊢
      linarith
    · have hp1 := hpos_mem 1
      change (exampleHTheta *ᵥ ![398393 / 4000000, 632581 / 6250000]) 1 ≤ examplehTheta1 1
      simp only [exampleHTheta_def, boxMatrix2_mulVec_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hp1 ⊢
      linarith
    · have hn2 := hneg_mem 2
      change (exampleHTheta *ᵥ ![398393 / 4000000, 632581 / 6250000]) 2 ≤ examplehTheta1 2
      simp only [exampleHTheta_def, boxMatrix2_mulVec_two, Matrix.cons_val_zero] at hn2 ⊢
      linarith
    · have hn3 := hneg_mem 3
      change (exampleHTheta *ᵥ ![398393 / 4000000, 632581 / 6250000]) 3 ≤ examplehTheta1 3
      simp only [exampleHTheta_def, boxMatrix2_mulVec_three, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hn3 ⊢
      linarith
  have hbar_eq :
      exampleThetaBar1 =
        lmsUnprojected exampleSystem exampleLMSGain exampleThetaBar0
          exampleX0 exampleU0 exampleX1 := by
    rw [exampleThetaBar1_def, lmsUpdate_def, euclideanProj_eq_self hunproj_mem]
  have hbar_mem : exampleThetaBar1 ∈ exampleHTheta.halfspacePolyhedron examplehTheta1 := by
    rw [hbar_eq]
    exact hunproj_mem
  have hbar_ne : exampleThetaBar1 ≠ exampleThetaBar0 := by
    intro h
    have h0 : exampleThetaBar1 0 = exampleThetaBar0 0 := congrFun h 0
    rw [hbar_eq, example_lmsUnprojected_eq, exampleThetaBar0_def] at h0
    norm_num at h0
  exact ⟨hrow, hsub.2.1, hbar_eq, hbar_mem, hbar_ne, hθStar_mem⟩

private lemma closedLoop_step0_LP_eq
    {x_seq : ℕ → Fin 2 → ℝ} {u_seq : ℕ → Fin 2 → ℝ} {h_θ_seq : ℕ → Fin 4 → ℝ}
    (hx0 : x_seq 0 = exampleX0) (hu0 : u_seq 0 = exampleU0) (hx1 : x_seq 1 = exampleX1)
    (hh0 : h_θ_seq 0 = examplehTheta0)
    (hrow : IsRowwiseSetMembershipLPUpdate exampleSystem
      (exampleHW.halfspacePolyhedron examplehW) exampleHTheta (h_θ_seq 0)
      (closedLoopStateTrajectory exampleXPre x_seq)
      (closedLoopInputTrajectory exampleUPre u_seq) 1 0 (h_θ_seq 1)) :
    h_θ_seq 1 = examplehTheta1 := by
  have hΔ :
      nonFalsifiedSet exampleSystem (exampleHW.halfspacePolyhedron examplehW)
          (closedLoopStateTrajectory exampleXPre x_seq)
          (closedLoopInputTrajectory exampleUPre u_seq) 1 ((0 : ℕ) + 1) =
        nonFalsifiedSet exampleSystem exampleW
          exampleStep0StateHist exampleStep0InputHist 1 ((0 : ℕ) + 1) := by
    rw [exampleW_def]
    ext θ
    simp only [mem_nonFalsifiedSet_iff]
    refine forall₂_congr fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    have ha0 : closedLoopStateTrajectory exampleXPre x_seq 0 = exampleStep0StateHist 0 := by
      change closedLoopStateTrajectory exampleXPre x_seq ((0 : ℕ) : ℤ) =
        exampleStep0StateHist ((0 : ℕ) : ℤ)
      rw [closedLoopStateTrajectory_nat, hx0, exampleStep0StateHist_def,
        closedLoopStateTrajectory_nat]
      simp
    have ha1 :
        closedLoopStateTrajectory exampleXPre x_seq (0 + 1) = exampleStep0StateHist (0 + 1) := by
      change closedLoopStateTrajectory exampleXPre x_seq ((1 : ℕ) : ℤ) =
        exampleStep0StateHist ((1 : ℕ) : ℤ)
      rw [closedLoopStateTrajectory_nat, hx1, exampleStep0StateHist_def,
        closedLoopStateTrajectory_nat]
      simp
    have hb0 : closedLoopInputTrajectory exampleUPre u_seq 0 = exampleStep0InputHist 0 := by
      change closedLoopInputTrajectory exampleUPre u_seq ((0 : ℕ) : ℤ) =
        exampleStep0InputHist ((0 : ℕ) : ℤ)
      rw [closedLoopInputTrajectory_nat, hu0, exampleStep0InputHist_def,
        closedLoopInputTrajectory_nat]
    rw [ha0, ha1, hb0]
  have hrow1 := example_lmsUpdate_step0.1
  rw [isRowwiseSetMembershipLPUpdate_def] at hrow hrow1
  ext i
  have h1 := hrow i
  have h2 := hrow1 i
  rw [hh0, hΔ] at h1
  exact h1.unique h2

/-! ### Homothetic Tube (HT) Initial Feasibility and Closed-Loop Non-Vacuity -/

/-- Shifted dual multipliers $\Lambda_{\mathrm{init}}^{H,j}$ for the HT initial candidate centered
at $z_{l|0} = r_0 = [1/100, -1/100]^\top$, $\alpha_{l|0} = 1/2$, $v_{l|0} = 0$. -/
noncomputable def exampleHTLambdaInit (j : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  boxDualMultiplier
    (boxMatrix2 * htVertexD exampleSystem exampleFeedbackK unitBoxVertices2
      (exampleRefSeq 0) (1 / 2) (exampleRefSeq 0) 0 j)

theorem exampleHTLambdaInit_def (j : Fin 4) :
    exampleHTLambdaInit j =
      boxDualMultiplier
        (boxMatrix2 * htVertexD exampleSystem exampleFeedbackK unitBoxVertices2
          (exampleRefSeq 0) (1 / 2) (exampleRefSeq 0) 0 j) := by
  rfl

/-- Concrete initial HT optimization candidate $\gamma_0^H \in \mathrm{HTOptVariables}$ at $k = 0$
for the Section 6 system ($N = 8$, $N_p = 5$, $\tau = 1$). -/
noncomputable def exampleHTInitCand : HTOptVariables 2 2 4 4 4 1 4 8 5 where
  z := fun _ ↦ exampleRefSeq 0
  α := fun _ ↦ 1 / 2
  v := fun _ ↦ 0
  uBar := Classical.choose
    (exists_setpointSubspace_exampleSystem exampleThetaBar0_mem_exampleTheta0 8 0 exampleRefSeq)
  zHat := fun _ ↦ exampleRefSeq 0
  αHat := fun _ ↦ 1 / 2
  Λ := fun _ ↦ exampleHTLambdaInit
  ΛTerm := exampleHTLambdaInit
  ΛHat := fun _ ↦ exampleHTLambdaInit
  Ψθ := fun _ ↦ 1
  ΨΔ := fun _ ↦ 0
  hθHat := fun _ ↦ examplehTheta0
  xHat := predictedStateRollout exampleSystem exampleFeedbackK exampleThetaBar0 5 0
    exampleX0 exampleRefSeq (fun _ ↦ 0)
  uHat := predictedInputRollout exampleSystem exampleFeedbackK exampleThetaBar0 5 0
    exampleX0 exampleRefSeq (fun _ ↦ 0)

private lemma exampleHTInitCand_z (l : Fin 9) : exampleHTInitCand.z l = exampleRefSeq 0 := by rfl
private lemma exampleHTInitCand_α (l : Fin 9) : exampleHTInitCand.α l = 1 / 2 := by rfl
private lemma exampleHTInitCand_v (l : Fin 9) : exampleHTInitCand.v l = 0 := by rfl
private lemma exampleHTInitCand_uBar :
    exampleHTInitCand.uBar = Classical.choose
      (exists_setpointSubspace_exampleSystem exampleThetaBar0_mem_exampleTheta0 8 0 exampleRefSeq)
        :=
  by rfl
private lemma exampleHTInitCand_zHat (l : Fin 9) :
    exampleHTInitCand.zHat l = exampleRefSeq 0 := by rfl
private lemma exampleHTInitCand_αHat (l : Fin 9) : exampleHTInitCand.αHat l = 1 / 2 := by rfl
private lemma exampleHTInitCand_Λ (l : Fin 8) :
    exampleHTInitCand.Λ l = exampleHTLambdaInit := by rfl
private lemma exampleHTInitCand_ΛTerm : exampleHTInitCand.ΛTerm = exampleHTLambdaInit := by rfl
private lemma exampleHTInitCand_ΛHat (l : Fin 8) :
    exampleHTInitCand.ΛHat l = exampleHTLambdaInit := by rfl
private lemma exampleHTInitCand_hθHat (l : Fin 9) :
    exampleHTInitCand.hθHat l = examplehTheta0 := by rfl
private lemma exampleHTInitCand_xHat :
    exampleHTInitCand.xHat =
      predictedStateRollout exampleSystem exampleFeedbackK exampleThetaBar0 5 0
        exampleX0 exampleRefSeq (fun _ ↦ 0) := by rfl
private lemma exampleHTInitCand_uHat :
    exampleHTInitCand.uHat =
      predictedInputRollout exampleSystem exampleFeedbackK exampleThetaBar0 5 0
        exampleX0 exampleRefSeq (fun _ ↦ 0) := by rfl

private theorem exampleHT_rst_constraint_ineq :
    (exampleConstraints.F + exampleConstraints.G * exampleFeedbackK) *ᵥ exampleRefSeq 0 +
        exampleConstraints.G *ᵥ (0 - exampleFeedbackK *ᵥ exampleRefSeq 0) +
        (1 / 2 : ℝ) • ((1 / 2 : ℝ) • onesVec 8) ≤
      onesVec 8 := by
  intro s
  fin_cases s <;>
    simp [exampleConstraints_F_apply, exampleConstraints_G_apply, exampleFeedbackK_apply,
      exampleRefSeq_def, boxMatrix2_apply, hyperboxMatrix_apply, Matrix.mulVec, dotProduct,
      Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, onesVec_apply] <;>
    norm_num

private theorem exampleHT_term_constraint_ineq :
    exampleConstraints.F *ᵥ exampleRefSeq 0 + exampleConstraints.G *ᵥ (0 : Fin 2 → ℝ) +
        (1 / 2 : ℝ) • ((1 / 2 : ℝ) • onesVec 8) ≤
      onesVec 8 := by
  intro s
  fin_cases s <;>
    simp [exampleConstraints_F_apply, exampleRefSeq_def, boxMatrix2_apply, hyperboxMatrix_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, onesVec_apply] <;>
    norm_num

private theorem example_init_mem_tube :
    -(boxMatrix2 *ᵥ exampleRefSeq 0) - (1 / 2 : ℝ) • onesVec 4 ≤ -(boxMatrix2 *ᵥ exampleX0) := by
  intro i
  fin_cases i <;>
    simp [exampleX0_def, exampleRefSeq_def, boxMatrix2_apply, hyperboxMatrix_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, onesVec_apply] <;>
    norm_num

private theorem exampleHT_prop_ineq (j : Fin 4) :
    exampleHTLambdaInit j *ᵥ examplehTheta0 +
        boxMatrix2 *ᵥ htVertexResidual exampleSystem exampleFeedbackK unitBoxVertices2
          (exampleRefSeq 0) (1 / 2) (exampleRefSeq 0) 0 (exampleRefSeq 0) j -
        (1 / 2 : ℝ) • onesVec 4 ≤
      -examplehW := by
  have hb11 : Nat.testBit 1 1 = false := by decide
  have hb21 : Nat.testBit 2 1 = true := by decide
  have hb31 : Nat.testBit 3 1 = true := by decide
  intro i
  simp only [exampleHTLambdaInit_def, examplehTheta0_def, examplehW_def, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, boxDualMultiplier_mulVec_smul_onesVec, Pi.smul_apply,
    smul_eq_mul, onesVec_apply, mul_one]
  fin_cases j <;> fin_cases i <;>
    simp [htVertexD_apply, htVertexResidual_apply, htVertexState_apply, htVertexInput_apply,
      exampleRefSeq_def, exampleA0_apply, exampleA1_apply, exampleA2_def, exampleB0_apply,
      exampleB1_def, exampleB2_apply, hb11, hb21, hb31, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two] <;>
    norm_num

/-- Concrete initial feasibility of Problem (41) (`IsFeasibleHTOptProblem`) at $k = 0$ on the
Section 6 system `exampleSystem` with nonzero $x_0, r_0$. -/
theorem isFeasibleHTOptProblem_exampleSystem :
    IsFeasibleHTOptProblem (by omega : 5 ≤ 8) exampleSystem exampleConstraints exampleHW
      examplehW exampleFeedbackK boxMatrix2 unitBoxVertices2 ((1 / 2 : ℝ) • onesVec 8)
      examplehW exampleHTheta examplehTheta0 exampleThetaBar0 exampleXPre exampleUPre 0
      exampleX0 exampleRefSeq exampleHTInitCand := by
  have hSetpoint :
      SatisfiesSetpointSubspace exampleSystem exampleThetaBar0 8 0 exampleRefSeq
        exampleHTInitCand.uBar := by
    rw [exampleHTInitCand_uBar]
    exact Classical.choose_spec
      (exists_setpointSubspace_exampleSystem exampleThetaBar0_mem_exampleTheta0 8 0 exampleRefSeq)
  have hRef_eq : ∀ t : ℕ, exampleRefSeq t = exampleRefSeq 0 := fun _ ↦ rfl
  have hRST :
      SatisfiesHTRSTConstraints exampleSystem exampleConstraints exampleFeedbackK boxMatrix2
        unitBoxVertices2 ((1 / 2 : ℝ) • onesVec 8) examplehW exampleHTheta examplehTheta0 8 0
        exampleX0 exampleRefSeq exampleHTInitCand.z exampleHTInitCand.α
        (fun l : Fin 8 ↦ exampleHTInitCand.v l.castSucc) exampleHTInitCand.Λ := by
    rw [satisfiesHTRSTConstraints_def]
    refine ⟨fun _ ↦ by rw [exampleHTInitCand_α]; norm_num,
      fun _ j i s ↦ by rw [exampleHTInitCand_Λ]; exact boxDualMultiplier_nonneg _ i s,
      fun l ↦ ?_, ?_, fun l j ↦ ?_, fun l j ↦ ?_⟩
    · simp only [exampleHTInitCand_z, exampleHTInitCand_α, exampleHTInitCand_v,
        hRef_eq (0 + l.val)]
      exact exampleHT_rst_constraint_ineq
    · simp only [exampleHTInitCand_z, exampleHTInitCand_α]
      exact example_init_mem_tube
    · simp only [exampleHTInitCand_z, exampleHTInitCand_α, exampleHTInitCand_v,
        exampleHTInitCand_Λ, hRef_eq (0 + l.val)]
      exact exampleHT_prop_ineq j
    · simp only [exampleHTInitCand_z, exampleHTInitCand_α, exampleHTInitCand_v,
        exampleHTInitCand_Λ, hRef_eq (0 + l.val), exampleHTLambdaInit_def, exampleHTheta_def,
        boxDualMultiplier_mul_boxMatrix2]
  have hTerm :
      SatisfiesHTTerminalConstraints exampleSystem exampleConstraints exampleFeedbackK boxMatrix2
        unitBoxVertices2 ((1 / 2 : ℝ) • onesVec 8) examplehW exampleHTheta examplehTheta0
        (exampleHTInitCand.z (Fin.last 8)) (exampleHTInitCand.α (Fin.last 8))
        (exampleHTInitCand.v (Fin.last 8)) exampleHTInitCand.ΛTerm := by
    rw [satisfiesHTTerminalConstraints_def]
    simp only [exampleHTInitCand_z, exampleHTInitCand_α, exampleHTInitCand_v,
      exampleHTInitCand_ΛTerm]
    refine ⟨by norm_num, fun j i s ↦ boxDualMultiplier_nonneg _ i s,
      exampleHT_term_constraint_ineq, exampleHT_prop_ineq, fun j ↦ ?_⟩
    simp [exampleHTLambdaInit_def, exampleHTheta_def]
  have hPred :
      SatisfiesPredictedMeasurements exampleSystem exampleFeedbackK exampleThetaBar0 5 0
        exampleX0 exampleRefSeq (fun l : Fin 5 ↦ exampleHTInitCand.v ⟨l.val, by omega⟩)
        exampleHTInitCand.xHat exampleHTInitCand.uHat := by
    have hv : (fun l : Fin 5 ↦ exampleHTInitCand.v ⟨l.val, by omega⟩) = fun _ ↦ 0 := by
      funext _; exact exampleHTInitCand_v _
    rw [hv, exampleHTInitCand_xHat, exampleHTInitCand_uHat]
    exact satisfiesPredictedMeasurements_rollout exampleSystem exampleFeedbackK exampleThetaBar0
      5 0 exampleX0 exampleRefSeq (fun _ ↦ 0)
  have hDual :=
    satisfiesEPPSDualHorizon_const (by omega : 5 ≤ 8) exampleHTheta examplehTheta0
      (fun l : Fin 5 ↦ predictedDeltaMatrix exampleSystem exampleHW
        (combinedPredState exampleXPre (extendFinState exampleHTInitCand.xHat) (0 : ℤ))
        (combinedPredInput exampleUPre (extendFinInput exampleHTInitCand.uHat) (0 : ℤ))
        1 ((l.val : ℤ) + 1))
      (fun l : Fin 5 ↦ predictedDeltaRHS exampleSystem exampleHW examplehW
        (combinedPredState exampleXPre (extendFinState exampleHTInitCand.xHat) (0 : ℤ))
        (combinedPredInput exampleUPre (extendFinInput exampleHTInitCand.uHat) (0 : ℤ))
        1 ((l.val : ℤ) + 1))
  have hPST :
      SatisfiesHTPSTConstraints exampleSystem exampleFeedbackK boxMatrix2 unitBoxVertices2
        examplehW exampleHTheta 8 0 exampleX0 exampleRefSeq
        (fun l : Fin 8 ↦ exampleHTInitCand.v l.castSucc)
        (fun l : Fin 8 ↦ exampleHTInitCand.hθHat l.castSucc)
        exampleHTInitCand.zHat exampleHTInitCand.αHat exampleHTInitCand.ΛHat := by
    rw [satisfiesHTPSTConstraints_def]
    refine ⟨fun _ ↦ by rw [exampleHTInitCand_αHat]; norm_num,
      fun _ j i s ↦ by rw [exampleHTInitCand_ΛHat]; exact boxDualMultiplier_nonneg _ i s,
      ?_, fun l j ↦ ?_, fun l j ↦ ?_⟩
    · simp only [exampleHTInitCand_zHat, exampleHTInitCand_αHat]
      exact example_init_mem_tube
    · simp only [exampleHTInitCand_zHat, exampleHTInitCand_αHat, exampleHTInitCand_v,
        exampleHTInitCand_ΛHat, hRef_eq (0 + l.val), exampleHTLambdaInit_def, exampleHTheta_def,
        boxDualMultiplier_mul_boxMatrix2]
    · simp only [exampleHTInitCand_zHat, exampleHTInitCand_αHat, exampleHTInitCand_v,
        exampleHTInitCand_ΛHat, exampleHTInitCand_hθHat, hRef_eq (0 + l.val)]
      exact exampleHT_prop_ineq j
  rw [isFeasibleHTOptProblem_def]
  exact ⟨hSetpoint, hRST, hTerm, hPred, hDual, hPST⟩

private lemma example_hw_bar_poly :
    IsSupportBoundW (exampleHW.halfspacePolyhedron examplehW) boxMatrix2 examplehW := by
  rw [← exampleW_def, ← exampleHW_def]
  exact isSupportBoundW_exampleW

private lemma example_hHull :
    ∀ h : Fin 4 → ℝ, (exampleHTheta.halfspacePolyhedron h).Nonempty →
      exampleHTheta.halfspacePolyhedron h = convexHull ℝ (Set.range (exampleVertexMap h)) := by
  intro h hne
  rw [exampleHTheta_def] at hne ⊢
  exact exampleTheta_eq_convexHull hne

private lemma example_hAs1_poly :
    IsAsymptoticallyStabilizingGain exampleSystem
      (exampleHTheta.halfspacePolyhedron examplehTheta0) exampleFeedbackK := by
  rw [← exampleTheta0_def]
  exact isAsymptoticallyStabilizingGain_exampleSystem

private lemma example_hAs2_poly :
    IsContractiveTubeMatrix exampleSystem
      (exampleHTheta.halfspacePolyhedron examplehTheta0) exampleFeedbackK boxMatrix2 (141 / 200) :=
  by
  rw [← exampleTheta0_def]
  exact isContractiveTubeMatrix_exampleSystem

private lemma example_hB_poly :
    ∀ θ ∈ exampleHTheta.halfspacePolyhedron examplehTheta0,
      ∃ B_right : Matrix (Fin 2) (Fin 2) ℝ, exampleSystem.systemB θ * B_right = 1 := by
  intro θ hθ
  rw [← exampleTheta0_def] at hθ
  exact ⟨exampleBRight θ, exampleSystem_systemB_mul_rightInverse hθ⟩

private lemma example_hθStar_poly :
    exampleThetaStar ∈ exampleHTheta.halfspacePolyhedron examplehTheta0 := by
  rw [← exampleTheta0_def]
  exact exampleThetaStar_mem_exampleTheta0

private lemma example_hθBar0_poly :
    exampleThetaBar0 ∈ exampleHTheta.halfspacePolyhedron examplehTheta0 := by
  rw [← exampleTheta0_def]
  exact exampleThetaBar0_mem_exampleTheta0

private lemma example_hw_mem_poly (k : ℕ) :
    exampleWSeq k ∈ exampleHW.halfspacePolyhedron examplehW := by
  simpa [exampleW_def] using exampleWSeq_mem k

/-- **Unconditional Closed-Loop Non-Vacuity for Homothetic Tube Dual Adaptive MPC (Theorem 1)**:
On the concrete Section 6 system `exampleSystem` with nonzero $x_0$, nonzero alternating
$w_k \in \mathbb{W}$, nonzero $r_k$, and initial candidate `exampleHTInitCand`, there exist
infinite closed-loop trajectories satisfying all Theorem 1 guarantees for all $k \in \mathbb{N}$
together with $u_0 \ne 0$, $x_1 \ne 0$, and nontrivial LMS update $\bar{\theta}_1 \ne
\bar{\theta}_0$. -/
theorem ht_dual_adaptive_mpc_exampleSystem_nonvacuity :
    ∃ (x_seq : ℕ → Fin 2 → ℝ) (u_seq : ℕ → Fin 2 → ℝ)
      (h_θ_seq : ℕ → Fin 4 → ℝ) (θ_bar_seq : ℕ → Fin 2 → ℝ)
      (γ_seq : ℕ → HTOptVariables 2 2 4 4 4 1 4 8 5),
      let x_full := closedLoopStateTrajectory exampleXPre x_seq
      let u_full := closedLoopInputTrajectory exampleUPre u_seq
      x_seq 0 = exampleX0 ∧ h_θ_seq 0 = examplehTheta0 ∧
      θ_bar_seq 0 = exampleThetaBar0 ∧ γ_seq 0 = exampleHTInitCand ∧
      u_seq 0 ≠ 0 ∧ x_seq 1 ≠ 0 ∧ θ_bar_seq 1 ≠ exampleThetaBar0 ∧
      IsSetMembershipSequence exampleSystem (exampleHW.halfspacePolyhedron examplehW)
        exampleHTheta examplehTheta0 x_full u_full 1 h_θ_seq ∧
      (∀ k : ℕ,
        u_seq k = htAppliedControl exampleFeedbackK (exampleRefSeq k) (x_seq k) (γ_seq k) ∧
        x_seq (k + 1) =
          exampleSystem.step exampleThetaStar (x_seq k) (u_seq k) (exampleWSeq k) ∧
        IsRowwiseSetMembershipLPUpdate exampleSystem (exampleHW.halfspacePolyhedron examplehW)
          exampleHTheta (h_θ_seq k) x_full u_full 1 k (h_θ_seq (k + 1)) ∧
        h_θ_seq (k + 1) ≤ h_θ_seq k ∧
        exampleThetaStar ∈ exampleHTheta.halfspacePolyhedron (h_θ_seq k) ∧
        θ_bar_seq (k + 1) =
          lmsUpdate exampleSystem exampleLMSGain
            (exampleHTheta.halfspacePolyhedron (h_θ_seq (k + 1))) (θ_bar_seq k)
            (x_seq k) (u_seq k) (x_seq (k + 1)) ∧
        θ_bar_seq k ∈ exampleHTheta.halfspacePolyhedron (h_θ_seq k) ∧
        IsFeasibleHTOptProblem (by omega : 5 ≤ 8) exampleSystem exampleConstraints exampleHW
          examplehW exampleFeedbackK boxMatrix2 unitBoxVertices2 ((1 / 2 : ℝ) • onesVec 8)
          examplehW exampleHTheta (h_θ_seq k) (θ_bar_seq k) x_full u_full k (x_seq k)
          exampleRefSeq (γ_seq k) ∧
        (x_seq k, u_seq k) ∈ exampleConstraints.carrier ∧
        IsAsymptoticallyStabilizingGain exampleSystem
          (exampleHTheta.halfspacePolyhedron (h_θ_seq k)) exampleFeedbackK ∧
        IsContractiveTubeMatrix exampleSystem
          (exampleHTheta.halfspacePolyhedron (h_θ_seq k)) exampleFeedbackK boxMatrix2
          (141 / 200)) := by
  obtain ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, γ_seq, hx0, hh0, htb0, hγ0, hSMSeq, hAll⟩ :=
    ht_dual_adaptive_mpc_of_rightInverse (by omega : 0 < 8) (by omega : 5 ≤ 8)
      isHTBasePolytope_boxMatrix2 isSupportBoundF_exampleSystem example_hw_bar_poly
      example_hAs1_poly example_hAs2_poly example_hB_poly exampleLMSGain
      example_hθStar_poly example_hθBar0_poly
      example_hw_mem_poly example_hdyn_pre isFeasibleHTOptProblem_exampleSystem
  have hu0 : u_seq 0 = exampleU0 := by
    rw [(hAll 0).1, hx0, hγ0, htAppliedControl_def, tubeControlLaw_def, exampleHTInitCand_v,
      add_zero, exampleU0_def]
  have hx1 : x_seq 1 = exampleX1 := by
    rw [(hAll 0).2.1, hx0, hu0, exampleX1_def]
  have hh1 : h_θ_seq 1 = examplehTheta1 :=
    closedLoop_step0_LP_eq hx0 hu0 hx1 hh0 (hAll 0).2.2.1
  have htb1 : θ_bar_seq 1 = exampleThetaBar1 := by
    rw [(hAll 0).2.2.2.2.2.1, htb0, hx0, hu0, hx1, hh1, exampleThetaBar1_def]
  exact ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, γ_seq, hx0, hh0, htb0, hγ0,
    hu0 ▸ exampleU0_ne_zero, hx1 ▸ exampleX1_ne_zero,
    htb1 ▸ example_lmsUpdate_step0.2.2.2.2.1, hSMSeq, hAll⟩

/-! ### Flexible Tube (FT) & Remark 3 (FT-Approx) Feasibility and Closed-Loop Non-Vacuity -/

/-- Concrete initial FT optimization candidate $\gamma_0^F \in \mathrm{FTOptVariables}$ at $k = 0$
for the Section 6 system ($N = 8$, $N_p = 5$, $\tau = 1$). -/
noncomputable def exampleFTInitCand : FTOptVariables 2 2 4 4 1 4 8 5 where
  hx := fun _ ↦ (1 / 2 : ℝ) • onesVec 4
  hxHat := fun _ ↦ (1 / 2 : ℝ) • onesVec 4
  uBar := Classical.choose
    (exists_setpointSubspace_exampleSystem exampleThetaBar0_mem_exampleTheta0 8 0 exampleRefSeq)
  v := fun _ ↦ 0
  Ψθ := fun _ ↦ 1
  ΨΔ := fun _ ↦ 0
  hθHat := fun _ ↦ examplehTheta0
  xHat := predictedStateRollout exampleSystem exampleFeedbackK exampleThetaBar0 5 0
    exampleX0 exampleRefSeq (fun _ ↦ 0)
  uHat := predictedInputRollout exampleSystem exampleFeedbackK exampleThetaBar0 5 0
    exampleX0 exampleRefSeq (fun _ ↦ 0)

private lemma exampleFTInitCand_hx (l : Fin 9) :
    exampleFTInitCand.hx l = (1 / 2 : ℝ) • onesVec 4 := by rfl
private lemma exampleFTInitCand_hxHat (l : Fin 9) :
    exampleFTInitCand.hxHat l = (1 / 2 : ℝ) • onesVec 4 := by rfl
private lemma exampleFTInitCand_uBar :
    exampleFTInitCand.uBar = Classical.choose
      (exists_setpointSubspace_exampleSystem exampleThetaBar0_mem_exampleTheta0 8 0 exampleRefSeq)
        :=
  by rfl
private lemma exampleFTInitCand_v (l : Fin 9) : exampleFTInitCand.v l = 0 := by rfl
private lemma exampleFTInitCand_Ψθ (l : Fin 5) : exampleFTInitCand.Ψθ l = 1 := by rfl
private lemma exampleFTInitCand_hθHat (l : Fin 9) :
    exampleFTInitCand.hθHat l = examplehTheta0 := by rfl
private lemma exampleFTInitCand_xHat :
    exampleFTInitCand.xHat =
      predictedStateRollout exampleSystem exampleFeedbackK exampleThetaBar0 5 0
        exampleX0 exampleRefSeq (fun _ ↦ 0) := by rfl
private lemma exampleFTInitCand_uHat :
    exampleFTInitCand.uHat =
      predictedInputRollout exampleSystem exampleFeedbackK exampleThetaBar0 5 0
        exampleX0 exampleRefSeq (fun _ ↦ 0) := by rfl

/-- Zero cumulative dual measurement multipliers $\tilde{\Psi}_{\Delta, l|0} = 0$ for the
Remark 3 FT-approx initial candidate. -/
def exampleFTApproxPsiDelta :
    ∀ l : Fin 5, Matrix (Fin 4) (Fin ((1 + (l.val + 1)) * 4)) ℝ :=
  fun _ ↦ 0

private lemma exampleFTApproxPsiDelta_apply (l : Fin 5) : exampleFTApproxPsiDelta l = 0 := by rfl

private theorem exampleFT_constraint_ineq :
    exampleFTLambda1 *ᵥ ((1 / 2 : ℝ) • onesVec 4 + boxMatrix2 *ᵥ exampleRefSeq 0) +
        exampleConstraints.G *ᵥ (0 - exampleFeedbackK *ᵥ exampleRefSeq 0) ≤
      onesVec 8 := by
  intro s
  fin_cases s <;>
    simp [exampleFTLambda1_def, boxDualMultiplier_apply, exampleConstraints_F_apply,
      exampleConstraints_G_apply, exampleFeedbackK_apply, exampleRefSeq_def, boxMatrix2_apply,
      hyperboxMatrix_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_two, onesVec_apply] <;>
    norm_num

private theorem exampleFT_init_mem_tube :
    boxMatrix2 *ᵥ (exampleX0 - exampleRefSeq 0) ≤ (1 / 2 : ℝ) • onesVec 4 := by
  intro i
  fin_cases i <;>
    simp [exampleX0_def, exampleRefSeq_def, boxMatrix2_apply, hyperboxMatrix_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, onesVec_apply] <;>
    norm_num

private lemma example_B_mul_K_r0_bound (θ : Fin 2 → ℝ) (hθ : |θ 1| ≤ 6 / 5) :
    |(exampleSystem.systemB θ *ᵥ (exampleFeedbackK *ᵥ exampleRefSeq 0 - 0)) 0| ≤ 3 / 200 ∧
    |(exampleSystem.systemB θ *ᵥ (exampleFeedbackK *ᵥ exampleRefSeq 0 - 0)) 1| ≤ 3 / 200 := by
  have hθ1 := abs_le.mp hθ
  constructor <;>
  · simp only [sub_zero, UncertainLinearSystem.systemB_def, exampleSystem_B₀, exampleSystem_B,
      exampleB1_def, exampleFeedbackK_apply, exampleRefSeq_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, exampleB0_apply,
      exampleB2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue, Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero, Matrix.zero_apply,
      mul_zero, zero_mul, add_zero]
    norm_num
    rw [abs_le]
    constructor <;> nlinarith

private lemma ftClosedLoopStack_example_entry (i : Fin 4) (r : Fin 3) (c : Fin 2) :
    ftClosedLoopStack exampleSystem exampleFeedbackK boxMatrix2 i r c =
      if r.val = 0 then (boxMatrix2 * (exampleA0 + exampleB0 * exampleFeedbackK)) i c
      else if r.val = 1 then (boxMatrix2 * exampleA1) i c
      else (boxMatrix2 * (exampleB2 * exampleFeedbackK)) i c := by
  fin_cases r <;> dsimp only
  · change ftClosedLoopStack exampleSystem exampleFeedbackK boxMatrix2 i 0 c =
      (boxMatrix2 * (exampleA0 + exampleB0 * exampleFeedbackK)) i c
    rw [ftClosedLoopStack_def, Matrix.of_apply, Fin.cons_zero]
    simp [exampleSystem_A₀, exampleSystem_B₀]
  · change ftClosedLoopStack exampleSystem exampleFeedbackK boxMatrix2 i 1 c =
      (boxMatrix2 * exampleA1) i c
    rw [show (1 : Fin 3) = Fin.succ 0 from rfl, ftClosedLoopStack_def, Matrix.of_apply,
      Fin.cons_succ]
    simp [exampleSystem_A, exampleSystem_B, exampleB1_def]
  · change ftClosedLoopStack exampleSystem exampleFeedbackK boxMatrix2 i 2 c =
      (boxMatrix2 * (exampleB2 * exampleFeedbackK)) i c
    rw [show (2 : Fin 3) = Fin.succ 1 from rfl, ftClosedLoopStack_def, Matrix.of_apply,
      Fin.cons_succ]
    simp [exampleSystem_A, exampleSystem_B, exampleA2_def]

private theorem exampleFT_prop_ineq (i j : Fin 4) :
    dotProduct
        (Matrix.vecMul (extParamVec (exampleVertexMap examplehTheta0 j)) (exampleFTLambda2 i))
        ((1 / 2 : ℝ) • onesVec 4 + boxMatrix2 *ᵥ exampleRefSeq 0) -
      (boxMatrix2 *ᵥ exampleRefSeq 0) i -
      (boxMatrix2 *ᵥ
        (exampleSystem.systemB (exampleVertexMap examplehTheta0 j) *ᵥ
          (exampleFeedbackK *ᵥ exampleRefSeq 0 - 0))) i +
      examplehW i ≤
      ((1 / 2 : ℝ) • onesVec 4) i := by
  have hh_box : ∀ s : Fin 2,
      -examplehTheta0 ⟨2 + s.val, by omega⟩ ≤ examplehTheta0 ⟨s.val, by omega⟩ := fun s ↦ by
    rw [examplehTheta0_def]
    simp only [Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
    norm_num
  have hj_mem : exampleVertexMap examplehTheta0 j ∈ exampleTheta0 := by
    rw [exampleTheta0_def, exampleHTheta_def, boxMatrix2_def, exampleVertexMap_def]
    exact hyperboxVertices_mem_halfspacePolyhedron hh_box j
  have hnorm := (vecInfNorm_fin2_le_iff _ _).mp ((mem_exampleTheta0_iff _).mp hj_mem)
  have h_nonneg :
      ∀ c : Fin 4,
        0 ≤ Matrix.vecMul (extParamVec (exampleVertexMap examplehTheta0 j))
          (exampleFTLambda2 i) c :=
    ((isFeasibleFTPropagationMultiplier_def _ _ _ _ _ _).mp
      (isFeasibleFTPropagationMultiplier_exampleSystem i)).1 j
  have h_rhs_le :
      (1 / 2 : ℝ) • onesVec 4 + boxMatrix2 *ᵥ exampleRefSeq 0 ≤ (51 / 100 : ℝ) • onesVec 4 := by
    intro c
    fin_cases c <;>
      simp [exampleRefSeq_def, boxMatrix2_apply, hyperboxMatrix_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, onesVec_apply] <;>
      norm_num
  have h_dot_le :
      dotProduct
          (Matrix.vecMul (extParamVec (exampleVertexMap examplehTheta0 j)) (exampleFTLambda2 i))
          ((1 / 2 : ℝ) • onesVec 4 + boxMatrix2 *ᵥ exampleRefSeq 0) ≤
        dotProduct
          (Matrix.vecMul (extParamVec (exampleVertexMap examplehTheta0 j)) (exampleFTLambda2 i))
          ((51 / 100 : ℝ) • onesVec 4) :=
    dotProduct_mono_right_of_nonneg h_nonneg h_rhs_le
  have h_dot_num :
      dotProduct
          (Matrix.vecMul (extParamVec (exampleVertexMap examplehTheta0 j)) (exampleFTLambda2 i))
          ((1 / 2 : ℝ) • onesVec 4 + boxMatrix2 *ᵥ exampleRefSeq 0) ≤
        36 / 100 := by
    refine le_trans h_dot_le ?_
    rw [exampleFTLambda2_def, dotProduct_vecMul_boxFTPropagationMultiplier_smul_onesVec]
    fin_cases i <;>
      simp only [ftClosedLoopStack_example_entry, boxMatrix2_apply, hyperboxMatrix_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, exampleA0_apply, exampleA1_apply,
        exampleB0_apply, exampleB2_apply, exampleFeedbackK_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Fin.val_two, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff, mul_zero,
        add_zero] <;>
      norm_num
  have h_ref_bound :
      ∀ r : Fin 4, |(boxMatrix2 *ᵥ exampleRefSeq 0) r| ≤ 1 / 100 := fun r ↦ by
    fin_cases r <;>
      simp [exampleRefSeq_def, boxMatrix2_apply, hyperboxMatrix_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] <;>
      norm_num
  have h_B := example_B_mul_K_r0_bound (exampleVertexMap examplehTheta0 j) hnorm.2
  have h_B_bound :
      |(boxMatrix2 *ᵥ
        (exampleSystem.systemB (exampleVertexMap examplehTheta0 j) *ᵥ
          (exampleFeedbackK *ᵥ exampleRefSeq 0 - 0))) i| ≤ 3 / 200 := by
    fin_cases i
    · change |(boxMatrix2 *ᵥ _) 0| ≤ 3 / 200; simpa [boxMatrix2_mulVec_zero] using h_B.1
    · change |(boxMatrix2 *ᵥ _) 1| ≤ 3 / 200; simpa [boxMatrix2_mulVec_one] using h_B.2
    · change |(boxMatrix2 *ᵥ _) 2| ≤ 3 / 200; simpa [boxMatrix2_mulVec_two, abs_neg] using h_B.1
    · change |(boxMatrix2 *ᵥ _) 3| ≤ 3 / 200; simpa [boxMatrix2_mulVec_three, abs_neg] using h_B.2
  have h_r := (abs_le.mp (h_ref_bound i)).1
  have h_b := (abs_le.mp h_B_bound).1
  have h_w : examplehW i = 1 / 10 := by simp [examplehW_def, onesVec_apply]
  have h_rhs : ((1 / 2 : ℝ) • onesVec 4) i = 1 / 2 := by simp [onesVec_apply]
  rw [h_w, h_rhs]
  linarith

private theorem exampleFT_rst_term_pst :
    SatisfiesFTRSTConstraints exampleSystem exampleConstraints exampleFeedbackK boxMatrix2
        examplehW (exampleVertexMap examplehTheta0)
        (fun _ ↦ exampleFTLambda1) (fun _ ↦ exampleFTLambda2) 0 exampleX0 exampleRefSeq
        exampleFTInitCand.hx (fun l : Fin 8 ↦ exampleFTInitCand.v l.castSucc) ∧
    SatisfiesFTTerminalConstraints exampleSystem exampleConstraints exampleFeedbackK boxMatrix2
        examplehW (exampleVertexMap examplehTheta0) exampleFTLambda1 exampleFTLambda2
        (exampleRefSeq (0 + 8)) (exampleFTInitCand.hx (Fin.last 8))
        (exampleFTInitCand.v (Fin.last 8)) ∧
    SatisfiesFTPSTConstraints exampleSystem exampleFeedbackK boxMatrix2 examplehW
        (fun l : Fin 8 ↦ exampleVertexMap (exampleFTInitCand.hθHat l.castSucc))
        (fun _ ↦ exampleFTLambda2) 0 exampleX0 exampleRefSeq
        exampleFTInitCand.hxHat (fun l : Fin 8 ↦ exampleFTInitCand.v l.castSucc) := by
  have hRef_eq : ∀ t : ℕ, exampleRefSeq t = exampleRefSeq 0 := fun _ ↦ rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [satisfiesFTRSTConstraints_def]
    refine ⟨fun l ↦ ?_, ?_, fun l i j ↦ ?_⟩
    · simp only [exampleFTInitCand_hx, exampleFTInitCand_v, hRef_eq (0 + l.val)]
      exact exampleFT_constraint_ineq
    · simp only [exampleFTInitCand_hx]
      exact exampleFT_init_mem_tube
    · simp only [exampleFTInitCand_hx, exampleFTInitCand_v, hRef_eq (0 + l.val),
        hRef_eq (0 + l.val + 1)]
      exact exampleFT_prop_ineq i j
  · rw [satisfiesFTTerminalConstraints_def]
    refine ⟨?_, fun i j ↦ ?_⟩
    · simp only [exampleFTInitCand_hx, exampleFTInitCand_v, hRef_eq (0 + 8)]
      exact exampleFT_constraint_ineq
    · simp only [exampleFTInitCand_hx, exampleFTInitCand_v, hRef_eq (0 + 8)]
      exact exampleFT_prop_ineq i j
  · rw [satisfiesFTPSTConstraints_def]
    refine ⟨?_, fun l i j ↦ ?_⟩
    · simp only [exampleFTInitCand_hxHat]
      exact exampleFT_init_mem_tube
    · simp only [exampleFTInitCand_hxHat, exampleFTInitCand_v, exampleFTInitCand_hθHat,
        hRef_eq (0 + l.val), hRef_eq (0 + l.val + 1)]
      exact exampleFT_prop_ineq i j

/-- Concrete initial feasibility of Problem (43) (`IsFeasibleFTOptProblem`) at $k = 0$ on the
Section 6 system `exampleSystem` with nonzero $x_0, r_0$. -/
theorem isFeasibleFTOptProblem_exampleSystem :
    IsFeasibleFTOptProblem (by omega : 5 ≤ 8) exampleSystem exampleConstraints exampleHW
      examplehW exampleFeedbackK boxMatrix2 examplehW exampleHTheta examplehTheta0
      exampleVertexMap (fun _ ↦ exampleFTLambda1) (fun _ ↦ exampleFTLambda2)
      exampleFTLambda1 exampleFTLambda2 exampleThetaBar0 exampleXPre exampleUPre 0
      exampleX0 exampleRefSeq exampleFTInitCand := by
  have hSetpoint :
      SatisfiesSetpointSubspace exampleSystem exampleThetaBar0 8 0 exampleRefSeq
        exampleFTInitCand.uBar := by
    rw [exampleFTInitCand_uBar]
    exact Classical.choose_spec
      (exists_setpointSubspace_exampleSystem exampleThetaBar0_mem_exampleTheta0 8 0 exampleRefSeq)
  rcases exampleFT_rst_term_pst with ⟨hRST, hTerm, hPST⟩
  have hPred :
      SatisfiesPredictedMeasurements exampleSystem exampleFeedbackK exampleThetaBar0 5 0
        exampleX0 exampleRefSeq (fun l : Fin 5 ↦ exampleFTInitCand.v ⟨l.val, by omega⟩)
        exampleFTInitCand.xHat exampleFTInitCand.uHat := by
    have hv : (fun l : Fin 5 ↦ exampleFTInitCand.v ⟨l.val, by omega⟩) = fun _ ↦ 0 := by
      funext _; exact exampleFTInitCand_v _
    rw [hv, exampleFTInitCand_xHat, exampleFTInitCand_uHat]
    exact satisfiesPredictedMeasurements_rollout exampleSystem exampleFeedbackK exampleThetaBar0
      5 0 exampleX0 exampleRefSeq (fun _ ↦ 0)
  have hDual :=
    satisfiesEPPSDualHorizon_const (by omega : 5 ≤ 8) exampleHTheta examplehTheta0
      (fun l : Fin 5 ↦ predictedDeltaMatrix exampleSystem exampleHW
        (combinedPredState exampleXPre (extendFinState exampleFTInitCand.xHat) (0 : ℤ))
        (combinedPredInput exampleUPre (extendFinInput exampleFTInitCand.uHat) (0 : ℤ))
        1 ((l.val : ℤ) + 1))
      (fun l : Fin 5 ↦ predictedDeltaRHS exampleSystem exampleHW examplehW
        (combinedPredState exampleXPre (extendFinState exampleFTInitCand.xHat) (0 : ℤ))
        (combinedPredInput exampleUPre (extendFinInput exampleFTInitCand.uHat) (0 : ℤ))
        1 ((l.val : ℤ) + 1))
  rw [isFeasibleFTOptProblem_def]
  exact ⟨hSetpoint, hRST, hTerm, hPred, hDual, hPST⟩

/-- **Unconditional Closed-Loop Non-Vacuity for Flexible Tube Dual Adaptive MPC (Theorem 1)**:
On the concrete Section 6 system `exampleSystem` with nonzero $x_0$, nonzero alternating
$w_k \in \mathbb{W}$, nonzero $r_k$, and initial candidate `exampleFTInitCand`, there exist
infinite closed-loop trajectories satisfying all Theorem 1 (FT) guarantees for all $k \in
\mathbb{N}$ together with $u_0 \ne 0$, $x_1 \ne 0$, and nontrivial LMS update $\bar{\theta}_1 \ne
\bar{\theta}_0$. -/
theorem ft_dual_adaptive_mpc_exampleSystem_nonvacuity :
    ∃ (x_seq : ℕ → Fin 2 → ℝ) (u_seq : ℕ → Fin 2 → ℝ) (h_θ_seq : ℕ → Fin 4 → ℝ)
      (θ_bar_seq : ℕ → Fin 2 → ℝ) (Λ₁_seq : ℕ → Fin 8 → Matrix (Fin 8) (Fin 4) ℝ)
      (Λ₂_seq : ℕ → Fin 8 → Fin 4 → Matrix (Fin 3) (Fin 4) ℝ)
      (γ_seq : ℕ → FTOptVariables 2 2 4 4 1 4 8 5),
      let x_full := closedLoopStateTrajectory exampleXPre x_seq
      let u_full := closedLoopInputTrajectory exampleUPre u_seq
      x_seq 0 = exampleX0 ∧ h_θ_seq 0 = examplehTheta0 ∧ θ_bar_seq 0 = exampleThetaBar0 ∧
      Λ₁_seq 0 = (fun _ ↦ exampleFTLambda1) ∧ Λ₂_seq 0 = (fun _ ↦ exampleFTLambda2) ∧
      γ_seq 0 = exampleFTInitCand ∧
      u_seq 0 ≠ 0 ∧ x_seq 1 ≠ 0 ∧ θ_bar_seq 1 ≠ exampleThetaBar0 ∧
      IsSetMembershipSequence exampleSystem (exampleHW.halfspacePolyhedron examplehW)
        exampleHTheta examplehTheta0 x_full u_full 1 h_θ_seq ∧
      (∀ k : ℕ,
        u_seq k = ftAppliedControl exampleFeedbackK (exampleRefSeq k) (x_seq k) (γ_seq k) ∧
        x_seq (k + 1) =
          exampleSystem.step exampleThetaStar (x_seq k) (u_seq k) (exampleWSeq k) ∧
        IsRowwiseSetMembershipLPUpdate exampleSystem (exampleHW.halfspacePolyhedron examplehW)
          exampleHTheta (h_θ_seq k) x_full u_full 1 k (h_θ_seq (k + 1)) ∧
        h_θ_seq (k + 1) ≤ h_θ_seq k ∧
        exampleThetaStar ∈ exampleHTheta.halfspacePolyhedron (h_θ_seq k) ∧
        θ_bar_seq (k + 1) =
          lmsUpdate exampleSystem exampleLMSGain
            (exampleHTheta.halfspacePolyhedron (h_θ_seq (k + 1))) (θ_bar_seq k)
            (x_seq k) (u_seq k) (x_seq (k + 1)) ∧
        θ_bar_seq k ∈ exampleHTheta.halfspacePolyhedron (h_θ_seq k) ∧
        (∀ l : Fin 8,
          IsFeasibleFTConstraintMultiplier exampleConstraints exampleFeedbackK boxMatrix2
            (Λ₁_seq k l)) ∧
        (∀ (l : Fin 8) (i : Fin 4),
          IsFeasibleFTPropagationMultiplier exampleSystem exampleFeedbackK boxMatrix2
            (exampleVertexMap (h_θ_seq k)) i (Λ₂_seq k l i)) ∧
        (∀ i : Fin 4,
          IsFeasibleFTPropagationMultiplier exampleSystem exampleFeedbackK boxMatrix2
            (exampleVertexMap (h_θ_seq k)) i (exampleFTLambda2 i)) ∧
        IsFeasibleFTOptProblem (by omega : 5 ≤ 8) exampleSystem exampleConstraints exampleHW
          examplehW exampleFeedbackK boxMatrix2 examplehW exampleHTheta (h_θ_seq k)
          exampleVertexMap (Λ₁_seq k) (Λ₂_seq k) exampleFTLambda1 exampleFTLambda2
          (θ_bar_seq k) x_full u_full k (x_seq k) exampleRefSeq (γ_seq k) ∧
        (x_seq k, u_seq k) ∈ exampleConstraints.carrier ∧
        IsAsymptoticallyStabilizingGain exampleSystem
          (exampleHTheta.halfspacePolyhedron (h_θ_seq k)) exampleFeedbackK ∧
        IsContractiveTubeMatrix exampleSystem
          (exampleHTheta.halfspacePolyhedron (h_θ_seq k)) exampleFeedbackK boxMatrix2
          (141 / 200)) := by
  obtain ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, Λ₁_seq, Λ₂_seq, γ_seq,
      hx0, hh0, htb0, hL10, hL20, hγ0, hSMSeq, hAll⟩ :=
    ft_dual_adaptive_mpc_of_rightInverse (by omega : 0 < 8) (by omega : 5 ≤ 8)
      example_hw_bar_poly example_hHull
      (fun _ ↦ isFeasibleFTConstraintMultiplier_exampleSystem)
      isFeasibleFTConstraintMultiplier_exampleSystem
      (fun _ ↦ isFeasibleFTPropagationMultiplier_exampleSystem)
      isFeasibleFTPropagationMultiplier_exampleSystem
      example_hAs1_poly example_hAs2_poly example_hB_poly exampleLMSGain
      example_hθStar_poly example_hθBar0_poly
      example_hw_mem_poly example_hdyn_pre isFeasibleFTOptProblem_exampleSystem
  have hu0 : u_seq 0 = exampleU0 := by
    rw [(hAll 0).1, hx0, hγ0, ftAppliedControl_def, tubeControlLaw_def, exampleFTInitCand_v,
      add_zero, exampleU0_def]
  have hx1 : x_seq 1 = exampleX1 := by
    rw [(hAll 0).2.1, hx0, hu0, exampleX1_def]
  have hh1 : h_θ_seq 1 = examplehTheta1 :=
    closedLoop_step0_LP_eq hx0 hu0 hx1 hh0 (hAll 0).2.2.1
  have htb1 : θ_bar_seq 1 = exampleThetaBar1 := by
    rw [(hAll 0).2.2.2.2.2.1, htb0, hx0, hu0, hx1, hh1, exampleThetaBar1_def]
  exact ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, Λ₁_seq, Λ₂_seq, γ_seq,
    hx0, hh0, htb0, hL10, hL20, hγ0,
    hu0 ▸ exampleU0_ne_zero, hx1 ▸ exampleX1_ne_zero,
    htb1 ▸ example_lmsUpdate_step0.2.2.2.2.1, hSMSeq, hAll⟩

/-- Concrete initial feasibility of Remark 3 Problem (45) (`IsFeasibleFTOptProblemApprox`) at
$k = 0$ on the Section 6 system `exampleSystem` with nonzero $x_0, r_0$. -/
theorem isFeasibleFTOptProblemApprox_exampleSystem :
    IsFeasibleFTOptProblemApprox (by omega : 5 ≤ 8) exampleSystem exampleConstraints exampleHW
      examplehW exampleFeedbackK boxMatrix2 examplehW exampleHTheta examplehTheta0
      exampleVertexMap (fun _ ↦ exampleFTLambda1) (fun _ ↦ exampleFTLambda2)
      exampleFTLambda1 exampleFTLambda2 exampleThetaBar0 exampleXPre exampleUPre 0
      exampleX0 exampleRefSeq exampleFTInitCand.hx exampleFTInitCand.hxHat
      exampleFTInitCand.uBar exampleFTInitCand.v exampleFTInitCand.Ψθ exampleFTApproxPsiDelta
      exampleFTInitCand.hθHat exampleFTInitCand.xHat exampleFTInitCand.uHat := by
  have hSetpoint :
      SatisfiesSetpointSubspace exampleSystem exampleThetaBar0 8 0 exampleRefSeq
        exampleFTInitCand.uBar := by
    rw [exampleFTInitCand_uBar]
    exact Classical.choose_spec
      (exists_setpointSubspace_exampleSystem exampleThetaBar0_mem_exampleTheta0 8 0 exampleRefSeq)
  rcases exampleFT_rst_term_pst with ⟨hRST, hTerm, hPST⟩
  have hPred :
      SatisfiesPredictedMeasurements exampleSystem exampleFeedbackK exampleThetaBar0 5 0
        exampleX0 exampleRefSeq (fun l : Fin 5 ↦ exampleFTInitCand.v ⟨l.val, by omega⟩)
        exampleFTInitCand.xHat exampleFTInitCand.uHat := by
    have hv : (fun l : Fin 5 ↦ exampleFTInitCand.v ⟨l.val, by omega⟩) = fun _ ↦ 0 := by
      funext _; exact exampleFTInitCand_v _
    rw [hv, exampleFTInitCand_xHat, exampleFTInitCand_uHat]
    exact satisfiesPredictedMeasurements_rollout exampleSystem exampleFeedbackK exampleThetaBar0
      5 0 exampleX0 exampleRefSeq (fun _ ↦ 0)
  have hDual :
      ∀ l : Fin 5, SatisfiesEPPSDualApproxStep exampleHTheta examplehTheta0
        (predictedDeltaMatrix exampleSystem exampleHW
          (combinedPredState exampleXPre (extendFinState exampleFTInitCand.xHat) (0 : ℤ))
          (combinedPredInput exampleUPre (extendFinInput exampleFTInitCand.uHat) (0 : ℤ))
          (1 + (l.val + 1)) ((l.val : ℤ) + 1))
        (predictedDeltaRHS exampleSystem exampleHW examplehW
          (combinedPredState exampleXPre (extendFinState exampleFTInitCand.xHat) (0 : ℤ))
          (combinedPredInput exampleUPre (extendFinInput exampleFTInitCand.uHat) (0 : ℤ))
          (1 + (l.val + 1)) ((l.val : ℤ) + 1))
        (exampleFTInitCand.Ψθ l) (exampleFTApproxPsiDelta l)
        (exampleFTInitCand.hθHat ⟨l.val + 1, by omega⟩) := fun l ↦ by
    rw [satisfiesEPPSDualApproxStep_def]
    simp only [exampleFTInitCand_Ψθ, exampleFTApproxPsiDelta_apply, exampleFTInitCand_hθHat]
    exact satisfiesEPPSDualStep_identity exampleHTheta examplehTheta0 _ _
  rw [isFeasibleFTOptProblemApprox_def]
  refine ⟨hSetpoint, hRST, hTerm, hPred, exampleFTInitCand_hθHat 0, hDual, ?_, hPST⟩
  intro l _
  simp only [exampleFTInitCand_hθHat]

/-- **Unconditional Closed-Loop Non-Vacuity for Remark 3 Approximate Flexible Tube Dual Adaptive MPC
(Theorem 1)**: On the concrete Section 6 system `exampleSystem` with nonzero $x_0$, nonzero
alternating $w_k \in \mathbb{W}$, nonzero $r_k$, and initial Remark 3 candidate, there exist
infinite closed-loop trajectories satisfying `FTApproxClosedLoopStep` for all $k \in \mathbb{N}$
and $u_0 \ne 0$. -/
theorem ft_approx_dual_adaptive_mpc_exampleSystem_nonvacuity :
    ∃ (x_seq : ℕ → Fin 2 → ℝ) (u_seq : ℕ → Fin 2 → ℝ) (h_θ_seq : ℕ → Fin 4 → ℝ)
      (θ_bar_seq : ℕ → Fin 2 → ℝ) (Λ₁_seq : ℕ → Fin 8 → Matrix (Fin 8) (Fin 4) ℝ)
      (Λ₂_seq : ℕ → Fin 8 → Fin 4 → Matrix (Fin 3) (Fin 4) ℝ)
      (hx_seq hxHat_seq : ℕ → Fin 9 → Fin 4 → ℝ)
      (uBar_seq v_seq : ℕ → Fin 9 → Fin 2 → ℝ)
      (Ψθ_seq : ℕ → Fin 5 → Matrix (Fin 4) (Fin 4) ℝ)
      (ΨΔTilde_seq : ℕ → ∀ l : Fin 5, Matrix (Fin 4) (Fin ((1 + (l.val + 1)) * 4)) ℝ)
      (hθHat_seq : ℕ → Fin 9 → Fin 4 → ℝ)
      (xHat_seq : ℕ → Fin 6 → Fin 2 → ℝ) (uHat_seq : ℕ → Fin 5 → Fin 2 → ℝ),
      let x_full := closedLoopStateTrajectory exampleXPre x_seq
      let u_full := closedLoopInputTrajectory exampleUPre u_seq
      x_seq 0 = exampleX0 ∧ h_θ_seq 0 = examplehTheta0 ∧ θ_bar_seq 0 = exampleThetaBar0 ∧
      Λ₁_seq 0 = (fun _ ↦ exampleFTLambda1) ∧ Λ₂_seq 0 = (fun _ ↦ exampleFTLambda2) ∧
      hx_seq 0 = exampleFTInitCand.hx ∧ hxHat_seq 0 = exampleFTInitCand.hxHat ∧
      uBar_seq 0 = exampleFTInitCand.uBar ∧ v_seq 0 = exampleFTInitCand.v ∧
      Ψθ_seq 0 = exampleFTInitCand.Ψθ ∧ ΨΔTilde_seq 0 = exampleFTApproxPsiDelta ∧
      hθHat_seq 0 = exampleFTInitCand.hθHat ∧ xHat_seq 0 = exampleFTInitCand.xHat ∧
      uHat_seq 0 = exampleFTInitCand.uHat ∧ u_seq 0 ≠ 0 ∧
      IsSetMembershipSequence exampleSystem (exampleHW.halfspacePolyhedron examplehW)
        exampleHTheta examplehTheta0 x_full u_full 1 h_θ_seq ∧
      (∀ k : ℕ, FTApproxClosedLoopStep 1 (by omega : 5 ≤ 8) exampleSystem exampleConstraints
        exampleHW examplehW exampleFeedbackK boxMatrix2 examplehW exampleHTheta exampleVertexMap
        exampleFTLambda1 exampleFTLambda2 exampleLMSGain (141 / 200) exampleThetaStar exampleWSeq
        exampleRefSeq x_full u_full x_seq u_seq h_θ_seq θ_bar_seq Λ₁_seq Λ₂_seq
        hx_seq hxHat_seq uBar_seq v_seq Ψθ_seq ΨΔTilde_seq hθHat_seq xHat_seq uHat_seq k) := by
  obtain ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, Λ₁_seq, Λ₂_seq, hx_seq, hxHat_seq,
      uBar_seq, v_seq, Ψθ_seq, ΨΔTilde_seq, hθHat_seq, xHat_seq, uHat_seq,
      hx0, hh0, htb0, hL10, hL20, hhx0, hhxh0, hub0, hv0, hPsi0, hPsiD0, hth0, hxh0, huh0,
      hSMSeq, hAll⟩ :=
    ft_approx_dual_adaptive_mpc_of_rightInverse (by omega : 0 < 8) (by omega : 5 ≤ 8)
      example_hw_bar_poly example_hHull
      (fun _ ↦ isFeasibleFTConstraintMultiplier_exampleSystem)
      isFeasibleFTConstraintMultiplier_exampleSystem
      (fun _ ↦ isFeasibleFTPropagationMultiplier_exampleSystem)
      isFeasibleFTPropagationMultiplier_exampleSystem
      example_hAs1_poly example_hAs2_poly example_hB_poly exampleLMSGain
      example_hθStar_poly example_hθBar0_poly
      example_hw_mem_poly example_hdyn_pre isFeasibleFTOptProblemApprox_exampleSystem
  have hu0 : u_seq 0 = exampleU0 := by
    rw [(hAll 0).u_eq, hx0, hv0, tubeControlLaw_def, exampleFTInitCand_v, add_zero, exampleU0_def]
  exact ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, Λ₁_seq, Λ₂_seq, hx_seq, hxHat_seq,
    uBar_seq, v_seq, Ψθ_seq, ΨΔTilde_seq, hθHat_seq, xHat_seq, uHat_seq,
    hx0, hh0, htb0, hL10, hL20, hhx0, hhxh0, hub0, hv0, hPsi0, hPsiD0, hth0, hxh0, huh0,
    hu0 ▸ exampleU0_ne_zero, hSMSeq, hAll⟩

/-! ### Joint Master Unconditional Non-Vacuity Theorem -/

/-- **Joint Master Intended-Domain Non-Vacuity Theorem (Section 6)**:
Completely unconditional, zero-hypothesis, standard-Lean-axioms-only joint witness simultaneously
establishing all standing assumptions, nonzero state/disturbance/reference trajectories,
nontrivial projected LMS parameter adaptation with Lemma 1, and full closed-loop **Theorem 1**
trajectories across all three formulations (HT, FT, and Remark 3 FT-approx). -/
theorem example_dual_adaptive_mpc_joint_nonvacuity :
    IsValidCostWeights exampleQ exampleR ∧ IsCompact exampleTheta0 ∧ IsCompact exampleW ∧
    IsCompact exampleConstraints.carrier ∧ IsHTBasePolytope boxMatrix2 unitBoxVertices2 ∧
    IsSupportBoundF exampleConstraints exampleFeedbackK boxMatrix2 ((1 / 2 : ℝ) • onesVec 8) ∧
    IsSupportBoundW exampleW boxMatrix2 examplehW ∧
    (∀ h : Fin 4 → ℝ, (exampleHTheta.halfspacePolyhedron h).Nonempty →
      exampleHTheta.halfspacePolyhedron h = convexHull ℝ (Set.range (exampleVertexMap h))) ∧
    IsAsymptoticallyStabilizingGain exampleSystem exampleTheta0 exampleFeedbackK ∧
    IsContractiveTubeMatrix exampleSystem exampleTheta0 exampleFeedbackK boxMatrix2
      (141 / 200) ∧
    (∀ θ ∈ exampleTheta0,
      ∃ B_right : Matrix (Fin 2) (Fin 2) ℝ, exampleSystem.systemB θ * B_right = 1) ∧
    exampleThetaStar ∈ exampleTheta0 ∧ exampleThetaBar0 ∈ exampleTheta0 ∧ exampleX0 ≠ 0 ∧
    (∀ k : ℕ, exampleWSeq k ∈ exampleW ∧ exampleWSeq k ≠ 0) ∧
    (∀ k : ℕ, exampleRefSeq k ≠ 0) ∧
    (IsRowwiseSetMembershipLPUpdate exampleSystem exampleW exampleHTheta examplehTheta0
      exampleStep0StateHist exampleStep0InputHist 1 0 examplehTheta1 ∧
      examplehTheta1 ≤ examplehTheta0 ∧
      exampleThetaBar1 ∈ exampleHTheta.halfspacePolyhedron examplehTheta1 ∧
      exampleThetaBar1 ≠ exampleThetaBar0 ∧
      exampleThetaStar ∈ exampleHTheta.halfspacePolyhedron examplehTheta1) ∧
    (IsFeasibleHTOptProblem (by omega : 5 ≤ 8) exampleSystem exampleConstraints exampleHW
      examplehW exampleFeedbackK boxMatrix2 unitBoxVertices2 ((1 / 2 : ℝ) • onesVec 8)
      examplehW exampleHTheta examplehTheta0 exampleThetaBar0 exampleXPre exampleUPre 0
      exampleX0 exampleRefSeq exampleHTInitCand) ∧
    (IsFeasibleFTOptProblem (by omega : 5 ≤ 8) exampleSystem exampleConstraints exampleHW
      examplehW exampleFeedbackK boxMatrix2 examplehW exampleHTheta examplehTheta0
      exampleVertexMap (fun _ ↦ exampleFTLambda1) (fun _ ↦ exampleFTLambda2)
      exampleFTLambda1 exampleFTLambda2 exampleThetaBar0 exampleXPre exampleUPre 0
      exampleX0 exampleRefSeq exampleFTInitCand) ∧
    (IsFeasibleFTOptProblemApprox (by omega : 5 ≤ 8) exampleSystem exampleConstraints exampleHW
      examplehW exampleFeedbackK boxMatrix2 examplehW exampleHTheta examplehTheta0
      exampleVertexMap (fun _ ↦ exampleFTLambda1) (fun _ ↦ exampleFTLambda2)
      exampleFTLambda1 exampleFTLambda2 exampleThetaBar0 exampleXPre exampleUPre 0
      exampleX0 exampleRefSeq exampleFTInitCand.hx exampleFTInitCand.hxHat
      exampleFTInitCand.uBar exampleFTInitCand.v exampleFTInitCand.Ψθ exampleFTApproxPsiDelta
      exampleFTInitCand.hθHat exampleFTInitCand.xHat exampleFTInitCand.uHat) ∧
    (∃ (x_seq : ℕ → Fin 2 → ℝ) (u_seq : ℕ → Fin 2 → ℝ) (h_θ_seq : ℕ → Fin 4 → ℝ)
      (θ_bar_seq : ℕ → Fin 2 → ℝ) (γ_seq : ℕ → HTOptVariables 2 2 4 4 4 1 4 8 5),
      let x_full := closedLoopStateTrajectory exampleXPre x_seq
      let u_full := closedLoopInputTrajectory exampleUPre u_seq
      x_seq 0 = exampleX0 ∧ h_θ_seq 0 = examplehTheta0 ∧ θ_bar_seq 0 = exampleThetaBar0 ∧
      γ_seq 0 = exampleHTInitCand ∧ u_seq 0 ≠ 0 ∧ x_seq 1 ≠ 0 ∧
      θ_bar_seq 1 ≠ exampleThetaBar0 ∧
      IsSetMembershipSequence exampleSystem (exampleHW.halfspacePolyhedron examplehW)
        exampleHTheta examplehTheta0 x_full u_full 1 h_θ_seq ∧
      (∀ k : ℕ,
        u_seq k = htAppliedControl exampleFeedbackK (exampleRefSeq k) (x_seq k) (γ_seq k) ∧
        x_seq (k + 1) =
          exampleSystem.step exampleThetaStar (x_seq k) (u_seq k) (exampleWSeq k) ∧
        IsRowwiseSetMembershipLPUpdate exampleSystem (exampleHW.halfspacePolyhedron examplehW)
          exampleHTheta (h_θ_seq k) x_full u_full 1 k (h_θ_seq (k + 1)) ∧
        h_θ_seq (k + 1) ≤ h_θ_seq k ∧
        exampleThetaStar ∈ exampleHTheta.halfspacePolyhedron (h_θ_seq k) ∧
        θ_bar_seq (k + 1) = lmsUpdate exampleSystem exampleLMSGain
          (exampleHTheta.halfspacePolyhedron (h_θ_seq (k + 1))) (θ_bar_seq k)
          (x_seq k) (u_seq k) (x_seq (k + 1)) ∧
        θ_bar_seq k ∈ exampleHTheta.halfspacePolyhedron (h_θ_seq k) ∧
        IsFeasibleHTOptProblem (by omega : 5 ≤ 8) exampleSystem exampleConstraints exampleHW
          examplehW exampleFeedbackK boxMatrix2 unitBoxVertices2 ((1 / 2 : ℝ) • onesVec 8)
          examplehW exampleHTheta (h_θ_seq k) (θ_bar_seq k) x_full u_full k (x_seq k)
          exampleRefSeq (γ_seq k) ∧
        (x_seq k, u_seq k) ∈ exampleConstraints.carrier ∧
        IsAsymptoticallyStabilizingGain exampleSystem
          (exampleHTheta.halfspacePolyhedron (h_θ_seq k)) exampleFeedbackK ∧
        IsContractiveTubeMatrix exampleSystem
          (exampleHTheta.halfspacePolyhedron (h_θ_seq k)) exampleFeedbackK boxMatrix2
          (141 / 200))) ∧
    (∃ (x_seq : ℕ → Fin 2 → ℝ) (u_seq : ℕ → Fin 2 → ℝ) (h_θ_seq : ℕ → Fin 4 → ℝ)
      (θ_bar_seq : ℕ → Fin 2 → ℝ) (Λ₁_seq : ℕ → Fin 8 → Matrix (Fin 8) (Fin 4) ℝ)
      (Λ₂_seq : ℕ → Fin 8 → Fin 4 → Matrix (Fin 3) (Fin 4) ℝ)
      (γ_seq : ℕ → FTOptVariables 2 2 4 4 1 4 8 5),
      let x_full := closedLoopStateTrajectory exampleXPre x_seq
      let u_full := closedLoopInputTrajectory exampleUPre u_seq
      x_seq 0 = exampleX0 ∧ h_θ_seq 0 = examplehTheta0 ∧ θ_bar_seq 0 = exampleThetaBar0 ∧
      Λ₁_seq 0 = (fun _ ↦ exampleFTLambda1) ∧ Λ₂_seq 0 = (fun _ ↦ exampleFTLambda2) ∧
      γ_seq 0 = exampleFTInitCand ∧ u_seq 0 ≠ 0 ∧ x_seq 1 ≠ 0 ∧
      θ_bar_seq 1 ≠ exampleThetaBar0 ∧
      IsSetMembershipSequence exampleSystem (exampleHW.halfspacePolyhedron examplehW)
        exampleHTheta examplehTheta0 x_full u_full 1 h_θ_seq ∧
      (∀ k : ℕ,
        u_seq k = ftAppliedControl exampleFeedbackK (exampleRefSeq k) (x_seq k) (γ_seq k) ∧
        x_seq (k + 1) =
          exampleSystem.step exampleThetaStar (x_seq k) (u_seq k) (exampleWSeq k) ∧
        IsRowwiseSetMembershipLPUpdate exampleSystem (exampleHW.halfspacePolyhedron examplehW)
          exampleHTheta (h_θ_seq k) x_full u_full 1 k (h_θ_seq (k + 1)) ∧
        h_θ_seq (k + 1) ≤ h_θ_seq k ∧
        exampleThetaStar ∈ exampleHTheta.halfspacePolyhedron (h_θ_seq k) ∧
        θ_bar_seq (k + 1) = lmsUpdate exampleSystem exampleLMSGain
          (exampleHTheta.halfspacePolyhedron (h_θ_seq (k + 1))) (θ_bar_seq k)
          (x_seq k) (u_seq k) (x_seq (k + 1)) ∧
        θ_bar_seq k ∈ exampleHTheta.halfspacePolyhedron (h_θ_seq k) ∧
        (∀ l : Fin 8, IsFeasibleFTConstraintMultiplier exampleConstraints exampleFeedbackK
          boxMatrix2 (Λ₁_seq k l)) ∧
        (∀ (l : Fin 8) (i : Fin 4), IsFeasibleFTPropagationMultiplier exampleSystem
          exampleFeedbackK boxMatrix2 (exampleVertexMap (h_θ_seq k)) i (Λ₂_seq k l i)) ∧
        (∀ i : Fin 4, IsFeasibleFTPropagationMultiplier exampleSystem exampleFeedbackK boxMatrix2
          (exampleVertexMap (h_θ_seq k)) i (exampleFTLambda2 i)) ∧
        IsFeasibleFTOptProblem (by omega : 5 ≤ 8) exampleSystem exampleConstraints exampleHW
          examplehW exampleFeedbackK boxMatrix2 examplehW exampleHTheta (h_θ_seq k)
          exampleVertexMap (Λ₁_seq k) (Λ₂_seq k) exampleFTLambda1 exampleFTLambda2
          (θ_bar_seq k) x_full u_full k (x_seq k) exampleRefSeq (γ_seq k) ∧
        (x_seq k, u_seq k) ∈ exampleConstraints.carrier ∧
        IsAsymptoticallyStabilizingGain exampleSystem
          (exampleHTheta.halfspacePolyhedron (h_θ_seq k)) exampleFeedbackK ∧
        IsContractiveTubeMatrix exampleSystem
          (exampleHTheta.halfspacePolyhedron (h_θ_seq k)) exampleFeedbackK boxMatrix2
          (141 / 200))) ∧
    (∃ (x_seq : ℕ → Fin 2 → ℝ) (u_seq : ℕ → Fin 2 → ℝ) (h_θ_seq : ℕ → Fin 4 → ℝ)
      (θ_bar_seq : ℕ → Fin 2 → ℝ) (Λ₁_seq : ℕ → Fin 8 → Matrix (Fin 8) (Fin 4) ℝ)
      (Λ₂_seq : ℕ → Fin 8 → Fin 4 → Matrix (Fin 3) (Fin 4) ℝ)
      (hx_seq hxHat_seq : ℕ → Fin 9 → Fin 4 → ℝ) (uBar_seq v_seq : ℕ → Fin 9 → Fin 2 → ℝ)
      (Ψθ_seq : ℕ → Fin 5 → Matrix (Fin 4) (Fin 4) ℝ)
      (ΨΔTilde_seq : ℕ → ∀ l : Fin 5, Matrix (Fin 4) (Fin ((1 + (l.val + 1)) * 4)) ℝ)
      (hθHat_seq : ℕ → Fin 9 → Fin 4 → ℝ)
      (xHat_seq : ℕ → Fin 6 → Fin 2 → ℝ) (uHat_seq : ℕ → Fin 5 → Fin 2 → ℝ),
      let x_full := closedLoopStateTrajectory exampleXPre x_seq
      let u_full := closedLoopInputTrajectory exampleUPre u_seq
      x_seq 0 = exampleX0 ∧ h_θ_seq 0 = examplehTheta0 ∧ θ_bar_seq 0 = exampleThetaBar0 ∧
      Λ₁_seq 0 = (fun _ ↦ exampleFTLambda1) ∧ Λ₂_seq 0 = (fun _ ↦ exampleFTLambda2) ∧
      hx_seq 0 = exampleFTInitCand.hx ∧ hxHat_seq 0 = exampleFTInitCand.hxHat ∧
      uBar_seq 0 = exampleFTInitCand.uBar ∧ v_seq 0 = exampleFTInitCand.v ∧
      Ψθ_seq 0 = exampleFTInitCand.Ψθ ∧ ΨΔTilde_seq 0 = exampleFTApproxPsiDelta ∧
      hθHat_seq 0 = exampleFTInitCand.hθHat ∧ xHat_seq 0 = exampleFTInitCand.xHat ∧
      uHat_seq 0 = exampleFTInitCand.uHat ∧ u_seq 0 ≠ 0 ∧
      IsSetMembershipSequence exampleSystem (exampleHW.halfspacePolyhedron examplehW)
        exampleHTheta examplehTheta0 x_full u_full 1 h_θ_seq ∧
      (∀ k : ℕ, FTApproxClosedLoopStep 1 (by omega : 5 ≤ 8) exampleSystem exampleConstraints
        exampleHW examplehW exampleFeedbackK boxMatrix2 examplehW exampleHTheta exampleVertexMap
        exampleFTLambda1 exampleFTLambda2 exampleLMSGain (141 / 200) exampleThetaStar exampleWSeq
        exampleRefSeq x_full u_full x_seq u_seq h_θ_seq θ_bar_seq Λ₁_seq Λ₂_seq
        hx_seq hxHat_seq uBar_seq v_seq Ψθ_seq ΨΔTilde_seq hθHat_seq xHat_seq uHat_seq k)) := by
  have hlms := example_lmsUpdate_step0
  have hw_bar : IsSupportBoundW exampleW boxMatrix2 examplehW := by
    rw [← exampleHW_def]; exact isSupportBoundW_exampleW
  exact ⟨isValidCostWeights_exampleQR, isCompact_exampleTheta0, isCompact_exampleW,
    isCompact_exampleConstraints, isHTBasePolytope_boxMatrix2, isSupportBoundF_exampleSystem,
    hw_bar, example_hHull, isAsymptoticallyStabilizingGain_exampleSystem,
    isContractiveTubeMatrix_exampleSystem,
    fun θ hθ ↦ ⟨exampleBRight θ, exampleSystem_systemB_mul_rightInverse hθ⟩,
    exampleThetaStar_mem_exampleTheta0, exampleThetaBar0_mem_exampleTheta0,
    exampleX0_ne_zero, fun k ↦ ⟨exampleWSeq_mem k, exampleWSeq_ne_zero k⟩,
    exampleRefSeq_ne_zero, ⟨hlms.1, hlms.2.1, hlms.2.2.2.1, hlms.2.2.2.2.1, hlms.2.2.2.2.2⟩,
    isFeasibleHTOptProblem_exampleSystem, isFeasibleFTOptProblem_exampleSystem,
    isFeasibleFTOptProblemApprox_exampleSystem,
    ht_dual_adaptive_mpc_exampleSystem_nonvacuity,
    ft_dual_adaptive_mpc_exampleSystem_nonvacuity,
    ft_approx_dual_adaptive_mpc_exampleSystem_nonvacuity⟩

end Papers.arxiv_2211_16300
