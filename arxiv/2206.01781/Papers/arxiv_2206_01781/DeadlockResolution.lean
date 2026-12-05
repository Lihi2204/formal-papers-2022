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

public import Papers.arxiv_2206_01781.AfterDeadlock
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Deadlock Resolution: Stitched Two-Robot and Three-Robot Theorems

This module completes the formalization of Section 6 (`\label{deadlock resolution}`) and
Appendix A.3 (`\label{finalthm}`, `\label{finalthm_appendix}`, `\label{fig:dresthree}`) of
Jaskaran Grover, Changliu Liu, and Katia Sycara, *"The Before, During and After of Multi-Robot
Deadlock"* (`arXiv:2206.01781v1`), under standard Lean axioms, building on the Phase 1–3 building
blocks in `Papers.«arxiv-2206.01781».AfterDeadlock`.

## Main declarations

- `Papers.«arxiv-2206.01781».threePhaseResConfig`:
  stitched two-robot Phase 2 (`[t₁, t₂]`) and Phase 3 (`[t₂, ∞)`) resolution trajectory.
- `Papers.«arxiv-2206.01781».threePhase_deadlock_resolution`:
  two-robot three-phase deadlock resolution theorem (Theorem 8, `\label{finalthm}`,
  `\label{finalthm_appendix}`).
- `Papers.«arxiv-2206.01781».threeRobot_categoryA_mem_systemDeadlockSet`,
  `Papers.«arxiv-2206.01781».threeRobotResConfig`,
  `Papers.«arxiv-2206.01781».threeRobot_categoryA_deadlock_resolution`:
  three-robot Category A deadlock verification and stitched resolution theorem
  (`\label{fig:dresthree}`).
- `Papers.«arxiv-2206.01781».threePhase_deadlock_resolution_nonvacuous`:
  concrete non-vacuity witness instantiating `threePhase_deadlock_resolution`.

## Source correspondence

- `\label{deadlock resolution}`, `\label{fig:drestwo}`, `\label{fig:dresthree}`: Section 6
  three-phase deadlock resolution strategy for two and three robots.
- `\label{finalthm}`, `\label{finalthm_appendix}`, `\label{intergoal}`: Theorem 8, Assumption 4
  ($D_G > D_s$), and the three-phase proof in Appendix A.3.
-/

public section

open Filter Finset Real Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2206_01781

/-! ## 1. Two-Robot Stitched Three-Phase Deadlock Resolution (`\label{finalthm}`) -/

/-- Stitched two-robot Phase 2 ($[t_1, t_2]$) and Phase 3 ($[t_2, \infty)$) deadlock resolution
trajectory starting from a deadlock configuration `p_t₁` at time `t₁`. -/
noncomputable def threePhaseResConfig (kp Ds β t₁ t₂ : ℝ) (pd p_t₁ : Fin 2 → Vec2) (t : ℝ) :
    Fin 2 → Vec2 :=
  let c : Vec2 := (1 / 2 : ℝ) • (p_t₁ 0 + p_t₁ 1)
  let p_t₂ : Fin 2 → Vec2 := twoRobotRotConfig c Ds (swapRotAngle t₁ t₂ β) t₂
  if t ≤ t₂ then twoRobotRotConfig c Ds (swapRotAngle t₁ t₂ β) t
  else resPhase3Config kp pd p_t₂ t₂ t

theorem threePhaseResConfig_def (kp Ds β t₁ t₂ : ℝ) (pd p_t₁ : Fin 2 → Vec2) (t : ℝ) :
    threePhaseResConfig kp Ds β t₁ t₂ pd p_t₁ t =
      let c : Vec2 := (1 / 2 : ℝ) • (p_t₁ 0 + p_t₁ 1)
      let p_t₂ : Fin 2 → Vec2 := twoRobotRotConfig c Ds (swapRotAngle t₁ t₂ β) t₂
      if t ≤ t₂ then twoRobotRotConfig c Ds (swapRotAngle t₁ t₂ β) t
      else resPhase3Config kp pd p_t₂ t₂ t := by rfl

theorem threePhaseResConfig_of_le (kp Ds β t₁ t₂ : ℝ) (pd p_t₁ : Fin 2 → Vec2) {t : ℝ}
    (ht : t ≤ t₂) :
    threePhaseResConfig kp Ds β t₁ t₂ pd p_t₁ t =
      twoRobotRotConfig ((1 / 2 : ℝ) • (p_t₁ 0 + p_t₁ 1)) Ds (swapRotAngle t₁ t₂ β) t := by
  rw [threePhaseResConfig_def]; exact ite_eq_left ht

theorem threePhaseResConfig_of_ge (kp Ds β t₁ t₂ : ℝ) (pd p_t₁ : Fin 2 → Vec2) {t : ℝ}
    (ht : t₂ ≤ t) :
    threePhaseResConfig kp Ds β t₁ t₂ pd p_t₁ t =
      resPhase3Config kp pd
        (twoRobotRotConfig ((1 / 2 : ℝ) • (p_t₁ 0 + p_t₁ 1)) Ds (swapRotAngle t₁ t₂ β) t₂)
        t₂ t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [threePhaseResConfig_of_le _ _ _ _ _ _ _ le_rfl]
    funext i; exact (resPhase3Config_at_start _ _ _ _ i).symm
  · rw [threePhaseResConfig_def]; exact ite_eq_right (not_le.mpr hlt)

/-- Two-robot three-phase deadlock resolution guarantee: starting from any deadlock configuration
$\boldsymbol{p}(t_1) \in \mathcal{D}_{\mathrm{system}}$ under inter-goal separation
$D_s < D_G$ and positive parameters $\gamma, D_s, k_p > 0$, the stitched Phase 2 ($[t_1, t_2]$) and
Phase 3 ($[t_2, \infty)$) trajectory `threePhaseResConfig` starts at $\boldsymbol{p}(t_1)$, is
continuous for all $t$, follows the feedback-linearization safe rotation on $[t_1, t_2]$ with
$h_{12}(t) = 0$ and zero endpoint velocities, follows the proportional controller on $[t_2, \infty)$
with strictly increasing distance $\|\Delta\boldsymbol{p}_{12}(t)\|$, preserves collision-free
safety $h_{12}(t) \ge 0$ for all $t \ge t_1$, never relapses into deadlock for any $t \ge t_2$, and
converges exponentially to the goal positions $\boldsymbol{p}_d$. -/
theorem threePhase_deadlock_resolution {γ Ds DG kp β t₁ t₂ : ℝ} {pd p_t₁ : Fin 2 → Vec2}
    (hγ : 0 < γ) (hDs : 0 < Ds) (hkp : 0 < kp) (hsep : Ds < DG) (ht12 : t₁ < t₂)
    (hpd : relPos (pd 1) (pd 0) = DG • unitDir β)
    (hdead : p_t₁ ∈ systemDeadlockSet γ Ds ![kp, kp] pd) :
    let p_res := threePhaseResConfig kp Ds β t₁ t₂ pd p_t₁
    p_res t₁ = p_t₁ ∧
    (∀ i : Fin 2, Continuous (fun t ↦ p_res t i)) ∧
    (∀ t ∈ Icc t₁ t₂, ∀ i : Fin 2,
      HasDerivWithinAt (fun s ↦ p_res s i)
        (twoRobotRotVel Ds (swapRotAngle t₁ t₂ β) (swapRotAngleDeriv t₁ t₂) t i) (Icc t₁ t₂) t) ∧
    (∀ t ∈ Ici t₂, ∀ i : Fin 2,
      HasDerivWithinAt (fun s ↦ p_res s i) (nominalControl kp (pd i) (p_res t i)) (Ici t₂) t) ∧
    (∀ t ∈ Icc t₁ t₂, ‖relPos (p_res t 0) (p_res t 1)‖ = Ds ∧
      safetyIndex Ds (p_res t 0) (p_res t 1) = 0) ∧
    StrictMonoOn (fun t ↦ ‖relPos (p_res t 0) (p_res t 1)‖) (Ici t₂) ∧
    (∀ t ≥ t₁, 0 ≤ safetyIndex Ds (p_res t 0) (p_res t 1)) ∧
    (∀ t ≥ t₂, p_res t ∉ systemDeadlockSet γ Ds ![kp, kp] pd) ∧
    (∀ i : Fin 2, Tendsto (fun t ↦ p_res t i) atTop (nhds (pd i))) := by
  intro p_res
  set c : Vec2 := (1 / 2 : ℝ) • (p_t₁ 0 + p_t₁ 1)
  set p_t₂ : Fin 2 → Vec2 := twoRobotRotConfig c Ds (swapRotAngle t₁ t₂ β) t₂
  have hkp0 : 0 < (![kp, kp] : Fin 2 → ℝ) 0 := by simpa using hkp
  have hkp1 : 0 < (![kp, kp] : Fin 2 → ℝ) 1 := by simpa using hkp
  have hrel1 : relPos (p_t₁ 1) (p_t₁ 0) = Ds • unitDir (β + π) :=
    twoRobot_deadlock_relPos_eq hγ hDs hkp0 hkp1 hsep hpd hdead
  have hrel2 : relPos (p_t₂ 1) (p_t₂ 0) = Ds • unitDir β := by
    simpa [p_t₂, swapRotAngle_at_end ht12] using
      twoRobotRotConfig_relPos_one_zero c Ds (swapRotAngle t₁ t₂ β) t₂
  have hstart : p_res t₁ = p_t₁ := by
    dsimp only [p_res]
    rw [threePhaseResConfig_of_le _ _ _ _ _ _ _ ht12.le]
    refine twoRobotRotConfig_eq_of_centroid_relPos ?_
    rw [swapRotAngle_at_start]
    exact hrel1
  have hcont : ∀ i : Fin 2, Continuous (fun t ↦ p_res t i) := fun i ↦ by
    have hcont2 : Continuous (fun t ↦ twoRobotRotConfig c Ds (swapRotAngle t₁ t₂ β) t i) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_twoRobotRotConfig c Ds (hasDerivAt_swapRotAngle t₁ t₂ β t) i).continuousAt
    have hcont3 : Continuous (fun t ↦ resPhase3Config kp pd p_t₂ t₂ t i) :=
      continuous_resPhase3Config kp pd p_t₂ t₂ i
    have hfn : (fun t ↦ p_res t i) = fun t ↦
        if t ≤ t₂ then twoRobotRotConfig c Ds (swapRotAngle t₁ t₂ β) t i
        else resPhase3Config kp pd p_t₂ t₂ t i := by
      funext t; dsimp [p_res]; rw [threePhaseResConfig_def]; split_ifs <;> rfl
    rw [hfn]
    refine Continuous.if_le hcont2 hcont3 continuous_id continuous_const ?_
    intro t ht
    rw [ht]
    exact (resPhase3Config_at_start kp pd p_t₂ t₂ i).symm
  have hd2 : ∀ t ∈ Icc t₁ t₂, ∀ i : Fin 2,
      HasDerivWithinAt (fun s ↦ p_res s i)
        (twoRobotRotVel Ds (swapRotAngle t₁ t₂ β) (swapRotAngleDeriv t₁ t₂) t i)
        (Icc t₁ t₂) t := fun t ht i ↦ by
    have hbase :=
      (hasDerivAt_twoRobotRotConfig c Ds (hasDerivAt_swapRotAngle t₁ t₂ β t) i).hasDerivWithinAt
        (s := Icc t₁ t₂)
    exact hbase.congr
      (fun s hs ↦ by simp [p_res, threePhaseResConfig_of_le _ _ _ _ _ _ _ hs.2, c])
      (by simp [p_res, threePhaseResConfig_of_le _ _ _ _ _ _ _ ht.2, c])
  have hd3 : ∀ t ∈ Ici t₂, ∀ i : Fin 2,
      HasDerivWithinAt (fun s ↦ p_res s i) (nominalControl kp (pd i) (p_res t i)) (Ici t₂) t :=
    fun t ht i ↦ by
      have hbase := (hasDerivAt_resPhase3Config kp pd p_t₂ t₂ t i).hasDerivWithinAt (s := Ici t₂)
      have heq_t : p_res t i = resPhase3Config kp pd p_t₂ t₂ t i := by
        simp [p_res, threePhaseResConfig_of_ge _ _ _ _ _ _ _ ht, c, p_t₂]
      rw [heq_t]
      exact hbase.congr
        (fun s hs ↦ by simp [p_res, threePhaseResConfig_of_ge _ _ _ _ _ _ _ hs, c, p_t₂])
        heq_t
  have hsafe2 : ∀ t ∈ Icc t₁ t₂, ‖relPos (p_res t 0) (p_res t 1)‖ = Ds ∧
      safetyIndex Ds (p_res t 0) (p_res t 1) = 0 := fun t ht ↦ by
    rw [show p_res t = twoRobotRotConfig c Ds (swapRotAngle t₁ t₂ β) t from
      threePhaseResConfig_of_le _ _ _ _ _ _ _ ht.2]
    exact ⟨twoRobotRotConfig_norm_relPos c hDs.le _ t,
      twoRobotRotConfig_safetyIndex c hDs.le _ t⟩
  have hmono : StrictMonoOn (fun t ↦ ‖relPos (p_res t 0) (p_res t 1)‖) (Ici t₂) := by
    intro a ha b hb hab
    dsimp only
    rw [show p_res a = resPhase3Config kp pd p_t₂ t₂ a from
        threePhaseResConfig_of_ge _ _ _ _ _ _ _ ha,
      show p_res b = resPhase3Config kp pd p_t₂ t₂ b from
        threePhaseResConfig_of_ge _ _ _ _ _ _ _ hb]
    exact resPhase3Config_norm_relPos_strictMonoOn t₂ hkp hDs.le hsep hpd hrel2 ha hb hab
  have hsafe_all : ∀ t ≥ t₁, 0 ≤ safetyIndex Ds (p_res t 0) (p_res t 1) := fun t ht ↦ by
    by_cases hle : t ≤ t₂
    · exact le_of_eq (hsafe2 t ⟨ht, hle⟩).2.symm
    · have hge : t₂ ≤ t := le_of_not_ge hle
      rw [show p_res t = resPhase3Config kp pd p_t₂ t₂ t from
        threePhaseResConfig_of_ge _ _ _ _ _ _ _ hge]
      exact resPhase3Config_safetyIndex_nonneg hkp hDs.le hsep hpd hrel2 hge
  have hno_relapse : ∀ t ≥ t₂, p_res t ∉ systemDeadlockSet γ Ds ![kp, kp] pd := fun t ht ↦ by
    rw [show p_res t = resPhase3Config kp pd p_t₂ t₂ t from
      threePhaseResConfig_of_ge _ _ _ _ _ _ _ ht]
    exact resPhase3Config_not_mem_systemDeadlockSet hγ hkp hDs hsep hpd hrel2 ht
  have htend : ∀ i : Fin 2, Tendsto (fun t ↦ p_res t i) atTop (nhds (pd i)) := fun i ↦ by
    refine (tendsto_resPhase3Config hkp pd p_t₂ t₂ i).congr' ?_
    filter_upwards [eventually_ge_atTop t₂] with t ht
    rw [show p_res t = resPhase3Config kp pd p_t₂ t₂ t from
      threePhaseResConfig_of_ge _ _ _ _ _ _ _ ht]
  exact ⟨hstart, hcont, hd2, hd3, hsafe2, hmono, hsafe_all, hno_relapse, htend⟩

/-! ## 2. Three-Robot Category A Deadlock Resolution (`\label{fig:dresthree}`) -/

private theorem threeRobot_sum_unitDir_other (α : ℝ) (i : Fin 3) :
    ∑ j ∈ Finset.univ.erase i,
      (unitDir (α + 2 * π * (j : ℝ) / 3) - unitDir (α + 2 * π * (i : ℝ) / 3)) =
    -(3 : ℝ) • unitDir (α + 2 * π * (i : ℝ) / 3) := by
  have hsum_all : ∑ j : Fin 3, unitDir (α + 2 * π * (j : ℝ) / 3) = 0 := by
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, mul_zero, zero_div, add_zero, mul_one]
    have h4 : α + 2 * π * 2 / 3 = α + 4 * π / 3 := by ring
    rw [h4, unitDir_add_two_pi_div_three_add_four_pi_div_three]
  have herase : ∑ j ∈ Finset.univ.erase i, unitDir (α + 2 * π * (j : ℝ) / 3) =
      -unitDir (α + 2 * π * (i : ℝ) / 3) := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j : Fin 3 ↦ unitDir (α + 2 * π * (j : ℝ) / 3)) (Finset.mem_univ i)
    rw [hsum_all] at hsplit
    exact eq_neg_of_add_eq_zero_right hsplit
  rw [Finset.sum_sub_distrib, herase, Finset.sum_const, Finset.card_erase_of_mem (mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  apply Vec2.ext <;> (simp; ring)

private theorem inner_unitDir_sub_self_three {α : ℝ} {i j : Fin 3} (hij : j ≠ i) :
    ⟪unitDir (α + 2 * π * (j : ℝ) / 3) - unitDir (α + 2 * π * (i : ℝ) / 3),
      unitDir (α + 2 * π * (i : ℝ) / 3)⟫ = -(3 / 2 : ℝ) := by
  rw [inner_sub_left, inner_unitDir, inner_unitDir_self, cos_three_sub_eq_neg_half hij]
  ring

/-- A three-robot equilateral Category A configuration of side $D_s$ opposite to equilateral goals
at circumradius $R > 0$ belongs to `systemDeadlockSet`. -/
theorem threeRobot_categoryA_mem_systemDeadlockSet {γ Ds R kp β : ℝ} (c : Vec2)
    (hγ : 0 < γ) (hDs : 0 < Ds) (hR : 0 < R) (hkp : 0 < kp) :
    (fun i : Fin 3 ↦ c + (Ds / Real.sqrt 3) • unitDir (β + π + 2 * π * (i : ℝ) / 3)) ∈
      systemDeadlockSet γ Ds ![kp, kp, kp]
        (fun i : Fin 3 ↦ c + R • unitDir (β + 2 * π * (i : ℝ) / 3)) := by
  set pA : Fin 3 → Vec2 :=
    fun i ↦ c + (Ds / Real.sqrt 3) • unitDir (β + π + 2 * π * (i : ℝ) / 3)
  set pd : Fin 3 → Vec2 :=
    fun i ↦ c + R • unitDir (β + 2 * π * (i : ℝ) / 3)
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hdist : ∀ i j : Fin 3, j ≠ i → ‖relPos (pA i) (pA j)‖ = Ds := fun i j hji ↦ by
    simpa [pA, threeRobotRotConfig_def] using
      threeRobotRotConfig_norm_relPos c hDs.le (fun _ ↦ β + π) 0 hji.symm
  rw [mem_systemDeadlockSet_iff]
  intro i
  rw [isRobotInDeadlockKKT_def]
  have hact : activeConstraintSet γ Ds pA i 0 = Finset.univ.erase i := by
    ext j
    rw [mem_activeConstraintSet_zero_iff hγ hDs.le, mem_erase]
    exact ⟨fun ⟨hne, _⟩ ↦ ⟨hne, mem_univ j⟩, fun ⟨hne, _⟩ ↦ ⟨hne, hdist i j hne⟩⟩
  have hinact : inactiveConstraintSet γ Ds pA i 0 = ∅ := by
    ext j
    rw [mem_inactiveConstraintSet_zero_iff hγ hDs.le]
    simp only [Finset.notMem_empty, iff_false, not_and, not_lt]
    intro hne; exact (hdist i j hne).le
  set μ0 : ℝ := 2 * kp * (Ds / Real.sqrt 3 + R) / (3 * (Ds / Real.sqrt 3))
  have hμ0_pos : 0 < μ0 := by positivity
  refine ⟨fun j hji ↦ (hdist i j hji).ge, ⟨fun _ ↦ μ0, fun _ _ ↦ hμ0_pos.le,
    fun j hj ↦ by simp [hinact] at hj, ?_⟩, ?_⟩
  · have hkpi : (![kp, kp, kp] : Fin 3 → ℝ) i = kp := by fin_cases i <;> rfl
    rw [hkpi, hact, nominalControl_def]
    have hshift : ∀ k : Fin 3,
        unitDir (β + π + 2 * π * (k : ℝ) / 3) = -unitDir (β + 2 * π * (k : ℝ) / 3) := fun k ↦ by
      rw [show β + π + 2 * π * (k : ℝ) / 3 = (β + 2 * π * (k : ℝ) / 3) + π by ring,
        unitDir_add_pi]
    have hdiff : pA i - pd i =
        -(Ds / Real.sqrt 3 + R) • unitDir (β + 2 * π * (i : ℝ) / 3) := by
      simp only [pA, pd, hshift]
      apply Vec2.ext <;> (simp; ring)
    have hsum :
        ∑ j ∈ Finset.univ.erase i, μ0 • cbfConstraintVec (pA i) (pA j) =
          (μ0 * (3 * (Ds / Real.sqrt 3))) • unitDir (β + 2 * π * (i : ℝ) / 3) := by
      have hterm : ∀ j : Fin 3,
          μ0 • cbfConstraintVec (pA i) (pA j) =
            (μ0 * (Ds / Real.sqrt 3)) •
              (unitDir (β + π + 2 * π * (j : ℝ) / 3) -
                unitDir (β + π + 2 * π * (i : ℝ) / 3)) := fun j ↦ by
        rw [cbfConstraintVec_eq_sub]; simp only [pA]; apply Vec2.ext <;> (simp; ring)
      calc ∑ j ∈ Finset.univ.erase i, μ0 • cbfConstraintVec (pA i) (pA j)
          = ∑ j ∈ Finset.univ.erase i, (μ0 * (Ds / Real.sqrt 3)) •
              (unitDir (β + π + 2 * π * (j : ℝ) / 3) -
                unitDir (β + π + 2 * π * (i : ℝ) / 3)) :=
            Finset.sum_congr rfl fun j _ ↦ hterm j
        _ = (μ0 * (Ds / Real.sqrt 3)) •
              ∑ j ∈ Finset.univ.erase i,
                (unitDir (β + π + 2 * π * (j : ℝ) / 3) -
                  unitDir (β + π + 2 * π * (i : ℝ) / 3)) := (Finset.smul_sum).symm
        _ = (μ0 * (Ds / Real.sqrt 3)) •
              (-(3 : ℝ) • unitDir (β + π + 2 * π * (i : ℝ) / 3)) := by
            rw [threeRobot_sum_unitDir_other (β + π) i]
        _ = (μ0 * (3 * (Ds / Real.sqrt 3))) • unitDir (β + 2 * π * (i : ℝ) / 3) := by
            rw [hshift, smul_neg, neg_smul, neg_neg, smul_smul]; congr 1; ring
    rw [hdiff, hsum, smul_smul, smul_smul]
    congr 1
    have hden : 3 * (Ds / Real.sqrt 3) ≠ 0 := by positivity
    simp only [μ0]
    field_simp [hden]
  · intro heq
    have hshift :
        unitDir (β + π + 2 * π * (i : ℝ) / 3) = -unitDir (β + 2 * π * (i : ℝ) / 3) := by
      rw [show β + π + 2 * π * (i : ℝ) / 3 = (β + 2 * π * (i : ℝ) / 3) + π by ring,
        unitDir_add_pi]
    have hzero : (Ds / Real.sqrt 3 + R) • unitDir (β + 2 * π * (i : ℝ) / 3) = 0 := by
      have hsub := sub_eq_zero.mpr heq
      simp only [pA, pd, hshift] at hsub
      have hneg : -(Ds / Real.sqrt 3 + R) • unitDir (β + 2 * π * (i : ℝ) / 3) = 0 := by
        convert hsub using 1; apply Vec2.ext <;> (simp; ring)
      have hneg' := congrArg Neg.neg hneg
      rwa [neg_smul, neg_neg, neg_zero] at hneg'
    rcases smul_eq_zero.mp hzero with hcoeff | hu
    · have : 0 < Ds / Real.sqrt 3 + R := by positivity
      linarith
    · exact unitDir_ne_zero _ hu

/-- Stitched three-robot Category A Phase 2 ($[t_1, t_2]$) and Phase 3 ($[t_2, \infty)$) deadlock
resolution trajectory about center `c`. -/
noncomputable def threeRobotResConfig (kp Ds β t₁ t₂ : ℝ) (c : Vec2) (pd : Fin 3 → Vec2)
    (t : ℝ) : Fin 3 → Vec2 :=
  let p_t₂ : Fin 3 → Vec2 := threeRobotRotConfig c Ds (swapRotAngle t₁ t₂ β) t₂
  if t ≤ t₂ then threeRobotRotConfig c Ds (swapRotAngle t₁ t₂ β) t
  else resPhase3Config kp pd p_t₂ t₂ t

theorem threeRobotResConfig_def (kp Ds β t₁ t₂ : ℝ) (c : Vec2) (pd : Fin 3 → Vec2) (t : ℝ) :
    threeRobotResConfig kp Ds β t₁ t₂ c pd t =
      let p_t₂ : Fin 3 → Vec2 := threeRobotRotConfig c Ds (swapRotAngle t₁ t₂ β) t₂
      if t ≤ t₂ then threeRobotRotConfig c Ds (swapRotAngle t₁ t₂ β) t
      else resPhase3Config kp pd p_t₂ t₂ t := by rfl

/-- Three-robot Category A three-phase deadlock resolution guarantee: starting from the Category A
equilateral deadlock configuration at time $t_1$ with circumradius $R$ satisfying
$D_s < \sqrt{3} R$, the stitched Phase 2 and Phase 3 trajectory `threeRobotResConfig` preserves
pairwise safety $h_{ij}(t) \ge 0$ for all $t \ge t_1$ and all $i \ne j$ ($h_{ij}(t) = 0$ on
$[t_1, t_2]$ and strictly increasing pairwise distance on $[t_2, \infty)$), never relapses into
`systemDeadlockSet` for any $t \ge t_2$, and converges exponentially to the goal configuration. -/
theorem threeRobot_categoryA_deadlock_resolution {γ Ds R kp β t₁ t₂ : ℝ} (c : Vec2)
    (hγ : 0 < γ) (hDs : 0 < Ds) (hkp : 0 < kp) (hsep : Ds < Real.sqrt 3 * R) (ht12 : t₁ < t₂) :
    let pd : Fin 3 → Vec2 := fun i ↦ c + R • unitDir (β + 2 * π * (i : ℝ) / 3)
    let p_res := threeRobotResConfig kp Ds β t₁ t₂ c pd
    (∀ i : Fin 3,
      p_res t₁ i = c + (Ds / Real.sqrt 3) • unitDir (β + π + 2 * π * (i : ℝ) / 3)) ∧
    p_res t₁ ∈ systemDeadlockSet γ Ds ![kp, kp, kp] pd ∧
    (∀ i : Fin 3, Continuous (fun t ↦ p_res t i)) ∧
    (∀ t ∈ Icc t₁ t₂, (1 / 3 : ℝ) • ∑ i : Fin 3, p_res t i = c ∧
      ∀ i : Fin 3, HasDerivWithinAt (fun s ↦ p_res s i)
        (threeRobotRotVel Ds (swapRotAngle t₁ t₂ β) (swapRotAngleDeriv t₁ t₂) t i)
        (Icc t₁ t₂) t) ∧
    (∀ t ∈ Ici t₂, ∀ i : Fin 3,
      HasDerivWithinAt (fun s ↦ p_res s i) (nominalControl kp (pd i) (p_res t i)) (Ici t₂) t) ∧
    (∀ t ∈ Icc t₁ t₂, ∀ i j : Fin 3, i ≠ j →
      ‖relPos (p_res t i) (p_res t j)‖ = Ds ∧ safetyIndex Ds (p_res t i) (p_res t j) = 0) ∧
    (∀ i j : Fin 3, i ≠ j →
      StrictMonoOn (fun t ↦ ‖relPos (p_res t i) (p_res t j)‖) (Ici t₂)) ∧
    (∀ t ≥ t₁, ∀ i j : Fin 3, i ≠ j → 0 ≤ safetyIndex Ds (p_res t i) (p_res t j)) ∧
    (∀ t ≥ t₂, p_res t ∉ systemDeadlockSet γ Ds ![kp, kp, kp] pd) ∧
    (∀ i : Fin 3, Tendsto (fun t ↦ p_res t i) atTop (nhds (pd i))) := by
  intro pd p_res
  set p_t₂ : Fin 3 → Vec2 := threeRobotRotConfig c Ds (swapRotAngle t₁ t₂ β) t₂
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hR_pos : 0 < R := by nlinarith
  have hD_lt_R : Ds / Real.sqrt 3 < R := (div_lt_iff₀ hsqrt3).mpr (by linarith)
  have hge : ∀ t ≥ t₂, p_res t = resPhase3Config kp pd p_t₂ t₂ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp only [p_res, threeRobotResConfig_def, le_rfl, ↓reduceIte]
      funext i; exact (resPhase3Config_at_start _ _ _ _ i).symm
    · simp only [p_res, threeRobotResConfig_def, not_le.mpr hlt, ↓reduceIte]
      rfl
  have hle : ∀ t ≤ t₂, p_res t = threeRobotRotConfig c Ds (swapRotAngle t₁ t₂ β) t := fun t ht ↦ by
    simp only [p_res, threeRobotResConfig_def, ht, ↓reduceIte]
  have hstart : ∀ i : Fin 3,
      p_res t₁ i = c + (Ds / Real.sqrt 3) • unitDir (β + π + 2 * π * (i : ℝ) / 3) := by
    intro i; rw [hle t₁ ht12.le, threeRobotRotConfig_def, swapRotAngle_at_start]
  have hphase3_norm : ∀ t ≥ t₂, ∀ i j : Fin 3, i ≠ j →
      ‖relPos (p_res t i) (p_res t j)‖ =
        Real.sqrt 3 * R + (Ds - Real.sqrt 3 * R) * Real.exp (-kp * (t - t₂)) :=
    fun t ht i j hij ↦ by
    rw [hge t ht]
    set r : ℝ := R + (Ds / Real.sqrt 3 - R) * Real.exp (-kp * (t - t₂))
    have hexp_le : Real.exp (-kp * (t - t₂)) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    have hr_pos : 0 < r := by
      have : Ds / Real.sqrt 3 ≤ r := by dsimp [r]; nlinarith
      linarith [div_pos hDs hsqrt3]
    have hrel :
        relPos (resPhase3Config kp pd p_t₂ t₂ t i) (resPhase3Config kp pd p_t₂ t₂ t j) =
          r • (unitDir (β + 2 * π * (i : ℝ) / 3) - unitDir (β + 2 * π * (j : ℝ) / 3)) := by
      simp only [relPos_def, resPhase3Config_def, p_t₂, threeRobotRotConfig_def,
        swapRotAngle_at_end ht12, pd, r]
      apply Vec2.ext <;> (simp; ring)
    rw [hrel, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, norm_unitDir_sub_three hij]
    dsimp [r]
    have hmul : Ds / Real.sqrt 3 * Real.sqrt 3 = Ds := div_mul_cancel₀ Ds hsqrt3.ne'
    linear_combination Real.exp (-kp * (t - t₂)) * hmul
  refine ⟨hstart, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show p_res t₁ =
        fun i : Fin 3 ↦ c + (Ds / Real.sqrt 3) • unitDir (β + π + 2 * π * (i : ℝ) / 3) from
      funext hstart]
    exact threeRobot_categoryA_mem_systemDeadlockSet c hγ hDs hR_pos hkp
  · intro i
    have hcont2 : Continuous (fun t ↦ threeRobotRotConfig c Ds (swapRotAngle t₁ t₂ β) t i) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_threeRobotRotConfig c Ds (hasDerivAt_swapRotAngle t₁ t₂ β t) i).continuousAt
    have hcont3 : Continuous (fun t ↦ resPhase3Config kp pd p_t₂ t₂ t i) :=
      continuous_resPhase3Config kp pd p_t₂ t₂ i
    have hfn : (fun t ↦ p_res t i) = fun t ↦
        if t ≤ t₂ then threeRobotRotConfig c Ds (swapRotAngle t₁ t₂ β) t i
        else resPhase3Config kp pd p_t₂ t₂ t i := by
      funext t; dsimp [p_res]; rw [threeRobotResConfig_def]; split_ifs <;> rfl
    rw [hfn]
    refine Continuous.if_le hcont2 hcont3 continuous_id continuous_const fun t ht ↦ ?_
    rw [ht]; exact (resPhase3Config_at_start kp pd p_t₂ t₂ i).symm
  · intro t ht
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [Finset.sum_congr rfl fun i _ ↦ congrFun (hle t ht.2) i]
      exact threeRobotRotConfig_centroid c Ds (swapRotAngle t₁ t₂ β) t
    · have hbase :=
        (hasDerivAt_threeRobotRotConfig c Ds (hasDerivAt_swapRotAngle t₁ t₂ β t) i).hasDerivWithinAt
          (s := Icc t₁ t₂)
      exact hbase.congr (fun s hs ↦ congrFun (hle s hs.2) i) (congrFun (hle t ht.2) i)
  · intro t ht i
    have hbase := (hasDerivAt_resPhase3Config kp pd p_t₂ t₂ t i).hasDerivWithinAt (s := Ici t₂)
    have heq_t : p_res t i = resPhase3Config kp pd p_t₂ t₂ t i := congrFun (hge t ht) i
    rw [heq_t]
    exact hbase.congr (fun s hs ↦ congrFun (hge s hs) i) heq_t
  · intro t ht i j hij
    rw [hle t ht.2]
    exact ⟨threeRobotRotConfig_norm_relPos c hDs.le _ t hij,
      threeRobotRotConfig_safetyIndex c hDs.le _ t hij⟩
  · intro i j hij a ha b hb hab
    dsimp only
    rw [hphase3_norm a ha i j hij, hphase3_norm b hb i j hij]
    have hexp : Real.exp (-kp * (b - t₂)) < Real.exp (-kp * (a - t₂)) := by
      rw [Real.exp_lt_exp]; nlinarith
    nlinarith
  · intro t ht i j hij
    by_cases hle_t : t ≤ t₂
    · rw [hle t hle_t]
      exact le_of_eq (threeRobotRotConfig_safetyIndex c hDs.le _ t hij).symm
    · have hge_t : t₂ ≤ t := le_of_not_ge hle_t
      rw [safetyIndex_nonneg_iff hDs.le, hphase3_norm t hge_t i j hij]
      have hexp_le : Real.exp (-kp * (t - t₂)) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
      nlinarith
  · intro t ht hdead
    rw [mem_systemDeadlockSet_iff] at hdead
    rcases eq_or_lt_of_le ht with rfl | hlt
    · have h0 := hdead 0
      rw [isRobotInDeadlockKKT_def] at h0
      rcases h0 with ⟨_, ⟨μ0, hμ0_nn, _, hstat0⟩, _⟩
      have hpt2_eq : p_res t₂ = p_t₂ := hle t₂ le_rfl
      rw [hpt2_eq] at hstat0
      have hinner_lhs :
          ⟪nominalControl ((![kp, kp, kp] : Fin 3 → ℝ) 0) (pd 0) (p_t₂ 0), unitDir β⟫ =
            kp * (R - Ds / Real.sqrt 3) := by
        have hdiff : p_t₂ 0 - pd 0 = (Ds / Real.sqrt 3 - R) • unitDir β := by
          simp only [p_t₂, threeRobotRotConfig_def, swapRotAngle_at_end ht12, pd,
            Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, add_zero]
          apply Vec2.ext <;> (simp; ring)
        rw [show (![kp, kp, kp] : Fin 3 → ℝ) 0 = kp by rfl, nominalControl_def, hdiff,
          smul_smul, inner_smul_left, inner_unitDir_self]
        simp; ring
      have hinner_rhs_nonpos :
          ⟪(1 / 2 : ℝ) • ∑ j ∈ activeConstraintSet γ Ds p_t₂ 0 0,
            μ0 j • cbfConstraintVec (p_t₂ 0) (p_t₂ j), unitDir β⟫ ≤ 0 := by
        rw [inner_smul_left, sum_inner]
        have hterm_nonpos : ∀ j ∈ activeConstraintSet γ Ds p_t₂ 0 0,
            ⟪μ0 j • cbfConstraintVec (p_t₂ 0) (p_t₂ j), unitDir β⟫ ≤ 0 := fun j hj ↦ by
          have hjne : j ≠ 0 := (mem_activeConstraintSet_iff.mp hj).1
          have hμj : 0 ≤ μ0 j := hμ0_nn j hjne
          have hvec : cbfConstraintVec (p_t₂ 0) (p_t₂ j) = (Ds / Real.sqrt 3) •
              (unitDir (β + 2 * π * (j : ℝ) / 3) -
                unitDir (β + 2 * π * ((0 : Fin 3) : ℝ) / 3)) := by
            rw [cbfConstraintVec_eq_sub]
            simp only [p_t₂, threeRobotRotConfig_def, swapRotAngle_at_end ht12, Fin.val_zero,
              Nat.cast_zero, mul_zero, zero_div, add_zero]
            apply Vec2.ext <;> (simp; ring)
          rw [hvec, inner_smul_left, inner_smul_left]
          have h0 : unitDir β = unitDir (β + 2 * π * ((0 : Fin 3) : ℝ) / 3) := by simp
          rw [h0, inner_unitDir_sub_self_three hjne]
          simp only [starRingEnd_apply, star_trivial]
          have hDs3 : 0 < Ds / Real.sqrt 3 := div_pos hDs hsqrt3
          nlinarith
        have hsum_nonpos : ∑ j ∈ activeConstraintSet γ Ds p_t₂ 0 0,
            ⟪μ0 j • cbfConstraintVec (p_t₂ 0) (p_t₂ j), unitDir β⟫ ≤ 0 :=
          Finset.sum_nonpos hterm_nonpos
        simp only [starRingEnd_apply, star_trivial]; linarith
      have hpos : 0 < kp * (R - Ds / Real.sqrt 3) := mul_pos hkp (sub_pos.mpr hD_lt_R)
      have heq_in := congrArg (fun v : Vec2 ↦ ⟪v, unitDir β⟫) hstat0
      linarith
    · have h0 := hdead 0
      rw [isRobotInDeadlockKKT_def] at h0
      rcases h0 with ⟨_, ⟨μ0, _, _, hstat0⟩, hp0⟩
      have hempty : activeConstraintSet γ Ds (p_res t) 0 0 = ∅ := by
        ext j; rw [mem_activeConstraintSet_zero_iff hγ hDs.le]
        simp only [Finset.notMem_empty, iff_false, not_and]; intro hjne
        have hgt : Ds < ‖relPos (p_res t 0) (p_res t j)‖ := by
          rw [hphase3_norm t hlt.le 0 j hjne.symm]
          have hexp_lt : Real.exp (-kp * (t - t₂)) < 1 := by
            rw [Real.exp_lt_one_iff]; nlinarith
          nlinarith
        exact hgt.ne'
      rw [hempty, sum_empty, smul_zero] at hstat0
      exact (nominalControl_ne_zero_iff (by simpa using hkp.ne')).mpr hp0 hstat0
  · intro i; refine (tendsto_resPhase3Config hkp pd p_t₂ t₂ i).congr' ?_
    filter_upwards [eventually_ge_atTop t₂] with t ht; rw [hge t ht]

/-! ## 3. Non-Vacuity Witness -/

/-- Concrete non-vacuity witness confirming that all hypotheses of `threePhase_deadlock_resolution`
are jointly satisfied by a non-degenerate two-robot deadlock state at $\gamma = D_s = k_p = 1$,
$D_G = 4$, $\beta = 0$, $t_1 = 0$, $t_2 = 1$. -/
theorem threePhase_deadlock_resolution_nonvacuous :
    ∃ (pd p_t₁ : Fin 2 → Vec2),
      relPos (pd 1) (pd 0) = (4 : ℝ) • unitDir 0 ∧
      p_t₁ ∈ systemDeadlockSet 1 1 ![1, 1] pd ∧
      let p_res := threePhaseResConfig 1 1 0 0 1 pd p_t₁
      p_res 0 = p_t₁ ∧
      (∀ t ≥ 0, 0 ≤ safetyIndex 1 (p_res t 0) (p_res t 1)) ∧
      (∀ t ≥ 1, p_res t ∉ systemDeadlockSet 1 1 ![1, 1] pd) ∧
      (∀ i : Fin 2, Tendsto (fun t ↦ p_res t i) atTop (nhds (pd i))) := by
  let pd : Fin 2 → Vec2 := ![vec2 (-2) 0, vec2 2 0]
  let p_t₁ : Fin 2 → Vec2 := ![vec2 (1 / 2) 0, vec2 (-1 / 2) 0]
  have hpd : relPos (pd 1) (pd 0) = (4 : ℝ) • unitDir 0 := by
    simp only [pd, relPos_def, Matrix.cons_val_one, Matrix.cons_val_zero, unitDir_zero]
    apply Vec2.ext <;> simp; norm_num
  have hnorm01 : ‖relPos (p_t₁ 0) (p_t₁ 1)‖ = 1 := by
    have hrel : relPos (p_t₁ 0) (p_t₁ 1) = vec2 1 0 := by
      simp only [p_t₁, relPos_def, Matrix.cons_val_zero, Matrix.cons_val_one]
      apply Vec2.ext <;> simp; norm_num
    rw [hrel, norm_vec2_zero_y, abs_one]
  have hnorm10 : ‖relPos (p_t₁ 1) (p_t₁ 0)‖ = 1 := by rw [norm_relPos_comm]; exact hnorm01
  have hdead : p_t₁ ∈ systemDeadlockSet 1 1 ![1, 1] pd := by
    rw [mem_systemDeadlockSet_iff]
    intro i; rw [isRobotInDeadlockKKT_def]; fin_cases i
    · have hact : activeConstraintSet 1 1 p_t₁ 0 0 = {1} := by
        ext j; rw [mem_activeConstraintSet_zero_iff (by norm_num) (by norm_num),
          Finset.mem_singleton]
        fin_cases j <;> simp [hnorm01]
      have hinact : inactiveConstraintSet 1 1 p_t₁ 0 0 = ∅ := by
        ext j; rw [mem_inactiveConstraintSet_zero_iff (by norm_num) (by norm_num)]
        fin_cases j <;> simp [hnorm01]
      refine ⟨fun j hj ↦ by fin_cases j <;> simp [hnorm01] at hj ⊢,
        ⟨![0, 5], fun j hj ↦ by fin_cases j <;> simp at hj ⊢,
          fun j hj ↦ by simp [hinact] at hj, ?_⟩, ?_⟩
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        rw [hact, sum_singleton, nominalControl_def, cbfConstraintVec_eq_sub]
        simp only [p_t₁, pd, Matrix.cons_val_zero, Matrix.cons_val_one]
        apply Vec2.ext <;> simp ; norm_num
      · intro heq; have h0 := congrArg (fun v : Vec2 ↦ v 0) heq
        simp only [p_t₁, pd] at h0; norm_num at h0
    · have hact : activeConstraintSet 1 1 p_t₁ 1 0 = {0} := by
        ext j; rw [mem_activeConstraintSet_zero_iff (by norm_num) (by norm_num),
          Finset.mem_singleton]
        fin_cases j <;> simp [hnorm10]
      have hinact : inactiveConstraintSet 1 1 p_t₁ 1 0 = ∅ := by
        ext j; rw [mem_inactiveConstraintSet_zero_iff (by norm_num) (by norm_num)]
        fin_cases j <;> simp [hnorm10]
      refine ⟨fun j hj ↦ by fin_cases j <;> simp [hnorm10] at hj ⊢,
        ⟨![5, 0], fun j hj ↦ by fin_cases j <;> simp at hj ⊢,
          fun j hj ↦ by simp [hinact] at hj, ?_⟩, ?_⟩
      · simp only [Fin.mk_one, Matrix.cons_val_one]
        rw [hact, sum_singleton, nominalControl_def, cbfConstraintVec_eq_sub]
        simp only [p_t₁, pd, Matrix.cons_val_zero, Matrix.cons_val_one]
        apply Vec2.ext <;> simp ; norm_num
      · intro heq; have h0 := congrArg (fun v : Vec2 ↦ v 0) heq
        simp only [p_t₁, pd] at h0; norm_num at h0
  have hres := threePhase_deadlock_resolution (γ := 1) (Ds := 1) (DG := 4) (kp := 1) (β := 0)
    (t₁ := 0) (t₂ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hpd hdead
  exact ⟨pd, p_t₁, hpd, hdead, hres.1, hres.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.1,
    hres.2.2.2.2.2.2.2.2⟩

end Papers.arxiv_2206_01781
