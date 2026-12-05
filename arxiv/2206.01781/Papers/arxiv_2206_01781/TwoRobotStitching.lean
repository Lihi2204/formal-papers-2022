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

public import Papers.arxiv_2206_01781.TwoRobotBeforeDeadlock
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Two-Robot Three-Phase Stitching Under Assumption 1

Establishes that under Assumption 1 (`β¹₊ < Dinit`, `β²₊ < β¹₊`, `β²₊(tₐ) < β¹₊(tₐ)`), the global
unconditional collinear CBF-QP flow `twoRobotClosedLoopConfig` coincides identically with the
piecewise three-phase construction (`twoRobotPhase1Config` on `[0, t₁]`, `twoRobotPhase2Config` on
`[t₁, t₂]`, and `twoRobotPhase3Config` on `[t₂, ∞)`).

## Main declarations

- `Papers.«arxiv-2206.01781».twoRobotThreePhaseConfig`: piecewise three-phase trajectory splicing
  Phases 1, 2, and 3.
- `Papers.«arxiv-2206.01781».twoRobot_threePhase_stitching`: ODE uniqueness equivalence showing
  `twoRobotClosedLoopConfig` equals `twoRobotThreePhaseConfig` on `[0, ∞)` under Assumption 1.

## Source correspondence

- Section 4.1 & Appendix A.1: `\label{ass2}`, `\label{time_def}`, `\label{time_def2}`,
  `\label{tworobottheorem}`.
-/

public section

open Filter Finset Real Set
open scoped Topology

namespace Papers.arxiv_2206_01781

/-- Three-phase piecewise trajectory splicing Phase 1 (`[0, t₁]`), Phase 2 (`[t₁, t₂]`), and
Phase 3 (`[t₂, ∞)`). -/
noncomputable def twoRobotThreePhaseConfig (p₀ : Vec2) (γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t : ℝ) :
    Fin 2 → Vec2 :=
  let t₁ := twoRobotPhase1EndTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂
  let Dt₁ := twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ t₁
  let t₂ := twoRobotPhase2EndTime γ Ds Dinit DG₂ kp₂ t₁ Dt₁
  let Dt₂ := twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁ t₂
  let p₁_t₂ := twoRobotPhase2Pos1 p₀ γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ t₂
  let p₂_t₂ := twoRobotPhase2Pos2 p₀ Dinit DG₂ kp₂ α t₂
  if t ≤ t₁ then twoRobotPhase1Config p₀ Dinit DG₁ DG₂ kp₁ kp₂ α t
  else if t ≤ t₂ then twoRobotPhase2Config p₀ γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ t
  else twoRobotPhase3Config p₁_t₂ p₂_t₂ γ Ds α t₂ Dt₂ t

/-- Three-phase piecewise trajectory splicing Phase 1, Phase 2, and Phase 3 equals
`twoRobotClosedLoopConfig` on all `t ≥ 0` under Assumption 1 (`β¹₊ < Dinit`, `β²₊ < β¹₊`,
`β²₊(tₐ) < β¹₊(tₐ)`). -/
theorem twoRobot_threePhase_stitching (p₀ : Vec2) {γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α : ℝ}
    (hγ : 0 < γ) (hDs : 0 < Ds) (hDG₁ : Dinit < DG₁) (hDG₂ : Dinit < DG₂)
    (hkp₁ : 0 < kp₁) (hkp₂ : 0 < kp₂) (hAss1_1 : twoRobotCritDist γ Ds DG₁ kp₁ < Dinit)
    (hAss1_2 : twoRobotCritDist γ Ds DG₂ kp₂ < twoRobotCritDist γ Ds DG₁ kp₁)
    (hβ_ta :
      twoRobotCritDistTime γ Ds DG₂ kp₂ (twoRobotCrossingTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DG₁ kp₁) <
        twoRobotCritDistTime γ Ds DG₁ kp₁
          (twoRobotCrossingTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂ DG₁ kp₁))
    {t : ℝ} (ht : 0 ≤ t) :
    twoRobotClosedLoopConfig p₀ γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t =
      twoRobotThreePhaseConfig p₀ γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α t := by
  have hDinit_pos : 0 < Dinit := lt_trans (twoRobotCritDist_pos hDs DG₁ kp₁) hAss1_1
  have hDG₁_pos : 0 < DG₁ := lt_trans hDinit_pos hDG₁
  have hDG₂_pos : 0 < DG₂ := lt_trans hDinit_pos hDG₂
  have hDinit₂ : twoRobotCritDist γ Ds DG₂ kp₂ < Dinit := lt_trans hAss1_2 hAss1_1
  have hkp₁_le : kp₁ ≤ γ / 2 :=
    (kp_lt_div_four_of_gt_twoRobotCritDist hγ hDs hkp₁ hDG₁.le hAss1_1).le.trans (by linarith)
  have hkp₂_le : kp₂ ≤ γ / 2 :=
    (kp_lt_div_four_of_gt_twoRobotCritDist hγ hDs hkp₂ hDG₂.le hDinit₂).le.trans (by linarith)
  obtain ⟨ht₁_pos, hinact₁, _, _, hp1_spec⟩ :=
    twoRobot_lemma2 (α := α) p₀ hγ hDs hDG₁ hDG₂ hkp₁ hkp₂ hAss1_1 hAss1_2
  obtain ⟨ht₁_lt_t₂, heq_t₂, hDt₂_gt, hD2_ode, hD2_anti, hlt₂, _, _, hp2_spec⟩ :=
    twoRobot_lemma3 (α := α) p₀ hγ hDs hDG₁ hDG₂ hkp₁ hkp₂ hAss1_1 hAss1_2 hβ_ta
  set t₁ := twoRobotPhase1EndTime γ Ds Dinit DG₁ DG₂ kp₁ kp₂
  set Dt₁ := twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ t₁
  set t₂ := twoRobotPhase2EndTime γ Ds Dinit DG₂ kp₂ t₁ Dt₁
  set Dt₂ := twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁ t₂
  set p₁_t₂ := twoRobotPhase2Pos1 p₀ γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ t₂
  set p₂_t₂ := twoRobotPhase2Pos2 p₀ Dinit DG₂ kp₂ α t₂
  let s₁_t₂ : ℝ := Dinit - DG₂ * (1 - Real.exp (-kp₂ * t₂)) - Dt₂
  have hp1_t₂_eq : p₁_t₂ = p₀ + s₁_t₂ • unitDir α := by
    dsimp [p₁_t₂, s₁_t₂]
    rw [twoRobotPhase2Pos1_def, twoRobotPhase2Pos2_def, twoRobotPhase1Pos2_eq_add_smul]
    apply Vec2.ext <;> simp <;> ring
  have hp2_t₂_eq : p₂_t₂ = p₀ + (s₁_t₂ + Dt₂) • unitDir α := by
    dsimp [p₂_t₂, s₁_t₂]
    rw [twoRobotPhase2Pos2_def, twoRobotPhase1Pos2_eq_add_smul]
    congr 2; ring
  let p1 : ℝ → Fin 2 → ℝ := fun τ ↦
    ![DG₁ * (1 - Real.exp (-kp₁ * τ)), Dinit - DG₂ * (1 - Real.exp (-kp₂ * τ))]
  have hp1_bounds : ∀ τ ∈ Icc 0 t₁,
      Ds ≤ p1 τ 1 - p1 τ 0 ∧ 0 ≤ p1 τ 0 ∧ p1 τ 1 ≤ Dinit := fun τ hτ ↦ by
    have hp1_diff : p1 τ 1 - p1 τ 0 = twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ τ := by
      dsimp [p1]; rw [twoRobotPhase1Dist_def]; ring
    have hexp1 : Real.exp (-kp₁ * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hτ.1])
    have hexp2 : Real.exp (-kp₂ * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hτ.1])
    refine ⟨hp1_diff ▸ (hp1_spec τ hτ).1.le, ?_, ?_⟩
    · dsimp [p1]; nlinarith
    · dsimp [p1]; nlinarith
  let p2 : ℝ → Fin 2 → ℝ := fun τ ↦
    ![Dinit - DG₂ * (1 - Real.exp (-kp₂ * τ)) - twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁ τ,
      Dinit - DG₂ * (1 - Real.exp (-kp₂ * τ))]
  have hp2_col0 : ∀ τ, twoRobotPhase2Config p₀ γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ τ 0 =
      p₀ + p2 τ 0 • unitDir α := fun τ ↦ by
    rw [twoRobotPhase2Config_zero_idx, twoRobotPhase2Pos1_def, twoRobotPhase2Pos2_def,
      twoRobotPhase1Pos2_eq_add_smul]
    apply Vec2.ext <;> simp [p2] <;> ring
  have hp2_col1 : ∀ τ, twoRobotPhase2Config p₀ γ Ds Dinit DG₂ kp₂ α t₁ Dt₁ τ 1 =
      p₀ + p2 τ 1 • unitDir α := fun τ ↦ by
    rw [twoRobotPhase2Config_one_idx, twoRobotPhase2Pos2_def, twoRobotPhase1Pos2_eq_add_smul]; rfl
  let p3 : ℝ → Fin 2 → ℝ := fun τ ↦
    ![s₁_t₂ + (Dt₂ - twoRobotPhase3Dist γ Ds t₂ Dt₂ τ) / 2,
      s₁_t₂ + (Dt₂ + twoRobotPhase3Dist γ Ds t₂ Dt₂ τ) / 2]
  let c_two : ℝ → Fin 2 → ℝ := fun τ ↦
    if τ ≤ t₁ then p1 τ else if τ ≤ t₂ then p2 τ else p3 τ
  have hcfg_eq : ∀ τ, twoRobotThreePhaseConfig p₀ γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α τ =
      ![p₀ + c_two τ 0 • unitDir α, p₀ + c_two τ 1 • unitDir α] := fun τ ↦ by
    dsimp only [twoRobotThreePhaseConfig, c_two]; split_ifs
    · funext i; fin_cases i
      · rw [Fin.zero_eta, twoRobotPhase1Config_zero_idx, twoRobotPhase1Pos1_eq_add_smul]; rfl
      · rw [Fin.mk_one, twoRobotPhase1Config_one_idx, twoRobotPhase1Pos2_eq_add_smul]; rfl
    · funext i; fin_cases i
      · rw [Fin.zero_eta, twoRobotPhase2Config_zero_idx, twoRobotPhase2Pos1_def,
          twoRobotPhase2Pos2_def, twoRobotPhase1Pos2_eq_add_smul]
        apply Vec2.ext <;> simp [p2] <;> ring
      · rw [Fin.mk_one, twoRobotPhase2Config_one_idx, twoRobotPhase2Pos2_def,
          twoRobotPhase1Pos2_eq_add_smul]; rfl
    · change twoRobotPhase3Config p₁_t₂ p₂_t₂ γ Ds α t₂ Dt₂ τ =
        ![p₀ + p3 τ 0 • unitDir α, p₀ + p3 τ 1 • unitDir α]
      funext i; fin_cases i
      · rw [Fin.zero_eta, twoRobotPhase3Config_zero_idx, twoRobotPhase3Pos1_def, hp1_t₂_eq]
        apply Vec2.ext <;> simp [p3] <;> ring
      · rw [Fin.mk_one, twoRobotPhase3Config_one_idx, twoRobotPhase3Pos2_def, hp2_t₂_eq]
        apply Vec2.ext <;> simp [p3] <;> ring
  have hcl_eq : ∀ τ : ℝ,
      twoRobotClosedLoopConfig p₀ γ Ds Dinit DG₁ DG₂ kp₁ kp₂ α τ =
        ![p₀ + clCoordFlow γ Ds Dinit DG₁ DG₂ kp₁ kp₂ τ 0 • unitDir α,
          p₀ + clCoordFlow γ Ds Dinit DG₁ DG₂ kp₁ kp₂ τ 1 • unitDir α] := fun τ ↦ by
    funext i; fin_cases i
    · rw [Fin.zero_eta, twoRobotClosedLoopConfig_zero_idx, twoRobotClosedLoopPos1_def]; rfl
    · rw [Fin.mk_one, twoRobotClosedLoopConfig_one_idx, twoRobotClosedLoopPos2_def]; rfl
  have hc_cont : Continuous c_two := by
    have hp1c : Continuous p1 := continuous_pi fun i ↦ by fin_cases i <;> fun_prop
    have hp2c : Continuous p2 := continuous_pi fun i ↦ by
      fin_cases i
      · exact (continuous_const.sub (continuous_const.mul (continuous_const.sub
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))))).sub
          (continuous_twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁)
      · change Continuous (fun τ ↦ Dinit - DG₂ * (1 - Real.exp (-kp₂ * τ))); fun_prop
    have hp3c : Continuous p3 := by
      have h3cont : Continuous (twoRobotPhase3Dist γ Ds t₂ Dt₂) :=
        continuous_iff_continuousAt.mpr fun τ ↦
          (hasDerivAt_twoRobotPhase3Dist γ hDs t₂ hDt₂_gt τ).continuousAt
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact continuous_const.add ((continuous_const.sub h3cont).div_const 2)
      · exact continuous_const.add ((continuous_const.add h3cont).div_const 2)
    have h23 : Continuous (fun τ ↦ if τ ≤ t₂ then p2 τ else p3 τ) :=
      Continuous.if_le hp2c hp3c continuous_id continuous_const fun τ hτ ↦ by
        rw [hτ]; funext i; fin_cases i
        · dsimp only [Fin.zero_eta, Matrix.cons_val_zero, p2, p3, s₁_t₂]
          have hDt₂_eq : twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁ t₂ = Dt₂ := rfl
          rw [hDt₂_eq, twoRobotPhase3Dist_self γ Ds t₂ (lt_trans hDs hDt₂_gt).le]
          ring
        · dsimp only [Fin.mk_one, Matrix.cons_val_one, p2, p3, s₁_t₂]
          rw [twoRobotPhase3Dist_self γ Ds t₂ (lt_trans hDs hDt₂_gt).le]
          ring
    refine Continuous.if_le hp1c h23 continuous_id continuous_const fun τ hτ ↦ ?_
    rw [hτ, ite_eq_left ht₁_lt_t₂.le]; funext i; fin_cases i
    · dsimp only [Fin.zero_eta, Matrix.cons_val_zero, p1, p2]
      rw [twoRobotPhase2Dist_self]
      dsimp only [Dt₁]; rw [twoRobotPhase1Dist_def]; ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, p1, p2]
  have h1_deriv : ∀ τ : ℝ, HasDerivAt p1
      ![kp₁ * (DG₁ - p1 τ 0), kp₂ * (Dinit - DG₂ - p1 τ 1)] τ := fun τ ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    have he1 : HasDerivAt (fun x ↦ DG₁ * (1 - Real.exp (-kp₁ * x)))
        (kp₁ * (DG₁ - DG₁ * (1 - Real.exp (-kp₁ * τ)))) τ := by
      have hd := (((hasDerivAt_id' τ).const_mul (-kp₁)).congr_deriv (mul_one _)).exp
      exact ((hasDerivAt_const τ 1).sub hd).const_mul DG₁ |>.congr_deriv (by ring)
    have he2 : HasDerivAt (fun x ↦ Dinit - DG₂ * (1 - Real.exp (-kp₂ * x)))
        (kp₂ * (Dinit - DG₂ - (Dinit - DG₂ * (1 - Real.exp (-kp₂ * τ))))) τ := by
      have hd := (((hasDerivAt_id' τ).const_mul (-kp₂)).congr_deriv (mul_one _)).exp
      exact ((hasDerivAt_const τ Dinit).sub
        (((hasDerivAt_const τ 1).sub hd).const_mul DG₂)).congr_deriv (by ring)
    fin_cases i
    · simpa [p1] using he1
    · simpa [p1] using he2
  have h2_deriv : ∀ τ ∈ Icc t₁ t₂, HasDerivAt p2
      ![γ * ((p2 τ 1 - p2 τ 0) ^ 2 - Ds ^ 2) / (4 * (p2 τ 1 - p2 τ 0)),
        kp₂ * (Dinit - DG₂ - p2 τ 1)] τ := fun τ hτ ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    have he2 : HasDerivAt (fun x ↦ Dinit - DG₂ * (1 - Real.exp (-kp₂ * x)))
        (-(kp₂ * DG₂ * Real.exp (-kp₂ * τ))) τ := by
      have hd := (((hasDerivAt_id' τ).const_mul (-kp₂)).congr_deriv (mul_one _)).exp
      exact ((hasDerivAt_const τ Dinit).sub
        (((hasDerivAt_const τ 1).sub hd).const_mul DG₂)).congr_deriv (by ring)
    have hD2_diff : p2 τ 1 - p2 τ 0 = twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁ τ := by
      dsimp [p2]; ring
    fin_cases i
    · have hfn : (fun x ↦ p2 x 0) = fun x ↦
          (Dinit - DG₂ * (1 - Real.exp (-kp₂ * x))) -
            twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁ x := rfl
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [hfn, hD2_diff]
      exact (he2.sub (hD2_ode τ hτ)).congr_deriv (by ring)
    · have hfn : (fun x ↦ p2 x 1) = fun x ↦ Dinit - DG₂ * (1 - Real.exp (-kp₂ * x)) := rfl
      simp only [Fin.mk_one, Matrix.cons_val_one]
      rw [hfn]
      exact he2.congr_deriv (by dsimp [p2]; ring)
  have hp2_bounds : ∀ τ ∈ Icc t₁ t₂,
      Ds ≤ p2 τ 1 - p2 τ 0 ∧ 0 ≤ p2 τ 0 ∧ p2 τ 1 ≤ Dinit := by
    have hmono0 : MonotoneOn (fun r ↦ p2 r 0) (Icc t₁ t₂) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun r ↦
          γ * ((p2 r 1 - p2 r 0) ^ 2 - Ds ^ 2) / (4 * (p2 r 1 - p2 r 0)))
        (convex_Icc t₁ t₂) ?_ ?_ ?_
      · exact ((continuous_const.sub (continuous_const.mul (continuous_const.sub
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))))).sub
          (continuous_twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁)).continuousOn
      · intro r hr
        exact (((hasDerivAt_pi.mp (h2_deriv r (interior_subset hr))) 0)).hasDerivWithinAt
      · intro r hr
        have hr' := interior_subset hr
        have hp2_diff : p2 r 1 - p2 r 0 = twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁ r := by
          dsimp [p2]; ring
        have hD2_lo : Ds < p2 r 1 - p2 r 0 := hp2_diff ▸
          lt_of_lt_of_le hDt₂_gt (hD2_anti.antitoneOn hr' ⟨ht₁_lt_t₂.le, le_rfl⟩ hr'.2)
        have hpos : 0 < p2 r 1 - p2 r 0 := lt_trans hDs hD2_lo
        exact div_nonneg (mul_nonneg hγ.le (sub_nonneg.mpr
          ((sq_le_sq₀ hDs.le hpos.le).mpr hD2_lo.le))) (by positivity)
    intro τ hτ
    have hp2_diff : p2 τ 1 - p2 τ 0 = twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁ τ := by
      dsimp [p2]; ring
    have hD2_lo : Ds < twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁ τ :=
      lt_of_lt_of_le hDt₂_gt (hD2_anti.antitoneOn hτ ⟨ht₁_lt_t₂.le, le_rfl⟩ hτ.2)
    have hexp2 : Real.exp (-kp₂ * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht₁_pos, hτ.1])
    have hp2_t1_nn : 0 ≤ p2 t₁ 0 := by
      have heq : p2 t₁ 0 = p1 t₁ 0 := by
        dsimp [p2, p1]; rw [twoRobotPhase2Dist_self]; dsimp [Dt₁]; rw [twoRobotPhase1Dist_def]; ring
      rw [heq]; exact (hp1_bounds t₁ ⟨ht₁_pos.le, le_rfl⟩).2.1
    refine ⟨hp2_diff ▸ hD2_lo.le, hp2_t1_nn.trans (hmono0 ⟨le_rfl, ht₁_lt_t₂.le⟩ hτ hτ.1), ?_⟩
    dsimp [p2]; nlinarith
  have hp3_deriv : ∀ τ : ℝ, HasDerivAt p3
      ![γ * ((p3 τ 1 - p3 τ 0) ^ 2 - Ds ^ 2) / (4 * (p3 τ 1 - p3 τ 0)),
        -γ * ((p3 τ 1 - p3 τ 0) ^ 2 - Ds ^ 2) / (4 * (p3 τ 1 - p3 τ 0))] τ := fun τ ↦ by
    have hD3_eq : p3 τ 1 - p3 τ 0 = twoRobotPhase3Dist γ Ds t₂ Dt₂ τ := by dsimp [p3]; ring
    have hD3 := hasDerivAt_twoRobotPhase3Dist γ hDs t₂ hDt₂_gt τ
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · have hfn : (fun x ↦ p3 x 0) =
          fun x ↦ s₁_t₂ + (Dt₂ - twoRobotPhase3Dist γ Ds t₂ Dt₂ x) / 2 := rfl
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [hfn, hD3_eq]
      exact (((hasDerivAt_const τ Dt₂).sub hD3).div_const 2).const_add s₁_t₂ |>.congr_deriv
        (by ring)
    · have hfn : (fun x ↦ p3 x 1) =
          fun x ↦ s₁_t₂ + (Dt₂ + twoRobotPhase3Dist γ Ds t₂ Dt₂ x) / 2 := rfl
      simp only [Fin.mk_one, Matrix.cons_val_one]
      rw [hfn, hD3_eq]
      exact (((hasDerivAt_const τ Dt₂).add hD3).div_const 2).const_add s₁_t₂ |>.congr_deriv
        (by simp; ring)
  have hp3_bounds : ∀ τ ∈ Ici t₂,
      Ds ≤ p3 τ 1 - p3 τ 0 ∧ 0 ≤ p3 τ 0 ∧ p3 τ 1 ≤ Dinit := fun τ hτ ↦ by
    have hD3_eq : p3 τ 1 - p3 τ 0 = twoRobotPhase3Dist γ Ds t₂ Dt₂ τ := by dsimp [p3]; ring
    have hD3_gt : Ds < twoRobotPhase3Dist γ Ds t₂ Dt₂ τ :=
      twoRobotPhase3Dist_gt_Ds γ hDs.le t₂ hDt₂_gt τ
    have hD3_le : twoRobotPhase3Dist γ Ds t₂ Dt₂ τ ≤ Dt₂ := by
      simpa [twoRobotPhase3Dist_self γ Ds t₂ (lt_trans hDs hDt₂_gt).le] using
        twoRobotPhase3Dist_antitone (t₂ := t₂) hγ.le hDs.le hDt₂_gt hτ
    have hp2_t₂ := hp2_bounds t₂ ⟨ht₁_lt_t₂.le, le_rfl⟩
    have hs1_t₂_nn : 0 ≤ s₁_t₂ := by
      have : s₁_t₂ = p2 t₂ 0 := by dsimp [s₁_t₂, p2]
      rw [this]; exact hp2_t₂.2.1
    have hs2_t₂_le : s₁_t₂ + Dt₂ ≤ Dinit := by
      have : s₁_t₂ + Dt₂ = p2 t₂ 1 := by dsimp [s₁_t₂, p2]; ring
      rw [this]; exact hp2_t₂.2.2
    refine ⟨hD3_eq ▸ hD3_gt.le, ?_, ?_⟩
    · dsimp [p3]; linarith
    · dsimp [p3]; linarith
  have hf1_active_p2 : ∀ τ ∈ Icc t₁ t₂,
      γ * ((p2 τ 1 - p2 τ 0) ^ 2 - Ds ^ 2) / (4 * (p2 τ 1 - p2 τ 0)) ≤ kp₁ * (DG₁ - p2 τ 0) :=
    fun τ hτ ↦ by
      have hp2_pos : 0 < p2 τ 1 - p2 τ 0 := lt_of_lt_of_le hDs (hp2_bounds τ hτ).1
      have hs := (hp2_spec τ hτ).1
      dsimp only at hs
      rw [hp2_col0 τ, hp2_col1 τ, feasibilityFlag_collinear_robot1, twoRobotQuadraticFlag_def]
        at hs
      have hmul : 0 ≤ (p2 τ 1 - p2 τ 0) *
          (kp₁ * (DG₁ - p2 τ 0) - γ * ((p2 τ 1 - p2 τ 0) ^ 2 - Ds ^ 2) /
            (4 * (p2 τ 1 - p2 τ 0))) := by
        have hid : (p2 τ 1 - p2 τ 0) *
            (kp₁ * (DG₁ - p2 τ 0) - γ * ((p2 τ 1 - p2 τ 0) ^ 2 - Ds ^ 2) /
              (4 * (p2 τ 1 - p2 τ 0))) =
            -(γ / 4) * (p2 τ 1 - p2 τ 0) ^ 2 +
              (DG₁ - p2 τ 0) * kp₁ * (p2 τ 1 - p2 τ 0) + (γ / 4) * Ds ^ 2 := by
          field_simp [hp2_pos.ne']; ring
        rw [hid]; exact hs
      linarith [nonneg_of_mul_nonneg_right hmul hp2_pos]
  have hf2_inact_p2 : ∀ τ ∈ Icc t₁ t₂,
      -γ * ((p2 τ 1 - p2 τ 0) ^ 2 - Ds ^ 2) / (4 * (p2 τ 1 - p2 τ 0)) ≤
        kp₂ * (Dinit - DG₂ - p2 τ 1) := fun τ hτ ↦ by
    have hp2_diff : p2 τ 1 - p2 τ 0 = twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁ τ := by
      dsimp [p2]; ring
    have hp2_pos : 0 < p2 τ 1 - p2 τ 0 := lt_of_lt_of_le hDs (hp2_bounds τ hτ).1
    have hle0 :
        twoRobotQuadraticFlag γ Ds (DG₂ * Real.exp (-kp₂ * τ)) kp₂ (p2 τ 1 - p2 τ 0) ≤ 0 := by
      rw [hp2_diff]
      rcases eq_or_lt_of_le hτ.2 with rfl | hlt
      · change twoRobotQuadraticFlag γ Ds (DG₂ * Real.exp (-kp₂ * t₂)) kp₂ Dt₂ ≤ 0
        rw [heq_t₂, twoRobotCritDistTime_def, twoRobotQuadraticFlag_twoRobotCritDist hγ.ne']
      · have hs := (hlt₂ τ ⟨hτ.1, hlt⟩).2
        dsimp only at hs
        rw [hp2_col0 τ, hp2_col1 τ, feasibilityFlag_collinear_robot2] at hs
        have harg1 : DG₂ - Dinit + p2 τ 1 = DG₂ * Real.exp (-kp₂ * τ) := by dsimp [p2]; ring
        rw [harg1, hp2_diff] at hs
        exact hs.le
    rw [twoRobotQuadraticFlag_def] at hle0
    have hR : Dinit - DG₂ - p2 τ 1 = -(DG₂ * Real.exp (-kp₂ * τ)) := by dsimp [p2]; ring
    have hmul : (p2 τ 1 - p2 τ 0) *
        (kp₂ * (Dinit - DG₂ - p2 τ 1) -
          (-γ * ((p2 τ 1 - p2 τ 0) ^ 2 - Ds ^ 2) / (4 * (p2 τ 1 - p2 τ 0)))) ≥ 0 := by
      have hid : (p2 τ 1 - p2 τ 0) *
          (kp₂ * (Dinit - DG₂ - p2 τ 1) -
            (-γ * ((p2 τ 1 - p2 τ 0) ^ 2 - Ds ^ 2) / (4 * (p2 τ 1 - p2 τ 0)))) =
          -(-(γ / 4) * (p2 τ 1 - p2 τ 0) ^ 2 +
            (DG₂ * Real.exp (-kp₂ * τ)) * kp₂ * (p2 τ 1 - p2 τ 0) + (γ / 4) * Ds ^ 2) := by
        rw [hR]; field_simp [hp2_pos.ne']; ring
      linarith
    linarith [nonneg_of_mul_nonneg_right hmul hp2_pos]
  have hf3_t₂ : 0 ≤ twoRobotQuadraticFlag γ Ds (DG₁ - s₁_t₂) kp₁ Dt₂ ∧
      0 ≤ twoRobotQuadraticFlag γ Ds (DG₂ - Dinit + (s₁_t₂ + Dt₂)) kp₂ Dt₂ := by
    have hp2_t₂ := (hp2_spec t₂ ⟨ht₁_lt_t₂.le, le_rfl⟩).1
    dsimp only at hp2_t₂
    rw [hp2_col0 t₂, hp2_col1 t₂, feasibilityFlag_collinear_robot1] at hp2_t₂
    have h1eq : DG₁ - p2 t₂ 0 = DG₁ - s₁_t₂ := rfl
    have h2eq : p2 t₂ 1 - p2 t₂ 0 = Dt₂ := by dsimp [p2]; ring
    have h3eq : DG₂ - Dinit + (s₁_t₂ + Dt₂) = DG₂ * Real.exp (-kp₂ * t₂) := by
      dsimp [s₁_t₂]; ring
    rw [h1eq, h2eq] at hp2_t₂
    refine ⟨hp2_t₂, ?_⟩
    rw [h3eq, show Dt₂ = twoRobotCritDistTime γ Ds DG₂ kp₂ t₂ from heq_t₂,
      twoRobotCritDistTime_def, twoRobotQuadraticFlag_twoRobotCritDist hγ.ne']
  have hp3_act : ∀ τ ∈ Ici t₂,
      γ * ((p3 τ 1 - p3 τ 0) ^ 2 - Ds ^ 2) / (4 * (p3 τ 1 - p3 τ 0)) ≤ kp₁ * (DG₁ - p3 τ 0) ∧
      kp₂ * (Dinit - DG₂ - p3 τ 1) ≤
        -γ * ((p3 τ 1 - p3 τ 0) ^ 2 - Ds ^ 2) / (4 * (p3 τ 1 - p3 τ 0)) := fun τ hτ ↦ by
    have hopt := isCBFQPOptimal_twoRobotPhase3 (α := α) p₀ hγ hDs hkp₁_le hkp₂_le hDt₂_gt
      hf3_t₂.1 hf3_t₂.2 hτ
    let D := twoRobotPhase3Dist γ Ds t₂ Dt₂ τ
    have hD_pos : 0 < D := twoRobotPhase3Dist_pos γ hDs t₂ hDt₂_gt τ
    have hD_eq : p3 τ 1 - p3 τ 0 = D := by dsimp [p3, D]; ring
    have hc1 : twoRobotPhase3Config (p₀ + s₁_t₂ • unitDir α)
        (p₀ + (s₁_t₂ + Dt₂) • unitDir α) γ Ds α t₂ Dt₂ τ 0 = p₀ + p3 τ 0 • unitDir α := by
      rw [twoRobotPhase3Config_zero_idx, twoRobotPhase3Pos1_def, add_assoc, ← add_smul]
      rfl
    have hc2 : twoRobotPhase3Config (p₀ + s₁_t₂ • unitDir α)
        (p₀ + (s₁_t₂ + Dt₂) • unitDir α) γ Ds α t₂ Dt₂ τ 1 = p₀ + p3 τ 1 • unitDir α := by
      rw [twoRobotPhase3Config_one_idx, twoRobotPhase3Pos2_def, sub_eq_add_neg, ← neg_smul,
        add_assoc, ← add_smul]
      congr 2; dsimp [p3, D]; ring
    have hf1_nn := hopt.1; have hf2_nn := hopt.2.1
    rw [hc1, hc2, feasibilityFlag_collinear_robot1, twoRobotQuadraticFlag_def] at hf1_nn
    rw [hc1, hc2, feasibilityFlag_collinear_robot2, twoRobotQuadraticFlag_def] at hf2_nn
    rw [hD_eq]
    constructor
    · have hmul : 0 ≤ D * (kp₁ * (DG₁ - p3 τ 0) - γ * (D ^ 2 - Ds ^ 2) / (4 * D)) := by
        have hid : D * (kp₁ * (DG₁ - p3 τ 0) - γ * (D ^ 2 - Ds ^ 2) / (4 * D)) =
            -(γ / 4) * D ^ 2 + (DG₁ - p3 τ 0) * kp₁ * D + (γ / 4) * Ds ^ 2 := by
          field_simp [hD_pos.ne']; ring
        rw [hid, ← hD_eq]; exact hf1_nn
      linarith [nonneg_of_mul_nonneg_right hmul hD_pos]
    · have hmul : 0 ≤ D * (-γ * (D ^ 2 - Ds ^ 2) / (4 * D) - kp₂ * (Dinit - DG₂ - p3 τ 1)) := by
        have hid : D * (-γ * (D ^ 2 - Ds ^ 2) / (4 * D) - kp₂ * (Dinit - DG₂ - p3 τ 1)) =
            -(γ / 4) * D ^ 2 + (DG₂ - Dinit + p3 τ 1) * kp₂ * D + (γ / 4) * Ds ^ 2 := by
          field_simp [hD_pos.ne']; ring
        rw [hid, ← hD_eq]; exact hf2_nn
      linarith [nonneg_of_mul_nonneg_right hmul hD_pos]
  have hc_rhs : ∀ τ ≥ 0,
      HasDerivWithinAt c_two (clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ (c_two τ)) (Ici τ) τ := by
    intro τ hτ
    rcases lt_or_ge τ t₁ with hlt1 | hge1
    · have hc_eq_Iio : ∀ x ∈ Iio t₁, c_two x = p1 x := fun x hx ↦ by
        dsimp [c_two]; rw [ite_eq_left hx.le]
      have hc_eq_t : c_two τ = p1 τ := hc_eq_Iio τ hlt1
      have hp1_diff : p1 τ 1 - p1 τ 0 = twoRobotPhase1Dist Dinit DG₁ DG₂ kp₁ kp₂ τ := by
        dsimp [p1]; rw [twoRobotPhase1Dist_def]; ring
      have hb := hp1_bounds τ ⟨hτ, hlt1.le⟩
      have hp1_pos : 0 < p1 τ 1 - p1 τ 0 := lt_of_lt_of_le hDs hb.1
      have hfl := hinact₁ τ ⟨hτ, hlt1⟩
      dsimp only at hfl
      have hfl1 : kp₁ * (DG₁ - p1 τ 0) ≤
          γ * ((p1 τ 1 - p1 τ 0) ^ 2 - Ds ^ 2) / (4 * (p1 τ 1 - p1 τ 0)) := by
        have h1 := hfl.1.le
        rw [twoRobotPhase1Config_zero_idx, twoRobotPhase1Config_one_idx,
          feasibilityFlag_twoRobotPhase1_robot1, twoRobotQuadraticFlag_def] at h1
        have hL1 : DG₁ - p1 τ 0 = DG₁ * Real.exp (-kp₁ * τ) := by dsimp [p1]; ring
        have hmul : 0 ≤ (p1 τ 1 - p1 τ 0) *
            (γ * ((p1 τ 1 - p1 τ 0) ^ 2 - Ds ^ 2) / (4 * (p1 τ 1 - p1 τ 0)) -
              kp₁ * (DG₁ - p1 τ 0)) := by
          have hid : (p1 τ 1 - p1 τ 0) *
              (γ * ((p1 τ 1 - p1 τ 0) ^ 2 - Ds ^ 2) / (4 * (p1 τ 1 - p1 τ 0)) -
                kp₁ * (DG₁ - p1 τ 0)) =
              -(-(γ / 4) * (p1 τ 1 - p1 τ 0) ^ 2 +
                (DG₁ * Real.exp (-kp₁ * τ)) * kp₁ * (p1 τ 1 - p1 τ 0) + (γ / 4) * Ds ^ 2) := by
            rw [hL1]; field_simp [hp1_pos.ne']; ring
          rw [hid, hp1_diff]; linarith
        linarith [nonneg_of_mul_nonneg_right hmul hp1_pos]
      have hfl2 : -γ * ((p1 τ 1 - p1 τ 0) ^ 2 - Ds ^ 2) / (4 * (p1 τ 1 - p1 τ 0)) ≤
          kp₂ * (Dinit - DG₂ - p1 τ 1) := by
        have h2 := hfl.2.le
        rw [twoRobotPhase1Config_zero_idx, twoRobotPhase1Config_one_idx,
          feasibilityFlag_twoRobotPhase1_robot2, twoRobotQuadraticFlag_def] at h2
        have hL2 : Dinit - DG₂ - p1 τ 1 = -(DG₂ * Real.exp (-kp₂ * τ)) := by dsimp [p1]; ring
        have hmul : 0 ≤ (p1 τ 1 - p1 τ 0) *
            (kp₂ * (Dinit - DG₂ - p1 τ 1) -
              (-γ * ((p1 τ 1 - p1 τ 0) ^ 2 - Ds ^ 2) / (4 * (p1 τ 1 - p1 τ 0)))) := by
          have hid : (p1 τ 1 - p1 τ 0) *
              (kp₂ * (Dinit - DG₂ - p1 τ 1) -
                (-γ * ((p1 τ 1 - p1 τ 0) ^ 2 - Ds ^ 2) / (4 * (p1 τ 1 - p1 τ 0)))) =
              -(-(γ / 4) * (p1 τ 1 - p1 τ 0) ^ 2 +
                (DG₂ * Real.exp (-kp₂ * τ)) * kp₂ * (p1 τ 1 - p1 τ 0) + (γ / 4) * Ds ^ 2) := by
            rw [hL2]; field_simp [hp1_pos.ne']; ring
          rw [hid, hp1_diff]; linarith
        linarith [nonneg_of_mul_nonneg_right hmul hp1_pos]
      have hp1_rhs : clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ (p1 τ) =
          ![kp₁ * (DG₁ - p1 τ 0), kp₂ * (Dinit - DG₂ - p1 τ 1)] := by
        rw [clVecField_eq_of_bounds hDs hDG₁ hDG₂ hb.1 hb.2.1 hb.2.2]
        funext i; fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]; exact min_eq_left hfl1
        · simp only [Fin.mk_one, Matrix.cons_val_one]; exact max_eq_left hfl2
      rw [hc_eq_t, hp1_rhs]
      refine (h1_deriv τ).hasDerivWithinAt.congr_of_eventuallyEq ?_ hc_eq_t
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt1)] with x hx
      exact hc_eq_Iio x hx
    · rcases lt_or_ge τ t₂ with hlt2 | hge2
      · have hc_eq_Ico : ∀ x ∈ Ico t₁ t₂, c_two x = p2 x := fun x hx ↦ by
          dsimp [c_two]
          rcases eq_or_lt_of_le hx.1 with rfl | hgt
          · rw [ite_eq_left le_rfl]; funext i; fin_cases i
            · dsimp only [Fin.zero_eta, Matrix.cons_val_zero, p1, p2]
              rw [twoRobotPhase2Dist_self]
              dsimp only [Dt₁]; rw [twoRobotPhase1Dist_def]; ring
            · rfl
          · rw [ite_eq_right (not_le.mpr hgt), ite_eq_left hx.2.le]
        have hc_eq_t : c_two τ = p2 τ := hc_eq_Ico τ ⟨hge1, hlt2⟩
        have hb := hp2_bounds τ ⟨hge1, hlt2.le⟩
        have hp2_rhs : clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ (p2 τ) =
            ![γ * ((p2 τ 1 - p2 τ 0) ^ 2 - Ds ^ 2) / (4 * (p2 τ 1 - p2 τ 0)),
              kp₂ * (Dinit - DG₂ - p2 τ 1)] := by
          rw [clVecField_eq_of_bounds hDs hDG₁ hDG₂ hb.1 hb.2.1 hb.2.2]
          funext i; fin_cases i
          · simp only [Fin.zero_eta, Matrix.cons_val_zero]
            exact min_eq_right (hf1_active_p2 τ ⟨hge1, hlt2.le⟩)
          · simp only [Fin.mk_one, Matrix.cons_val_one]
            exact max_eq_left (hf2_inact_p2 τ ⟨hge1, hlt2.le⟩)
        rw [hc_eq_t, hp2_rhs]
        refine (h2_deriv τ ⟨hge1, hlt2.le⟩).hasDerivWithinAt.congr_of_eventuallyEq ?_ hc_eq_t
        filter_upwards [inter_mem_nhdsWithin (Ici τ) (Iio_mem_nhds hlt2)] with x hx
        exact hc_eq_Ico x ⟨hge1.trans hx.1, hx.2⟩
      · have hc_eq_Ici : ∀ x ∈ Ici t₂, c_two x = p3 x := fun x hx ↦ by
          dsimp [c_two]
          have hx1 : ¬ x ≤ t₁ := not_le.mpr (lt_of_lt_of_le ht₁_lt_t₂ hx)
          rw [ite_eq_right hx1]
          rcases eq_or_lt_of_le hx with rfl | hgt
          · rw [ite_eq_left le_rfl]; funext i; fin_cases i
            · dsimp only [Fin.zero_eta, Matrix.cons_val_zero, p2, p3, s₁_t₂]
              have hDt₂_eq : twoRobotPhase2Dist γ Ds Dinit DG₂ kp₂ t₁ Dt₁ t₂ = Dt₂ := rfl
              rw [hDt₂_eq, twoRobotPhase3Dist_self γ Ds t₂ (lt_trans hDs hDt₂_gt).le]
              ring
            · dsimp only [Fin.mk_one, Matrix.cons_val_one, p2, p3, s₁_t₂]
              rw [twoRobotPhase3Dist_self γ Ds t₂ (lt_trans hDs hDt₂_gt).le]
              ring
          · rw [ite_eq_right (not_le.mpr hgt)]
        have hc_eq_t : c_two τ = p3 τ := hc_eq_Ici τ hge2
        have hb := hp3_bounds τ hge2
        have hp3_rhs : clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ (p3 τ) =
            ![γ * ((p3 τ 1 - p3 τ 0) ^ 2 - Ds ^ 2) / (4 * (p3 τ 1 - p3 τ 0)),
              -γ * ((p3 τ 1 - p3 τ 0) ^ 2 - Ds ^ 2) / (4 * (p3 τ 1 - p3 τ 0))] := by
          rw [clVecField_eq_of_bounds hDs hDG₁ hDG₂ hb.1 hb.2.1 hb.2.2]
          funext i; fin_cases i
          · simp only [Fin.zero_eta, Matrix.cons_val_zero]; exact min_eq_right (hp3_act τ hge2).1
          · simp only [Fin.mk_one, Matrix.cons_val_one]; exact max_eq_right (hp3_act τ hge2).2
        rw [hc_eq_t, hp3_rhs]
        refine (hp3_deriv τ).hasDerivWithinAt.congr_of_eventuallyEq ?_ hc_eq_t
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact hc_eq_Ici x (hge2.trans hx)
  obtain ⟨L, hLip⟩ := clVecField_lipschitz γ Ds Dinit DG₁ DG₂ kp₁ kp₂
  have hcl_cont : Continuous (clCoordFlow γ Ds Dinit DG₁ DG₂ kp₁ kp₂) :=
    continuous_iff_continuousAt.mpr fun τ ↦
      (hasDerivAt_clCoordFlow γ Ds Dinit DG₁ DG₂ kp₁ kp₂ τ).continuousAt
  have hflow_eq : clCoordFlow γ Ds Dinit DG₁ DG₂ kp₁ kp₂ t = c_two t := by
    refine ODE_solution_unique (v := fun _ x ↦ clVecField γ Ds Dinit DG₁ DG₂ kp₁ kp₂ x)
      (fun _ ↦ hLip) hcl_cont.continuousOn
      (fun τ _ ↦ (hasDerivAt_clCoordFlow γ Ds Dinit DG₁ DG₂ kp₁ kp₂ τ).hasDerivWithinAt)
      hc_cont.continuousOn (fun τ hτ ↦ hc_rhs τ hτ.1) ?_ ⟨ht, le_rfl⟩
    rw [clCoordFlow_zero]
    dsimp [c_two]; rw [ite_eq_left ht₁_pos.le]; funext i; fin_cases i <;> simp [p1]
  rw [hcfg_eq t, hcl_eq t, hflow_eq]

end Papers.arxiv_2206_01781
