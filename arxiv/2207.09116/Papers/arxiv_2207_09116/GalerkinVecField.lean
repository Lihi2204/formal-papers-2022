module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huimin Yu, Xiaomin Zhang, Jiawei Sun,
   "Time-periodic solution to nonhomogeneous isentropic compressible Euler equations with
   time-periodic boundary conditions", arXiv:2207.09116, https://arxiv.org/abs/2207.09116.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_09116.GalerkinCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Clamped Spectral Galerkin Vector Field and Global Lipschitz Continuity

Smoothly clamped finite-dimensional Galerkin vector field on `GalerkinState N` for `(4.1)` /
`(4.3)`, with continuity and global Lipschitz bounds (`arXiv:2207.09116v1`).

## Main declarations

- `Papers.arxiv_2207_09116.galerkinCutoff`: smooth piecewise-linear cutoff on $H^2$ energy.
- `Papers.arxiv_2207_09116.galerkinClampedRhs1`,
  `Papers.arxiv_2207_09116.galerkinClampedRhs2`: clamped characteristic-speed RHS.
- `Papers.arxiv_2207_09116.galerkinVecField`: globally Lipschitz Galerkin ODE vector field.
- `Papers.arxiv_2207_09116.galerkinVecField_continuous_and_lipschitz`: continuity and global
  Lipschitz estimate on `GalerkinState N`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09116

open Complex CompressibleEuler Filter MeasureTheory Set TauCeti
open scoped ContDiff Real Topology

section GalerkinVectorField

/-- Piecewise-linear energy cutoff interpolating from `1` on `[0, (3δ/4)^2]` to `0` on
`[(7δ/8)^2, ∞)`. -/
def galerkinCutoff (δ E : ℝ) : ℝ :=
  max 0 (min 1 (((7 * δ / 8) ^ 2 - E) / ((7 * δ / 8) ^ 2 - (3 * δ / 4) ^ 2)))

theorem galerkinCutoff_bounds {δ E : ℝ} :
    0 ≤ galerkinCutoff δ E ∧ galerkinCutoff δ E ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem galerkinCutoff_eq_one_of_le {δ E : ℝ} (hδ : 0 < δ)
    (hE : E ≤ (3 * δ / 4) ^ 2) : galerkinCutoff δ E = 1 := by
  have hden : 0 < (7 * δ / 8) ^ 2 - (3 * δ / 4) ^ 2 := by nlinarith
  have hge : 1 ≤ ((7 * δ / 8) ^ 2 - E) / ((7 * δ / 8) ^ 2 - (3 * δ / 4) ^ 2) := by
    rw [le_div_iff₀ hden]; linarith
  simp [galerkinCutoff, min_eq_left hge]

theorem galerkinCutoff_eq_zero_of_ge {δ E : ℝ} (hδ : 0 < δ)
    (hE : (7 * δ / 8) ^ 2 ≤ E) : galerkinCutoff δ E = 0 := by
  have hden : 0 < (7 * δ / 8) ^ 2 - (3 * δ / 4) ^ 2 := by nlinarith
  have hle : ((7 * δ / 8) ^ 2 - E) / ((7 * δ / 8) ^ 2 - (3 * δ / 4) ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hE) hden.le
  simp [galerkinCutoff, min_eq_right (hle.trans zero_le_one), hle]

theorem abs_galerkinCutoff_sub_le {δ E₁ E₂ : ℝ} (hδ : 0 < δ) :
    |galerkinCutoff δ E₁ - galerkinCutoff δ E₂| ≤
      |E₁ - E₂| / ((7 * δ / 8) ^ 2 - (3 * δ / 4) ^ 2) := by
  let den := (7 * δ / 8) ^ 2 - (3 * δ / 4) ^ 2
  have hden : 0 < den := by dsimp only [den]; nlinarith
  let x := ((7 * δ / 8) ^ 2 - E₁) / den; let y := ((7 * δ / 8) ^ 2 - E₂) / den
  have h1 : |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |min 1 x - min 1 y| := by
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (min 1 x - min 1 y))] using
      abs_max_sub_max_le_max (0 : ℝ) (min 1 x) 0 (min 1 y)
  have h2 : |min 1 x - min 1 y| ≤ |x - y| := by
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))] using
      abs_min_sub_min_le_max (1 : ℝ) x 1 y
  have h3 : |x - y| = |E₁ - E₂| / den := by
    dsimp only [x, y]
    rw [show ((7 * δ / 8) ^ 2 - E₁) / den - ((7 * δ / 8) ^ 2 - E₂) / den = -(E₁ - E₂) / den by
      ring, abs_div, abs_neg, abs_of_pos hden]
  exact h1.trans (h2.trans_eq h3)

/-- Characteristic-clamped first component of the perturbation ODE right-hand side on
`GalerkinState N`. -/
def galerkinClampedRhs1 (a γ P ρBar uBar : ℝ) [Fact (0 < P)] (α : ℝ → ℝ) {N : ℕ}
    (v : GalerkinState N) (t : ℝ) : ℝ :=
  let lamMin := (uBar - isenSoundSpeed a γ ρBar) / 2
  let f₁ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N v.1)
  let f₂ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N v.2)
  let lam := max lamMin (pertLambda1 a γ ρBar uBar α f₁ f₂ t);
  -(1 / lam) * deriv f₁ t + (α t / 2) * (1 / lam) * (f₁ t + f₂ t)

theorem galerkinClampedRhs1_def (a γ P ρBar uBar : ℝ) [Fact (0 < P)] (α : ℝ → ℝ) {N : ℕ}
    (v : GalerkinState N) (t : ℝ) :
    galerkinClampedRhs1 a γ P ρBar uBar α v t =
      let lamMin := (uBar - isenSoundSpeed a γ ρBar) / 2
      let f₁ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N v.1)
      let f₂ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N v.2)
      let lam := max lamMin (pertLambda1 a γ ρBar uBar α f₁ f₂ t);
      -(1 / lam) * deriv f₁ t + (α t / 2) * (1 / lam) * (f₁ t + f₂ t) := rfl

/-- Characteristic-clamped second component of the perturbation ODE right-hand side on
`GalerkinState N`. -/
def galerkinClampedRhs2 (a γ P ρBar uBar : ℝ) [Fact (0 < P)] (α : ℝ → ℝ) {N : ℕ}
    (v : GalerkinState N) (t : ℝ) : ℝ :=
  let lamMin := (uBar - isenSoundSpeed a γ ρBar) / 2
  let f₁ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N v.1)
  let f₂ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N v.2)
  let lam := max lamMin (pertLambda2 a γ ρBar uBar α f₁ f₂ t);
  -(1 / lam) * deriv f₂ t + (α t / 2) * (1 / lam) * (f₁ t + f₂ t)

theorem galerkinClampedRhs2_def (a γ P ρBar uBar : ℝ) [Fact (0 < P)] (α : ℝ → ℝ) {N : ℕ}
    (v : GalerkinState N) (t : ℝ) :
    galerkinClampedRhs2 a γ P ρBar uBar α v t =
      let lamMin := (uBar - isenSoundSpeed a γ ρBar) / 2
      let f₁ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N v.1)
      let f₂ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N v.2)
      let lam := max lamMin (pertLambda2 a γ ρBar uBar α f₁ f₂ t);
      -(1 / lam) * deriv f₂ t + (α t / 2) * (1 / lam) * (f₁ t + f₂ t) := rfl

theorem continuous_periodic_galerkinClampedRhs {a γ P ρBar uBar : ℝ} [Fact (0 < P)]
    (hγ : 1 < γ) (hsnc : isenSoundSpeed a γ ρBar < uBar) {α : ℝ → ℝ} (hα : Continuous α)
    (hα_p : Function.Periodic α P) (hF_p : Function.Periodic (forcingIntegral α) P) {N : ℕ}
    (v : GalerkinState N) :
    Continuous (galerkinClampedRhs1 a γ P ρBar uBar α v) ∧
      Function.Periodic (galerkinClampedRhs1 a γ P ρBar uBar α v) P ∧
      Continuous (galerkinClampedRhs2 a γ P ρBar uBar α v) ∧
      Function.Periodic (galerkinClampedRhs2 a γ P ρBar uBar α v) P := by
  let lamMin := (uBar - isenSoundSpeed a γ ρBar) / 2
  have hlamMin : 0 < lamMin := half_pos (sub_pos.mpr hsnc)
  let f₁ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N v.1)
  let f₂ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N v.2)
  have hf1_cd := (contDiff_three_of_four P (trigPolyToSobolev 4 N v.1)).1
  have hf2_cd := (contDiff_three_of_four P (trigPolyToSobolev 4 N v.2)).1
  have hf1_p : Function.Periodic f₁ P := realToContinuousMap_periodic P _ _
  have hf2_p : Function.Periodic f₂ P := realToContinuousMap_periodic P _ _
  have hu_c : Continuous (bgVelocity uBar α) := (contDiff_one_bgVelocity hα uBar).continuous
  have hu_p : Function.Periodic (bgVelocity uBar α) P := fun t ↦ by
    simp [bgVelocity_def, hF_p t]
  have hl1_c : Continuous fun t ↦ max lamMin (pertLambda1 a γ ρBar uBar α f₁ f₂ t) := by
    simp_rw [pertLambda1_eq hγ.ne']
    exact continuous_const.max (((hu_c.sub continuous_const).add
      (continuous_const.mul hf1_cd.continuous)).sub (continuous_const.mul hf2_cd.continuous))
  have hl2_c : Continuous fun t ↦ max lamMin (pertLambda2 a γ ρBar uBar α f₁ f₂ t) := by
    simp_rw [pertLambda2_eq hγ.ne']
    exact continuous_const.max (((hu_c.add continuous_const).add
      (continuous_const.mul hf1_cd.continuous)).add (continuous_const.mul hf2_cd.continuous))
  have hl1_ne : ∀ t, max lamMin (pertLambda1 a γ ρBar uBar α f₁ f₂ t) ≠ 0 :=
    fun t ↦ (hlamMin.trans_le (le_max_left _ _)).ne'
  have hl2_ne : ∀ t, max lamMin (pertLambda2 a γ ρBar uBar α f₁ f₂ t) ≠ 0 :=
    fun t ↦ (hlamMin.trans_le (le_max_left _ _)).ne'
  have hl1_p : ∀ t, max lamMin (pertLambda1 a γ ρBar uBar α f₁ f₂ (t + P)) =
      max lamMin (pertLambda1 a γ ρBar uBar α f₁ f₂ t) := fun t ↦ by
    simp only [pertLambda1_eq hγ.ne', hu_p t, hf1_p t, hf2_p t]
  have hl2_p : ∀ t, max lamMin (pertLambda2 a γ ρBar uBar α f₁ f₂ (t + P)) =
      max lamMin (pertLambda2 a γ ρBar uBar α f₁ f₂ t) := fun t ↦ by
    simp only [pertLambda2_eq hγ.ne', hu_p t, hf1_p t, hf2_p t]
  have hrhs1 : galerkinClampedRhs1 a γ P ρBar uBar α v = fun t ↦
      -(1 / max lamMin (pertLambda1 a γ ρBar uBar α f₁ f₂ t)) * deriv f₁ t +
        (α t / 2) * (1 / max lamMin (pertLambda1 a γ ρBar uBar α f₁ f₂ t)) * (f₁ t + f₂ t) := rfl
  have hrhs2 : galerkinClampedRhs2 a γ P ρBar uBar α v = fun t ↦
      -(1 / max lamMin (pertLambda2 a γ ρBar uBar α f₁ f₂ t)) * deriv f₂ t +
        (α t / 2) * (1 / max lamMin (pertLambda2 a γ ρBar uBar α f₁ f₂ t)) * (f₁ t + f₂ t) := rfl
  refine ⟨?_, fun t ↦ ?_, ?_, fun t ↦ ?_⟩
  · rw [hrhs1]
    exact ((continuous_const.div hl1_c hl1_ne).neg.mul (hf1_cd.continuous_deriv (by norm_num))).add
      (((hα.div_const 2).mul (continuous_const.div hl1_c hl1_ne)).mul
        (hf1_cd.continuous.add hf2_cd.continuous))
  · rw [hrhs1]; dsimp only
    rw [hα_p t, hf1_p t, hf2_p t, hf1_p.deriv t, hl1_p t]
  · rw [hrhs2]
    exact ((continuous_const.div hl2_c hl2_ne).neg.mul (hf2_cd.continuous_deriv (by norm_num))).add
      (((hα.div_const 2).mul (continuous_const.div hl2_c hl2_ne)).mul
        (hf1_cd.continuous.add hf2_cd.continuous))
  · rw [hrhs2]; dsimp only
    rw [hα_p t, hf1_p t, hf2_p t, hf2_p.deriv t, hl2_p t]

/-- Globally truncated and clamped spectral Galerkin vector field on `GalerkinState N`. -/
def galerkinVecField (a γ P ρBar uBar : ℝ) [Fact (0 < P)] (hγ : 1 < γ)
    (hsnc : isenSoundSpeed a γ ρBar < uBar) {α : ℝ → ℝ} (hα : Continuous α)
    (hα_p : Function.Periodic α P) (hF_p : Function.Periodic (forcingIntegral α) P)
    (δ : ℝ) (N : ℕ) (v : GalerkinState N) : GalerkinState N :=
  let hcp := continuous_periodic_galerkinClampedRhs hγ hsnc hα hα_p hF_p v
  let s₁ := CircleSobolev.ofContinuousMap P (periodicRealToCircleC hcp.1 hcp.2.1)
  let s₂ := CircleSobolev.ofContinuousMap P (periodicRealToCircleC hcp.2.2.1 hcp.2.2.2)
  let hs₁ : IsRealValued s₁ := isRealValued_ofContinuousMap P _ fun x ↦ by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x; simp
  let hs₂ : IsRealValued s₂ := isRealValued_ofContinuousMap P _ fun x ↦ by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x; simp
  galerkinCutoff δ (galerkinH2EnergySq P v) • (projToTrigPoly N s₁ hs₁, projToTrigPoly N s₂ hs₂)

theorem galerkinVecField_def (a γ P ρBar uBar : ℝ) [Fact (0 < P)] (hγ : 1 < γ)
    (hsnc : isenSoundSpeed a γ ρBar < uBar) {α : ℝ → ℝ} (hα : Continuous α)
    (hα_p : Function.Periodic α P) (hF_p : Function.Periodic (forcingIntegral α) P)
    (δ : ℝ) (N : ℕ) (v : GalerkinState N) :
    galerkinVecField a γ P ρBar uBar hγ hsnc hα hα_p hF_p δ N v =
      let hcp := continuous_periodic_galerkinClampedRhs hγ hsnc hα hα_p hF_p v
      let s₁ := CircleSobolev.ofContinuousMap P (periodicRealToCircleC hcp.1 hcp.2.1)
      let s₂ := CircleSobolev.ofContinuousMap P (periodicRealToCircleC hcp.2.2.1 hcp.2.2.2)
      let hs₁ : IsRealValued s₁ := isRealValued_ofContinuousMap P _ fun x ↦ by
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x; simp
      let hs₂ : IsRealValued s₂ := isRealValued_ofContinuousMap P _ fun x ↦ by
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x; simp
      galerkinCutoff δ (galerkinH2EnergySq P v) •
        (projToTrigPoly N s₁ hs₁, projToTrigPoly N s₂ hs₂) := rfl

theorem galerkinVecField_eq_zero_of_lt {a γ P ρBar uBar : ℝ} [hP : Fact (0 < P)]
    (hγ : 1 < γ) (hsnc : isenSoundSpeed a γ ρBar < uBar) {α : ℝ → ℝ} (hα : Continuous α)
    (hα_p : Function.Periodic α P) (hF_p : Function.Periodic (forcingIntegral α) P)
    {δ : ℝ} (hδ : 0 < δ) {N : ℕ} {v : GalerkinState N}
    (hv : Real.sqrt ((7 * δ / 8) ^ 2 / P) < ‖v‖) :
    galerkinVecField a γ P ρBar uBar hγ hsnc hα hα_p hF_p δ N v = 0 := by
  have hE : (7 * δ / 8) ^ 2 ≤ galerkinH2EnergySq P v := by
    by_contra hlt
    exact (not_lt.mpr (norm_galerkinState_le_of_energy P v (not_le.mp hlt).le)) hv
  simp [galerkinVecField, galerkinCutoff_eq_zero_of_ge hδ hE]

theorem galerkinVecField_continuous_and_lipschitz {a γ P ρBar uBar : ℝ} [hP : Fact (0 < P)]
    (hγ : 1 < γ) (hsnc : isenSoundSpeed a γ ρBar < uBar) {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α)
    {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    let F := galerkinVecField a γ P ρBar uBar hγ hsnc hα.continuous hα.periodic
      (forcingIntegral_periodic hα) δ N
    Continuous F ∧ ∃ K : ℝ, ∀ v w, ‖F v - F w‖ ≤ K * ‖v - w‖ := by
  intro F
  have hP0 := hP.out
  have hF_p := forcingIntegral_periodic hα
  obtain ⟨Mα, hMα_nn, hMα⟩ := exists_uniform_bound_of_isAdmissibleForcing hP0 hα
  let lamMin := (uBar - isenSoundSpeed a γ ρBar) / 2
  have hlamMin : 0 < lamMin := half_pos (sub_pos.mpr hsnc)
  let r_hi := (7 * δ / 8) ^ 2
  let r_lo := (3 * δ / 4) ^ 2
  have hden : 0 < r_hi - r_lo := by dsimp only [r_hi, r_lo]; nlinarith
  let R_in := Real.sqrt (r_hi / P)
  let R_ball := R_in + 1
  have hR_ball : 0 ≤ R_ball := by dsimp only [R_ball, R_in]; positivity
  let L0 := ((CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)).restrictScalars ℝ).comp
    (trigPolyToSobolev 2 N)
  let L1 := ((CircleSobolev.derivative P (s := 0) (by norm_num)).restrictScalars ℝ).comp
    (((CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)).restrictScalars ℝ).comp
      (trigPolyToSobolev 2 N))
  let L2 := ((CircleSobolev.derivative P (s := 0) (by norm_num)).restrictScalars ℝ).comp
    (((CircleSobolev.derivative P (s := 1) (by norm_num)).restrictScalars ℝ).comp
      (trigPolyToSobolev 2 N))
  let c0 := circleEmbedConst 4 * ‖trigPolyToSobolev 4 N‖
  let c1 := circleEmbedConst 3 * (2 * π / P) * ‖trigPolyToSobolev 4 N‖
  have hc0 : 0 ≤ c0 := mul_nonneg (circleEmbedConst_nonneg 4) (norm_nonneg (trigPolyToSobolev 4 N))
  have hc1 : 0 ≤ c1 := mul_nonneg (mul_nonneg (circleEmbedConst_nonneg 3) (by positivity))
    (norm_nonneg (trigPolyToSobolev 4 N))
  have hf_bd : ∀ {i : Fin 2} (v : GalerkinState N) (t : ℝ),
      let u : trigPolySubmodule N := if i = 0 then v.1 else v.2
      let f := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N u)
      |f t| ≤ c0 * ‖v‖ ∧ |deriv f t| ≤ c1 * ‖v‖ := fun {i} v t ↦ by
    dsimp only
    let u : trigPolySubmodule N := if i = 0 then v.1 else v.2
    let u4 := trigPolyToSobolev 4 N u
    have hu_n : ‖u‖ ≤ ‖v‖ := by
      fin_cases i
      · exact le_max_left ‖v.1‖ ‖v.2‖
      · exact le_max_right ‖v.1‖ ‖v.2‖
    have hu4_n : ‖u4‖ ≤ ‖trigPolyToSobolev 4 N‖ * ‖v‖ :=
      ((trigPolyToSobolev 4 N).le_opNorm u).trans (mul_le_mul_of_nonneg_left hu_n (norm_nonneg _))
    have h0 : |realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) u4 t| ≤ c0 * ‖v‖ :=
      (abs_realToContinuousMap_le P (by norm_num) u4 t).trans
        ((mul_le_mul_of_nonneg_left hu4_n (circleEmbedConst_nonneg 4)).trans_eq
          (by dsimp only [c0]; ring))
    have h1 : |deriv (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) u4) t| ≤ c1 * ‖v‖ := by
      rw [(contDiff_three_of_four P u4).2.1]
      calc |realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 3)
              (CircleSobolev.derivative P (s := 3) (by norm_num) u4) t|
          ≤ circleEmbedConst 3 * ‖CircleSobolev.derivative P (s := 3) (by norm_num) u4‖ :=
            abs_realToContinuousMap_le P (by norm_num) _ t
        _ ≤ circleEmbedConst 3 * (2 * π / P * ‖u4‖) := mul_le_mul_of_nonneg_left
            (CircleSobolev.norm_derivative_le P (by norm_num) u4) (circleEmbedConst_nonneg 3)
        _ ≤ circleEmbedConst 3 * (2 * π / P * (‖trigPolyToSobolev 4 N‖ * ‖v‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu4_n (by positivity))
              (circleEmbedConst_nonneg 3)
        _ = c1 * ‖v‖ := by dsimp only [c1]; ring
    exact ⟨h0, h1⟩
  have hf_diff : ∀ (v w : GalerkinState N) (t : ℝ),
      let f₁v := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N v.1)
      let f₂v := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N v.2)
      let f₁w := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N w.1)
      let f₂w := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N w.2)
      |f₁v t - f₁w t| ≤ c0 * ‖v - w‖ ∧ |f₂v t - f₂w t| ≤ c0 * ‖v - w‖ ∧
      |deriv f₁v t - deriv f₁w t| ≤ c1 * ‖v - w‖ ∧ |deriv f₂v t - deriv f₂w t| ≤ c1 * ‖v - w‖ :=
    fun v w t ↦ by
      have h0_1 := (hf_bd (i := 0) (v - w) t).1
      have h0_2 := (hf_bd (i := 1) (v - w) t).1
      have h1_1 := (hf_bd (i := 0) (v - w) t).2
      have h1_2 := (hf_bd (i := 1) (v - w) t).2
      simp only [↓reduceIte, one_ne_zero] at h0_1 h0_2 h1_1 h1_2
      have heq1 : realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
          (trigPolyToSobolev 4 N (v - w).1) =
          fun τ ↦ realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
            (trigPolyToSobolev 4 N v.1) τ -
          realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N w.1) τ :=
        funext fun τ ↦ by simp [map_sub, realToContinuousMap_sub]
      have heq2 : realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
          (trigPolyToSobolev 4 N (v - w).2) =
          fun τ ↦ realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
            (trigPolyToSobolev 4 N v.2) τ -
          realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N w.2) τ :=
        funext fun τ ↦ by simp [map_sub, realToContinuousMap_sub]
      have hd_sub : ∀ (g₁ g₂ : ℝ → ℝ), ContDiff ℝ 1 g₁ → ContDiff ℝ 1 g₂ →
          deriv (fun τ ↦ g₁ τ - g₂ τ) t = deriv g₁ t - deriv g₂ t := fun g₁ g₂ h1 h2 ↦
        ((h1.differentiable one_ne_zero t).hasDerivAt.sub
          (h2.differentiable one_ne_zero t).hasDerivAt).deriv
      have hc1v := (contDiff_three_of_four P (trigPolyToSobolev 4 N v.1)).1.of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
      have hc1w := (contDiff_three_of_four P (trigPolyToSobolev 4 N w.1)).1.of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
      have hc2v := (contDiff_three_of_four P (trigPolyToSobolev 4 N v.2)).1.of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
      have hc2w := (contDiff_three_of_four P (trigPolyToSobolev 4 N w.2)).1.of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
      rw [heq1] at h0_1 h1_1; rw [heq2] at h0_2 h1_2
      rw [hd_sub _ _ hc1v hc1w] at h1_1; rw [hd_sub _ _ hc2v hc2w] at h1_2
      exact ⟨h0_1, h0_2, h1_1, h1_2⟩
  let M_R : ℝ := c1 * R_ball / lamMin + Mα * c0 * R_ball / lamMin
  have hMR_nn : 0 ≤ M_R := by dsimp only [M_R]; positivity
  have hR_pair_bd : ∀ v : GalerkinState N, ‖v‖ ≤ R_ball →
      (∀ t, |galerkinClampedRhs1 a γ P ρBar uBar α v t| ≤ M_R ∧
        |galerkinClampedRhs2 a γ P ρBar uBar α v t| ≤ M_R) ∧
      ‖(projToTrigPoly N (CircleSobolev.ofContinuousMap P (periodicRealToCircleC
          (continuous_periodic_galerkinClampedRhs hγ hsnc hα.continuous hα.periodic hF_p v).1
          (continuous_periodic_galerkinClampedRhs hγ hsnc hα.continuous hα.periodic hF_p v).2.1))
          (isRealValued_ofContinuousMap P _ fun x ↦ by
            obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x; simp),
        projToTrigPoly N (CircleSobolev.ofContinuousMap P (periodicRealToCircleC
          (continuous_periodic_galerkinClampedRhs hγ hsnc hα.continuous hα.periodic hF_p v).2.2.1
          (continuous_periodic_galerkinClampedRhs hγ hsnc hα.continuous hα.periodic hF_p v).2.2.2))
          (isRealValued_ofContinuousMap P _ fun x ↦ by
            obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x; simp))‖ ≤ M_R :=
    fun v hv ↦ by
      have hpt : ∀ t, |galerkinClampedRhs1 a γ P ρBar uBar α v t| ≤ M_R ∧
          |galerkinClampedRhs2 a γ P ρBar uBar α v t| ≤ M_R := fun t ↦ by
        have hcomp : ∀ (d lam f1 f2 : ℝ), lamMin ≤ lam → |d| ≤ c1 * R_ball →
            |f1| ≤ c0 * R_ball → |f2| ≤ c0 * R_ball →
            |-(1 / lam) * d + (α t / 2) * (1 / lam) * (f1 + f2)| ≤ M_R :=
          fun d lam f1 f2 hlam hd h1 h2 ↦ by
            have hlp := hlamMin.trans_le hlam
            have hinv : |1 / lam| ≤ 1 / lamMin := by
              rw [abs_of_pos (one_div_pos.mpr hlp)]; exact one_div_le_one_div_of_le hlamMin hlam
            have ht1 : |-(1 / lam) * d| ≤ c1 * R_ball / lamMin := by
              rw [abs_mul, abs_neg]
              exact (mul_le_mul hinv hd (abs_nonneg _) (by positivity)).trans_eq (by ring)
            have ht2 : |(α t / 2) * (1 / lam) * (f1 + f2)| ≤ Mα * c0 * R_ball / lamMin := by
              rw [abs_mul, abs_mul, abs_div, abs_two]
              have hf12 : |f1 + f2| ≤ 2 * (c0 * R_ball) := (abs_add_le _ _).trans (by linarith)
              exact (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right (hMα t).1 zero_le_two)
                hinv (abs_nonneg _) (by positivity)) hf12 (abs_nonneg _) (by positivity)).trans_eq
                (by ring)
            exact (abs_add_le _ _).trans (by dsimp only [M_R]; linarith)
        have b1 := hf_bd (i := 0) v t; have b2 := hf_bd (i := 1) v t
        have b10 : |realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
            (trigPolyToSobolev 4 N v.1) t| ≤ c0 * R_ball :=
          b1.1.trans (mul_le_mul_of_nonneg_left hv hc0)
        have b20 : |realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
            (trigPolyToSobolev 4 N v.2) t| ≤ c0 * R_ball :=
          b2.1.trans (mul_le_mul_of_nonneg_left hv hc0)
        exact ⟨hcomp _ _ _ _ (le_max_left _ _) (b1.2.trans (mul_le_mul_of_nonneg_left hv hc1))
            b10 b20,
          hcomp _ _ _ _ (le_max_left _ _) (b2.2.trans (mul_le_mul_of_nonneg_left hv hc1))
            b10 b20⟩
      refine ⟨hpt, max_le ?_ ?_⟩
      · change ‖projN 0 N _‖ ≤ M_R
        refine (norm_projN_le 0 N _).trans (norm_ofContinuousMap_le_of_le P _ hMR_nn fun x ↦ ?_)
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
        simpa [Real.norm_eq_abs] using (hpt t).1
      · change ‖projN 0 N _‖ ≤ M_R
        refine (norm_projN_le 0 N _).trans (norm_ofContinuousMap_le_of_le P _ hMR_nn fun x ↦ ?_)
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
        simpa [Real.norm_eq_abs] using (hpt t).2
  have hF_bd : ∀ v : GalerkinState N, ‖F v‖ ≤ M_R := fun v ↦ by
    by_cases hv : R_in < ‖v‖
    · dsimp only [F]
      rw [galerkinVecField_eq_zero_of_lt hγ hsnc hα.continuous hα.periodic hF_p hδ hv, norm_zero]
      exact hMR_nn
    · have hv_ball : ‖v‖ ≤ R_ball := (not_lt.mp hv).trans (by dsimp only [R_ball]; linarith)
      dsimp only [F, galerkinVecField]
      rw [norm_smul, Real.norm_of_nonneg galerkinCutoff_bounds.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) galerkinCutoff_bounds.2).trans
        (hR_pair_bd v hv_ball).2
  let cγ : ℝ := (γ + 1 + |γ - 3|) / 2
  have hcγ : 0 < cγ := by dsimp only [cγ]; positivity
  let L_R : ℝ := c1 / lamMin + cγ * c0 * (c1 * R_ball + Mα * c0 * R_ball) / lamMin ^ 2 +
    Mα * c0 / lamMin
  let L_E : ℝ := 4 * P * R_ball * (‖L0‖ ^ 2 + ‖L1‖ ^ 2 + ‖L2‖ ^ 2)
  let L_ball : ℝ := (L_E / (r_hi - r_lo)) * M_R + L_R
  have hLball_nn : 0 ≤ L_ball := by dsimp only [L_ball, L_E, L_R]; positivity
  have hLip_ball : ∀ v w : GalerkinState N, ‖v‖ ≤ R_ball → ‖w‖ ≤ R_ball →
      ‖F v - F w‖ ≤ L_ball * ‖v - w‖ := fun v w hv hw ↦ by
    have hE_diff : |galerkinH2EnergySq P v - galerkinH2EnergySq P w| ≤ L_E * ‖v - w‖ := by
      have hdiff_s : ∀ (L : trigPolySubmodule N →L[ℝ] CircleSobolev 0 ℂ)
          (x y : trigPolySubmodule N), ‖x‖ ≤ R_ball → ‖y‖ ≤ R_ball → ‖x - y‖ ≤ ‖v - w‖ →
          |‖L x‖ ^ 2 - ‖L y‖ ^ 2| ≤ 2 * R_ball * ‖L‖ ^ 2 * ‖v - w‖ := fun L x y hx hy hxy ↦ by
        rw [sq_sub_sq, mul_comm, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        have h1 : |‖L x‖ - ‖L y‖| ≤ ‖L‖ * ‖v - w‖ := by
          refine (abs_norm_sub_norm_le _ _).trans ?_
          rw [← map_sub]
          exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxy (norm_nonneg _))
        have h2 : ‖L x‖ + ‖L y‖ ≤ 2 * R_ball * ‖L‖ := by
          have ha := (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
          have hb := (L.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
          linarith
        calc |‖L x‖ - ‖L y‖| * (‖L x‖ + ‖L y‖)
            ≤ (‖L‖ * ‖v - w‖) * (2 * R_ball * ‖L‖) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = 2 * R_ball * ‖L‖ ^ 2 * ‖v - w‖ := by ring
      have hv1 : ‖v.1‖ ≤ R_ball := (le_max_left ‖v.1‖ ‖v.2‖).trans hv
      have hv2 : ‖v.2‖ ≤ R_ball := (le_max_right ‖v.1‖ ‖v.2‖).trans hv
      have hw1 : ‖w.1‖ ≤ R_ball := (le_max_left ‖w.1‖ ‖w.2‖).trans hw
      have hw2 : ‖w.2‖ ≤ R_ball := (le_max_right ‖w.1‖ ‖w.2‖).trans hw
      have hvw1 : ‖v.1 - w.1‖ ≤ ‖v - w‖ := le_max_left _ _
      have hvw2 : ‖v.2 - w.2‖ ≤ ‖v - w‖ := le_max_right _ _
      have hsum : galerkinH2EnergySq P v - galerkinH2EnergySq P w =
          P * ((‖L0 v.1‖ ^ 2 - ‖L0 w.1‖ ^ 2) + (‖L1 v.1‖ ^ 2 - ‖L1 w.1‖ ^ 2) +
            (‖L2 v.1‖ ^ 2 - ‖L2 w.1‖ ^ 2) + (‖L0 v.2‖ ^ 2 - ‖L0 w.2‖ ^ 2) +
            (‖L1 v.2‖ ^ 2 - ‖L1 w.2‖ ^ 2) + (‖L2 v.2‖ ^ 2 - ‖L2 w.2‖ ^ 2)) := by
        simp only [galerkinH2EnergySq_def, periodicH2EnergySq_def, L0, L1, L2,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
        ring
      rw [hsum, abs_mul, abs_of_pos hP0]
      have h6 : |(‖L0 v.1‖ ^ 2 - ‖L0 w.1‖ ^ 2) + (‖L1 v.1‖ ^ 2 - ‖L1 w.1‖ ^ 2) +
          (‖L2 v.1‖ ^ 2 - ‖L2 w.1‖ ^ 2) + (‖L0 v.2‖ ^ 2 - ‖L0 w.2‖ ^ 2) +
          (‖L1 v.2‖ ^ 2 - ‖L1 w.2‖ ^ 2) + (‖L2 v.2‖ ^ 2 - ‖L2 w.2‖ ^ 2)| ≤
          2 * (2 * R_ball * (‖L0‖ ^ 2 + ‖L1‖ ^ 2 + ‖L2‖ ^ 2) * ‖v - w‖) := by
        have a1 := hdiff_s L0 v.1 w.1 hv1 hw1 hvw1
        have a2 := hdiff_s L1 v.1 w.1 hv1 hw1 hvw1
        have a3 := hdiff_s L2 v.1 w.1 hv1 hw1 hvw1
        have a4 := hdiff_s L0 v.2 w.2 hv2 hw2 hvw2
        have a5 := hdiff_s L1 v.2 w.2 hv2 hw2 hvw2
        have a6 := hdiff_s L2 v.2 w.2 hv2 hw2 hvw2
        linarith [abs_add_le (‖L0 v.1‖ ^ 2 - ‖L0 w.1‖ ^ 2 + (‖L1 v.1‖ ^ 2 - ‖L1 w.1‖ ^ 2) +
          (‖L2 v.1‖ ^ 2 - ‖L2 w.1‖ ^ 2) + (‖L0 v.2‖ ^ 2 - ‖L0 w.2‖ ^ 2) +
          (‖L1 v.2‖ ^ 2 - ‖L1 w.2‖ ^ 2)) (‖L2 v.2‖ ^ 2 - ‖L2 w.2‖ ^ 2),
          abs_add_le (‖L0 v.1‖ ^ 2 - ‖L0 w.1‖ ^ 2 + (‖L1 v.1‖ ^ 2 - ‖L1 w.1‖ ^ 2) +
          (‖L2 v.1‖ ^ 2 - ‖L2 w.1‖ ^ 2) + (‖L0 v.2‖ ^ 2 - ‖L0 w.2‖ ^ 2))
          (‖L1 v.2‖ ^ 2 - ‖L1 w.2‖ ^ 2),
          abs_add_le (‖L0 v.1‖ ^ 2 - ‖L0 w.1‖ ^ 2 + (‖L1 v.1‖ ^ 2 - ‖L1 w.1‖ ^ 2) +
          (‖L2 v.1‖ ^ 2 - ‖L2 w.1‖ ^ 2)) (‖L0 v.2‖ ^ 2 - ‖L0 w.2‖ ^ 2),
          abs_add_le (‖L0 v.1‖ ^ 2 - ‖L0 w.1‖ ^ 2 + (‖L1 v.1‖ ^ 2 - ‖L1 w.1‖ ^ 2))
          (‖L2 v.1‖ ^ 2 - ‖L2 w.1‖ ^ 2),
          abs_add_le (‖L0 v.1‖ ^ 2 - ‖L0 w.1‖ ^ 2) (‖L1 v.1‖ ^ 2 - ‖L1 w.1‖ ^ 2)]
      calc P * _ ≤ P * (2 * (2 * R_ball * (‖L0‖ ^ 2 + ‖L1‖ ^ 2 + ‖L2‖ ^ 2) * ‖v - w‖)) :=
            mul_le_mul_of_nonneg_left h6 hP0.le
        _ = L_E * ‖v - w‖ := by dsimp only [L_E]; ring
    have hψ_diff : |galerkinCutoff δ (galerkinH2EnergySq P v) -
        galerkinCutoff δ (galerkinH2EnergySq P w)| ≤ (L_E / (r_hi - r_lo)) * ‖v - w‖ :=
      (abs_galerkinCutoff_sub_le hδ).trans
        ((div_le_div_of_nonneg_right hE_diff hden.le).trans_eq (by ring))
    have hR_pt_diff : ∀ t,
        |galerkinClampedRhs1 a γ P ρBar uBar α v t -
          galerkinClampedRhs1 a γ P ρBar uBar α w t| ≤ L_R * ‖v - w‖ ∧
        |galerkinClampedRhs2 a γ P ρBar uBar α v t -
          galerkinClampedRhs2 a γ P ρBar uBar α w t| ≤ L_R * ‖v - w‖ := fun t ↦ by
      have hsub_core : ∀ (l₁ l₂ f1v f2v dfv f1w f2w dfw : ℝ),
          lamMin ≤ l₁ → lamMin ≤ l₂ → |l₁ - l₂| ≤ cγ * c0 * ‖v - w‖ →
          |f1v| ≤ c0 * R_ball → |f2v| ≤ c0 * R_ball → |dfv| ≤ c1 * R_ball →
          |f1v - f1w| ≤ c0 * ‖v - w‖ → |f2v - f2w| ≤ c0 * ‖v - w‖ →
          |dfv - dfw| ≤ c1 * ‖v - w‖ →
          |(-(1 / l₁) * dfv + (α t / 2) * (1 / l₁) * (f1v + f2v)) -
            (-(1 / l₂) * dfw + (α t / 2) * (1 / l₂) * (f1w + f2w))| ≤ L_R * ‖v - w‖ :=
        fun l₁ l₂ f1v f2v dfv f1w f2w dfw hl₁ hl₂ hdl h1v h2v hdv h1d h2d hdd ↦ by
          have hl1p := hlamMin.trans_le hl₁
          have hl2p := hlamMin.trans_le hl₂
          have hinv2 : |1 / l₂| ≤ 1 / lamMin := by
            rw [abs_of_pos (one_div_pos.mpr hl2p)]; exact one_div_le_one_div_of_le hlamMin hl₂
          have hinv_d : |1 / l₁ - 1 / l₂| ≤ (cγ * c0 / lamMin ^ 2) * ‖v - w‖ := by
            rw [show 1 / l₁ - 1 / l₂ = (l₂ - l₁) / (l₁ * l₂) by field_simp [hl1p.ne', hl2p.ne'],
              abs_div, abs_sub_comm l₂ l₁, abs_mul, abs_of_pos hl1p, abs_of_pos hl2p]
            have hprod : lamMin ^ 2 ≤ l₁ * l₂ := by nlinarith
            calc |l₁ - l₂| / (l₁ * l₂)
                ≤ |l₁ - l₂| / lamMin ^ 2 :=
                  div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hlamMin) hprod
              _ ≤ (cγ * c0 * ‖v - w‖) / lamMin ^ 2 :=
                  div_le_div_of_nonneg_right hdl (sq_nonneg _)
              _ = (cγ * c0 / lamMin ^ 2) * ‖v - w‖ := by ring
          have hinv_d' : |1 / l₂ - 1 / l₁| ≤ (cγ * c0 / lamMin ^ 2) * ‖v - w‖ := by
            rw [abs_sub_comm]; exact hinv_d
          have heq : (-(1 / l₁) * dfv + (α t / 2) * (1 / l₁) * (f1v + f2v)) -
              (-(1 / l₂) * dfw + (α t / 2) * (1 / l₂) * (f1w + f2w)) =
              ((1 / l₂ - 1 / l₁) * dfv - (1 / l₂) * (dfv - dfw)) +
              (α t / 2) * ((1 / l₁ - 1 / l₂) * (f1v + f2v) +
                (1 / l₂) * ((f1v - f1w) + (f2v - f2w))) := by ring
          have htA : |(1 / l₂ - 1 / l₁) * dfv| ≤
              (cγ * c0 * c1 * R_ball / lamMin ^ 2) * ‖v - w‖ := by
            rw [abs_mul]
            exact (mul_le_mul hinv_d' hdv (abs_nonneg _) (by positivity)).trans_eq (by ring)
          have htB : |(1 / l₂) * (dfv - dfw)| ≤ (c1 / lamMin) * ‖v - w‖ := by
            rw [abs_mul]
            exact (mul_le_mul hinv2 hdd (abs_nonneg _) (by positivity)).trans_eq (by ring)
          have htC : |(1 / l₁ - 1 / l₂) * (f1v + f2v)| ≤
              (2 * cγ * c0 ^ 2 * R_ball / lamMin ^ 2) * ‖v - w‖ := by
            rw [abs_mul]
            have hf12 : |f1v + f2v| ≤ 2 * (c0 * R_ball) := (abs_add_le _ _).trans (by linarith)
            exact (mul_le_mul hinv_d hf12 (abs_nonneg _) (by positivity)).trans_eq (by ring)
          have htD : |(1 / l₂) * ((f1v - f1w) + (f2v - f2w))| ≤ (2 * c0 / lamMin) * ‖v - w‖ := by
            rw [abs_mul]
            have hf12d : |(f1v - f1w) + (f2v - f2w)| ≤ 2 * (c0 * ‖v - w‖) :=
              (abs_add_le _ _).trans ((add_le_add h1d h2d).trans_eq (by ring))
            exact (mul_le_mul hinv2 hf12d (abs_nonneg _) (by positivity)).trans_eq (by ring)
          have hbr : |(α t / 2) * ((1 / l₁ - 1 / l₂) * (f1v + f2v) +
              (1 / l₂) * ((f1v - f1w) + (f2v - f2w)))| ≤
              (cγ * c0 * Mα * c0 * R_ball / lamMin ^ 2 + Mα * c0 / lamMin) * ‖v - w‖ := by
            rw [abs_mul, abs_div, abs_two]
            have h1 := (abs_add_le _ _).trans (add_le_add htC htD)
            exact (mul_le_mul (div_le_div_of_nonneg_right (hMα t).1 zero_le_two) h1
              (abs_nonneg _) (by positivity)).trans_eq (by ring)
          rw [heq]
          have h1 := (abs_sub _ _).trans (add_le_add htA htB)
          have hsum_eq : (cγ * c0 * c1 * R_ball / lamMin ^ 2) * ‖v - w‖ +
              (c1 / lamMin) * ‖v - w‖ +
              (cγ * c0 * Mα * c0 * R_ball / lamMin ^ 2 + Mα * c0 / lamMin) * ‖v - w‖ =
              L_R * ‖v - w‖ := by
            dsimp only [L_R]; ring
          exact (abs_add_le _ _).trans (by linarith)
      let f₁v := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N v.1)
      let f₂v := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N v.2)
      let f₁w := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N w.1)
      let f₂w := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N w.2)
      have hv0 := hf_bd (i := 0) v t; have hv1 := hf_bd (i := 1) v t
      have hd := hf_diff v w t
      have hl1_d : |max lamMin (pertLambda1 a γ ρBar uBar α f₁v f₂v t) -
          max lamMin (pertLambda1 a γ ρBar uBar α f₁w f₂w t)| ≤ cγ * c0 * ‖v - w‖ := by
        have hmx := abs_max_sub_max_le_max lamMin (pertLambda1 a γ ρBar uBar α f₁v f₂v t) lamMin
          (pertLambda1 a γ ρBar uBar α f₁w f₂w t)
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg (pertLambda1 a γ ρBar uBar α f₁v f₂v t -
          pertLambda1 a γ ρBar uBar α f₁w f₂w t))] at hmx
        refine hmx.trans ?_
        rw [pertLambda1_eq hγ.ne', pertLambda1_eq hγ.ne',
          show (bgVelocity uBar α t - isenSoundSpeed a γ ρBar + ((γ + 1) / 2) * f₁v t -
            ((γ - 3) / 2) * f₂v t) - (bgVelocity uBar α t - isenSoundSpeed a γ ρBar +
            ((γ + 1) / 2) * f₁w t - ((γ - 3) / 2) * f₂w t) =
            ((γ + 1) / 2) * (f₁v t - f₁w t) - ((γ - 3) / 2) * (f₂v t - f₂w t) by ring]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_div, abs_div, abs_two, abs_of_pos (by linarith : 0 < γ + 1)]
        calc (γ + 1) / 2 * |f₁v t - f₁w t| + |γ - 3| / 2 * |f₂v t - f₂w t|
            ≤ (γ + 1) / 2 * (c0 * ‖v - w‖) + |γ - 3| / 2 * (c0 * ‖v - w‖) :=
              add_le_add (mul_le_mul_of_nonneg_left hd.1 (by positivity))
                (mul_le_mul_of_nonneg_left hd.2.1 (by positivity))
          _ = cγ * c0 * ‖v - w‖ := by dsimp only [cγ]; ring
      have hl2_d : |max lamMin (pertLambda2 a γ ρBar uBar α f₁v f₂v t) -
          max lamMin (pertLambda2 a γ ρBar uBar α f₁w f₂w t)| ≤ cγ * c0 * ‖v - w‖ := by
        have hmx := abs_max_sub_max_le_max lamMin (pertLambda2 a γ ρBar uBar α f₁v f₂v t) lamMin
          (pertLambda2 a γ ρBar uBar α f₁w f₂w t)
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg (pertLambda2 a γ ρBar uBar α f₁v f₂v t -
          pertLambda2 a γ ρBar uBar α f₁w f₂w t))] at hmx
        refine hmx.trans ?_
        rw [pertLambda2_eq hγ.ne', pertLambda2_eq hγ.ne',
          show (bgVelocity uBar α t + isenSoundSpeed a γ ρBar + ((3 - γ) / 2) * f₁v t +
            ((γ + 1) / 2) * f₂v t) - (bgVelocity uBar α t + isenSoundSpeed a γ ρBar +
            ((3 - γ) / 2) * f₁w t + ((γ + 1) / 2) * f₂w t) =
            ((3 - γ) / 2) * (f₁v t - f₁w t) + ((γ + 1) / 2) * (f₂v t - f₂w t) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_div, abs_div, abs_two, abs_of_pos (by linarith : 0 < γ + 1),
          abs_sub_comm]
        calc |γ - 3| / 2 * |f₁v t - f₁w t| + (γ + 1) / 2 * |f₂v t - f₂w t|
            ≤ |γ - 3| / 2 * (c0 * ‖v - w‖) + (γ + 1) / 2 * (c0 * ‖v - w‖) :=
              add_le_add (mul_le_mul_of_nonneg_left hd.1 (by positivity))
                (mul_le_mul_of_nonneg_left hd.2.1 (by positivity))
          _ = cγ * c0 * ‖v - w‖ := by dsimp only [cγ]; ring
      exact ⟨hsub_core _ _ _ _ _ _ _ _ (le_max_left _ _) (le_max_left _ _) hl1_d
          (hv0.1.trans (mul_le_mul_of_nonneg_left hv hc0))
          (hv1.1.trans (mul_le_mul_of_nonneg_left hv hc0))
          (hv0.2.trans (mul_le_mul_of_nonneg_left hv hc1)) hd.1 hd.2.1 hd.2.2.1,
        hsub_core _ _ _ _ _ _ _ _ (le_max_left _ _) (le_max_left _ _) hl2_d
          (hv0.1.trans (mul_le_mul_of_nonneg_left hv hc0))
          (hv1.1.trans (mul_le_mul_of_nonneg_left hv hc0))
          (hv1.2.trans (mul_le_mul_of_nonneg_left hv hc1)) hd.1 hd.2.1 hd.2.2.2⟩
    let hcpv := continuous_periodic_galerkinClampedRhs hγ hsnc hα.continuous hα.periodic hF_p v
    let hcpw := continuous_periodic_galerkinClampedRhs hγ hsnc hα.continuous hα.periodic hF_p w
    let hsv1 : IsRealValued
        (CircleSobolev.ofContinuousMap P (periodicRealToCircleC hcpv.1 hcpv.2.1)) :=
      isRealValued_ofContinuousMap P _ fun x ↦ by
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x; simp
    let hsv2 : IsRealValued
        (CircleSobolev.ofContinuousMap P (periodicRealToCircleC hcpv.2.2.1 hcpv.2.2.2)) :=
      isRealValued_ofContinuousMap P _ fun x ↦ by
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x; simp
    let hsw1 : IsRealValued
        (CircleSobolev.ofContinuousMap P (periodicRealToCircleC hcpw.1 hcpw.2.1)) :=
      isRealValued_ofContinuousMap P _ fun x ↦ by
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x; simp
    let hsw2 : IsRealValued
        (CircleSobolev.ofContinuousMap P (periodicRealToCircleC hcpw.2.2.1 hcpw.2.2.2)) :=
      isRealValued_ofContinuousMap P _ fun x ↦ by
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x; simp
    let rv : GalerkinState N :=
      (projToTrigPoly N (CircleSobolev.ofContinuousMap P (periodicRealToCircleC hcpv.1 hcpv.2.1))
          hsv1,
        projToTrigPoly N
          (CircleSobolev.ofContinuousMap P (periodicRealToCircleC hcpv.2.2.1 hcpv.2.2.2)) hsv2)
    let rw_ : GalerkinState N :=
      (projToTrigPoly N (CircleSobolev.ofContinuousMap P (periodicRealToCircleC hcpw.1 hcpw.2.1))
          hsw1,
        projToTrigPoly N
          (CircleSobolev.ofContinuousMap P (periodicRealToCircleC hcpw.2.2.1 hcpw.2.2.2)) hsw2)
    have hrv_rw : ‖rv - rw_‖ ≤ L_R * ‖v - w‖ := by
      have hc_diff : ∀ {g₁ g₂ : ℝ → ℝ} (hg₁_c : Continuous g₁) (hg₁_p : Function.Periodic g₁ P)
          (hg₂_c : Continuous g₂) (hg₂_p : Function.Periodic g₂ P)
          (hs1 hs2 : IsRealValued _) (hpt : ∀ t, |g₁ t - g₂ t| ≤ L_R * ‖v - w‖),
          ‖projToTrigPoly N
              (CircleSobolev.ofContinuousMap P (periodicRealToCircleC hg₁_c hg₁_p)) hs1 -
            projToTrigPoly N
              (CircleSobolev.ofContinuousMap P (periodicRealToCircleC hg₂_c hg₂_p)) hs2‖ ≤
            L_R * ‖v - w‖ := fun hg₁_c hg₁_p hg₂_c hg₂_p hs1 hs2 hpt ↦ by
        change ‖projN 0 N (CircleSobolev.ofContinuousMap P (periodicRealToCircleC hg₁_c hg₁_p)) -
          projN 0 N (CircleSobolev.ofContinuousMap P (periodicRealToCircleC hg₂_c hg₂_p))‖ ≤ _
        rw [← map_sub, ← map_sub]
        refine (norm_projN_le 0 N _).trans ?_
        have hF_sub : periodicRealToCircleC hg₁_c hg₁_p - periodicRealToCircleC hg₂_c hg₂_p =
            periodicRealToCircleC (hg₁_c.sub hg₂_c) (hg₁_p.sub hg₂_p) := by
          ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x; simp
        rw [hF_sub]
        refine norm_ofContinuousMap_le_of_le P _ (mul_nonneg (by dsimp only [L_R]; positivity)
          (norm_nonneg _)) fun x ↦ ?_
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
        rw [periodicRealToCircleC_coe, Complex.norm_real, Real.norm_eq_abs]
        exact hpt t
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
      exact max_le
        (hc_diff hcpv.1 hcpv.2.1 hcpw.1 hcpw.2.1 hsv1 hsw1 fun t ↦ (hR_pt_diff t).1)
        (hc_diff hcpv.2.2.1 hcpv.2.2.2 hcpw.2.2.1 hcpw.2.2.2 hsv2 hsw2 fun t ↦ (hR_pt_diff t).2)
    have hsplit : F v - F w = (galerkinCutoff δ (galerkinH2EnergySq P v) -
        galerkinCutoff δ (galerkinH2EnergySq P w)) • rv +
        galerkinCutoff δ (galerkinH2EnergySq P w) • (rv - rw_) := by
      change galerkinCutoff δ (galerkinH2EnergySq P v) • rv -
        galerkinCutoff δ (galerkinH2EnergySq P w) • rw_ = _
      rw [sub_smul, smul_sub]; abel
    rw [hsplit]
    have ht1 : ‖(galerkinCutoff δ (galerkinH2EnergySq P v) -
        galerkinCutoff δ (galerkinH2EnergySq P w)) • rv‖ ≤
        (L_E / (r_hi - r_lo)) * M_R * ‖v - w‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc _ ≤ ((L_E / (r_hi - r_lo)) * ‖v - w‖) * M_R :=
            mul_le_mul hψ_diff (hR_pair_bd v hv).2 (norm_nonneg _) (by positivity)
        _ = (L_E / (r_hi - r_lo)) * M_R * ‖v - w‖ := by ring
    have ht2 : ‖galerkinCutoff δ (galerkinH2EnergySq P w) • (rv - rw_)‖ ≤ L_R * ‖v - w‖ := by
      rw [norm_smul, Real.norm_of_nonneg galerkinCutoff_bounds.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) galerkinCutoff_bounds.2).trans hrv_rw
    exact (norm_add_le _ _).trans (by dsimp only [L_ball]; linarith)
  let K_glob : ℝ := max M_R L_ball
  have hKglob_nn : 0 ≤ K_glob := le_max_of_le_left hMR_nn
  have hLip : ∀ v w : GalerkinState N, ‖F v - F w‖ ≤ K_glob * ‖v - w‖ := fun v w ↦ by
    by_cases hv_out : R_in < ‖v‖
    · by_cases hw_out : R_in < ‖w‖
      · dsimp only [F]
        rw [galerkinVecField_eq_zero_of_lt hγ hsnc hα.continuous hα.periodic hF_p hδ hv_out,
          galerkinVecField_eq_zero_of_lt hγ hsnc hα.continuous hα.periodic hF_p hδ hw_out,
          sub_self, norm_zero]
        exact mul_nonneg hKglob_nn (norm_nonneg _)
      · have hw_in : ‖w‖ ≤ R_in := not_lt.mp hw_out
        by_cases hv_far : R_ball < ‖v‖
        · dsimp only [F]
          rw [galerkinVecField_eq_zero_of_lt hγ hsnc hα.continuous hα.periodic hF_p hδ hv_out,
            zero_sub, norm_neg]
          have hgap : 1 ≤ ‖v - w‖ := by
            have h1 : 1 ≤ ‖v‖ - ‖w‖ := by dsimp only [R_ball] at hv_far; linarith
            exact h1.trans (norm_sub_norm_le v w)
          calc ‖galerkinVecField a γ P ρBar uBar hγ hsnc hα.continuous hα.periodic hF_p δ N w‖
              ≤ M_R := hF_bd w
            _ ≤ M_R * ‖v - w‖ := le_mul_of_one_le_right hMR_nn hgap
            _ ≤ K_glob * ‖v - w‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        · exact (hLip_ball v w (not_lt.mp hv_far)
            (hw_in.trans (by dsimp only [R_ball]; linarith))).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · have hv_in : ‖v‖ ≤ R_in := not_lt.mp hv_out
      by_cases hw_far : R_ball < ‖w‖
      · dsimp only [F]
        rw [galerkinVecField_eq_zero_of_lt hγ hsnc hα.continuous hα.periodic hF_p hδ
            ((by dsimp only [R_ball]; linarith : R_in < R_ball).trans hw_far),
          sub_zero]
        have hgap : 1 ≤ ‖v - w‖ := by
          have h1 : 1 ≤ ‖w‖ - ‖v‖ := by dsimp only [R_ball] at hw_far; linarith
          exact h1.trans (norm_sub_norm_le w v |>.trans_eq (norm_sub_rev w v))
        calc ‖galerkinVecField a γ P ρBar uBar hγ hsnc hα.continuous hα.periodic hF_p δ N v‖
            ≤ M_R := hF_bd v
          _ ≤ M_R * ‖v - w‖ := le_mul_of_one_le_right hMR_nn hgap
          _ ≤ K_glob * ‖v - w‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      · exact (hLip_ball v w (hv_in.trans (by dsimp only [R_ball]; linarith))
          (not_lt.mp hw_far)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  refine ⟨Metric.continuous_iff.mpr fun v ε hε ↦ ⟨ε / (K_glob + 1), div_pos hε (by linarith),
    fun w hw ↦ ?_⟩, K_glob, hLip⟩
  rw [dist_eq_norm] at hw ⊢
  calc ‖F w - F v‖ ≤ K_glob * ‖w - v‖ := hLip w v
    _ ≤ (K_glob + 1) * ‖w - v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (K_glob + 1) * (ε / (K_glob + 1)) := mul_lt_mul_of_pos_left hw (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

end GalerkinVectorField

end Papers.arxiv_2207_09116

end
