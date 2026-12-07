module

/-
Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Yuusuke Sugiyama, "Formation of
  singularities for a family of 1D quasilinear wave equations", arXiv:2203.04807 (v1),
  https://arxiv.org/abs/2203.04807. Public domain dedication under CC0 1.0
  (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
  https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
  Lean 4; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.Analysis.PDE.DiagonalHyperbolic.Continuation
public import PaperLib.Analysis.PDE.DiagonalHyperbolic.Defs
public import Papers.arxiv_2203_04807.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.PDE.DiagonalHyperbolic.CharacteristicDeriv
import PaperLib.Analysis.PDE.DiagonalHyperbolic.CoefficientBounds
import PaperLib.Analysis.PDE.DiagonalHyperbolic.Uniqueness

/-!
# Local Existence, Continuation, and Blow-Up Alternative for the 1D Quasilinear Wave Equation

This module connects the quasilinear wave equation
$$u_{tt} = c(u)^2 u_{xx} + \lambda c(u) c'(u) (u_x)^2$$
to the diagonal hyperbolic local existence and continuation theory of
`PaperLib.Analysis.PDE.DiagonalHyperbolic` via the first-order Riemann variable system for
$w = (u, R, S)$:
* $\partial_t u = \frac{1}{2}(R + S)$,
* $\partial_t R - c(u)\partial_x R = \frac{c'(u)}{4 c(u)}
  (\lambda R^2 + 2(1-\lambda)RS - (2-\lambda)S^2)$,
* $\partial_t S + c(u)\partial_x S = \frac{c'(u)}{4 c(u)}
  (\lambda S^2 + 2(1-\lambda)RS - (2-\lambda)R^2)$.

## Main declarations

* `Papers.arxiv_2203_04807.exists_waveSpeed_c2_bounds_near_zero`: $C^2$ neighborhood bounds on `c`.
* `Papers.arxiv_2203_04807.waveStateDomain`, `Papers.arxiv_2203_04807.waveDiagLam`,
  `Papers.arxiv_2203_04807.waveDiagG`, `Papers.arxiv_2203_04807.waveInitData`: $3 \times 3$
  diagonal hyperbolic formulation of the quasilinear wave equation.
* `Papers.arxiv_2203_04807.constructedWaveSol`,
  `Papers.arxiv_2203_04807.constructedWaveMaxLifespan`: canonical maximal classical $C^2$
  solution obtained by gluing the maximal forward diagonal solution with a local backward
  diagonal solution across $t = 0$.
* `Papers.arxiv_2203_04807.constructedWaveSol_isClassical_and_compactSupport`: proves that
  `constructedWaveSol` is a compactly supported $C^2$ classical wave solution on every `[0, T']`
  below `constructedWaveMaxLifespan`, with $0 < \text{lifespan}$.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal Interval

namespace Papers.arxiv_2203_04807

/-! ### 1. $C^2$ neighborhood bounds and $3 \times 3$ diagonal hyperbolic system -/

section DiagonalSetup

/-- If `c` is `C^2` at `0` with `c(0) = c₀ > 0` and `c'(0) = c₁ > 0`, there exists `δ_c > 0`
such that on `(-2 δ_c, 2 δ_c)`, `c` is `C^2` and satisfies `(1/2) c₀ ≤ c ≤ 2 c₀` and
`(1/2) c₁ ≤ c' ≤ 2 c₁`. -/
theorem exists_waveSpeed_c2_bounds_near_zero {c : ℝ → ℝ} {c₀ c₁ : ℝ}
    (hc : ContDiffAt ℝ 2 c 0) (hc0 : c 0 = c₀) (hc'0 : deriv c 0 = c₁)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ∃ δ_c : ℝ, 0 < δ_c ∧ ∀ θ : ℝ, |θ| < 2 * δ_c →
      ContDiffAt ℝ 2 c θ ∧
      (1 / 2) * c₀ ≤ c θ ∧ c θ ≤ 2 * c₀ ∧
      (1 / 2) * c₁ ≤ deriv c θ ∧ deriv c θ ≤ 2 * c₁ := by
  have hc_ev : ∀ᶠ θ in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 c θ := hc.eventually (by simp)
  have hc_cont : ContinuousAt c 0 := hc.continuousAt
  have hc'_cont : ContinuousAt (deriv c) 0 :=
    (hc.derivWithin (by norm_num) : ContDiffAt ℝ 1 (deriv c) 0).continuousAt
  have h1 : ∀ᶠ θ in 𝓝 (0 : ℝ), c θ ∈ Icc ((1 / 2) * c₀) (2 * c₀) :=
    hc_cont.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have h2 : ∀ᶠ θ in 𝓝 (0 : ℝ), deriv c θ ∈ Icc ((1 / 2) * c₁) (2 * c₁) :=
    hc'_cont.eventually (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp (hc_ev.and (h1.and h2))
  refine ⟨r / 2, half_pos hr_pos, fun θ hθ ↦ ?_⟩
  have hmem : θ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith
  obtain ⟨hcd, ⟨hc_lo, hc_hi⟩, ⟨hc'_lo, hc'_hi⟩⟩ := hr hmem
  exact ⟨hcd, hc_lo, hc_hi, hc'_lo, hc'_hi⟩

/-- Open state domain `U = {w : Fin 3 → ℝ | |w 0| < δ_c}` for `(u, R, S)`. -/
@[expose] def waveStateDomain (δ_c : ℝ) : Set (Fin 3 → ℝ) := {w | |w 0| < δ_c}

lemma isOpen_waveStateDomain (δ_c : ℝ) : IsOpen (waveStateDomain δ_c) :=
  isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const

/-- Characteristic speeds `[0, -s c(u), s c(u)]` for the `(u, R, S)` system (`s = 1` forward,
`s = -1` time-reversed). -/
@[expose] def waveDiagLam (c : ℝ → ℝ) (s : ℝ) (_ _ : ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, -s * c (w 0), s * c (w 0)]

/-- Source vector for the `(u, R, S)` diagonal system (`s = 1` forward, `s = -1` time-reversed). -/
@[expose] def waveDiagG (c : ℝ → ℝ) (lam s : ℝ) (_ _ : ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![s * ((w 1 + w 2) / 2),
    s * ((deriv c (w 0) / (4 * c (w 0))) *
      (lam * (w 1) ^ 2 + 2 * (1 - lam) * w 1 * w 2 - (2 - lam) * (w 2) ^ 2)),
    s * ((deriv c (w 0) / (4 * c (w 0))) *
      (lam * (w 2) ^ 2 + 2 * (1 - lam) * w 1 * w 2 - (2 - lam) * (w 1) ^ 2))]

@[simp] lemma waveDiagLam_zero (c : ℝ → ℝ) (s t x : ℝ) (w : Fin 3 → ℝ) :
    waveDiagLam c s t x w 0 = 0 := rfl
@[simp] lemma waveDiagLam_one (c : ℝ → ℝ) (s t x : ℝ) (w : Fin 3 → ℝ) :
    waveDiagLam c s t x w 1 = -s * c (w 0) := rfl
@[simp] lemma waveDiagLam_two (c : ℝ → ℝ) (s t x : ℝ) (w : Fin 3 → ℝ) :
    waveDiagLam c s t x w 2 = s * c (w 0) := rfl
@[simp] lemma waveDiagG_zero (c : ℝ → ℝ) (lam s t x : ℝ) (w : Fin 3 → ℝ) :
    waveDiagG c lam s t x w 0 = s * ((w 1 + w 2) / 2) := rfl
@[simp] lemma waveDiagG_one (c : ℝ → ℝ) (lam s t x : ℝ) (w : Fin 3 → ℝ) :
    waveDiagG c lam s t x w 1 = s * ((deriv c (w 0) / (4 * c (w 0))) *
      (lam * (w 1) ^ 2 + 2 * (1 - lam) * w 1 * w 2 - (2 - lam) * (w 2) ^ 2)) := rfl
@[simp] lemma waveDiagG_two (c : ℝ → ℝ) (lam s t x : ℝ) (w : Fin 3 → ℝ) :
    waveDiagG c lam s t x w 2 = s * ((deriv c (w 0) / (4 * c (w 0))) *
      (lam * (w 2) ^ 2 + 2 * (1 - lam) * w 1 * w 2 - (2 - lam) * (w 1) ^ 2)) := rfl

private lemma contDiffAt_waveDiagLam_state {c : ℝ → ℝ} {c₀ δ_c s : ℝ}
    (_hc₀ : 0 < c₀)
    (hc_b : ∀ θ : ℝ, |θ| < 2 * δ_c → ContDiffAt ℝ 2 c θ ∧ (1 / 2) * c₀ ≤ c θ)
    {w : Fin 3 → ℝ} (hw : w ∈ waveStateDomain δ_c) (i : Fin 3) :
    ContDiffAt ℝ 1 (fun z : Fin 3 → ℝ ↦ waveDiagLam c s 0 0 z i) w := by
  have hδ : 0 < δ_c := lt_of_le_of_lt (abs_nonneg _) hw
  have hθ : |w 0| < 2 * δ_c := lt_trans hw (by linarith)
  have hc1 : ContDiffAt ℝ 1 c (w 0) := (hc_b (w 0) hθ).1.of_le (by norm_num)
  have hproj : ContDiff ℝ 1 (fun z : Fin 3 → ℝ ↦ z 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff
  fin_cases i
  · exact contDiffAt_const
  · exact contDiffAt_const.mul (hc1.comp w hproj.contDiffAt)
  · exact contDiffAt_const.mul (hc1.comp w hproj.contDiffAt)

private lemma contDiffAt_waveDiagG_state {c : ℝ → ℝ} {c₀ δ_c lam s : ℝ}
    (hc₀ : 0 < c₀)
    (hc_b : ∀ θ : ℝ, |θ| < 2 * δ_c → ContDiffAt ℝ 2 c θ ∧ (1 / 2) * c₀ ≤ c θ)
    {w : Fin 3 → ℝ} (hw : w ∈ waveStateDomain δ_c) (i : Fin 3) :
    ContDiffAt ℝ 1 (fun z : Fin 3 → ℝ ↦ waveDiagG c lam s 0 0 z i) w := by
  have hδ : 0 < δ_c := lt_of_le_of_lt (abs_nonneg _) hw
  have hθ : |w 0| < 2 * δ_c := lt_trans hw (by linarith)
  have hc2 : ContDiffAt ℝ 2 c (w 0) := (hc_b (w 0) hθ).1
  have hc1 : ContDiffAt ℝ 1 c (w 0) := hc2.of_le (by norm_num)
  have hc'1 : ContDiffAt ℝ 1 (deriv c) (w 0) := hc2.derivWithin (by norm_num)
  have hc_ne : 4 * c (w 0) ≠ 0 := by linarith [(hc_b (w 0) hθ).2]
  have hcoeff_1d : ContDiffAt ℝ 1 (fun θ ↦ deriv c θ / (4 * c θ)) (w 0) :=
    hc'1.div (contDiffAt_const.mul hc1) hc_ne
  have hp0 : ContDiffAt ℝ 1 (fun z : Fin 3 → ℝ ↦ z 0) w :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ 1 (fun z : Fin 3 → ℝ ↦ z 1) w :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt
  have hp2 : ContDiffAt ℝ 1 (fun z : Fin 3 → ℝ ↦ z 2) w :=
    (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt
  have hcoeff : ContDiffAt ℝ 1 (fun z : Fin 3 → ℝ ↦ deriv c (z 0) / (4 * c (z 0))) w := by
    simpa only [Function.comp_def] using hcoeff_1d.comp w hp0
  fin_cases i
  · exact contDiffAt_const.mul ((hp1.add hp2).div_const 2)
  · dsimp [waveDiagG]
    refine contDiffAt_const.mul (hcoeff.mul ?_)
    exact (((contDiffAt_const.mul (hp1.pow 2)).add
      ((contDiffAt_const.mul hp1).mul hp2)).sub (contDiffAt_const.mul (hp2.pow 2)))
  · dsimp [waveDiagG]
    refine contDiffAt_const.mul (hcoeff.mul ?_)
    exact (((contDiffAt_const.mul (hp2.pow 2)).add
      ((contDiffAt_const.mul hp1).mul hp2)).sub (contDiffAt_const.mul (hp1.pow 2)))

/-- Locally uniform `C^1` bounds on `waveStateDomain δ_c` for
`(waveDiagLam c s, waveDiagG c lam s)`. -/
theorem hasLocallyUniformDiagC1Bounds_waveDiag {c : ℝ → ℝ} {c₀ δ_c lam s : ℝ}
    (hc₀ : 0 < c₀) (_hδ : 0 < δ_c)
    (hc_b : ∀ θ : ℝ, |θ| < 2 * δ_c → ContDiffAt ℝ 2 c θ ∧ (1 / 2) * c₀ ≤ c θ) :
    DiagonalHyperbolic.HasLocallyUniformDiagC1Bounds
      (waveStateDomain δ_c) 0 (waveDiagLam c s) (waveDiagG c lam s) := by
  rw [DiagonalHyperbolic.hasLocallyUniformDiagC1Bounds_iff]
  intro Tmax hTmax K hK hKU
  have hU : IsOpen (waveStateDomain δ_c) := isOpen_waveStateDomain δ_c
  have hlam_cd : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ waveDiagLam c s 0 0 z i)
      (waveStateDomain δ_c) := fun i w hw ↦
    (contDiffAt_waveDiagLam_state hc₀ hc_b hw i).contDiffWithinAt
  have hg_cd : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ waveDiagG c lam s 0 0 z i)
      (waveStateDomain δ_c) := fun i w hw ↦
    (contDiffAt_waveDiagG_state hc₀ hc_b hw i).contDiffWithinAt
  have hlam_cont_w : ∀ i : Fin 3,
      ContinuousOn (fun z : Fin 3 → ℝ ↦ waveDiagLam c s 0 0 z i) (waveStateDomain δ_c) :=
    fun i ↦ (hlam_cd i).continuousOn
  have hg_cont_w : ∀ i : Fin 3,
      ContinuousOn (fun z : Fin 3 → ℝ ↦ waveDiagG c lam s 0 0 z i) (waveStateDomain δ_c) :=
    fun i ↦ (hg_cd i).continuousOn
  have hlam_fderiv_cont : ∀ i : Fin 3,
      ContinuousOn (fun z : Fin 3 → ℝ ↦ fderiv ℝ (fun u ↦ waveDiagLam c s 0 0 u i) z)
        (waveStateDomain δ_c) :=
    fun i ↦ (hlam_cd i).continuousOn_fderiv_of_isOpen hU le_rfl
  have hg_fderiv_cont : ∀ i : Fin 3,
      ContinuousOn (fun z : Fin 3 → ℝ ↦ fderiv ℝ (fun u ↦ waveDiagG c lam s 0 0 u i) z)
        (waveStateDomain δ_c) :=
    fun i ↦ (hg_cd i).continuousOn_fderiv_of_isOpen hU le_rfl
  have hbdd_set (F : (Fin 3 → ℝ) → Fin 3 → ℝ)
      (hF : ∀ i, ContinuousOn (fun z ↦ F z i) (waveStateDomain δ_c)) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ K, ∀ i : Fin 3, |F w i| ≤ M := by
    have hcont_i : ∀ i : Fin 3, ContinuousOn (fun w ↦ |F w i|) K :=
      fun i ↦ ((hF i).mono hKU).abs
    have hEx : ∀ i : Fin 3, ∃ M_i : ℝ, ∀ w ∈ K, |F w i| ≤ M_i := by
      intro i
      obtain ⟨M_i, hM_i⟩ := (hK.image_of_continuousOn (hcont_i i)).isBounded.subset_closedBall 0
      refine ⟨M_i, fun w hw ↦ ?_⟩
      have hm := hM_i (mem_image_of_mem _ hw)
      rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hm
    choose M_i hM_i using hEx
    refine ⟨max 0 (max (M_i 0) (max (M_i 1) (M_i 2))), le_max_left _ _, fun w hw i ↦ ?_⟩
    fin_cases i
    · exact (hM_i 0 w hw).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact (hM_i 1 w hw).trans
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact (hM_i 2 w hw).trans
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hbdd_op (F : Fin 3 → (Fin 3 → ℝ) → ((Fin 3 → ℝ) →L[ℝ] ℝ))
      (hF : ∀ i, ContinuousOn (F i) (waveStateDomain δ_c)) :
      ∃ L : ℝ, 0 ≤ L ∧ ∀ w ∈ K, ∀ i : Fin 3, ‖F i w‖ ≤ L := by
    have hEx : ∀ i : Fin 3, ∃ L_i : ℝ, ∀ w ∈ K, ‖F i w‖ ≤ L_i := by
      intro i
      obtain ⟨L_i, hL_i⟩ :=
        (hK.image_of_continuousOn ((hF i).mono hKU).norm).isBounded.subset_closedBall 0
      refine ⟨L_i, fun w hw ↦ ?_⟩
      have hm := hL_i (mem_image_of_mem _ hw)
      rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm
    choose L_i hL_i using hEx
    refine ⟨max 0 (max (L_i 0) (max (L_i 1) (L_i 2))), le_max_left _ _, fun w hw i ↦ ?_⟩
    fin_cases i
    · exact (hL_i 0 w hw).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact (hL_i 1 w hw).trans
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact (hL_i 2 w hw).trans
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  obtain ⟨Mlam, hMlam, hMlam_b⟩ := hbdd_set (waveDiagLam c s 0 0) hlam_cont_w
  obtain ⟨Mg, hMg, hMg_b⟩ := hbdd_set (waveDiagG c lam s 0 0) hg_cont_w
  obtain ⟨Llam_w, hLlam_w, hLlam_wb⟩ :=
    hbdd_op (fun i z ↦ fderiv ℝ (fun u ↦ waveDiagLam c s 0 0 u i) z) hlam_fderiv_cont
  obtain ⟨Lg_w, hLg_w, hLg_wb⟩ :=
    hbdd_op (fun i z ↦ fderiv ℝ (fun u ↦ waveDiagG c lam s 0 0 u i) z) hg_fderiv_cont
  refine ⟨Mlam, 0, Llam_w, Mg, 0, Lg_w, ?_⟩
  rw [DiagonalHyperbolic.hasUniformDiagC1Bounds_iff]
  refine ⟨⟨hTmax, hMlam, le_rfl, hLlam_w, hMg, le_rfl, hLg_w⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_pi.mpr fun i ↦
      (hlam_cont_w i).comp (continuousOn_id.snd).snd fun p hp ↦ hp.2.2
  · exact continuousOn_pi.mpr fun i ↦
      (hg_cont_w i).comp (continuousOn_id.snd).snd fun p hp ↦ hp.2.2
  · intro t _ i
    exact ⟨(hlam_cd i).comp contDiffOn_snd fun p hp ↦ hp.2,
      (hg_cd i).comp contDiffOn_snd fun p hp ↦ hp.2⟩
  · intro i
    refine ⟨(continuousOn_const (c := (0 : ℝ))).congr fun p _ ↦ by simp [waveDiagLam, deriv_const'],
      (hlam_fderiv_cont i).comp (continuousOn_id.snd).snd fun p hp ↦ hp.2.2,
      (continuousOn_const (c := (0 : ℝ))).congr fun p _ ↦ by simp [waveDiagG, deriv_const'],
      (hg_fderiv_cont i).comp (continuousOn_id.snd).snd fun p hp ↦ hp.2.2⟩
  · intro t _ x w hw i
    refine ⟨hMlam_b w hw i, ?_, hLlam_wb w hw i, hMg_b w hw i, ?_, hLg_wb w hw i⟩
    · simp [waveDiagLam, deriv_const']
    · simp [waveDiagG, deriv_const']

end DiagonalSetup

/-! ### 2. Admissible initial data and finite-speed compact spatial support -/

section InitialDataAndCompactSupport

/-- Initial vector `(ε φ(x/ε), 0, -2 c(ε φ(x/ε)) φ'(x/ε))` corresponding to `HasScaledInitData`. -/
@[expose] def waveInitData (c φ : ℝ → ℝ) (ε x : ℝ) : Fin 3 → ℝ :=
  ![ε * φ (x / ε), 0, -2 * c (ε * φ (x / ε)) * deriv φ (x / ε)]

@[simp] lemma waveInitData_zero (c φ : ℝ → ℝ) (ε x : ℝ) :
    waveInitData c φ ε x 0 = ε * φ (x / ε) := rfl
@[simp] lemma waveInitData_one (c φ : ℝ → ℝ) (ε x : ℝ) :
    waveInitData c φ ε x 1 = 0 := rfl
@[simp] lemma waveInitData_two (c φ : ℝ → ℝ) (ε x : ℝ) :
    waveInitData c φ ε x 2 = -2 * c (ε * φ (x / ε)) * deriv φ (x / ε) := rfl

/-- Compact support of `φ` yields a radius `R_φ > 0` outside which `φ` and `φ'` vanish. -/
theorem exists_radius_eq_zero_of_hasCompactSupport {φ : ℝ → ℝ}
    (hφ_supp : HasCompactSupport φ) :
    ∃ R_φ : ℝ, 0 < R_φ ∧ ∀ y : ℝ, R_φ ≤ |y| → φ y = 0 ∧ deriv φ y = 0 := by
  obtain ⟨R₀, hR₀⟩ := hφ_supp.isCompact.isBounded.subset_closedBall 0
  let R_φ : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R_φ := by dsimp [R_φ]; positivity
  refine ⟨R_φ, hR_pos, fun y hy ↦ ?_⟩
  have hy_gt : R₀ < |y| := by
    have : R₀ + 1 ≤ R_φ := by dsimp [R_φ]; linarith [le_max_left R₀ 0]
    linarith
  have hvan_nhds : ∀ᶠ z in 𝓝 y, φ z = 0 := by
    refine Filter.Eventually.mono (isOpen_lt continuous_const continuous_abs |>.mem_nhds hy_gt)
      fun z hz ↦ ?_
    by_contra hnz
    have hmem : z ∈ Metric.closedBall (0 : ℝ) R₀ := hR₀ (subset_tsupport φ hnz)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    linarith
  exact ⟨hvan_nhds.self_of_nhds, (Filter.EventuallyEq.deriv_eq hvan_nhds).trans (by simp)⟩

/-- For `C^2` compactly supported `φ`, `ε > 0`, and `ε * M_φ < δ_c`, `waveInitData c φ ε` is
admissible on `waveStateDomain δ_c` and compactly supported. -/
theorem isAdmissibleDiagInit_waveInitData {c φ : ℝ → ℝ} {c₀ δ_c M_φ ε : ℝ}
    (_hc₀ : 0 < c₀) (hδ : 0 < δ_c)
    (hc_b : ∀ θ : ℝ, |θ| < 2 * δ_c → ContDiffAt ℝ 2 c θ ∧ (1 / 2) * c₀ ≤ c θ)
    (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_bound : ∀ y : ℝ, |φ y| ≤ M_φ) (hε : 0 < ε) (hε_small : ε * M_φ < δ_c) :
    DiagonalHyperbolic.IsAdmissibleDiagInit (waveStateDomain δ_c) (waveInitData c φ ε) ∧
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ x : ℝ, M₀ ≤ |x| → waveInitData c φ ε x = 0 := by
  obtain ⟨R_φ, hR_pos, hR⟩ := exists_radius_eq_zero_of_hasCompactSupport hφ_supp
  let M₀ : ℝ := ε * R_φ
  have hM₀_pos : 0 < M₀ := mul_pos hε hR_pos
  have hsupp_w : ∀ x : ℝ, M₀ ≤ |x| → waveInitData c φ ε x = 0 := by
    intro x hx
    have hdiv : R_φ ≤ |x / ε| := by
      rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]
      linarith
    obtain ⟨h1, h2⟩ := hR (x / ε) hdiv
    ext i
    fin_cases i <;> simp [waveInitData, h1, h2]
  have hu₀_in : ∀ x : ℝ, waveInitData c φ ε x ∈ waveStateDomain δ_c := by
    intro x
    change |ε * φ (x / ε)| < δ_c
    rw [abs_mul, abs_of_pos hε]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hφ_bound _) hε.le) hε_small
  have hcd_w : ContDiff ℝ 1 (waveInitData c φ ε) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_const.mul (hφ.of_le (by norm_num) |>.comp (contDiff_id.div_const ε))
    · exact contDiff_const
    · refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
      have hu_at : ContDiffAt ℝ 1 (fun y : ℝ ↦ ε * φ (y / ε)) x :=
        (contDiffAt_const.mul ((hφ.of_le (by norm_num)).contDiffAt.comp x
          (contDiffAt_id.div_const ε)))
      have hθ : |ε * φ (x / ε)| < 2 * δ_c := lt_trans (hu₀_in x) (by linarith)
      have hc_at : ContDiffAt ℝ 1 c (ε * φ (x / ε)) := (hc_b _ hθ).1.of_le (by norm_num)
      have hdφ_at : ContDiffAt ℝ 1 (fun y : ℝ ↦ deriv φ (y / ε)) x :=
        ((hφ.deriv' (n := 1)).contDiffAt.comp x (contDiffAt_id.div_const ε))
      exact (contDiffAt_const.mul (hc_at.comp x hu_at)).mul hdφ_at
  have hK₀_comp : IsCompact (waveInitData c φ ε '' Icc (-M₀) M₀) :=
    isCompact_Icc.image hcd_w.continuous
  have hK₀_mem : ∀ x : ℝ, waveInitData c φ ε x ∈ waveInitData c φ ε '' Icc (-M₀) M₀ := by
    intro x
    by_cases hx : |x| ≤ M₀
    · exact mem_image_of_mem _ (abs_le.mp hx)
    · push Not at hx
      refine ⟨M₀, ⟨by linarith, le_rfl⟩, ?_⟩
      rw [hsupp_w M₀ (by rw [abs_of_pos hM₀_pos]), hsupp_w x hx.le]
  have hK₀_sub : waveInitData c φ ε '' Icc (-M₀) M₀ ⊆ waveStateDomain δ_c := by
    rintro _ ⟨x, _, rfl⟩
    exact hu₀_in x
  have hdx_cont : ∀ i : Fin 3, Continuous (fun y : ℝ ↦ deriv (fun z ↦ waveInitData c φ ε z i) y) :=
    fun i ↦ ((contDiff_pi.mp hcd_w i).deriv' (n := 0)).continuous
  have hEx_B : ∀ i : Fin 3, ∃ B_i : ℝ,
      ∀ x : ℝ, |deriv (fun z ↦ waveInitData c φ ε z i) x| ≤ B_i := by
    intro i
    obtain ⟨B_i, hB_i⟩ :=
      (isCompact_Icc.image (hdx_cont i).abs).isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max B_i 0, fun x ↦ ?_⟩
    by_cases hx : |x| ≤ M₀ + 1
    · have hm := hB_i (mem_image_of_mem _ (abs_le.mp hx))
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hm
      exact hm.trans (le_max_left _ _)
    · push Not at hx
      have hvan : ∀ᶠ z in 𝓝 x, waveInitData c φ ε z i = 0 := by
        refine Filter.Eventually.mono
          ((isOpen_lt continuous_const continuous_abs).mem_nhds (by linarith : M₀ < |x|))
          fun z hz ↦ ?_
        rw [hsupp_w z hz.le]; rfl
      rw [Filter.EventuallyEq.deriv_eq hvan, deriv_const', abs_zero]
      exact le_max_right _ _
  choose B_i hB_i using hEx_B
  refine ⟨?_, M₀, hM₀_pos, hsupp_w⟩
  rw [DiagonalHyperbolic.isAdmissibleDiagInit_iff]
  refine ⟨hcd_w, ⟨_, hK₀_comp, hK₀_sub, hK₀_mem⟩,
    max (B_i 0) (max (B_i 1) (B_i 2)),
    le_trans (abs_nonneg _) (le_trans (hB_i 0 0) (le_max_left _ _)), fun x i ↦ ?_⟩
  fin_cases i
  · exact (hB_i 0 x).trans (le_max_left _ _)
  · exact (hB_i 1 x).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact (hB_i 2 x).trans (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Finite propagation speed: any compactly enclosed diagonal solution of the `(u, R, S)` system
with `c(w 0) ≤ 2 c₀` and `w₀(x) = 0` for `|x| ≥ M₀` vanishes for `|x| ≥ M₀ + 2 c₀ T'`. -/
theorem eq_zero_of_abs_ge_of_isCompactlyEnclosedDiagSolOn {c : ℝ → ℝ}
    {c₀ δ_c lam T' M₀ : ℝ} {w₀ : ℝ → (Fin 3 → ℝ)} {w : ℝ → ℝ → (Fin 3 → ℝ)}
    (hc₀ : 0 < c₀) (hδ : 0 < δ_c)
    (hc_b : ∀ θ : ℝ, |θ| < 2 * δ_c → ContDiffAt ℝ 2 c θ ∧ (1 / 2) * c₀ ≤ c θ ∧ c θ ≤ 2 * c₀)
    (hT' : 0 ≤ T')
    (hw : DiagonalHyperbolic.IsCompactlyEnclosedDiagSolOn
      (waveStateDomain δ_c) (waveDiagLam c 1) (waveDiagG c lam 1) w₀ 0 T' w)
    (hw₀_supp : ∀ x : ℝ, M₀ ≤ |x| → w₀ x = 0) :
    ∀ t ∈ Icc 0 T', ∀ x : ℝ, M₀ + 2 * c₀ * T' ≤ |x| → w t x = 0 := by
  have hloc := hasLocallyUniformDiagC1Bounds_waveDiag (c := c) (lam := lam) (s := 1) hc₀ hδ
    fun θ hθ ↦ ⟨(hc_b θ hθ).1, (hc_b θ hθ).2.1⟩
  obtain ⟨K₁_w, hK₁_comp, hK₁_sub, hK₁_mem⟩ := hw.exists_compact
  obtain ⟨B_w, hB_w, hB_wb⟩ := hw.isBoundedC1Slab.exists_bound
  have h0_in_U : (0 : Fin 3 → ℝ) ∈ waveStateDomain δ_c := by
    change |(0 : ℝ)| < δ_c; simpa using hδ
  have hK₀ : ∃ δ_K : ℝ, 0 < δ_K ∧ δ_K < δ_c ∧ ∃ M_RS : ℝ, 0 ≤ M_RS ∧
      (∀ t ∈ Icc 0 T', ∀ x : ℝ, |w t x 0| ≤ δ_K ∧ |w t x 1| ≤ M_RS ∧ |w t x 2| ≤ M_RS) := by
    have hcont0 : ContinuousOn (fun z : Fin 3 → ℝ ↦ |z 0|) K₁_w :=
      (continuous_abs.comp (continuous_apply 0)).continuousOn
    by_cases hK_ne : K₁_w.Nonempty
    · obtain ⟨w_max, hw_max_mem, hw_max⟩ := hK₁_comp.exists_isMaxOn hK_ne hcont0
      have hw_lt : |w_max 0| < δ_c := hK₁_sub hw_max_mem
      let δ_K : ℝ := max (|w_max 0|) (δ_c / 2)
      refine ⟨δ_K, lt_of_lt_of_le (half_pos hδ) (le_max_right _ _),
        max_lt hw_lt (half_lt_self hδ), B_w, hB_w, fun t ht x ↦ ?_⟩
      refine ⟨(hw_max (hK₁_mem t ht x)).trans (le_max_left _ _),
        (hB_wb t ht x 1).1, (hB_wb t ht x 2).1⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
      have : (w 0 0) ∈ K₁_w := hK₁_mem 0 ⟨le_rfl, hT'⟩ 0
      simp [hK_ne] at this
  obtain ⟨δ_K, hδK_pos, hδK_lt, M_RS, hMRS_nn, hw_box⟩ := hK₀
  let C_box : Set (Fin 3 → ℝ) := {z | |z 0| ≤ δ_K ∧ |z 1| ≤ M_RS ∧ |z 2| ≤ M_RS}
  have hC_conv : Convex ℝ C_box := by
    intro x hx y hy a b ha hb hab
    have hstep : ∀ {u v B : ℝ}, |u| ≤ B → |v| ≤ B → |a * u + b * v| ≤ B := fun {u v B} hu hv ↦
      calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
        _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * B + b * B := add_le_add (mul_le_mul_of_nonneg_left hu ha)
            (mul_le_mul_of_nonneg_left hv hb)
        _ = B := by rw [← add_mul, hab, one_mul]
    exact ⟨hstep hx.1 hy.1, hstep hx.2.1 hy.2.1, hstep hx.2.2 hy.2.2⟩
  have hC_comp : IsCompact C_box := by
    have hsub : C_box ⊆ Set.pi univ (fun i : Fin 3 ↦
        if i = 0 then Icc (-δ_K) δ_K else Icc (-M_RS) M_RS) := by
      intro z hz i _
      fin_cases i
      · exact abs_le.mp hz.1
      · exact abs_le.mp hz.2.1
      · exact abs_le.mp hz.2.2
    have hcl : IsClosed C_box := by
      have h0 : IsClosed {z : Fin 3 → ℝ | |z 0| ≤ δ_K} :=
        isClosed_le (continuous_abs.comp (continuous_apply 0)) continuous_const
      have h1 : IsClosed {z : Fin 3 → ℝ | |z 1| ≤ M_RS} :=
        isClosed_le (continuous_abs.comp (continuous_apply 1)) continuous_const
      have h2 : IsClosed {z : Fin 3 → ℝ | |z 2| ≤ M_RS} :=
        isClosed_le (continuous_abs.comp (continuous_apply 2)) continuous_const
      exact h0.inter (h1.inter h2)
    exact (isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc).of_isClosed_subset
      hcl hsub
  have hC_sub_U : C_box ⊆ waveStateDomain δ_c := fun z hz ↦ hz.1.trans_lt hδK_lt
  have h0_mem_C : (0 : Fin 3 → ℝ) ∈ C_box := ⟨by simpa using hδK_pos.le, by simpa using hMRS_nn,
    by simpa using hMRS_nn⟩
  have hw_mem_C : ∀ t ∈ Icc 0 T', ∀ x : ℝ, w t x ∈ C_box := fun t ht x ↦ hw_box t ht x
  rw [DiagonalHyperbolic.hasLocallyUniformDiagC1Bounds_iff] at hloc
  obtain ⟨Mlam, Llam_x, Llam_w, Mg, Lg_x, Lg_w, hbC⟩ := hloc T' hT' C_box hC_comp hC_sub_U
  have hU : IsOpen (waveStateDomain δ_c) := isOpen_waveStateDomain δ_c
  have hbC' := DiagonalHyperbolic.hasUniformDiagC1Bounds_iff.mp hbC
  have hsol_zero : DiagonalHyperbolic.IsClassicalDiagSolOn
      (waveStateDomain δ_c) (waveDiagLam c 1) (waveDiagG c lam 1) 0 0 T' (fun _ _ ↦ 0) := by
    rw [DiagonalHyperbolic.isClassicalDiagSolOn_iff]
    refine ⟨hT', contDiffOn_const, fun _ _ _ ↦ h0_in_U, fun _ ↦ rfl, fun t _ x i ↦
      ⟨0, 0, hasDerivWithinAt_const _ _ _, hasDerivAt_const _ _, ?_⟩⟩
    fin_cases i <;> simp
  let Ω : ℝ → Set ℝ := fun t ↦ {x : ℝ | M₀ + 2 * c₀ * t ≤ |x|}
  have hlam_bound : ∀ s ∈ Icc 0 T', ∀ y : ℝ, ∀ i : Fin 3,
      |waveDiagLam c 1 s y (w s y) i| ≤ 2 * c₀ := by
    intro s hs y i
    have hθ : |w s y 0| < 2 * δ_c := lt_trans (hK₁_sub (hK₁_mem s hs y)) (by linarith)
    have hcb := hc_b (w s y 0) hθ
    fin_cases i
    · dsimp only; simp [waveDiagLam]; linarith
    · simpa [waveDiagLam, abs_neg, abs_of_pos (by linarith [hcb.2.1] : 0 < c (w s y 0))] using
        hcb.2.2
    · simpa [waveDiagLam, abs_of_pos (by linarith [hcb.2.1] : 0 < c (w s y 0))] using hcb.2.2
  have hlam_lip₁ : ∀ i : Fin 3, ∀ s ∈ Icc 0 T', ∀ y₁ y₂ : ℝ,
      |waveDiagLam c 1 s y₁ (w s y₁) i - waveDiagLam c 1 s y₂ (w s y₂) i| ≤
        (Llam_x + Llam_w * B_w) * |y₁ - y₂| := by
    intro i s hs y₁ y₂
    have hL : |waveDiagLam c 1 s y₁ (w s y₁) i - waveDiagLam c 1 s y₂ (w s y₂) i| ≤
        Llam_w * ‖w s y₁ - w s y₂‖ := by
      change |waveDiagLam c 1 s 0 (w s y₁) i - waveDiagLam c 1 s 0 (w s y₂) i| ≤
        Llam_w * ‖w s y₁ - w s y₂‖
      exact hbC.abs_lam_sub_le_state hU hC_sub_U hC_conv Subset.rfl
        hs 0 (hw_mem_C s hs y₁) (hw_mem_C s hs y₂) i
    have hw_lip : ‖w s y₁ - w s y₂‖ ≤ B_w * |y₁ - y₂| := by
      have hdiff : ∀ y : ℝ, HasDerivAt (fun z ↦ w s z) (fun j ↦ deriv (fun z ↦ w s z j) y) y := by
        intro y; rw [hasDerivAt_pi]; intro j
        exact (hw.isClassicalDiagSolOn.hasDerivAt_space hs y j)
      have hnorm : ∀ y : ℝ, ‖fun j : Fin 3 ↦ deriv (fun z ↦ w s z j) y‖ ≤ B_w := by
        intro y; rw [pi_norm_le_iff_of_nonneg hB_w]; intro j
        simpa [Real.norm_eq_abs] using (hB_wb s hs y j).2.2
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun z ↦ w s z) (f' := fun y j ↦ deriv (fun z ↦ w s z j) y)
        (fun y _ ↦ (hdiff y).hasDerivWithinAt) (fun y _ ↦ hnorm y)
        convex_univ (mem_univ y₂) (mem_univ y₁)
      simpa [Real.norm_eq_abs] using hmv
    calc |waveDiagLam c 1 s y₁ (w s y₁) i - waveDiagLam c 1 s y₂ (w s y₂) i|
        ≤ Llam_w * ‖w s y₁ - w s y₂‖ := hL
      _ ≤ Llam_w * (B_w * |y₁ - y₂|) := mul_le_mul_of_nonneg_left hw_lip hbC'.1.2.2.2.1
      _ ≤ (Llam_x + Llam_w * B_w) * |y₁ - y₂| := by
          have := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hbC'.1.2.2.1 :
            Llam_w * B_w ≤ Llam_x + Llam_w * B_w) (abs_nonneg (y₁ - y₂))
          linarith
  have heq := DiagonalHyperbolic.eq_on_backwardTrapped (Ω := Ω) (Mx := 0)
    hw.isClassicalDiagSolOn hsol_zero
    (fun i ↦ (continuous_apply i).continuousOn.comp hbC'.2.1 (mapsTo_univ _ _))
    (fun i ↦ (continuous_apply i).continuousOn.comp hbC'.2.2.1 (mapsTo_univ _ _))
    hlam_lip₁
    ⟨B_w, hB_w, fun t ht x _ ↦ by
      rw [sub_zero, pi_norm_le_iff_of_nonneg hB_w]
      intro j; simpa [Real.norm_eq_abs] using (hB_wb t ht x j).1⟩
    (fun t ht x hx σ hσ i ↦ by
      have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.2, w p.1 p.2))
          (DiagonalHyperbolic.spaceTimeSlab 0 T') :=
        continuousOn_fst.prodMk
          (continuousOn_snd.prodMk hw.isClassicalDiagSolOn.contDiffOn.continuousOn)
      have hlam_cont_i : ContinuousOn (uncurry fun s y ↦ waveDiagLam c 1 s y (w s y) i)
          (DiagonalHyperbolic.spaceTimeSlab 0 T') :=
        ((continuous_apply i).continuousOn.comp hbC'.2.1 (mapsTo_univ _ _)).comp hmap
          fun p hp ↦ ⟨DiagonalHyperbolic.mem_spaceTimeSlab.mp hp, mem_univ _,
            hK₁_sub (hK₁_mem p.1 (DiagonalHyperbolic.mem_spaceTimeSlab.mp hp) p.2)⟩
      have hsub := DiagonalHyperbolic.abs_diagCharFlow_sub_le
        (lam := waveDiagLam c 1) (u := w) (i := i) ht ⟨hσ.1, hσ.2.trans ht.2⟩
        hlam_cont_i (fun s hs y₁ y₂ ↦ hlam_lip₁ i s hs y₁ y₂)
        (fun s hs y ↦ hlam_bound s hs y i) x
      have hσt : |σ - t| = t - σ := by rw [abs_of_nonpos (sub_nonpos.mpr hσ.2)]; ring
      rw [hσt] at hsub
      change M₀ + 2 * c₀ * σ ≤
        |DiagonalHyperbolic.diagCharFlow (waveDiagLam c 1) w i 0 T' t x σ|
      have hrev : |x| - |DiagonalHyperbolic.diagCharFlow (waveDiagLam c 1) w i 0 T' t x σ - x| ≤
          |DiagonalHyperbolic.diagCharFlow (waveDiagLam c 1) w i 0 T' t x σ| := by
        linarith [abs_sub_abs_le_abs_sub x
          (DiagonalHyperbolic.diagCharFlow (waveDiagLam c 1) w i 0 T' t x σ),
          abs_sub_comm (DiagonalHyperbolic.diagCharFlow (waveDiagLam c 1) w i 0 T' t x σ) x]
      have hx_mem : M₀ + 2 * c₀ * t ≤ |x| := hx
      linarith)
    (fun t ht x _ i ↦ hbC.abs_lam_sub_le_state hU hC_sub_U hC_conv Subset.rfl ht x
      (hw_mem_C t ht x) h0_mem_C i)
    (fun t ht x _ i ↦ hbC.abs_g_sub_le_state hU hC_sub_U hC_conv Subset.rfl ht x
      (hw_mem_C t ht x) h0_mem_C i)
    (fun _ _ _ _ _ ↦ by rw [deriv_const']; simp)
    (fun x hx ↦ by simpa [Ω] using hw₀_supp x (by simpa [Ω] using hx))
  intro t ht x hx
  exact heq t ht x (by change M₀ + 2 * c₀ * t ≤ |x|; nlinarith [ht.2])

end InitialDataAndCompactSupport

/-! ### 3. Riemann compatibility and $C^2$ wave equation equivalence -/

section RiemannCompatibility

private lemma contDiffOn_swap_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → ℝ → E} {t₀ t₁ : ℝ}
    (hF : ContDiffOn ℝ 1 (uncurry F) (DiagonalHyperbolic.spaceTimeSlab t₀ t₁)) :
    ContDiffOn ℝ 1 (uncurry fun y τ ↦ F τ y) (univ ×ˢ Icc t₀ t₁) := by
  refine (hF.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
    (fun (p : ℝ × ℝ) (hp : p ∈ univ ×ˢ Icc t₀ t₁) ↦
      DiagonalHyperbolic.mem_spaceTimeSlab.mpr hp.2)).congr fun _ _ ↦ rfl

/-- Along any classical `C^1` solution of the `(u, R, S)` diagonal system (`s ∈ ℝ`) starting from
`waveInitData`, the compatibility identity `2 c(u) ∂_x u = R - S` is preserved identically on
`[0, T'] × ℝ`. -/
theorem riemann_compat_of_isCompactlyEnclosedDiagSolOn {c φ : ℝ → ℝ}
    {c₀ δ_c lam s T' ε : ℝ} {w : ℝ → ℝ → (Fin 3 → ℝ)}
    (hc₀ : 0 < c₀) (hδ : 0 < δ_c) (hT' : 0 < T')
    (hc_b : ∀ θ : ℝ, |θ| < 2 * δ_c → ContDiffAt ℝ 2 c θ ∧ (1 / 2) * c₀ ≤ c θ)
    (hφ : ContDiff ℝ 2 φ) (hε : 0 < ε)
    (hw : DiagonalHyperbolic.IsCompactlyEnclosedDiagSolOn
      (waveStateDomain δ_c) (waveDiagLam c s) (waveDiagG c lam s)
      (waveInitData c φ ε) 0 T' w) :
    ∀ t ∈ Icc 0 T', ∀ x : ℝ,
      2 * c (w t x 0) * deriv (fun y ↦ w t y 0) x = w t x 1 - w t x 2 := by
  have hsol := hw.isClassicalDiagSolOn
  let u : ℝ → ℝ → ℝ := fun t x ↦ w t x 0
  let R : ℝ → ℝ → ℝ := fun t x ↦ w t x 1
  let S : ℝ → ℝ → ℝ := fun t x ↦ w t x 2
  let F : ℝ → ℝ → ℝ := fun t x ↦ s * ((R t x + S t x) / 2)
  have hw_cd : ContDiffOn ℝ 1 (uncurry w) (DiagonalHyperbolic.spaceTimeSlab 0 T') := hsol.contDiffOn
  have hR_cd : ContDiffOn ℝ 1 (uncurry R) (DiagonalHyperbolic.spaceTimeSlab 0 T') :=
    ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn hw_cd).congr
      fun _ _ ↦ rfl
  have hS_cd : ContDiffOn ℝ 1 (uncurry S) (DiagonalHyperbolic.spaceTimeSlab 0 T') :=
    ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn hw_cd).congr
      fun _ _ ↦ rfl
  have hF_cd : ContDiffOn ℝ 1 (uncurry F) (DiagonalHyperbolic.spaceTimeSlab 0 T') :=
    ((contDiffOn_const).mul ((hR_cd.add hS_cd).div_const 2)).congr fun _ _ ↦ rfl
  have hF_cont : ContinuousOn (uncurry F) (DiagonalHyperbolic.spaceTimeSlab 0 T') :=
    hF_cd.continuousOn
  have hu_int_eq : ∀ t ∈ Icc 0 T', ∀ y : ℝ,
      u t y - u 0 y = ∫ τ in (0 : ℝ)..t, F τ y := by
    intro t ht y
    have hu_cd : ContDiffOn ℝ 1 (uncurry u) (DiagonalHyperbolic.spaceTimeSlab 0 T') :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn hw_cd).congr
        fun _ _ ↦ rfl
    have hcont_u : ContinuousOn (fun τ ↦ u τ y) (Icc 0 t) :=
      hu_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun τ hτ ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr ⟨hτ.1, hτ.2.trans ht.2⟩
    have hderiv_u : ∀ τ ∈ Ioo 0 t,
        HasDerivWithinAt (fun σ ↦ u σ y) (F τ y) (Ioi τ) τ := by
      intro τ hτ
      have hτ_mem : τ ∈ Icc 0 T' := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
      have hpde := hsol.pde_of_lt hT' hτ_mem y 0
      simp only [waveDiagLam_zero, zero_mul, add_zero, waveDiagG_zero] at hpde
      have hd := (hsol.hasDerivWithinAt_time hT' hτ_mem y 0).mono_of_mem_nhdsWithin (s := Ioi τ) ?_
      · rw [hpde] at hd; exact hd
      · exact mem_nhdsWithin.mpr ⟨Iio T', isOpen_Iio, hτ.2.trans_le ht.2,
          fun σ ⟨h1, h2⟩ ↦ ⟨hτ.1.le.trans h2.le, h1.le⟩⟩
    have hint_F : IntervalIntegrable (fun τ ↦ F τ y) volume 0 t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.1
        (hF_cont.comp (continuousOn_id.prodMk continuousOn_const) (s := Icc 0 t)
          fun τ hτ ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr ⟨hτ.1, hτ.2.trans ht.2⟩)
    exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont_u hderiv_u
      hint_F).symm
  have hdx_cont_slab : ∀ {G : ℝ → ℝ → ℝ},
      ContDiffOn ℝ 1 (uncurry G) (DiagonalHyperbolic.spaceTimeSlab 0 T') →
      ∀ x : ℝ, ContinuousOn (fun τ ↦ deriv (fun z ↦ G τ z) x) (Icc 0 T') := by
    intro G hG x
    have hud : UniqueDiffOn ℝ (DiagonalHyperbolic.spaceTimeSlab 0 T') := by
      rw [DiagonalHyperbolic.spaceTimeSlab_def]; exact (uniqueDiffOn_Icc hT').prod uniqueDiffOn_univ
    have hfd_cont := hG.continuousOn_fderivWithin hud le_rfl
    have hline_cont : ContinuousOn
        (fun τ ↦ fderivWithin ℝ (uncurry G) (DiagonalHyperbolic.spaceTimeSlab 0 T') (τ, x) (0, 1))
        (Icc 0 T') :=
      (ContinuousLinearMap.apply ℝ ℝ (0, 1) |>.continuous.comp_continuousOn hfd_cont).comp
        (continuousOn_id.prodMk continuousOn_const)
        fun τ hτ ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hτ
    refine hline_cont.congr fun τ hτ ↦ ?_
    have hfd : HasFDerivWithinAt (uncurry G)
        (fderivWithin ℝ (uncurry G) (DiagonalHyperbolic.spaceTimeSlab 0 T') (τ, x))
        (DiagonalHyperbolic.spaceTimeSlab 0 T') (τ, x) :=
      (hG (τ, x) (DiagonalHyperbolic.mem_spaceTimeSlab.mpr hτ)).differentiableWithinAt
        (by norm_num) |>.hasFDerivWithinAt
    exact (hfd.comp_hasDerivAt x ((hasDerivAt_const x τ).prodMk (hasDerivAt_id x))
      (Filter.Eventually.of_forall fun _ ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hτ)).deriv
  have hdxF_cont : ∀ x : ℝ, ContinuousOn (fun τ ↦ deriv (fun z ↦ F τ z) x) (Icc 0 T') :=
    fun x ↦ hdx_cont_slab hF_cd x
  have hdx_int_eq : ∀ t ∈ Icc 0 T', ∀ x : ℝ,
      deriv (fun y ↦ u t y) x =
        deriv (fun y ↦ u 0 y) x + ∫ τ in (0 : ℝ)..t, deriv (fun z ↦ F τ z) x := by
    intro t ht x
    have hu0_diff : HasDerivAt (fun y ↦ u 0 y) (deriv (fun y ↦ u 0 y) x) x :=
      (hsol.hasDerivAt_space (left_mem_Icc.mpr hT'.le) x 0)
    have hF_swap : ContDiffOn ℝ 1 (uncurry fun y τ ↦ F τ y) (univ ×ˢ [[0, t]]) := by
      rw [uIcc_of_le ht.1]
      exact (contDiffOn_swap_comp hF_cd).mono (prod_mono_right (Icc_subset_Icc_right ht.2))
    have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (x₀ := x) univ_mem hF_swap
    have hfd_cont_x : ContinuousOn (fun τ ↦ fderiv ℝ (fun y ↦ F τ y) x) (Icc 0 t) := by
      have hc : ContinuousOn (fun τ ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (deriv (fun z ↦ F τ z) x))
          (Icc 0 t) :=
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn
          ((hdxF_cont x).mono (Icc_subset_Icc_right ht.2)))
      exact hc.congr fun τ _ ↦ by ext; simp
    have hint_fd : IntervalIntegrable (fun τ ↦ fderiv ℝ (fun y ↦ F τ y) x) volume 0 t :=
      hfd_cont_x.intervalIntegrable_of_Icc ht.1
    have hd_int : HasDerivAt (fun y ↦ ∫ τ in (0 : ℝ)..t, F τ y)
        (∫ τ in (0 : ℝ)..t, deriv (fun z ↦ F τ z) x) x := by
      refine hfd.hasDerivAt.congr_deriv ?_
      change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
        (∫ τ in (0 : ℝ)..t, fderiv ℝ (fun y ↦ F τ y) x) = _
      rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hint_fd]
      exact intervalIntegral.integral_congr fun τ _ ↦ by simp
    have hsum : HasDerivAt (fun y ↦ u 0 y + ∫ τ in (0 : ℝ)..t, F τ y)
        (deriv (fun y ↦ u 0 y) x + ∫ τ in (0 : ℝ)..t, deriv (fun z ↦ F τ z) x) x :=
      hu0_diff.add hd_int
    have hcongr : (fun y ↦ u 0 y + ∫ τ in (0 : ℝ)..t, F τ y) = fun y ↦ u t y := by
      ext y; linarith [hu_int_eq t ht y]
    rw [hcongr] at hsum; exact hsum.deriv
  have hdxF_eq : ∀ τ ∈ Icc 0 T', ∀ x : ℝ,
      deriv (fun z ↦ F τ z) x =
        s * ((deriv (fun z ↦ R τ z) x + deriv (fun z ↦ S τ z) x) / 2) := fun τ hτ x ↦
    ((((hsol.hasDerivAt_space hτ x 1).add
      (hsol.hasDerivAt_space hτ x 2)).div_const 2).const_mul s).deriv
  intro t ht x
  let α : ℝ → ℝ := fun τ ↦ s * (deriv c (u τ x) / (2 * c (u τ x))) * (R τ x + S τ x)
  let E : ℝ → ℝ := fun τ ↦ 2 * c (u τ x) * deriv (fun y ↦ u τ y) x - (R τ x - S τ x)
  have hu_cd : ContDiffOn ℝ 1 (uncurry u) (DiagonalHyperbolic.spaceTimeSlab 0 T') :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn hw_cd).congr
      fun _ _ ↦ rfl
  have hu_cont : ContinuousOn (fun τ ↦ u τ x) (Icc 0 T') :=
    hu_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦
      DiagonalHyperbolic.mem_spaceTimeSlab.mpr hτ
  have hR_cont : ContinuousOn (fun τ ↦ R τ x) (Icc 0 T') :=
    hR_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦
      DiagonalHyperbolic.mem_spaceTimeSlab.mpr hτ
  have hS_cont : ContinuousOn (fun τ ↦ S τ x) (Icc 0 T') :=
    hS_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦
      DiagonalHyperbolic.mem_spaceTimeSlab.mpr hτ
  have hα_cont : ContinuousOn α (Icc 0 T') := by
    intro τ hτ
    have hdom_u : |u τ x| < δ_c := hsol.mem_domain hτ x
    have hθ : |u τ x| < 2 * δ_c := lt_trans hdom_u (by linarith)
    have hc_at : ContDiffAt ℝ 2 c (u τ x) := (hc_b (u τ x) hθ).1
    have hc_ne : 2 * c (u τ x) ≠ 0 := by linarith [(hc_b (u τ x) hθ).2]
    have hc_cwa : ContinuousWithinAt (fun σ ↦ c (u σ x)) (Icc 0 T') τ :=
      hc_at.continuousAt.tendsto.comp (hu_cont τ hτ)
    have hc'_cwa : ContinuousWithinAt (fun σ ↦ deriv c (u σ x)) (Icc 0 T') τ :=
      ((hc_at.derivWithin (by norm_num) :
        ContDiffAt ℝ 1 (deriv c) (u τ x)).continuousAt.tendsto.comp (hu_cont τ hτ))
    exact ((continuousWithinAt_const.mul (hc'_cwa.div
      (continuousWithinAt_const.mul hc_cwa) hc_ne)).mul ((hR_cont τ hτ).add (hS_cont τ hτ)))
  have hE_deriv : ∀ τ ∈ Icc 0 T', HasDerivWithinAt E (α τ * E τ) (Icc 0 T') τ := by
    intro τ hτ
    have hdom_u : |u τ x| < δ_c := hsol.mem_domain hτ x
    have hθ : |u τ x| < 2 * δ_c := lt_trans hdom_u (by linarith)
    have hc_at : ContDiffAt ℝ 2 c (u τ x) := (hc_b (u τ x) hθ).1
    have hc_pos : 0 < c (u τ x) := by linarith [(hc_b (u τ x) hθ).2]
    have hpde0 := hsol.pde_of_lt hT' hτ x 0
    simp only [waveDiagLam_zero, zero_mul, add_zero, waveDiagG_zero] at hpde0
    have hdu : HasDerivWithinAt (fun σ ↦ u σ x) (s * ((R τ x + S τ x) / 2)) (Icc 0 T') τ := by
      have hd0 := hsol.hasDerivWithinAt_time hT' hτ x 0
      rwa [hpde0] at hd0
    have hdc : HasDerivWithinAt (fun σ ↦ c (u σ x))
        (deriv c (u τ x) * (s * ((R τ x + S τ x) / 2))) (Icc 0 T') τ :=
      ((hc_at.of_le (by norm_num) : ContDiffAt ℝ 1 c (u τ x)).differentiableAt
        one_ne_zero).hasDerivAt.comp_hasDerivWithinAt τ hdu
    have hddx : HasDerivWithinAt (fun σ ↦ deriv (fun y ↦ u σ y) x)
        (deriv (fun z ↦ F τ z) x) (Icc 0 T') τ := by
      have hint : IntervalIntegrable (fun σ ↦ deriv (fun z ↦ F σ z) x) volume 0 T' :=
        (hdxF_cont x).intervalIntegrable_of_Icc hT'.le
      have := Fact.mk hτ
      have hind := intervalIntegral.integral_hasDerivWithinAt_right (a := (0 : ℝ)) (b := τ)
        (s := Icc 0 T') (hint.mono_set (by
          rw [uIcc_of_le hτ.1, uIcc_of_le hT'.le]; exact Icc_subset_Icc_right hτ.2))
        ((hdxF_cont x).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ)
        ((hdxF_cont x) τ hτ)
      have hconst := hind.const_add (deriv (fun y ↦ u 0 y) x)
      refine hconst.congr (fun σ hσ ↦ hdx_int_eq σ hσ x) (hdx_int_eq τ hτ x)
    have hpde1 := hsol.pde_of_lt hT' hτ x 1
    simp only [waveDiagLam_one, waveDiagG_one] at hpde1
    have hdR : HasDerivWithinAt (fun σ ↦ R σ x)
        (s * c (u τ x) * deriv (fun y ↦ R τ y) x + s * (deriv c (u τ x) / (4 * c (u τ x))) *
          (lam * (R τ x) ^ 2 + 2 * (1 - lam) * R τ x * S τ x - (2 - lam) * (S τ x) ^ 2))
        (Icc 0 T') τ := by
      refine (hsol.hasDerivWithinAt_time hT' hτ x 1).congr_deriv ?_; linarith [hpde1]
    have hpde2 := hsol.pde_of_lt hT' hτ x 2
    simp only [waveDiagLam_two, waveDiagG_two] at hpde2
    have hdS : HasDerivWithinAt (fun σ ↦ S σ x)
        (-(s * c (u τ x)) * deriv (fun y ↦ S τ y) x + s * (deriv c (u τ x) / (4 * c (u τ x))) *
          (lam * (S τ x) ^ 2 + 2 * (1 - lam) * R τ x * S τ x - (2 - lam) * (R τ x) ^ 2))
        (Icc 0 T') τ := by
      refine (hsol.hasDerivWithinAt_time hT' hτ x 2).congr_deriv ?_; linarith [hpde2]
    have hcomb := ((hdc.const_mul 2).mul hddx).sub (hdR.sub hdS)
    refine hcomb.congr_deriv ?_
    rw [hdxF_eq τ hτ x]; dsimp [α, E]; field_simp [hc_pos.ne']; ring
  let Φ : ℝ → ℝ := fun τ ↦ Real.exp (-∫ r in (0 : ℝ)..τ, α r)
  have hΦ_deriv : ∀ τ ∈ Icc 0 T', HasDerivWithinAt Φ (-α τ * Φ τ) (Icc 0 T') τ := by
    intro τ hτ
    have hint : IntervalIntegrable α volume 0 T' := hα_cont.intervalIntegrable_of_Icc hT'.le
    have := Fact.mk hτ
    have hind := intervalIntegral.integral_hasDerivWithinAt_right (a := (0 : ℝ)) (b := τ)
      (s := Icc 0 T')
      (hint.mono_set (by rw [uIcc_of_le hτ.1, uIcc_of_le hT'.le]; exact Icc_subset_Icc_right hτ.2))
      (hα_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ) (hα_cont τ hτ)
    refine (hind.neg.exp).congr_deriv ?_; dsimp [Φ]; ring
  have hprod_deriv : ∀ τ ∈ Icc 0 T', HasDerivWithinAt (fun σ ↦ Φ σ * E σ) 0 (Icc 0 T') τ := by
    intro τ hτ
    refine ((hΦ_deriv τ hτ).mul (hE_deriv τ hτ)).congr_deriv ?_; ring
  have hE0 : E 0 = 0 := by
    dsimp [E]
    have h_init_0 : (fun y ↦ u 0 y) = fun y ↦ ε * φ (y / ε) := by
      ext y; exact congrArg (fun f ↦ f 0) (hsol.init y)
    have hd_u0 : deriv (fun y ↦ u 0 y) x = deriv φ (x / ε) := by
      rw [h_init_0]
      have hlin : HasDerivAt (fun y : ℝ ↦ y / ε) (1 / ε) x := (hasDerivAt_id x).div_const ε
      have hcomp := (hφ.differentiable (by norm_num) (x / ε)).hasDerivAt.comp x hlin
      have hmul : HasDerivAt (fun y : ℝ ↦ ε * φ (y / ε)) (ε * (deriv φ (x / ε) * (1 / ε))) x := by
        simpa [Function.comp] using hcomp.const_mul ε
      rw [hmul.deriv]; field_simp [hε.ne']
    have hR0 : R 0 x = 0 := by simp [R, hsol.init x]
    have hS0 : S 0 x = -2 * c (ε * φ (x / ε)) * deriv φ (x / ε) := by simp [S, hsol.init x]
    have hu0_val : u 0 x = ε * φ (x / ε) := by simp [u, hsol.init x]
    rw [hd_u0, hR0, hS0, hu0_val]; ring
  have hprod_cont : ContinuousOn (fun σ ↦ Φ σ * E σ) (Icc 0 t) :=
    (ContinuousOn.mul
      (fun τ hτ ↦ (hΦ_deriv τ ⟨hτ.1, hτ.2.trans ht.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc_right ht.2))
      (fun τ hτ ↦ (hE_deriv τ ⟨hτ.1, hτ.2.trans ht.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc_right ht.2)))
  have hprod_right : ∀ τ ∈ Ioo 0 t, HasDerivWithinAt (fun σ ↦ Φ σ * E σ) 0 (Ioi τ) τ :=
    fun τ hτ ↦ (hprod_deriv τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩).mono_of_mem_nhdsWithin (s := Ioi τ)
      (mem_nhdsWithin.mpr ⟨Iio T', isOpen_Iio, hτ.2.trans_le ht.2,
        fun σ ⟨h1, h2⟩ ↦ ⟨hτ.1.le.trans h2.le, h1.le⟩⟩)
  have hzero := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hprod_cont hprod_right
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hzero
  have h0 : Φ 0 * E 0 = 0 := by simp [hE0]
  have hEt : E t = 0 := (mul_eq_zero.mp (by linarith : Φ t * E t = 0)).resolve_left
    (Real.exp_pos _).ne'
  dsimp [E] at hEt; linarith

end RiemannCompatibility

/-! ### 4. Canonical maximal classical solution and uniqueness -/

section MaximalWaveSolution

private lemma hasDerivWithinAt_glue_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g : ℝ → E} {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b))
    (hf_left : ∀ t ∈ Icc a 0, HasDerivWithinAt f (g t) (Icc a 0) t)
    (hf_right : ∀ t ∈ Icc 0 b, HasDerivWithinAt f (g t) (Icc 0 b) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt f (g t) (Icc a b) t := by
  have hint_ab : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable_of_Icc (by linarith)
  have hint_a0 : IntervalIntegrable g volume a 0 := hint_ab.mono_set
    (by rw [uIcc_of_le ha.le, uIcc_of_le (by linarith : a ≤ b)]; exact Icc_subset_Icc_right hb.le)
  have hint_0b : IntervalIntegrable g volume 0 b := hint_ab.mono_set
    (by rw [uIcc_of_le hb.le, uIcc_of_le (by linarith : a ≤ b)]; exact Icc_subset_Icc_left ha.le)
  have hleft_int : ∀ s ∈ Icc a 0, f s - f a = ∫ τ in a..s, g τ := by
    intro s hs
    have hderiv : ∀ τ ∈ Ioo a s, HasDerivWithinAt f (g τ) (Ioi τ) τ := fun τ hτ ↦
      (hf_left τ ⟨hτ.1.le, hτ.2.le.trans hs.2⟩).mono_of_mem_nhdsWithin (s := Ioi τ)
        (mem_nhdsWithin.mpr ⟨Iio 0, isOpen_Iio, hτ.2.trans_le hs.2,
          fun σ ⟨h1, h2⟩ ↦ ⟨hτ.1.le.trans h2.le, h1.le⟩⟩)
    exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
      (hf_cont.mono (Icc_subset_Icc_right (hs.2.trans hb.le))) hderiv (hint_a0.mono_set (by
        rw [uIcc_of_le hs.1, uIcc_of_le ha.le]; exact Icc_subset_Icc_right hs.2))).symm
  have hright_int : ∀ s ∈ Icc 0 b, f s - f 0 = ∫ τ in (0 : ℝ)..s, g τ := by
    intro s hs
    have hderiv : ∀ τ ∈ Ioo 0 s, HasDerivWithinAt f (g τ) (Ioi τ) τ := fun τ hτ ↦
      (hf_right τ ⟨hτ.1.le, hτ.2.le.trans hs.2⟩).mono_of_mem_nhdsWithin (s := Ioi τ)
        (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hτ.2.trans_le hs.2,
          fun σ ⟨h1, h2⟩ ↦ ⟨hτ.1.le.trans h2.le, h1.le⟩⟩)
    exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
      (hf_cont.mono (Icc_subset_Icc ha.le hs.2)) hderiv (hint_0b.mono_set (by
        rw [uIcc_of_le hs.1, uIcc_of_le hb.le]; exact Icc_subset_Icc_right hs.2))).symm
  have hfull_eq : ∀ s ∈ Icc a b, f s = f a + ∫ τ in a..s, g τ := by
    intro s hs
    by_cases hs0 : s ≤ 0
    · rw [← sub_add_cancel (f s) (f a), hleft_int s ⟨hs.1, hs0⟩, add_comm]
    · push Not at hs0
      have h0 : f 0 - f a = ∫ τ in a..(0 : ℝ), g τ := hleft_int 0 ⟨ha.le, le_rfl⟩
      have h1 : f s - f 0 = ∫ τ in (0 : ℝ)..s, g τ := hright_int s ⟨hs0.le, hs.2⟩
      have hint_0s : IntervalIntegrable g volume 0 s := hint_0b.mono_set
        (by rw [uIcc_of_le hs0.le, uIcc_of_le hb.le]; exact Icc_subset_Icc_right hs.2)
      have hadj := intervalIntegral.integral_add_adjacent_intervals hint_a0 hint_0s
      calc f s = f a + ((f 0 - f a) + (f s - f 0)) := by abel
        _ = f a + ((∫ τ in a..(0 : ℝ), g τ) + ∫ τ in (0 : ℝ)..s, g τ) := by rw [h0, h1]
        _ = f a + ∫ τ in a..s, g τ := by rw [hadj]
  have := Fact.mk ht
  have hind := intervalIntegral.integral_hasDerivWithinAt_right (a := a) (b := t) (s := Icc a b)
    (hint_ab.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le (by linarith : a ≤ b)]; exact Icc_subset_Icc_right ht.2))
    (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg_cont t ht)
  simpa only [zero_add] using
    ((hasDerivWithinAt_const t (Icc a b) (f a)).add hind).congr
      (fun s hs ↦ hfull_eq s hs) (hfull_eq t ht)

/-- Canonical maximal forward lifespan `T^*_diag` of the `(u, R, S)` diagonal system. -/
@[expose] def constructedWaveMaxLifespan (c : ℝ → ℝ) (lam : ℝ) (φ : ℝ → ℝ) (ε δ_c : ℝ) : ℝ≥0∞ :=
  DiagonalHyperbolic.diagMaxLifespan
    (waveStateDomain δ_c) (waveDiagLam c 1) (waveDiagG c lam 1) (waveInitData c φ ε) 0

/-- Positive backward extension horizon `δ_bwd > 0` across `t = 0`. -/
@[expose] def backwardWaveStep (c : ℝ → ℝ) (lam : ℝ) (φ : ℝ → ℝ) (ε δ_c : ℝ) : ℝ :=
  let T_bwd := DiagonalHyperbolic.diagMaxLifespan
    (waveStateDomain δ_c) (waveDiagLam c (-1)) (waveDiagG c lam (-1)) (waveInitData c φ ε) 0
  min 1 (if T_bwd = ⊤ then 1 else T_bwd.toReal / 2)

/-- Glued maximal `(u, R, S)` vector field on `(-δ_bwd, T*_diag) × ℝ`. -/
@[expose] def constructedWaveVec (c : ℝ → ℝ) (lam : ℝ) (φ : ℝ → ℝ) (ε δ_c t x : ℝ) : Fin 3 → ℝ :=
  if 0 ≤ t then
    DiagonalHyperbolic.diagMaxSol (waveStateDomain δ_c) (waveDiagLam c 1)
      (waveDiagG c lam 1) (waveInitData c φ ε) 0 t x
  else
    DiagonalHyperbolic.diagMaxSol (waveStateDomain δ_c) (waveDiagLam c (-1))
      (waveDiagG c lam (-1)) (waveInitData c φ ε) 0 (-t) x

/-- Canonical maximal classical wave solution `u(t, x)` from the diagonal system. -/
@[expose] def constructedWaveSol (c : ℝ → ℝ) (lam : ℝ) (φ : ℝ → ℝ) (ε δ_c t x : ℝ) : ℝ :=
  constructedWaveVec c lam φ ε δ_c t x 0

lemma constructedWaveSol_of_nonneg (c : ℝ → ℝ) (lam : ℝ) (φ : ℝ → ℝ) (ε δ_c : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    constructedWaveSol c lam φ ε δ_c t x =
      DiagonalHyperbolic.diagMaxSol (waveStateDomain δ_c) (waveDiagLam c 1)
        (waveDiagG c lam 1) (waveInitData c φ ε) 0 t x 0 := by
  simp only [constructedWaveSol, constructedWaveVec, ht, ↓reduceIte]

lemma backwardWaveStep_pos_and_lt {c φ : ℝ → ℝ} {c₀ δ_c lam M_φ ε : ℝ}
    (hc₀ : 0 < c₀) (hδ : 0 < δ_c)
    (hc_b : ∀ θ : ℝ, |θ| < 2 * δ_c → ContDiffAt ℝ 2 c θ ∧ (1 / 2) * c₀ ≤ c θ)
    (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_bound : ∀ y : ℝ, |φ y| ≤ M_φ) (hε : 0 < ε) (hε_small : ε * M_φ < δ_c) :
    0 < backwardWaveStep c lam φ ε δ_c ∧
    ENNReal.ofReal (backwardWaveStep c lam φ ε δ_c) <
      DiagonalHyperbolic.diagMaxLifespan
        (waveStateDomain δ_c) (waveDiagLam c (-1)) (waveDiagG c lam (-1))
        (waveInitData c φ ε) 0 := by
  have hloc := hasLocallyUniformDiagC1Bounds_waveDiag (c := c) (lam := lam) (s := -1) hc₀ hδ
    fun θ hθ ↦ ⟨(hc_b θ hθ).1, (hc_b θ hθ).2⟩
  obtain ⟨hinit, _⟩ := isAdmissibleDiagInit_waveInitData hc₀ hδ hc_b hφ hφ_supp hφ_bound hε hε_small
  have hpos := DiagonalHyperbolic.diagMaxLifespan_pos (isOpen_waveStateDomain δ_c) hloc hinit
  dsimp [backwardWaveStep]
  set T_bwd := DiagonalHyperbolic.diagMaxLifespan
    (waveStateDomain δ_c) (waveDiagLam c (-1)) (waveDiagG c lam (-1)) (waveInitData c φ ε) 0
  by_cases htop : T_bwd = ⊤
  · simp [htop]
  · have htr_pos : 0 < T_bwd.toReal := ENNReal.toReal_pos hpos.ne' htop
    simp only [htop, ↓reduceIte]
    have hstep_pos : 0 < min 1 (T_bwd.toReal / 2) := lt_min zero_lt_one (half_pos htr_pos)
    have hstep_lt : min 1 (T_bwd.toReal / 2) < T_bwd.toReal :=
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self htr_pos)
    have hlt_enn : ENNReal.ofReal (min 1 (T_bwd.toReal / 2)) < ENNReal.ofReal T_bwd.toReal :=
      (ENNReal.ofReal_lt_ofReal_iff htr_pos).mpr hstep_lt
    refine ⟨hstep_pos, ?_⟩
    rwa [ENNReal.ofReal_toReal htop] at hlt_enn

/-- `constructedWaveSol` satisfies `HasScaledInitData`, `0 < constructedWaveMaxLifespan`, and on
every `[0, T']` with `ENNReal.ofReal T' < constructedWaveMaxLifespan`, it is a compactly supported
`C^2` classical wave solution matching `w_fwd 1` and `w_fwd 2` for `R` and `S`. -/
theorem constructedWaveSol_isClassical_and_compactSupport {c φ : ℝ → ℝ}
    {c₀ c₁ δ_c lam M_φ ε : ℝ}
    (hc₀ : 0 < c₀) (_hc₁ : 0 < c₁) (hδ : 0 < δ_c)
    (hc_b : ∀ θ : ℝ, |θ| < 2 * δ_c →
      ContDiffAt ℝ 2 c θ ∧ (1 / 2) * c₀ ≤ c θ ∧ c θ ≤ 2 * c₀ ∧
      (1 / 2) * c₁ ≤ deriv c θ ∧ deriv c θ ≤ 2 * c₁)
    (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_bound : ∀ y : ℝ, |φ y| ≤ M_φ) (hε : 0 < ε) (hε_small : ε * M_φ < δ_c) :
    0 < constructedWaveMaxLifespan c lam φ ε δ_c ∧
    HasScaledInitData c φ ε (constructedWaveSol c lam φ ε δ_c) ∧
    ∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < constructedWaveMaxLifespan c lam φ ε δ_c →
      IsClassicalWaveSol c lam (Icc 0 T') (constructedWaveSol c lam φ ε δ_c) ∧
      (∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| →
        constructedWaveSol c lam φ ε δ_c t x = 0) ∧
      (∀ t ∈ Icc 0 T', ∀ x : ℝ,
        constructedWaveSol c lam φ ε δ_c t x =
          (DiagonalHyperbolic.diagMaxSol (waveStateDomain δ_c) (waveDiagLam c 1)
            (waveDiagG c lam 1) (waveInitData c φ ε) 0 t x) 0 ∧
        riemannR c (constructedWaveSol c lam φ ε δ_c) t x =
          (DiagonalHyperbolic.diagMaxSol (waveStateDomain δ_c) (waveDiagLam c 1)
            (waveDiagG c lam 1) (waveInitData c φ ε) 0 t x) 1 ∧
        riemannS c (constructedWaveSol c lam φ ε δ_c) t x =
          (DiagonalHyperbolic.diagMaxSol (waveStateDomain δ_c) (waveDiagLam c 1)
            (waveDiagG c lam 1) (waveInitData c φ ε) 0 t x) 2 ∧
        |constructedWaveSol c lam φ ε δ_c t x| < δ_c ∧
        (1 / 2) * c₀ ≤ c (constructedWaveSol c lam φ ε δ_c t x) ∧
        c (constructedWaveSol c lam φ ε δ_c t x) ≤ 2 * c₀) := by
  have hc_b2 : ∀ θ : ℝ, |θ| < 2 * δ_c → ContDiffAt ℝ 2 c θ ∧ (1 / 2) * c₀ ≤ c θ :=
    fun θ hθ ↦ ⟨(hc_b θ hθ).1, (hc_b θ hθ).2.1⟩
  have hloc_fwd :=
    hasLocallyUniformDiagC1Bounds_waveDiag (c := c) (lam := lam) (s := 1) hc₀ hδ hc_b2
  have hloc_bwd :=
    hasLocallyUniformDiagC1Bounds_waveDiag (c := c) (lam := lam) (s := -1) hc₀ hδ hc_b2
  obtain ⟨hinit, M₀, hM₀_pos, hw₀_supp⟩ :=
    isAdmissibleDiagInit_waveInitData hc₀ hδ hc_b2 hφ hφ_supp hφ_bound hε hε_small
  have hlife_pos :=
    DiagonalHyperbolic.diagMaxLifespan_pos (isOpen_waveStateDomain δ_c) hloc_fwd hinit
  obtain ⟨hδ_bwd_pos, hδ_bwd_lt⟩ :=
    backwardWaveStep_pos_and_lt hc₀ hδ hc_b2 hφ hφ_supp hφ_bound hε hε_small
  let δ_bwd := backwardWaveStep c lam φ ε δ_c
  let w_fwd := DiagonalHyperbolic.diagMaxSol
    (waveStateDomain δ_c) (waveDiagLam c 1) (waveDiagG c lam 1) (waveInitData c φ ε) 0
  let w_bwd := DiagonalHyperbolic.diagMaxSol
    (waveStateDomain δ_c) (waveDiagLam c (-1)) (waveDiagG c lam (-1)) (waveInitData c φ ε) 0
  let w_full := constructedWaveVec c lam φ ε δ_c
  let u_sol := constructedWaveSol c lam φ ε δ_c
  have hw_bwd_sol : DiagonalHyperbolic.IsCompactlyEnclosedDiagSolOn
      (waveStateDomain δ_c) (waveDiagLam c (-1)) (waveDiagG c lam (-1))
      (waveInitData c φ ε) 0 δ_bwd w_bwd :=
    DiagonalHyperbolic.isCompactlyEnclosedDiagSolOn_diagMaxSol (isOpen_waveStateDomain δ_c)
      hloc_bwd hδ_bwd_pos.le (by simpa using hδ_bwd_lt)
  have h_compat_bwd := riemann_compat_of_isCompactlyEnclosedDiagSolOn hc₀ hδ hδ_bwd_pos hc_b2 hφ hε
    hw_bwd_sol
  -- Prove the strip `C^1` and `C^2` properties on any `[0, T']` below `T*_diag`.
  have h_on_T' : ∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < constructedWaveMaxLifespan c lam φ ε δ_c →
      IsClassicalWaveSol c lam (Icc 0 T') u_sol ∧
      (∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u_sol t x = 0) ∧
      (∀ t ∈ Icc 0 T', ∀ x : ℝ,
        u_sol t x = w_fwd t x 0 ∧
        riemannR c u_sol t x = w_fwd t x 1 ∧
        riemannS c u_sol t x = w_fwd t x 2 ∧
        |u_sol t x| < δ_c ∧
        (1 / 2) * c₀ ≤ c (u_sol t x) ∧
        c (u_sol t x) ≤ 2 * c₀) := by
    intro T' hT' hT'_lt
    -- Pick `T'' > T'` still strictly below `constructedWaveMaxLifespan`.
    have hT''_ex : ∃ T'' : ℝ, T' < T'' ∧
        ENNReal.ofReal T'' < constructedWaveMaxLifespan c lam φ ε δ_c := by
      by_cases htop : constructedWaveMaxLifespan c lam φ ε δ_c = ⊤
      · exact ⟨T' + 1, by linarith, by simp [htop]⟩
      · have htr_pos : 0 < (constructedWaveMaxLifespan c lam φ ε δ_c).toReal :=
          ENNReal.toReal_pos hlife_pos.ne' htop
        have hT'_lt_tr : T' < (constructedWaveMaxLifespan c lam φ ε δ_c).toReal := by
          have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop).mpr hT'_lt
          rwa [ENNReal.toReal_ofReal hT'.le] at h
        let T'' : ℝ := (T' + (constructedWaveMaxLifespan c lam φ ε δ_c).toReal) / 2
        have hT''_lt_tr : T'' < (constructedWaveMaxLifespan c lam φ ε δ_c).toReal := by
          dsimp [T'']; linarith
        have hlt_enn : ENNReal.ofReal T'' <
            ENNReal.ofReal (constructedWaveMaxLifespan c lam φ ε δ_c).toReal :=
          (ENNReal.ofReal_lt_ofReal_iff htr_pos).mpr hT''_lt_tr
        refine ⟨T'', by dsimp [T'']; linarith, ?_⟩
        rwa [ENNReal.ofReal_toReal htop] at hlt_enn
    obtain ⟨T'', hT'_lt_T'', hT''_lt⟩ := hT''_ex
    have hT''_pos : 0 < T'' := hT'.trans hT'_lt_T''
    have hw_fwd_sol : DiagonalHyperbolic.IsCompactlyEnclosedDiagSolOn
        (waveStateDomain δ_c) (waveDiagLam c 1) (waveDiagG c lam 1)
        (waveInitData c φ ε) 0 T'' w_fwd :=
      DiagonalHyperbolic.isCompactlyEnclosedDiagSolOn_diagMaxSol (isOpen_waveStateDomain δ_c)
        hloc_fwd hT''_pos.le (by simpa [constructedWaveMaxLifespan, sub_zero] using hT''_lt)
    have h_compat_fwd := riemann_compat_of_isCompactlyEnclosedDiagSolOn hc₀ hδ hT''_pos hc_b2 hφ hε
      hw_fwd_sol
    -- Show `w_full` is `ContDiffOn ℝ 1` on `spaceTimeSlab (-δ_bwd) T''`.
    have hw_bwd_mem : ∀ t ∈ Icc 0 δ_bwd, ∀ x : ℝ, w_bwd t x ∈ waveStateDomain δ_c :=
      fun t ht x ↦ hw_bwd_sol.isClassicalDiagSolOn.mem_domain ht x
    have hw_fwd_mem : ∀ t ∈ Icc 0 T'', ∀ x : ℝ, w_fwd t x ∈ waveStateDomain δ_c :=
      fun t ht x ↦ hw_fwd_sol.isClassicalDiagSolOn.mem_domain ht x
    have hw_full_mem : ∀ t ∈ Icc (-δ_bwd) T'', ∀ x : ℝ, w_full t x ∈ waveStateDomain δ_c := by
      intro t ht x
      by_cases h0 : 0 ≤ t
      · simp only [w_full, constructedWaveVec, h0, ↓reduceIte]
        exact hw_fwd_mem t ⟨h0, ht.2⟩ x
      · simp only [w_full, constructedWaveVec, h0, ↓reduceIte]
        exact hw_bwd_mem (-t) ⟨by linarith, by linarith [ht.1]⟩ x
    have hmatch0 : ∀ x : ℝ, w_bwd (-0) x = w_fwd 0 x := by
      intro x; simp only [neg_zero, w_bwd, w_fwd, DiagonalHyperbolic.diagMaxSol_init]
    have hw_full_eq_bwd : ∀ t ∈ Icc (-δ_bwd) 0, ∀ x : ℝ, w_full t x = w_bwd (-t) x := by
      intro t ht x
      by_cases h0 : t = 0
      · subst h0
        simpa only [w_full, constructedWaveVec, le_rfl, ↓reduceIte, neg_zero] using
          (hmatch0 x).symm
      · have hlt : t < 0 := lt_of_le_of_ne ht.2 h0
        simp only [w_full, constructedWaveVec, hlt.not_ge, ↓reduceIte]; rfl
    have hw_full_eq_fwd : ∀ t ∈ Icc 0 T'', ∀ x : ℝ, w_full t x = w_fwd t x := by
      intro t ht x; simp only [w_full, constructedWaveVec, ht.1, ↓reduceIte]; rfl
    have h_bwd_neg_cd : ContDiffOn ℝ 1 (uncurry fun t x ↦ w_bwd (-t) x)
        (DiagonalHyperbolic.spaceTimeSlab (-δ_bwd) 0) := by
      have hmap : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (-p.1, p.2)) :=
        contDiff_fst.neg.prodMk contDiff_snd
      refine (hw_bwd_sol.isClassicalDiagSolOn.contDiffOn.comp hmap.contDiffOn ?_).congr
        fun _ _ ↦ rfl
      intro p hp
      have hp' := DiagonalHyperbolic.mem_spaceTimeSlab.mp hp
      exact DiagonalHyperbolic.mem_spaceTimeSlab.mpr ⟨by linarith [hp'.2], by linarith [hp'.1]⟩
    have h_un_slab : DiagonalHyperbolic.spaceTimeSlab (-δ_bwd) 0 ∪
        DiagonalHyperbolic.spaceTimeSlab 0 T'' =
        DiagonalHyperbolic.spaceTimeSlab (-δ_bwd) T'' := by
      ext p; simp only [mem_union, DiagonalHyperbolic.mem_spaceTimeSlab]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
      · intro ⟨h1, h2⟩
        rcases le_total p.1 0 with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h, h2⟩
    have hw_full_cont : ContinuousOn (uncurry w_full)
        (DiagonalHyperbolic.spaceTimeSlab (-δ_bwd) T'') := by
      have h1 : ContinuousOn (uncurry w_full) (DiagonalHyperbolic.spaceTimeSlab (-δ_bwd) 0) :=
        h_bwd_neg_cd.continuousOn.congr fun p hp ↦
          hw_full_eq_bwd p.1 (DiagonalHyperbolic.mem_spaceTimeSlab.mp hp) p.2
      have h2 : ContinuousOn (uncurry w_full) (DiagonalHyperbolic.spaceTimeSlab 0 T'') :=
        hw_fwd_sol.isClassicalDiagSolOn.contDiffOn.continuousOn.congr fun p hp ↦
          hw_full_eq_fwd p.1 (DiagonalHyperbolic.mem_spaceTimeSlab.mp hp) p.2
      rw [← h_un_slab]
      exact h1.union_of_isClosed h2
        (by rw [DiagonalHyperbolic.spaceTimeSlab_def]; exact isClosed_Icc.prod isClosed_univ)
        (by rw [DiagonalHyperbolic.spaceTimeSlab_def]; exact isClosed_Icc.prod isClosed_univ)
    let p_full : ℝ → ℝ → (Fin 3 → ℝ) := fun t x i ↦
      deriv (fun y ↦ w_full t y i) x
    let q_full : ℝ → ℝ → (Fin 3 → ℝ) := fun t x i ↦
      -(waveDiagLam c 1 t x (w_full t x) i) * p_full t x i +
        waveDiagG c lam 1 t x (w_full t x) i
    have continuousOn_deriv_space_slab_vec : ∀ {F : ℝ → ℝ → (Fin 3 → ℝ)} {a b : ℝ},
        a < b → ContDiffOn ℝ 1 (uncurry F) (DiagonalHyperbolic.spaceTimeSlab a b) →
        ContinuousOn (uncurry fun t x (i : Fin 3) ↦ deriv (fun y ↦ F t y i) x)
          (DiagonalHyperbolic.spaceTimeSlab a b) := by
      intro F a b hab hF
      have hud : UniqueDiffOn ℝ (DiagonalHyperbolic.spaceTimeSlab a b) := by
        rw [DiagonalHyperbolic.spaceTimeSlab_def]
        exact (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
      have hfd := hF.continuousOn_fderivWithin hud le_rfl
      rw [continuousOn_pi]
      intro i
      have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦
          fderivWithin ℝ (uncurry F) (DiagonalHyperbolic.spaceTimeSlab a b) p (0, 1) i)
          (DiagonalHyperbolic.spaceTimeSlab a b) :=
        (ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
            hfd)
      refine hcomp.congr fun p hp ↦ ?_
      have hfd_at := (hF p hp).differentiableWithinAt (by norm_num) |>.hasFDerivWithinAt
      have hp1 := DiagonalHyperbolic.mem_spaceTimeSlab.mp hp
      have hd_vec := hfd_at.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
        (Filter.Eventually.of_forall fun _ ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hp1)
      exact ((hasDerivAt_pi.mp hd_vec) i).deriv
    have hp_bwd_cont : ContinuousOn (uncurry fun t x (i : Fin 3) ↦
        deriv (fun y ↦ w_bwd (-t) y i) x) (DiagonalHyperbolic.spaceTimeSlab (-δ_bwd) 0) :=
      continuousOn_deriv_space_slab_vec (by linarith) h_bwd_neg_cd
    have hp_fwd_cont : ContinuousOn (uncurry fun t x (i : Fin 3) ↦
        deriv (fun y ↦ w_fwd t y i) x) (DiagonalHyperbolic.spaceTimeSlab 0 T'') :=
      continuousOn_deriv_space_slab_vec hT''_pos hw_fwd_sol.isClassicalDiagSolOn.contDiffOn
    have hp_full_eq_bwd : ∀ t ∈ Icc (-δ_bwd) 0, ∀ x : ℝ,
        p_full t x = fun i ↦ deriv (fun y ↦ w_bwd (-t) y i) x := fun t ht x ↦ by
      ext i; dsimp [p_full]; congr 1; ext y; exact congrArg (fun f ↦ f i) (hw_full_eq_bwd t ht y)
    have hp_full_eq_fwd : ∀ t ∈ Icc 0 T'', ∀ x : ℝ,
        p_full t x = fun i ↦ deriv (fun y ↦ w_fwd t y i) x := fun t ht x ↦ by
      ext i; dsimp [p_full]; congr 1; ext y; exact congrArg (fun f ↦ f i) (hw_full_eq_fwd t ht y)
    have hp_full_cont : ContinuousOn (uncurry p_full)
        (DiagonalHyperbolic.spaceTimeSlab (-δ_bwd) T'') := by
      have h1 : ContinuousOn (uncurry p_full) (DiagonalHyperbolic.spaceTimeSlab (-δ_bwd) 0) :=
        hp_bwd_cont.congr fun p hp ↦
          hp_full_eq_bwd p.1 (DiagonalHyperbolic.mem_spaceTimeSlab.mp hp) p.2
      have h2 : ContinuousOn (uncurry p_full) (DiagonalHyperbolic.spaceTimeSlab 0 T'') :=
        hp_fwd_cont.congr fun p hp ↦
          hp_full_eq_fwd p.1 (DiagonalHyperbolic.mem_spaceTimeSlab.mp hp) p.2
      rw [← h_un_slab]
      exact h1.union_of_isClosed h2
        (by rw [DiagonalHyperbolic.spaceTimeSlab_def]; exact isClosed_Icc.prod isClosed_univ)
        (by rw [DiagonalHyperbolic.spaceTimeSlab_def]; exact isClosed_Icc.prod isClosed_univ)
    have hq_full_cont : ContinuousOn (uncurry q_full)
        (DiagonalHyperbolic.spaceTimeSlab (-δ_bwd) T'') := by
      rw [continuousOn_pi]
      intro i
      have hlam_c : ContinuousOn (fun z : Fin 3 → ℝ ↦ waveDiagLam c 1 0 0 z i)
          (waveStateDomain δ_c) := fun z hz ↦
        (contDiffAt_waveDiagLam_state hc₀ hc_b2 hz i).continuousAt.continuousWithinAt
      have hg_c : ContinuousOn (fun z : Fin 3 → ℝ ↦ waveDiagG c lam 1 0 0 z i)
          (waveStateDomain δ_c) := fun z hz ↦
        (contDiffAt_waveDiagG_state hc₀ hc_b2 hz i).continuousAt.continuousWithinAt
      have hlam_p : ContinuousOn (fun p : ℝ × ℝ ↦ waveDiagLam c 1 p.1 p.2 (w_full p.1 p.2) i)
          (DiagonalHyperbolic.spaceTimeSlab (-δ_bwd) T'') :=
        (hlam_c.comp hw_full_cont fun p hp ↦
          hw_full_mem p.1 (DiagonalHyperbolic.mem_spaceTimeSlab.mp hp) p.2).congr fun p _ ↦ by
          fin_cases i <;> rfl
      have hg_p : ContinuousOn (fun p : ℝ × ℝ ↦ waveDiagG c lam 1 p.1 p.2 (w_full p.1 p.2) i)
          (DiagonalHyperbolic.spaceTimeSlab (-δ_bwd) T'') :=
        (hg_c.comp hw_full_cont fun p hp ↦
          hw_full_mem p.1 (DiagonalHyperbolic.mem_spaceTimeSlab.mp hp) p.2).congr fun p _ ↦ by
          fin_cases i <;> rfl
      have hp_i : ContinuousOn (fun p : ℝ × ℝ ↦ p_full p.1 p.2 i)
          (DiagonalHyperbolic.spaceTimeSlab (-δ_bwd) T'') :=
        (continuousOn_pi.mp hp_full_cont) i
      exact (hlam_p.neg.mul hp_i).add hg_p
    have hw_full_space_deriv : ∀ t ∈ Icc (-δ_bwd) T'', ∀ x : ℝ,
        HasDerivAt (fun y ↦ w_full t y) (p_full t x) x := by
      intro t ht x
      rw [hasDerivAt_pi]
      intro i
      rcases le_total 0 t with ht0 | ht0
      · have ht_fwd : t ∈ Icc 0 T'' := ⟨ht0, ht.2⟩
        have hd := hw_fwd_sol.isClassicalDiagSolOn.hasDerivAt_space ht_fwd x i
        refine hd.congr_of_eventuallyEq ?_ |> fun h ↦ by
          rwa [← (show p_full t x i = deriv (fun y ↦ w_fwd t y i) x from
            congrArg (fun f ↦ f i) (hp_full_eq_fwd t ht_fwd x))] at h
        exact Filter.Eventually.of_forall fun y ↦
          congrArg (fun f ↦ f i) (hw_full_eq_fwd t ht_fwd y)
      · have ht_bwd : t ∈ Icc (-δ_bwd) 0 := ⟨ht.1, ht0⟩
        have hd := hw_bwd_sol.isClassicalDiagSolOn.hasDerivAt_space (t := -t)
          ⟨by linarith [ht0], by linarith [ht.1]⟩ x i
        refine hd.congr_of_eventuallyEq ?_ |> fun h ↦ by
          rwa [← (show p_full t x i = deriv (fun y ↦ w_bwd (-t) y i) x from
            congrArg (fun f ↦ f i) (hp_full_eq_bwd t ht_bwd x))] at h
        exact Filter.Eventually.of_forall fun y ↦
          congrArg (fun f ↦ f i) (hw_full_eq_bwd t ht_bwd y)
    have hw_full_time_deriv : ∀ t ∈ Icc (-δ_bwd) T'', ∀ x : ℝ,
        HasDerivWithinAt (fun τ ↦ w_full τ x) (q_full t x) (Icc (-δ_bwd) T'') t := by
      intro t ht x
      refine hasDerivWithinAt_glue_zero (a := -δ_bwd) (b := T'')
        (neg_lt_zero.mpr hδ_bwd_pos) hT''_pos
        (hw_full_cont.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦
          DiagonalHyperbolic.mem_spaceTimeSlab.mpr hτ)
        (hq_full_cont.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦
          DiagonalHyperbolic.mem_spaceTimeSlab.mpr hτ) ?_ ?_ ht
      · intro τ hτ
        rw [hasDerivWithinAt_pi]
        intro i
        have hτ_bwd : -τ ∈ Icc 0 δ_bwd := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
        have hd_pos := hw_bwd_sol.isClassicalDiagSolOn.hasDerivWithinAt_time hδ_bwd_pos hτ_bwd x i
        have hpde := hw_bwd_sol.isClassicalDiagSolOn.pde_of_lt hδ_bwd_pos hτ_bwd x i
        have hneg_map : MapsTo (fun σ : ℝ ↦ -σ) (Icc (-δ_bwd) 0) (Icc 0 δ_bwd) :=
          fun σ hσ ↦ ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
        have hcomp := hd_pos.comp τ (hasDerivAt_neg τ).hasDerivWithinAt hneg_map
        have hd_eq : HasDerivWithinAt (fun σ ↦ w_full σ x i)
            (derivWithin (fun τ_1 ↦ w_bwd τ_1 x i) (Icc 0 δ_bwd) (-τ) * -1)
            (Icc (-δ_bwd) 0) τ :=
          hcomp.congr (fun σ hσ ↦ congrArg (fun f ↦ f i) (hw_full_eq_bwd σ hσ x))
            (congrArg (fun f ↦ f i) (hw_full_eq_bwd τ hτ x))
        refine hd_eq.congr_deriv ?_
        have hp_eq : p_full τ x i = deriv (fun y ↦ w_bwd (-τ) y i) x :=
          congrArg (fun f ↦ f i) (hp_full_eq_bwd τ hτ x)
        have hw_eq : w_full τ x = w_bwd (-τ) x := hw_full_eq_bwd τ hτ x
        have hlam_rel : waveDiagLam c 1 τ x (w_full τ x) i =
            -waveDiagLam c (-1) (-τ) x (w_bwd (-τ) x) i := by
          rw [← hw_eq]; fin_cases i <;> simp [waveDiagLam]
        have hg_rel : waveDiagG c lam 1 τ x (w_full τ x) i =
            -waveDiagG c lam (-1) (-τ) x (w_bwd (-τ) x) i := by
          rw [← hw_eq]; fin_cases i <;> simp [waveDiagG]
        dsimp [q_full]
        rw [hp_eq, hlam_rel, hg_rel]
        linarith [hpde]
      · intro τ hτ
        rw [hasDerivWithinAt_pi]
        intro i
        have hd_pos := hw_fwd_sol.isClassicalDiagSolOn.hasDerivWithinAt_time hT''_pos hτ x i
        have hpde := hw_fwd_sol.isClassicalDiagSolOn.pde_of_lt hT''_pos hτ x i
        have hd_eq : HasDerivWithinAt (fun σ ↦ w_full σ x i)
            (derivWithin (fun τ_1 ↦ w_fwd τ_1 x i) (Icc 0 T'') τ) (Icc 0 T'') τ :=
          hd_pos.congr (fun σ hσ ↦ congrArg (fun f ↦ f i) (hw_full_eq_fwd σ hσ x))
            (congrArg (fun f ↦ f i) (hw_full_eq_fwd τ hτ x))
        refine hd_eq.congr_deriv ?_
        have hp_eq : p_full τ x i = deriv (fun y ↦ w_fwd τ y i) x :=
          congrArg (fun f ↦ f i) (hp_full_eq_fwd τ hτ x)
        have hw_eq : w_full τ x = w_fwd τ x := hw_full_eq_fwd τ hτ x
        dsimp [q_full]; rw [hp_eq, hw_eq]; linarith [hpde]
    have hw_full_cd1 : ContDiffOn ℝ 1 (uncurry w_full)
        (DiagonalHyperbolic.spaceTimeSlab (-δ_bwd) T'') :=
      DiagonalHyperbolic.contDiffOn_spaceTimeSlab_of_partials (by linarith)
        hq_full_cont hp_full_cont hw_full_time_deriv hw_full_space_deriv
    -- Open interior slab `U_slab = (-δ_bwd, T'') × ℝ`.
    let U_slab : Set (ℝ × ℝ) := Ioo (-δ_bwd) T'' ×ˢ univ
    have hU_open : IsOpen U_slab := isOpen_Ioo.prod isOpen_univ
    have hU_sub : U_slab ⊆ DiagonalHyperbolic.spaceTimeSlab (-δ_bwd) T'' := by
      rw [DiagonalHyperbolic.spaceTimeSlab_def]
      exact prod_mono_left Ioo_subset_Icc_self
    have h_compat_full : ∀ t ∈ Ioo (-δ_bwd) T'', ∀ x : ℝ,
        2 * c (w_full t x 0) * deriv (fun y ↦ w_full t y 0) x =
          w_full t x 1 - w_full t x 2 := by
      intro t ht x
      rcases le_total 0 t with h0 | h0
      · have ht_f : t ∈ Icc 0 T'' := ⟨h0, ht.2.le⟩
        simpa only [hw_full_eq_fwd t ht_f] using h_compat_fwd t ht_f x
      · have ht_b : t ∈ Icc (-δ_bwd) 0 := ⟨ht.1.le, h0⟩
        have h := h_compat_bwd (-t) ⟨by linarith, by linarith [ht.1]⟩ x
        simpa only [hw_full_eq_bwd t ht_b] using h
    have hw_full_cd1_at : ∀ p ∈ U_slab, ContDiffAt ℝ 1 (uncurry w_full) p := fun p hp ↦
      hw_full_cd1.contDiffAt (Filter.mem_of_superset (hU_open.mem_nhds hp) hU_sub)
    have hu_dt_eq : ∀ p ∈ U_slab, dt u_sol p.1 p.2 = (w_full p.1 p.2 1 + w_full p.1 p.2 2) / 2 := by
      intro p hp
      have h_mem : (Icc (-δ_bwd) T'') ∈ 𝓝 p.1 := Icc_mem_nhds hp.1.1 hp.1.2
      have hd_t : HasDerivAt (fun τ ↦ w_full τ p.2) (q_full p.1 p.2) p.1 :=
        (hw_full_time_deriv p.1 (Ioo_subset_Icc_self hp.1) p.2).hasDerivAt h_mem
      have hd0 := (hasDerivAt_pi.mp hd_t) 0
      change HasDerivAt (fun τ ↦ u_sol τ p.2) (q_full p.1 p.2 0) p.1 at hd0
      rw [dt_apply, hd0.deriv]
      simp [q_full, waveDiagLam_zero, waveDiagG_zero]
    have hu_dx_eq : ∀ p ∈ U_slab, dx u_sol p.1 p.2 =
        (w_full p.1 p.2 1 - w_full p.1 p.2 2) / (2 * c (w_full p.1 p.2 0)) := by
      intro p hp
      have hdom : |w_full p.1 p.2 0| < δ_c := hw_full_mem p.1 (Ioo_subset_Icc_self hp.1) p.2
      have hθ : |w_full p.1 p.2 0| < 2 * δ_c := lt_trans hdom (by linarith)
      have hcpos : 0 < c (w_full p.1 p.2 0) := by linarith [(hc_b2 _ hθ).2]
      have hcomp := h_compat_full p.1 hp.1 p.2
      have hu_eq : deriv (fun y ↦ u_sol p.1 y) p.2 = deriv (fun y ↦ w_full p.1 y 0) p.2 := rfl
      rw [dx_apply, hu_eq]
      field_simp [hcpos.ne']; linarith
    have hu_cd2_at : ∀ p ∈ U_slab, ContDiffAt ℝ 2 (uncurry u_sol) p := by
      intro p hp
      let f' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun q ↦
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((w_full q.1 q.2 1 + w_full q.1 q.2 2) / 2) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          ((w_full q.1 q.2 1 - w_full q.1 q.2 2) / (2 * c (w_full q.1 q.2 0)))
      have hfd_ev : ∃ u ∈ 𝓝 p, ∀ q ∈ u, HasFDerivAt (uncurry u_sol) (f' q) q := by
        refine ⟨U_slab, hU_open.mem_nhds hp, fun q hq ↦ ?_⟩
        have hfw := DiagonalHyperbolic.hasFDerivWithinAt_spaceTimeSlab_of_partials
          hq_full_cont hw_full_time_deriv hw_full_space_deriv (Ioo_subset_Icc_self hq.1) q.2
        have hf0 :=
          ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt)
            |>.comp_hasFDerivWithinAt q hfw
        have hslab_nhds : DiagonalHyperbolic.spaceTimeSlab (-δ_bwd) T'' ∈ 𝓝 q :=
          Filter.mem_of_superset (hU_open.mem_nhds hq) hU_sub
        refine (hf0.hasFDerivAt hslab_nhds).congr_fderiv ?_
        have hq_eq : q_full q.1 q.2 0 = (w_full q.1 q.2 1 + w_full q.1 q.2 2) / 2 := by
          simp [q_full, waveDiagLam_zero, waveDiagG_zero]
        have hp_eq : p_full q.1 q.2 0 =
            (w_full q.1 q.2 1 - w_full q.1 q.2 2) / (2 * c (w_full q.1 q.2 0)) :=
          (dx_apply u_sol q.1 q.2).symm.trans (hu_dx_eq q hq)
        ext <;> simp [f', hq_eq, hp_eq]
      have hf'_cd1 : ContDiffAt ℝ 1 f' p := by
        have hw_at := hw_full_cd1_at p hp
        have hw0 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ w_full q.1 q.2 0) p :=
          ((ContinuousLinearMap.proj (R := ℝ)
            (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt).comp p hw_at
        have hw1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ w_full q.1 q.2 1) p :=
          ((ContinuousLinearMap.proj (R := ℝ)
            (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt).comp p hw_at
        have hw2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ w_full q.1 q.2 2) p :=
          ((ContinuousLinearMap.proj (R := ℝ)
            (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt).comp p hw_at
        have hdom : |w_full p.1 p.2 0| < δ_c := hw_full_mem p.1 (Ioo_subset_Icc_self hp.1) p.2
        have hθ : |w_full p.1 p.2 0| < 2 * δ_c := lt_trans hdom (by linarith)
        have hc1 : ContDiffAt ℝ 1 c (w_full p.1 p.2 0) := (hc_b2 _ hθ).1.of_le (by norm_num)
        have hc_ne : 2 * c (w_full p.1 p.2 0) ≠ 0 := by linarith [(hc_b2 _ hθ).2]
        have hdt_cd : ContDiffAt ℝ 1
            (fun q : ℝ × ℝ ↦ (w_full q.1 q.2 1 + w_full q.1 q.2 2) / 2) p :=
          (hw1.add hw2).div_const 2
        have hdx_cd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦
            (w_full q.1 q.2 1 - w_full q.1 q.2 2) / (2 * c (w_full q.1 q.2 0))) p :=
          (hw1.sub hw2).div (contDiffAt_const.mul (hc1.comp p hw0)) hc_ne
        have hsmul1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦
            (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
              ((w_full q.1 q.2 1 + w_full q.1 q.2 2) / 2)) p :=
          (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ
            (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.contDiffAt.comp p hdt_cd
        have hsmul2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              ((w_full q.1 q.2 1 - w_full q.1 q.2 2) / (2 * c (w_full q.1 q.2 0)))) p :=
          (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ
            (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.contDiffAt.comp p hdx_cd
        exact hsmul1.add hsmul2
      exact (contDiffAt_succ_iff_hasFDerivAt (n := (1 : ℕ))).mpr ⟨f', hfd_ev, hf'_cd1⟩
    -- Establish `R` and `S` matching, `IsClassicalWaveSol`, and compact support on `[0, T']`.
    have hRS_full : ∀ p ∈ U_slab,
        riemannR c u_sol p.1 p.2 = w_full p.1 p.2 1 ∧
        riemannS c u_sol p.1 p.2 = w_full p.1 p.2 2 := by
      intro p hp
      have hdom : |w_full p.1 p.2 0| < δ_c := hw_full_mem p.1 (Ioo_subset_Icc_self hp.1) p.2
      have hθ : |w_full p.1 p.2 0| < 2 * δ_c := lt_trans hdom (by linarith)
      have hc_ne : c (w_full p.1 p.2 0) ≠ 0 := by linarith [(hc_b2 _ hθ).2]
      have hdt := hu_dt_eq p hp
      have hdx := hu_dx_eq p hp
      have hu_eq : u_sol p.1 p.2 = w_full p.1 p.2 0 := rfl
      refine ⟨?_, ?_⟩
      · rw [riemannR_apply, hu_eq, hdt, hdx]; field_simp [hc_ne]; ring
      · rw [riemannS_apply, hu_eq, hdt, hdx]; field_simp [hc_ne]; ring
    have hsol_T' : IsClassicalWaveSol c lam (Icc 0 T') u_sol := by
      refine ⟨?_, ?_, ?_⟩
      · intro t ht x
        exact hu_cd2_at (t, x) ⟨⟨by linarith [ht.1], ht.2.trans_lt hT'_lt_T''⟩, mem_univ _⟩
      · intro t ht x
        have hdom : |u_sol t x| < δ_c :=
          hw_full_mem t ⟨by linarith [ht.1], ht.2.trans hT'_lt_T''.le⟩ x
        exact (hc_b2 _ (lt_trans hdom (by linarith))).1.of_le (by norm_num)
      · intro t ht x
        have hpU : (t, x) ∈ U_slab := ⟨⟨by linarith [ht.1], ht.2.trans_lt hT'_lt_T''⟩, mem_univ _⟩
        have ht_f : t ∈ Icc 0 T'' := ⟨ht.1, ht.2.trans hT'_lt_T''.le⟩
        have hdom : |u_sol t x| < δ_c := by
          have : u_sol t x = w_fwd t x 0 := congrArg (fun f ↦ f 0) (hw_full_eq_fwd t ht_f x)
          rw [this]; exact hw_fwd_mem t ht_f x
        have hθ : |u_sol t x| < 2 * δ_c := lt_trans hdom (by linarith)
        have hcpos : 0 < c (u_sol t x) := by linarith [(hc_b2 _ hθ).2]
        have hu2 : ContDiffAt ℝ 2 (uncurry u_sol) (t, x) := hu_cd2_at (t, x) hpU
        have hc1 : ContDiffAt ℝ 1 c (u_sol t x) := (hc_b2 _ hθ).1.of_le (by norm_num)
        have hR_t_ev : (fun τ ↦ riemannR c u_sol τ x) =ᶠ[𝓝 t] fun τ ↦ w_full τ x 1 := by
          filter_upwards [Ioo_mem_nhds hpU.1.1 hpU.1.2] with τ hτ
          exact (hRS_full (τ, x) ⟨hτ, mem_univ _⟩).1
        have hS_t_ev : (fun τ ↦ riemannS c u_sol τ x) =ᶠ[𝓝 t] fun τ ↦ w_full τ x 2 := by
          filter_upwards [Ioo_mem_nhds hpU.1.1 hpU.1.2] with τ hτ
          exact (hRS_full (τ, x) ⟨hτ, mem_univ _⟩).2
        have hR_x_ev : (fun y ↦ riemannR c u_sol t y) =ᶠ[𝓝 x] fun y ↦ w_full t y 1 :=
          Filter.Eventually.of_forall fun y ↦ (hRS_full (t, y) ⟨hpU.1, mem_univ _⟩).1
        have hS_x_ev : (fun y ↦ riemannS c u_sol t y) =ᶠ[𝓝 x] fun y ↦ w_full t y 2 :=
          Filter.Eventually.of_forall fun y ↦ (hRS_full (t, y) ⟨hpU.1, mem_univ _⟩).2
        have hmem_t : Icc (-δ_bwd) T'' ∈ 𝓝 t := Icc_mem_nhds hpU.1.1 hpU.1.2
        have hdR_t : dt (riemannR c u_sol) t x = q_full t x 1 := by
          have hd := ((hasDerivAt_pi.mp
            ((hw_full_time_deriv t (Ioo_subset_Icc_self hpU.1) x).hasDerivAt hmem_t)) 1).deriv
          rw [dt_apply, Filter.EventuallyEq.deriv_eq hR_t_ev, hd]
        have hdS_t : dt (riemannS c u_sol) t x = q_full t x 2 := by
          have hd := ((hasDerivAt_pi.mp
            ((hw_full_time_deriv t (Ioo_subset_Icc_self hpU.1) x).hasDerivAt hmem_t)) 2).deriv
          rw [dt_apply, Filter.EventuallyEq.deriv_eq hS_t_ev, hd]
        have hdR_x : dx (riemannR c u_sol) t x = p_full t x 1 := by
          have hd := ((hasDerivAt_pi.mp
            (hw_full_space_deriv t (Ioo_subset_Icc_self hpU.1) x)) 1).deriv
          rw [dx_apply, Filter.EventuallyEq.deriv_eq hR_x_ev, hd]
        have hdS_x : dx (riemannS c u_sol) t x = p_full t x 2 := by
          have hd := ((hasDerivAt_pi.mp
            (hw_full_space_deriv t (Ioo_subset_Icc_self hpU.1) x)) 2).deriv
          rw [dx_apply, Filter.EventuallyEq.deriv_eq hS_x_ev, hd]
        have hdt_R_sum : dt (riemannR c u_sol) t x - c (u_sol t x) * dx (riemannR c u_sol) t x =
            (deriv c (u_sol t x) / (4 * c (u_sol t x))) *
              (lam * (riemannR c u_sol t x) ^ 2 +
                2 * (1 - lam) * riemannR c u_sol t x * riemannS c u_sol t x -
                (2 - lam) * (riemannS c u_sol t x) ^ 2) := by
          rw [hdR_t, hdR_x, (hRS_full (t, x) hpU).1, (hRS_full (t, x) hpU).2]
          dsimp [q_full, u_sol, constructedWaveSol, waveDiagLam, waveDiagG]; ring
        have hdt_S_sum : dt (riemannS c u_sol) t x + c (u_sol t x) * dx (riemannS c u_sol) t x =
            (deriv c (u_sol t x) / (4 * c (u_sol t x))) *
              (lam * (riemannS c u_sol t x) ^ 2 +
                2 * (1 - lam) * riemannR c u_sol t x * riemannS c u_sol t x -
                (2 - lam) * (riemannR c u_sol t x) ^ 2) := by
          rw [hdS_t, hdS_x, (hRS_full (t, x) hpU).1, (hRS_full (t, x) hpU).2]
          dsimp [q_full, u_sol, constructedWaveSol, waveDiagLam, waveDiagG]; ring
        have hdR_t_at : HasDerivAt (fun s ↦ riemannR c u_sol s x) (dt (riemannR c u_sol) t x) t :=
          hasDerivAt_dt_of_contDiffAt (contDiffAt_riemannR hu2 hc1)
        have hdS_t_at : HasDerivAt (fun s ↦ riemannS c u_sol s x) (dt (riemannS c u_sol) t x) t :=
          hasDerivAt_dt_of_contDiffAt (contDiffAt_riemannS hu2 hc1)
        have hdR_x_at : HasDerivAt (fun y ↦ riemannR c u_sol t y) (dx (riemannR c u_sol) t x) x :=
          hasDerivAt_dx_of_contDiffAt (contDiffAt_riemannR hu2 hc1)
        have hdS_x_at : HasDerivAt (fun y ↦ riemannS c u_sol t y) (dx (riemannS c u_sol) t x) x :=
          hasDerivAt_dx_of_contDiffAt (contDiffAt_riemannS hu2 hc1)
        have hd_dt :
            dtt u_sol t x = (dt (riemannR c u_sol) t x + dt (riemannS c u_sol) t x) / 2 := by
          have hd_ev : (fun s ↦ dt u_sol s x) =ᶠ[𝓝 t]
              fun s ↦ (riemannR c u_sol s x + riemannS c u_sol s x) / 2 := by
            filter_upwards [Ioo_mem_nhds hpU.1.1 hpU.1.2] with s hs
            rw [dt_eq_half_add_riemann]
          have hdsum : HasDerivAt (fun s ↦ (riemannR c u_sol s x + riemannS c u_sol s x) / 2)
              ((dt (riemannR c u_sol) t x + dt (riemannS c u_sol) t x) / 2) t :=
            (hdR_t_at.add hdS_t_at).div_const 2
          rw [dtt_apply, dt_apply, Filter.EventuallyEq.deriv_eq hd_ev, hdsum.deriv]
        have hd_dx : dxx u_sol t x =
            (dx (riemannR c u_sol) t x - dx (riemannS c u_sol) t x) / (2 * c (u_sol t x)) -
              (deriv c (u_sol t x) / c (u_sol t x)) * (dx u_sol t x) ^ 2 := by
          have hd_ev : (fun y ↦ dx u_sol t y) =ᶠ[𝓝 x]
              fun y ↦ (riemannR c u_sol t y - riemannS c u_sol t y) / (2 * c (u_sol t y)) := by
            refine Filter.Eventually.of_forall fun y ↦ ?_
            have hdomy : |u_sol t y| < δ_c := by
              have : u_sol t y = w_fwd t y 0 := congrArg (fun f ↦ f 0) (hw_full_eq_fwd t ht_f y)
              rw [this]; exact hw_fwd_mem t ht_f y
            have hcy_pos : 0 < c (u_sol t y) := by
              linarith [(hc_b2 _ (lt_trans hdomy (by linarith))).2]
            exact dx_eq_sub_riemann_div hcy_pos.ne'
          have hdc_x : HasDerivAt (fun y ↦ 2 * c (u_sol t y))
              (2 * (deriv c (u_sol t x) * dx u_sol t x)) x :=
            (((hc1.differentiableAt (by norm_num)).hasDerivAt).comp x
              (hasDerivAt_dx_of_contDiffAt (hu2.of_le (by norm_num)))).const_mul 2
          have hd_div : HasDerivAt
              (fun y ↦ (riemannR c u_sol t y - riemannS c u_sol t y) / (2 * c (u_sol t y)))
              (((dx (riemannR c u_sol) t x - dx (riemannS c u_sol) t x) * (2 * c (u_sol t x)) -
                (riemannR c u_sol t x - riemannS c u_sol t x) *
                  (2 * (deriv c (u_sol t x) * dx u_sol t x))) /
                (2 * c (u_sol t x)) ^ 2) x :=
            (hdR_x_at.sub hdS_x_at).div hdc_x (by positivity)
          rw [dxx_apply, dx_apply, Filter.EventuallyEq.deriv_eq hd_ev, hd_div.deriv]
          have hsub_eq : riemannR c u_sol t x - riemannS c u_sol t x =
              2 * c (u_sol t x) * dx u_sol t x := by rw [riemannR_apply, riemannS_apply]; ring
          rw [hsub_eq]; field_simp [hcpos.ne']
        rw [hd_dt, hd_dx]
        have hRsubS : riemannR c u_sol t x - riemannS c u_sol t x =
            2 * c (u_sol t x) * dx u_sol t x := by rw [riemannR_apply, riemannS_apply]; ring
        have h_comb : dt (riemannR c u_sol) t x + dt (riemannS c u_sol) t x =
            c (u_sol t x) * (dx (riemannR c u_sol) t x - dx (riemannS c u_sol) t x) +
              (deriv c (u_sol t x) / (4 * c (u_sol t x))) *
                (2 * (lam - 1) * (riemannR c u_sol t x - riemannS c u_sol t x) ^ 2) := by
          linarith [hdt_R_sum, hdt_S_sum]
        rw [hRsubS] at h_comb
        calc (dt (riemannR c u_sol) t x + dt (riemannS c u_sol) t x) / 2
            = (c (u_sol t x) * (dx (riemannR c u_sol) t x - dx (riemannS c u_sol) t x) +
                (deriv c (u_sol t x) / (4 * c (u_sol t x))) *
                  (2 * (lam - 1) * (2 * c (u_sol t x) * dx u_sol t x) ^ 2)) / 2 := by
                rw [h_comb]
          _ = (c (u_sol t x)) ^ 2 * ((dx (riemannR c u_sol) t x - dx (riemannS c u_sol) t x) /
                (2 * c (u_sol t x)) - (deriv c (u_sol t x) / c (u_sol t x)) * (dx u_sol t x) ^ 2) +
              lam * c (u_sol t x) * deriv c (u_sol t x) * (dx u_sol t x) ^ 2 := by
              field_simp [hcpos.ne']; ring
    have hsupp_T' : ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u_sol t x = 0 := by
      refine ⟨M₀ + 2 * c₀ * T'', by positivity, fun t ht x hx ↦ ?_⟩
      have ht_f : t ∈ Icc 0 T'' := ⟨ht.1, ht.2.trans hT'_lt_T''.le⟩
      have h0 := eq_zero_of_abs_ge_of_isCompactlyEnclosedDiagSolOn hc₀ hδ
        (fun θ hθ ↦ ⟨(hc_b θ hθ).1, (hc_b θ hθ).2.1, (hc_b θ hθ).2.2.1⟩) hT''_pos.le
        hw_fwd_sol hw₀_supp t ht_f x hx
      have heq := congrArg (fun f ↦ f 0) (hw_full_eq_fwd t ht_f x)
      rw [h0] at heq; exact heq
    refine ⟨hsol_T', hsupp_T', fun t ht x ↦ ?_⟩
    have ht_f : t ∈ Icc 0 T'' := ⟨ht.1, ht.2.trans hT'_lt_T''.le⟩
    have hpU : (t, x) ∈ U_slab := ⟨⟨by linarith [ht.1], ht.2.trans_lt hT'_lt_T''⟩, mem_univ _⟩
    have hu_eq : u_sol t x = w_fwd t x 0 := congrArg (fun f ↦ f 0) (hw_full_eq_fwd t ht_f x)
    have hR_eq : riemannR c u_sol t x = w_fwd t x 1 := by
      rw [(hRS_full (t, x) hpU).1]; exact congrArg (fun f ↦ f 1) (hw_full_eq_fwd t ht_f x)
    have hS_eq : riemannS c u_sol t x = w_fwd t x 2 := by
      rw [(hRS_full (t, x) hpU).2]; exact congrArg (fun f ↦ f 2) (hw_full_eq_fwd t ht_f x)
    have hdom : |u_sol t x| < δ_c := by rw [hu_eq]; exact hw_fwd_mem t ht_f x
    have hcb := hc_b (u_sol t x) (lt_trans hdom (by linarith))
    exact ⟨hu_eq, hR_eq, hS_eq, hdom, hcb.2.1, hcb.2.2.1⟩
  have hT_half_ex : ∃ T' : ℝ, 0 < T' ∧
      ENNReal.ofReal T' < constructedWaveMaxLifespan c lam φ ε δ_c := by
    by_cases htop : constructedWaveMaxLifespan c lam φ ε δ_c = ⊤
    · exact ⟨1, zero_lt_one, by simp [htop]⟩
    · have htop' : DiagonalHyperbolic.diagMaxLifespan (waveStateDomain δ_c) (waveDiagLam c 1)
          (waveDiagG c lam 1) (waveInitData c φ ε) 0 ≠ ⊤ := htop
      have htr_pos := ENNReal.toReal_pos hlife_pos.ne' htop'
      let T' : ℝ := (constructedWaveMaxLifespan c lam φ ε δ_c).toReal / 2
      have hlt_enn := (ENNReal.ofReal_lt_ofReal_iff htr_pos).mpr (half_lt_self htr_pos)
      refine ⟨T', half_pos htr_pos, ?_⟩
      change ENNReal.ofReal T' < DiagonalHyperbolic.diagMaxLifespan _ _ _ _ _
      rwa [ENNReal.ofReal_toReal htop'] at hlt_enn
  obtain ⟨T₁, hT₁_pos, hT₁_lt⟩ := hT_half_ex
  have hinit_u : HasScaledInitData c φ ε u_sol := by
    obtain ⟨_, _, hmatch₁⟩ := h_on_T' T₁ hT₁_pos hT₁_lt
    rw [hasScaledInitData_iff]
    intro x
    obtain ⟨hu0, hR0, _, _, _, _⟩ := hmatch₁ 0 (left_mem_Icc.mpr hT₁_pos.le) x
    have hw0_0 : w_fwd 0 x 0 = ε * φ (x / ε) := by
      simp [w_fwd, DiagonalHyperbolic.diagMaxSol_init, waveInitData]
    have hw0_1 : w_fwd 0 x 1 = 0 := by
      simp [w_fwd, DiagonalHyperbolic.diagMaxSol_init, waveInitData]
    have hR0_eq : riemannR c u_sol 0 x = 0 := hR0.trans hw0_1
    rw [riemannR_apply] at hR0_eq; exact ⟨hu0.trans hw0_0, by linarith⟩
  exact ⟨hlife_pos, hinit_u, h_on_T'⟩

end MaximalWaveSolution

end Papers.arxiv_2203_04807
