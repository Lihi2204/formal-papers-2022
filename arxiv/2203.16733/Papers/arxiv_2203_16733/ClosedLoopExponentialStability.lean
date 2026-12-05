module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cenk Demir, Shumon Koga, Miroslav Krstic,
   "Neuron Growth Output-Feedback Control by PDE Backstepping", arXiv:2203.16733,
   https://arxiv.org/abs/2203.16733. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16733.ClosedLoopBernoulli
public import Papers.arxiv_2203_16733.ClosedLoopStability

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.MeasureTheory.Integral.MovingBoundaryWedge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Closed-Loop Output-Feedback Local Exponential Stability (Theorem 2)

This module completes the output-feedback stability analysis for `arXiv:2203.16733` ("Neuron
Growth Output-Feedback Control by PDE Backstepping" by Cenk Demir, Shumon Koga, and Miroslav
Krstic) by proving:

* the closed-loop spatial `H¹` plus Euclidean squared-norm measures `closedLoopMeasure` (`\Phi`)
  and `closedLoopTargetMeasure` (`\Psi`),
* Bernoulli barrier decay (`bernoulli_barrier_decay`) from
  `\dot{V} ≤ -α V + β V^{3/2}` and `V(0) < (α / (2 β))²` via
  `ODE.le_of_hasDerivWithinAt_le_neg_below_barrier`,
* two-sided Lyapunov-to-target equivalence (`closedLoopLyapunov_sandwich`) and original-to-target
  `H¹` equivalence (`closedLoopMeasure_equiv`),
* Theorem 2 (, `closedLoop_exponential_stability`): local exponential
  stabilization of `(u, X, \hat{u}, \hat{X})` under `outputFeedbackControlCorrected`, and
* a joint non-vacuity witness (`exists_closedLoop_stability_witness`) on `biologicalParams`.

All results are proved under standard Lean axioms.

## Main declarations

* `closedLoopMeasure`, `closedLoopMeasure_def`, `closedLoopMeasure_nonneg`: original closed-loop
  spatial `H¹` plus Euclidean squared-norm measure `\Phi(t)`.
* `closedLoopTargetMeasure`, `closedLoopTargetMeasure_def`, `closedLoopTargetMeasure_nonneg`:
  closed-loop target-system measure `\Psi(t)`.
* `bernoulli_barrier_decay`: global exponential decay `V(t) ≤ V(0) exp(-(α / 2) t)` below the
  Bernoulli barrier `V(0) < (α / (2 β))²`.
* `closedLoopLyapunov_sandwich_at`, `closedLoopLyapunov_sandwich`, `closedLoopMeasure_equiv`:
  pointwise and global two-sided equivalences connecting `V_tot(t)`, `\Psi(t)`, and `\Phi(t)`.
* `closedLoop_exponential_stability_of_hurwitz`, `closedLoop_exponential_stability`: Theorem 2.
* `exists_closedLoop_stability_witness`: joint non-vacuity witness on `biologicalParams` with
  admissible gains `k₁ = 0`, `k₂ = 1`, `l₁ = 1`, `l₂ = 0.1`, `lam = 0.05`,
  `gamma₁ = D / a`, `gamma₂ ≥ a / D`.

## Source correspondence

* `BIB_CDC21.tex` (Section 4, Subsection 4.2):
  , , .
-/

public section

namespace Papers.arxiv_2203_16733

open Filter MeasureTheory Set
open scoped ContDiff Interval Matrix Topology

/-! ### 1. Closed-Loop Measures and Bernoulli Barrier Comparison -/

section ClosedLoopMeasuresAndBarrier

/-- Closed-loop spatial `H¹` plus Euclidean squared-norm measure
`\Phi(t) = \|u(\cdot, t)\|_{H^1(0, l(t))}^2 + |X(t)|^2 + \|\hat{u}(\cdot, t)\|_{H^1(0, l(t))}^2 +`
`|\hat{X}(t)|^2`. -/
noncomputable def closedLoopMeasure (l : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ)
    (u_hat : ℝ → ℝ → ℝ) (X_hat : ℝ → Fin 2 → ℝ) (t : ℝ) : ℝ :=
  spatialH1NormSq (fun x ↦ u x t) (l t) + (∑ i : Fin 2, X t i ^ 2) +
    spatialH1NormSq (fun x ↦ u_hat x t) (l t) + (∑ i : Fin 2, X_hat t i ^ 2)

theorem closedLoopMeasure_def (l : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ)
    (u_hat : ℝ → ℝ → ℝ) (X_hat : ℝ → Fin 2 → ℝ) (t : ℝ) :
    closedLoopMeasure l u X u_hat X_hat t =
      spatialH1NormSq (fun x ↦ u x t) (l t) + (∑ i : Fin 2, X t i ^ 2) +
        spatialH1NormSq (fun x ↦ u_hat x t) (l t) + (∑ i : Fin 2, X_hat t i ^ 2) := by
  unfold closedLoopMeasure; rfl

theorem closedLoopMeasure_nonneg {l : ℝ → ℝ} {t : ℝ} (hl : 0 ≤ l t)
    (u : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ) (u_hat : ℝ → ℝ → ℝ) (X_hat : ℝ → Fin 2 → ℝ) :
    0 ≤ closedLoopMeasure l u X u_hat X_hat t := by
  rw [closedLoopMeasure_def]
  have h1 := spatialH1NormSq_nonneg hl (f := fun x ↦ u x t)
  have h2 : 0 ≤ ∑ i : Fin 2, X t i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 := spatialH1NormSq_nonneg hl (f := fun x ↦ u_hat x t)
  have h4 : 0 ≤ ∑ i : Fin 2, X_hat t i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

/-- Closed-loop target-system spatial `H¹` plus Euclidean squared-norm measure
`\Psi(t) = \|\hat{w}(\cdot, t)\|_{H^1(0, l(t))}^2 + |\hat{X}(t)|^2 +`
`\|\tilde{w}(\cdot, t)\|_{H^1(0, l(t))}^2 + |\tilde{X}(t)|^2`. -/
noncomputable def closedLoopTargetMeasure (l : ℝ → ℝ) (w_hat : ℝ → ℝ → ℝ)
    (X_hat : ℝ → Fin 2 → ℝ) (w_tilde : ℝ → ℝ → ℝ) (X_tilde : ℝ → Fin 2 → ℝ) (t : ℝ) : ℝ :=
  spatialH1NormSq (fun x ↦ w_hat x t) (l t) + (∑ i : Fin 2, X_hat t i ^ 2) +
    spatialH1NormSq (fun x ↦ w_tilde x t) (l t) + (∑ i : Fin 2, X_tilde t i ^ 2)

theorem closedLoopTargetMeasure_def (l : ℝ → ℝ) (w_hat : ℝ → ℝ → ℝ)
    (X_hat : ℝ → Fin 2 → ℝ) (w_tilde : ℝ → ℝ → ℝ) (X_tilde : ℝ → Fin 2 → ℝ) (t : ℝ) :
    closedLoopTargetMeasure l w_hat X_hat w_tilde X_tilde t =
      spatialH1NormSq (fun x ↦ w_hat x t) (l t) + (∑ i : Fin 2, X_hat t i ^ 2) +
        spatialH1NormSq (fun x ↦ w_tilde x t) (l t) + (∑ i : Fin 2, X_tilde t i ^ 2) := by
  unfold closedLoopTargetMeasure; rfl

theorem closedLoopTargetMeasure_nonneg {l : ℝ → ℝ} {t : ℝ} (hl : 0 ≤ l t)
    (w_hat : ℝ → ℝ → ℝ) (X_hat : ℝ → Fin 2 → ℝ) (w_tilde : ℝ → ℝ → ℝ) (X_tilde : ℝ → Fin 2 → ℝ) :
    0 ≤ closedLoopTargetMeasure l w_hat X_hat w_tilde X_tilde t := by
  rw [closedLoopTargetMeasure_def]
  have h1 := spatialH1NormSq_nonneg hl (f := fun x ↦ w_hat x t)
  have h2 : 0 ≤ ∑ i : Fin 2, X_hat t i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 := spatialH1NormSq_nonneg hl (f := fun x ↦ w_tilde x t)
  have h4 : 0 ≤ ∑ i : Fin 2, X_tilde t i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

private lemma rpow_three_halves_eq_mul_sqrt' {x : ℝ} (hx : 0 ≤ x) :
    Real.rpow x (3 / 2 : ℝ) = x * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [Real.zero_rpow]
  · rw [show Real.rpow x (3 / 2 : ℝ) = x ^ (1 + 1 / 2 : ℝ) by norm_num,
      Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]

/-- Bernoulli differential inequality barrier comparison: if `0 < α, β`, `0 ≤ V s` on `[0, ∞)`,
`V' s ≤ -α V s + β V(s)^{3/2}`, and `V 0 < (α / (2 β))²`, then
`V t ≤ V 0 * Real.exp (-(α / 2) * t)` for all `t ≥ 0`. -/
theorem bernoulli_barrier_decay {V V' : ℝ → ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hV_nn : ∀ t ≥ 0, 0 ≤ V t)
    (hV_cont : ContinuousOn V (Set.Ici 0))
    (hVd : ∀ t ≥ 0, HasDerivWithinAt V (V' t) (Set.Ici 0) t)
    (hineq : ∀ t ≥ 0, V' t ≤ -α * V t + β * Real.rpow (V t) (3 / 2 : ℝ))
    (hV0 : V 0 < (α / (2 * β)) ^ 2) :
    ∀ t ≥ 0, V t ≤ V 0 * Real.exp (-(α / 2) * t) := by
  set B : ℝ := (α / (2 * β)) ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hμ : 0 < α / 2 := half_pos hα
  have hdec : ∀ s ∈ Set.Ici (0 : ℝ), V s ≤ B → V' s ≤ -(α / 2) * V s := by
    intro s hs hVs_le
    have hVs_nn : 0 ≤ V s := hV_nn s hs
    have hsqrt_le : Real.sqrt (V s) ≤ α / (2 * β) := by
      have hs1 := Real.sqrt_le_sqrt hVs_le
      rwa [Real.sqrt_sq (by positivity)] at hs1
    have hβ_sqrt : β * Real.sqrt (V s) ≤ α / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsqrt_le hβ.le
      have h2 : β * (α / (2 * β)) = α / 2 := by field_simp [hβ.ne']
      linarith only [h1, h2]
    have hmul := mul_le_mul_of_nonneg_right hβ_sqrt hVs_nn
    have hrhs : (α / 2) * V s = α * V s - (α / 2) * V s := by ring
    have hrpow := rpow_three_halves_eq_mul_sqrt' hVs_nn
    have hineq_s := hineq s hs
    rw [hrpow] at hineq_s
    nlinarith only [hineq_s, hmul, hrhs]
  intro t ht
  have hcomp := ODE.le_of_hasDerivWithinAt_le_neg_below_barrier hμ hB hV_cont
    (fun s hs ↦ (hVd s hs).mono (Ici_subset_Ici.mpr hs)) hV0.le hdec ht
  simpa only [sub_zero] using hcomp.2

end ClosedLoopMeasuresAndBarrier

/-! ### 2. Two-Sided Lyapunov and Spatial `H¹` Norm Equivalences -/

section ClosedLoopEquivalences

private lemma posDef_one_finTwo'' : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, star_trivial, ← sq]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
  rcases hne with h0 | h1
  · linarith only [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
  · linarith only [sq_nonneg (x 0), sq_pos_of_ne_zero h1]

private lemma spatialH1NormSq_eq_spaceDeriv {w : ℝ → ℝ → ℝ} {l : ℝ → ℝ} {s : ℝ}
    (hw_reg : IsMovingDomainReg w l) (hs : 0 ≤ s) (hl_nn : 0 ≤ l s) :
    spatialH1NormSq (fun x ↦ w x s) (l s) =
      (∫ x in (0 : ℝ)..(l s), w x s ^ 2) + (∫ x in (0 : ℝ)..(l s), spaceDeriv w x s ^ 2) := by
  rcases hw_reg with ⟨U, hU, hlU, hu1, _⟩
  have hp_uhp : ∀ x ∈ Icc (0 : ℝ) (l s), (x, s) ∈ U ∩ halfPlanePos := fun x hx ↦
    ⟨hlU ⟨hs, hx.1, hx.2⟩, trivial, hs⟩
  rw [spatialH1NormSq_def]
  have hcongr : (∫ x in (0 : ℝ)..(l s), (w x s ^ 2 + deriv (fun y ↦ w y s) x ^ 2)) =
      ∫ x in (0 : ℝ)..(l s), (w x s ^ 2 + spaceDeriv w x s ^ 2) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := mem_ae_iff.mpr (by simp [measure_singleton])
    have haeL : ∀ᵐ x ∂volume, x ≠ l s := mem_ae_iff.mpr (by simp [measure_singleton])
    filter_upwards [hae0, haeL] with x hx0 hxL hx
    rw [uIoc_of_le hl_nn] at hx
    have hx_ioo : x ∈ Ioo 0 (l s) :=
      ⟨lt_of_le_of_ne hx.1.le (Ne.symm hx0), lt_of_le_of_ne hx.2 hxL⟩
    have hd := hasDerivAt_spaceDeriv hU hu1 ⟨hlU ⟨hs, hx_ioo.1.le, hx_ioo.2.le⟩, trivial, hs⟩
    rw [hd.deriv]
  have hi1 : IntervalIntegrable (fun x ↦ w x s ^ 2) volume 0 (l s) :=
    ((hu1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ hp_uhp x hx).pow 2).intervalIntegrable_of_Icc hl_nn
  have hi2 : IntervalIntegrable (fun x ↦ spaceDeriv w x s ^ 2) volume 0 (l s) :=
    (((continuousOn_spaceDeriv hU hu1).comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ hp_uhp x hx).pow 2).intervalIntegrable_of_Icc hl_nn
  rw [hcongr, intervalIntegral.integral_add hi1 hi2]

/-- Pointwise equivalence between the target measure `\Psi(s)` and the composite Lyapunov
functional `V_{tot}(s)` at any `s ≥ 0` with `0 ≤ l s ≤ l_bar`. -/
theorem closedLoopLyapunov_sandwich_at (p : AxonParams)
    {P_obs P_ctrl : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_obs : P_obs.PosDef) (hP_ctrl : P_ctrl.PosDef)
    {c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ l_bar : ℝ}
    (hc₁ : 0 < c₁) (hd₂ : 0 < d₂) (hd₄ : 0 < d₄)
    (hgamma₁ : 0 < gamma₁) (hgamma₂ : 0 < gamma₂)
    {l : ℝ → ℝ} {w_hat w_tilde : ℝ → ℝ → ℝ} {X_hat X_tilde : ℝ → Fin 2 → ℝ}
    (hw_tilde_reg : IsMovingDomainReg w_tilde l)
    (hw_hat_reg : IsMovingDomainReg w_hat l)
    (hbcL_tilde : ∀ s ≥ 0, w_tilde (l s) s = dotProduct (plantH p) (X_tilde s))
    (hbcL_hat : ∀ s ≥ 0, w_hat (l s) s = 0)
    {s : ℝ} (hs : 0 ≤ s) (hl_nn : 0 ≤ l s) (hl_le : l s ≤ l_bar) :
    let p_obs_min := hP_obs.isHermitian.minEigenvalue
    let p_obs_max := hP_obs.isHermitian.maxEigenvalue
    let p_ctrl_min := hP_ctrl.isHermitian.minEigenvalue
    let p_ctrl_max := hP_ctrl.isHermitian.maxEigenvalue
    let H_sq := ∑ i : Fin 2, plantH p i ^ 2
    let c_obs_low := min ((1 / 2 : ℝ) * d₁) (min (1 / 2 : ℝ) (d₂ * p_obs_min))
    let c_obs_high := max ((1 / 2 : ℝ) * d₁)
      (max ((1 / 2 : ℝ) + gamma₁ * l_bar) (d₂ * p_obs_max + gamma₁ * H_sq))
    let c_hat_low := min ((1 / 2 : ℝ) * d₃) (min (1 / 2 : ℝ) (d₄ * p_ctrl_min))
    let c_hat_high := max ((1 / 2 : ℝ) * d₃)
      (max ((1 / 2 : ℝ) + (gamma₂ / 2) * l_bar) (d₄ * p_ctrl_max))
    let m_low := min (c₁ * c_obs_low) c_hat_low
    let m_high := max (c₁ * c_obs_high) c_hat_high
    m_low * closedLoopTargetMeasure l w_hat X_hat w_tilde X_tilde s ≤
      closedLoopLyapunov P_obs P_ctrl c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ l
        w_tilde w_hat X_tilde X_hat s ∧
    closedLoopLyapunov P_obs P_ctrl c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ l
      w_tilde w_hat X_tilde X_hat s ≤
      m_high * closedLoopTargetMeasure l w_hat X_hat w_tilde X_tilde s := by
  intro p_obs_min p_obs_max p_ctrl_min p_ctrl_max H_sq
    c_obs_low c_obs_high c_hat_low c_hat_high m_low m_high
  have hobs := observerLyapunov_sandwich_at p hP_obs (d₁ := d₁) hd₂ hgamma₁ hw_tilde_reg
    hbcL_tilde hs hl_nn hl_le
  set Ψ_obs := spatialH1NormSq (fun x ↦ w_tilde x s) (l s) + ∑ i : Fin 2, X_tilde s i ^ 2
  set Ψ_hat := spatialH1NormSq (fun x ↦ w_hat x s) (l s) + ∑ i : Fin 2, X_hat s i ^ 2
  have hΨ_obs_nn : 0 ≤ Ψ_obs :=
    add_nonneg (spatialH1NormSq_nonneg hl_nn) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hΨ_hat_nn : 0 ≤ Ψ_hat :=
    add_nonneg (spatialH1NormSq_nonneg hl_nn) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hwh_sp := spatialH1NormSq_eq_spaceDeriv hw_hat_reg hs hl_nn
  rcases hw_hat_reg with ⟨U_h, hU_h, hlU_h, hu1_h, _⟩
  have hp_uhp : ∀ x ∈ Icc (0 : ℝ) (l s), (x, s) ∈ U_h ∩ halfPlanePos := fun x hx ↦
    ⟨hlU_h ⟨hs, hx.1, hx.2⟩, trivial, hs⟩
  set Iwh := ∫ x in (0 : ℝ)..(l s), w_hat x s ^ 2
  set Iwhx := ∫ x in (0 : ℝ)..(l s), spaceDeriv w_hat x s ^ 2
  set Xh_sq := ∑ i : Fin 2, X_hat s i ^ 2
  have hIwh_nn : 0 ≤ Iwh := intervalIntegral.integral_nonneg hl_nn fun _ _ ↦ sq_nonneg _
  have hIwhx_nn : 0 ≤ Iwhx := intervalIntegral.integral_nonneg hl_nn fun _ _ ↦ sq_nonneg _
  have hXh_nn : 0 ≤ Xh_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hwh_sl : ContinuousOn (fun x ↦ w_hat x s) (Icc 0 (l s)) :=
    hu1_h.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ hp_uhp x hx
  have hwhx_sl : ContinuousOn (fun x ↦ spaceDeriv w_hat x s) (Icc 0 (l s)) :=
    (continuousOn_spaceDeriv hU_h hu1_h).comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ hp_uhp x hx
  have hw0_sq : w_hat 0 s ^ 2 ≤ l_bar * Iwhx := by
    have hinc := intervalIntegral.sq_sub_le_sub_mul_integral_deriv_sq hl_nn hwh_sl
      (fun x hx ↦ hasDerivAt_spaceDeriv hU_h hu1_h (hp_uhp x (Ioo_subset_Icc_self hx)))
      (hwhx_sl.intervalIntegrable_of_Icc hl_nn)
      ((hwhx_sl.pow 2).intervalIntegrable_of_Icc hl_nn)
    rw [sub_zero, hbcL_hat s hs, zero_sub, neg_sq] at hinc
    have hlen : l s * Iwhx ≤ l_bar * Iwhx := mul_le_mul_of_nonneg_right hl_le hIwhx_nn
    linarith only [hinc, hlen]
  have hdot_eq : dotProduct (X_hat s) (X_hat s) = Xh_sq := by
    simp only [dotProduct, Xh_sq, Fin.sum_univ_two, sq]
  have hray1 := (hP_ctrl.isHermitian.minEigenvalue_mul_dotProduct_le (X_hat s)).trans_eq'
    (by rw [hdot_eq])
  have hray2 := (hP_ctrl.isHermitian.dotProduct_le_maxEigenvalue_mul (X_hat s)).trans_eq
    (by rw [hdot_eq])
  set V_hat_part : ℝ :=
    (1 / 2 : ℝ) * d₃ * Iwh + (1 / 2 : ℝ) * Iwhx +
      d₄ * dotProduct (X_hat s) (P_ctrl *ᵥ X_hat s) + (gamma₂ / 2) * w_hat 0 s ^ 2
  have hhat_low : c_hat_low * Ψ_hat ≤ V_hat_part := by
    have hc1 : c_hat_low ≤ (1 / 2 : ℝ) * d₃ := min_le_left _ _
    have hc2 : c_hat_low ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hc3 : c_hat_low ≤ d₄ * p_ctrl_min := (min_le_right _ _).trans (min_le_right _ _)
    have h0_nn : 0 ≤ (gamma₂ / 2) * w_hat 0 s ^ 2 := by positivity
    have hP_low : d₄ * p_ctrl_min * Xh_sq ≤ d₄ * dotProduct (X_hat s) (P_ctrl *ᵥ X_hat s) := by
      dsimp only [p_ctrl_min]
      exact (mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left hray1 hd₄.le)
    have hm1 : c_hat_low * Iwh ≤ (1 / 2 : ℝ) * d₃ * Iwh := mul_le_mul_of_nonneg_right hc1 hIwh_nn
    have hm2 : c_hat_low * Iwhx ≤ (1 / 2 : ℝ) * Iwhx := mul_le_mul_of_nonneg_right hc2 hIwhx_nn
    have hm3 : c_hat_low * Xh_sq ≤ d₄ * p_ctrl_min * Xh_sq :=
      mul_le_mul_of_nonneg_right hc3 hXh_nn
    have hΨ_eq : Ψ_hat = Iwh + Iwhx + Xh_sq := by dsimp only [Ψ_hat, Xh_sq]; rw [hwh_sp]
    rw [hΨ_eq]
    dsimp only [V_hat_part]
    nlinarith only [hm1, hm2, hm3, h0_nn, hP_low]
  have hhat_high : V_hat_part ≤ c_hat_high * Ψ_hat := by
    have hc1 : (1 / 2 : ℝ) * d₃ ≤ c_hat_high := le_max_left _ _
    have hc2 : (1 / 2 : ℝ) + (gamma₂ / 2) * l_bar ≤ c_hat_high :=
      le_max_of_le_right (le_max_left _ _)
    have hc3 : d₄ * p_ctrl_max ≤ c_hat_high := le_max_of_le_right (le_max_right _ _)
    have hP_up : d₄ * dotProduct (X_hat s) (P_ctrl *ᵥ X_hat s) ≤ d₄ * p_ctrl_max * Xh_sq := by
      dsimp only [p_ctrl_max]
      exact (mul_le_mul_of_nonneg_left hray2 hd₄.le).trans_eq (mul_assoc _ _ _).symm
    have h0_up : (gamma₂ / 2) * w_hat 0 s ^ 2 ≤ ((gamma₂ / 2) * l_bar) * Iwhx := by
      have hm := mul_le_mul_of_nonneg_left hw0_sq (half_pos hgamma₂).le
      linarith only [hm]
    have hm1 : (1 / 2 : ℝ) * d₃ * Iwh ≤ c_hat_high * Iwh := mul_le_mul_of_nonneg_right hc1 hIwh_nn
    have hm2 : ((1 / 2 : ℝ) + (gamma₂ / 2) * l_bar) * Iwhx ≤ c_hat_high * Iwhx :=
      mul_le_mul_of_nonneg_right hc2 hIwhx_nn
    have hm3 : d₄ * p_ctrl_max * Xh_sq ≤ c_hat_high * Xh_sq :=
      mul_le_mul_of_nonneg_right hc3 hXh_nn
    have hΨ_eq : Ψ_hat = Iwh + Iwhx + Xh_sq := by dsimp only [Ψ_hat, Xh_sq]; rw [hwh_sp]
    rw [hΨ_eq]
    dsimp only [V_hat_part]
    nlinarith only [hm1, hm2, hm3, hP_up, h0_up]
  have hΨ_tot : closedLoopTargetMeasure l w_hat X_hat w_tilde X_tilde s = Ψ_hat + Ψ_obs := by
    rw [closedLoopTargetMeasure_def]; dsimp only [Ψ_hat, Ψ_obs]; ring
  have hV_tot : closedLoopLyapunov P_obs P_ctrl c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ l
      w_tilde w_hat X_tilde X_hat s =
      c₁ * observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde s + V_hat_part := by
    rw [closedLoopLyapunov_def]; dsimp only [V_hat_part, Iwh, Iwhx]; ring
  rw [hΨ_tot, hV_tot]
  refine ⟨?_, ?_⟩
  · have hm1 : m_low * Ψ_obs ≤ c₁ * (c_obs_low * Ψ_obs) := by
      have h1 : m_low ≤ c₁ * c_obs_low := min_le_left _ _
      have h2 := mul_le_mul_of_nonneg_right h1 hΨ_obs_nn
      linarith only [h2]
    have hm2 : c₁ * (c_obs_low * Ψ_obs) ≤
        c₁ * observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde s :=
      mul_le_mul_of_nonneg_left hobs.1 hc₁.le
    have hm3 : m_low * Ψ_hat ≤ c_hat_low * Ψ_hat :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hΨ_hat_nn
    linarith only [hm1, hm2, hm3, hhat_low]
  · have hm1 : c₁ * observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde s ≤
        c₁ * (c_obs_high * Ψ_obs) :=
      mul_le_mul_of_nonneg_left hobs.2 hc₁.le
    have hm2 : c₁ * (c_obs_high * Ψ_obs) ≤ m_high * Ψ_obs := by
      have h1 : c₁ * c_obs_high ≤ m_high := le_max_left _ _
      have h2 := mul_le_mul_of_nonneg_right h1 hΨ_obs_nn
      linarith only [h2]
    have hm3 : c_hat_high * Ψ_hat ≤ m_high * Ψ_hat :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hΨ_hat_nn
    linarith only [hm1, hm2, hm3, hhat_high]

/-- Two-sided equivalence between the target measure `\Psi(t)` and the composite Lyapunov
functional `V_{tot}(t)` along `HasBoundedAxonLength`. -/
theorem closedLoopLyapunov_sandwich (p : AxonParams)
    {P_obs P_ctrl : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_obs : P_obs.PosDef) (hP_ctrl : P_ctrl.PosDef)
    {c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ l_bar : ℝ}
    (hc₁ : 0 < c₁) (hd₂ : 0 < d₂) (hd₄ : 0 < d₄)
    (hgamma₁ : 0 < gamma₁) (hgamma₂ : 0 < gamma₂)
    {l : ℝ → ℝ} {w_hat w_tilde : ℝ → ℝ → ℝ} {X_hat X_tilde : ℝ → Fin 2 → ℝ}
    (hl_len : HasBoundedAxonLength l l_bar)
    (hw_tilde_reg : IsMovingDomainReg w_tilde l)
    (hw_hat_reg : IsMovingDomainReg w_hat l)
    (hbcL_tilde : ∀ s ≥ 0, w_tilde (l s) s = dotProduct (plantH p) (X_tilde s))
    (hbcL_hat : ∀ s ≥ 0, w_hat (l s) s = 0) :
    let p_obs_min := hP_obs.isHermitian.minEigenvalue
    let p_obs_max := hP_obs.isHermitian.maxEigenvalue
    let p_ctrl_min := hP_ctrl.isHermitian.minEigenvalue
    let p_ctrl_max := hP_ctrl.isHermitian.maxEigenvalue
    let H_sq := ∑ i : Fin 2, plantH p i ^ 2
    let c_obs_low := min ((1 / 2 : ℝ) * d₁) (min (1 / 2 : ℝ) (d₂ * p_obs_min))
    let c_obs_high := max ((1 / 2 : ℝ) * d₁)
      (max ((1 / 2 : ℝ) + gamma₁ * l_bar) (d₂ * p_obs_max + gamma₁ * H_sq))
    let c_hat_low := min ((1 / 2 : ℝ) * d₃) (min (1 / 2 : ℝ) (d₄ * p_ctrl_min))
    let c_hat_high := max ((1 / 2 : ℝ) * d₃)
      (max ((1 / 2 : ℝ) + (gamma₂ / 2) * l_bar) (d₄ * p_ctrl_max))
    let m_low := min (c₁ * c_obs_low) c_hat_low
    let m_high := max (c₁ * c_obs_high) c_hat_high
    ∀ s ≥ 0,
      m_low * closedLoopTargetMeasure l w_hat X_hat w_tilde X_tilde s ≤
        closedLoopLyapunov P_obs P_ctrl c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ l
          w_tilde w_hat X_tilde X_hat s ∧
      closedLoopLyapunov P_obs P_ctrl c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ l
        w_tilde w_hat X_tilde X_hat s ≤
        m_high * closedLoopTargetMeasure l w_hat X_hat w_tilde X_tilde s :=
  fun s hs ↦ closedLoopLyapunov_sandwich_at p hP_obs hP_ctrl hc₁ hd₂ hd₄ hgamma₁ hgamma₂
    hw_tilde_reg hw_hat_reg hbcL_tilde hbcL_hat hs (hl_len.2 s hs).1.le (hl_len.2 s hs).2

private lemma spatialH1NormSq_add_le {f g : ℝ → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hf : ContDiffOn ℝ 1 f (Icc 0 L)) (hg : ContDiffOn ℝ 1 g (Icc 0 L)) :
    spatialH1NormSq (fun x ↦ f x + g x) L ≤
      2 * spatialH1NormSq f L + 2 * spatialH1NormSq g L := by
  by_cases hL_eq : L = 0
  · subst hL_eq; simp
  have hL_pos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hL_eq)
  have hae0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := mem_ae_iff.mpr (by simp [measure_singleton])
  have haeL : ∀ᵐ x ∂volume, x ≠ L := mem_ae_iff.mpr (by simp [measure_singleton])
  have hfg : ContDiffOn ℝ 1 (fun x ↦ f x + g x) (Icc 0 L) := hf.add hg
  have hsp_eq : ∀ {h : ℝ → ℝ}, ContDiffOn ℝ 1 h (Icc 0 L) →
      spatialH1NormSq h L = ∫ x in (0 : ℝ)..L, (h x ^ 2 + derivWithin h (Icc 0 L) x ^ 2) := by
    intro h hh
    rw [spatialH1NormSq_def]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae0, haeL] with x hx0 hxL hx
    rw [uIoc_of_le hL0] at hx
    have hx_ioo : x ∈ Ioo 0 L :=
      ⟨lt_of_le_of_ne hx.1.le (Ne.symm hx0), lt_of_le_of_ne hx.2 hxL⟩
    have hd_eq : deriv h x = derivWithin h (Icc 0 L) x :=
      (((hh.differentiableOn one_ne_zero x
        (Ioo_subset_Icc_self hx_ioo)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hx_ioo.1 hx_ioo.2)).deriv
    rw [hd_eq]
  have hdf_cont : ContinuousOn (derivWithin f (Icc 0 L)) (Icc 0 L) :=
    (((show ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) f (Icc 0 L) from hf)).derivWithin
      (uniqueDiffOn_Icc hL_pos) (le_refl _)).continuousOn
  have hdg_cont : ContinuousOn (derivWithin g (Icc 0 L)) (Icc 0 L) :=
    (((show ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) g (Icc 0 L) from hg)).derivWithin
      (uniqueDiffOn_Icc hL_pos) (le_refl _)).continuousOn
  have hdfg_cont : ContinuousOn (derivWithin (fun x ↦ f x + g x) (Icc 0 L)) (Icc 0 L) :=
    (((show ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) (fun x ↦ f x + g x) (Icc 0 L) from
      hfg)).derivWithin (uniqueDiffOn_Icc hL_pos) (le_refl _)).continuousOn
  have hf_int : IntervalIntegrable (fun x ↦ f x ^ 2 + derivWithin f (Icc 0 L) x ^ 2) volume 0 L :=
    ((hf.continuousOn.pow 2).add (hdf_cont.pow 2)).intervalIntegrable_of_Icc hL0
  have hg_int : IntervalIntegrable (fun x ↦ g x ^ 2 + derivWithin g (Icc 0 L) x ^ 2) volume 0 L :=
    ((hg.continuousOn.pow 2).add (hdg_cont.pow 2)).intervalIntegrable_of_Icc hL0
  have hfg_int : IntervalIntegrable
      (fun x ↦ (f x + g x) ^ 2 + derivWithin (fun y ↦ f y + g y) (Icc 0 L) x ^ 2) volume 0 L :=
    ((hfg.continuousOn.pow 2).add (hdfg_cont.pow 2)).intervalIntegrable_of_Icc hL0
  rw [hsp_eq hfg, hsp_eq hf, hsp_eq hg]
  have hmono := intervalIntegral.integral_mono_on hL0 hfg_int
    ((hf_int.const_mul 2).add (hg_int.const_mul 2)) fun x hx ↦ by
      have hdf : HasDerivWithinAt f (derivWithin f (Icc 0 L) x) (Icc 0 L) x :=
        (hf.differentiableOn one_ne_zero x hx).hasDerivWithinAt
      have hdg : HasDerivWithinAt g (derivWithin g (Icc 0 L) x) (Icc 0 L) x :=
        (hg.differentiableOn one_ne_zero x hx).hasDerivWithinAt
      have hd_sum : derivWithin (fun y ↦ f y + g y) (Icc 0 L) x =
          derivWithin f (Icc 0 L) x + derivWithin g (Icc 0 L) x :=
        (hdf.fun_add hdg).derivWithin (uniqueDiffOn_Icc hL_pos x hx)
      rw [hd_sum]
      nlinarith [sq_nonneg (f x - g x),
        sq_nonneg (derivWithin f (Icc 0 L) x - derivWithin g (Icc 0 L) x)]
  rw [intervalIntegral.integral_add (hf_int.const_mul 2) (hg_int.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  exact hmono

private lemma spatialH1NormSq_sub_le {f g : ℝ → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hf : ContDiffOn ℝ 1 f (Icc 0 L)) (hg : ContDiffOn ℝ 1 g (Icc 0 L)) :
    spatialH1NormSq (fun x ↦ f x - g x) L ≤
      2 * spatialH1NormSq f L + 2 * spatialH1NormSq g L := by
  have hg_eq : spatialH1NormSq (fun x ↦ -g x) L = spatialH1NormSq g L := by
    rw [spatialH1NormSq_def, spatialH1NormSq_def]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hd : deriv (fun y ↦ -g y) x = -deriv g x := by simp
    rw [hd]; ring
  simpa only [sub_eq_add_neg, hg_eq] using spatialH1NormSq_add_le hL0 hf hg.neg

/-- Two-sided spatial `H¹` plus Euclidean squared-norm equivalence between the original
closed-loop states `\Phi(t)` and the backstepping target states `\Psi(t)`. -/
theorem closedLoopMeasure_equiv (p : AxonParams) (lam gamma₁ k₁ k₂ l_bar : ℝ) :
    ∃ n_low n_high : ℝ, 0 < n_low ∧ 0 < n_high ∧
      ∀ {l : ℝ → ℝ} {u u_hat : ℝ → ℝ → ℝ} {X X_hat : ℝ → Fin 2 → ℝ} {t : ℝ},
        0 ≤ l t → l t ≤ l_bar →
        ContDiffOn ℝ 1 (fun x ↦ u x t) (Icc 0 (l t)) →
        ContDiffOn ℝ 1 (fun x ↦ u_hat x t) (Icc 0 (l t)) →
        let w_hat := controllerBkstFwd p k₁ k₂ l u_hat X_hat
        let w_tilde := observerBkstFwd p lam gamma₁ l (fun x s ↦ u x s - u_hat x s)
        let X_tilde := fun s ↦ X s - X_hat s
        n_low * closedLoopMeasure l u X u_hat X_hat t ≤
          closedLoopTargetMeasure l w_hat X_hat w_tilde X_tilde t ∧
        closedLoopTargetMeasure l w_hat X_hat w_tilde X_tilde t ≤
          n_high * closedLoopMeasure l u X u_hat X_hat t := by
  obtain ⟨C_obs_fwd, C_obs_inv, hC_obs_fwd, hC_obs_inv, hobs_eq⟩ :=
    observer_spatialH1NormSq_equiv p lam gamma₁ l_bar
  obtain ⟨C_ctrl_fwd, C_ctrl_inv, hC_ctrl_fwd, hC_ctrl_inv, hctrl_eq⟩ :=
    controller_spatialH1NormSq_equiv p k₁ k₂ l_bar
  let K_fwd : ℝ := max (max 1 C_obs_fwd) C_ctrl_fwd
  let K_inv : ℝ := max (max 1 C_obs_inv) C_ctrl_inv
  have hK_fwd_ge1 : 1 ≤ K_fwd := (le_max_left _ _).trans (le_max_left _ _)
  have hK_inv_ge1 : 1 ≤ K_inv := (le_max_left _ _).trans (le_max_left _ _)
  have hK_fwd_pos : 0 < K_fwd := lt_of_lt_of_le zero_lt_one hK_fwd_ge1
  have hK_inv_pos : 0 < K_inv := lt_of_lt_of_le zero_lt_one hK_inv_ge1
  let n_low : ℝ := 1 / (3 * K_inv)
  let n_high : ℝ := 3 * K_fwd
  have hn_low : 0 < n_low := by dsimp [n_low]; positivity
  have hn_high : 0 < n_high := by dsimp [n_high]; positivity
  refine ⟨n_low, n_high, hn_low, hn_high, ?_⟩
  intro l u u_hat X X_hat t hl0 hl_le hu hu_hat w_hat w_tilde X_tilde
  have hut_cd : ContDiffOn ℝ 1 (fun x ↦ u x t - u_hat x t) (Icc 0 (l t)) := hu.sub hu_hat
  have ho := hobs_eq (u_tilde := fun x s ↦ u x s - u_hat x s) hl0 hl_le hut_cd
  have hc := hctrl_eq (X_hat := X_hat) hl0 hl_le hu_hat
  set H_u := spatialH1NormSq (fun x ↦ u x t) (l t)
  set H_uh := spatialH1NormSq (fun x ↦ u_hat x t) (l t)
  set H_ut := spatialH1NormSq (fun x ↦ u x t - u_hat x t) (l t)
  set H_wh := spatialH1NormSq (fun x ↦ w_hat x t) (l t)
  set H_wt := spatialH1NormSq (fun x ↦ w_tilde x t) (l t)
  set X_sq := ∑ i : Fin 2, X t i ^ 2
  set Xh_sq := ∑ i : Fin 2, X_hat t i ^ 2
  set Xt_sq := ∑ i : Fin 2, X_tilde t i ^ 2
  have hHu_nn : 0 ≤ H_u := spatialH1NormSq_nonneg hl0
  have hHuh_nn : 0 ≤ H_uh := spatialH1NormSq_nonneg hl0
  have hHut_nn : 0 ≤ H_ut := spatialH1NormSq_nonneg hl0
  have hHwh_nn : 0 ≤ H_wh := spatialH1NormSq_nonneg hl0
  have hHwt_nn : 0 ≤ H_wt := spatialH1NormSq_nonneg hl0
  have hX_nn : 0 ≤ X_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hXh_nn : 0 ≤ Xh_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hXt_nn : 0 ≤ Xt_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hH_u_le : H_u ≤ 2 * H_ut + 2 * H_uh := by
    have heq : (fun x ↦ u x t) = fun x ↦ (u x t - u_hat x t) + u_hat x t := by
      ext x; ring
    have hadd := spatialH1NormSq_add_le hl0 hut_cd hu_hat
    rw [← heq] at hadd
    exact hadd
  have hH_ut_le : H_ut ≤ 2 * H_u + 2 * H_uh := spatialH1NormSq_sub_le hl0 hu hu_hat
  have hX_le : X_sq ≤ 2 * Xt_sq + 2 * Xh_sq := by
    dsimp only [X_sq, Xt_sq, Xh_sq, X_tilde]
    simp only [Fin.sum_univ_two, Pi.sub_apply]
    nlinarith [sq_nonneg ((X t 0 - X_hat t 0) - X_hat t 0),
      sq_nonneg ((X t 1 - X_hat t 1) - X_hat t 1)]
  have hXt_le : Xt_sq ≤ 2 * X_sq + 2 * Xh_sq := by
    dsimp only [Xt_sq, X_sq, Xh_sq, X_tilde]
    simp only [Fin.sum_univ_two, Pi.sub_apply]
    nlinarith [sq_nonneg (X t 0 + X_hat t 0), sq_nonneg (X t 1 + X_hat t 1)]
  have hΦ_err : closedLoopMeasure l u X u_hat X_hat t ≤
      3 * (H_ut + Xt_sq + H_uh + Xh_sq) := by
    rw [closedLoopMeasure_def]
    dsimp only [H_u, H_uh, X_sq, Xh_sq]
    linarith only [hH_u_le, hX_le, hHut_nn, hHuh_nn, hXt_nn, hXh_nn]
  have herr_Φ : H_ut + Xt_sq + H_uh + Xh_sq ≤
      3 * closedLoopMeasure l u X u_hat X_hat t := by
    rw [closedLoopMeasure_def]
    dsimp only [H_u, H_uh, X_sq, Xh_sq]
    linarith only [hH_ut_le, hXt_le, hHu_nn, hHuh_nn, hX_nn, hXh_nn]
  have hobs_fwd_le : C_obs_fwd ≤ K_fwd := (le_max_right _ _).trans (le_max_left _ _)
  have hctrl_fwd_le : C_ctrl_fwd ≤ K_fwd := le_max_right _ _
  have hobs_inv_le : C_obs_inv ≤ K_inv := (le_max_right _ _).trans (le_max_left _ _)
  have hctrl_inv_le : C_ctrl_inv ≤ K_inv := le_max_right _ _
  have hΨ_err : closedLoopTargetMeasure l w_hat X_hat w_tilde X_tilde t ≤
      K_fwd * (H_ut + Xt_sq + H_uh + Xh_sq) := by
    rw [closedLoopTargetMeasure_def]
    have h1 : H_wt ≤ K_fwd * H_ut :=
      ho.1.trans (mul_le_mul_of_nonneg_right hobs_fwd_le hHut_nn)
    have h2 : H_wh + Xh_sq ≤ K_fwd * (H_uh + Xh_sq) :=
      hc.1.trans (mul_le_mul_of_nonneg_right hctrl_fwd_le (add_nonneg hHuh_nn hXh_nn))
    have h3 : Xt_sq ≤ K_fwd * Xt_sq := le_mul_of_one_le_left hXt_nn hK_fwd_ge1
    dsimp only [H_wh, H_wt, Xh_sq, Xt_sq]
    linarith only [h1, h2, h3]
  have herr_Ψ : H_ut + Xt_sq + H_uh + Xh_sq ≤
      K_inv * closedLoopTargetMeasure l w_hat X_hat w_tilde X_tilde t := by
    rw [closedLoopTargetMeasure_def]
    have h1 : H_ut ≤ K_inv * H_wt :=
      ho.2.trans (mul_le_mul_of_nonneg_right hobs_inv_le hHwt_nn)
    have h2 : H_uh + Xh_sq ≤ K_inv * (H_wh + Xh_sq) :=
      hc.2.trans (mul_le_mul_of_nonneg_right hctrl_inv_le (add_nonneg hHwh_nn hXh_nn))
    have h3 : Xt_sq ≤ K_inv * Xt_sq := le_mul_of_one_le_left hXt_nn hK_inv_ge1
    dsimp only [H_wh, H_wt, Xh_sq, Xt_sq]
    linarith only [h1, h2, h3]
  refine ⟨?_, ?_⟩
  · rw [show n_low * closedLoopMeasure l u X u_hat X_hat t =
        closedLoopMeasure l u X u_hat X_hat t / (3 * K_inv) by dsimp [n_low]; ring,
      div_le_iff₀ (by positivity)]
    calc closedLoopMeasure l u X u_hat X_hat t
        ≤ 3 * (H_ut + Xt_sq + H_uh + Xh_sq) := hΦ_err
      _ ≤ 3 * (K_inv * closedLoopTargetMeasure l w_hat X_hat w_tilde X_tilde t) :=
          mul_le_mul_of_nonneg_left herr_Ψ (by norm_num)
      _ = closedLoopTargetMeasure l w_hat X_hat w_tilde X_tilde t * (3 * K_inv) := by ring
  · calc closedLoopTargetMeasure l w_hat X_hat w_tilde X_tilde t
        ≤ K_fwd * (H_ut + Xt_sq + H_uh + Xh_sq) := hΨ_err
      _ ≤ K_fwd * (3 * closedLoopMeasure l u X u_hat X_hat t) :=
          mul_le_mul_of_nonneg_left herr_Φ hK_fwd_pos.le
      _ = n_high * closedLoopMeasure l u X u_hat X_hat t := by dsimp [n_high]; ring

end ClosedLoopEquivalences

/-! ### 3. Theorem 2 and Non-Vacuity Witness -/

section ClosedLoopExponentialStability

private lemma closedLoop_posDef_one_finTwo : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
  posDef_one_finTwo''

private lemma bernoulli_closedLoop_bootstrap
    {V : ℝ → ℝ} {l : ℝ → ℝ} {α β l_s B_tot : ℝ}
    (hl_s : 0 < l_s) (hα : 0 < α) (hβ : 0 < β) (_ : 0 < B_tot)
    (hB_bar : B_tot ≤ (α / (2 * β)) ^ 2)
    (hl_cont : ContinuousOn l (Set.Ici 0))
    (hV_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ l t → 0 ≤ V t)
    (hV_cont : ∀ {T : ℝ}, 0 ≤ T → (∀ s ∈ Icc (0 : ℝ) T, 0 ≤ l s) → ContinuousOn V (Icc 0 T))
    (hl_bound : ∀ t ≥ 0, 0 ≤ l t → V t ≤ B_tot → l_s / 2 < l t ∧ l t < (3 / 2 : ℝ) * l_s)
    (hV_ineq : ∀ {t : ℝ}, 0 ≤ t → 0 < l t → l t ≤ (3 / 2 : ℝ) * l_s → V t ≤ B_tot →
      ∃ V' : ℝ, HasDerivWithinAt V V' (Set.Ici 0) t ∧
        V' ≤ -α * V t + β * Real.rpow (V t) (3 / 2 : ℝ))
    (hl0_pos : 0 ≤ l 0) (hV0_lt : V 0 < B_tot) :
    (∀ t ≥ 0, V t ≤ B_tot) ∧
    (∀ t ≥ 0, 0 < l t ∧ l t ≤ (3 / 2 : ℝ) * l_s) ∧
    (∀ t ≥ 0, V t ≤ V 0 * Real.exp (-(α / 2) * t)) := by
  let L_lo : ℝ := l_s / 2
  let L_hi : ℝ := (3 / 2 : ℝ) * l_s
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ (B_tot ≤ V s ∨ l s ≤ L_lo ∨ L_hi ≤ l s)}
  have hL_lo_pos : 0 < L_lo := half_pos hl_s
  have hgood_V_deriv : ∀ {t : ℝ}, 0 ≤ t → 0 < l t → l t ≤ L_hi → V t ≤ B_tot →
      ∃ V' : ℝ, HasDerivWithinAt V V' (Set.Ici t) t ∧ V' ≤ -(α / 2) * V t := by
    intro t ht hl_pos hl_le hV_le
    obtain ⟨V', hVd, hineq⟩ := hV_ineq ht hl_pos hl_le hV_le
    have hVs_nn : 0 ≤ V t := hV_nn ht hl_pos.le
    have hV_le_bar : V t ≤ (α / (2 * β)) ^ 2 := hV_le.trans hB_bar
    have hsqrt_le : Real.sqrt (V t) ≤ α / (2 * β) := by
      have hs1 := Real.sqrt_le_sqrt hV_le_bar
      rwa [Real.sqrt_sq (by positivity)] at hs1
    have hβ_sqrt : β * Real.sqrt (V t) ≤ α / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsqrt_le hβ.le
      have h2 : β * (α / (2 * β)) = α / 2 := by field_simp [hβ.ne']
      linarith only [h1, h2]
    have hmul := mul_le_mul_of_nonneg_right hβ_sqrt hVs_nn
    have hrhs : (α / 2) * V t = α * V t - (α / 2) * V t := by ring
    have hrpow := rpow_three_halves_eq_mul_sqrt' hVs_nn
    rw [hrpow] at hineq
    exact ⟨V', hVd.mono (Ici_subset_Ici.mpr ht), by nlinarith only [hineq, hmul, hrhs]⟩
  have hS_empty : S = ∅ := by
    by_contra hne
    have hne' : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    let T : ℝ := sInf S
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1⟩
    have hT_nn : 0 ≤ T := le_csInf hne' fun _ hs ↦ hs.1
    have hbad_lt : ∀ s ∈ Set.Ico 0 T, V s < B_tot ∧ L_lo < l s ∧ l s < L_hi := fun s hs ↦ by
      by_contra hnot
      have hsS : s ∈ S := ⟨hs.1, by
        rcases le_or_gt B_tot (V s) with hV | hV
        · exact Or.inl hV
        · rcases le_or_gt (l s) L_lo with hlo | hlo
          · exact Or.inr (Or.inl hlo)
          · exact Or.inr (Or.inr (le_of_not_gt fun hhi ↦ hnot ⟨hV, hlo, hhi⟩))⟩
      exact (not_le_of_gt hs.2) (csInf_le hS_bdd hsS)
    have hl_Icc : ∀ s ∈ Icc (0 : ℝ) T, L_lo ≤ l s ∧ l s ≤ L_hi := fun s hs ↦ by
      rcases eq_or_lt_of_le hT_nn with hT0 | hT_pos
      · have hs0 : s = 0 := le_antisymm (hs.2.trans hT0.symm.le) hs.1
        subst hs0
        have hb0 := hl_bound 0 le_rfl hl0_pos hV0_lt.le
        exact ⟨hb0.1.le, hb0.2.le⟩
      · rcases lt_or_eq_of_le hs.2 with hsT | rfl
        · have hb := hbad_lt s ⟨hs.1, hsT⟩
          exact ⟨hb.2.1.le, hb.2.2.le⟩
        · have hcont_l : ContinuousWithinAt l (Ico 0 T) T :=
            (hl_cont T hT_nn).mono Ico_subset_Ici_self
          have hne_nhds : (𝓝[Ico 0 T] T).NeBot := by
            rw [nhdsWithin_Ico_eq_nhdsLT hT_pos]; infer_instance
          exact ⟨ge_of_tendsto hcont_l (eventually_nhdsWithin_of_forall fun r hr ↦
            (hbad_lt r hr).2.1.le),
            le_of_tendsto hcont_l (eventually_nhdsWithin_of_forall fun r hr ↦
            (hbad_lt r hr).2.2.le)⟩
    have hl_Icc_nn : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ l s := fun s hs ↦
      hL_lo_pos.le.trans (hl_Icc s hs).1
    have hT_V : V T < B_tot := by
      rcases eq_or_lt_of_le hT_nn with hT0 | hT_pos
      · rw [← hT0]; exact hV0_lt
      · have hV_Icc : ContinuousOn V (Icc 0 T) := hV_cont hT_nn hl_Icc_nn
        have hdec : ∀ s ∈ Ico 0 T, ∃ V' : ℝ,
            HasDerivWithinAt V V' (Set.Ici s) s ∧ V' ≤ 0 := fun s hs ↦ by
          obtain ⟨V', hVd, hineq⟩ := hgood_V_deriv hs.1 (lt_trans hL_lo_pos (hbad_lt s hs).2.1)
            (hbad_lt s hs).2.2.le (hbad_lt s hs).1.le
          have hV'0 : -(α / 2) * V s ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos hα).le)
              (hV_nn hs.1 (hl_Icc_nn s (Ico_subset_Icc_self hs)))
          exact ⟨V', hVd, hineq.trans hV'0⟩
        classical
        let V' : ℝ → ℝ := fun s ↦
          if hs : s ∈ Ico 0 T then Classical.choose (hdec s hs) else 0
        have hVd' : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
          have heq : V' s = Classical.choose (hdec s hs) := dite_eq_left_of_eq_true (eq_true hs)
          rw [heq]
          exact (Classical.choose_spec (hdec s hs)).1
        have hle' : ∀ s ∈ Ico 0 T, V' s ≤ -(0 : ℝ) * V s := fun s hs ↦ by
          have heq : V' s = Classical.choose (hdec s hs) := dite_eq_left_of_eq_true (eq_true hs)
          rw [heq, neg_zero, zero_mul]
          exact (Classical.choose_spec (hdec s hs)).2
        have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_Icc hVd' hle'
          ⟨hT_nn, le_rfl⟩
        simp only [sub_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] at hgron
        exact hgron.trans_lt hV0_lt
    have hT_l_bd := hl_bound T hT_nn (hl_Icc_nn T ⟨hT_nn, le_rfl⟩) hT_V.le
    have hcont_l : ContinuousWithinAt l (Ici T) T :=
      (hl_cont T hT_nn).mono (Ici_subset_Ici.mpr hT_nn)
    have hl_nhds : ∀ᶠ s in 𝓝[Ici T] T, L_lo < l s ∧ l s < L_hi :=
      (hcont_l.eventually (Ioi_mem_nhds hT_l_bd.1)).and
        (hcont_l.eventually (Iio_mem_nhds hT_l_bd.2))
    obtain ⟨δ₁, hδ₁_pos, hδ₁_l⟩ := Metric.mem_nhdsWithin_iff.mp hl_nhds
    have hIcc_pos : ∀ s ∈ Icc 0 (T + δ₁ / 2), 0 ≤ l s := fun s hs ↦ by
      rcases le_or_gt s T with hsT | hsT
      · exact hl_Icc_nn s ⟨hs.1, hsT⟩
      · have hdist : s ∈ Metric.ball T δ₁ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hsT)]
          linarith [hs.2, hδ₁_pos]
        exact hL_lo_pos.le.trans (hδ₁_l ⟨hdist, hsT.le⟩).1.le
    have hV_Icc2 : ContinuousOn V (Icc 0 (T + δ₁ / 2)) :=
      hV_cont (by linarith [hT_nn, hδ₁_pos]) hIcc_pos
    have hV_nhds : ∀ᶠ s in 𝓝[Icc T (T + δ₁ / 2)] T, V s < B_tot :=
      ((hV_Icc2 T ⟨hT_nn, by linarith [hδ₁_pos]⟩).mono
        (Icc_subset_Icc_left hT_nn)).eventually (Iio_mem_nhds hT_V)
    obtain ⟨δ₂, hδ₂_pos, hδ₂_V⟩ := Metric.mem_nhdsWithin_iff.mp hV_nhds
    let η : ℝ := min (δ₁ / 2) δ₂
    have hη : 0 < η := lt_min (half_pos hδ₁_pos) hδ₂_pos
    obtain ⟨s, hsS, hs_lt⟩ := exists_lt_of_csInf_lt hne' (by linarith [hη] : T < T + η)
    have hsT : T ≤ s := csInf_le hS_bdd hsS
    have hs_ball1 : s ∈ Metric.ball T δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsT)]
      linarith [hs_lt, min_le_left (δ₁ / 2) δ₂, hδ₁_pos]
    have hs_l := hδ₁_l ⟨hs_ball1, hsT⟩
    have hs_ball2 : s ∈ Metric.ball T δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsT)]
      linarith [hs_lt, min_le_right (δ₁ / 2) δ₂]
    have hs_V : V s < B_tot :=
      hδ₂_V ⟨hs_ball2, hsT, by linarith [hs_lt, min_le_left (δ₁ / 2) δ₂]⟩
    rcases hsS.2 with hV | hlo | hhi
    · exact (not_le_of_gt hs_V) hV
    · exact (not_lt_of_ge hlo) hs_l.1
    · exact (not_lt_of_ge hhi) hs_l.2
  have hS_none : ∀ t ≥ 0, V t < B_tot ∧ L_lo < l t ∧ l t < L_hi := fun t ht ↦ by
    by_contra hnot
    have htS : t ∈ S := ⟨ht, by
      rcases le_or_gt B_tot (V t) with hV | hV
      · exact Or.inl hV
      · rcases le_or_gt (l t) L_lo with hlo | hlo
        · exact Or.inr (Or.inl hlo)
        · exact Or.inr (Or.inr (le_of_not_gt fun hhi ↦ hnot ⟨hV, hlo, hhi⟩))⟩
    rw [hS_empty] at htS
    exact htS
  have hV_le : ∀ t ≥ 0, V t ≤ B_tot := fun t ht ↦ (hS_none t ht).1.le
  have hl_bounds : ∀ t ≥ 0, 0 < l t ∧ l t ≤ L_hi := fun t ht ↦
    ⟨lt_trans hL_lo_pos (hS_none t ht).2.1, (hS_none t ht).2.2.le⟩
  have hdec_all : ∀ t ≥ 0, ∃ V' : ℝ,
      HasDerivWithinAt V V' (Set.Ici t) t ∧ V' ≤ -(α / 2) * V t := fun t ht ↦
    hgood_V_deriv ht (hl_bounds t ht).1 (hl_bounds t ht).2 (hV_le t ht)
  classical
  let V' : ℝ → ℝ := fun t ↦ if ht : 0 ≤ t then Classical.choose (hdec_all t ht) else 0
  have hV_exp : ∀ t ≥ 0, V t ≤ V 0 * Real.exp (-(α / 2) * t) := fun t ht ↦ by
    have hV_cont_all : ContinuousOn V (Set.Ici 0) := fun r (hr : 0 ≤ r) ↦ by
      have hIcc := hV_cont (by linarith [hr] : 0 ≤ r + 1)
        (fun s hs ↦ (hl_bounds s hs.1).1.le)
      exact (hIcc r ⟨hr, by linarith⟩).mono_of_mem_nhdsWithin
        (Metric.mem_nhdsWithin_iff.mpr ⟨1, zero_lt_one, fun s hs ↦
          ⟨hs.2, by linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hs.1)).2]⟩⟩)
    have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V' := V') (lam := α / 2) hV_cont_all
      (fun s (hs : 0 ≤ s) ↦ by
        have heq : V' s = Classical.choose (hdec_all s hs) := dite_eq_left_of_eq_true (eq_true hs)
        rw [heq]
        exact (Classical.choose_spec (hdec_all s hs)).1)
      (fun s (hs : 0 ≤ s) ↦ by
        have heq : V' s = Classical.choose (hdec_all s hs) := dite_eq_left_of_eq_true (eq_true hs)
        rw [heq]
        exact (Classical.choose_spec (hdec_all s hs)).2) ht
    simpa only [sub_zero] using hgron
  exact ⟨hV_le, hl_bounds, hV_exp⟩

private lemma continuousOn_closedLoopLyapunov_Icc
    {P_obs P_ctrl : Matrix (Fin 2) (Fin 2) ℝ}
    {c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ : ℝ} {l : ℝ → ℝ} {w_tilde w_hat : ℝ → ℝ → ℝ}
    {X_tilde X_hat : ℝ → Fin 2 → ℝ}
    (hw_tilde : IsMovingDomainReg w_tilde l) (hw_hat : IsMovingDomainReg w_hat l)
    (hl_cont : ContinuousOn l (Set.Ici 0))
    (hXt_cont : ContinuousOn X_tilde (Set.Ici 0))
    (hXh_cont : ContinuousOn X_hat (Set.Ici 0))
    {T : ℝ} (hl_Icc : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ l s) :
    ContinuousOn
      (closedLoopLyapunov P_obs P_ctrl c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ l
        w_tilde w_hat X_tilde X_hat)
      (Icc 0 T) := by
  have hL2_cont : ∀ w : ℝ → ℝ → ℝ, IsMovingDomainReg w l →
      ContinuousOn (fun s ↦ ∫ x in (0 : ℝ)..(l s), w x s ^ 2) (Icc 0 T) := by
    intro w hw s₀ hs₀
    rcases hw with ⟨U, hU, hlU, hu1, _⟩
    obtain ⟨A, B, t₁, t₂, hA, hB, _, hs₀_mem, ht_sub, ht_nhd, hrect, hl_maps⟩ :=
      exists_moving_rect_Ici hU hlU hl_cont hs₀.1 (hl_Icc s₀ hs₀)
    have hF : ContinuousOn (Function.uncurry fun x s ↦ w x s ^ 2) (Icc A B ×ˢ Icc t₁ t₂) :=
      (hu1.continuousOn.mono hrect).pow 2
    have h0_mem : (0 : ℝ) ∈ Icc A B := ⟨hA.le, (hl_Icc s₀ hs₀).trans hB.le⟩
    have hcont_loc : ContinuousOn (fun s ↦ ∫ x in (0 : ℝ)..(l s), w x s ^ 2) (Icc t₁ t₂) :=
      intervalIntegral.continuousOn_integral_upper_of_continuousOn hF h0_mem
        (hl_cont.mono ht_sub) hl_maps
    exact ((hcont_loc s₀ hs₀_mem).mono_of_mem_nhdsWithin ht_nhd).mono Icc_subset_Ici_self
  have hH1_cont : ∀ w : ℝ → ℝ → ℝ, IsMovingDomainReg w l →
      ContinuousOn (fun s ↦ ∫ x in (0 : ℝ)..(l s), spaceDeriv w x s ^ 2) (Icc 0 T) := by
    intro w hw s₀ hs₀
    rcases hw with ⟨U, hU, hlU, hu1, _⟩
    obtain ⟨A, B, t₁, t₂, hA, hB, _, hs₀_mem, ht_sub, ht_nhd, hrect, hl_maps⟩ :=
      exists_moving_rect_Ici hU hlU hl_cont hs₀.1 (hl_Icc s₀ hs₀)
    have hF : ContinuousOn (Function.uncurry fun x s ↦ spaceDeriv w x s ^ 2)
        (Icc A B ×ˢ Icc t₁ t₂) :=
      ((continuousOn_spaceDeriv hU hu1).mono hrect).pow 2
    have h0_mem : (0 : ℝ) ∈ Icc A B := ⟨hA.le, (hl_Icc s₀ hs₀).trans hB.le⟩
    have hcont_loc : ContinuousOn (fun s ↦ ∫ x in (0 : ℝ)..(l s), spaceDeriv w x s ^ 2)
        (Icc t₁ t₂) :=
      intervalIntegral.continuousOn_integral_upper_of_continuousOn hF h0_mem
        (hl_cont.mono ht_sub) hl_maps
    exact ((hcont_loc s₀ hs₀_mem).mono_of_mem_nhdsWithin ht_nhd).mono Icc_subset_Ici_self
  have h0_cont : ∀ w : ℝ → ℝ → ℝ, IsMovingDomainReg w l →
      ContinuousOn (fun s ↦ w 0 s ^ 2) (Icc 0 T) := by
    intro w hw s₀ hs₀
    rcases hw with ⟨U, hU, hlU, hu1, _⟩
    have hpt : (0, s₀) ∈ U ∩ halfPlanePos := ⟨hlU ⟨hs₀.1, le_rfl, hl_Icc s₀ hs₀⟩, trivial, hs₀.1⟩
    have hd := hasDerivWithinAt_timeDeriv hU hu1 hpt
    exact (hd.continuousWithinAt.mono Icc_subset_Ici_self).pow 2
  have hquad_cont : ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) {X : ℝ → Fin 2 → ℝ},
      ContinuousOn X (Set.Ici 0) →
      ContinuousOn (fun s ↦ dotProduct (X s) (P *ᵥ X s)) (Icc 0 T) := by
    intro P X hX
    have hXc : ContinuousOn X (Icc 0 T) := hX.mono Icc_subset_Ici_self
    have heq : (fun s ↦ dotProduct (X s) (P *ᵥ X s)) = fun s ↦
        X s 0 * (P 0 0 * X s 0 + P 0 1 * X s 1) +
        X s 1 * (P 1 0 * X s 0 + P 1 1 * X s 1) := by
      ext s; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [heq]
    have h0 := (continuousOn_pi.mp hXc) 0
    have h1 := (continuousOn_pi.mp hXc) 1
    exact (h0.mul ((continuousOn_const.mul h0).add (continuousOn_const.mul h1))).add
      (h1.mul ((continuousOn_const.mul h0).add (continuousOn_const.mul h1)))
  have heq_fun : closedLoopLyapunov P_obs P_ctrl c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ l
      w_tilde w_hat X_tilde X_hat = fun s ↦
      c₁ * ((1 / 2 : ℝ) * d₁ * (∫ x in (0 : ℝ)..(l s), w_tilde x s ^ 2) +
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(l s), spaceDeriv w_tilde x s ^ 2) +
        d₂ * dotProduct (X_tilde s) (P_obs *ᵥ X_tilde s) +
        (gamma₁ / 2) * w_tilde 0 s ^ 2) +
      (1 / 2 : ℝ) * d₃ * (∫ x in (0 : ℝ)..(l s), w_hat x s ^ 2) +
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(l s), spaceDeriv w_hat x s ^ 2) +
      d₄ * dotProduct (X_hat s) (P_ctrl *ᵥ X_hat s) +
      (gamma₂ / 2) * w_hat 0 s ^ 2 := by
    ext s; rw [closedLoopLyapunov_def, observerLyapunov_def]
  rw [heq_fun]
  have hc1 := (continuousOn_const (c := c₁)).mul
    (((((continuousOn_const (c := (1 / 2 : ℝ) * d₁)).mul (hL2_cont w_tilde hw_tilde)).add
      ((continuousOn_const (c := (1 / 2 : ℝ))).mul (hH1_cont w_tilde hw_tilde))).add
      ((continuousOn_const (c := d₂)).mul (hquad_cont P_obs hXt_cont))).add
      ((continuousOn_const (c := gamma₁ / 2)).mul (h0_cont w_tilde hw_tilde)))
  exact (((hc1.add ((continuousOn_const (c := (1 / 2 : ℝ) * d₃)).mul
    (hL2_cont w_hat hw_hat))).add
    ((continuousOn_const (c := (1 / 2 : ℝ))).mul (hH1_cont w_hat hw_hat))).add
    ((continuousOn_const (c := d₄)).mul (hquad_cont P_ctrl hXh_cont))).add
    ((continuousOn_const (c := gamma₂ / 2)).mul (h0_cont w_hat hw_hat))

/-- Hurwitz-parameterized local exponential stability of the closed-loop output-feedback system
without global a priori `HasBoundedAxonLength` or
`HasBoundedGrowthSpeed` hypotheses: small `closedLoopMeasure l u X u_hat X_hat 0 < M_bar` together
with `0 ≤ l 0` and `l t = p.l_s + X t 1` (`\eqref{eqn:sys-trans3}`) enforces
`0 < l t ≤ (3 / 2) * p.l_s` and `|\dot{l}(t)| ≤ v_bar` dynamically for all `t ≥ 0` via the
Bernoulli barrier. -/
theorem closedLoop_exponential_stability_of_hurwitz (p : AxonParams)
    {lam gamma₁ gamma₂ l₁ l₂ k₁ k₂ : ℝ}
    (hlam : 0 < lam) (hgamma₁ : p.a / p.D ≤ gamma₁) (hgamma₂ : p.a / p.D ≤ gamma₂)
    (hobs_hurwitz : (observerErrorMat p l₁ l₂).IsHurwitzStable)
    (hctrl_hurwitz : (closedLoopMat p k₁ k₂).IsHurwitzStable) :
    ∃ M_bar ζ κ : ℝ, 0 < M_bar ∧ 0 < ζ ∧ 0 < κ ∧
      ∀ {l : ℝ → ℝ} {u u_hat : ℝ → ℝ → ℝ} {X X_hat : ℝ → Fin 2 → ℝ},
        0 ≤ l 0 →
        (∀ t ≥ 0, l t = p.l_s + X t 1) →
        IsLinearizedPlantSol p u X l
          (outputFeedbackControlCorrected p k₁ k₂ gamma₂ u_hat X_hat l) →
        IsObserverSol p u_hat X_hat l
          (outputFeedbackControlCorrected p k₁ k₂ gamma₂ u_hat X_hat l)
          (fun x y ↦ -observerGainP1 p lam gamma₁ x y) l₁ l₂
          (fun t ↦ spaceDeriv u (l t) t) (fun t ↦ dotProduct measC (X t)) →
        closedLoopMeasure l u X u_hat X_hat 0 < M_bar →
        ∀ t ≥ 0,
          closedLoopMeasure l u X u_hat X_hat t ≤
            ζ * closedLoopMeasure l u X u_hat X_hat 0 * Real.exp (-κ * t) := by
  let l_bar : ℝ := (3 / 2 : ℝ) * p.l_s
  have hl_bar : 0 < l_bar := by dsimp [l_bar]; linarith [p.hl_s]
  let v_bar : ℝ := min (p.g / (3 * gamma₂))
    (min (p.D / (8 * l_bar)) ((p.g + lam) / (2 * gamma₁)))
  have hgamma₁_pos : 0 < gamma₁ := lt_of_lt_of_le (div_pos p.ha p.hD) hgamma₁
  have hgamma₂_pos : 0 < gamma₂ := lt_of_lt_of_le (div_pos p.ha p.hD) hgamma₂
  have hv_bar_pos : 0 < v_bar := by
    dsimp [v_bar]
    exact lt_min (div_pos p.hg (mul_pos (by norm_num) hgamma₂_pos))
      (lt_min (div_pos p.hD (mul_pos (by norm_num) hl_bar))
        (div_pos (add_pos p.hg hlam) (mul_pos two_pos hgamma₁_pos)))
  have hv_bar_le : v_bar ≤ min (p.g / (3 * gamma₂))
      (min (p.D / (8 * l_bar)) ((p.g + lam) / (2 * gamma₁))) := le_rfl
  obtain ⟨P_obs, hP_obs_symm, hP_obs_pos, hlyap_obs⟩ :=
    exists_posDef_lyapunov_finTwo hobs_hurwitz closedLoop_posDef_one_finTwo
  obtain ⟨P_ctrl, hP_ctrl_symm, hP_ctrl_pos, hlyap_ctrl⟩ :=
    exists_posDef_lyapunov_finTwo hctrl_hurwitz closedLoop_posDef_one_finTwo
  obtain ⟨c₁, d₁, d₂, d₃, d₄, α, β, hc₁, hd₁, hd₂, hd₃, hd₄, hα, hβ, hber⟩ :=
    closedLoop_lyapunov_bernoulli_at p hl_bar hv_bar_pos.le hv_bar_le hlam hgamma₁ hgamma₂
      hP_obs_symm hP_obs_pos (Q_obs := 1) closedLoop_posDef_one_finTwo hlyap_obs
      hP_ctrl_symm hP_ctrl_pos (Q_ctrl := 1) closedLoop_posDef_one_finTwo hlyap_ctrl
  obtain ⟨n_low, n_high, hn_low, hn_high, hnorm_eq⟩ :=
    closedLoopMeasure_equiv p lam gamma₁ k₁ k₂ l_bar
  let p_obs_min : ℝ := hP_obs_pos.isHermitian.minEigenvalue
  let p_obs_max : ℝ := hP_obs_pos.isHermitian.maxEigenvalue
  let p_ctrl_min : ℝ := hP_ctrl_pos.isHermitian.minEigenvalue
  let p_ctrl_max : ℝ := hP_ctrl_pos.isHermitian.maxEigenvalue
  have hp_obs_min : 0 < p_obs_min := hP_obs_pos.minEigenvalue_pos
  have hp_obs_max : 0 < p_obs_max :=
    hp_obs_min.trans_le hP_obs_pos.isHermitian.minEigenvalue_le_maxEigenvalue
  have hp_ctrl_min : 0 < p_ctrl_min := hP_ctrl_pos.minEigenvalue_pos
  have hp_ctrl_max : 0 < p_ctrl_max :=
    hp_ctrl_min.trans_le hP_ctrl_pos.isHermitian.minEigenvalue_le_maxEigenvalue
  let H_sq : ℝ := ∑ i : Fin 2, plantH p i ^ 2
  have hH_sq_nn : 0 ≤ H_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let c_obs_low : ℝ := min ((1 / 2 : ℝ) * d₁) (min (1 / 2 : ℝ) (d₂ * p_obs_min))
  let c_obs_high : ℝ := max ((1 / 2 : ℝ) * d₁)
    (max ((1 / 2 : ℝ) + gamma₁ * l_bar) (d₂ * p_obs_max + gamma₁ * H_sq))
  let c_hat_low : ℝ := min ((1 / 2 : ℝ) * d₃) (min (1 / 2 : ℝ) (d₄ * p_ctrl_min))
  let c_hat_high : ℝ := max ((1 / 2 : ℝ) * d₃)
    (max ((1 / 2 : ℝ) + (gamma₂ / 2) * l_bar) (d₄ * p_ctrl_max))
  let m_low : ℝ := min (c₁ * c_obs_low) c_hat_low
  let m_high : ℝ := max (c₁ * c_obs_high) c_hat_high
  have hm_low : 0 < m_low := by
    dsimp [m_low, c_obs_low, c_hat_low]
    exact lt_min (mul_pos hc₁ (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hm_high : 0 < m_high := by
    dsimp [m_high, c_obs_high]
    exact lt_of_lt_of_le (mul_pos hc₁ (lt_of_lt_of_le (by positivity) (le_max_left _ _)))
      (le_max_left _ _)
  let C_len : ℝ := Real.sqrt (2 / (c₁ * d₂ * p_obs_min)) +
    Real.sqrt (2 / (d₄ * p_ctrl_min))
  let C_spd : ℝ := p.r_g * C_len
  have hC_len_pos : 0 < C_len := by
    dsimp [C_len]
    exact add_pos
      (Real.sqrt_pos.mpr (div_pos two_pos (mul_pos (mul_pos hc₁ hd₂) hp_obs_min)))
      (Real.sqrt_pos.mpr (div_pos two_pos (mul_pos hd₄ hp_ctrl_min)))
  have hC_spd_pos : 0 < C_spd := mul_pos p.hr_g hC_len_pos
  let B : ℝ := (α / (2 * β)) ^ 2
  let B_len : ℝ := (p.l_s / 3 / C_len) ^ 2
  let B_spd : ℝ := (v_bar / C_spd) ^ 2
  let B_tot : ℝ := min B (min B_len B_spd)
  have hB_tot_pos : 0 < B_tot := by
    have h1 : 0 < B := by dsimp [B]; positivity
    have h2 : 0 < B_len := by
      dsimp [B_len]; exact sq_pos_of_pos (div_pos (by linarith [p.hl_s]) hC_len_pos)
    have h3 : 0 < B_spd := by dsimp [B_spd]; exact sq_pos_of_pos (div_pos hv_bar_pos hC_spd_pos)
    exact lt_min h1 (lt_min h2 h3)
  let M_bar : ℝ := min (B_tot / (m_high * n_high)) ((p.l_s / 3) ^ 2)
  let ζ : ℝ := (m_high * n_high) / (m_low * n_low)
  let κ : ℝ := α / 2
  have hM_bar : 0 < M_bar := by
    dsimp [M_bar]
    exact lt_min (div_pos hB_tot_pos (mul_pos hm_high hn_high))
      (sq_pos_of_pos (by linarith [p.hl_s]))
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hκ : 0 < κ := half_pos hα
  refine ⟨M_bar, ζ, κ, hM_bar, hζ, hκ, ?_⟩
  intro l u u_hat X X_hat hl0_nn hl_state hu hu_hat hΦ₀ t ht
  let l' : ℝ → ℝ := fun s ↦ p.r_g * X s 0
  have hl_deriv : ∀ s ≥ 0, HasDerivWithinAt l (l' s) (Set.Ici 0) s := by
    intro s hs
    have hX1 : HasDerivWithinAt (fun τ ↦ X τ 1)
        ((plantA p *ᵥ X s + spaceDeriv u (l s) s • plantB p) 1) (Set.Ici 0) s := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
          1).hasFDerivAt.comp_hasDerivWithinAt s (hu.2.2.2.2 s hs)
    have hX1_val : (plantA p *ᵥ X s + spaceDeriv u (l s) s • plantB p) 1 = p.r_g * X s 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hX1_val] at hX1
    exact (hX1.const_add p.l_s).congr (fun τ hτ ↦ hl_state τ hτ) (hl_state s hs)
  have hX_cont : ContinuousOn X (Set.Ici 0) := fun s hs ↦ (hu.2.2.2.2 s hs).continuousWithinAt
  have hXh_cont : ContinuousOn X_hat (Set.Ici 0) :=
    fun s hs ↦ (hu_hat.2.2.2.2 s hs).continuousWithinAt
  have hl_cont : ContinuousOn l (Set.Ici 0) := fun s hs ↦ (hl_deriv s hs).continuousWithinAt
  have hl'_cont : ContinuousOn l' (Set.Ici 0) :=
    continuousOn_const.mul ((continuousOn_pi.mp hX_cont) 0)
  have hl0_bounds : p.l_s / 2 < l 0 ∧ l 0 < l_bar := by
    have hX_le : X 0 1 ^ 2 ≤ closedLoopMeasure l u X u_hat X_hat 0 := by
      rw [closedLoopMeasure_def]
      have h1 : 0 ≤ spatialH1NormSq (fun x ↦ u x 0) (l 0) := spatialH1NormSq_nonneg hl0_nn
      have h2 : 0 ≤ spatialH1NormSq (fun x ↦ u_hat x 0) (l 0) := spatialH1NormSq_nonneg hl0_nn
      have h3 : 0 ≤ ∑ i : Fin 2, X_hat 0 i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hX0 : X 0 1 ^ 2 ≤ ∑ i : Fin 2, X 0 i ^ 2 := by
        rw [Fin.sum_univ_two]; linarith only [sq_nonneg (X 0 0)]
      linarith only [h1, h2, h3, hX0]
    have hM_le : M_bar ≤ (p.l_s / 3) ^ 2 := min_le_right _ _
    have hX0_sq : X 0 1 ^ 2 < (p.l_s / 3) ^ 2 := hX_le.trans_lt (hΦ₀.trans_le hM_le)
    have hX0_abs : |X 0 1| < p.l_s / 3 := by
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hX0_sq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by linarith [p.hl_s])] at h1
    have hlo : l 0 = p.l_s + X 0 1 := hl_state 0 le_rfl
    have hbd := abs_lt.mp hX0_abs
    dsimp only [l_bar]
    exact ⟨by linarith [p.hl_s, hbd.1], by linarith [p.hl_s, hbd.2]⟩
  let u_tilde : ℝ → ℝ → ℝ := fun x s ↦ u x s - u_hat x s
  let X_tilde : ℝ → Fin 2 → ℝ := fun s ↦ X s - X_hat s
  let w_tilde := observerBkstFwd p lam gamma₁ l u_tilde
  let w_hat := controllerBkstFwd p k₁ k₂ l u_hat X_hat
  let V : ℝ → ℝ :=
    closedLoopLyapunov P_obs P_ctrl c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ l w_tilde w_hat X_tilde X_hat
  have hu_reg : IsMovingDomainReg u_tilde l := isMovingDomainReg_sub hu.1 hu_hat.1
  have herr_g : IsObserverErrorSolGuarded p u_tilde X_tilde l
      (fun x y ↦ -(p.D * observerKernelP p lam gamma₁ (x, y))) l₁ l₂ := by
    simpa only [observerGainP1_apply] using isObserverErrorSol_sub_guarded hu hu_hat
  have htar_obs_g : IsObserverTargetSolGuarded p w_tilde X_tilde l l'
      (fun x y ↦ observerKernelQ p lam gamma₁ (x, y)) l₁ l₂ lam gamma₁ :=
    isObserverTargetSol_guarded p herr_g hl_deriv hl'_cont
  have hXt_cont : ContinuousOn X_tilde (Set.Ici 0) :=
    hX_cont.sub hXh_cont
  rcases hu.1 with ⟨U₁, hU₁, hlU₁, hu1, _⟩
  have hl_ext_cont : ∃ g : ℝ → ℝ, Continuous g ∧ Set.EqOn g l (Set.Ici 0) :=
    ⟨fun s ↦ l (max 0 s),
      hl_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _,
      fun s hs ↦ by simp [max_eq_right hs]⟩
  obtain ⟨l_ext, hl_ext_cont', hl_ext_eq⟩ := hl_ext_cont
  let W_t : Set ℝ := {s : ℝ | (l_ext s, s) ∈ U₁}
  have hW_open : IsOpen W_t :=
    hU₁.preimage (hl_ext_cont'.prodMk continuous_id)
  have hl_W : ∀ s ≥ 0, 0 ≤ l s → s ∈ W_t := fun s hs hls ↦ by
    change (l_ext s, s) ∈ U₁
    rw [hl_ext_eq hs]
    exact hlU₁ ⟨hs, hls, le_rfl⟩
  have hu_diff : ∀ s ≥ 0, 0 ≤ l s → DifferentiableAt ℝ (fun x ↦ u x s) (l s) :=
    fun s hs hls ↦ (hasDerivAt_spaceDeriv hU₁ hu1
      ⟨hlU₁ ⟨hs, hls, le_rfl⟩, trivial, hs⟩).differentiableAt
  have hy₁_cont : ContinuousOn (fun s ↦ spaceDeriv u (l s) s) (W_t ∩ Set.Ici 0) := by
    have hcont_ext : ContinuousOn (fun s ↦ spaceDeriv u (l_ext s) s) (W_t ∩ Set.Ici 0) :=
      (continuousOn_spaceDeriv hU₁ hu1).comp (hl_ext_cont'.continuousOn.prodMk continuousOn_id)
        fun s hs ↦ ⟨hs.1, trivial, hs.2⟩
    exact hcont_ext.congr fun s hs ↦ by
      change spaceDeriv u (l s) s = spaceDeriv u (l_ext s) s
      rw [hl_ext_eq hs.2]
  have hp₁_int : ∀ s ≥ 0, 0 ≤ l s →
      IntervalIntegrable (fun x ↦ -(p.D * observerKernelP p lam gamma₁ (x, l s)))
        volume 0 (l s) := fun s _ _ ↦
    (((contDiff_observerKernelP p lam gamma₁).continuous.comp
      (continuous_id.prodMk continuous_const)).const_mul p.D).neg.intervalIntegrable 0 (l s)
  have htar_ctrl_g : IsControllerTargetSolGuarded p w_hat X_hat u_tilde X_tilde l l'
      (controllerKernelKCorrected p k₁ k₂)
      (fun x y ↦ -(p.D * observerKernelP p lam gamma₁ (x, y)))
      (controllerPhiCorrected p k₁ k₂) k₁ k₂ l₁ l₂ gamma₂ := by
    simpa only [observerGainP1_apply] using
      isControllerTargetSol_guarded p hW_open hl_W hu_hat hl_deriv hl'_cont
        hu_diff hy₁_cont hX_cont hp₁_int
  have htar_ctrl' := (isControllerTargetSolGuarded_iff p w_hat X_hat u_tilde X_tilde l l'
    (controllerKernelKCorrected p k₁ k₂)
    (fun x y ↦ -(p.D * observerKernelP p lam gamma₁ (x, y)))
    (controllerPhiCorrected p k₁ k₂) k₁ k₂ l₁ l₂ gamma₂).mp htar_ctrl_g
  have htar_obs' := (isObserverTargetSolGuarded_iff p w_tilde X_tilde l l'
    (fun x y ↦ observerKernelQ p lam gamma₁ (x, y)) l₁ l₂ lam gamma₁).mp htar_obs_g
  have hw_tilde_reg : IsMovingDomainReg w_tilde l := htar_obs'.1
  have hbcL_tilde : ∀ s ≥ 0, w_tilde (l s) s = dotProduct (plantH p) (X_tilde s) :=
    htar_obs'.2.2.2.1
  have hw_hat_reg : IsMovingDomainReg w_hat l := htar_ctrl'.1
  have hbcL_hat : ∀ s ≥ 0, w_hat (l s) s = 0 := htar_ctrl'.2.2.2.1
  have hV_nn : ∀ {s : ℝ}, 0 ≤ s → 0 ≤ l s → 0 ≤ V s := fun {_} _ hls ↦
    closedLoopLyapunov_nonneg hP_obs_pos hP_ctrl_pos hc₁.le hd₁.le hd₂.le hd₃.le hd₄.le
      hgamma₁_pos.le hgamma₂_pos.le hls w_tilde w_hat X_tilde X_hat
  have hV_cont : ∀ {T : ℝ}, 0 ≤ T → (∀ s ∈ Icc (0 : ℝ) T, 0 ≤ l s) → ContinuousOn V (Icc 0 T) :=
    fun {_} _ hl_Icc ↦ continuousOn_closedLoopLyapunov_Icc hw_tilde_reg hw_hat_reg hl_cont
      hXt_cont hXh_cont hl_Icc
  have hXt_Xh_sq : ∀ {s : ℝ}, 0 ≤ s → 0 ≤ l s →
      (∑ i : Fin 2, X_tilde s i ^ 2 ≤ (1 / (c₁ * d₂ * p_obs_min)) * V s) ∧
      (∑ i : Fin 2, X_hat s i ^ 2 ≤ (1 / (d₄ * p_ctrl_min)) * V s) := by
    intro s _ hls
    set Xt_sq : ℝ := ∑ i : Fin 2, X_tilde s i ^ 2
    set Xh_sq : ℝ := ∑ i : Fin 2, X_hat s i ^ 2
    have hV_obs_nn : 0 ≤ observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde s :=
      observerLyapunov_nonneg hP_obs_pos hd₁.le hd₂.le hgamma₁_pos.le hls w_tilde X_tilde
    have h1 : 0 ≤ (1 / 2 : ℝ) * d₁ * (∫ x in (0 : ℝ)..(l s), w_tilde x s ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) hd₁.le)
        (intervalIntegral.integral_nonneg hls fun _ _ ↦ sq_nonneg _)
    have h2 : 0 ≤ (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(l s), spaceDeriv w_tilde x s ^ 2) :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hls fun _ _ ↦ sq_nonneg _)
    have h3 : 0 ≤ (gamma₁ / 2) * w_tilde 0 s ^ 2 :=
      mul_nonneg (half_pos hgamma₁_pos).le (sq_nonneg _)
    have h4 : 0 ≤ (1 / 2 : ℝ) * d₃ * (∫ x in (0 : ℝ)..(l s), w_hat x s ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) hd₃.le)
        (intervalIntegral.integral_nonneg hls fun _ _ ↦ sq_nonneg _)
    have h5 : 0 ≤ (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(l s), spaceDeriv w_hat x s ^ 2) :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hls fun _ _ ↦ sq_nonneg _)
    have h6 : 0 ≤ (gamma₂ / 2) * w_hat 0 s ^ 2 :=
      mul_nonneg (half_pos hgamma₂_pos).le (sq_nonneg _)
    have hray_obs : p_obs_min * Xt_sq ≤ dotProduct (X_tilde s) (P_obs *ᵥ X_tilde s) := by
      have h := hP_obs_pos.isHermitian.minEigenvalue_mul_dotProduct_le (X_tilde s)
      have hdot : dotProduct (X_tilde s) (X_tilde s) = Xt_sq := by
        simp [dotProduct, Xt_sq, Fin.sum_univ_two, sq]
      rwa [hdot] at h
    have hray_ctrl : p_ctrl_min * Xh_sq ≤ dotProduct (X_hat s) (P_ctrl *ᵥ X_hat s) := by
      have h := hP_ctrl_pos.isHermitian.minEigenvalue_mul_dotProduct_le (X_hat s)
      have hdot : dotProduct (X_hat s) (X_hat s) = Xh_sq := by
        simp [dotProduct, Xh_sq, Fin.sum_univ_two, sq]
      rwa [hdot] at h
    have hPctrl_nn : 0 ≤ d₄ * dotProduct (X_hat s) (P_ctrl *ᵥ X_hat s) :=
      mul_nonneg hd₄.le (le_trans (mul_nonneg hp_ctrl_min.le
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hray_ctrl)
    refine ⟨?_, ?_⟩
    · rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos (mul_pos hc₁ hd₂) hp_obs_min)]
      have hmul : Xt_sq * (c₁ * d₂ * p_obs_min) ≤
          c₁ * (d₂ * dotProduct (X_tilde s) (P_obs *ᵥ X_tilde s)) := by
        calc Xt_sq * (c₁ * d₂ * p_obs_min)
            = (c₁ * d₂) * (p_obs_min * Xt_sq) := by ring
          _ ≤ (c₁ * d₂) * dotProduct (X_tilde s) (P_obs *ᵥ X_tilde s) :=
              mul_le_mul_of_nonneg_left hray_obs (mul_pos hc₁ hd₂).le
          _ = c₁ * (d₂ * dotProduct (X_tilde s) (P_obs *ᵥ X_tilde s)) := by ring
      dsimp only [V]
      rw [closedLoopLyapunov_def, observerLyapunov_def]
      have h123 : 0 ≤ c₁ * ((1 / 2 : ℝ) * d₁ * (∫ x in (0 : ℝ)..(l s), w_tilde x s ^ 2) +
          (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(l s), spaceDeriv w_tilde x s ^ 2) +
          (gamma₁ / 2) * w_tilde 0 s ^ 2) := mul_nonneg hc₁.le (by linarith only [h1, h2, h3])
      have hexp_eq : c₁ * ((1 / 2 : ℝ) * d₁ * (∫ x in (0 : ℝ)..(l s), w_tilde x s ^ 2) +
          (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(l s), spaceDeriv w_tilde x s ^ 2) +
          d₂ * dotProduct (X_tilde s) (P_obs *ᵥ X_tilde s) +
          (gamma₁ / 2) * w_tilde 0 s ^ 2) =
          c₁ * ((1 / 2 : ℝ) * d₁ * (∫ x in (0 : ℝ)..(l s), w_tilde x s ^ 2) +
            (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(l s), spaceDeriv w_tilde x s ^ 2) +
            (gamma₁ / 2) * w_tilde 0 s ^ 2) +
          c₁ * (d₂ * dotProduct (X_tilde s) (P_obs *ᵥ X_tilde s)) := by ring
      rw [hexp_eq]
      linarith only [hmul, h123, h4, h5, hPctrl_nn, h6]
    · rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos hd₄ hp_ctrl_min)]
      have hmul : Xh_sq * (d₄ * p_ctrl_min) ≤ d₄ * dotProduct (X_hat s) (P_ctrl *ᵥ X_hat s) := by
        calc Xh_sq * (d₄ * p_ctrl_min)
            = d₄ * (p_ctrl_min * Xh_sq) := by ring
          _ ≤ d₄ * dotProduct (X_hat s) (P_ctrl *ᵥ X_hat s) :=
              mul_le_mul_of_nonneg_left hray_ctrl hd₄.le
      dsimp only [V]
      rw [closedLoopLyapunov_def]
      have hobs_c : 0 ≤ c₁ * observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde s :=
        mul_nonneg hc₁.le hV_obs_nn
      linarith only [hmul, hobs_c, h4, h5, h6]
  have hX_V_bound : ∀ {s : ℝ}, 0 ≤ s → 0 ≤ l s →
      |X s 1| ≤ C_len * Real.sqrt (V s) ∧ |l' s| ≤ C_spd * Real.sqrt (V s) := by
    intro s hs hls
    obtain ⟨hXt_le, hXh_le⟩ := hXt_Xh_sq hs hls
    have hV_s_nn : 0 ≤ V s := hV_nn hs hls
    have hsq_le : ∀ {a c : ℝ}, 0 ≤ c → a ^ 2 ≤ c * V s →
        |a| ≤ Real.sqrt c * Real.sqrt (V s) := fun hc ha ↦ by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hc]
      exact Real.sqrt_le_sqrt ha
    have hXt1 : X_tilde s 1 ^ 2 ≤ (2 / (c₁ * d₂ * p_obs_min)) * V s := by
      have h0 : X_tilde s 1 ^ 2 ≤ ∑ i : Fin 2, X_tilde s i ^ 2 := by
        rw [Fin.sum_univ_two]; linarith only [sq_nonneg (X_tilde s 0)]
      have hc_pos : 0 < c₁ * d₂ * p_obs_min := mul_pos (mul_pos hc₁ hd₂) hp_obs_min
      have h12 : (1 / (c₁ * d₂ * p_obs_min)) * V s ≤ (2 / (c₁ * d₂ * p_obs_min)) * V s :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hc_pos.le) hV_s_nn
      linarith only [h0, hXt_le, h12]
    have hXh1 : X_hat s 1 ^ 2 ≤ (2 / (d₄ * p_ctrl_min)) * V s := by
      have h0 : X_hat s 1 ^ 2 ≤ ∑ i : Fin 2, X_hat s i ^ 2 := by
        rw [Fin.sum_univ_two]; linarith only [sq_nonneg (X_hat s 0)]
      have hd_pos : 0 < d₄ * p_ctrl_min := mul_pos hd₄ hp_ctrl_min
      have h12 : (1 / (d₄ * p_ctrl_min)) * V s ≤ (2 / (d₄ * p_ctrl_min)) * V s :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hd_pos.le) hV_s_nn
      linarith only [h0, hXh_le, h12]
    have hXt0 : X_tilde s 0 ^ 2 ≤ (2 / (c₁ * d₂ * p_obs_min)) * V s := by
      have h0 : X_tilde s 0 ^ 2 ≤ ∑ i : Fin 2, X_tilde s i ^ 2 := by
        rw [Fin.sum_univ_two]; linarith only [sq_nonneg (X_tilde s 1)]
      have hc_pos : 0 < c₁ * d₂ * p_obs_min := mul_pos (mul_pos hc₁ hd₂) hp_obs_min
      have h12 : (1 / (c₁ * d₂ * p_obs_min)) * V s ≤ (2 / (c₁ * d₂ * p_obs_min)) * V s :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hc_pos.le) hV_s_nn
      linarith only [h0, hXt_le, h12]
    have hXh0 : X_hat s 0 ^ 2 ≤ (2 / (d₄ * p_ctrl_min)) * V s := by
      have h0 : X_hat s 0 ^ 2 ≤ ∑ i : Fin 2, X_hat s i ^ 2 := by
        rw [Fin.sum_univ_two]; linarith only [sq_nonneg (X_hat s 1)]
      have hd_pos : 0 < d₄ * p_ctrl_min := mul_pos hd₄ hp_ctrl_min
      have h12 : (1 / (d₄ * p_ctrl_min)) * V s ≤ (2 / (d₄ * p_ctrl_min)) * V s :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hd_pos.le) hV_s_nn
      linarith only [h0, hXh_le, h12]
    have hc1_nn : 0 ≤ 2 / (c₁ * d₂ * p_obs_min) := by positivity
    have hc2_nn : 0 ≤ 2 / (d₄ * p_ctrl_min) := by positivity
    have hX1_abs : |X s 1| ≤ C_len * Real.sqrt (V s) := by
      have hsum : X s 1 = X_tilde s 1 + X_hat s 1 := by simp [X_tilde]
      have h1 := hsq_le hc1_nn hXt1
      have h2 := hsq_le hc2_nn hXh1
      rw [hsum]
      calc |X_tilde s 1 + X_hat s 1|
          ≤ |X_tilde s 1| + |X_hat s 1| := abs_add_le _ _
        _ ≤ Real.sqrt (2 / (c₁ * d₂ * p_obs_min)) * Real.sqrt (V s) +
              Real.sqrt (2 / (d₄ * p_ctrl_min)) * Real.sqrt (V s) := add_le_add h1 h2
        _ = C_len * Real.sqrt (V s) := by dsimp [C_len]; ring
    have hX0_abs : |X s 0| ≤ C_len * Real.sqrt (V s) := by
      have hsum : X s 0 = X_tilde s 0 + X_hat s 0 := by simp [X_tilde]
      have h1 := hsq_le hc1_nn hXt0
      have h2 := hsq_le hc2_nn hXh0
      rw [hsum]
      calc |X_tilde s 0 + X_hat s 0|
          ≤ |X_tilde s 0| + |X_hat s 0| := abs_add_le _ _
        _ ≤ Real.sqrt (2 / (c₁ * d₂ * p_obs_min)) * Real.sqrt (V s) +
              Real.sqrt (2 / (d₄ * p_ctrl_min)) * Real.sqrt (V s) := add_le_add h1 h2
        _ = C_len * Real.sqrt (V s) := by dsimp [C_len]; ring
    refine ⟨hX1_abs, ?_⟩
    dsimp only [l', C_spd]
    rw [abs_mul, abs_of_pos p.hr_g]
    exact (mul_le_mul_of_nonneg_left hX0_abs p.hr_g.le).trans_eq (mul_assoc _ _ _).symm
  have hl_bound : ∀ s ≥ 0, 0 ≤ l s → V s ≤ B_tot →
      p.l_s / 2 < l s ∧ l s < (3 / 2 : ℝ) * p.l_s := by
    intro s hs hls hVs
    have hX1 := (hX_V_bound hs hls).1
    have hB_len : B_tot ≤ B_len := (min_le_right _ _).trans (min_le_left _ _)
    have hV_le_len : V s ≤ (p.l_s / 3 / C_len) ^ 2 := hVs.trans hB_len
    have hsqrt : Real.sqrt (V s) ≤ p.l_s / 3 / C_len := by
      have hs1 := Real.sqrt_le_sqrt hV_le_len
      rwa [Real.sqrt_sq (div_nonneg (div_nonneg p.hl_s.le (by norm_num)) hC_len_pos.le)] at hs1
    have hC_mul : C_len * Real.sqrt (V s) ≤ p.l_s / 3 := by
      have hm := mul_le_mul_of_nonneg_left hsqrt hC_len_pos.le
      have heq : C_len * (p.l_s / 3 / C_len) = p.l_s / 3 := by field_simp [hC_len_pos.ne']
      linarith only [hm, heq]
    have hX1_lt : |X s 1| < p.l_s / 2 := (hX1.trans hC_mul).trans_lt (by linarith [p.hl_s])
    have hbd := abs_lt.mp hX1_lt
    have hls_eq := hl_state s hs
    exact ⟨by linarith [p.hl_s, hls_eq, hbd.1], by linarith [p.hl_s, hls_eq, hbd.2]⟩
  have hV_ineq : ∀ {s : ℝ}, 0 ≤ s → 0 < l s → l s ≤ l_bar → V s ≤ B_tot →
      ∃ V' : ℝ, HasDerivWithinAt V V' (Set.Ici 0) s ∧
        V' ≤ -α * V s + β * Real.rpow (V s) (3 / 2 : ℝ) := by
    intro s hs hl_pos hl_le hVs
    have hl'_abs : |l' s| ≤ v_bar := by
      have hspd := (hX_V_bound hs hl_pos.le).2
      have hB_spd : B_tot ≤ B_spd := (min_le_right _ _).trans (min_le_right _ _)
      have hV_le_spd : V s ≤ (v_bar / C_spd) ^ 2 := hVs.trans hB_spd
      have hsqrt : Real.sqrt (V s) ≤ v_bar / C_spd := by
        have hs1 := Real.sqrt_le_sqrt hV_le_spd
        rwa [Real.sqrt_sq (div_nonneg hv_bar_pos.le hC_spd_pos.le)] at hs1
      have hC_mul : C_spd * Real.sqrt (V s) ≤ v_bar := by
        have hm := mul_le_mul_of_nonneg_left hsqrt hC_spd_pos.le
        have heq : C_spd * (v_bar / C_spd) = v_bar := by field_simp [hC_spd_pos.ne']
        linarith only [hm, heq]
      exact hspd.trans hC_mul
    have hl'_ode : l' s = p.r_g * (X_tilde s 0 + X_hat s 0) := by
      simp only [l', X_tilde, Pi.sub_apply]; ring
    exact hber hl_deriv hl'_cont hu_reg htar_obs_g htar_ctrl_g hs hl_pos hl_le hl'_ode hl'_abs
  have hu_cd : ∀ {s : ℝ}, 0 ≤ s → ContDiffOn ℝ 1 (fun x ↦ u x s) (Icc 0 (l s)) := by
    intro s hs
    exact hu1.comp (contDiffOn_id.prodMk contDiffOn_const) fun x hx ↦
      ⟨hlU₁ ⟨hs, hx.1, hx.2⟩, trivial, hs⟩
  have huh_cd : ∀ {s : ℝ}, 0 ≤ s → ContDiffOn ℝ 1 (fun x ↦ u_hat x s) (Icc 0 (l s)) := by
    intro s hs
    rcases hu_hat.1 with ⟨U₂, _, hlU₂, hu2, _⟩
    exact hu2.comp (contDiffOn_id.prodMk contDiffOn_const) fun x hx ↦
      ⟨hlU₂ ⟨hs, hx.1, hx.2⟩, trivial, hs⟩
  have hnorm_eq' : ∀ {s : ℝ}, 0 ≤ l s → l s ≤ l_bar →
      ContDiffOn ℝ 1 (fun x ↦ u x s) (Icc 0 (l s)) →
      ContDiffOn ℝ 1 (fun x ↦ u_hat x s) (Icc 0 (l s)) →
      n_low * closedLoopMeasure l u X u_hat X_hat s ≤
        closedLoopTargetMeasure l w_hat X_hat w_tilde X_tilde s ∧
      closedLoopTargetMeasure l w_hat X_hat w_tilde X_tilde s ≤
        n_high * closedLoopMeasure l u X u_hat X_hat s :=
    fun {_} h1 h2 h3 h4 ↦ hnorm_eq h1 h2 h3 h4
  have hV0_lt : V 0 < B_tot := by
    have heq0 := hnorm_eq' hl0_nn hl0_bounds.2.le (hu_cd le_rfl) (huh_cd le_rfl)
    have hsand0 := closedLoopLyapunov_sandwich_at p hP_obs_pos hP_ctrl_pos hc₁ (d₁ := d₁) hd₂
      (d₃ := d₃) hd₄ hgamma₁_pos hgamma₂_pos (l_bar := l_bar) (X_hat := X_hat)
      hw_tilde_reg hw_hat_reg hbcL_tilde hbcL_hat le_rfl hl0_nn hl0_bounds.2.le
    have hV0_1 : V 0 ≤ m_high * closedLoopTargetMeasure l w_hat X_hat w_tilde X_tilde 0 := hsand0.2
    have hV0_2 : m_high * closedLoopTargetMeasure l w_hat X_hat w_tilde X_tilde 0 ≤
        (m_high * n_high) * closedLoopMeasure l u X u_hat X_hat 0 :=
      (mul_le_mul_of_nonneg_left heq0.2 hm_high.le).trans_eq (by ring)
    have hM_le : M_bar ≤ B_tot / (m_high * n_high) := min_le_left _ _
    have hmn_pos : 0 < m_high * n_high := mul_pos hm_high hn_high
    have hΦ_lt : closedLoopMeasure l u X u_hat X_hat 0 < B_tot / (m_high * n_high) :=
      hΦ₀.trans_le hM_le
    have hmul_lt := mul_lt_mul_of_pos_left hΦ_lt hmn_pos
    have hrhs : (m_high * n_high) * (B_tot / (m_high * n_high)) = B_tot := by
      field_simp [hmn_pos.ne']
    linarith only [hV0_1, hV0_2, hmul_lt, hrhs]
  obtain ⟨_, hl_global, hV_exp⟩ := bernoulli_closedLoop_bootstrap p.hl_s hα hβ hB_tot_pos
    (min_le_left _ _) hl_cont hV_nn (fun {_} hT hl_Icc ↦ hV_cont hT hl_Icc)
    hl_bound hV_ineq hl0_nn hV0_lt
  have heq_t := hnorm_eq' (hl_global t ht).1.le (hl_global t ht).2 (hu_cd ht) (huh_cd ht)
  have heq_0 := hnorm_eq' (hl_global 0 le_rfl).1.le (hl_global 0 le_rfl).2 (hu_cd le_rfl)
    (huh_cd le_rfl)
  have hsand_t := closedLoopLyapunov_sandwich_at p hP_obs_pos hP_ctrl_pos hc₁ (d₁ := d₁) hd₂
    (d₃ := d₃) hd₄ hgamma₁_pos hgamma₂_pos (l_bar := l_bar) (X_hat := X_hat)
    hw_tilde_reg hw_hat_reg hbcL_tilde hbcL_hat ht
    (hl_global t ht).1.le (hl_global t ht).2
  have hsand_0 := closedLoopLyapunov_sandwich_at p hP_obs_pos hP_ctrl_pos hc₁ (d₁ := d₁) hd₂
    (d₃ := d₃) hd₄ hgamma₁_pos hgamma₂_pos (l_bar := l_bar) (X_hat := X_hat)
    hw_tilde_reg hw_hat_reg hbcL_tilde hbcL_hat le_rfl
    (hl_global 0 le_rfl).1.le (hl_global 0 le_rfl).2
  have hexp_nn : 0 ≤ Real.exp (-κ * t) := (Real.exp_pos _).le
  have hV_t_le : V t ≤ (m_high * n_high) * closedLoopMeasure l u X u_hat X_hat 0 *
      Real.exp (-κ * t) := by
    have hV_exp' : V t ≤ V 0 * Real.exp (-κ * t) := hV_exp t ht
    calc V t ≤ V 0 * Real.exp (-κ * t) := hV_exp'
      _ ≤ (m_high * closedLoopTargetMeasure l w_hat X_hat w_tilde X_tilde 0) *
            Real.exp (-κ * t) := mul_le_mul_of_nonneg_right hsand_0.2 hexp_nn
      _ ≤ (m_high * (n_high * closedLoopMeasure l u X u_hat X_hat 0)) * Real.exp (-κ * t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heq_0.2 hm_high.le) hexp_nn
      _ = (m_high * n_high) * closedLoopMeasure l u X u_hat X_hat 0 * Real.exp (-κ * t) := by ring
  have hmln_pos : 0 < m_low * n_low := mul_pos hm_low hn_low
  have hlow_t : closedLoopMeasure l u X u_hat X_hat t * (m_low * n_low) ≤ V t := by
    calc closedLoopMeasure l u X u_hat X_hat t * (m_low * n_low)
        = m_low * (n_low * closedLoopMeasure l u X u_hat X_hat t) := by ring
      _ ≤ m_low * closedLoopTargetMeasure l w_hat X_hat w_tilde X_tilde t :=
          mul_le_mul_of_nonneg_left heq_t.1 hm_low.le
      _ ≤ V t := hsand_t.1
  rw [show ζ * closedLoopMeasure l u X u_hat X_hat 0 * Real.exp (-κ * t) =
      ((m_high * n_high) * closedLoopMeasure l u X u_hat X_hat 0 * Real.exp (-κ * t)) /
        (m_low * n_low) by dsimp only [ζ]; ring,
    le_div_iff₀ hmln_pos]
  exact hlow_t.trans hV_t_le

/-- **Theorem 2**: local exponential stabilization of the closed-loop
output-feedback PDE-ODE system in the composite spatial `H¹` plus Euclidean norm `\Phi(t)` under
`outputFeedbackControlCorrected`, assuming the Routh–Hurwitz gain conditions
`l₁ > \tilde{a} l₂ / r_g`, `l₂ > \tilde{a}`, `k₁ > \tilde{a} / \beta`, `k₂ > 0`,
`0 ≤ l 0`, and `\eqref{eqn:sys-trans3}` (`l t = p.l_s + X t 1`). -/
theorem closedLoop_exponential_stability (p : AxonParams)
    {lam gamma₁ gamma₂ l₁ l₂ k₁ k₂ : ℝ}
    (hlam : 0 < lam) (hgamma₁ : p.a / p.D ≤ gamma₁) (hgamma₂ : p.a / p.D ≤ gamma₂)
    (hl₁ : l₁ > p.a_tilde * l₂ / p.r_g) (hl₂ : l₂ > p.a_tilde)
    (hk₁ : k₁ > p.a_tilde / p.beta) (hk₂ : 0 < k₂) :
    ∃ M_bar ζ κ : ℝ, 0 < M_bar ∧ 0 < ζ ∧ 0 < κ ∧
      ∀ {l : ℝ → ℝ} {u u_hat : ℝ → ℝ → ℝ} {X X_hat : ℝ → Fin 2 → ℝ},
        0 ≤ l 0 →
        (∀ t ≥ 0, l t = p.l_s + X t 1) →
        IsLinearizedPlantSol p u X l
          (outputFeedbackControlCorrected p k₁ k₂ gamma₂ u_hat X_hat l) →
        IsObserverSol p u_hat X_hat l
          (outputFeedbackControlCorrected p k₁ k₂ gamma₂ u_hat X_hat l)
          (fun x y ↦ -observerGainP1 p lam gamma₁ x y) l₁ l₂
          (fun t ↦ spaceDeriv u (l t) t) (fun t ↦ dotProduct measC (X t)) →
        closedLoopMeasure l u X u_hat X_hat 0 < M_bar →
        ∀ t ≥ 0,
          closedLoopMeasure l u X u_hat X_hat t ≤
            ζ * closedLoopMeasure l u X u_hat X_hat 0 * Real.exp (-κ * t) :=
  closedLoop_exponential_stability_of_hurwitz p hlam hgamma₁ hgamma₂
    ((isHurwitzStable_observerErrorMat_iff p l₁ l₂).mpr ⟨hl₁, hl₂⟩)
    ((isHurwitzStable_closedLoopMat_iff p k₁ k₂).mpr ⟨hk₁, hk₂⟩)

end ClosedLoopExponentialStability

end Papers.arxiv_2203_16733

end
