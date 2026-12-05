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

public import Papers.arxiv_2203_16733.ControllerBackstepping
public import Papers.arxiv_2203_16733.ObserverExponentialStability

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import PaperLib.MeasureTheory.Integral.MovingBoundaryWedge

/-!
# Closed-Loop Output-Feedback Lyapunov Functional and Energy Estimates

This module defines the composite closed-loop Lyapunov functional `V_tot(t)`
(`\eqref{Vtot1}`–`\eqref{Vtot}`) and proves the supporting energy estimates used in Lemma 2: the
tip derivative bound on `\tilde{u}_x(l(t), t)^2`, moving-interface
chain-rule vanishing, quadratic-form coupling, Young integral bounds, and `L²` slice bounds on the
controller target PDE forcing terms for `arXiv:2203.16733`.

All results are proved under standard Lean axioms.

## Main declarations

* `closedLoopLyapunov`, `closedLoopLyapunov_def`, `closedLoopLyapunov_nonneg`: composite
  closed-loop Lyapunov functional `V_tot(t)` (`\eqref{Vtot1}`–`\eqref{Vtot}`).
* `spaceDeriv_u_tilde_tip_sq_le`, `moving_interface_eq_zero`, `quadForm_coupling_bound`,
  `young_intervalIntegral`, `controller_slice_L2_bounds`: energy estimates for Lemma 2.
-/

public section

namespace Papers.arxiv_2203_16733

open Filter MeasureTheory Set
open scoped ContDiff Interval Matrix Topology

/-! ### 1. Composite Closed-Loop Lyapunov Functional and Algebraic Helpers -/

section ClosedLoopHelpers

/-- Composite closed-loop target-system Lyapunov functional
`V_{tot}(t) = c_1 \tilde{V}(t) + \frac{1}{2} d_3 \|\hat{w}\|^2 + \frac{1}{2} \|\hat{w}_x\|^2 +`
`d_4 \hat{X}^\top \hat{P} \hat{X} + \frac{\gamma_2}{2} \hat{w}(0, t)^2`
(`\eqref{Vtot1}`–`\eqref{Vtot}`). -/
noncomputable def closedLoopLyapunov (P_obs P_ctrl : Matrix (Fin 2) (Fin 2) ℝ)
    (c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ : ℝ) (l : ℝ → ℝ)
    (w_tilde w_hat : ℝ → ℝ → ℝ) (X_tilde X_hat : ℝ → Fin 2 → ℝ) (t : ℝ) : ℝ :=
  c₁ * observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde t +
    (1 / 2 : ℝ) * d₃ * (∫ x in (0 : ℝ)..(l t), w_hat x t ^ 2) +
    (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(l t), spaceDeriv w_hat x t ^ 2) +
    d₄ * dotProduct (X_hat t) (P_ctrl *ᵥ X_hat t) +
    (gamma₂ / 2) * w_hat 0 t ^ 2

theorem closedLoopLyapunov_def (P_obs P_ctrl : Matrix (Fin 2) (Fin 2) ℝ)
    (c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ : ℝ) (l : ℝ → ℝ)
    (w_tilde w_hat : ℝ → ℝ → ℝ) (X_tilde X_hat : ℝ → Fin 2 → ℝ) (t : ℝ) :
    closedLoopLyapunov P_obs P_ctrl c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ l w_tilde w_hat X_tilde X_hat t =
      c₁ * observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde t +
        (1 / 2 : ℝ) * d₃ * (∫ x in (0 : ℝ)..(l t), w_hat x t ^ 2) +
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(l t), spaceDeriv w_hat x t ^ 2) +
        d₄ * dotProduct (X_hat t) (P_ctrl *ᵥ X_hat t) +
        (gamma₂ / 2) * w_hat 0 t ^ 2 := by
  unfold closedLoopLyapunov; rfl

/-- Nonnegativity of `closedLoopLyapunov` for nonnegative weights, positive-definite matrices
`P_obs, P_ctrl`, and `0 ≤ l t`. -/
theorem closedLoopLyapunov_nonneg {P_obs P_ctrl : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_obs : P_obs.PosDef) (hP_ctrl : P_ctrl.PosDef)
    {c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ t : ℝ}
    (hc₁ : 0 ≤ c₁) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hd₃ : 0 ≤ d₃) (hd₄ : 0 ≤ d₄)
    (hgamma₁ : 0 ≤ gamma₁) (hgamma₂ : 0 ≤ gamma₂)
    {l : ℝ → ℝ} (hl : 0 ≤ l t)
    (w_tilde w_hat : ℝ → ℝ → ℝ) (X_tilde X_hat : ℝ → Fin 2 → ℝ) :
    0 ≤ closedLoopLyapunov P_obs P_ctrl c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ l
      w_tilde w_hat X_tilde X_hat t := by
  rw [closedLoopLyapunov_def]
  have hobs := mul_nonneg hc₁
    (observerLyapunov_nonneg hP_obs hd₁ hd₂ hgamma₁ hl w_tilde X_tilde)
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..(l t), w_hat x t ^ 2 :=
    intervalIntegral.integral_nonneg hl fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ x in (0 : ℝ)..(l t), spaceDeriv w_hat x t ^ 2 :=
    intervalIntegral.integral_nonneg hl fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ dotProduct (X_hat t) (P_ctrl *ᵥ X_hat t) := by
    have hr := hP_ctrl.isHermitian.minEigenvalue_mul_dotProduct_le (X_hat t)
    have hdot_nn : 0 ≤ dotProduct (X_hat t) (X_hat t) := by
      simp only [dotProduct, Fin.sum_univ_two, ← sq]
      positivity
    exact (mul_nonneg hP_ctrl.minEigenvalue_pos.le hdot_nn).trans hr
  have h4 : 0 ≤ w_hat 0 t ^ 2 := sq_nonneg _
  positivity

lemma dotProduct_finTwo_sq_le' (u v : Fin 2 → ℝ) :
    dotProduct u v ^ 2 ≤ (∑ i : Fin 2, u i ^ 2) * (∑ i : Fin 2, v i ^ 2) := by
  simp only [dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0)]

lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.rpow x (3 / 2 : ℝ) = x * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [Real.zero_rpow]
  · rw [show Real.rpow x (3 / 2 : ℝ) = x ^ (1 + 1 / 2 : ℝ) by norm_num,
      Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]

lemma hasDerivWithinAt_quadForm_affine_finTwo {P Q M : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_symm : P.IsSymm) (hlyap : Mᵀ * P + P * M = -Q)
    {X R : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hX : HasDerivWithinAt X (M *ᵥ X t + R t) (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ dotProduct (X s) (P *ᵥ X s))
      (-dotProduct (X t) (Q *ᵥ X t) + 2 * dotProduct (P *ᵥ X t) (R t)) (Set.Ici 0) t := by
  have hc : ∀ i : Fin 2,
      HasDerivWithinAt (fun s ↦ X s i) ((M *ᵥ X t + R t) i) (Set.Ici 0) t := fun i ↦ by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
        i).hasFDerivAt.comp_hasDerivWithinAt t hX
  have hprod : ∀ i j : Fin 2, HasDerivWithinAt (fun s ↦ X s i * (P i j * X s j))
      ((M *ᵥ X t + R t) i * (P i j * X t j) + X t i * (P i j * (M *ᵥ X t + R t) j))
      (Set.Ici 0) t :=
    fun i j ↦ (hc i).mul ((hc j).const_mul (P i j))
  have hsum : HasDerivWithinAt
      (fun s ↦ (X s 0 * (P 0 0 * X s 0) + X s 0 * (P 0 1 * X s 1)) +
        (X s 1 * (P 1 0 * X s 0) + X s 1 * (P 1 1 * X s 1)))
      (((M *ᵥ X t + R t) 0 * (P 0 0 * X t 0) + X t 0 * (P 0 0 * (M *ᵥ X t + R t) 0)) +
        ((M *ᵥ X t + R t) 0 * (P 0 1 * X t 1) + X t 0 * (P 0 1 * (M *ᵥ X t + R t) 1)) +
        (((M *ᵥ X t + R t) 1 * (P 1 0 * X t 0) + X t 1 * (P 1 0 * (M *ᵥ X t + R t) 0)) +
          ((M *ᵥ X t + R t) 1 * (P 1 1 * X t 1) + X t 1 * (P 1 1 * (M *ᵥ X t + R t) 1))))
      (Set.Ici 0) t :=
    ((hprod 0 0).add (hprod 0 1)).add ((hprod 1 0).add (hprod 1 1))
  have heq_fn : (fun s ↦ (X s 0 * (P 0 0 * X s 0) + X s 0 * (P 0 1 * X s 1)) +
      (X s 1 * (P 1 0 * X s 0) + X s 1 * (P 1 1 * X s 1))) =
      fun s ↦ dotProduct (X s) (P *ᵥ X s) := by
    ext s; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [heq_fn] at hsum
  have hP01 : P 1 0 = P 0 1 := congrFun (congrFun hP_symm 0) 1
  have hQ00 := congrFun (congrFun hlyap 0) 0
  have hQ01 := congrFun (congrFun hlyap 0) 1
  have hQ10 := congrFun (congrFun hlyap 1) 0
  have hQ11 := congrFun (congrFun hlyap 1) 1
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply,
    Fin.sum_univ_two] at hQ00 hQ01 hQ10 hQ11 ⊢
  refine hsum.congr_deriv ?_
  simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Fin.sum_univ_two]
  simp only [hP01] at hQ00 hQ01 hQ10 hQ11 ⊢
  linear_combination (X t 0 ^ 2) * hQ00 + (X t 0 * X t 1) * hQ01 +
    (X t 1 * X t 0) * hQ10 + (X t 1 ^ 2) * hQ11

lemma spaceDeriv_u_tilde_tip_sq_le_at (p : AxonParams)
    {P_obs : Matrix (Fin 2) (Fin 2) ℝ} (hP_obs : P_obs.PosDef)
    {d₁ d₂ lam gamma₁ l_bar M_obs : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hgamma₁ : 0 < gamma₁) (hM_obs : 0 < M_obs)
    (hbox_obs : ∀ q ∈ Icc 0 l_bar ×ˢ Icc 0 l_bar, |observerKernelP p lam gamma₁ q| ≤ M_obs)
    {l l' : ℝ → ℝ}
    {u_tilde : ℝ → ℝ → ℝ} {X_tilde : ℝ → Fin 2 → ℝ} {l₁ l₂ : ℝ}
    (hu_reg : IsMovingDomainReg u_tilde l)
    (htar_obs : IsObserverTargetSolGuarded p (observerBkstFwd p lam gamma₁ l u_tilde) X_tilde l l'
      (fun x y ↦ observerKernelQ p lam gamma₁ (x, y)) l₁ l₂ lam gamma₁)
    {t : ℝ} (ht : 0 ≤ t) (hl_pos : 0 < l t) (hl_le : l t ≤ l_bar) :
    let H_sq : ℝ := ∑ i : Fin 2, plantH p i ^ 2
    let p_min : ℝ := hP_obs.isHermitian.minEigenvalue
    let C_uxV : ℝ := 4 * gamma₁ ^ 2 / (gamma₁ / 2) +
      2 * M_obs ^ 2 * H_sq / (d₂ * p_min)
    spaceDeriv u_tilde (l t) t ^ 2 ≤
      C_uxV * observerLyapunov P_obs d₁ d₂ gamma₁ l
        (observerBkstFwd p lam gamma₁ l u_tilde) X_tilde t +
      4 * l_bar *
        (∫ x in (0 : ℝ)..(l t),
          spaceDeriv2 (observerBkstFwd p lam gamma₁ l u_tilde) x t ^ 2) := by
  intro H_sq p_min C_uxV
  set w_tilde := observerBkstFwd p lam gamma₁ l u_tilde
  rcases hu_reg with ⟨U_u, hU_u, hlU_u, hu1_u, _⟩
  rw [isObserverTargetSolGuarded_iff] at htar_obs
  rcases htar_obs with ⟨⟨U_w, hU_w, hlU_w, hw1_w, hwxx1_w⟩, _, hbc0_w, hbcL_w, _⟩
  have hl_nn : 0 ≤ l t := hl_pos.le
  have hp_u : ∀ x ∈ Icc 0 (l t), (x, t) ∈ U_u ∩ halfPlanePos := fun x hx ↦
    ⟨hlU_u ⟨ht, hx.1, hx.2⟩, trivial, ht⟩
  have hp_w : ∀ x ∈ Icc 0 (l t), (x, t) ∈ U_w ∩ halfPlanePos := fun x hx ↦
    ⟨hlU_w ⟨ht, hx.1, hx.2⟩, trivial, ht⟩
  have hu_sl : ContinuousOn (fun x ↦ u_tilde x t) (Icc 0 (l t)) :=
    hu1_u.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ hp_u x hx
  have hw_sl : ContinuousOn (fun x ↦ w_tilde x t) (Icc 0 (l t)) :=
    hw1_w.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ hp_w x hx
  have hwx_sl : ContinuousOn (fun x ↦ spaceDeriv w_tilde x t) (Icc 0 (l t)) :=
    (continuousOn_spaceDeriv hU_w hw1_w).comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ hp_w x hx
  have hwxx_sl : ContinuousOn (fun x ↦ spaceDeriv2 w_tilde x t) (Icc 0 (l t)) :=
    (continuousOn_spaceDeriv2 hU_w hwxx1_w).comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ hp_w x hx
  have hinv_eq : ∀ x ∈ Icc 0 (l t),
      u_tilde x t = w_tilde x t +
        ∫ y in x..(l t), observerKernelP p lam gamma₁ (x, y) * w_tilde y t := by
    intro x hx
    have hsub : uIcc x (l t) ⊆ Icc 0 (l t) := uIcc_subset_Icc hx ⟨hl_nn, le_rfl⟩
    have h := (observerBkstInv_observerBkstFwd p lam gamma₁ (hu_sl.mono hsub)).symm
    rwa [observerBkstInv_apply] at h
  let P : ℝ → ℝ → ℝ := fun x y ↦ observerKernelP p lam gamma₁ (x, y)
  let Px : ℝ → ℝ → ℝ := fun x y ↦ partialFst (Function.uncurry P) (x, y)
  have hP2 : ContDiff ℝ 2 (Function.uncurry P) := contDiff_observerKernelP p lam gamma₁
  have hP1 : ContDiff ℝ 1 (Function.uncurry P) := hP2.of_le (by norm_num)
  have hPx1 : ContDiff ℝ 1 (Function.uncurry Px) :=
    contDiffOn_univ.mp (hP2.contDiffOn.partialFst isOpen_univ)
  have hP_deriv : ∀ x ∈ Icc 0 (l t), ∀ y ∈ Icc 0 (l t),
      HasDerivWithinAt (fun z ↦ P z y) (Px x y) (Icc 0 (l t)) x := fun x _ y _ ↦
    ((hP1.differentiable one_ne_zero (x, y)).hasFDerivAt.hasDerivAt_fst.congr_deriv
      (by dsimp only [Px]; rw [(hP1.differentiable one_ne_zero
        (x, y)).hasFDerivAt.partialFst_eq])).hasDerivWithinAt
  have hL_mem : l t ∈ Icc 0 (l t) := ⟨hl_nn, le_rfl⟩
  have hvol_d := intervalIntegral.hasDerivWithinAt_integral_kernel_mul_lower
    hP1.continuous.continuousOn hPx1.continuous.continuousOn hP_deriv hw_sl hL_mem hL_mem
  rw [intervalIntegral.integral_same, add_zero] at hvol_d
  have hu_d : HasDerivWithinAt (fun x ↦ u_tilde x t) (spaceDeriv u_tilde (l t) t)
      (Icc 0 (l t)) (l t) :=
    (hasDerivAt_spaceDeriv hU_u hu1_u (hp_u (l t) hL_mem)).hasDerivWithinAt
  have hw_d : HasDerivWithinAt (fun x ↦ w_tilde x t) (spaceDeriv w_tilde (l t) t)
      (Icc 0 (l t)) (l t) :=
    (hasDerivAt_spaceDeriv hU_w hw1_w (hp_w (l t) hL_mem)).hasDerivWithinAt
  have hrhs_d : HasDerivWithinAt
      (fun x ↦ w_tilde x t + ∫ y in x..(l t), P x y * w_tilde y t)
      (spaceDeriv w_tilde (l t) t + -P (l t) (l t) * w_tilde (l t) t) (Icc 0 (l t)) (l t) :=
    hw_d.add hvol_d
  have htip_eq : spaceDeriv u_tilde (l t) t =
      spaceDeriv w_tilde (l t) t - P (l t) (l t) * w_tilde (l t) t := by
    have h1 := hu_d.derivWithin (uniqueDiffOn_Icc hl_pos (l t) hL_mem)
    have h2 := (hrhs_d.congr (fun x hx ↦ hinv_eq x hx)
      (hinv_eq (l t) hL_mem)).derivWithin (uniqueDiffOn_Icc hl_pos (l t) hL_mem)
    linarith only [h1, h2]
  have hP_ll : P (l t) (l t) ^ 2 ≤ M_obs ^ 2 := by
    have hb := hbox_obs (l t, l t) ⟨⟨hl_nn, hl_le⟩, ⟨hl_nn, hl_le⟩⟩
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have htip_sq : spaceDeriv u_tilde (l t) t ^ 2 ≤
      2 * spaceDeriv w_tilde (l t) t ^ 2 + 2 * M_obs ^ 2 * w_tilde (l t) t ^ 2 := by
    rw [htip_eq]
    have hsq := sq_nonneg (spaceDeriv w_tilde (l t) t + P (l t) (l t) * w_tilde (l t) t)
    have hmul : (P (l t) (l t) * w_tilde (l t) t) ^ 2 ≤ M_obs ^ 2 * w_tilde (l t) t ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hP_ll (sq_nonneg _)
    nlinarith only [hsq, hmul]
  set I_wxx := ∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_tilde x t ^ 2
  set X_sq := ∑ i : Fin 2, X_tilde t i ^ 2
  have hIwxx_nn : 0 ≤ I_wxx := intervalIntegral.integral_nonneg hl_nn fun _ _ ↦ sq_nonneg _
  have hagmon : spaceDeriv w_tilde (l t) t ^ 2 ≤
      2 * gamma₁ ^ 2 * w_tilde 0 t ^ 2 + 2 * l_bar * I_wxx := by
    have hag := intervalIntegral.sq_right_le_two_mul_left_add_two_mul_integral_deriv_sq hl_nn
      hwx_sl
      (fun x hx ↦ hasDerivAt_spaceDeriv2 hU_w hwxx1_w (hp_w x (Ioo_subset_Icc_self hx)))
      (hwxx_sl.intervalIntegrable_of_Icc hl_nn)
      ((hwxx_sl.pow 2).intervalIntegrable_of_Icc hl_nn)
    rw [hbc0_w t ht hl_nn] at hag
    have h0sq : (gamma₁ * w_tilde 0 t) ^ 2 = gamma₁ ^ 2 * w_tilde 0 t ^ 2 := by ring
    have hlen : 2 * l t * I_wxx ≤ 2 * l_bar * I_wxx :=
      mul_le_mul_of_nonneg_right (by linarith only [hl_le]) hIwxx_nn
    linarith only [hag, h0sq, hlen]
  have hwL_sq : w_tilde (l t) t ^ 2 ≤ H_sq * X_sq := by
    rw [hbcL_w t ht]
    simpa [H_sq, X_sq] using dotProduct_finTwo_sq_le' (plantH p) (X_tilde t)
  set V_obs := observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde t
  have hw0_V : w_tilde 0 t ^ 2 ≤ (1 / (gamma₁ / 2)) * V_obs := by
    rw [one_div_mul_eq_div, le_div_iff₀ (half_pos hgamma₁)]
    have h1 : 0 ≤ (1 / 2 : ℝ) * d₁ * ∫ x in (0 : ℝ)..(l t), w_tilde x t ^ 2 :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hl_nn fun _ _ ↦ sq_nonneg _)
    have h2 : 0 ≤ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(l t), spaceDeriv w_tilde x t ^ 2 :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hl_nn fun _ _ ↦ sq_nonneg _)
    have h3 : 0 ≤ d₂ * dotProduct (X_tilde t) (P_obs *ᵥ X_tilde t) := by
      have hr := hP_obs.isHermitian.minEigenvalue_mul_dotProduct_le (X_tilde t)
      have hdot_nn : 0 ≤ dotProduct (X_tilde t) (X_tilde t) := by
        simp only [dotProduct, Fin.sum_univ_two, ← sq]
        positivity
      exact mul_nonneg hd₂.le ((mul_nonneg hP_obs.minEigenvalue_pos.le hdot_nn).trans hr)
    dsimp only [V_obs]; rw [observerLyapunov_def]; linarith only [h1, h2, h3]
  have hX_V : X_sq ≤ (1 / (d₂ * p_min)) * V_obs := by
    have hp_min : 0 < p_min := hP_obs.minEigenvalue_pos
    rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos hd₂ hp_min)]
    have h1 : 0 ≤ (1 / 2 : ℝ) * d₁ * ∫ x in (0 : ℝ)..(l t), w_tilde x t ^ 2 :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hl_nn fun _ _ ↦ sq_nonneg _)
    have h2 : 0 ≤ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(l t), spaceDeriv w_tilde x t ^ 2 :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hl_nn fun _ _ ↦ sq_nonneg _)
    have h3 : 0 ≤ (gamma₁ / 2) * w_tilde 0 t ^ 2 := by positivity
    have hdot_eq : dotProduct (X_tilde t) (X_tilde t) = X_sq := by
      simp only [dotProduct, X_sq, Fin.sum_univ_two, sq]
    have hr := (hP_obs.isHermitian.minEigenvalue_mul_dotProduct_le (X_tilde t)).trans_eq'
      (by rw [hdot_eq])
    dsimp only [V_obs]; rw [observerLyapunov_def]
    dsimp only [p_min] at hr ⊢
    nlinarith only [h1, h2, h3, hr, hd₂]
  have hH_nn : 0 ≤ H_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hm1 : 4 * gamma₁ ^ 2 * w_tilde 0 t ^ 2 ≤
      (4 * gamma₁ ^ 2 / (gamma₁ / 2)) * V_obs := by
    have h1 := mul_le_mul_of_nonneg_left hw0_V (by positivity : 0 ≤ 4 * gamma₁ ^ 2)
    have heq : 4 * gamma₁ ^ 2 * ((1 / (gamma₁ / 2)) * V_obs) =
        (4 * gamma₁ ^ 2 / (gamma₁ / 2)) * V_obs := by ring
    linarith only [h1, heq]
  have hm2 : 2 * M_obs ^ 2 * (H_sq * X_sq) ≤
      (2 * M_obs ^ 2 * H_sq / (d₂ * p_min)) * V_obs := by
    have h1 := mul_le_mul_of_nonneg_left hX_V (by positivity : 0 ≤ 2 * M_obs ^ 2 * H_sq)
    have heq : 2 * M_obs ^ 2 * H_sq * ((1 / (d₂ * p_min)) * V_obs) =
        (2 * M_obs ^ 2 * H_sq / (d₂ * p_min)) * V_obs := by ring
    linarith only [h1, heq]
  have hm3 : 2 * M_obs ^ 2 * w_tilde (l t) t ^ 2 ≤ 2 * M_obs ^ 2 * (H_sq * X_sq) :=
    mul_le_mul_of_nonneg_left hwL_sq (by positivity)
  have hcomb : (4 * gamma₁ ^ 2 / (gamma₁ / 2)) * V_obs +
      (2 * M_obs ^ 2 * H_sq / (d₂ * p_min)) * V_obs = C_uxV * V_obs := by
    dsimp only [C_uxV]; ring
  linarith only [htip_sq, hagmon, hm1, hm2, hm3, hcomb]

lemma spaceDeriv_u_tilde_tip_sq_le (p : AxonParams)
    {P_obs : Matrix (Fin 2) (Fin 2) ℝ} (hP_obs : P_obs.PosDef)
    {d₁ d₂ lam gamma₁ l_bar M_obs : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hgamma₁ : 0 < gamma₁) (hM_obs : 0 < M_obs)
    (hbox_obs : ∀ q ∈ Icc 0 l_bar ×ˢ Icc 0 l_bar, |observerKernelP p lam gamma₁ q| ≤ M_obs)
    {l l' : ℝ → ℝ} (hl_len : HasBoundedAxonLength l l_bar)
    {u_tilde : ℝ → ℝ → ℝ} {X_tilde : ℝ → Fin 2 → ℝ} {l₁ l₂ : ℝ}
    (hu_reg : IsMovingDomainReg u_tilde l)
    (htar_obs : IsObserverTargetSol p (observerBkstFwd p lam gamma₁ l u_tilde) X_tilde l l'
      (fun x y ↦ observerKernelQ p lam gamma₁ (x, y)) l₁ l₂ lam gamma₁) :
    let H_sq : ℝ := ∑ i : Fin 2, plantH p i ^ 2
    let p_min : ℝ := hP_obs.isHermitian.minEigenvalue
    let C_uxV : ℝ := 4 * gamma₁ ^ 2 / (gamma₁ / 2) +
      2 * M_obs ^ 2 * H_sq / (d₂ * p_min)
    ∀ t ≥ 0,
      spaceDeriv u_tilde (l t) t ^ 2 ≤
        C_uxV * observerLyapunov P_obs d₁ d₂ gamma₁ l
          (observerBkstFwd p lam gamma₁ l u_tilde) X_tilde t +
        4 * l_bar *
          (∫ x in (0 : ℝ)..(l t),
            spaceDeriv2 (observerBkstFwd p lam gamma₁ l u_tilde) x t ^ 2) :=
  fun t ht ↦ spaceDeriv_u_tilde_tip_sq_le_at p hP_obs hd₁ hd₂ hgamma₁ hM_obs hbox_obs hu_reg
    (isObserverTargetSol_toGuarded htar_obs) ht (hl_len.2 t ht).1 (hl_len.2 t ht).2

end ClosedLoopHelpers

/-! ### 2. Lemma 2: Composite Bernoulli Lyapunov Inequality -/

section ClosedLoopBernoulli

lemma moving_interface_eq_zero {w_hat : ℝ → ℝ → ℝ} {l l' : ℝ → ℝ}
    (hw_hat_reg : IsMovingDomainReg w_hat l)
    (hl_deriv : ∀ t ≥ 0, HasDerivWithinAt l (l' t) (Set.Ici 0) t)
    (hl'_cont : ContinuousOn l' (Set.Ici 0))
    (hbcL_hat : ∀ t ≥ 0, w_hat (l t) t = 0)
    {t : ℝ} (ht : 0 ≤ t) (hl_nn : 0 ≤ l t) :
    timeDeriv w_hat (l t) t + l' t * spaceDeriv w_hat (l t) t = 0 := by
  rcases hw_hat_reg with ⟨U_h, hU_h, hlU_h, hu1_h, _⟩
  have hl_cd : ContDiffOn ℝ 1 l (Set.Ici 0) := by
    have huniq : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
    have hdiff : DifferentiableOn ℝ l (Set.Ici 0) :=
      fun s hs ↦ (hl_deriv s hs).differentiableWithinAt
    have hcont_fd : ContinuousOn (fderivWithin ℝ l (Set.Ici 0)) (Set.Ici 0) := by
      refine (hl'_cont.smul (continuousOn_const (c := ContinuousLinearMap.id ℝ ℝ))).congr ?_
      intro s hs; ext
      rw [(hl_deriv s hs).hasFDerivWithinAt.fderivWithin (huniq s hs)]
      simp [smul_eq_mul, mul_comm]
    exact contDiffOn_succ_of_fderivWithin hdiff (fun h ↦ by simp at h)
      (contDiffOn_zero.mpr hcont_fd)
  have hs_cpt : IsCompact (Icc (0 : ℝ) (l t) ×ˢ ({t} : Set ℝ)) :=
    isCompact_Icc.prod isCompact_singleton
  have hs_sub : Icc (0 : ℝ) (l t) ×ˢ ({t} : Set ℝ) ⊆ U_h := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩; simp only [mem_singleton_iff] at hs; subst s
    exact hlU_h ⟨ht, hx⟩
  obtain ⟨r, hr, hthick⟩ := hs_cpt.exists_thickening_subset_open hU_h hs_sub
  obtain ⟨δ, hδ, hlδ⟩ :=
    Metric.continuousWithinAt_iff.mp (hl_cd.continuousOn t ht) (r / 4) (by linarith)
  set η : ℝ := min (r / 2) (δ / 2)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  let t₁ : ℝ := t
  let t₂ : ℝ := t + η
  have ht_le_t2 : t₁ ≤ t₂ := by dsimp only [t₁, t₂]; linarith only [hη]
  have ht_lt_t2 : t₁ < t₂ := by dsimp only [t₁, t₂]; linarith only [hη]
  have ht_sub : Icc t₁ t₂ ⊆ Set.Ici 0 := fun _ hs ↦ ht.trans hs.1
  have hrect : Icc (-(r / 2)) (l t + r / 2) ×ˢ Icc t₁ t₂ ⊆ U_h ∩ halfPlanePos := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    refine ⟨hthick (Metric.mem_thickening_iff.mpr ?_), trivial, ht_sub hs⟩
    let x₀ : ℝ := max 0 (min x (l t))
    refine ⟨(x₀, t), ⟨⟨le_max_left _ _, max_le hl_nn (min_le_right _ _)⟩, mem_singleton t⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp only at hx hs ⊢
    refine max_lt (abs_lt.mpr ?_) (abs_lt.mpr ?_)
    · rcases le_total x 0 with hx0 | hx0
      · have hx₀_eq : x₀ = 0 := max_eq_left (min_le_of_left_le hx0)
        rw [hx₀_eq, sub_zero]; exact ⟨by linarith only [hx.1, hr], by linarith only [hx0, hr]⟩
      · rcases le_total x (l t) with hxl | hxl
        · have hx₀_eq : x₀ = x := by
            dsimp [x₀]; rw [min_eq_left hxl, max_eq_right hx0]
          rw [hx₀_eq, sub_self]; exact ⟨by linarith only [hr], by linarith only [hr]⟩
        · have hx₀_eq : x₀ = l t := by
            dsimp [x₀]; rw [min_eq_right hxl, max_eq_right hl_nn]
          rw [hx₀_eq]; exact ⟨by linarith only [hxl, hr], by linarith only [hx.2, hr]⟩
    · have : η ≤ r / 2 := min_le_left _ _
      exact ⟨by linarith only [hs.1, hr], by linarith only [hs.2, this, hr]⟩
  have hl_maps : MapsTo l (Icc t₁ t₂) (Icc (-(r / 2)) (l t + r / 2)) := by
    intro s hs
    have hdist : dist s t < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have : η ≤ δ / 2 := min_le_right _ _
      linarith only [hs.2, this, hδ]
    have hld := hlδ (ht_sub hs) hdist
    rw [Real.dist_eq, abs_lt] at hld
    exact ⟨by linarith only [hl_nn, hld.1, hr], by linarith only [hld.2, hr]⟩
  have hchain := hasDerivWithinAt_comp_moving_interface_Icc
    (w := w_hat) (wx := spaceDeriv w_hat) (wt := timeDeriv w_hat)
    ((continuousOn_spaceDeriv hU_h hu1_h).mono hrect)
    ((continuousOn_timeDeriv hU_h hu1_h).mono hrect)
    (fun x hx s hs ↦ (hasDerivAt_spaceDeriv hU_h hu1_h (hrect ⟨hx, hs⟩)).hasDerivWithinAt)
    (fun x hx s hs ↦ (hasDerivWithinAt_timeDeriv hU_h hu1_h (hrect ⟨hx, hs⟩)).mono ht_sub)
    hl_maps ⟨le_rfl, ht_le_t2⟩ ((hl_deriv t ht).mono ht_sub)
  have hcongr_int : HasDerivWithinAt (fun s ↦ w_hat (l s) s) 0 (Icc t₁ t₂) t :=
    (hasDerivWithinAt_const t (Icc t₁ t₂) (0 : ℝ)).congr
      (fun s hs ↦ hbcL_hat s (ht_sub hs)) (hbcL_hat t ht)
  exact (hchain.derivWithin (uniqueDiffOn_Icc ht_lt_t2 t ⟨le_rfl, ht_le_t2⟩)).symm.trans
    (hcongr_int.derivWithin (uniqueDiffOn_Icc ht_lt_t2 t ⟨le_rfl, ht_le_t2⟩))

lemma quadForm_coupling_bound {P_ctrl Q_ctrl : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ_ctrl_pos : Q_ctrl.PosDef)
    {d₄ : ℝ} (hd₄_pos : 0 < d₄)
    (X_hat_t B L : Fin 2 → ℝ) (wh_tip ux_tip CX : ℝ) :
    let q_ctrl_min : ℝ := hQ_ctrl_pos.isHermitian.minEigenvalue
    let C_P2 : ℝ := (P_ctrl 0 0 ^ 2 + P_ctrl 0 1 ^ 2) + (P_ctrl 1 0 ^ 2 + P_ctrl 1 1 ^ 2)
    let B_sq : ℝ := ∑ i : Fin 2, B i ^ 2
    let L_sq : ℝ := ∑ i : Fin 2, L i ^ 2
    let C_R : ℝ := (6 * d₄ / q_ctrl_min) * C_P2 * B_sq
    let Xh_sq : ℝ := ∑ i : Fin 2, X_hat_t i ^ 2
    let R_hat_t : Fin 2 → ℝ := wh_tip • B + ux_tip • B + CX • L
    d₄ * (-dotProduct X_hat_t (Q_ctrl *ᵥ X_hat_t) +
      2 * dotProduct (P_ctrl *ᵥ X_hat_t) R_hat_t) ≤
      -(d₄ * q_ctrl_min / 2) * Xh_sq +
        C_R * wh_tip ^ 2 +
        ((6 * d₄ / q_ctrl_min) * C_P2 * B_sq) * ux_tip ^ 2 +
        ((6 * d₄ / q_ctrl_min) * C_P2 * L_sq) * CX ^ 2 := by
  intro q_ctrl_min C_P2 B_sq L_sq C_R Xh_sq R_hat_t
  have hq_ctrl_min : 0 < q_ctrl_min := hQ_ctrl_pos.minEigenvalue_pos
  have hCP2_nn : 0 ≤ C_P2 := by dsimp [C_P2]; positivity
  have hB_nn : 0 ≤ B_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hL_nn : 0 ≤ L_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hXh_nn : 0 ≤ Xh_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdot_eq : dotProduct X_hat_t X_hat_t = Xh_sq := by
    simp only [dotProduct, Xh_sq, Fin.sum_univ_two, sq]
  have hQ_bd : -dotProduct X_hat_t (Q_ctrl *ᵥ X_hat_t) ≤ -q_ctrl_min * Xh_sq := by
    have hr := hQ_ctrl_pos.isHermitian.minEigenvalue_mul_dotProduct_le X_hat_t
    rw [hdot_eq] at hr
    dsimp only [q_ctrl_min]; linarith only [hr]
  have hPX_sq : (∑ i : Fin 2, (P_ctrl *ᵥ X_hat_t) i ^ 2) ≤ C_P2 * Xh_sq := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, C_P2, Xh_sq]
    have h0 := sq_nonneg (P_ctrl 0 0 * X_hat_t 1 - P_ctrl 0 1 * X_hat_t 0)
    have h1 := sq_nonneg (P_ctrl 1 0 * X_hat_t 1 - P_ctrl 1 1 * X_hat_t 0)
    nlinarith only [h0, h1]
  have hR_sq : (∑ i : Fin 2, R_hat_t i ^ 2) ≤
      3 * B_sq * wh_tip ^ 2 + 3 * B_sq * ux_tip ^ 2 + 3 * L_sq * CX ^ 2 := by
    dsimp only [R_hat_t, B_sq, L_sq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    have hs0 := sq_nonneg (wh_tip * B 0 - ux_tip * B 0)
    have hs0' := sq_nonneg ((wh_tip * B 0 + ux_tip * B 0) - 2 * (CX * L 0))
    have hs1 := sq_nonneg (wh_tip * B 1 - ux_tip * B 1)
    have hs1' := sq_nonneg ((wh_tip * B 1 + ux_tip * B 1) - 2 * (CX * L 1))
    nlinarith only [hs0, hs0', hs1, hs1']
  have hcross : 2 * dotProduct (P_ctrl *ᵥ X_hat_t) R_hat_t ≤
      (q_ctrl_min / 2) * Xh_sq + (2 / q_ctrl_min) * (C_P2 *
        (3 * B_sq * wh_tip ^ 2 + 3 * B_sq * ux_tip ^ 2 + 3 * L_sq * CX ^ 2)) := by
    rcases hXh_nn.eq_or_lt with h0 | hpos
    · have hX0 : X_hat_t 0 = 0 ∧ X_hat_t 1 = 0 := by
        have hsum : X_hat_t 0 ^ 2 + X_hat_t 1 ^ 2 = 0 := by
          simpa [Xh_sq, Fin.sum_univ_two] using h0.symm
        exact ⟨sq_eq_zero_iff.mp (by nlinarith only [hsum, sq_nonneg (X_hat_t 1)]),
          sq_eq_zero_iff.mp (by nlinarith only [hsum, sq_nonneg (X_hat_t 0)])⟩
      have hdot0 : dotProduct (P_ctrl *ᵥ X_hat_t) R_hat_t = 0 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hX0.1, hX0.2]
      rw [hdot0, mul_zero, ← h0]
      have hRbd_nn : 0 ≤ 3 * B_sq * wh_tip ^ 2 + 3 * B_sq * ux_tip ^ 2 + 3 * L_sq * CX ^ 2 := by
        positivity
      positivity
    · have hcs := dotProduct_finTwo_sq_le' (P_ctrl *ᵥ X_hat_t) R_hat_t
      have hPR : (∑ i : Fin 2, (P_ctrl *ᵥ X_hat_t) i ^ 2) * (∑ i : Fin 2, R_hat_t i ^ 2) ≤
          (C_P2 * Xh_sq) * (3 * B_sq * wh_tip ^ 2 + 3 * B_sq * ux_tip ^ 2 + 3 * L_sq * CX ^ 2) :=
        mul_le_mul hPX_sq hR_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (mul_nonneg hCP2_nn hXh_nn)
      have hsq := sq_nonneg (q_ctrl_min * Xh_sq - 2 * dotProduct (P_ctrl *ᵥ X_hat_t) R_hat_t)
      have hmul : (2 * dotProduct (P_ctrl *ᵥ X_hat_t) R_hat_t) * (2 * q_ctrl_min * Xh_sq) ≤
          q_ctrl_min ^ 2 * Xh_sq ^ 2 +
            4 * ((C_P2 * Xh_sq) *
              (3 * B_sq * wh_tip ^ 2 + 3 * B_sq * ux_tip ^ 2 + 3 * L_sq * CX ^ 2)) := by
        nlinarith only [hsq, hcs, hPR]
      have hrhs : ((q_ctrl_min / 2) * Xh_sq + (2 / q_ctrl_min) * (C_P2 *
            (3 * B_sq * wh_tip ^ 2 + 3 * B_sq * ux_tip ^ 2 + 3 * L_sq * CX ^ 2))) *
          (2 * q_ctrl_min * Xh_sq) =
          q_ctrl_min ^ 2 * Xh_sq ^ 2 +
            4 * ((C_P2 * Xh_sq) *
              (3 * B_sq * wh_tip ^ 2 + 3 * B_sq * ux_tip ^ 2 + 3 * L_sq * CX ^ 2)) := by
        field_simp [hq_ctrl_min.ne']
        ring
      have hden : 0 < 2 * q_ctrl_min * Xh_sq := by positivity
      exact le_of_mul_le_mul_right (hmul.trans_eq hrhs.symm) hden
  have hm := mul_le_mul_of_nonneg_left (add_le_add hQ_bd hcross) hd₄_pos.le
  have hr : d₄ * (-q_ctrl_min * Xh_sq + ((q_ctrl_min / 2) * Xh_sq +
      (2 / q_ctrl_min) * (C_P2 * (3 * B_sq * wh_tip ^ 2 +
        3 * B_sq * ux_tip ^ 2 + 3 * L_sq * CX ^ 2)))) =
      -(d₄ * q_ctrl_min / 2) * Xh_sq +
        C_R * wh_tip ^ 2 +
        ((6 * d₄ / q_ctrl_min) * C_P2 * B_sq) * ux_tip ^ 2 +
        ((6 * d₄ / q_ctrl_min) * C_P2 * L_sq) * CX ^ 2 := by
    dsimp only [C_R]; ring
  linarith only [hm, hr]

lemma young_intervalIntegral (L a B : ℝ) (hL : 0 ≤ L) (ha : 0 < a)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L)) (hg : ContinuousOn g (Icc 0 L))
    (hB : (∫ x in (0 : ℝ)..L, g x ^ 2) ≤ B) (c : ℝ) :
    c * (∫ x in (0 : ℝ)..L, f x * g x) ≤
      a * (∫ x in (0 : ℝ)..L, f x ^ 2) + (1 / (4 * a)) * (c ^ 2 * B) := by
  have hden : 0 < 4 * a := by positivity
  have hpt : ∀ x ∈ Icc 0 L,
      c * (f x * g x) ≤ a * f x ^ 2 + (1 / (4 * a)) * (c ^ 2 * g x ^ 2) := fun x _ ↦ by
    have hsq := sq_nonneg (2 * a * f x - c * g x)
    have hmul : (c * (f x * g x)) * (4 * a) ≤ 4 * a ^ 2 * f x ^ 2 + c ^ 2 * g x ^ 2 := by
      nlinarith only [hsq]
    have hrhs : (a * f x ^ 2 + (1 / (4 * a)) * (c ^ 2 * g x ^ 2)) * (4 * a) =
        4 * a ^ 2 * f x ^ 2 + c ^ 2 * g x ^ 2 := by
      field_simp [ha.ne']
    exact le_of_mul_le_mul_right (hmul.trans_eq hrhs.symm) hden
  have hi_f2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume 0 L :=
    (hf.pow 2).intervalIntegrable_of_Icc hL
  have hi_g2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume 0 L :=
    (hg.pow 2).intervalIntegrable_of_Icc hL
  have hi_lhs : IntervalIntegrable (fun x ↦ c * (f x * g x)) volume 0 L :=
    ((hf.mul hg).const_mul c).intervalIntegrable_of_Icc hL
  have hi_rhs : IntervalIntegrable (fun x ↦ a * f x ^ 2 + (1 / (4 * a)) * (c ^ 2 * g x ^ 2))
      volume 0 L :=
    (hi_f2.const_mul a).add ((hi_g2.const_mul (c ^ 2)).const_mul (1 / (4 * a)))
  have hmono := intervalIntegral.integral_mono_on hL hi_lhs hi_rhs hpt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi_f2.const_mul a)
      ((hi_g2.const_mul (c ^ 2)).const_mul (1 / (4 * a))),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  have hnn : 0 ≤ (1 / (4 * a)) * c ^ 2 := by positivity
  have hB_mul : (1 / (4 * a)) * (c ^ 2 * ∫ x in (0 : ℝ)..L, g x ^ 2) ≤
      (1 / (4 * a)) * (c ^ 2 * B) :=
    (mul_assoc _ _ _).symm.trans_le
      ((mul_le_mul_of_nonneg_left hB hnn).trans_eq (mul_assoc _ _ _))
  linarith only [hmono, hB_mul]

theorem controller_slice_L2_bounds (p : AxonParams)
    {l_bar lam gamma₁ l₁ l₂ k₁ k₂ M_obs M_c lt : ℝ}
    (hlt_nn : 0 ≤ lt) (hlt_le : lt ≤ l_bar)
    (hM_obs_pos : 0 < M_obs) (hM_c_pos : 0 < M_c)
    (hbox_obs : ∀ q ∈ Icc (0 : ℝ) l_bar ×ˢ Icc (0 : ℝ) l_bar,
      |observerKernelP p lam gamma₁ q| ≤ M_obs)
    (hbox_k : ∀ r ∈ Icc (0 : ℝ) l_bar ×ˢ Icc (0 : ℝ) l_bar,
      |Function.uncurry (controllerKernelKCorrected p k₁ k₂) r| ≤ M_c)
    (hbox_φ : ∀ ξ ∈ Icc (-l_bar) l_bar, ∀ i : Fin 2,
      |controllerPhiCorrected p k₁ k₂ ξ i| ≤ M_c ∧
      |deriv (controllerPhiCorrected p k₁ k₂) ξ i| ≤ M_c)
    (X_hat_t : Fin 2 → ℝ) :
    let k := controllerKernelKCorrected p k₁ k₂
    let p₁ : ℝ → ℝ → ℝ := fun x y ↦ -(p.D * observerKernelP p lam gamma₁ (x, y))
    let φ := controllerPhiCorrected p k₁ k₂
    let E : ℝ → ℝ := fun x ↦
      dotProduct (deriv φ (x - lt)) X_hat_t - k x lt * dotProduct (plantH p) X_hat_t
    let F_err : ℝ → ℝ := fun x ↦
      p₁ x lt - (∫ y in x..lt, k x y * p₁ y lt) - dotProduct (φ (x - lt)) (plantB p)
    let F_X : ℝ → ℝ := fun x ↦ -dotProduct (φ (x - lt)) (observerGainVec l₁ l₂)
    ContinuousOn E (Icc 0 lt) ∧
    ContinuousOn F_err (Icc 0 lt) ∧
    ContinuousOn F_X (Icc 0 lt) ∧
    (∫ x in (0 : ℝ)..lt, E x ^ 2) ≤
      l_bar * (4 * M_c ^ 2 + 2 * M_c ^ 2 * (∑ i : Fin 2, plantH p i ^ 2)) *
        (∑ i : Fin 2, X_hat_t i ^ 2) ∧
    (∫ x in (0 : ℝ)..lt, F_err x ^ 2) ≤
      l_bar * (p.D * M_obs + l_bar * M_c * p.D * M_obs +
        M_c * (|plantB p 0| + |plantB p 1|)) ^ 2 ∧
    (∫ x in (0 : ℝ)..lt, F_X x ^ 2) ≤ l_bar * (M_c * (|l₁| + |l₂|)) ^ 2 := by
  intro k p₁ φ E F_err F_X
  have hD : 0 < p.D := p.hD
  have hsub_icc : Icc (0 : ℝ) lt ⊆ Icc 0 l_bar := Icc_subset_Icc_right hlt_le
  have hk1 : ContDiff ℝ 1 (Function.uncurry k) :=
    (contDiff_controllerKernelKCorrected p k₁ k₂).of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := (contDiff_controllerPhiCorrected p k₁ k₂).of_le (by norm_num)
  have hp₁1 : ContDiff ℝ 1 (Function.uncurry p₁) :=
    ((contDiff_const.mul (contDiff_observerKernelP p lam gamma₁)).neg).of_le (by norm_num)
  have hE_sl : ContinuousOn E (Icc 0 lt) := by
    have hdφ : Continuous (deriv φ) :=
      ((show ContDiff ℝ ((0 : WithTop ℕ∞) + 1) φ from hφ1)).deriv'.continuous
    have hc1 : Continuous (fun x ↦ dotProduct (deriv φ (x - lt)) X_hat_t) := by
      have heq : (fun x ↦ dotProduct (deriv φ (x - lt)) X_hat_t) =
          fun x ↦ deriv φ (x - lt) 0 * X_hat_t 0 + deriv φ (x - lt) 1 * X_hat_t 1 := by
        ext x; simp [dotProduct, Fin.sum_univ_two]
      rw [heq]
      exact (((continuous_apply 0).comp (hdφ.comp (continuous_id.sub continuous_const))).mul
        continuous_const).add
        (((continuous_apply 1).comp (hdφ.comp (continuous_id.sub continuous_const))).mul
          continuous_const)
    have hc2 : Continuous (fun x ↦ k x lt * dotProduct (plantH p) X_hat_t) :=
      (hk1.continuous.comp (continuous_id.prodMk continuous_const)).mul continuous_const
    exact (hc1.sub hc2).continuousOn
  have hFerr_sl : ContinuousOn F_err (Icc 0 lt) := by
    have hc1 : ContinuousOn (fun x ↦ p₁ x lt) (Icc 0 lt) :=
      (hp₁1.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    have hc2 : ContinuousOn (fun x ↦ ∫ y in x..lt, k x y * p₁ y lt) (Icc 0 lt) := by
      have hcont' := intervalIntegral.continuousOn_volterra_kernel_prod (E := ℝ)
        (K := k) (F := fun y _ ↦ p₁ y lt) (s := fun _ ↦ lt)
        (A := 0) (B := lt) (t₁ := 0) (t₂ := lt)
        hk1.continuous.continuousOn
        ((hp₁1.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn.comp
          continuousOn_fst fun _ hp ↦ hp.1)
        continuousOn_const fun _ _ ↦ ⟨hlt_nn, le_rfl⟩
      have hcomp := hcont'.comp (continuousOn_id.prodMk continuousOn_id) fun x hx ↦ ⟨hx, hx⟩
      exact hcomp.congr fun x _ ↦ by simp [Function.uncurry]
    have hc3 : ContinuousOn (fun x ↦ dotProduct (φ (x - lt)) (plantB p)) (Icc 0 lt) := by
      have heq : (fun x ↦ dotProduct (φ (x - lt)) (plantB p)) =
          fun x ↦ φ (x - lt) 0 * plantB p 0 + φ (x - lt) 1 * plantB p 1 := by
        ext x; simp [dotProduct, Fin.sum_univ_two]
      rw [heq]
      exact ((((continuous_apply 0).comp
        (hφ1.continuous.comp (continuous_id.sub continuous_const))).mul
        continuous_const).add
        (((continuous_apply 1).comp (hφ1.continuous.comp (continuous_id.sub continuous_const))).mul
          continuous_const)).continuousOn
    exact (hc1.sub hc2).sub hc3
  have hFX_sl : ContinuousOn F_X (Icc 0 lt) := by
    have heq : F_X = fun x ↦ -(φ (x - lt) 0 * observerGainVec l₁ l₂ 0 +
        φ (x - lt) 1 * observerGainVec l₁ l₂ 1) := by
      ext x; simp [F_X, dotProduct, Fin.sum_univ_two]
    rw [heq]
    exact ((((continuous_apply 0).comp
      (hφ1.continuous.comp (continuous_id.sub continuous_const))).mul
      continuous_const).add
      (((continuous_apply 1).comp (hφ1.continuous.comp (continuous_id.sub continuous_const))).mul
        continuous_const)).neg.continuousOn
  set H_sq : ℝ := ∑ i : Fin 2, plantH p i ^ 2
  set Xh_sq : ℝ := ∑ i : Fin 2, X_hat_t i ^ 2
  have hH_nn : 0 ≤ H_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hXh_nn : 0 ≤ Xh_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨hE_sl, hFerr_sl, hFX_sl, ?_, ?_, ?_⟩
  · have hpt : ∀ x ∈ Icc 0 lt, E x ^ 2 ≤ (4 * M_c ^ 2 + 2 * M_c ^ 2 * H_sq) * Xh_sq := by
      intro x hx
      have hξ : x - lt ∈ Icc (-l_bar) l_bar :=
        ⟨by linarith [hx.1, hx.2, hlt_le], by linarith [hx.2, hlt_nn, hlt_le]⟩
      have hd0 := (hbox_φ (x - lt) hξ 0).2
      have hd1 := (hbox_φ (x - lt) hξ 1).2
      have hk_bd := hbox_k (x, lt) ⟨hsub_icc hx, ⟨hlt_nn, hlt_le⟩⟩
      have h1 : dotProduct (deriv φ (x - lt)) X_hat_t ^ 2 ≤ (2 * M_c ^ 2) * Xh_sq := by
        have hcs := dotProduct_finTwo_sq_le' (deriv φ (x - lt)) X_hat_t
        have hs0 : deriv φ (x - lt) 0 ^ 2 ≤ M_c ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd0 2
        have hs1 : deriv φ (x - lt) 1 ^ 2 ≤ M_c ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
        have hsum_le : (∑ i : Fin 2, deriv φ (x - lt) i ^ 2) ≤ 2 * M_c ^ 2 := by
          simp only [Fin.sum_univ_two]; linarith only [hs0, hs1]
        have hm := mul_le_mul_of_nonneg_right hsum_le hXh_nn
        dsimp only [Xh_sq] at hm; linarith only [hcs, hm]
      have h2 : (k x lt * dotProduct (plantH p) X_hat_t) ^ 2 ≤ M_c ^ 2 * H_sq * Xh_sq := by
        rw [mul_pow]
        have hksq : k x lt ^ 2 ≤ M_c ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hk_bd 2
        have hcs := dotProduct_finTwo_sq_le' (plantH p) X_hat_t
        have hm := mul_le_mul hksq hcs (sq_nonneg _) (sq_nonneg M_c)
        have hr : M_c ^ 2 * ((∑ i : Fin 2, plantH p i ^ 2) * (∑ i : Fin 2, X_hat_t i ^ 2)) =
            M_c ^ 2 * H_sq * Xh_sq := by dsimp only [H_sq, Xh_sq]; ring
        linarith only [hm, hr]
      have hsq := sq_nonneg (dotProduct (deriv φ (x - lt)) X_hat_t +
        k x lt * dotProduct (plantH p) X_hat_t)
      dsimp only [E]; nlinarith only [hsq, h1, h2]
    have hmono := intervalIntegral.integral_mono_on hlt_nn
      ((hE_sl.pow 2).intervalIntegrable_of_Icc hlt_nn) (intervalIntegrable_const (μ := volume)) hpt
    dsimp only [Pi.pow_apply] at hmono
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hlen := mul_le_mul_of_nonneg_right hlt_le
      (show 0 ≤ (4 * M_c ^ 2 + 2 * M_c ^ 2 * H_sq) * Xh_sq by positivity)
    linarith only [hmono, hlen,
      show l_bar * ((4 * M_c ^ 2 + 2 * M_c ^ 2 * H_sq) * Xh_sq) =
        l_bar * (4 * M_c ^ 2 + 2 * M_c ^ 2 * H_sq) * Xh_sq by ring]
  · set B_err : ℝ := p.D * M_obs + l_bar * M_c * p.D * M_obs +
      M_c * (|plantB p 0| + |plantB p 1|)
    have hpt : ∀ x ∈ Icc 0 lt, F_err x ^ 2 ≤ B_err ^ 2 := by
      intro x hx
      have hξ : x - lt ∈ Icc (-l_bar) l_bar :=
        ⟨by linarith [hx.1, hx.2, hlt_le], by linarith [hx.2, hlt_nn, hlt_le]⟩
      have hb1 : |p₁ x lt| ≤ p.D * M_obs := by
        dsimp only [p₁]; rw [abs_neg, abs_mul, abs_of_pos hD]
        exact mul_le_mul_of_nonneg_left (hbox_obs (x, lt) ⟨hsub_icc hx, ⟨hlt_nn, hlt_le⟩⟩) hD.le
      have hb2 : |∫ y in x..lt, k x y * p₁ y lt| ≤ l_bar * M_c * p.D * M_obs := by
        have hconst : ∀ y ∈ uIoc x lt, ‖k x y * p₁ y lt‖ ≤ M_c * (p.D * M_obs) := by
          intro y hy
          rw [uIoc_of_le hx.2] at hy
          have hy_icc : y ∈ Icc 0 lt := ⟨hx.1.trans hy.1.le, hy.2⟩
          rw [Real.norm_eq_abs, abs_mul]
          have hk_y := hbox_k (x, y) ⟨hsub_icc hx, hsub_icc hy_icc⟩
          have hp_y : |p₁ y lt| ≤ p.D * M_obs := by
            dsimp only [p₁]; rw [abs_neg, abs_mul, abs_of_pos hD]
            exact mul_le_mul_of_nonneg_left
              (hbox_obs (y, lt) ⟨hsub_icc hy_icc, ⟨hlt_nn, hlt_le⟩⟩) hD.le
          exact mul_le_mul hk_y hp_y (abs_nonneg _) hM_c_pos.le
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const hconst
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.2)] at hint
        have hlen : lt - x ≤ l_bar := by linarith [hx.1, hlt_le]
        have hm := mul_le_mul_of_nonneg_right hlen
          (show 0 ≤ M_c * (p.D * M_obs) by positivity)
        have heq : l_bar * (M_c * (p.D * M_obs)) = l_bar * M_c * p.D * M_obs := by ring
        linarith only [hint, hm, heq]
      have hb3 : |dotProduct (φ (x - lt)) (plantB p)| ≤
          M_c * (|plantB p 0| + |plantB p 1|) := by
        simp only [dotProduct, Fin.sum_univ_two]
        have htri := abs_add_le (φ (x - lt) 0 * plantB p 0) (φ (x - lt) 1 * plantB p 1)
        rw [abs_mul, abs_mul] at htri
        have hm0 := mul_le_mul_of_nonneg_right (hbox_φ (x - lt) hξ 0).1 (abs_nonneg (plantB p 0))
        have hm1 := mul_le_mul_of_nonneg_right (hbox_φ (x - lt) hξ 1).1 (abs_nonneg (plantB p 1))
        linarith only [htri, hm0, hm1]
      have habs : |F_err x| ≤ B_err := by
        dsimp only [F_err, B_err]
        have h1 := abs_sub (p₁ x lt - ∫ y in x..lt, k x y * p₁ y lt)
          (dotProduct (φ (x - lt)) (plantB p))
        have h2 := abs_sub (p₁ x lt) (∫ y in x..lt, k x y * p₁ y lt)
        linarith only [h1, h2, hb1, hb2, hb3]
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hmono := intervalIntegral.integral_mono_on hlt_nn
      ((hFerr_sl.pow 2).intervalIntegrable_of_Icc hlt_nn)
      (intervalIntegrable_const (μ := volume)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_right hlt_le (sq_nonneg _))
  · have hpt : ∀ x ∈ Icc 0 lt, F_X x ^ 2 ≤ (M_c * (|l₁| + |l₂|)) ^ 2 := by
      intro x hx
      have hξ : x - lt ∈ Icc (-l_bar) l_bar :=
        ⟨by linarith [hx.1, hx.2, hlt_le], by linarith [hx.2, hlt_nn, hlt_le]⟩
      have habs : |F_X x| ≤ M_c * (|l₁| + |l₂|) := by
        dsimp only [F_X]; rw [abs_neg]
        simp only [dotProduct, Fin.sum_univ_two, observerGainVec_apply]
        have htri := abs_add_le (φ (x - lt) 0 * l₁) (φ (x - lt) 1 * l₂)
        rw [abs_mul, abs_mul] at htri
        have hm0 := mul_le_mul_of_nonneg_right (hbox_φ (x - lt) hξ 0).1 (abs_nonneg l₁)
        have hm1 := mul_le_mul_of_nonneg_right (hbox_φ (x - lt) hξ 1).1 (abs_nonneg l₂)
        linarith only [htri, hm0, hm1]
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hmono := intervalIntegral.integral_mono_on hlt_nn
      ((hFX_sl.pow 2).intervalIntegrable_of_Icc hlt_nn)
      (intervalIntegrable_const (μ := volume)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_right hlt_le (sq_nonneg _))

end ClosedLoopBernoulli

end Papers.arxiv_2203_16733

end
