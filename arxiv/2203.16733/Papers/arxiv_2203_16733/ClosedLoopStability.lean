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

public import Papers.arxiv_2203_16733.ClosedLoopEnergy

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import PaperLib.MeasureTheory.Integral.MovingBoundaryWedge

/-!
# Closed-Loop Output-Feedback Lyapunov Analysis (Lemma 2)

This module proves Lemma 2 of Cenk Demir, Shumon Koga, and Miroslav
Krstic, *"Neuron Growth Output-Feedback Control by PDE Backstepping"* (`arXiv:2203.16733v1`):
under bounded axon length `0 < l(t) ≤ \bar{l}` and bounded growth speed `|\dot{l}(t)| ≤ \bar{v}`,
the composite closed-loop Lyapunov functional `V_{tot}(t)` defined in `ClosedLoopEnergy`
satisfies the Bernoulli differential inequality
`\dot{V}_{tot}(t) ≤ -\alpha V_{tot}(t) + \beta V_{tot}(t)^{3/2}`.

All results are proved under standard Lean axioms.

## Main declarations

* `closedLoop_lyapunov_bernoulli`: Lemma 2, proving
  `\dot{V}_{tot}(t) ≤ -\alpha V_{tot}(t) + \beta V_{tot}(t)^{3/2}` on `[0, ∞)`.
-/

public section

namespace Papers.arxiv_2203_16733

open Filter MeasureTheory Set
open scoped ContDiff Interval Matrix Topology

section ClosedLoopBernoulli

/-- Controller-subsystem Lyapunov derivative estimate for Lemma 2:
bounds `\dot{\hat{V}}_1 + \dot{\hat{V}}_2 + \dot{\hat{V}}_0` in terms of the controller energy,
the nonlinear growth term `\dot{l}(t)^2 \|\hat{X}(t)\|^2`, and observer injection terms. -/
private theorem controller_Vhat_deriv_bound (p : AxonParams)
    {l l' : ℝ → ℝ} {l_bar v_bar lam gamma₁ gamma₂ l₁ l₂ k₁ k₂ M_obs M_c d₃ d₄ α : ℝ}
    {P_ctrl Q_ctrl : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_ctrl_pos : P_ctrl.PosDef) (hQ_ctrl_pos : Q_ctrl.PosDef)
    (hl_len : HasBoundedAxonLength l l_bar)
    (hl_spd : HasBoundedGrowthSpeed l l' v_bar)
    (hl'_cont : ContinuousOn l' (Set.Ici 0))
    (hv_bar1 : v_bar ≤ p.D / (8 * l_bar))
    (hgamma₂ : p.a / p.D ≤ gamma₂)
    (hM_obs_pos : 0 < M_obs) (hM_c_pos : 0 < M_c)
    (hbox_obs : ∀ q ∈ Icc (0 : ℝ) l_bar ×ˢ Icc (0 : ℝ) l_bar,
      |observerKernelP p lam gamma₁ q| ≤ M_obs)
    (hbox_k : ∀ r ∈ Icc (0 : ℝ) l_bar ×ˢ Icc (0 : ℝ) l_bar,
      |Function.uncurry (controllerKernelKCorrected p k₁ k₂) r| ≤ M_c)
    (hbox_φ : ∀ ξ ∈ Icc (-l_bar) l_bar, ∀ i : Fin 2,
      |controllerPhiCorrected p k₁ k₂ ξ i| ≤ M_c ∧
      |deriv (controllerPhiCorrected p k₁ k₂) ξ i| ≤ M_c)
    (hd₃_pos : 0 < d₃) (hd₄_pos : 0 < d₄) (hα_pos : 0 < α)
    (hd₃_0 : (((1 / 2 : ℝ) * (p.D * gamma₂ ^ 2 / l_bar) + 1) / (p.a / 2)) ≤ d₃)
    (hd₃_x : (((2 * p.a ^ 2 / p.D) + 1 / 2) / p.D) ≤ d₃)
    (hd₄_eq : d₄ = (1 / 4 : ℝ) * p.D * hQ_ctrl_pos.isHermitian.minEigenvalue /
      (12 * l_bar * ((P_ctrl 0 0 ^ 2 + P_ctrl 0 1 ^ 2) + (P_ctrl 1 0 ^ 2 + P_ctrl 1 1 ^ 2)) *
        (∑ i : Fin 2, plantB p i ^ 2) + 1))
    (hα_g : α ≤ p.g) (hα_one : α ≤ 1)
    (hα_q : α ≤ hQ_ctrl_pos.isHermitian.minEigenvalue /
      (2 * hP_ctrl_pos.isHermitian.maxEigenvalue))
    (hα_g2 : α ≤ 2 / gamma₂)
    {u_tilde w_hat : ℝ → ℝ → ℝ} {X_tilde X_hat : ℝ → Fin 2 → ℝ}
    (htar_ctrl : IsControllerTargetSol p w_hat X_hat u_tilde X_tilde l l'
      (controllerKernelKCorrected p k₁ k₂)
      (fun x y ↦ -(p.D * observerKernelP p lam gamma₁ (x, y)))
      (controllerPhiCorrected p k₁ k₂) k₁ k₂ l₁ l₂ gamma₂)
    {t : ℝ} (ht : 0 ≤ t) :
    let H_sq : ℝ := ∑ i : Fin 2, plantH p i ^ 2
    let B_sq : ℝ := ∑ i : Fin 2, plantB p i ^ 2
    let L_sq : ℝ := ∑ i : Fin 2, observerGainVec l₁ l₂ i ^ 2
    let C_E : ℝ := l_bar * (4 * M_c ^ 2 + 2 * M_c ^ 2 * H_sq)
    let B_err : ℝ := p.D * M_obs + l_bar * M_c * p.D * M_obs +
      M_c * (|plantB p 0| + |plantB p 1|)
    let C_Ferr : ℝ := l_bar * B_err ^ 2
    let C_FX : ℝ := l_bar * (M_c * (|l₁| + |l₂|)) ^ 2
    let q_ctrl_min : ℝ := hQ_ctrl_pos.isHermitian.minEigenvalue
    let C_P2 : ℝ :=
      (P_ctrl 0 0 ^ 2 + P_ctrl 0 1 ^ 2) + (P_ctrl 1 0 ^ 2 + P_ctrl 1 1 ^ 2)
    let C_nonlin : ℝ := (3 * d₃ / (2 * p.g) + 2 / p.D) * C_E
    let C_inj_ux : ℝ := (3 * d₃ / (2 * p.g) + 2 / p.D) * C_Ferr +
      (6 * d₄ / q_ctrl_min) * C_P2 * B_sq
    let C_inj_CX : ℝ := (3 * d₃ / (2 * p.g) + 2 / p.D) * C_FX +
      (6 * d₄ / q_ctrl_min) * C_P2 * L_sq
    let R_hat_t : Fin 2 → ℝ :=
      spaceDeriv w_hat (l t) t • plantB p + spaceDeriv u_tilde (l t) t • plantB p +
        (dotProduct measC (X_tilde t)) • observerGainVec l₁ l₂
    let Vhat₁₁' : ℝ :=
      (1 / 2 : ℝ) * d₃ * w_hat (l t) t ^ 2 * l' t +
        d₃ * ∫ x in (0 : ℝ)..(l t), w_hat x t * timeDeriv w_hat x t
    let Vhat₁₂' : ℝ :=
      (1 / 2 : ℝ) * spaceDeriv w_hat (l t) t ^ 2 * l' t +
        spaceDeriv w_hat (l t) t * timeDeriv w_hat (l t) t -
        spaceDeriv w_hat 0 t * timeDeriv w_hat 0 t -
        ∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t * timeDeriv w_hat x t
    let Vhat₂' : ℝ :=
      d₄ * (-dotProduct (X_hat t) (Q_ctrl *ᵥ X_hat t) +
        2 * dotProduct (P_ctrl *ᵥ X_hat t) R_hat_t)
    let Vhat₀' : ℝ := gamma₂ * w_hat 0 t * timeDeriv w_hat 0 t
    Vhat₁₁' + Vhat₁₂' + Vhat₂' + Vhat₀' ≤
      -α * ((1 / 2 : ℝ) * d₃ * (∫ x in (0 : ℝ)..(l t), w_hat x t ^ 2) +
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(l t), spaceDeriv w_hat x t ^ 2) +
        d₄ * dotProduct (X_hat t) (P_ctrl *ᵥ X_hat t) + (gamma₂ / 2) * w_hat 0 t ^ 2) +
      C_nonlin * (l' t ^ 2 * (∑ i : Fin 2, X_hat t i ^ 2)) +
      C_inj_ux * spaceDeriv u_tilde (l t) t ^ 2 +
      C_inj_CX * dotProduct measC (X_tilde t) ^ 2 := by
  intro H_sq B_sq L_sq C_E B_err C_Ferr C_FX q_ctrl_min C_P2 C_nonlin C_inj_ux C_inj_CX
    R_hat_t Vhat₁₁' Vhat₁₂' Vhat₂' Vhat₀'
  have ⟨hD, ha, hg⟩ : 0 < p.D ∧ 0 < p.a ∧ 0 < p.g := ⟨p.hD, p.ha, p.hg⟩
  have hl_bar : 0 < l_bar := hl_len.1
  have hgamma₂_pos : 0 < gamma₂ := lt_of_lt_of_le (div_pos ha hD) hgamma₂
  have hDgamma₂ : p.a ≤ p.D * gamma₂ := by linarith [(div_le_iff₀ hD).mp hgamma₂]
  have hq_ctrl_min : 0 < q_ctrl_min := hQ_ctrl_pos.minEigenvalue_pos
  have hp_ctrl_max : 0 < hP_ctrl_pos.isHermitian.maxEigenvalue :=
    hP_ctrl_pos.minEigenvalue_pos.trans_le hP_ctrl_pos.isHermitian.minEigenvalue_le_maxEigenvalue
  have hCP2_nn : 0 ≤ C_P2 := by dsimp [C_P2]; positivity
  have hB_nn : 0 ≤ B_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let C_R : ℝ := (6 * d₄ / q_ctrl_min) * C_P2 * B_sq
  have hCR_nn : 0 ≤ C_R := by dsimp [C_R]; positivity
  have hl_pos : 0 < l t := (hl_len.2 t ht).1
  have hl_nn : 0 ≤ l t := hl_pos.le
  have hl_le : l t ≤ l_bar := (hl_len.2 t ht).2
  have hv_abs : |l' t| ≤ v_bar := hl_spd.2.2 t ht
  rcases htar_ctrl with ⟨hw_hat_reg, hpde_hat, hbc0_hat, hbcL_hat, _⟩
  rcases hw_hat_reg with ⟨U_h, hU_h, hlU_h, hu1_h, hux1_h⟩
  have hw_hat_reg' : IsMovingDomainReg w_hat l := ⟨U_h, hU_h, hlU_h, hu1_h, hux1_h⟩
  have hp_uhp : ∀ x ∈ Icc (0 : ℝ) (l t), (x, t) ∈ U_h ∩ halfPlanePos := fun x hx ↦
    ⟨hlU_h ⟨ht, hx.1, hx.2⟩, trivial, ht⟩
  have hwh_sl : ContinuousOn (fun x ↦ w_hat x t) (Icc 0 (l t)) :=
    hu1_h.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ hp_uhp x hx
  have hwhx_sl : ContinuousOn (fun x ↦ spaceDeriv w_hat x t) (Icc 0 (l t)) :=
    (continuousOn_spaceDeriv hU_h hu1_h).comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ hp_uhp x hx
  have hwhxx_sl : ContinuousOn (fun x ↦ spaceDeriv2 w_hat x t) (Icc 0 (l t)) :=
    (continuousOn_spaceDeriv2 hU_h hux1_h).comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ hp_uhp x hx
  set I_wh := ∫ x in (0 : ℝ)..(l t), w_hat x t ^ 2
  set I_whx := ∫ x in (0 : ℝ)..(l t), spaceDeriv w_hat x t ^ 2
  set I_whxx := ∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t ^ 2
  set Xh_sq := ∑ i : Fin 2, X_hat t i ^ 2
  have hIwh_nn : 0 ≤ I_wh := intervalIntegral.integral_nonneg hl_nn fun _ _ ↦ sq_nonneg _
  have hIwhx_nn : 0 ≤ I_whx := intervalIntegral.integral_nonneg hl_nn fun _ _ ↦ sq_nonneg _
  have hIwhxx_nn : 0 ≤ I_whxx := intervalIntegral.integral_nonneg hl_nn fun _ _ ↦ sq_nonneg _
  have hXh_nn : 0 ≤ Xh_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let k := controllerKernelKCorrected p k₁ k₂
  let p₁ : ℝ → ℝ → ℝ := fun x y ↦ -(p.D * observerKernelP p lam gamma₁ (x, y))
  let φ := controllerPhiCorrected p k₁ k₂
  let E : ℝ → ℝ := fun x ↦
    dotProduct (deriv φ (x - l t)) (X_hat t) - k x (l t) * dotProduct (plantH p) (X_hat t)
  let F_err : ℝ → ℝ := fun x ↦
    p₁ x (l t) - (∫ y in x..(l t), k x y * p₁ y (l t)) - dotProduct (φ (x - l t)) (plantB p)
  let F_X : ℝ → ℝ := fun x ↦ -dotProduct (φ (x - l t)) (observerGainVec l₁ l₂)
  obtain ⟨hE_sl, hFerr_sl, hFX_sl, hE_int_bound, hFerr_int_bound, hFX_int_bound⟩ :
      ContinuousOn E (Icc 0 (l t)) ∧
      ContinuousOn F_err (Icc 0 (l t)) ∧
      ContinuousOn F_X (Icc 0 (l t)) ∧
      (∫ x in (0 : ℝ)..(l t), E x ^ 2) ≤ C_E * Xh_sq ∧
      (∫ x in (0 : ℝ)..(l t), F_err x ^ 2) ≤ C_Ferr ∧
      (∫ x in (0 : ℝ)..(l t), F_X x ^ 2) ≤ C_FX :=
    controller_slice_L2_bounds p hl_nn hl_le hM_obs_pos hM_c_pos
      hbox_obs hbox_k hbox_φ (X_hat t)
  have hibp_wh : (∫ x in (0 : ℝ)..(l t), w_hat x t * spaceDeriv2 w_hat x t) =
      -gamma₂ * w_hat 0 t ^ 2 - I_whx := by
    have hibp := intervalIntegral.integral_mul_deriv2_eq_of_nonneg hl_nn hwh_sl hwhx_sl
      (fun x hx ↦ hasDerivAt_spaceDeriv hU_h hu1_h (hp_uhp x (Ioo_subset_Icc_self hx)))
      (fun x hx ↦ hasDerivAt_spaceDeriv2 hU_h hux1_h (hp_uhp x (Ioo_subset_Icc_self hx)))
      (hwhxx_sl.intervalIntegrable_of_Icc hl_nn)
    rw [hbcL_hat t ht, hbc0_hat t ht] at hibp
    have h0sq : w_hat 0 t * (gamma₂ * w_hat 0 t) = gamma₂ * w_hat 0 t ^ 2 := by ring
    linarith only [hibp, h0sq]
  have hibp_wh_adv : (∫ x in (0 : ℝ)..(l t), w_hat x t * spaceDeriv w_hat x t) =
      -(w_hat 0 t ^ 2 / 2) := by
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) (l t),
        HasDerivAt (fun y ↦ w_hat y t ^ 2) (2 * (w_hat x t * spaceDeriv w_hat x t)) x := by
      intro x hx
      have hd := hasDerivAt_spaceDeriv hU_h hu1_h (hp_uhp x (Ioo_subset_Icc_self hx))
      exact ((hd.mul hd).congr_deriv (by ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ sq (w_hat y t))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl_nn (hwh_sl.pow 2)
      hderiv (((hwh_sl.mul hwhx_sl).const_mul 2).intervalIntegrable_of_Icc hl_nn)
    dsimp only [Pi.pow_apply] at hftc
    rw [intervalIntegral.integral_const_mul, hbcL_hat t ht] at hftc
    linarith only [hftc]
  set ux_tip := spaceDeriv u_tilde (l t) t
  set CX := dotProduct measC (X_tilde t)
  have hint_wh_wt : (∫ x in (0 : ℝ)..(l t), w_hat x t * timeDeriv w_hat x t) =
      p.D * (-gamma₂ * w_hat 0 t ^ 2 - I_whx) + p.a * (w_hat 0 t ^ 2 / 2) - p.g * I_wh +
        l' t * (∫ x in (0 : ℝ)..(l t), w_hat x t * E x) +
        ux_tip * (∫ x in (0 : ℝ)..(l t), w_hat x t * F_err x) +
        CX * (∫ x in (0 : ℝ)..(l t), w_hat x t * F_X x) := by
    have hcongr : (∫ x in (0 : ℝ)..(l t), w_hat x t * timeDeriv w_hat x t) =
        ∫ x in (0 : ℝ)..(l t),
          (p.D * (w_hat x t * spaceDeriv2 w_hat x t) -
            p.a * (w_hat x t * spaceDeriv w_hat x t) -
            p.g * (w_hat x t ^ 2) +
            l' t * (w_hat x t * E x) +
            ux_tip * (w_hat x t * F_err x) +
            CX * (w_hat x t * F_X x)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hl_nn] at hx
      rw [hpde_hat (x, t) ⟨ht, hx.1, hx.2⟩]
      dsimp only [E, F_err, F_X, ux_tip, CX, k, p₁, φ]
      simp only [dotProduct_smul, smul_eq_mul]
      have hpull := intervalIntegral.integral_mul_const (μ := volume)
        (spaceDeriv u_tilde (l t) t)
        (fun y ↦ controllerKernelKCorrected p k₁ k₂ x y *
          -(p.D * observerKernelP p lam gamma₁ (y, l t))) (a := x) (b := l t)
      rw [hpull]
      ring
    have hi1 : IntervalIntegrable (fun x ↦ p.D * (w_hat x t * spaceDeriv2 w_hat x t))
        volume 0 (l t) := ((hwh_sl.mul hwhxx_sl).const_mul p.D).intervalIntegrable_of_Icc hl_nn
    have hi2 : IntervalIntegrable (fun x ↦ p.a * (w_hat x t * spaceDeriv w_hat x t))
        volume 0 (l t) := ((hwh_sl.mul hwhx_sl).const_mul p.a).intervalIntegrable_of_Icc hl_nn
    have hi3 : IntervalIntegrable (fun x ↦ p.g * (w_hat x t ^ 2))
        volume 0 (l t) := ((hwh_sl.pow 2).const_mul p.g).intervalIntegrable_of_Icc hl_nn
    have hi4 : IntervalIntegrable (fun x ↦ l' t * (w_hat x t * E x))
        volume 0 (l t) := ((hwh_sl.mul hE_sl).const_mul (l' t)).intervalIntegrable_of_Icc hl_nn
    have hi5 : IntervalIntegrable (fun x ↦ ux_tip * (w_hat x t * F_err x))
        volume 0 (l t) := ((hwh_sl.mul hFerr_sl).const_mul ux_tip).intervalIntegrable_of_Icc hl_nn
    have hi6 : IntervalIntegrable (fun x ↦ CX * (w_hat x t * F_X x))
        volume 0 (l t) := ((hwh_sl.mul hFX_sl).const_mul CX).intervalIntegrable_of_Icc hl_nn
    rw [hcongr,
      intervalIntegral.integral_add ((((hi1.sub hi2).sub hi3).add hi4).add hi5) hi6,
      intervalIntegral.integral_add (((hi1.sub hi2).sub hi3).add hi4) hi5,
      intervalIntegral.integral_add ((hi1.sub hi2).sub hi3) hi4,
      intervalIntegral.integral_sub (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hibp_wh, hibp_wh_adv]
    ring
  have hint_whxx_wt : (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t * timeDeriv w_hat x t) =
      p.D * I_whxx -
        p.a * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t * spaceDeriv w_hat x t) -
        p.g * (-gamma₂ * w_hat 0 t ^ 2 - I_whx) +
        l' t * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t * E x) +
        ux_tip * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t * F_err x) +
        CX * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t * F_X x) := by
    have hcongr : (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t * timeDeriv w_hat x t) =
        ∫ x in (0 : ℝ)..(l t),
          (p.D * (spaceDeriv2 w_hat x t ^ 2) -
            p.a * (spaceDeriv2 w_hat x t * spaceDeriv w_hat x t) -
            p.g * (w_hat x t * spaceDeriv2 w_hat x t) +
            l' t * (spaceDeriv2 w_hat x t * E x) +
            ux_tip * (spaceDeriv2 w_hat x t * F_err x) +
            CX * (spaceDeriv2 w_hat x t * F_X x)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hl_nn] at hx
      rw [hpde_hat (x, t) ⟨ht, hx.1, hx.2⟩]
      dsimp only [E, F_err, F_X, ux_tip, CX, k, p₁, φ]
      simp only [dotProduct_smul, smul_eq_mul]
      have hpull := intervalIntegral.integral_mul_const (μ := volume)
        (spaceDeriv u_tilde (l t) t)
        (fun y ↦ controllerKernelKCorrected p k₁ k₂ x y *
          -(p.D * observerKernelP p lam gamma₁ (y, l t))) (a := x) (b := l t)
      rw [hpull]
      ring
    have hi1 : IntervalIntegrable (fun x ↦ p.D * (spaceDeriv2 w_hat x t ^ 2))
        volume 0 (l t) := ((hwhxx_sl.pow 2).const_mul p.D).intervalIntegrable_of_Icc hl_nn
    have hi2 : IntervalIntegrable (fun x ↦ p.a * (spaceDeriv2 w_hat x t * spaceDeriv w_hat x t))
        volume 0 (l t) := ((hwhxx_sl.mul hwhx_sl).const_mul p.a).intervalIntegrable_of_Icc hl_nn
    have hi3 : IntervalIntegrable (fun x ↦ p.g * (w_hat x t * spaceDeriv2 w_hat x t))
        volume 0 (l t) := ((hwh_sl.mul hwhxx_sl).const_mul p.g).intervalIntegrable_of_Icc hl_nn
    have hi4 : IntervalIntegrable (fun x ↦ l' t * (spaceDeriv2 w_hat x t * E x))
        volume 0 (l t) := ((hwhxx_sl.mul hE_sl).const_mul (l' t)).intervalIntegrable_of_Icc hl_nn
    have hi5 : IntervalIntegrable (fun x ↦ ux_tip * (spaceDeriv2 w_hat x t * F_err x))
        volume 0 (l t) := ((hwhxx_sl.mul hFerr_sl).const_mul ux_tip).intervalIntegrable_of_Icc hl_nn
    have hi6 : IntervalIntegrable (fun x ↦ CX * (spaceDeriv2 w_hat x t * F_X x))
        volume 0 (l t) := ((hwhxx_sl.mul hFX_sl).const_mul CX).intervalIntegrable_of_Icc hl_nn
    rw [hcongr,
      intervalIntegral.integral_add ((((hi1.sub hi2).sub hi3).add hi4).add hi5) hi6,
      intervalIntegral.integral_add (((hi1.sub hi2).sub hi3).add hi4) hi5,
      intervalIntegral.integral_add ((hi1.sub hi2).sub hi3) hi4,
      intervalIntegral.integral_sub (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hibp_wh]
  have hinterface_hat : timeDeriv w_hat (l t) t + l' t * spaceDeriv w_hat (l t) t = 0 :=
    moving_interface_eq_zero hw_hat_reg' hl_spd.2.1 hl'_cont hbcL_hat ht hl_nn
  have hg6 : 0 < p.g / 6 := div_pos hg (by norm_num)
  have hD8 : 0 < p.D / 8 := div_pos hD (by norm_num)
  have hy_11_E := young_intervalIntegral (l t) (p.g / 6) _ hl_nn hg6 hwh_sl hE_sl hE_int_bound
    (l' t)
  have hy_11_Ferr := young_intervalIntegral (l t) (p.g / 6) _ hl_nn hg6 hwh_sl hFerr_sl
    hFerr_int_bound ux_tip
  have hy_11_FX := young_intervalIntegral (l t) (p.g / 6) _ hl_nn hg6 hwh_sl hFX_sl
    hFX_int_bound CX
  have hy_12_E := young_intervalIntegral (l t) (p.D / 8) _ hl_nn hD8 hwhxx_sl hE_sl hE_int_bound
    (-l' t)
  have hy_12_Ferr := young_intervalIntegral (l t) (p.D / 8) _ hl_nn hD8 hwhxx_sl hFerr_sl
    hFerr_int_bound (-ux_tip)
  have hy_12_FX := young_intervalIntegral (l t) (p.D / 8) _ hl_nn hD8 hwhxx_sl hFX_sl
    hFX_int_bound (-CX)
  have hy_adv : p.a * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t * spaceDeriv w_hat x t) ≤
      (p.D / 8) * I_whxx + (2 * p.a ^ 2 / p.D) * I_whx := by
    have hy := young_intervalIntegral (l t) (p.D / 8) I_whx hl_nn hD8 hwhxx_sl hwhx_sl le_rfl p.a
    have hcoeff : (1 : ℝ) / (4 * (p.D / 8)) * (p.a ^ 2 * I_whx) = (2 * p.a ^ 2 / p.D) * I_whx := by
      field_simp [hD.ne']; ring
    linarith only [hy, hcoeff]
  have hagmon_whxL : spaceDeriv w_hat (l t) t ^ 2 ≤
      2 * gamma₂ ^ 2 * w_hat 0 t ^ 2 + 2 * l_bar * I_whxx := by
    have hag := intervalIntegral.sq_right_le_two_mul_left_add_two_mul_integral_deriv_sq hl_nn
      hwhx_sl
      (fun x hx ↦ hasDerivAt_spaceDeriv2 hU_h hux1_h (hp_uhp x (Ioo_subset_Icc_self hx)))
      (hwhxx_sl.intervalIntegrable_of_Icc hl_nn)
      ((hwhxx_sl.pow 2).intervalIntegrable_of_Icc hl_nn)
    rw [hbc0_hat t ht] at hag
    have h0sq : (gamma₂ * w_hat 0 t) ^ 2 = gamma₂ ^ 2 * w_hat 0 t ^ 2 := by ring
    have hlen : 2 * l t * I_whxx ≤ 2 * l_bar * I_whxx :=
      mul_le_mul_of_nonneg_right (by linarith only [hl_le]) hIwhxx_nn
    linarith only [hag, h0sq, hlen]
  have hv_le : -v_bar ≤ l' t ∧ l' t ≤ v_bar := abs_le.mp hv_abs
  have hlt_whxL : -(1 / 2 : ℝ) * l' t * spaceDeriv w_hat (l t) t ^ 2 ≤
      (p.D / (16 * l_bar)) * spaceDeriv w_hat (l t) t ^ 2 := by
    have hhalf : (1 / 2 : ℝ) * (p.D / (8 * l_bar)) = p.D / (16 * l_bar) := by ring
    have h1 : -(1 / 2 : ℝ) * l' t ≤ p.D / (16 * l_bar) := by
      linarith only [hv_le.1, hv_bar1, hhalf]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hVhat2_bound : Vhat₂' ≤
      -(d₄ * q_ctrl_min / 2) * Xh_sq +
        C_R * spaceDeriv w_hat (l t) t ^ 2 +
        ((6 * d₄ / q_ctrl_min) * C_P2 * B_sq) * ux_tip ^ 2 +
        ((6 * d₄ / q_ctrl_min) * C_P2 * L_sq) * CX ^ 2 :=
    quadForm_coupling_bound (P_ctrl := P_ctrl) hQ_ctrl_pos hd₄_pos (X_hat t) (plantB p)
      (observerGainVec l₁ l₂) (spaceDeriv w_hat (l t) t) ux_tip CX
  have hCR_whxx : (p.D / (16 * l_bar) + C_R) * spaceDeriv w_hat (l t) t ^ 2 ≤
      ((1 / 2 : ℝ) * (p.D * gamma₂ ^ 2 / l_bar)) * w_hat 0 t ^ 2 +
        (3 / 8 : ℝ) * p.D * I_whxx := by
    have hCR_le : C_R * (2 * l_bar) ≤ (1 / 4 : ℝ) * p.D := by
      have hden_ne : (12 * l_bar * C_P2 * B_sq + 1) ≠ 0 := by positivity
      have hd4_bd : d₄ * (12 * l_bar * C_P2 * B_sq + 1) = (1 / 4 : ℝ) * p.D * q_ctrl_min := by
        rw [hd₄_eq]; exact div_mul_cancel₀ _ hden_ne
      have h1 : C_R * (2 * l_bar) * q_ctrl_min = d₄ * (12 * l_bar * C_P2 * B_sq) := by
        dsimp only [C_R]
        have hstep : 6 * d₄ / q_ctrl_min * C_P2 * B_sq * (2 * l_bar) * q_ctrl_min =
            (d₄ * (12 * l_bar * C_P2 * B_sq)) * (q_ctrl_min / q_ctrl_min) := by ring
        rw [hstep, div_self hq_ctrl_min.ne', mul_one]
      have h2 : d₄ * (12 * l_bar * C_P2 * B_sq) ≤ d₄ * (12 * l_bar * C_P2 * B_sq + 1) := by
        nlinarith only [hd₄_pos]
      exact le_of_mul_le_mul_right (h1.trans_le (h2.trans_eq hd4_bd)) hq_ctrl_min
    have hCR_g : C_R * (2 * gamma₂ ^ 2) ≤ (1 / 4 : ℝ) * (p.D * gamma₂ ^ 2 / l_bar) := by
      have heq : C_R * (2 * gamma₂ ^ 2) = (C_R * (2 * l_bar)) * (gamma₂ ^ 2 / l_bar) := by
        have hstep : C_R * (2 * l_bar) * (gamma₂ ^ 2 / l_bar) =
            C_R * (2 * gamma₂ ^ 2) * (l_bar / l_bar) := by ring
        rw [hstep, div_self hl_bar.ne', mul_one]
      have hm := mul_le_mul_of_nonneg_right hCR_le (div_nonneg (sq_nonneg gamma₂) hl_bar.le)
      have heq2 : (1 / 4 : ℝ) * p.D * (gamma₂ ^ 2 / l_bar) =
          (1 / 4 : ℝ) * (p.D * gamma₂ ^ 2 / l_bar) := by ring
      linarith only [heq, hm, heq2]
    have hmul := mul_le_mul_of_nonneg_left (a := p.D / (16 * l_bar) + C_R) hagmon_whxL
      (add_nonneg (div_nonneg hD.le (mul_nonneg (by norm_num) hl_bar.le)) hCR_nn)
    have hexp : (p.D / (16 * l_bar) + C_R) * (2 * gamma₂ ^ 2 * w_hat 0 t ^ 2 + 2 * l_bar * I_whxx) =
        ((1 / 8 : ℝ) * (p.D * gamma₂ ^ 2 / l_bar) + C_R * (2 * gamma₂ ^ 2)) * w_hat 0 t ^ 2 +
          ((1 / 8 : ℝ) * p.D + C_R * (2 * l_bar)) * I_whxx := by
      have hterm : p.D / (16 * l_bar) * (2 * l_bar) = (1 / 8 : ℝ) * p.D := by
        have hstep : p.D / (16 * l_bar) * (2 * l_bar) = (1 / 8 : ℝ) * p.D * (l_bar / l_bar) := by
          ring
        rw [hstep, div_self hl_bar.ne', mul_one]
      calc (p.D / (16 * l_bar) + C_R) * (2 * gamma₂ ^ 2 * w_hat 0 t ^ 2 + 2 * l_bar * I_whxx)
          = (p.D / (16 * l_bar) * (2 * gamma₂ ^ 2) + C_R * (2 * gamma₂ ^ 2)) * w_hat 0 t ^ 2 +
              (p.D / (16 * l_bar) * (2 * l_bar) + C_R * (2 * l_bar)) * I_whxx := by ring
        _ = ((1 / 8 : ℝ) * (p.D * gamma₂ ^ 2 / l_bar) + C_R * (2 * gamma₂ ^ 2)) * w_hat 0 t ^ 2 +
              ((1 / 8 : ℝ) * p.D + C_R * (2 * l_bar)) * I_whxx := by
            rw [hterm]; ring
    have hw0_pos : 0 ≤ p.D * gamma₂ ^ 2 / l_bar :=
      div_nonneg (mul_nonneg hD.le (sq_nonneg gamma₂)) hl_bar.le
    have hw0_c : (1 / 8 : ℝ) * (p.D * gamma₂ ^ 2 / l_bar) + C_R * (2 * gamma₂ ^ 2) ≤
        (1 / 2 : ℝ) * (p.D * gamma₂ ^ 2 / l_bar) := by
      linarith only [hCR_g, hw0_pos]
    have hw0_le :
        ((1 / 8 : ℝ) * (p.D * gamma₂ ^ 2 / l_bar) + C_R * (2 * gamma₂ ^ 2)) * w_hat 0 t ^ 2 ≤
        ((1 / 2 : ℝ) * (p.D * gamma₂ ^ 2 / l_bar)) * w_hat 0 t ^ 2 :=
      mul_le_mul_of_nonneg_right hw0_c (sq_nonneg _)
    have hwxx_c : (1 / 8 : ℝ) * p.D + C_R * (2 * l_bar) ≤ (3 / 8 : ℝ) * p.D := by
      linarith only [hCR_le]
    have hwxx_le : ((1 / 8 : ℝ) * p.D + C_R * (2 * l_bar)) * I_whxx ≤ (3 / 8 : ℝ) * p.D * I_whxx :=
      mul_le_mul_of_nonneg_right hwxx_c hIwhxx_nn
    exact (hmul.trans_eq hexp).trans (add_le_add hw0_le hwxx_le)
  have hd₃_0_bound : d₃ * (p.a / 2) - d₃ * p.D * gamma₂ ≤ -(d₃ * (p.a / 2)) := by
    nlinarith only [hd₃_pos, hDgamma₂]
  have hd₃_0_cancel : -(d₃ * (p.a / 2)) * w_hat 0 t ^ 2 +
      ((1 / 2 : ℝ) * (p.D * gamma₂ ^ 2 / l_bar)) * w_hat 0 t ^ 2 ≤
      -α * ((gamma₂ / 2) * w_hat 0 t ^ 2) := by
    have h1 : (1 / 2 : ℝ) * (p.D * gamma₂ ^ 2 / l_bar) + 1 ≤ d₃ * (p.a / 2) :=
      (div_le_iff₀ (half_pos ha)).mp hd₃_0
    have h3 : α * (gamma₂ / 2) ≤ 1 := by linarith only [(le_div_iff₀ hgamma₂_pos).mp hα_g2]
    have h4 : -(d₃ * (p.a / 2)) + (1 / 2 : ℝ) * (p.D * gamma₂ ^ 2 / l_bar) ≤
        -α * (gamma₂ / 2) := by linarith only [h1, h3]
    linarith only [mul_le_mul_of_nonneg_right h4 (sq_nonneg (w_hat 0 t))]
  have hd₃_x_cancel : -(d₃ * p.D) * I_whx + (2 * p.a ^ 2 / p.D) * I_whx ≤
      -α * ((1 / 2 : ℝ) * I_whx) := by
    have h1 : (2 * p.a ^ 2 / p.D) + 1 / 2 ≤ d₃ * p.D := (div_le_iff₀ hD).mp hd₃_x
    have h3 : -(d₃ * p.D) + (2 * p.a ^ 2 / p.D) ≤ -α * (1 / 2 : ℝ) := by linarith only [h1, hα_one]
    linarith only [mul_le_mul_of_nonneg_right h3 hIwhx_nn]
  have hwh_cancel : -(d₃ * p.g / 2) * I_wh ≤ -α * ((1 / 2 : ℝ) * d₃ * I_wh) := by
    have h2 : α * ((1 / 2 : ℝ) * d₃) ≤ d₃ * p.g / 2 := by nlinarith only [hα_g, hd₃_pos]
    linarith only [mul_le_mul_of_nonneg_right h2 hIwh_nn]
  have hXh_cancel : -(d₄ * q_ctrl_min / 2) * Xh_sq ≤
      -α * (d₄ * dotProduct (X_hat t) (P_ctrl *ᵥ X_hat t)) := by
    have h2 : α * (2 * hP_ctrl_pos.isHermitian.maxEigenvalue) ≤ q_ctrl_min :=
      (le_div_iff₀ (mul_pos two_pos hp_ctrl_max)).mp hα_q
    have hdot_eq : dotProduct (X_hat t) (X_hat t) = Xh_sq := by
      simp only [dotProduct, Xh_sq, Fin.sum_univ_two, sq]
    have hP_le : dotProduct (X_hat t) (P_ctrl *ᵥ X_hat t) ≤
        hP_ctrl_pos.isHermitian.maxEigenvalue * Xh_sq :=
      (hP_ctrl_pos.isHermitian.dotProduct_le_maxEigenvalue_mul (X_hat t)).trans_eq
        (by rw [hdot_eq])
    have h3 : α * (d₄ * dotProduct (X_hat t) (P_ctrl *ᵥ X_hat t)) ≤
        d₄ * (α * hP_ctrl_pos.isHermitian.maxEigenvalue * Xh_sq) := by
      have heq : α * (d₄ * dotProduct (X_hat t) (P_ctrl *ᵥ X_hat t)) =
          d₄ * (α * dotProduct (X_hat t) (P_ctrl *ᵥ X_hat t)) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hP_le hα_pos.le).trans_eq (mul_assoc _ _ _).symm) hd₄_pos.le
    have h4 : α * hP_ctrl_pos.isHermitian.maxEigenvalue * Xh_sq ≤ (q_ctrl_min / 2) * Xh_sq :=
      mul_le_mul_of_nonneg_right (by linarith only [h2]) hXh_nn
    have h5 : d₄ * ((q_ctrl_min / 2) * Xh_sq) = (d₄ * q_ctrl_min / 2) * Xh_sq := by ring
    linarith only [h3, mul_le_mul_of_nonneg_left h4 hd₄_pos.le, h5]
  have hVhat11 : Vhat₁₁' ≤
      -(d₃ * (p.a / 2)) * w_hat 0 t ^ 2 - d₃ * p.D * I_whx - (d₃ * p.g / 2) * I_wh +
        (3 * d₃ / (2 * p.g)) * (l' t ^ 2 * C_E * Xh_sq) +
        (3 * d₃ / (2 * p.g)) * (C_Ferr * ux_tip ^ 2) +
        (3 * d₃ / (2 * p.g)) * (C_FX * CX ^ 2) := by
    dsimp only [Vhat₁₁']
    rw [hbcL_hat t ht, hint_wh_wt]
    have h0_mul := mul_le_mul_of_nonneg_right hd₃_0_bound (sq_nonneg (w_hat 0 t))
    have hsplit : (1 / 2 : ℝ) * d₃ * 0 ^ 2 * l' t +
        d₃ * (p.D * (-gamma₂ * w_hat 0 t ^ 2 - I_whx) + p.a * (w_hat 0 t ^ 2 / 2) - p.g * I_wh +
          l' t * (∫ x in (0 : ℝ)..(l t), w_hat x t * E x) +
          ux_tip * (∫ x in (0 : ℝ)..(l t), w_hat x t * F_err x) +
          CX * (∫ x in (0 : ℝ)..(l t), w_hat x t * F_X x)) =
        (d₃ * (p.a / 2) - d₃ * p.D * gamma₂) * w_hat 0 t ^ 2 - d₃ * p.D * I_whx -
          d₃ * p.g * I_wh +
          d₃ * (l' t * (∫ x in (0 : ℝ)..(l t), w_hat x t * E x)) +
          d₃ * (ux_tip * (∫ x in (0 : ℝ)..(l t), w_hat x t * F_err x)) +
          d₃ * (CX * (∫ x in (0 : ℝ)..(l t), w_hat x t * F_X x)) := by ring
    have hyE : d₃ * (l' t * (∫ x in (0 : ℝ)..(l t), w_hat x t * E x)) ≤
        d₃ * ((p.g / 6) * I_wh + (1 / (4 * (p.g / 6))) * (l' t ^ 2 * (C_E * Xh_sq))) :=
      mul_le_mul_of_nonneg_left hy_11_E hd₃_pos.le
    have hyFe : d₃ * (ux_tip * (∫ x in (0 : ℝ)..(l t), w_hat x t * F_err x)) ≤
        d₃ * ((p.g / 6) * I_wh + (1 / (4 * (p.g / 6))) * (ux_tip ^ 2 * C_Ferr)) :=
      mul_le_mul_of_nonneg_left hy_11_Ferr hd₃_pos.le
    have hyFX : d₃ * (CX * (∫ x in (0 : ℝ)..(l t), w_hat x t * F_X x)) ≤
        d₃ * ((p.g / 6) * I_wh + (1 / (4 * (p.g / 6))) * (CX ^ 2 * C_FX)) :=
      mul_le_mul_of_nonneg_left hy_11_FX hd₃_pos.le
    have hcoeff_g : d₃ * ((p.g / 6) * I_wh + (1 / (4 * (p.g / 6))) * (l' t ^ 2 * (C_E * Xh_sq))) +
        d₃ * ((p.g / 6) * I_wh + (1 / (4 * (p.g / 6))) * (ux_tip ^ 2 * C_Ferr)) +
        d₃ * ((p.g / 6) * I_wh + (1 / (4 * (p.g / 6))) * (CX ^ 2 * C_FX)) - d₃ * p.g * I_wh =
        -(d₃ * p.g / 2) * I_wh + (3 * d₃ / (2 * p.g)) * (l' t ^ 2 * C_E * Xh_sq) +
          (3 * d₃ / (2 * p.g)) * (C_Ferr * ux_tip ^ 2) +
          (3 * d₃ / (2 * p.g)) * (C_FX * CX ^ 2) := by
      have hinv : (1 : ℝ) / (4 * (p.g / 6)) = 3 / (2 * p.g) := by
        rw [div_eq_div_iff (mul_ne_zero (by norm_num) hg6.ne') (mul_ne_zero (by norm_num) hg.ne')]
        ring
      rw [hinv]; ring
    rw [hsplit]
    linarith only [h0_mul, hyE, hyFe, hyFX, hcoeff_g]
  have hVhat12 : Vhat₁₂' + Vhat₀' ≤
      -(1 / 2 : ℝ) * l' t * spaceDeriv w_hat (l t) t ^ 2 -
        (1 / 2 : ℝ) * p.D * I_whxx + (2 * p.a ^ 2 / p.D) * I_whx +
        (2 / p.D) * (l' t ^ 2 * C_E * Xh_sq) +
        (2 / p.D) * (C_Ferr * ux_tip ^ 2) +
        (2 / p.D) * (C_FX * CX ^ 2) := by
    dsimp only [Vhat₁₂', Vhat₀']
    rw [hint_whxx_wt, hbc0_hat t ht]
    have htop : spaceDeriv w_hat (l t) t * timeDeriv w_hat (l t) t =
        -l' t * spaceDeriv w_hat (l t) t ^ 2 := by
      have : timeDeriv w_hat (l t) t = -l' t * spaceDeriv w_hat (l t) t := by
        linarith only [hinterface_hat]
      rw [this]; ring
    rw [htop]
    have hpg_w0 : 0 ≤ p.g * gamma₂ * w_hat 0 t ^ 2 :=
      mul_nonneg (mul_nonneg hg.le hgamma₂_pos.le) (sq_nonneg _)
    have hpg_wx : 0 ≤ p.g * I_whx := mul_nonneg hg.le hIwhx_nn
    have hsplit : (1 / 2 : ℝ) * spaceDeriv w_hat (l t) t ^ 2 * l' t +
        -l' t * spaceDeriv w_hat (l t) t ^ 2 -
        gamma₂ * w_hat 0 t * timeDeriv w_hat 0 t -
        (p.D * I_whxx -
          p.a * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t * spaceDeriv w_hat x t) -
          p.g * (-gamma₂ * w_hat 0 t ^ 2 - I_whx) +
          l' t * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t * E x) +
          ux_tip * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t * F_err x) +
          CX * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t * F_X x)) +
        gamma₂ * w_hat 0 t * timeDeriv w_hat 0 t =
        -(1 / 2 : ℝ) * l' t * spaceDeriv w_hat (l t) t ^ 2 - p.D * I_whxx +
          p.a * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t * spaceDeriv w_hat x t) +
          (-l' t * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t * E x)) +
          (-ux_tip * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t * F_err x)) +
          (-CX * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t * F_X x)) -
          p.g * gamma₂ * w_hat 0 t ^ 2 - p.g * I_whx := by ring
    have hcoeff : 5 * ((p.D / 8) * I_whxx) - p.D * I_whxx +
        (1 / (4 * (p.D / 8))) * ((-l' t) ^ 2 * (C_E * Xh_sq)) +
        (1 / (4 * (p.D / 8))) * ((-ux_tip) ^ 2 * C_Ferr) +
        (1 / (4 * (p.D / 8))) * ((-CX) ^ 2 * C_FX) =
        -(3 / 8 : ℝ) * p.D * I_whxx + (2 / p.D) * (l' t ^ 2 * C_E * Xh_sq) +
          (2 / p.D) * (C_Ferr * ux_tip ^ 2) + (2 / p.D) * (C_FX * CX ^ 2) := by
      have hinv : (1 : ℝ) / (4 * (p.D / 8)) = 2 / p.D := by
        rw [div_eq_div_iff (mul_ne_zero (by norm_num) hD8.ne') hD.ne']; ring
      rw [hinv]; ring
    have hy12E : -l' t * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t * E x) ≤
        (p.D / 8) * I_whxx + (1 / (4 * (p.D / 8))) * ((-l' t) ^ 2 * (C_E * Xh_sq)) := hy_12_E
    have hy12F : -ux_tip * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t * F_err x) ≤
        (p.D / 8) * I_whxx + (1 / (4 * (p.D / 8))) * ((-ux_tip) ^ 2 * C_Ferr) := hy_12_Ferr
    have hy12X : -CX * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t * F_X x) ≤
        (p.D / 8) * I_whxx + (1 / (4 * (p.D / 8))) * ((-CX) ^ 2 * C_FX) := hy_12_FX
    have hwxx_sub : -(1 / 2 : ℝ) * p.D * I_whxx ≤ -(3 / 8 : ℝ) * p.D * I_whxx := by
      nlinarith only [hD, hIwhxx_nn]
    rw [hsplit]
    linarith only [hy_adv, hy12E, hy12F, hy12X, hpg_w0, hpg_wx, hcoeff, hwxx_sub]
  have hcoeff_inj : (3 * d₃ / (2 * p.g)) * (l' t ^ 2 * C_E * Xh_sq) +
      (2 / p.D) * (l' t ^ 2 * C_E * Xh_sq) +
      ((3 * d₃ / (2 * p.g)) * (C_Ferr * ux_tip ^ 2) + (2 / p.D) * (C_Ferr * ux_tip ^ 2) +
        ((6 * d₄ / q_ctrl_min) * C_P2 * B_sq) * ux_tip ^ 2) +
      ((3 * d₃ / (2 * p.g)) * (C_FX * CX ^ 2) + (2 / p.D) * (C_FX * CX ^ 2) +
        ((6 * d₄ / q_ctrl_min) * C_P2 * L_sq) * CX ^ 2) =
      C_nonlin * (l' t ^ 2 * Xh_sq) + C_inj_ux * ux_tip ^ 2 + C_inj_CX * CX ^ 2 := by
    dsimp only [C_nonlin, C_inj_ux, C_inj_CX]; ring
  have hwxx_cancel : -(1 / 2 : ℝ) * p.D * I_whxx + (3 / 8 : ℝ) * p.D * I_whxx ≤ 0 := by
    nlinarith only [hD, hIwhxx_nn]
  linarith only [hVhat11, hVhat12, hVhat2_bound, hlt_whxL, hCR_whxx,
    hd₃_0_cancel, hd₃_x_cancel, hwh_cancel, hXh_cancel, hcoeff_inj, hwxx_cancel]

/-- **Lemma 2**: under bounded axon length `0 < l t ≤ l_bar`, bounded
growth speed `|l' t| ≤ v_bar ≤ min (g / (3 γ₂)) (min (D / (8 l_bar)) ((g + λ) / (2 γ₁)))`,
`λ > 0`, `a / D ≤ γ₁`, `a / D ≤ γ₂`, and Hurwitz-stable observer and controller matrices
`A - L C` and `A + B K`, there exist positive weights `c₁, d₁, d₂, d₃, d₄ > 0` and constants
`α > 0`, `β > 0` such that `\dot{V}_{tot}(t) ≤ -α V_{tot}(t) + β V_{tot}(t)^{3/2}` for all
`t ≥ 0`. -/
theorem closedLoop_lyapunov_bernoulli (p : AxonParams) {l l' : ℝ → ℝ}
    {l_bar v_bar lam gamma₁ gamma₂ l₁ l₂ k₁ k₂ : ℝ}
    (hl_len : HasBoundedAxonLength l l_bar)
    (hl_spd : HasBoundedGrowthSpeed l l' v_bar)
    (hl'_cont : ContinuousOn l' (Set.Ici 0))
    (hv_bar : v_bar ≤ min (p.g / (3 * gamma₂))
      (min (p.D / (8 * l_bar)) ((p.g + lam) / (2 * gamma₁))))
    (hlam : 0 < lam) (hgamma₁ : p.a / p.D ≤ gamma₁) (hgamma₂ : p.a / p.D ≤ gamma₂)
    {P_obs Q_obs P_ctrl Q_ctrl : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_obs_symm : P_obs.IsSymm) (hP_obs_pos : P_obs.PosDef) (hQ_obs_pos : Q_obs.PosDef)
    (hlyap_obs : (observerErrorMat p l₁ l₂)ᵀ * P_obs + P_obs * observerErrorMat p l₁ l₂ = -Q_obs)
    (hP_ctrl_symm : P_ctrl.IsSymm) (hP_ctrl_pos : P_ctrl.PosDef) (hQ_ctrl_pos : Q_ctrl.PosDef)
    (hlyap_ctrl : (closedLoopMat p k₁ k₂)ᵀ * P_ctrl + P_ctrl * closedLoopMat p k₁ k₂ = -Q_ctrl) :
    ∃ c₁ d₁ d₂ d₃ d₄ α β : ℝ,
      0 < c₁ ∧ 0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧ 0 < d₄ ∧ 0 < α ∧ 0 < β ∧
      ∀ {u_tilde w_hat : ℝ → ℝ → ℝ} {X_tilde X_hat : ℝ → Fin 2 → ℝ},
        IsMovingDomainReg u_tilde l →
        (∀ t ≥ 0, l' t = p.r_g * (X_tilde t 0 + X_hat t 0)) →
        IsObserverTargetSol p (observerBkstFwd p lam gamma₁ l u_tilde) X_tilde l l'
          (fun x y ↦ observerKernelQ p lam gamma₁ (x, y)) l₁ l₂ lam gamma₁ →
        IsControllerTargetSol p w_hat X_hat u_tilde X_tilde l l'
          (controllerKernelKCorrected p k₁ k₂)
          (fun x y ↦ -(p.D * observerKernelP p lam gamma₁ (x, y)))
          (controllerPhiCorrected p k₁ k₂) k₁ k₂ l₁ l₂ gamma₂ →
        ∃ V_tot' : ℝ → ℝ, ∀ t ≥ 0,
          HasDerivWithinAt (closedLoopLyapunov P_obs P_ctrl c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ l
            (observerBkstFwd p lam gamma₁ l u_tilde) w_hat X_tilde X_hat)
            (V_tot' t) (Set.Ici 0) t ∧
          V_tot' t ≤
            -α * closedLoopLyapunov P_obs P_ctrl c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ l
              (observerBkstFwd p lam gamma₁ l u_tilde) w_hat X_tilde X_hat t +
            β * Real.rpow (closedLoopLyapunov P_obs P_ctrl c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ l
              (observerBkstFwd p lam gamma₁ l u_tilde) w_hat X_tilde X_hat t) (3 / 2 : ℝ) := by
  have ⟨hD, ha, hg, hrg⟩ : 0 < p.D ∧ 0 < p.a ∧ 0 < p.g ∧ 0 < p.r_g := ⟨p.hD, p.ha, p.hg, p.hr_g⟩
  have hl_bar : 0 < l_bar := hl_len.1
  have hgamma₁_pos : 0 < gamma₁ := lt_of_lt_of_le (div_pos ha hD) hgamma₁
  have hgamma₂_pos : 0 < gamma₂ := lt_of_lt_of_le (div_pos ha hD) hgamma₂
  have hv_bar_obs : v_bar ≤ min (p.D / (8 * l_bar)) ((p.g + lam) / (2 * gamma₁)) :=
    hv_bar.trans (min_le_right _ _)
  have hv_bar1 : v_bar ≤ p.D / (8 * l_bar) := hv_bar_obs.trans (min_le_left _ _)
  obtain ⟨d₁, d₂, α₁, hd₁_pos, hd₂_pos, hα₁_pos, hobs_dec⟩ :=
    observer_lyapunov_decay_with_h2 p hl_len hl_spd hl'_cont hv_bar_obs hlam hgamma₁
      hP_obs_symm hP_obs_pos hQ_obs_pos hlyap_obs
  obtain ⟨M_obs, hM_obs_pos, hbox_obs⟩ := observerKernel_box_bounds p lam gamma₁ l_bar
  obtain ⟨M_c, hM_c_pos, hbox_k, hbox_φ⟩ := controllerKernel_box_bounds p k₁ k₂ l_bar
  let H_sq : ℝ := ∑ i : Fin 2, plantH p i ^ 2
  let B_sq : ℝ := ∑ i : Fin 2, plantB p i ^ 2
  let C_sq : ℝ := ∑ i : Fin 2, measC i ^ 2
  let L_sq : ℝ := ∑ i : Fin 2, observerGainVec l₁ l₂ i ^ 2
  have ⟨hH_nn, hB_nn, hC_nn, hL_nn⟩ : 0 ≤ H_sq ∧ 0 ≤ B_sq ∧ 0 ≤ C_sq ∧ 0 ≤ L_sq :=
    ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
     Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
  let C_E : ℝ := l_bar * (4 * M_c ^ 2 + 2 * M_c ^ 2 * H_sq)
  let B_err : ℝ := p.D * M_obs + l_bar * M_c * p.D * M_obs +
    M_c * (|plantB p 0| + |plantB p 1|)
  let C_Ferr : ℝ := l_bar * B_err ^ 2
  let C_FX : ℝ := l_bar * (M_c * (|l₁| + |l₂|)) ^ 2
  have ⟨hCE_nn, hCFerr_nn, hCFX_nn⟩ : 0 ≤ C_E ∧ 0 ≤ C_Ferr ∧ 0 ≤ C_FX :=
    ⟨by dsimp [C_E]; positivity, by dsimp [C_Ferr]; positivity, by dsimp [C_FX]; positivity⟩
  let p_obs_min : ℝ := hP_obs_pos.isHermitian.minEigenvalue
  have hp_obs_min : 0 < p_obs_min := hP_obs_pos.minEigenvalue_pos
  let q_ctrl_min : ℝ := hQ_ctrl_pos.isHermitian.minEigenvalue
  let p_ctrl_min : ℝ := hP_ctrl_pos.isHermitian.minEigenvalue
  let p_ctrl_max : ℝ := hP_ctrl_pos.isHermitian.maxEigenvalue
  have hq_ctrl_min : 0 < q_ctrl_min := hQ_ctrl_pos.minEigenvalue_pos
  have hp_ctrl_min : 0 < p_ctrl_min := hP_ctrl_pos.minEigenvalue_pos
  have hp_ctrl_max : 0 < p_ctrl_max :=
    hp_ctrl_min.trans_le hP_ctrl_pos.isHermitian.minEigenvalue_le_maxEigenvalue
  let C_P2 : ℝ :=
    (P_ctrl 0 0 ^ 2 + P_ctrl 0 1 ^ 2) + (P_ctrl 1 0 ^ 2 + P_ctrl 1 1 ^ 2)
  have hCP2_nn : 0 ≤ C_P2 := by dsimp [C_P2]; positivity
  let d₃ : ℝ := max (((1 / 2 : ℝ) * (p.D * gamma₂ ^ 2 / l_bar) + 1) / (p.a / 2))
    (((2 * p.a ^ 2 / p.D) + 1 / 2) / p.D)
  have hd₃_pos : 0 < d₃ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hd₃_0 : (((1 / 2 : ℝ) * (p.D * gamma₂ ^ 2 / l_bar) + 1) / (p.a / 2)) ≤ d₃ :=
    le_max_left _ _
  have hd₃_x : (((2 * p.a ^ 2 / p.D) + 1 / 2) / p.D) ≤ d₃ := le_max_right _ _
  let d₄ : ℝ := (1 / 4 : ℝ) * p.D * q_ctrl_min /
    (12 * l_bar * C_P2 * B_sq + 1)
  have hd₄_pos : 0 < d₄ := by dsimp [d₄]; positivity
  let C_inj_ux : ℝ := (3 * d₃ / (2 * p.g) + 2 / p.D) * C_Ferr +
    (6 * d₄ / q_ctrl_min) * C_P2 * B_sq
  let C_inj_CX : ℝ := (3 * d₃ / (2 * p.g) + 2 / p.D) * C_FX +
    (6 * d₄ / q_ctrl_min) * C_P2 * L_sq
  have hC_inj_ux_nn : 0 ≤ C_inj_ux := by dsimp [C_inj_ux]; positivity
  have hC_inj_CX_nn : 0 ≤ C_inj_CX := by dsimp [C_inj_CX]; positivity
  let C_uxV : ℝ := 4 * gamma₁ ^ 2 / (gamma₁ / 2) +
    2 * M_obs ^ 2 * H_sq / (d₂ * p_obs_min)
  let C_V : ℝ := C_inj_ux * C_uxV + C_inj_CX * C_sq / (d₂ * p_obs_min)
  let C_I : ℝ := C_inj_ux * (4 * l_bar)
  have hCV_nn : 0 ≤ C_V := by dsimp [C_V, C_uxV]; positivity
  have hCI_nn : 0 ≤ C_I := by dsimp [C_I]; positivity
  let c₁ : ℝ := max (2 * C_V / α₁ + 1) (16 * C_I / (7 * p.D) + 1)
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hc₁_V : 2 * C_V / α₁ + 1 ≤ c₁ := le_max_left _ _
  have hc₁_I : 16 * C_I / (7 * p.D) + 1 ≤ c₁ := le_max_right _ _
  let α : ℝ := min (α₁ / 2)
    (min p.g (min 1 (min (q_ctrl_min / (2 * p_ctrl_max)) (2 / gamma₂))))
  have hα_pos : 0 < α := by
    dsimp [α]
    exact lt_min (half_pos hα₁_pos)
      (lt_min hg (lt_min zero_lt_one (lt_min (by positivity) (by positivity))))
  let C_nonlin : ℝ := (3 * d₃ / (2 * p.g) + 2 / p.D) * C_E
  let C_l : ℝ := p.r_g * (Real.sqrt (2 / (c₁ * d₂ * p_obs_min)) +
    Real.sqrt (2 / (d₄ * p_ctrl_min)))
  let C_Xh : ℝ := 1 / (d₄ * p_ctrl_min)
  let β : ℝ := C_nonlin * v_bar * C_l * C_Xh + 1
  have hβ_pos : 0 < β := by
    have : 0 ≤ v_bar := hl_spd.1.le
    dsimp [β, C_nonlin, C_l, C_Xh]; positivity
  have hd4_eq : d₄ = (1 / 4 : ℝ) * p.D * hQ_ctrl_pos.isHermitian.minEigenvalue /
      (12 * l_bar * ((P_ctrl 0 0 ^ 2 + P_ctrl 0 1 ^ 2) + (P_ctrl 1 0 ^ 2 + P_ctrl 1 1 ^ 2)) *
        (∑ i : Fin 2, plantB p i ^ 2) + 1) := rfl
  have hC_inj_ux_eq : C_inj_ux = (3 * d₃ / (2 * p.g) + 2 / p.D) * C_Ferr +
      (6 * d₄ / q_ctrl_min) * C_P2 * B_sq := rfl
  have hC_inj_CX_eq : C_inj_CX = (3 * d₃ / (2 * p.g) + 2 / p.D) * C_FX +
      (6 * d₄ / q_ctrl_min) * C_P2 * L_sq := rfl
  have hCV_eq : C_V = C_inj_ux * C_uxV + C_inj_CX * C_sq / (d₂ * p_obs_min) := rfl
  have hCI_eq : C_I = C_inj_ux * (4 * l_bar) := rfl
  have hC_nonlin_eq : C_nonlin = (3 * d₃ / (2 * p.g) + 2 / p.D) * C_E := rfl
  have hC_nonlin_nn : 0 ≤ C_nonlin := by dsimp [C_nonlin]; positivity
  have hC_l_eq : C_l = p.r_g * (Real.sqrt (2 / (c₁ * d₂ * p_obs_min)) +
      Real.sqrt (2 / (d₄ * p_ctrl_min))) := rfl
  have hC_l_nn : 0 ≤ C_l := by dsimp [C_l]; positivity
  have hC_Xh_eq : C_Xh = 1 / (d₄ * p_ctrl_min) := rfl
  have hβ_le : C_nonlin * (v_bar * C_l * C_Xh) ≤ β := by
    dsimp only [β]; linarith only [zero_le_one (α := ℝ)]
  have hα_obs : α ≤ α₁ / 2 := min_le_left _ _
  have hα_g : α ≤ p.g := (min_le_right _ _).trans (min_le_left _ _)
  have hα_one : α ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα_q : α ≤ hQ_ctrl_pos.isHermitian.minEigenvalue /
      (2 * hP_ctrl_pos.isHermitian.maxEigenvalue) :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hα_g2 : α ≤ 2 / gamma₂ :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  clear_value β C_Xh C_l C_nonlin α c₁ C_I C_V C_inj_CX C_inj_ux d₄ d₃
  refine ⟨c₁, d₁, d₂, d₃, d₄, α, β,
    hc₁_pos, hd₁_pos, hd₂_pos, hd₃_pos, hd₄_pos, hα_pos, hβ_pos, ?_⟩
  intro u_tilde w_hat X_tilde X_hat hu_reg hl'_ode htar_obs htar_ctrl
  set w_tilde := observerBkstFwd p lam gamma₁ l u_tilde
  obtain ⟨V_tilde', hV_tilde_d⟩ := hobs_dec htar_obs
  have hw_hat_reg' : IsMovingDomainReg w_hat l := htar_ctrl.1
  have hode_hat := htar_ctrl.2.2.2.2
  let R_hat : ℝ → Fin 2 → ℝ := fun t ↦
    spaceDeriv w_hat (l t) t • plantB p + spaceDeriv u_tilde (l t) t • plantB p +
      (dotProduct measC (X_tilde t)) • observerGainVec l₁ l₂
  let Vhat₁₁' : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * d₃ * w_hat (l t) t ^ 2 * l' t +
      d₃ * ∫ x in (0 : ℝ)..(l t), w_hat x t * timeDeriv w_hat x t
  let Vhat₁₂' : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * spaceDeriv w_hat (l t) t ^ 2 * l' t +
      spaceDeriv w_hat (l t) t * timeDeriv w_hat (l t) t -
      spaceDeriv w_hat 0 t * timeDeriv w_hat 0 t -
      ∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t * timeDeriv w_hat x t
  let Vhat₂' : ℝ → ℝ := fun t ↦
    d₄ * (-dotProduct (X_hat t) (Q_ctrl *ᵥ X_hat t) +
      2 * dotProduct (P_ctrl *ᵥ X_hat t) (R_hat t))
  let Vhat₀' : ℝ → ℝ := fun t ↦ gamma₂ * w_hat 0 t * timeDeriv w_hat 0 t
  refine ⟨fun t ↦ c₁ * V_tilde' t + Vhat₁₁' t + Vhat₁₂' t + Vhat₂' t + Vhat₀' t, ?_⟩
  intro t ht
  have hl_pos : 0 < l t := (hl_len.2 t ht).1
  have hl_nn : 0 ≤ l t := hl_pos.le
  have hv_abs : |l' t| ≤ v_bar := hl_spd.2.2 t ht
  rcases hw_hat_reg' with ⟨U_h, hU_h, hlU_h, hu1_h, hux1_h⟩
  have hw_hat_reg'' : IsMovingDomainReg w_hat l := ⟨U_h, hU_h, hlU_h, hu1_h, hux1_h⟩
  have hd_obs := (hV_tilde_d t ht).1.const_mul c₁
  have hd_h11 : HasDerivWithinAt
      (fun y ↦ d₃ * ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(l y), w_hat x y ^ 2))
      (d₃ * ((1 / 2 : ℝ) * w_hat (l t) t ^ 2 * l' t +
        ∫ x in (0 : ℝ)..(l t), w_hat x t * timeDeriv w_hat x t))
      (Set.Ici 0) t :=
    (hasDerivWithinAt_half_integral_sq_of_reg hw_hat_reg'' hl_spd.2.1 hl'_cont ht hl_nn).const_mul
      d₃
  have hd_h12 : HasDerivWithinAt
      (fun s ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(l s), spaceDeriv w_hat x s ^ 2)
      ((1 / 2 : ℝ) * spaceDeriv w_hat (l t) t ^ 2 * l' t +
        spaceDeriv w_hat (l t) t * timeDeriv w_hat (l t) t -
        spaceDeriv w_hat 0 t * timeDeriv w_hat 0 t -
        ∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_hat x t * timeDeriv w_hat x t)
      (Set.Ici 0) t :=
    hasDerivWithinAt_half_integral_spaceDeriv_sq_of_reg hw_hat_reg'' hl_spd.2.1 hl'_cont ht hl_nn
  have hd_h2 : HasDerivWithinAt (fun s ↦ d₄ * dotProduct (X_hat s) (P_ctrl *ᵥ X_hat s))
      (d₄ * (-dotProduct (X_hat t) (Q_ctrl *ᵥ X_hat t) +
        2 * dotProduct (P_ctrl *ᵥ X_hat t) (R_hat t))) (Set.Ici 0) t := by
    have hode' : HasDerivWithinAt X_hat (closedLoopMat p k₁ k₂ *ᵥ X_hat t + R_hat t)
        (Set.Ici 0) t := by
      refine (hode_hat t ht).congr_deriv ?_
      dsimp only [R_hat]; ext i; simp [Pi.add_apply]; ring
    exact (hasDerivWithinAt_quadForm_affine_finTwo hP_ctrl_symm hlyap_ctrl hode').const_mul d₄
  have hd_h0 : HasDerivWithinAt (fun s ↦ (gamma₂ / 2) * w_hat 0 s ^ 2)
      (gamma₂ * w_hat 0 t * timeDeriv w_hat 0 t) (Set.Ici 0) t := by
    have h0 := hasDerivWithinAt_timeDeriv hU_h hu1_h ⟨hlU_h ⟨ht, le_rfl, hl_nn⟩, trivial, ht⟩
    have hsq : HasDerivWithinAt (fun s ↦ w_hat 0 s ^ 2)
        (2 * w_hat 0 t * timeDeriv w_hat 0 t) (Set.Ici 0) t :=
      ((h0.mul h0).congr_deriv (by ring)).congr (fun s _ ↦ sq (w_hat 0 s)) (sq (w_hat 0 t))
    refine (hsq.const_mul (gamma₂ / 2)).congr_deriv ?_
    ring
  have htot_deriv : HasDerivWithinAt
      (closedLoopLyapunov P_obs P_ctrl c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ l
        w_tilde w_hat X_tilde X_hat)
      (c₁ * V_tilde' t + Vhat₁₁' t + Vhat₁₂' t + Vhat₂' t + Vhat₀' t) (Set.Ici 0) t := by
    have hsum := (((hd_obs.add hd_h11).add hd_h12).add hd_h2).add hd_h0
    have heq_V :
        (((((fun s ↦ c₁ * observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde s) +
          fun y ↦ d₃ * ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(l y), w_hat x y ^ 2)) +
          fun s ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(l s), spaceDeriv w_hat x s ^ 2) +
          fun s ↦ d₄ * dotProduct (X_hat s) (P_ctrl *ᵥ X_hat s)) +
          fun s ↦ (gamma₂ / 2) * w_hat 0 s ^ 2) =
        closedLoopLyapunov P_obs P_ctrl c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ l
          w_tilde w_hat X_tilde X_hat := by
      ext s; simp only [Pi.add_apply, closedLoopLyapunov_def]; ring
    rw [heq_V] at hsum
    refine hsum.congr_deriv ?_
    dsimp only [Vhat₁₁', Vhat₁₂', Vhat₂', Vhat₀']
    ring
  refine ⟨htot_deriv, ?_⟩
  set I_wh := ∫ x in (0 : ℝ)..(l t), w_hat x t ^ 2
  set I_whx := ∫ x in (0 : ℝ)..(l t), spaceDeriv w_hat x t ^ 2
  set Xh_sq := ∑ i : Fin 2, X_hat t i ^ 2
  set Xt_sq := ∑ i : Fin 2, X_tilde t i ^ 2
  set ux_tip := spaceDeriv u_tilde (l t) t
  set CX := dotProduct measC (X_tilde t)
  have hIwh_nn : 0 ≤ I_wh := intervalIntegral.integral_nonneg hl_nn fun _ _ ↦ sq_nonneg _
  have hIwhx_nn : 0 ≤ I_whx := intervalIntegral.integral_nonneg hl_nn fun _ _ ↦ sq_nonneg _
  have hXh_nn : 0 ≤ Xh_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hVhat_all : Vhat₁₁' t + Vhat₁₂' t + Vhat₂' t + Vhat₀' t ≤
      -α * ((1 / 2 : ℝ) * d₃ * I_wh + (1 / 2 : ℝ) * I_whx +
        d₄ * dotProduct (X_hat t) (P_ctrl *ᵥ X_hat t) + (gamma₂ / 2) * w_hat 0 t ^ 2) +
      C_nonlin * (l' t ^ 2 * Xh_sq) + C_inj_ux * ux_tip ^ 2 + C_inj_CX * CX ^ 2 := by
    have hraw := controller_Vhat_deriv_bound p hP_ctrl_pos hQ_ctrl_pos hl_len hl_spd hl'_cont
      hv_bar1 hgamma₂ hM_obs_pos hM_c_pos
      (fun q hq ↦ (hbox_obs q hq).1) (fun r hr ↦ (hbox_k r hr).1)
      (fun ξ hξ i ↦ ⟨(hbox_φ ξ hξ i).1, (hbox_φ ξ hξ i).2.1⟩)
      hd₃_pos hd₄_pos hα_pos hd₃_0 hd₃_x hd4_eq hα_g hα_one hα_q hα_g2 htar_ctrl ht
    dsimp only at hraw
    rw [hC_nonlin_eq, hC_inj_ux_eq, hC_inj_CX_eq]
    exact hraw
  set V_obs := observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde t
  set I_wxx := ∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_tilde x t ^ 2
  have hIwxx_nn : 0 ≤ I_wxx := intervalIntegral.integral_nonneg hl_nn fun _ _ ↦ sq_nonneg _
  have htip_bd := spaceDeriv_u_tilde_tip_sq_le p hP_obs_pos hd₁_pos hd₂_pos hgamma₁_pos
    hM_obs_pos (fun q hq ↦ (hbox_obs q hq).1) hl_len hu_reg htar_obs t ht
  have hXt_Vobs : Xt_sq ≤ (1 / (d₂ * p_obs_min)) * V_obs := by
    rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos hd₂_pos hp_obs_min)]
    have h1 : 0 ≤ (1 / 2 : ℝ) * d₁ * ∫ x in (0 : ℝ)..(l t), w_tilde x t ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hd₁_pos.le)
        (intervalIntegral.integral_nonneg hl_nn fun _ _ ↦ sq_nonneg _)
    have h2 : 0 ≤ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(l t), spaceDeriv w_tilde x t ^ 2 :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hl_nn fun _ _ ↦ sq_nonneg _)
    have h3 : 0 ≤ (gamma₁ / 2) * w_tilde 0 t ^ 2 :=
      mul_nonneg (half_pos hgamma₁_pos).le (sq_nonneg _)
    have hdot_eq : dotProduct (X_tilde t) (X_tilde t) = Xt_sq := by
      simp only [dotProduct, Xt_sq, Fin.sum_univ_two, sq]
    have hr := (hP_obs_pos.isHermitian.minEigenvalue_mul_dotProduct_le (X_tilde t)).trans_eq'
      (by rw [hdot_eq])
    dsimp only [V_obs]; rw [observerLyapunov_def]
    dsimp only [p_obs_min] at hr ⊢
    nlinarith only [h1, h2, h3, hr, hd₂_pos]
  have hCX_sq : CX ^ 2 ≤ C_sq * Xt_sq := by
    dsimp only [CX, C_sq, Xt_sq]; exact dotProduct_finTwo_sq_le' measC (X_tilde t)
  have hinj_tot : C_inj_ux * ux_tip ^ 2 + C_inj_CX * CX ^ 2 ≤ C_V * V_obs + C_I * I_wxx := by
    have htip_bd' : ux_tip ^ 2 ≤ C_uxV * V_obs + 4 * l_bar * I_wxx := htip_bd
    have hm1 := mul_le_mul_of_nonneg_left htip_bd' hC_inj_ux_nn
    have hm2 := mul_le_mul_of_nonneg_left
      (hCX_sq.trans (mul_le_mul_of_nonneg_left hXt_Vobs hC_nn)) hC_inj_CX_nn
    have heq : C_inj_ux * (C_uxV * V_obs + 4 * l_bar * I_wxx) +
        C_inj_CX * (C_sq * ((1 / (d₂ * p_obs_min)) * V_obs)) =
        C_V * V_obs + C_I * I_wxx := by
      rw [hCV_eq, hCI_eq]; dsimp only [C_uxV]; ring
    linarith only [hm1, hm2, heq]
  have hc₁_obs_cancel : c₁ * V_tilde' t + C_V * V_obs + C_I * I_wxx ≤
      -α * (c₁ * V_obs) := by
    have h1 := mul_le_mul_of_nonneg_left (hV_tilde_d t ht).2 hc₁_pos.le
    have hV_bd : C_V ≤ c₁ * (α₁ / 2) := by
      have := (div_le_iff₀ hα₁_pos).mp (le_trans (le_add_of_nonneg_right zero_le_one) hc₁_V)
      linarith only [this]
    have hI_bd : C_I ≤ c₁ * ((7 / 16 : ℝ) * p.D) := by
      have := (div_le_iff₀ (mul_pos (by norm_num) hD)).mp
        (le_trans (le_add_of_nonneg_right zero_le_one) hc₁_I)
      linarith only [this]
    have hV_nn : 0 ≤ V_obs :=
      observerLyapunov_nonneg hP_obs_pos hd₁_pos.le hd₂_pos.le hgamma₁_pos.le hl_nn w_tilde X_tilde
    have hmV : C_V * V_obs ≤ c₁ * (α₁ / 2) * V_obs := mul_le_mul_of_nonneg_right hV_bd hV_nn
    have hmI : C_I * I_wxx ≤ c₁ * ((7 / 16 : ℝ) * p.D) * I_wxx :=
      mul_le_mul_of_nonneg_right hI_bd hIwxx_nn
    have hmα : α * (c₁ * V_obs) ≤ c₁ * (α₁ / 2) * V_obs := by
      have heq : α * (c₁ * V_obs) = c₁ * α * V_obs := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_obs hc₁_pos.le) hV_nn
    have hsp : c₁ * (-α₁ * V_obs - (7 / 16 : ℝ) * p.D * I_wxx) =
        -c₁ * (α₁ / 2) * V_obs - c₁ * (α₁ / 2) * V_obs -
          c₁ * ((7 / 16 : ℝ) * p.D) * I_wxx := by ring
    linarith only [h1, hmV, hmI, hmα, hsp]
  set V_tot := closedLoopLyapunov P_obs P_ctrl c₁ d₁ d₂ d₃ d₄ gamma₁ gamma₂ l
    w_tilde w_hat X_tilde X_hat t
  have hVtot_nn : 0 ≤ V_tot := closedLoopLyapunov_nonneg hP_obs_pos hP_ctrl_pos
    hc₁_pos.le hd₁_pos.le hd₂_pos.le hd₃_pos.le hd₄_pos.le hgamma₁_pos.le hgamma₂_pos.le
    hl_nn w_tilde w_hat X_tilde X_hat
  have hXh_Vtot : Xh_sq ≤ C_Xh * V_tot := by
    rw [hC_Xh_eq, one_div_mul_eq_div, le_div_iff₀ (mul_pos hd₄_pos hp_ctrl_min)]
    have hobs_nn : 0 ≤ c₁ * V_obs := mul_nonneg hc₁_pos.le
      (observerLyapunov_nonneg hP_obs_pos hd₁_pos.le hd₂_pos.le hgamma₁_pos.le hl_nn
        w_tilde X_tilde)
    have h1 : 0 ≤ (1 / 2 : ℝ) * d₃ * I_wh :=
      mul_nonneg (mul_nonneg (by norm_num) hd₃_pos.le) hIwh_nn
    have h2 : 0 ≤ (1 / 2 : ℝ) * I_whx := mul_nonneg (by norm_num) hIwhx_nn
    have h4 : 0 ≤ (gamma₂ / 2) * w_hat 0 t ^ 2 := mul_nonneg (half_pos hgamma₂_pos).le (sq_nonneg _)
    have hdot_eq : dotProduct (X_hat t) (X_hat t) = Xh_sq := by
      simp only [dotProduct, Xh_sq, Fin.sum_univ_two, sq]
    have hr := (hP_ctrl_pos.isHermitian.minEigenvalue_mul_dotProduct_le (X_hat t)).trans_eq'
      (by rw [hdot_eq])
    dsimp only [V_tot, V_obs, I_wh, I_whx]; rw [closedLoopLyapunov_def]
    dsimp only [p_ctrl_min] at hr ⊢
    nlinarith only [hobs_nn, h1, h2, h4, hr, hd₄_pos]
  have hXt_Vtot : Xt_sq ≤ (1 / (c₁ * d₂ * p_obs_min)) * V_tot := by
    rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos (mul_pos hc₁_pos hd₂_pos) hp_obs_min)]
    have h1 : 0 ≤ (1 / 2 : ℝ) * d₃ * I_wh :=
      mul_nonneg (mul_nonneg (by norm_num) hd₃_pos.le) hIwh_nn
    have h2 : 0 ≤ (1 / 2 : ℝ) * I_whx := mul_nonneg (by norm_num) hIwhx_nn
    have h3 : 0 ≤ d₄ * dotProduct (X_hat t) (P_ctrl *ᵥ X_hat t) := by
      have hdot_eq : dotProduct (X_hat t) (X_hat t) = Xh_sq := by
        simp only [dotProduct, Xh_sq, Fin.sum_univ_two, sq]
      have hr := (hP_ctrl_pos.isHermitian.minEigenvalue_mul_dotProduct_le (X_hat t)).trans_eq'
        (by rw [hdot_eq])
      have hnn : 0 ≤ p_ctrl_min * Xh_sq := mul_nonneg hp_ctrl_min.le hXh_nn
      dsimp only [p_ctrl_min] at hnn; nlinarith only [hr, hnn, hd₄_pos]
    have h4 : 0 ≤ (gamma₂ / 2) * w_hat 0 t ^ 2 := mul_nonneg (half_pos hgamma₂_pos).le (sq_nonneg _)
    have hXt_div : Xt_sq ≤ V_obs / (d₂ * p_obs_min) := by
      rwa [one_div_mul_eq_div] at hXt_Vobs
    have hXt_mul : Xt_sq * (d₂ * p_obs_min) ≤ V_obs :=
      (le_div_iff₀ (mul_pos hd₂_pos hp_obs_min)).mp hXt_div
    have hmul_c := mul_le_mul_of_nonneg_left hXt_mul hc₁_pos.le
    dsimp only [V_tot, V_obs, I_wh, I_whx] at hmul_c ⊢
    rw [closedLoopLyapunov_def]
    linarith only [hmul_c, h1, h2, h3, h4,
      show Xt_sq * (c₁ * d₂ * p_obs_min) = c₁ * (Xt_sq * (d₂ * p_obs_min)) by ring]
  have hl'_sqrt : |l' t| ≤ C_l * Real.sqrt V_tot := by
    have hXt0_sq : X_tilde t 0 ^ 2 ≤ (2 / (c₁ * d₂ * p_obs_min)) * V_tot := by
      have h0 : X_tilde t 0 ^ 2 ≤ Xt_sq := by
        dsimp only [Xt_sq]; simp only [Fin.sum_univ_two]; linarith only [sq_nonneg (X_tilde t 1)]
      have hc12_pos : 0 < c₁ * d₂ * p_obs_min := mul_pos (mul_pos hc₁_pos hd₂_pos) hp_obs_min
      have h12 : (1 / (c₁ * d₂ * p_obs_min)) * V_tot ≤ (2 / (c₁ * d₂ * p_obs_min)) * V_tot :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hc12_pos.le) hVtot_nn
      linarith only [h0, hXt_Vtot, h12]
    have hXh0_sq : X_hat t 0 ^ 2 ≤ (2 / (d₄ * p_ctrl_min)) * V_tot := by
      have h0 : X_hat t 0 ^ 2 ≤ Xh_sq := by
        dsimp only [Xh_sq]; simp only [Fin.sum_univ_two]; linarith only [sq_nonneg (X_hat t 1)]
      have hd4_pos' : 0 < d₄ * p_ctrl_min := mul_pos hd₄_pos hp_ctrl_min
      have h12 : C_Xh * V_tot ≤ (2 / (d₄ * p_ctrl_min)) * V_tot := by
        rw [hC_Xh_eq]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by norm_num) hd4_pos'.le) hVtot_nn
      linarith only [h0, hXh_Vtot, h12]
    have hXt0_abs : |X_tilde t 0| ≤ Real.sqrt (2 / (c₁ * d₂ * p_obs_min)) * Real.sqrt V_tot := by
      have hc_nn : 0 ≤ 2 / (c₁ * d₂ * p_obs_min) :=
        div_nonneg (by norm_num) (mul_pos (mul_pos hc₁_pos hd₂_pos) hp_obs_min).le
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hc_nn]
      exact Real.sqrt_le_sqrt hXt0_sq
    have hXh0_abs : |X_hat t 0| ≤ Real.sqrt (2 / (d₄ * p_ctrl_min)) * Real.sqrt V_tot := by
      have hc_nn : 0 ≤ 2 / (d₄ * p_ctrl_min) :=
        div_nonneg (by norm_num) (mul_pos hd₄_pos hp_ctrl_min).le
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hc_nn]
      exact Real.sqrt_le_sqrt hXh0_sq
    rw [hl'_ode t ht, abs_mul, abs_of_pos hrg]
    have htri := abs_add_le (X_tilde t 0) (X_hat t 0)
    have hm := mul_le_mul_of_nonneg_left (htri.trans (add_le_add hXt0_abs hXh0_abs)) hrg.le
    have heq : p.r_g * (Real.sqrt (2 / (c₁ * d₂ * p_obs_min)) * Real.sqrt V_tot +
        Real.sqrt (2 / (d₄ * p_ctrl_min)) * Real.sqrt V_tot) = C_l * Real.sqrt V_tot := by
      rw [hC_l_eq]; ring
    linarith only [hm, heq]
  have hnonlin_bd : C_nonlin * (l' t ^ 2 * Xh_sq) ≤ β * Real.rpow V_tot (3 / 2 : ℝ) := by
    have hl'_sq : l' t ^ 2 ≤ v_bar * (C_l * Real.sqrt V_tot) := by
      rw [← sq_abs, sq]
      exact mul_le_mul hv_abs hl'_sqrt (abs_nonneg _) hl_spd.1.le
    have hprod : l' t ^ 2 * Xh_sq ≤ (v_bar * C_l * C_Xh) * (V_tot * Real.sqrt V_tot) := by
      have hm := mul_le_mul hl'_sq hXh_Vtot hXh_nn
        (mul_nonneg hl_spd.1.le (mul_nonneg hC_l_nn (Real.sqrt_nonneg _)))
      have heq : v_bar * (C_l * Real.sqrt V_tot) * (C_Xh * V_tot) =
          (v_bar * C_l * C_Xh) * (V_tot * Real.sqrt V_tot) := by ring
      linarith only [hm, heq]
    have hm1 := mul_le_mul_of_nonneg_left hprod hC_nonlin_nn
    have hm2 := mul_le_mul_of_nonneg_right hβ_le
      (mul_nonneg hVtot_nn (Real.sqrt_nonneg V_tot))
    rw [rpow_three_halves_eq_mul_sqrt hVtot_nn]
    linarith only [hm1, hm2]
  have hVtot_eq : -α * (c₁ * V_obs) +
      (-α * ((1 / 2 : ℝ) * d₃ * I_wh + (1 / 2 : ℝ) * I_whx +
        d₄ * dotProduct (X_hat t) (P_ctrl *ᵥ X_hat t) + (gamma₂ / 2) * w_hat 0 t ^ 2)) =
      -α * V_tot := by
    dsimp only [V_tot, V_obs, I_wh, I_whx]; rw [closedLoopLyapunov_def]; ring
  linarith only [hVhat_all, hinj_tot, hc₁_obs_cancel, hnonlin_bd, hVtot_eq]

end ClosedLoopBernoulli

end Papers.arxiv_2203_16733

end
