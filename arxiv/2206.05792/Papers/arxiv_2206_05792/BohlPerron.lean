module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Berezansky, Elena Braverman,
   "Exponential stability for a system of second and first order delay differential equations",
   arXiv:2206.05792, https://arxiv.org/abs/2206.05792, DOI:
   https://doi.org/10.1016/j.aml.2022.108127. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05792.Defs

import Papers.arxiv_2206_05792.BohlPerronBound
import Papers.arxiv_2206_05792.BohlPerronCutoff

/-!
# Bohl–Perron Theorem for Coupled Delay Differential Systems (`arXiv:2206.05792`)

Proof of the Bohl–Perron uniform exponential stability theorem (Lemma 1.1 / `\label{lemma2.2}`
in `main.tex:216–225`) for the coupled second-order and first-order linear delay system
`(2.1)–(2.2)` using the closed-graph / step-average bounds (`BohlPerronBound`), `C¹` Hermite
cutoff / exponential weights (`BohlPerronCutoff`), weighted exponential tail estimates, and
initial-interval rebasing.

## Main declarations & source correspondence
* `bohlPerron_uniformExpStable`: Bohl–Perron theorem (`main.tex:216–225`, Lemma 1.1): if bounded
  `L^∞[t₀, ∞)` forcings produce bounded zero-initial-data solutions on `[t₀, ∞)` for some
  `t₀ ≥ 0`, then the homogeneous coupled delay system is uniformly exponentially stable.
-/

public section

namespace Papers.arxiv_2206_05792

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Private Supremum and Measurability Helpers -/

section PrivateHelpers

private lemma sSup_Ici_le {f : ℝ → ℝ} {t₀ C : ℝ} (hC : 0 ≤ C) (hb : ∀ t ≥ t₀, |f t| ≤ C) :
    sSup ((fun t ↦ |f t|) '' Ici t₀) ≤ C :=
  Real.sSup_le (by rintro _ ⟨t, ht, rfl⟩; exact hb t ht) hC

private lemma abs_le_sSup_Ici_add {f : ℝ → ℝ} {t₀ B : ℝ}
    (hB : ∀ t ≥ t₀, |f t| ≤ B) (hf0 : ∀ t ≤ t₀, f t = 0) (s : ℝ) :
    |f s| ≤ sSup ((fun t ↦ |f t|) '' Ici t₀) := by
  have hnn : 0 ≤ sSup ((fun t ↦ |f t|) '' Ici t₀) :=
    Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  rcases le_or_gt s t₀ with hle | hlt
  · simpa [hf0 s hle] using hnn
  · exact le_csSup ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact hB t ht⟩ ⟨s, hlt.le, rfl⟩

private lemma abs_coeff_ratio_mul_le {a r z A S Δ μ : ℝ}
    (ha : |a| ≤ A) (hr : 1 ≤ r ∧ r ≤ Real.exp (μ * Δ)) (hz : |z| ≤ S) (hA : 0 ≤ A) :
    |a * (r - 1) * z| ≤ A * (Real.exp (μ * Δ) - 1) * S := by
  have hr1 : 0 ≤ r - 1 := sub_nonneg.mpr hr.1
  rw [abs_mul, abs_mul, abs_of_nonneg hr1]
  exact mul_le_mul (mul_le_mul ha (by linarith) hr1 hA) hz
    (abs_nonneg _) (mul_nonneg hA (hr1.trans (sub_le_sub_right hr.2 1)))

private lemma aestronglyMeasurable_comp_of_continuous {f h : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hf : Continuous f) (hh : AEMeasurable h (volume.restrict (Ici 0))) :
    AEStronglyMeasurable (fun t ↦ f (h t)) (volume.restrict (Ici t₀)) :=
  (hf.measurable.comp_aemeasurable (hh.mono_measure
    (Measure.restrict_mono (Ici_subset_Ici.mpr ht₀) le_rfl))).aestronglyMeasurable

end PrivateHelpers

/-! ### 2. Exponential Decay for `t₁ ≥ t₀` -/

section TailExponentialDecay

private lemma weighted_decay_of_ge {eq : CoupledDelayEq} {t₀ : ℝ} (heq : eq.IsAdmissible)
    (ht₀ : 0 ≤ t₀) (K_bp K_v : ℝ) (hKbp : 0 < K_bp) (hKv : 0 < K_v)
    (hbp_bnd : ∀ f₁ f₂ : ℝ → ℝ, IsAdmissibleForcing t₀ f₁ f₂ →
      ∀ x u : ℝ → ℝ, IsCoupledDelaySol eq t₀ 0 0 0 f₁ f₂ x u → ∀ t ≥ t₀,
        |x t| ≤ K_bp * (essSupOn (Ici t₀) f₁ + essSupOn (Ici t₀) f₂) ∧
        |u t| ≤ K_bp * (essSupOn (Ici t₀) f₁ + essSupOn (Ici t₀) f₂) ∧
        |vel 0 t₀ x t| ≤ K_v * (essSupOn (Ici t₀) f₁ + essSupOn (Ici t₀) f₂)) :
    ∃ M₁ > (0 : ℝ), ∃ μ > (0 : ℝ),
      ∀ t₁ ≥ t₀, ∀ φ₁ φ₂ ψ : ℝ → ℝ, IsAdmissibleInitial t₁ eq.maxDelay φ₁ φ₂ ψ →
        ∀ x u : ℝ → ℝ, IsCoupledDelaySol eq t₁ φ₁ φ₂ ψ 0 0 x u → ∀ t ≥ t₁,
          max |x t| |u t| ≤
            M₁ * Real.exp (-μ * (t - t₁)) * initSupNorm t₁ eq.maxDelay φ₁ φ₂ ψ := by
  let Δ := eq.maxDelay; have hΔ : 0 ≤ Δ := heq.maxDelay_nonneg
  let A₁_s := essSupOn (Ici 0) eq.a₁; let A₂_s := essSupOn (Ici 0) eq.a₂
  let A₃_s := essSupOn (Ici 0) eq.a₃; let B₁_s := essSupOn (Ici 0) eq.b₁
  let B₂_s := essSupOn (Ici 0) eq.b₂
  let δ₁ : ℝ → ℝ := fun μ ↦ 3 * μ ^ 2 + 2 * μ + A₁_s * Real.exp (μ * Δ) * μ +
    (A₁_s + A₂_s + A₃_s) * (Real.exp (μ * Δ) - 1)
  let δ₂ : ℝ → ℝ := fun μ ↦ μ + (B₁_s + B₂_s) * (Real.exp (μ * Δ) - 1)
  let δ_tot : ℝ → ℝ := fun μ ↦ δ₁ μ + δ₂ μ
  have hcont_δ : Continuous fun μ ↦ (2 * K_bp + K_v) * δ_tot μ := by
    dsimp [δ_tot, δ₁, δ₂]; fun_prop
  have hδ_zero : (2 * K_bp + K_v) * δ_tot 0 = 0 := by dsimp [δ_tot, δ₁, δ₂]; simp
  obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhds_nhds.mp (hcont_δ.tendsto 0) (1 / 2) (by norm_num)
  let μ : ℝ := r / 2; have hμ : 0 < μ := by dsimp [μ]; positivity
  have hμ_small : (2 * K_bp + K_v) * δ_tot μ ≤ 1 / 2 := by
    have hlt := hr (show dist μ 0 < r by
      rw [Real.dist_eq, sub_zero, abs_of_pos hμ]; dsimp [μ]; linarith)
    rw [hδ_zero, Real.dist_eq, sub_zero] at hlt; exact (le_abs_self _).trans hlt.le
  have hCf1_nn := cutoffF1Const_nonneg heq; have hCf2_nn := cutoffF2Const_nonneg heq
  let C_tail := 2 * (2 * K_bp + K_v) * Real.exp (μ * (2 * Δ + 2)) *
    (cutoffF1Const eq + cutoffF2Const eq)
  let C_short := gronwallFactorBP eq (Δ + 2) * Real.exp (μ * (Δ + 2))
  let M₁ := max (2 * C_tail) C_short + 1
  have hC_tail_nn : 0 ≤ C_tail := by dsimp [C_tail]; positivity
  refine ⟨M₁, by dsimp [M₁]; linarith [le_max_left (2 * C_tail) C_short], μ, hμ, ?_⟩
  intro t₁ ht₀t₁ φ₁ φ₂ ψ hinit x u hsol t ht₁t
  let M₀ := initSupNorm t₁ Δ φ₁ φ₂ ψ; have hM₀_nn : 0 ≤ M₀ := initSupNorm_nonneg _ _ _ _ _
  rcases le_or_gt t (t₁ + Δ + 2) with ht_short | ht_tail
  · have hgr_nn : 0 ≤ gronwallFactorBP eq (Δ + 2) := gronwallFactorBP_nonneg eq (by linarith)
    have hgr := gronwall_zero_sol_bound heq (ht₀.trans ht₀t₁)
      (by linarith : t₁ ≤ t₁ + Δ + 2) hinit hsol t ⟨ht₁t, ht_short⟩
    rw [show t₁ + Δ + 2 - t₁ = Δ + 2 by ring] at hgr
    have hmax : max |x t| |u t| ≤ gronwallFactorBP eq (Δ + 2) * M₀ :=
      max_le (by linarith [abs_nonneg (vel φ₂ t₁ x t), abs_nonneg (u t)])
        (by linarith [abs_nonneg (x t), abs_nonneg (vel φ₂ t₁ x t)])
    have hexp_1 : 1 ≤ Real.exp (μ * (Δ + 2)) * Real.exp (-μ * (t - t₁)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
    calc max |x t| |u t|
      _ ≤ gronwallFactorBP eq (Δ + 2) * M₀ * 1 := by linarith
      _ ≤ gronwallFactorBP eq (Δ + 2) * M₀ *
            (Real.exp (μ * (Δ + 2)) * Real.exp (-μ * (t - t₁))) := by gcongr
      _ ≤ M₁ * Real.exp (-μ * (t - t₁)) * M₀ := by
          rw [show gronwallFactorBP eq (Δ + 2) * M₀ *
              (Real.exp (μ * (Δ + 2)) * Real.exp (-μ * (t - t₁))) =
              C_short * Real.exp (-μ * (t - t₁)) * M₀ by dsimp [C_short]; ring]
          gcongr; dsimp [M₁]; linarith [le_max_right (2 * C_tail) C_short]
  · obtain ⟨x₀, v₀, u₀, f₁₀, f₂₀, hsol₀, hf₀, hvel₀, hx₀_deriv, hx₀_cont, hv₀_cont, hu₀_cont,
        hxu_tail, hf₀_supp, hf₁₀_ess, hf₂₀_ess⟩ :=
      exists_cutoffSol_of_ge heq ht₀ ht₀t₁ hinit hsol
    let F₀ := essSupOn (Ici t₀) f₁₀ + essSupOn (Ici t₀) f₂₀
    have hF₀_nn : 0 ≤ F₀ := add_nonneg (essSupOn_nonneg _ _) (essSupOn_nonneg _ _)
    have hxu_glob : ∀ s : ℝ, |x₀ s| ≤ K_bp * F₀ ∧ |u₀ s| ≤ K_bp * F₀ ∧ |v₀ s| ≤ K_v * F₀ := by
      intro s; rcases le_or_gt s t₀ with hle | hlt
      · have hv0 : v₀ s = 0 := by rw [← hvel₀]; exact vel_apply_of_le _ _ hle
        simp only [hsol₀.x_eq_initial hle, hsol₀.u_eq_initial hle, hv0, Pi.zero_apply, abs_zero]
        exact ⟨by positivity, by positivity, by positivity⟩
      · simpa [F₀, hvel₀] using hbp_bnd f₁₀ f₂₀ hf₀ x₀ u₀ hsol₀ s hlt.le
    let ε : ℝ := Real.exp (-μ * (t - t₁)); have hε : 0 < ε := Real.exp_pos _
    let ψ_w := expWeight t₁ μ ε; let ψ_w' := expWeightDeriv t₁ μ ε
    let ψ_w'' := expWeightDeriv2 t₁ μ ε
    let y : ℝ → ℝ := fun s ↦ ψ_w s * x₀ s; let w : ℝ → ℝ := fun s ↦ ψ_w s * u₀ s
    let v_y : ℝ → ℝ := fun s ↦ ψ_w' s * x₀ s + ψ_w s * v₀ s
    have hy_init : ∀ s ≤ t₀, y s = 0 := fun s hs ↦ by simp [y, hsol₀.x_eq_initial hs]
    have hw_init : ∀ s ≤ t₀, w s = 0 := fun s hs ↦ by simp [w, hsol₀.u_eq_initial hs]
    have hv_y_init : ∀ s ≤ t₀, v_y s = 0 := fun s hs ↦ by
      have hv0 : v₀ s = 0 := by rw [← hvel₀]; exact vel_apply_of_le _ _ hs
      simp [v_y, hsol₀.x_eq_initial hs, hv0]
    have hy_deriv : ∀ s > t₀, HasDerivAt y (v_y s) s := fun s hs ↦
      ((hasDerivAt_expWeight hε t₁ μ s).mul (hx₀_deriv s hs)).congr_deriv (by ring)
    have hvel_y : vel 0 t₀ y = v_y := by
      ext s; rcases le_or_gt s t₀ with hle | hlt
      · simp [vel_apply_of_le _ _ hle, hv_y_init s hle]
      · rw [vel_eq_deriv_of_gt _ _ hlt, (hy_deriv s hlt).deriv]
    let S_y := sSup ((fun s ↦ |y s|) '' Ici t₀); let S_w := sSup ((fun s ↦ |w s|) '' Ici t₀)
    let S_v := sSup ((fun s ↦ |v_y s|) '' Ici t₀); let S := S_y + S_w + S_v
    have hSy_nn : 0 ≤ S_y := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
    have hSw_nn : 0 ≤ S_w := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
    have hSv_nn : 0 ≤ S_v := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
    have hS_nn : 0 ≤ S := by positivity
    have hmul_S : ∀ {f : ℝ → ℝ}, (∀ s ≤ t₀, f s = 0) → (∀ s, |f s| ≤ K_bp * F₀) →
        ∀ s, |ψ_w s * f s| ≤ sSup ((fun r ↦ |ψ_w r * f r|) '' Ici t₀) := fun {f} hf0 hfB s ↦
      abs_le_sSup_Ici_add (f := fun r ↦ ψ_w r * f r) (B := (1 / ε) * (K_bp * F₀)) (fun r _ ↦ by
        rw [abs_mul, abs_of_pos (expWeight_pos hε t₁ μ r)]
        exact mul_le_mul (expWeight_le_inv hε t₁ μ r) (hfB r) (abs_nonneg _) (by positivity))
        (fun r hr ↦ by simp [hf0 r hr]) s
    have hy_le_S : ∀ s : ℝ, |y s| ≤ S := fun s ↦
      (hmul_S (fun r hr ↦ by simp [hsol₀.x_eq_initial hr]) (fun r ↦ (hxu_glob r).1) s).trans
        (by dsimp [S, S_y]; linarith)
    have hw_le_S : ∀ s : ℝ, |w s| ≤ S := fun s ↦
      (hmul_S (fun r hr ↦ by simp [hsol₀.u_eq_initial hr]) (fun r ↦ (hxu_glob r).2.1) s).trans
        (by dsimp [S, S_w]; linarith)
    have hvy_le_S : ∀ s : ℝ, |v_y s| ≤ S := fun s ↦
      (abs_le_sSup_Ici_add (f := v_y)
        (B := (μ / ε) * (K_bp * F₀) + (1 / ε) * (K_v * F₀)) (fun r _ ↦ by
          obtain ⟨hd0, hdm⟩ := expWeightDeriv_bounds hμ hε t₁ r
          have h1 : |ψ_w' r * x₀ r| ≤ (μ / ε) * (K_bp * F₀) := by
            rw [abs_mul, abs_of_nonneg hd0]
            exact mul_le_mul (hdm.1.trans (by
              rw [← mul_one_div]
              exact mul_le_mul_of_nonneg_left (expWeight_le_inv hε t₁ μ r) hμ.le))
              (hxu_glob r).1 (abs_nonneg _) (by positivity)
          have h2 : |ψ_w r * v₀ r| ≤ (1 / ε) * (K_v * F₀) := by
            rw [abs_mul, abs_of_pos (expWeight_pos hε t₁ μ r)]
            exact mul_le_mul (expWeight_le_inv hε t₁ μ r) (hxu_glob r).2.2 (abs_nonneg _)
              (by positivity)
          exact (abs_add_le _ _).trans (add_le_add h1 h2)) hv_y_init s).trans
        (by dsimp [S, S_v]; linarith)
    let g₁ : ℝ → ℝ := fun s ↦ ψ_w s * f₁₀ s + (ψ_w'' s / ψ_w s) * y s +
      2 * (ψ_w' s / ψ_w s) * v_y s - 2 * (ψ_w' s / ψ_w s) ^ 2 * y s -
      eq.a₁ s * (ψ_w s / ψ_w (eq.h₁ s) - 1) * v_y (eq.h₁ s) +
      eq.a₁ s * (ψ_w s / ψ_w (eq.h₁ s)) * (ψ_w' (eq.h₁ s) / ψ_w (eq.h₁ s)) * y (eq.h₁ s) -
      eq.a₂ s * (ψ_w s / ψ_w (eq.h₂ s) - 1) * y (eq.h₂ s) -
      eq.a₃ s * (ψ_w s / ψ_w (eq.h₃ s) - 1) * w (eq.h₃ s)
    let g₂ : ℝ → ℝ := fun s ↦ ψ_w s * f₂₀ s + (ψ_w' s / ψ_w s) * w s -
      eq.b₁ s * (ψ_w s / ψ_w (eq.g₁ s) - 1) * w (eq.g₁ s) -
      eq.b₂ s * (ψ_w s / ψ_w (eq.g₂ s) - 1) * y (eq.g₂ s)
    have hsol_yw : IsCoupledDelaySol eq t₀ 0 0 0 g₁ g₂ y w := by
      refine (isCoupledDelaySol_iff ..).mpr ⟨hy_init, hw_init,
        (isLocallyACOnIci_expWeight hε t₁ μ t₀).mul hsol₀.locallyAC_x, ?_,
        (isLocallyACOnIci_expWeight hε t₁ μ t₀).mul hsol₀.locallyAC_u, ?_, ?_, ?_⟩
      · rw [hvel_y]
        exact ((isLocallyACOnIci_expWeightDeriv hε t₁ μ t₀).mul hsol₀.locallyAC_x).add
          ((isLocallyACOnIci_expWeight hε t₁ μ t₀).mul
            (by rw [← hvel₀]; exact hsol₀.locallyAC_vel))
      · intro s hs; rw [hvel_y]
        have hx0 := hsol₀.hasDerivWithinAt_x hs
        rw [hvel₀] at hx0
        exact ((hasDerivAt_expWeight hε t₁ μ s).hasDerivWithinAt.mul hx0).congr_deriv
          (by dsimp [v_y, ψ_w, ψ_w'])
      · rw [hvel_y]; have hvel_ae := hsol₀.ae_hasDerivAt_vel; rw [hvel₀] at hvel_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hvel_ae] with s hs_ioi hs_v
        refine (((hasDerivAt_expWeightDeriv hε t₁ μ s).mul (hx₀_deriv s hs_ioi)).add
          ((hasDerivAt_expWeight hε t₁ μ s).mul hs_v)).congr_deriv ?_
        have hws := (expWeight_pos hε t₁ μ s).ne'
        have hwh1 := (expWeight_pos hε t₁ μ (eq.h₁ s)).ne'
        have hwh2 := (expWeight_pos hε t₁ μ (eq.h₂ s)).ne'
        have hwh3 := (expWeight_pos hε t₁ μ (eq.h₃ s)).ne'
        dsimp [ψ_w, ψ_w', ψ_w'', g₁, y, w, v_y]; field_simp [hws, hwh1, hwh2, hwh3]; ring
      · filter_upwards [hsol₀.ae_hasDerivAt_u] with s hs_u
        refine ((hasDerivAt_expWeight hε t₁ μ s).mul hs_u).congr_deriv ?_
        have hws := (expWeight_pos hε t₁ μ s).ne'
        have hwg1 := (expWeight_pos hε t₁ μ (eq.g₁ s)).ne'
        have hwg2 := (expWeight_pos hε t₁ μ (eq.g₂ s)).ne'
        dsimp [ψ_w, ψ_w', g₂, y, w]; field_simp [hws, hwg1, hwg2]; ring
    have hae_g : ∀ᵐ s ∂volume.restrict (Ici t₀),
        |g₁ s| ≤ Real.exp (μ * (2 * Δ + 2)) * cutoffF1Const eq * M₀ + δ₁ μ * S ∧
        |g₂ s| ≤ Real.exp (μ * (2 * Δ + 2)) * cutoffF2Const eq * M₀ + δ₂ μ * S := by
      filter_upwards [ae_restrict_mem measurableSet_Ici,
        ae_abs_le_essSupOn_Ici_sub ht₀ heq.memLp_a₁, ae_abs_le_essSupOn_Ici_sub ht₀ heq.memLp_a₂,
        ae_abs_le_essSupOn_Ici_sub ht₀ heq.memLp_a₃, ae_abs_le_essSupOn_Ici_sub ht₀ heq.memLp_b₁,
        ae_abs_le_essSupOn_Ici_sub ht₀ heq.memLp_b₂,
        ae_abs_le_essSupOn_of_memLp hf₀.memLp_f₁, ae_abs_le_essSupOn_of_memLp hf₀.memLp_f₂]
        with s hs0 ha1s ha2s ha3s hb1s hb2s hf1s hf2s
      have hs_nn : 0 ≤ s := ht₀.trans hs0; have hws : 0 < ψ_w s := expWeight_pos hε t₁ μ s
      obtain ⟨hd0, hd1, hd2⟩ := expWeightDeriv_bounds hμ hε t₁ s
      have hr2 : |ψ_w'' s / ψ_w s| ≤ μ ^ 2 := by
        rw [abs_div, abs_of_pos hws]; exact div_le_of_le_mul₀ hws.le (by positivity) hd2
      have hr1 : |ψ_w' s / ψ_w s| ≤ μ := by
        rw [abs_div, abs_of_nonneg hd0, abs_of_pos hws]; exact div_le_of_le_mul₀ hws.le hμ.le hd1
      have hwf_bnd : ∀ {f₀ : ℝ → ℝ} {C_f : ℝ}, 0 ≤ C_f → |f₀ s| ≤ C_f * M₀ →
          (s ∉ Ioc (t₁ + Δ + 1) (t₁ + 2 * Δ + 2) → f₀ s = 0) →
          |ψ_w s * f₀ s| ≤ Real.exp (μ * (2 * Δ + 2)) * C_f * M₀ := fun hCf hf_le hsupp ↦ by
        by_cases hsJ : s ∈ Ioc (t₁ + Δ + 1) (t₁ + 2 * Δ + 2)
        · have hwe : ψ_w s ≤ Real.exp (μ * (2 * Δ + 2)) := (expWeight_le_exp hε t₁ μ s).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hsJ.2]) hμ.le))
          rw [abs_mul, abs_of_pos hws]
          exact (mul_le_mul hwe hf_le (abs_nonneg _) (Real.exp_nonneg _)).trans
            (by ring_nf; exact le_rfl)
        · rw [hsupp hsJ, mul_zero, abs_zero]; positivity
      have hwf1 := hwf_bnd hCf1_nn (hf1s.trans hf₁₀_ess) (fun h ↦ (hf₀_supp s h).1)
      have hwf2 := hwf_bnd hCf2_nn (hf2s.trans hf₂₀_ess) (fun h ↦ (hf₀_supp s h).2)
      have hrat_h1 := expWeight_ratio_bounds hμ hε (heq.h₁_le_self hs_nn)
        ((heq.delay_h₁ hs_nn).2.trans eq.τ₁_le_maxDelay) t₁
      obtain ⟨hd0_h1, hd1_h1, _⟩ := expWeightDeriv_bounds hμ hε t₁ (eq.h₁ s)
      have hwh1 : 0 < ψ_w (eq.h₁ s) := expWeight_pos hε t₁ μ (eq.h₁ s)
      have hrh1_d : |ψ_w' (eq.h₁ s) / ψ_w (eq.h₁ s)| ≤ μ := by
        rw [abs_div, abs_of_nonneg hd0_h1, abs_of_pos hwh1]
        exact div_le_of_le_mul₀ hwh1.le hμ.le hd1_h1
      constructor
      · have hb_t1 : |(ψ_w'' s / ψ_w s) * y s| ≤ μ ^ 2 * S := by
          rw [abs_mul]; exact mul_le_mul hr2 (hy_le_S s) (abs_nonneg _) (by positivity)
        have hb_t2 : |2 * (ψ_w' s / ψ_w s) * v_y s| ≤ 2 * μ * S := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hr1 two_pos.le) (hvy_le_S s)
            (abs_nonneg _) (by positivity)
        have hb_t3 : |2 * (ψ_w' s / ψ_w s) ^ 2 * y s| ≤ 2 * μ ^ 2 * S := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_pow]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hr1 2)
            two_pos.le) (hy_le_S s) (abs_nonneg _) (by positivity)
        have hb_t4 := abs_coeff_ratio_mul_le ha1s hrat_h1 (hvy_le_S (eq.h₁ s))
          (essSupOn_nonneg _ _)
        have hb_t5 : |eq.a₁ s * (ψ_w s / ψ_w (eq.h₁ s)) * (ψ_w' (eq.h₁ s) / ψ_w (eq.h₁ s)) *
            y (eq.h₁ s)| ≤ A₁_s * Real.exp (μ * Δ) * μ * S := by
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_pos (by linarith [hrat_h1.1] : 0 < ψ_w s / ψ_w (eq.h₁ s))]
          exact mul_le_mul (mul_le_mul (mul_le_mul ha1s hrat_h1.2 (by linarith [hrat_h1.1])
            (essSupOn_nonneg _ _)) hrh1_d (abs_nonneg _)
            (mul_nonneg (essSupOn_nonneg _ _) (Real.exp_nonneg _))) (hy_le_S _) (abs_nonneg _)
            (mul_nonneg (mul_nonneg (essSupOn_nonneg _ _) (Real.exp_nonneg _)) hμ.le)
        have hb_t6 := abs_coeff_ratio_mul_le ha2s (expWeight_ratio_bounds hμ hε
          (heq.h₂_le_self hs_nn) ((heq.delay_h₂ hs_nn).2.trans eq.τ₂_le_maxDelay) t₁)
          (hy_le_S (eq.h₂ s)) (essSupOn_nonneg _ _)
        have hb_t7 := abs_coeff_ratio_mul_le ha3s (expWeight_ratio_bounds hμ hε
          (heq.h₃_le_self hs_nn) ((heq.delay_h₃ hs_nn).2.trans eq.τ₃_le_maxDelay) t₁)
          (hw_le_S (eq.h₃ s)) (essSupOn_nonneg _ _)
        have htri : |g₁ s| ≤ |ψ_w s * f₁₀ s| + |(ψ_w'' s / ψ_w s) * y s| +
            |2 * (ψ_w' s / ψ_w s) * v_y s| + |2 * (ψ_w' s / ψ_w s) ^ 2 * y s| +
            |eq.a₁ s * (ψ_w s / ψ_w (eq.h₁ s) - 1) * v_y (eq.h₁ s)| +
            |eq.a₁ s * (ψ_w s / ψ_w (eq.h₁ s)) *
              (ψ_w' (eq.h₁ s) / ψ_w (eq.h₁ s)) * y (eq.h₁ s)| +
            |eq.a₂ s * (ψ_w s / ψ_w (eq.h₂ s) - 1) * y (eq.h₂ s)| +
            |eq.a₃ s * (ψ_w s / ψ_w (eq.h₃ s) - 1) * w (eq.h₃ s)| := by
          dsimp [g₁]
          exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
            ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
            (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)
        dsimp [δ₁]; linarith
      · have hb_t1 : |(ψ_w' s / ψ_w s) * w s| ≤ μ * S := by
          rw [abs_mul]; exact mul_le_mul hr1 (hw_le_S s) (abs_nonneg _) hμ.le
        have hb_t2 := abs_coeff_ratio_mul_le hb1s (expWeight_ratio_bounds hμ hε
          (heq.g₁_le_self hs_nn) ((heq.delay_g₁ hs_nn).2.trans eq.σ₁_le_maxDelay) t₁)
          (hw_le_S (eq.g₁ s)) (essSupOn_nonneg _ _)
        have hb_t3 := abs_coeff_ratio_mul_le hb2s (expWeight_ratio_bounds hμ hε
          (heq.g₂_le_self hs_nn) ((heq.delay_g₂ hs_nn).2.trans eq.σ₂_le_maxDelay) t₁)
          (hy_le_S (eq.g₂ s)) (essSupOn_nonneg _ _)
        have htri : |g₂ s| ≤ |ψ_w s * f₂₀ s| + |(ψ_w' s / ψ_w s) * w s| +
            |eq.b₁ s * (ψ_w s / ψ_w (eq.g₁ s) - 1) * w (eq.g₁ s)| +
            |eq.b₂ s * (ψ_w s / ψ_w (eq.g₂ s) - 1) * y (eq.g₂ s)| := by
          dsimp [g₂]
          exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
            (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
        dsimp [δ₂]; linarith
    have hcont_w := continuous_expWeight hε t₁ μ
    have hcont_w' := continuous_expWeightDeriv hε t₁ μ
    have hcont_w'' := continuous_expWeightDeriv2 hε t₁ μ
    have hcont_y : Continuous y := hcont_w.mul hx₀_cont
    have hcont_wc : Continuous w := hcont_w.mul hu₀_cont
    have hcont_vy : Continuous v_y := (hcont_w'.mul hx₀_cont).add (hcont_w.mul hv₀_cont)
    have hcont_r2 : Continuous fun s ↦ ψ_w'' s / ψ_w s :=
      hcont_w''.div hcont_w (fun s ↦ (expWeight_pos hε t₁ μ s).ne')
    have hcont_r1 : Continuous fun s ↦ ψ_w' s / ψ_w s :=
      hcont_w'.div hcont_w (fun s ↦ (expWeight_pos hε t₁ μ s).ne')
    have hm_term : ∀ {a f h : ℝ → ℝ}, MemLp a ∞ (volume.restrict (Ici 0)) → Continuous f →
        AEMeasurable h (volume.restrict (Ici 0)) →
        AEStronglyMeasurable (fun s ↦ a s * (ψ_w s / ψ_w (h s) - 1) * f (h s))
          (volume.restrict (Ici t₀)) := fun ha hf hh ↦
      ((aestronglyMeasurable_Ici_sub ht₀ ha).mul ((hcont_w.aestronglyMeasurable.div₀
        (aestronglyMeasurable_comp_of_continuous ht₀ hcont_w hh)).sub
          aestronglyMeasurable_const)).mul (aestronglyMeasurable_comp_of_continuous ht₀ hf hh)
    have hgm1 : AEStronglyMeasurable g₁ (volume.restrict (Ici t₀)) := by
      have hm_poly : AEStronglyMeasurable
          (fun s ↦ (ψ_w'' s / ψ_w s) * y s + 2 * (ψ_w' s / ψ_w s) * v_y s -
            2 * (ψ_w' s / ψ_w s) ^ 2 * y s) (volume.restrict (Ici t₀)) :=
        (((hcont_r2.mul hcont_y).add ((continuous_const.mul hcont_r1).mul hcont_vy)).sub
          ((continuous_const.mul (hcont_r1.pow 2)).mul hcont_y)).aestronglyMeasurable
      have hm_t5 := (((aestronglyMeasurable_Ici_sub ht₀ heq.memLp_a₁).mul
        (hcont_w.aestronglyMeasurable.div₀
          (aestronglyMeasurable_comp_of_continuous ht₀ hcont_w heq.aemeasurable_h₁))).mul
        (aestronglyMeasurable_comp_of_continuous ht₀ hcont_r1 heq.aemeasurable_h₁)).mul
        (aestronglyMeasurable_comp_of_continuous ht₀ hcont_y heq.aemeasurable_h₁)
      exact ((((((hcont_w.aestronglyMeasurable.mul hf₀.memLp_f₁.aestronglyMeasurable).add
        hm_poly).congr (Eventually.of_forall fun _ ↦ by
          dsimp [ψ_w]; ring)).sub
        (hm_term heq.memLp_a₁ hcont_vy heq.aemeasurable_h₁)).add hm_t5).sub
        (hm_term heq.memLp_a₂ hcont_y heq.aemeasurable_h₂)).sub
        (hm_term heq.memLp_a₃ hcont_wc heq.aemeasurable_h₃)
    have hgm2 : AEStronglyMeasurable g₂ (volume.restrict (Ici t₀)) :=
      (((hcont_w.aestronglyMeasurable.mul hf₀.memLp_f₂.aestronglyMeasurable).add
        (hcont_r1.mul hcont_wc).aestronglyMeasurable).sub
        (hm_term heq.memLp_b₁ hcont_wc heq.aemeasurable_g₁)).sub
        (hm_term heq.memLp_b₂ hcont_y heq.aemeasurable_g₂)
    let B₁ := Real.exp (μ * (2 * Δ + 2)) * cutoffF1Const eq * M₀ + δ₁ μ * S
    let B₂ := Real.exp (μ * (2 * Δ + 2)) * cutoffF2Const eq * M₀ + δ₂ μ * S
    have hexpΔ_nn : 0 ≤ Real.exp (μ * Δ) - 1 := by
      linarith [Real.one_le_exp (mul_nonneg hμ.le hΔ)]
    have hδ₁_nn : 0 ≤ δ₁ μ := by
      dsimp [δ₁]
      exact add_nonneg (add_nonneg (add_nonneg (by positivity) (by positivity))
        (mul_nonneg (mul_nonneg (essSupOn_nonneg _ _) (Real.exp_nonneg _)) hμ.le))
        (mul_nonneg (add_nonneg (add_nonneg (essSupOn_nonneg _ _) (essSupOn_nonneg _ _))
          (essSupOn_nonneg _ _)) hexpΔ_nn)
    have hδ₂_nn : 0 ≤ δ₂ μ := by
      dsimp [δ₂]
      exact add_nonneg hμ.le
        (mul_nonneg (add_nonneg (essSupOn_nonneg _ _) (essSupOn_nonneg _ _)) hexpΔ_nn)
    have hB₁_nn : 0 ≤ B₁ :=
      add_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hCf1_nn) hM₀_nn)
        (mul_nonneg hδ₁_nn hS_nn)
    have hB₂_nn : 0 ≤ B₂ :=
      add_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hCf2_nn) hM₀_nn)
        (mul_nonneg hδ₂_nn hS_nn)
    have hg_adm : IsAdmissibleForcing t₀ g₁ g₂ := (isAdmissibleForcing_iff ..).mpr
      ⟨memLp_top_of_bound (μ := volume.restrict (Ici t₀)) hgm1 B₁
          (hae_g.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h.1),
       memLp_top_of_bound (μ := volume.restrict (Ici t₀)) hgm2 B₂
          (hae_g.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h.2)⟩
    have hg1_ess := essSupOn_le_of_ae_le hB₁_nn (hae_g.mono fun _ h ↦ h.1)
    have hg2_ess := essSupOn_le_of_ae_le hB₂_nn (hae_g.mono fun _ h ↦ h.2)
    have hS_bound :
        S ≤ (2 * K_bp + K_v) * (essSupOn (Ici t₀) g₁ + essSupOn (Ici t₀) g₂) := by
      have hbp_yw := hbp_bnd g₁ g₂ hg_adm y w hsol_yw
      have hC_nn : 0 ≤ K_bp * (essSupOn (Ici t₀) g₁ + essSupOn (Ici t₀) g₂) :=
        mul_nonneg hKbp.le (add_nonneg (essSupOn_nonneg _ _) (essSupOn_nonneg _ _))
      have hCv_nn : 0 ≤ K_v * (essSupOn (Ici t₀) g₁ + essSupOn (Ici t₀) g₂) :=
        mul_nonneg hKv.le (add_nonneg (essSupOn_nonneg _ _) (essSupOn_nonneg _ _))
      have hSy_le := sSup_Ici_le (f := y) hC_nn fun s hs ↦ (hbp_yw s hs).1
      have hSw_le := sSup_Ici_le (f := w) hC_nn fun s hs ↦ (hbp_yw s hs).2.1
      have hSv_le := sSup_Ici_le (f := v_y) hCv_nn fun s hs ↦ hvel_y ▸ (hbp_yw s hs).2.2
      dsimp [S]; linarith
    have hS_final : S ≤ C_tail * M₀ := by
      have h1 : essSupOn (Ici t₀) g₁ + essSupOn (Ici t₀) g₂ ≤ Real.exp (μ * (2 * Δ + 2)) *
          (cutoffF1Const eq + cutoffF2Const eq) * M₀ + δ_tot μ * S := by
        dsimp [B₁, B₂, δ_tot] at hg1_ess hg2_ess ⊢; linarith
      have h2 := hS_bound.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      have h3 : (2 * K_bp + K_v) * δ_tot μ * S ≤ (1 / 2) * S :=
        mul_le_mul_of_nonneg_right hμ_small hS_nn
      have h4 : S ≤ 2 * ((2 * K_bp + K_v) * (Real.exp (μ * (2 * Δ + 2)) *
          (cutoffF1Const eq + cutoffF2Const eq) * M₀)) := by linarith
      refine h4.trans_eq ?_; dsimp [C_tail]; ring
    have hψ_val : ψ_w t = (1 / 2) * Real.exp (μ * (t - t₁)) := by
      dsimp [ψ_w, ε]
      rw [expWeight_apply, ← Real.exp_add,
        show -μ * (t - t₁) + μ * (t - t₁) = 0 by ring, Real.exp_zero]
      ring
    have h_inv_ψ : ∀ z : ℝ, (1 / 2) * Real.exp (μ * (t - t₁)) * z ≤ C_tail * M₀ →
        z ≤ 2 * C_tail * Real.exp (-μ * (t - t₁)) * M₀ := fun z hz ↦ by
      have hmul :=
        mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2 * Real.exp (-μ * (t - t₁)))
      refine le_of_eq_of_le ?_ (hmul.trans_eq (by ring))
      rw [← mul_assoc, ← mul_assoc, mul_comm (2 * Real.exp (-μ * (t - t₁))) (1 / 2),
        show 1 / 2 * (2 * Real.exp (-μ * (t - t₁))) = Real.exp (-μ * (t - t₁)) by ring, mul_assoc,
        ← mul_assoc (Real.exp (-μ * (t - t₁))), ← Real.exp_add,
        show -μ * (t - t₁) + μ * (t - t₁) = 0 by ring, Real.exp_zero, one_mul]
    have hxy_t := hxu_tail t ht_tail.le
    have hxt_abs : |x t| ≤ 2 * C_tail * Real.exp (-μ * (t - t₁)) * M₀ := h_inv_ψ |x t| (by
      have hy_eq : |y t| = (1 / 2) * Real.exp (μ * (t - t₁)) * |x t| := by
        dsimp [y]; rw [hxy_t.1, abs_mul, hψ_val, abs_of_pos (by positivity)]
      exact hy_eq ▸ (hy_le_S t).trans hS_final)
    have hut_abs : |u t| ≤ 2 * C_tail * Real.exp (-μ * (t - t₁)) * M₀ := h_inv_ψ |u t| (by
      have hw_eq : |w t| = (1 / 2) * Real.exp (μ * (t - t₁)) * |u t| := by
        dsimp [w]; rw [hxy_t.2, abs_mul, hψ_val, abs_of_pos (by positivity)]
      exact hw_eq ▸ (hw_le_S t).trans hS_final)
    refine (max_le hxt_abs hut_abs).trans ?_
    gcongr; dsimp [M₁]; linarith [le_max_left (2 * C_tail) C_short]

end TailExponentialDecay

/-! ### 3. Extension to `0 ≤ t₁ < t₀` and Main Bohl–Perron Theorem -/

section MainTheorem

private lemma measurable_domRestrict_stitch {t₁ t₀ Δ : ℝ} (ht₁t₀ : t₁ ≤ t₀) {φ f : ℝ → ℝ}
    (hφ : Measurable ((Icc (t₁ - Δ) t₁).domRestrict φ))
    (hf : ContinuousOn f (Ici t₁)) (heq : ∀ s ≤ t₁, f s = φ s) :
    Measurable ((Icc (t₀ - Δ) t₀).domRestrict f) := by
  let f_ext : ℝ → ℝ := fun s ↦ f (max s t₁)
  have hf_ext_cont : Continuous f_ext :=
    hf.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  have hind_meas : Measurable ((Icc (t₁ - Δ) t₁).indicator φ) := by
    classical
    intro U hU
    have hset : (Icc (t₁ - Δ) t₁).indicator φ ⁻¹' U =
        (Subtype.val '' ((Icc (t₁ - Δ) t₁).domRestrict φ ⁻¹' U)) ∪
          (if (0 : ℝ) ∈ U then (Icc (t₁ - Δ) t₁)ᶜ else ∅) := by
      ext x; by_cases hx : x ∈ Icc (t₁ - Δ) t₁ <;> by_cases h0 : (0 : ℝ) ∈ U
      · simp only [Set.mem_preimage, Set.indicator_of_mem hx, Set.mem_union, Set.mem_image,
          Set.domRestrict_apply, ite_eq_left_iff.mpr fun h ↦ absurd h0 h, Set.mem_compl_iff]
        exact ⟨fun h ↦ Or.inl ⟨⟨x, hx⟩, h, rfl⟩,
          fun h ↦ h.elim (fun ⟨⟨_, _⟩, hy, rfl⟩ ↦ hy) (fun hc ↦ absurd hx hc)⟩
      · simp only [Set.mem_preimage, Set.indicator_of_mem hx, Set.mem_union, Set.mem_image,
          Set.domRestrict_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
          Set.mem_empty_iff_false, or_false]
        exact ⟨fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩, fun ⟨⟨_, _⟩, hy, rfl⟩ ↦ hy⟩
      · simp only [Set.mem_preimage, Set.indicator_of_notMem hx, Set.mem_union,
          ite_eq_left_iff.mpr fun h ↦ absurd h0 h, Set.mem_compl_iff]
        exact ⟨fun _ ↦ Or.inr hx, fun _ ↦ h0⟩
      · simp only [Set.mem_preimage, Set.indicator_of_notMem hx, Set.mem_union, Set.mem_image,
          Set.domRestrict_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
          Set.mem_empty_iff_false, or_false]
        exact ⟨fun h ↦ absurd h h0, fun ⟨⟨y, hy⟩, _, hyx⟩ ↦ absurd (hyx ▸ hy) hx⟩
    rw [hset]
    refine ((MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr
      (hφ hU)).union ?_
    by_cases h0 : (0 : ℝ) ∈ U <;> simp [h0, measurableSet_Icc.compl]
  let g : ℝ → ℝ := fun s ↦ if s ≤ t₁ then (Icc (t₁ - Δ) t₁).indicator φ s else f_ext s
  have hg_meas : Measurable g := Measurable.ite measurableSet_Iic hind_meas hf_ext_cont.measurable
  have hdom : (Icc (t₀ - Δ) t₀).domRestrict f = (Icc (t₀ - Δ) t₀).domRestrict g := by
    ext ⟨s, hs⟩; simp only [Set.domRestrict_apply, g]
    by_cases hs1 : s ≤ t₁
    · have hsI : s ∈ Icc (t₁ - Δ) t₁ := ⟨by linarith [hs.1], hs1⟩
      simp only [hs1, ↓reduceIte, Set.indicator_of_mem hsI, heq s hs1]
    · simp only [hs1, ↓reduceIte]; dsimp [f_ext]; rw [max_eq_left (not_le.mp hs1).le]
  rw [hdom]; exact hg_meas.comp measurable_subtype_coe

private lemma pre_t₀_rebased_sol {eq : CoupledDelayEq} (heq : eq.IsAdmissible)
    {t₀ t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁t₀ : t₁ < t₀) {φ₁ φ₂ ψ x u : ℝ → ℝ}
    (hinit : IsAdmissibleInitial t₁ eq.maxDelay φ₁ φ₂ ψ)
    (hsol : IsCoupledDelaySol eq t₁ φ₁ φ₂ ψ 0 0 x u) :
    let Δ := eq.maxDelay; let C_pre := gronwallFactorBP eq t₀
    IsAdmissibleInitial t₀ Δ x (vel φ₂ t₁ x) u ∧
    initSupNorm t₀ Δ x (vel φ₂ t₁ x) u ≤ C_pre * initSupNorm t₁ Δ φ₁ φ₂ ψ ∧
    IsCoupledDelaySol eq t₀ x (vel φ₂ t₁ x) u 0 0 x u ∧
    ∀ t ∈ Icc t₁ t₀, max |x t| |u t| ≤ C_pre * initSupNorm t₁ Δ φ₁ φ₂ ψ := by
  intro Δ C_pre
  let M₁_init := initSupNorm t₁ Δ φ₁ φ₂ ψ
  have hM₁_nn : 0 ≤ M₁_init := initSupNorm_nonneg _ _ _ _ _
  have ht₀ : 0 ≤ t₀ := ht₁.trans ht₁t₀.le
  have hCpre_ge_one : 1 ≤ C_pre := gronwallFactorBP_ge_one eq ht₀
  have hgr_all : ∀ s ∈ Icc t₁ t₀, |x s| + |vel φ₂ t₁ x s| + |u s| ≤ C_pre * M₁_init := fun s hs ↦ by
    have hgf : gronwallFactorBP eq (t₀ - t₁) ≤ C_pre :=
      gronwallFactorBP_mono eq (sub_nonneg.mpr ht₁t₀.le) (by linarith)
    exact (gronwall_zero_sol_bound heq ht₁ ht₁t₀.le hinit hsol s hs).trans
      (mul_le_mul_of_nonneg_right hgf hM₁_nn)
  have hicc_bnd : ∀ s ∈ Icc (t₀ - Δ) t₀,
      |x s| + |vel φ₂ t₁ x s| + |u s| ≤ C_pre * M₁_init := fun s hs ↦ by
    rcases le_or_gt s t₁ with hle | hlt
    · rw [hsol.x_eq_initial hle, vel_apply_of_le _ _ hle, hsol.u_eq_initial hle]
      exact (hinit.abs_add_le_initSupNorm ⟨by linarith [hs.1], hle⟩).trans
        (le_mul_of_one_le_left hM₁_nn hCpre_ge_one)
    · exact hgr_all s ⟨hlt.le, hs.2⟩
  have hinit' : IsAdmissibleInitial t₀ Δ x (vel φ₂ t₁ x) u := (isAdmissibleInitial_iff ..).mpr
    ⟨measurable_domRestrict_stitch ht₁t₀.le hinit.measurable_φ₁ hsol.continuousOn_x
        (fun _ hs ↦ hsol.x_eq_initial hs),
     measurable_domRestrict_stitch ht₁t₀.le hinit.measurable_φ₂ hsol.continuousOn_vel
        (fun _ hs ↦ vel_apply_of_le _ _ hs),
     measurable_domRestrict_stitch ht₁t₀.le hinit.measurable_ψ hsol.continuousOn_u
        (fun _ hs ↦ hsol.u_eq_initial hs),
     ⟨C_pre * M₁_init, fun s hs ↦ by
       linarith [hicc_bnd s hs, abs_nonneg (vel φ₂ t₁ x s), abs_nonneg (u s)]⟩,
     ⟨C_pre * M₁_init, fun s hs ↦ by
       linarith [hicc_bnd s hs, abs_nonneg (x s), abs_nonneg (u s)]⟩,
     ⟨C_pre * M₁_init, fun s hs ↦ by
       linarith [hicc_bnd s hs, abs_nonneg (x s), abs_nonneg (vel φ₂ t₁ x s)]⟩⟩
  have hsup' : initSupNorm t₀ Δ x (vel φ₂ t₁ x) u ≤ C_pre * M₁_init := by
    rw [initSupNorm_def]
    exact Real.sSup_le (by rintro _ ⟨s, hs, rfl⟩; exact hicc_bnd s hs) (by positivity)
  have hvel_eq : vel (vel φ₂ t₁ x) t₀ x = vel φ₂ t₁ x := by
    ext s; rcases le_or_gt s t₀ with hle | hlt
    · rw [vel_apply_of_le _ _ hle]
    · rw [vel_eq_deriv_of_gt _ _ hlt, vel_eq_deriv_of_gt _ _ (ht₁t₀.trans hlt)]
  have hsol' : IsCoupledDelaySol eq t₀ x (vel φ₂ t₁ x) u 0 0 x u := by
    have hsub_ioi : volume.restrict (Ioi t₀) ≤ volume.restrict (Ioi t₁) :=
      Measure.restrict_mono (Ioi_subset_Ioi ht₁t₀.le) le_rfl
    refine (isCoupledDelaySol_iff ..).mpr
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, hsol.locallyAC_x.mono ht₁t₀.le,
       ?_, hsol.locallyAC_u.mono ht₁t₀.le, ?_, ?_,
       hsol.ae_hasDerivAt_u.filter_mono (ae_mono hsub_ioi)⟩
    · rw [hvel_eq]; exact hsol.locallyAC_vel.mono ht₁t₀.le
    · intro t ht; rw [hvel_eq]
      exact (hsol.hasDerivWithinAt_x (ht₁t₀.le.trans ht)).mono (Ici_subset_Ici.mpr ht₁t₀.le)
    · rw [hvel_eq]; exact hsol.ae_hasDerivAt_vel.filter_mono (ae_mono hsub_ioi)
  refine ⟨hinit', hsup', hsol', fun s hs ↦ ?_⟩
  have hg := hgr_all s hs
  exact max_le (by linarith [abs_nonneg (vel φ₂ t₁ x s), abs_nonneg (u s)])
    (by linarith [abs_nonneg (x s), abs_nonneg (vel φ₂ t₁ x s)])

/-- **Bohl–Perron uniform exponential stability theorem** (`main.tex:216–225`, Lemma 1.1):
if there exists `t₀ ≥ 0` such that every admissible `L^∞[t₀, ∞)` forcing `(f₁, f₂)` produces a
bounded solution `(x, u)` on `[t₀, ∞)` for zero initial data at `t₀`, then the homogeneous
coupled delay system `(2.1)–(2.2)` is uniformly exponentially stable. -/
theorem bohlPerron_uniformExpStable {eq : CoupledDelayEq} (heq : eq.IsAdmissible)
    (hbp : ∃ t₀ ≥ (0 : ℝ), ∀ f₁ f₂ : ℝ → ℝ, IsAdmissibleForcing t₀ f₁ f₂ →
      ∀ x u : ℝ → ℝ, IsCoupledDelaySol eq t₀ 0 0 0 f₁ f₂ x u →
      (∃ C₁ : ℝ, ∀ t ≥ t₀, |x t| ≤ C₁) ∧ (∃ C₂ : ℝ, ∀ t ≥ t₀, |u t| ≤ C₂)) :
    IsUniformlyExpStable eq := by
  obtain ⟨t₀, ht₀, hbp₀⟩ := hbp
  obtain ⟨K_bp, hKbp, K_v, hKv, hbp_bnd⟩ := bp_xu_vel_bound heq ht₀ hbp₀
  obtain ⟨M₁, hM₁, μ, hμ, htail⟩ := weighted_decay_of_ge heq ht₀ K_bp K_v hKbp hKv hbp_bnd
  let Δ := eq.maxDelay; let C_pre := gronwallFactorBP eq t₀
  have hCpre_ge_one : 1 ≤ C_pre := gronwallFactorBP_ge_one eq ht₀
  let M := max M₁ 1 * C_pre * Real.exp (μ * t₀)
  have hM : 0 < M := by
    have h1 : 0 < max M₁ 1 := lt_of_lt_of_le hM₁ (le_max_left _ _)
    have h2 : 0 < C_pre := lt_of_lt_of_le zero_lt_one hCpre_ge_one
    dsimp [M]; positivity
  refine (isUniformlyExpStable_iff eq).mpr
    ⟨M, hM, μ, hμ, fun t₁ ht₁ φ₁ φ₂ ψ hinit x u hsol t ht ↦ ?_⟩
  let M₁_init := initSupNorm t₁ Δ φ₁ φ₂ ψ
  have hM₁_nn : 0 ≤ M₁_init := initSupNorm_nonneg _ _ _ _ _
  have hM₁_le_M : M₁ ≤ M := by
    have hexp_ge : 1 ≤ Real.exp (μ * t₀) := Real.one_le_exp (mul_nonneg hμ.le ht₀)
    have h1 : M₁ ≤ max M₁ 1 := le_max_left _ _
    have h2 : max M₁ 1 * 1 * 1 ≤ M := by
      dsimp [M]; exact mul_le_mul (mul_le_mul_of_nonneg_left hCpre_ge_one (by positivity))
        hexp_ge zero_le_one (by positivity)
    linarith
  rcases le_or_gt t₀ t₁ with ht₀t₁ | ht₁t₀
  · exact (htail t₁ ht₀t₁ φ₁ φ₂ ψ hinit x u hsol t ht).trans (by gcongr)
  · obtain ⟨hinit', hsup', hsol', hpre_bnd⟩ := pre_t₀_rebased_sol heq ht₁ ht₁t₀ hinit hsol
    rcases le_or_gt t t₀ with htt₀ | ht₀t
    · have hexp_1 : 1 ≤ Real.exp (μ * t₀) * Real.exp (-μ * (t - t₁)) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
      calc max |x t| |u t|
        _ ≤ C_pre * M₁_init * 1 := by linarith [hpre_bnd t ⟨ht, htt₀⟩]
        _ ≤ C_pre * M₁_init * (Real.exp (μ * t₀) * Real.exp (-μ * (t - t₁))) := by gcongr
        _ = (1 * C_pre * Real.exp (μ * t₀)) * Real.exp (-μ * (t - t₁)) * M₁_init := by ring
        _ ≤ M * Real.exp (-μ * (t - t₁)) * M₁_init := by
            gcongr; dsimp [M]; exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right M₁ 1) (by positivity)) (Real.exp_nonneg _)
    · have htail_t₀ := htail t₀ le_rfl x (vel φ₂ t₁ x) u hinit' x u hsol' t ht₀t.le
      have hsup_nn := initSupNorm_nonneg t₀ Δ x (vel φ₂ t₁ x) u
      have hexp_shift :
          Real.exp (-μ * (t - t₀)) ≤ Real.exp (μ * t₀) * Real.exp (-μ * (t - t₁)) := by
        rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
      calc max |x t| |u t|
        _ ≤ M₁ * Real.exp (-μ * (t - t₀)) * initSupNorm t₀ Δ x (vel φ₂ t₁ x) u := htail_t₀
        _ ≤ M₁ * (Real.exp (μ * t₀) * Real.exp (-μ * (t - t₁))) * (C_pre * M₁_init) := by gcongr
        _ = (M₁ * C_pre * Real.exp (μ * t₀)) * Real.exp (-μ * (t - t₁)) * M₁_init := by ring
        _ ≤ M * Real.exp (-μ * (t - t₁)) * M₁_init := by
            gcongr; dsimp [M]; exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left M₁ 1) (by positivity)) (Real.exp_nonneg _)

end MainTheorem

end Papers.arxiv_2206_05792
