module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasmita Mukherjee, Sishu Shankar Muni,
   Hammed Olawale Fatoyinbo, "Dynamical Model of Mild Atherosclerosis: Applied Mathematical
   Aspects", arXiv:2205.14982, https://arxiv.org/abs/2205.14982. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14982.SubcriticalHopfPolarSetup

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Poincaré Return-Map Second Derivative and Subcritical Polar Shooting Data

Proves the exact second derivative of the $[0, 2\pi]$ polar return map at $s = 0$, $\mu = \mu_0$:
$\partial_s^2 \Phi(0, \mu_0) = \frac{4\pi}{\omega_0^3}\,l_1(G_{\mu_0}, 0)$, and constructs the
subcritical polar shooting branch $(\mu(s), \rho(s))$ satisfying $\mu_0 < \mu(s)$ and outward
radial return expansion $\Phi(r, \mu(s)) > 0$ for $r \in (s, s + \eta_1]$.
-/

public section

namespace Papers.arxiv_2205_14982

open Asymptotics Filter Matrix Metric ODE Set Topology
open scoped ContDiff NNReal

lemma two_pi_mem_Icc : (2 * Real.pi : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) :=
  ⟨Real.two_pi_pos.le, le_rfl⟩

lemma zero_mem_Icc_two_pi : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) :=
  ⟨le_rfl, Real.two_pi_pos.le⟩

/-! ### 3. Second Derivative of the Poincaré Return Map and Single-Turn ODE Trajectory -/

private lemma peano_taylor_two_zero {φ : ℝ → ℝ} (hφ_c2 : ContDiffAt ℝ 2 φ 0) (hφ0 : φ 0 = 0) :
    (fun s : ℝ ↦ φ s - (deriv φ 0 * s + deriv (deriv φ) 0 / 2 * s ^ 2)) =o[𝓝 0]
      fun s ↦ s ^ 2 := by
  have hφ_id : PaperLib.PeanoTaylor.IteratedDifferentiableAt 2 φ 0 :=
    PaperLib.PeanoTaylor.ContDiffAt.iteratedDifferentiableAt hφ_c2 le_rfl
  have hpt := hφ_id.taylor_isLittleO (by decide : 1 ≤ 2)
  refine (hpt.trans_isBigO (Asymptotics.IsBigO.of_bound 1
    (Filter.Eventually.of_forall fun s ↦ by simp [sq_abs]))).congr_left fun s ↦ ?_
  have hsub2 : PaperLib.PeanoTaylor.peanoTaylorPoly φ 2 0 s =
      φ 0 + s • deriv φ 0 + (s ^ 2 / 2) • deriv (deriv φ) 0 := by
    rw [PaperLib.PeanoTaylor.peanoTaylorPoly_two, sub_zero]
    have hd1 : fderiv ℝ φ 0 s = s • deriv φ 0 := by
      have := (hφ_id.differentiableAt (by decide)).hasFDerivAt.fderiv
      rw [← this]; simp [smul_eq_mul]
    have hd2 : fderiv ℝ (fderiv ℝ φ) 0 s s = s ^ 2 • deriv (deriv φ) 0 := by
      have h1 : fderiv ℝ φ =ᶠ[𝓝 (0 : ℝ)] fun t ↦
          ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (deriv φ t) := by
        filter_upwards [hφ_id.eventually_differentiableAt (by decide)] with t _
        ext; simp
      have hd_df : DifferentiableAt ℝ (deriv φ) 0 := by
        have hcomp := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp 0
          (hφ_id.differentiableAt_fderiv (by decide))
        refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards [hφ_id.eventually_differentiableAt (by decide)] with t _
        simp
      have h_at : fderiv ℝ (fun t ↦
          ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (deriv φ t)) 0 =
          (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).comp
            (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
              (deriv (deriv φ) 0)) := by
        have h3 := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ
          (ContinuousLinearMap.id ℝ ℝ)).hasFDerivAt.comp 0 hd_df.hasFDerivAt
        change fderiv ℝ (⇑((ContinuousLinearMap.smulRightL ℝ ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)) ∘
          deriv φ) 0 = _
        rw [h3.fderiv]; congr 1; ext; simp
      rw [h1.fderiv_eq, h_at]; simp; ring_nf
    rw [hd1, hd2, smul_smul]; ring_nf
  rw [hsub2, hφ0]; simp only [smul_eq_mul, zero_add]; ring_nf

private lemma exp_sub_one_sub_le {w : ℝ} (hw : |w| ≤ 1) :
    |Real.exp w - (1 + w)| ≤ Real.exp 1 * w ^ 2 := by
  have ht := taylor_two_bound_of_hasDerivAt (g := fun t ↦ Real.exp t - 1)
    (g' := Real.exp) (g'' := Real.exp) (ε := Real.exp 1)
    (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1) (by simp)
    (fun t _ ↦ (Real.hasDerivAt_exp t).sub_const 1) (fun t _ ↦ Real.hasDerivAt_exp t)
    (fun t ht ↦ by
      have h0le : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht.2
      have h0ge : 0 < Real.exp t := Real.exp_pos t
      rw [Real.exp_zero, abs_le]
      exact ⟨by linarith [Real.add_one_le_exp (1 : ℝ)], by linarith⟩)
    (abs_le.mp hw)
  rw [Real.exp_zero] at ht
  have hsplit : Real.exp w - (1 + w) =
      (Real.exp w - 1 - (1 * w + 1 / 2 * w ^ 2)) + (1 / 2) * w ^ 2 := by ring
  calc |Real.exp w - (1 + w)|
      ≤ |Real.exp w - 1 - (1 * w + 1 / 2 * w ^ 2)| + |(1 / 2) * w ^ 2| :=
        hsplit ▸ abs_add_le _ _
    _ ≤ Real.exp 1 / 2 * w ^ 2 + (1 / 2) * w ^ 2 := by
        gcongr
        rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * w ^ 2)]
    _ ≤ Real.exp 1 * w ^ 2 := by
        have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith [sq_nonneg w]

private lemma polarSlope_unif_taylor {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {I₀ : Set ℝ} {μ₀ δ₁ : ℝ}
    {p₁ p₂ : ℝ → ℝ} (hI₀ : IsOpen I₀) (hμ₀_I₀ : μ₀ ∈ I₀) (hδ₁ : 0 < δ₁)
    (hslope_smooth : ContDiffOn ℝ (3 : ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ ↦ Bifurcation.polarSlope G q.1.1 q.2 q.1.2)
      ((I₀ ×ˢ univ) ×ˢ Ioo (-δ₁) δ₁))
    (hp_vals : ∀ θ : ℝ,
      Bifurcation.polarSlope G μ₀ 0 θ = 0 ∧
      deriv (fun r ↦ Bifurcation.polarSlope G μ₀ r θ) 0 = p₁ θ ∧
      deriv (deriv (fun r ↦ Bifurcation.polarSlope G μ₀ r θ)) 0 = p₂ θ) :
    ∀ η > 0, ∃ δ_u ∈ Ioo (0 : ℝ) (δ₁ / 2),
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ r ∈ Icc (-δ_u) δ_u,
        |Bifurcation.polarSlope G μ₀ r θ - (p₁ θ * r + p₂ θ / 2 * r ^ 2)| ≤ η / 2 * r ^ 2 := by
  let K := Icc (0 : ℝ) (2 * Real.pi)
  let U_sl : Set ((ℝ × ℝ) × ℝ) := (I₀ ×ˢ univ) ×ˢ Ioo (-δ₁) δ₁
  have hU_sl : IsOpen U_sl := (hI₀.prod isOpen_univ).prod isOpen_Ioo
  let F_sl : ((ℝ × ℝ) × ℝ) → ℝ := fun q ↦ Bifurcation.polarSlope G q.1.1 q.2 q.1.2
  let er : (ℝ × ℝ) × ℝ := ((0, 0), 1)
  let D1 : ((ℝ × ℝ) × ℝ) → ℝ := fun q ↦ fderiv ℝ F_sl q er
  let D2 : ((ℝ × ℝ) × ℝ) → ℝ := fun q ↦ fderiv ℝ D1 q er
  have hF1_on : ContDiffOn ℝ 2 (fderiv ℝ F_sl) U_sl :=
    hslope_smooth.fderiv_of_isOpen hU_sl (m := 2) (by decide)
  have hD1_on : ContDiffOn ℝ 2 D1 U_sl :=
    (ContinuousLinearMap.apply ℝ ℝ er).contDiff.comp_contDiffOn hF1_on
  have hD2_on : ContDiffOn ℝ 1 D2 U_sl :=
    (ContinuousLinearMap.apply ℝ ℝ er).contDiff.comp_contDiffOn
      (hD1_on.fderiv_of_isOpen hU_sl (m := 1) (by decide))
  have hD1_has : ∀ θ : ℝ, ∀ r ∈ Ioo (-δ₁) δ₁,
      HasDerivAt (fun t ↦ Bifurcation.polarSlope G μ₀ t θ) (D1 ((μ₀, θ), r)) r := fun θ r hr ↦ by
    have hd := ((hslope_smooth.contDiffAt (hU_sl.mem_nhds (x := ((μ₀, θ), r))
      ⟨⟨hμ₀_I₀, mem_univ θ⟩, hr⟩)).differentiableAt (by simp)).hasFDerivAt
    exact hd.comp_hasDerivAt r (hasDerivAt_const r (μ₀, θ) |>.prodMk (hasDerivAt_id r))
  have hD2_has : ∀ θ : ℝ, ∀ r ∈ Ioo (-δ₁) δ₁,
      HasDerivAt (fun t ↦ D1 ((μ₀, θ), t)) (D2 ((μ₀, θ), r)) r := fun θ r hr ↦ by
    have hd := ((hD1_on.contDiffAt (hU_sl.mem_nhds (x := ((μ₀, θ), r))
      ⟨⟨hμ₀_I₀, mem_univ θ⟩, hr⟩)).differentiableAt (by simp)).hasFDerivAt
    exact hd.comp_hasDerivAt r (hasDerivAt_const r (μ₀, θ) |>.prodMk (hasDerivAt_id r))
  have hD1_0 : ∀ θ : ℝ, D1 ((μ₀, θ), 0) = p₁ θ := fun θ ↦
    ((hD1_has θ 0 ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩).deriv.symm).trans (hp_vals θ).2.1
  have hD2_0 : ∀ θ : ℝ, D2 ((μ₀, θ), 0) = p₂ θ := fun θ ↦ by
    have hev : (fun t ↦ D1 ((μ₀, θ), t)) =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ deriv (fun u ↦ Bifurcation.polarSlope G μ₀ u θ) t := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ₁) hδ₁] with t ht
      exact (hD1_has θ t ht).deriv.symm
    have h1 := (hD2_has θ 0 ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩).deriv.symm
    rw [hev.deriv_eq] at h1
    exact h1.trans (hp_vals θ).2.2
  have hD2_cont : ContinuousOn (fun p : ℝ × ℝ ↦ D2 ((μ₀, p.2), p.1))
      (Icc (-(δ₁ / 2)) (δ₁ / 2) ×ˢ K) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ ((μ₀, p.2), p.1)) :=
      (continuous_const.prodMk continuous_snd).prodMk continuous_fst
    exact hD2_on.continuousOn.comp hc.continuousOn fun p hp ↦
      ⟨⟨hμ₀_I₀, mem_univ p.2⟩, ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩⟩
  have hD2_uc : UniformContinuousOn (fun p : ℝ × ℝ ↦ D2 ((μ₀, p.2), p.1))
      (Icc (-(δ₁ / 2)) (δ₁ / 2) ×ˢ K) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hD2_cont
  intro η hη
  rw [Metric.uniformContinuousOn_iff] at hD2_uc
  obtain ⟨δ', hδ', hδ'_spec⟩ := hD2_uc η hη
  let δ_u : ℝ := min (δ₁ / 4) (δ' / 2)
  have hδ_u : 0 < δ_u := lt_min (by positivity) (half_pos hδ')
  refine ⟨δ_u, ⟨hδ_u, (min_le_left _ _).trans_lt (by linarith)⟩, fun θ hθ r hr ↦ ?_⟩
  have hsub : Icc (-δ_u) δ_u ⊆ Ioo (-δ₁) δ₁ := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left (δ₁ / 4) (δ' / 2)],
     by linarith [ht.2, min_le_left (δ₁ / 4) (δ' / 2)]⟩
  have h_osc : ∀ t ∈ Icc (-δ_u) δ_u, |D2 ((μ₀, θ), t) - D2 ((μ₀, θ), 0)| ≤ η := by
    intro t ht
    have ht_half : (t, θ) ∈ Icc (-(δ₁ / 2)) (δ₁ / 2) ×ˢ K :=
      ⟨⟨by linarith [ht.1, min_le_left (δ₁ / 4) (δ' / 2)],
        by linarith [ht.2, min_le_left (δ₁ / 4) (δ' / 2)]⟩, hθ⟩
    have h0_half : ((0 : ℝ), θ) ∈ Icc (-(δ₁ / 2)) (δ₁ / 2) ×ˢ K :=
      ⟨⟨by linarith, by linarith⟩, hθ⟩
    have hdist : dist (t, θ) (0, θ) < δ' := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_left (abs_nonneg t)]
      exact (abs_le.mpr ht).trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ'))
    exact (hδ'_spec (t, θ) ht_half (0, θ) h0_half hdist).le
  have h_tay_bd := taylor_two_bound_of_hasDerivAt
    (g := fun t ↦ Bifurcation.polarSlope G μ₀ t θ)
    (g' := fun t ↦ D1 ((μ₀, θ), t)) (g'' := fun t ↦ D2 ((μ₀, θ), t))
    (neg_nonpos.mpr hδ_u.le) hδ_u.le (hp_vals θ).1
    (fun t ht ↦ hD1_has θ t (hsub ht))
    (fun t ht ↦ hD2_has θ t (hsub ht)) h_osc hr
  rwa [hD1_0 θ, hD2_0 θ] at h_tay_bd

private lemma polarSlope_first_deriv_eq {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {I₀ : Set ℝ} {μ₀ δ₁ r_p : ℝ}
    {p₁ p₂ : ℝ → ℝ} {ρImp : ℝ × ℝ → C(Icc (0 : ℝ) (2 * Real.pi), ℝ)}
    (hμ₀_I₀ : μ₀ ∈ I₀) (hr_p : 0 < r_p)
    (hslope_smooth : ContDiffOn ℝ (3 : ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ ↦ Bifurcation.polarSlope G q.1.1 q.2 q.1.2)
      ((I₀ ×ˢ univ) ×ˢ Ioo (-δ₁) δ₁))
    (hρ0 : ρImp (0, μ₀) = 0)
    (hρ_int : ∀ s, dist (s, μ₀) (0, μ₀) < r_p →
      (∀ ϑ : Icc (0 : ℝ) (2 * Real.pi), |s * Real.exp (ρImp (s, μ₀) ϑ)| < δ₁) ∧
      ∀ θ (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)),
        ρImp (s, μ₀) ⟨θ, hθ⟩ = ∫ ϑ in (0 : ℝ)..θ,
          Bifurcation.polarSlope G μ₀
            (s * Real.exp (ρImp (s, μ₀) (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le ϑ))) ϑ)
    (hr₀_c2 : ContDiffAt ℝ 2 (fun s ↦ ρImp (s, μ₀)) 0)
    (hp1_cont : Continuous p₁) {M₁ M₂ : ℝ} (hM₁_pos : M₁ > 0) (hM₂_pos : M₂ > 0)
    (hM₁ : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), |p₁ θ| ≤ M₁)
    (hM₂ : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), |p₂ θ| ≤ M₂)
    (h_unif_taylor : ∀ η > 0, ∃ δ_u ∈ Ioo (0 : ℝ) (δ₁ / 2),
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ r ∈ Icc (-δ_u) δ_u,
        |Bifurcation.polarSlope G μ₀ r θ - (p₁ θ * r + p₂ θ / 2 * r ^ 2)| ≤ η / 2 * r ^ 2)
    (hr₀_lip : ∀ᶠ s in 𝓝 (0 : ℝ), ‖ρImp (s, μ₀)‖ ≤ (‖deriv (fun s ↦ ρImp (s, μ₀)) 0‖ + 1) * |s|)
    (θ : Icc (0 : ℝ) (2 * Real.pi)) :
    deriv (fun s ↦ ρImp (s, μ₀)) 0 θ = ∫ ϑ in (0 : ℝ)..(θ : ℝ), p₁ ϑ := by
  let K := Icc (0 : ℝ) (2 * Real.pi)
  let r₀ : ℝ → C(K, ℝ) := fun s ↦ ρImp (s, μ₀)
  let u₁ : C(K, ℝ) := deriv r₀ 0
  have hu₁_has : HasDerivAt r₀ u₁ 0 := (hr₀_c2.differentiableAt (by simp)).hasDerivAt
  let evθ : C(K, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ θ
  have hevθ : HasDerivAt (fun s ↦ r₀ s θ) (u₁ θ) 0 :=
    evθ.hasFDerivAt.comp_hasDerivAt 0 hu₁_has
  obtain ⟨δ_u, hδ_u, h_tay⟩ := h_unif_taylor 1 zero_lt_one
  have hs_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |r₀ s θ - s * ∫ ϑ in (0 : ℝ)..(θ : ℝ), p₁ ϑ| ≤
        ((M₂ + 1) / 2 * Real.exp 2 + M₁ * (‖u₁‖ + 1) * Real.exp 1) * s ^ 2 *
          (2 * Real.pi) := by
    have hs_b1 : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        s < r_p ∧ s * Real.exp 1 < δ_u ∧ ‖r₀ s‖ ≤ (‖u₁‖ + 1) * |s| ∧ ‖r₀ s‖ ≤ 1 := by
      have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), s < r_p := Iio_mem_nhds hr_p
      have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), s * Real.exp 1 < δ_u :=
        ((continuous_id.mul continuous_const).continuousAt (x := (0 : ℝ))).eventually
          (show Iio δ_u ∈ 𝓝 ((0 : ℝ) * Real.exp 1) by
            rw [zero_mul]; exact Iio_mem_nhds hδ_u.1)
      have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), ‖r₀ s‖ ≤ 1 := by
        filter_upwards [hr₀_lip,
          Ioo_mem_nhds (neg_lt_zero.mpr (inv_pos.mpr (by positivity : 0 < ‖u₁‖ + 1)))
            (inv_pos.mpr (by positivity : 0 < ‖u₁‖ + 1))] with s hs hsb
        calc ‖r₀ s‖ ≤ (‖u₁‖ + 1) * |s| := hs
          _ ≤ (‖u₁‖ + 1) * (‖u₁‖ + 1)⁻¹ := mul_le_mul_of_nonneg_left (abs_le.mpr
              ⟨hsb.1.le, hsb.2.le⟩) (by positivity)
          _ = 1 := mul_inv_cancel₀ (by positivity)
      exact (h1.and (h2.and (hr₀_lip.and h3))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hs_b1, self_mem_nhdsWithin] with s ⟨hs_rp, hs_du, hs_lip, hs_one⟩
      (hs_pos : 0 < s)
    have hs_dist : dist (s, μ₀) (0, μ₀) < r_p := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact max_lt hs_rp hr_p
    have h_eq_int := (hρ_int s hs_dist).2 (θ : ℝ) θ.2
    have h_int_lin : s * ∫ ϑ in (0 : ℝ)..(θ : ℝ), p₁ ϑ =
        ∫ ϑ in (0 : ℝ)..(θ : ℝ), p₁ ϑ * s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun ϑ _ ↦ by ring
    change |r₀ s θ - s * ∫ ϑ in (0 : ℝ)..(θ : ℝ), p₁ ϑ| ≤ _
    rw [h_eq_int, h_int_lin]
    have h_sub_int : (∫ ϑ in (0 : ℝ)..(θ : ℝ),
          Bifurcation.polarSlope G μ₀
            (s * Real.exp (r₀ s (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le ϑ))) ϑ) -
        (∫ ϑ in (0 : ℝ)..(θ : ℝ), p₁ ϑ * s) =
        ∫ ϑ in (0 : ℝ)..(θ : ℝ),
          (Bifurcation.polarSlope G μ₀
            (s * Real.exp (r₀ s (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le ϑ))) ϑ -
            p₁ ϑ * s) := by
      refine (intervalIntegral.integral_sub ?_ ?_).symm
      · have hc_proj : Continuous (fun ϑ : ℝ ↦
            r₀ s (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le ϑ)) :=
          (r₀ s).continuous.comp continuous_projIcc
        have hc_arg : Continuous (fun ϑ : ℝ ↦
            ((μ₀, ϑ), s * Real.exp (r₀ s
              (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le ϑ)))) :=
          (continuous_const.prodMk continuous_id).prodMk
            (continuous_const.mul (Real.continuous_exp.comp hc_proj))
        exact (hslope_smooth.continuousOn.comp_continuous hc_arg fun ϑ ↦
          ⟨⟨hμ₀_I₀, mem_univ _⟩, abs_lt.mp ((hρ_int s hs_dist).1 _)⟩).intervalIntegrable _ _
      · exact (hp1_cont.mul continuous_const).intervalIntegrable _ _
    rw [h_sub_int]
    have hbd_integrand : ∀ ϑ ∈ uIoc 0 (θ : ℝ),
        ‖Bifurcation.polarSlope G μ₀
            (s * Real.exp (r₀ s (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le ϑ))) ϑ -
          p₁ ϑ * s‖ ≤
          ((M₂ + 1) / 2 * Real.exp 2 + M₁ * (‖u₁‖ + 1) * Real.exp 1) * s ^ 2 := by
      intro ϑ hϑ
      rw [Set.uIoc_of_le θ.2.1] at hϑ
      have hϑK : ϑ ∈ K := ⟨hϑ.1.le, hϑ.2.trans θ.2.2⟩
      let ϑk : K := ⟨ϑ, hϑK⟩
      rw [Set.projIcc_of_mem Real.two_pi_pos.le hϑK]
      let x : ℝ := s * Real.exp (r₀ s ϑk)
      have hρ_le1 : |r₀ s ϑk| ≤ 1 := (ContinuousMap.norm_coe_le_norm (r₀ s) ϑk).trans hs_one
      have hx_le : |x| ≤ s * Real.exp 1 := by
        dsimp [x]; rw [abs_mul, abs_of_pos hs_pos, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp hρ_le1).2) hs_pos.le
      have hx_icc : x ∈ Icc (-δ_u) δ_u := abs_le.mp (hx_le.trans hs_du.le)
      have h_t := h_tay ϑ hϑK x hx_icc
      have h_exp_sub : |Real.exp (r₀ s ϑk) - 1| ≤ Real.exp 1 * |r₀ s ϑk| := by
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
          (f := Real.exp) (s := Icc (-1) 1) (C := Real.exp 1)
          (fun t _ ↦ Real.differentiableAt_exp)
          (fun t ht ↦ by rw [Real.norm_eq_abs, Real.deriv_exp, abs_of_pos (Real.exp_pos _)]
                         exact Real.exp_le_exp.mpr ht.2)
          (convex_Icc (-1) 1) (show (0 : ℝ) ∈ Icc (-1) 1 from ⟨by norm_num, by norm_num⟩)
          (abs_le.mp hρ_le1)
        simpa using hmvt
      have hx_s : |x - s| ≤ (‖u₁‖ + 1) * Real.exp 1 * s ^ 2 := by
        calc |x - s| = s * |Real.exp (r₀ s ϑk) - 1| := by
              rw [show x - s = s * (Real.exp (r₀ s ϑk) - 1) by dsimp [x]; ring,
                abs_mul, abs_of_pos hs_pos]
          _ ≤ s * (Real.exp 1 * |r₀ s ϑk|) := mul_le_mul_of_nonneg_left h_exp_sub hs_pos.le
          _ ≤ s * (Real.exp 1 * ((‖u₁‖ + 1) * s)) := by
              gcongr
              calc |r₀ s ϑk| ≤ ‖r₀ s‖ := ContinuousMap.norm_coe_le_norm (r₀ s) ϑk
                _ ≤ (‖u₁‖ + 1) * |s| := hs_lip
                _ = (‖u₁‖ + 1) * s := by rw [abs_of_pos hs_pos]
          _ = (‖u₁‖ + 1) * Real.exp 1 * s ^ 2 := by ring
      have h_split : Bifurcation.polarSlope G μ₀ x ϑ - p₁ ϑ * s =
          (Bifurcation.polarSlope G μ₀ x ϑ - (p₁ ϑ * x + p₂ ϑ / 2 * x ^ 2)) +
            p₂ ϑ / 2 * x ^ 2 + p₁ ϑ * (x - s) := by ring
      rw [Real.norm_eq_abs, h_split]
      calc |Bifurcation.polarSlope G μ₀ x ϑ - (p₁ ϑ * x + p₂ ϑ / 2 * x ^ 2) +
            p₂ ϑ / 2 * x ^ 2 + p₁ ϑ * (x - s)|
          ≤ |Bifurcation.polarSlope G μ₀ x ϑ - (p₁ ϑ * x + p₂ ϑ / 2 * x ^ 2) +
              p₂ ϑ / 2 * x ^ 2| + |p₁ ϑ * (x - s)| := abs_add_le _ _
        _ ≤ (|Bifurcation.polarSlope G μ₀ x ϑ - (p₁ ϑ * x + p₂ ϑ / 2 * x ^ 2)| +
              |p₂ ϑ / 2 * x ^ 2|) + |p₁ ϑ * (x - s)| := by
            gcongr; exact abs_add_le _ _
        _ ≤ 1 / 2 * x ^ 2 + (M₂ / 2) * x ^ 2 + M₁ * |x - s| := by
            refine add_le_add (add_le_add h_t ?_) ?_
            · rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_sq]
              exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hM₂ ϑ hϑK)
                (by positivity)) (sq_nonneg x)
            · rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hM₁ ϑ hϑK) (abs_nonneg _)
        _ = (M₂ + 1) / 2 * |x| ^ 2 + M₁ * |x - s| := by rw [sq_abs]; ring
        _ ≤ (M₂ + 1) / 2 * (s * Real.exp 1) ^ 2 +
              M₁ * ((‖u₁‖ + 1) * Real.exp 1 * s ^ 2) := by
            gcongr
        _ = ((M₂ + 1) / 2 * Real.exp 2 + M₁ * (‖u₁‖ + 1) * Real.exp 1) * s ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := θ)
      hbd_integrand
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg θ.2.1] at hint_le
    calc _ ≤ ((M₂ + 1) / 2 * Real.exp 2 + M₁ * (‖u₁‖ + 1) * Real.exp 1) * s ^ 2 *
            (θ : ℝ) := hint_le
      _ ≤ ((M₂ + 1) / 2 * Real.exp 2 + M₁ * (‖u₁‖ + 1) * Real.exp 1) * s ^ 2 *
            (2 * Real.pi) := by
          gcongr; exact θ.2.2
  have htend1 : Tendsto (fun s : ℝ ↦ (r₀ s θ - r₀ 0 θ) / s) (𝓝[>] 0) (𝓝 (u₁ θ)) := by
    have h1 := (hevθ.tendsto_slope_zero).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ (mem_Ioi.mp hx).ne')
    simpa [smul_eq_mul, inv_mul_eq_div] using h1
  have htend2 : Tendsto (fun s : ℝ ↦ (r₀ s θ - r₀ 0 θ) / s) (𝓝[>] 0)
      (𝓝 (∫ ϑ in (0 : ℝ)..(θ : ℝ), p₁ ϑ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let C := 2 * Real.pi * ((M₂ + 1) / 2 * Real.exp 2 + M₁ * (‖u₁‖ + 1) * Real.exp 1)
    have hC : 0 ≤ C := by positivity
    filter_upwards [hs_ev, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : 0 < ε / (C + 1)))] with
      s hs (hs_pos : 0 < s) hs_eps
    dsimp only [r₀]
    rw [Real.dist_eq, hρ0, ContinuousMap.zero_apply, sub_zero]
    have hdiv : |ρImp (s, μ₀) θ / s - ∫ ϑ in (0 : ℝ)..(θ : ℝ), p₁ ϑ| =
        |r₀ s θ - s * ∫ ϑ in (0 : ℝ)..(θ : ℝ), p₁ ϑ| / s := by
      dsimp only [r₀]
      rw [show ρImp (s, μ₀) θ / s - ∫ ϑ in (0 : ℝ)..(θ : ℝ), p₁ ϑ =
          (ρImp (s, μ₀) θ - s * ∫ ϑ in (0 : ℝ)..(θ : ℝ), p₁ ϑ) / s by
            field_simp [hs_pos.ne'],
        abs_div, abs_of_pos hs_pos]
    rw [hdiv, div_lt_iff₀ hs_pos]
    calc |r₀ s θ - s * ∫ ϑ in (0 : ℝ)..(θ : ℝ), p₁ ϑ|
        ≤ C * s ^ 2 := by dsimp [C]; linarith [hs]
      _ = (C * s) * s := by ring
      _ < ε * s := by
          have hCs : C * s < ε := by
            have hs1 : s < ε / (C + 1) := hs_eps
            calc C * s ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hs1.le hC
              _ < (C + 1) * (ε / (C + 1)) := by nlinarith [div_pos hε (by linarith : 0 < C + 1)]
              _ = ε := by field_simp [(by linarith : C + 1 ≠ 0)]
          exact mul_lt_mul_of_pos_right hCs hs_pos
  exact tendsto_nhds_unique htend1 htend2

private lemma phi_isLittleO_quad {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {I₀ : Set ℝ} {μ₀ ω₀ δ₁ r_p : ℝ}
    {p₁ p₂ U₁ : ℝ → ℝ} {l₁ : ℝ} {ρImp : ℝ × ℝ → C(Icc (0 : ℝ) (2 * Real.pi), ℝ)}
    (hμ₀_I₀ : μ₀ ∈ I₀) (hr_p : 0 < r_p)
    (hslope_smooth : ContDiffOn ℝ (3 : ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ ↦ Bifurcation.polarSlope G q.1.1 q.2 q.1.2)
      ((I₀ ×ˢ univ) ×ˢ Ioo (-δ₁) δ₁))
    (hρ0 : ρImp (0, μ₀) = 0)
    (hρ_int : ∀ s, dist (s, μ₀) (0, μ₀) < r_p →
      (∀ ϑ : Icc (0 : ℝ) (2 * Real.pi), |s * Real.exp (ρImp (s, μ₀) ϑ)| < δ₁) ∧
      ∀ θ (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)),
        ρImp (s, μ₀) ⟨θ, hθ⟩ = ∫ ϑ in (0 : ℝ)..θ,
          Bifurcation.polarSlope G μ₀
            (s * Real.exp (ρImp (s, μ₀) (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le ϑ))) ϑ)
    (hr₀_c2 : ContDiffAt ℝ 2 (fun s ↦ ρImp (s, μ₀)) 0)
    (hp1_cont : Continuous p₁) (hp2_cont : Continuous p₂)
    (hU₁_deriv : ∀ θ : ℝ, HasDerivAt U₁ (p₁ θ) θ)
    (h_int_p1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), p₁ θ = 0)
    (h_int_p1_U1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), p₁ θ * U₁ θ = 0)
    (h_int_p2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), p₂ θ / 2 = (2 * Real.pi / ω₀) * l₁)
    (hu₁_eq : ∀ θ : Icc (0 : ℝ) (2 * Real.pi),
      deriv (fun s ↦ ρImp (s, μ₀)) 0 θ = U₁ (θ : ℝ))
    {M₁ M₂ : ℝ} (hM₁_pos : M₁ > 0) (hM₂_pos : M₂ > 0)
    (hM₁ : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), |p₁ θ| ≤ M₁)
    (hM₂ : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), |p₂ θ| ≤ M₂)
    (h_unif_taylor : ∀ η > 0, ∃ δ_u ∈ Ioo (0 : ℝ) (δ₁ / 2),
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ r ∈ Icc (-δ_u) δ_u,
        |Bifurcation.polarSlope G μ₀ r θ - (p₁ θ * r + p₂ θ / 2 * r ^ 2)| ≤ η / 2 * r ^ 2)
    (hr₀_lip : ∀ᶠ s in 𝓝 (0 : ℝ), ‖ρImp (s, μ₀)‖ ≤ (‖deriv (fun s ↦ ρImp (s, μ₀)) 0‖ + 1) * |s|) :
    (fun s : ℝ ↦ ρImp (s, μ₀) ⟨2 * Real.pi, two_pi_mem_Icc⟩ -
      (2 * Real.pi / ω₀) * l₁ * s ^ 2) =o[𝓝[>] (0 : ℝ)] fun s ↦ s ^ 2 := by
  let K := Icc (0 : ℝ) (2 * Real.pi)
  let r₀ : ℝ → C(K, ℝ) := fun s ↦ ρImp (s, μ₀)
  let u₁ : C(K, ℝ) := deriv r₀ 0
  have hu₁_has : HasDerivAt r₀ u₁ 0 := (hr₀_c2.differentiableAt (by simp)).hasDerivAt
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let η : ℝ := ε / (3 * Real.pi * Real.exp 2)
  have hη : 0 < η := by positivity
  obtain ⟨δ_u, hδ_u, h_tay⟩ := h_unif_taylor η hη
  let ε_u : ℝ := ε / (12 * Real.pi * M₁)
  have hε_u : 0 < ε_u := by positivity
  have hu₁_lo : ∀ᶠ s in 𝓝 (0 : ℝ), ‖r₀ s - s • u₁‖ ≤ ε_u * |s| := by
    have hlo := hu₁_has.isLittleO
    rw [show r₀ 0 = 0 from hρ0] at hlo
    simp only [sub_zero] at hlo
    simpa using hlo.bound hε_u
  have hs_b1 : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      s < r_p ∧ s * Real.exp 1 < δ_u ∧
      ‖r₀ s‖ ≤ (‖u₁‖ + 1) * |s| ∧ ‖r₀ s‖ ≤ 1 ∧
      ‖r₀ s - s • u₁‖ ≤ ε_u * |s| ∧
      M₁ * (Real.exp 1 * (‖u₁‖ + 1) ^ 2) * s ≤ ε / (12 * Real.pi) ∧
      M₂ / 2 * (Real.exp 2 * 2 * (‖u₁‖ + 1)) * s ≤ ε / (6 * Real.pi) := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), s < r_p := Iio_mem_nhds hr_p
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), s * Real.exp 1 < δ_u :=
      ((continuous_id.mul continuous_const).continuousAt (x := (0 : ℝ))).eventually
        (show Iio δ_u ∈ 𝓝 ((0 : ℝ) * Real.exp 1) by
          rw [zero_mul]; exact Iio_mem_nhds hδ_u.1)
    have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), ‖r₀ s‖ ≤ 1 := by
      filter_upwards [hr₀_lip,
        Ioo_mem_nhds (neg_lt_zero.mpr (inv_pos.mpr (by positivity : 0 < ‖u₁‖ + 1)))
          (inv_pos.mpr (by positivity : 0 < ‖u₁‖ + 1))] with s hs hsb
      calc ‖r₀ s‖ ≤ (‖u₁‖ + 1) * |s| := hs
        _ ≤ (‖u₁‖ + 1) * (‖u₁‖ + 1)⁻¹ :=
            mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hsb.1.le, hsb.2.le⟩) (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have h4 : ∀ᶠ s in 𝓝 (0 : ℝ),
        M₁ * (Real.exp 1 * (‖u₁‖ + 1) ^ 2) * s ≤ ε / (12 * Real.pi) := by
      have hc : Continuous fun s : ℝ ↦ M₁ * (Real.exp 1 * (‖u₁‖ + 1) ^ 2) * s := by fun_prop
      have hz : M₁ * (Real.exp 1 * (‖u₁‖ + 1) ^ 2) * (0 : ℝ) = 0 := mul_zero _
      have hev := (hc.continuousAt (x := (0 : ℝ))).eventually
        (show Iio (ε / (12 * Real.pi)) ∈ 𝓝 (M₁ * (Real.exp 1 * (‖u₁‖ + 1) ^ 2) * 0) by
          rw [hz]; exact Iio_mem_nhds (by positivity))
      exact hev.mono fun _ h ↦ h.le
    have h5 : ∀ᶠ s in 𝓝 (0 : ℝ),
        M₂ / 2 * (Real.exp 2 * 2 * (‖u₁‖ + 1)) * s ≤ ε / (6 * Real.pi) := by
      have hc : Continuous fun s : ℝ ↦ M₂ / 2 * (Real.exp 2 * 2 * (‖u₁‖ + 1)) * s := by fun_prop
      have hz : M₂ / 2 * (Real.exp 2 * 2 * (‖u₁‖ + 1)) * (0 : ℝ) = 0 := mul_zero _
      have hev := (hc.continuousAt (x := (0 : ℝ))).eventually
        (show Iio (ε / (6 * Real.pi)) ∈ 𝓝 (M₂ / 2 * (Real.exp 2 * 2 * (‖u₁‖ + 1)) * 0) by
          rw [hz]; exact Iio_mem_nhds (by positivity))
      exact hev.mono fun _ h ↦ h.le
    exact (h1.and (h2.and (hr₀_lip.and (h3.and (hu₁_lo.and (h4.and h5)))))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hs_b1, self_mem_nhdsWithin] with
    s ⟨hs_rp, hs_du, hs_lip, hs_one, hs_ulo, hs_c1, hs_c2⟩ (hs_pos : 0 < s)
  have hs_dist : dist (s, μ₀) (0, μ₀) < r_p := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact max_lt hs_rp hr_p
  have hφ_int : r₀ s ⟨2 * Real.pi, two_pi_mem_Icc⟩ = ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Bifurcation.polarSlope G μ₀
        (s * Real.exp (r₀ s (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le θ))) θ :=
    (hρ_int s hs_dist).2 (2 * Real.pi) two_pi_mem_Icc
  have h_ref_int : (2 * Real.pi / ω₀) * l₁ * s ^ 2 =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (s * p₁ θ + s ^ 2 * (p₁ θ * U₁ θ + p₂ θ / 2)) := by
    have hi1 : IntervalIntegrable (fun θ ↦ s * p₁ θ) MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul hp1_cont).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ ↦ s ^ 2 * (p₁ θ * U₁ θ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hp1_cont.mul (continuous_iff_continuousAt.mpr fun θ ↦
        (hU₁_deriv θ).continuousAt))).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun θ ↦ s ^ 2 * (p₂ θ / 2))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hp2_cont.div_const 2)).intervalIntegrable _ _
    have h_eq : (fun θ : ℝ ↦ s * p₁ θ + s ^ 2 * (p₁ θ * U₁ θ + p₂ θ / 2)) =
        fun θ ↦ (s * p₁ θ + s ^ 2 * (p₁ θ * U₁ θ)) + s ^ 2 * (p₂ θ / 2) := by
      ext θ; ring
    rw [h_eq, intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, h_int_p1, h_int_p1_U1, h_int_p2]
    ring
  rw [Real.norm_eq_abs]
  change |r₀ s ⟨2 * Real.pi, two_pi_mem_Icc⟩ - (2 * Real.pi / ω₀) * l₁ * s ^ 2| ≤ _
  rw [hφ_int, h_ref_int]
  have h_sub_int : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Bifurcation.polarSlope G μ₀
          (s * Real.exp (r₀ s (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le θ))) θ) -
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (s * p₁ θ + s ^ 2 * (p₁ θ * U₁ θ + p₂ θ / 2))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Bifurcation.polarSlope G μ₀
          (s * Real.exp (r₀ s (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le θ))) θ -
          (s * p₁ θ + s ^ 2 * (p₁ θ * U₁ θ + p₂ θ / 2))) := by
    refine (intervalIntegral.integral_sub ?_ ?_).symm
    · have hc_proj : Continuous (fun θ : ℝ ↦
          r₀ s (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le θ)) :=
        (r₀ s).continuous.comp continuous_projIcc
      have hc_arg : Continuous (fun θ : ℝ ↦
          ((μ₀, θ), s * Real.exp (r₀ s
            (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le θ)))) :=
        (continuous_const.prodMk continuous_id).prodMk
          (continuous_const.mul (Real.continuous_exp.comp hc_proj))
      exact (hslope_smooth.continuousOn.comp_continuous hc_arg fun θ ↦
        ⟨⟨hμ₀_I₀, mem_univ _⟩, abs_lt.mp ((hρ_int s hs_dist).1 _)⟩).intervalIntegrable _ _
    · exact ((continuous_const.mul hp1_cont).add (continuous_const.mul ((hp1_cont.mul
        (continuous_iff_continuousAt.mpr fun θ ↦ (hU₁_deriv θ).continuousAt)).add
        (hp2_cont.div_const 2)))).intervalIntegrable _ _
  rw [h_sub_int]
  have hbd_int : ∀ θ ∈ uIoc 0 (2 * Real.pi),
      ‖Bifurcation.polarSlope G μ₀
          (s * Real.exp (r₀ s (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le θ))) θ -
        (s * p₁ θ + s ^ 2 * (p₁ θ * U₁ θ + p₂ θ / 2))‖ ≤
        (ε / (2 * Real.pi)) * s ^ 2 := by
    intro θ hθ
    rw [Set.uIoc_of_le Real.two_pi_pos.le] at hθ
    have hθK : θ ∈ K := ⟨hθ.1.le, hθ.2⟩
    let θk : K := ⟨θ, hθK⟩
    rw [Set.projIcc_of_mem Real.two_pi_pos.le hθK]
    let x : ℝ := s * Real.exp (r₀ s θk)
    have hρ_le1 : |r₀ s θk| ≤ 1 := (ContinuousMap.norm_coe_le_norm (r₀ s) θk).trans hs_one
    have hx_le : |x| ≤ s * Real.exp 1 := by
      dsimp [x]; rw [abs_mul, abs_of_pos hs_pos, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp hρ_le1).2) hs_pos.le
    have hx_icc : x ∈ Icc (-δ_u) δ_u := abs_le.mp (hx_le.trans hs_du.le)
    have h_t1 := h_tay θ hθK x hx_icc
    have h_exp2 : |Real.exp (r₀ s θk) - (1 + r₀ s θk)| ≤ Real.exp 1 * (r₀ s θk) ^ 2 :=
      exp_sub_one_sub_le hρ_le1
    have h_r_lip : |r₀ s θk| ≤ (‖u₁‖ + 1) * s := by
      calc |r₀ s θk| ≤ ‖r₀ s‖ := ContinuousMap.norm_coe_le_norm (r₀ s) θk
        _ ≤ (‖u₁‖ + 1) * |s| := hs_lip
        _ = (‖u₁‖ + 1) * s := by rw [abs_of_pos hs_pos]
    have h_r_ulo : |r₀ s θk - s * U₁ θ| ≤ ε_u * s := by
      have h_eq : r₀ s θk - s * U₁ θ = (r₀ s - s • u₁) θk := by
        rw [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, hu₁_eq θk]
      rw [h_eq]
      calc |(r₀ s - s • u₁) θk| = ‖(r₀ s - s • u₁) θk‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖r₀ s - s • u₁‖ := ContinuousMap.norm_coe_le_norm _ θk
        _ ≤ ε_u * |s| := hs_ulo
        _ = ε_u * s := by rw [abs_of_pos hs_pos]
    have hx_quad : |x - (s + s ^ 2 * U₁ θ)| ≤
        (Real.exp 1 * (‖u₁‖ + 1) ^ 2 * s + ε_u) * s ^ 2 := by
      have h_eq : x - (s + s ^ 2 * U₁ θ) =
          s * (Real.exp (r₀ s θk) - (1 + r₀ s θk)) + s * (r₀ s θk - s * U₁ θ) := by
        dsimp [x]; ring
      rw [h_eq]
      calc |s * (Real.exp (r₀ s θk) - (1 + r₀ s θk)) + s * (r₀ s θk - s * U₁ θ)|
          ≤ |s * (Real.exp (r₀ s θk) - (1 + r₀ s θk))| + |s * (r₀ s θk - s * U₁ θ)| :=
            abs_add_le _ _
        _ = s * |Real.exp (r₀ s θk) - (1 + r₀ s θk)| + s * |r₀ s θk - s * U₁ θ| := by
            rw [abs_mul, abs_mul, abs_of_pos hs_pos]
        _ ≤ s * (Real.exp 1 * ((‖u₁‖ + 1) * s) ^ 2) + s * (ε_u * s) := by
            gcongr
            exact h_exp2.trans (by
              rw [← sq_abs (r₀ s θk)]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h_r_lip 2)
                (by positivity))
        _ = (Real.exp 1 * (‖u₁‖ + 1) ^ 2 * s + ε_u) * s ^ 2 := by ring
    have hx2_diff : |x ^ 2 - s ^ 2| ≤ (Real.exp 2 * 2 * (‖u₁‖ + 1)) * s ^ 3 := by
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
        (f := Real.exp) (s := Icc (-2) 2) (C := Real.exp 2)
        (fun t _ ↦ Real.differentiableAt_exp)
        (fun t ht ↦ by rw [Real.norm_eq_abs, Real.deriv_exp, abs_of_pos (Real.exp_pos _)]
                       exact Real.exp_le_exp.mpr ht.2)
        (convex_Icc (-2) 2) (show (0 : ℝ) ∈ Icc (-2) 2 from ⟨by norm_num, by norm_num⟩)
        (show 2 * r₀ s θk ∈ Icc (-2) 2 from
          ⟨by linarith [(abs_le.mp hρ_le1).1], by linarith [(abs_le.mp hρ_le1).2]⟩)
      have h_exp2m : |Real.exp (2 * r₀ s θk) - 1| ≤ Real.exp 2 * (2 * |r₀ s θk|) := by
        simpa [abs_mul] using hmvt
      have h_eq : x ^ 2 - s ^ 2 = s ^ 2 * (Real.exp (2 * r₀ s θk) - 1) := by
        dsimp [x]; rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring
      rw [h_eq, abs_mul, abs_of_nonneg (sq_nonneg s)]
      calc s ^ 2 * |Real.exp (2 * r₀ s θk) - 1|
          ≤ s ^ 2 * (Real.exp 2 * (2 * |r₀ s θk|)) :=
            mul_le_mul_of_nonneg_left h_exp2m (sq_nonneg s)
        _ ≤ s ^ 2 * (Real.exp 2 * (2 * ((‖u₁‖ + 1) * s))) := by gcongr
        _ = (Real.exp 2 * 2 * (‖u₁‖ + 1)) * s ^ 3 := by ring
    have h_split : Bifurcation.polarSlope G μ₀ x θ -
          (s * p₁ θ + s ^ 2 * (p₁ θ * U₁ θ + p₂ θ / 2)) =
        (Bifurcation.polarSlope G μ₀ x θ - (p₁ θ * x + p₂ θ / 2 * x ^ 2)) +
          p₁ θ * (x - (s + s ^ 2 * U₁ θ)) + p₂ θ / 2 * (x ^ 2 - s ^ 2) := by ring
    rw [Real.norm_eq_abs, h_split]
    have ht1_bd : |Bifurcation.polarSlope G μ₀ x θ - (p₁ θ * x + p₂ θ / 2 * x ^ 2)| ≤
        (ε / (6 * Real.pi)) * s ^ 2 := by
      calc _ ≤ η / 2 * x ^ 2 := h_t1
        _ = η / 2 * |x| ^ 2 := by rw [sq_abs]
        _ ≤ η / 2 * (s * Real.exp 1) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx_le 2) (by positivity)
        _ = (η / 2 * Real.exp 2) * s ^ 2 := by rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring
        _ = (ε / (6 * Real.pi)) * s ^ 2 := by
            dsimp [η]; field_simp [Real.pi_ne_zero, (Real.exp_pos 2).ne']; ring
    have ht2_bd : |p₁ θ * (x - (s + s ^ 2 * U₁ θ))| ≤ (ε / (6 * Real.pi)) * s ^ 2 := by
      rw [abs_mul]
      calc |p₁ θ| * |x - (s + s ^ 2 * U₁ θ)|
          ≤ M₁ * ((Real.exp 1 * (‖u₁‖ + 1) ^ 2 * s + ε_u) * s ^ 2) :=
            mul_le_mul (hM₁ θ hθK) hx_quad (abs_nonneg _) hM₁_pos.le
        _ = (M₁ * (Real.exp 1 * (‖u₁‖ + 1) ^ 2) * s + M₁ * ε_u) * s ^ 2 := by ring
        _ ≤ (ε / (12 * Real.pi) + ε / (12 * Real.pi)) * s ^ 2 := by
            have hm : M₁ * ε_u = ε / (12 * Real.pi) := by
              dsimp [ε_u]; field_simp [Real.pi_ne_zero, hM₁_pos.ne']
            rw [hm]; exact mul_le_mul_of_nonneg_right (add_le_add hs_c1 le_rfl) (sq_nonneg s)
        _ = (ε / (6 * Real.pi)) * s ^ 2 := by ring
    have ht3_bd : |p₂ θ / 2 * (x ^ 2 - s ^ 2)| ≤ (ε / (6 * Real.pi)) * s ^ 2 := by
      rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      calc |p₂ θ| / 2 * |x ^ 2 - s ^ 2|
          ≤ (M₂ / 2) * ((Real.exp 2 * 2 * (‖u₁‖ + 1)) * s ^ 3) :=
            mul_le_mul (div_le_div_of_nonneg_right (hM₂ θ hθK) (by positivity))
              hx2_diff (abs_nonneg _) (by positivity)
        _ = (M₂ / 2 * (Real.exp 2 * 2 * (‖u₁‖ + 1)) * s) * s ^ 2 := by ring
        _ ≤ (ε / (6 * Real.pi)) * s ^ 2 :=
            mul_le_mul_of_nonneg_right hs_c2 (sq_nonneg s)
    calc |Bifurcation.polarSlope G μ₀ x θ - (p₁ θ * x + p₂ θ / 2 * x ^ 2) +
          p₁ θ * (x - (s + s ^ 2 * U₁ θ)) + p₂ θ / 2 * (x ^ 2 - s ^ 2)|
        ≤ |Bifurcation.polarSlope G μ₀ x θ - (p₁ θ * x + p₂ θ / 2 * x ^ 2) +
            p₁ θ * (x - (s + s ^ 2 * U₁ θ))| + |p₂ θ / 2 * (x ^ 2 - s ^ 2)| :=
          abs_add_le _ _
      _ ≤ (|Bifurcation.polarSlope G μ₀ x θ - (p₁ θ * x + p₂ θ / 2 * x ^ 2)| +
            |p₁ θ * (x - (s + s ^ 2 * U₁ θ))|) + |p₂ θ / 2 * (x ^ 2 - s ^ 2)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ (ε / (6 * Real.pi)) * s ^ 2 + (ε / (6 * Real.pi)) * s ^ 2 +
            (ε / (6 * Real.pi)) * s ^ 2 := add_le_add (add_le_add ht1_bd ht2_bd) ht3_bd
      _ = (ε / (2 * Real.pi)) * s ^ 2 := by ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := 2 * Real.pi) hbd_int
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hint_le
  have hnorm_s2 : ‖s ^ 2‖ = s ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
  rw [hnorm_s2]
  calc _ ≤ (ε / (2 * Real.pi)) * s ^ 2 * (2 * Real.pi) := hint_le
    _ = ε * s ^ 2 := by field_simp [Real.pi_ne_zero]

private lemma phi_second_deriv_s_zero {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {Ω : Set (ℝ × (ℝ × ℝ))}
    {I₀ : Set ℝ} {μ₀ ω₀ δ₁ r_p : ℝ}
    (hΩ : IsOpen Ω) (hmem : (μ₀, (0, 0)) ∈ Ω)
    (hG : ContDiffOn ℝ 4 G Ω) (hzero : G (μ₀, (0, 0)) = (0, 0))
    (hω₀ : 0 < ω₀)
    (hLin : PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ₀, y)) (0, 0) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 0 | 0, 1 => -ω₀ | 1, 0 => ω₀ | 1, 1 => 0)
    (hI₀ : IsOpen I₀) (hμ₀_I₀ : μ₀ ∈ I₀) (hδ₁ : 0 < δ₁) (hr_p : 0 < r_p)
    (hI₀_sub : I₀ ×ˢ Metric.ball (0 : ℝ × ℝ) δ₁ ⊆ Ω)
    (hI₀_tube : ∀ μ ∈ I₀, ∀ r ∈ Ioo (-δ₁) δ₁, ∀ θ : ℝ,
      ω₀ / 2 < Bifurcation.polarAngularVel G μ r θ)
    {ρImp : ℝ × ℝ → C(Icc (0 : ℝ) (2 * Real.pi), ℝ)}
    (hρ_smooth : ContDiffOn ℝ 2 ρImp (Metric.ball (0, μ₀) r_p))
    (hρ0 : ρImp (0, μ₀) = 0)
    (hρ_int : ∀ s, dist (s, μ₀) (0, μ₀) < r_p →
      (∀ ϑ : Icc (0 : ℝ) (2 * Real.pi), |s * Real.exp (ρImp (s, μ₀) ϑ)| < δ₁) ∧
      ∀ θ (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)),
        ρImp (s, μ₀) ⟨θ, hθ⟩ = ∫ ϑ in (0 : ℝ)..θ,
          Bifurcation.polarSlope G μ₀
            (s * Real.exp (ρImp (s, μ₀) (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le ϑ))) ϑ) :
    let φ : ℝ → ℝ := fun s ↦ ρImp (s, μ₀) ⟨2 * Real.pi, two_pi_mem_Icc⟩
    deriv φ 0 = 0 ∧
      deriv (deriv φ) 0 =
        (4 * Real.pi / ω₀ ^ 3) * Bifurcation.hopfFirstLyapunov (fun y ↦ G (μ₀, y)) (0, 0) := by
  intro φ
  let K := Icc (0 : ℝ) (2 * Real.pi)
  let V : (ℝ × ℝ) → (ℝ × ℝ) := fun y ↦ G (μ₀, y)
  have hV_c3 : ContDiffAt ℝ 3 V (0, 0) :=
    (hG.contDiffAt (hΩ.mem_nhds hmem)).of_le (by exact_mod_cast (by norm_num : (3 : ℕ) ≤ 4))
      |>.comp (0, 0) (contDiffAt_const.prodMk contDiffAt_id)
  have hlyap_eq := hopfFirstLyapunov_canonical_eq hω₀ hzero hV_c3 hLin
  let d2 := iteratedFDeriv ℝ 2 V (0, 0)
  let d3 := iteratedFDeriv ℝ 3 V (0, 0)
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  let a20 := (d2 ![e₁, e₁]).1; let a11 := (d2 ![e₁, e₂]).1; let a02 := (d2 ![e₂, e₂]).1
  let b20 := (d2 ![e₁, e₁]).2; let b11 := (d2 ![e₁, e₂]).2; let b02 := (d2 ![e₂, e₂]).2
  let a30 := (d3 ![e₁, e₁, e₁]).1; let a21 := (d3 ![e₁, e₁, e₂]).1
  let a12 := (d3 ![e₁, e₂, e₂]).1; let a03 := (d3 ![e₂, e₂, e₂]).1
  let b30 := (d3 ![e₁, e₁, e₁]).2; let b21 := (d3 ![e₁, e₁, e₂]).2
  let b12 := (d3 ![e₁, e₂, e₂]).2; let b03 := (d3 ![e₂, e₂, e₂]).2
  let l₁ : ℝ :=
    ((a30 + a12 + b21 + b03) / 16 +
      (a11 * (a20 + a02) - b11 * (b20 + b02) - a20 * b20 + a02 * b02) / (16 * ω₀))
  have hl₁_eq : Bifurcation.hopfFirstLyapunov (fun y ↦ G (μ₀, y)) (0, 0) = ω₀ ^ 2 * l₁ :=
    hlyap_eq
  let R₁ : ℝ → ℝ := fun θ ↦
    Real.cos θ * (2⁻¹ * (a20 * Real.cos θ ^ 2 + 2 * a11 * Real.cos θ * Real.sin θ +
      a02 * Real.sin θ ^ 2)) +
    Real.sin θ * (2⁻¹ * (b20 * Real.cos θ ^ 2 + 2 * b11 * Real.cos θ * Real.sin θ +
      b02 * Real.sin θ ^ 2))
  let Θ₁ : ℝ → ℝ := fun θ ↦
    -Real.sin θ * (2⁻¹ * (a20 * Real.cos θ ^ 2 + 2 * a11 * Real.cos θ * Real.sin θ +
      a02 * Real.sin θ ^ 2)) +
    Real.cos θ * (2⁻¹ * (b20 * Real.cos θ ^ 2 + 2 * b11 * Real.cos θ * Real.sin θ +
      b02 * Real.sin θ ^ 2))
  let R₂ : ℝ → ℝ := fun θ ↦
    Real.cos θ * (6⁻¹ * (a30 * Real.cos θ ^ 3 + 3 * a21 * Real.cos θ ^ 2 * Real.sin θ +
        3 * a12 * Real.cos θ * Real.sin θ ^ 2 + a03 * Real.sin θ ^ 3)) +
      Real.sin θ * (6⁻¹ * (b30 * Real.cos θ ^ 3 + 3 * b21 * Real.cos θ ^ 2 * Real.sin θ +
        3 * b12 * Real.cos θ * Real.sin θ ^ 2 + b03 * Real.sin θ ^ 3))
  let p₁ : ℝ → ℝ := fun θ ↦ R₁ θ / ω₀
  let p₂ : ℝ → ℝ := fun θ ↦ 2 * R₂ θ / ω₀ - 2 * R₁ θ * Θ₁ θ / ω₀ ^ 2
  have hp_spec := polarSlope_radial_derivs hΩ hω₀ hmem hG hzero hLin
  have hp_vals : ∀ θ : ℝ,
      Bifurcation.polarSlope G μ₀ 0 θ = 0 ∧
      deriv (fun r ↦ Bifurcation.polarSlope G μ₀ r θ) 0 = p₁ θ ∧
      deriv (deriv (fun r ↦ Bifurcation.polarSlope G μ₀ r θ)) 0 = p₂ θ := fun θ ↦ by
    obtain ⟨h0, h1, h2⟩ := hp_spec θ
    exact ⟨h0, h1, h2⟩
  have hmaps0 : ∀ μ ∈ I₀, ∀ r ∈ Ioo (-δ₁) δ₁, ∀ θ : ℝ,
      (μ, (r * Real.cos θ, r * Real.sin θ)) ∈ I₀ ×ˢ Metric.ball (0 : ℝ × ℝ) δ₁ := fun μ hμ r hr θ ↦
    ⟨hμ, Metric.mem_ball.mpr (by
      rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt
        (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
          (Real.abs_cos_le_one θ)).trans_lt (abs_lt.mpr hr))
        (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
          (Real.abs_sin_le_one θ)).trans_lt (abs_lt.mpr hr)))⟩
  have hG4 : ContDiffOn ℝ ((3 + 1 : ℕ∞) : ℕ∞ω) G (I₀ ×ˢ Metric.ball (0 : ℝ × ℝ) δ₁) := by
    have h4 : ((3 + 1 : ℕ∞) : ℕ∞ω) = 4 := by decide
    rw [h4]; exact hG.mono hI₀_sub
  have hslope_smooth : ContDiffOn ℝ (3 : ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ ↦ Bifurcation.polarSlope G q.1.1 q.2 q.1.2)
      ((I₀ ×ˢ univ) ×ˢ Ioo (-δ₁) δ₁) :=
    Bifurcation.contDiffOn_polarSlope hI₀ hmaps0
      (fun μ hμ r hr θ ↦ by linarith [hI₀_tube μ hμ r hr θ]) hG4
  have h_unif_taylor := polarSlope_unif_taylor hI₀ hμ₀_I₀ hδ₁ hslope_smooth hp_vals
  let r₀ : ℝ → C(K, ℝ) := fun s ↦ ρImp (s, μ₀)
  have hr₀_c2 : ContDiffAt ℝ 2 r₀ 0 := by
    have hm : ((0 : ℝ), μ₀) ∈ Metric.ball ((0 : ℝ), μ₀) r_p := Metric.mem_ball_self hr_p
    exact (hρ_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hm)).comp 0
      (contDiffAt_id.prodMk contDiffAt_const)
  let u₁ : C(K, ℝ) := deriv r₀ 0
  have hu₁_has : HasDerivAt r₀ u₁ 0 := (hr₀_c2.differentiableAt (by simp)).hasDerivAt
  have hp1_cont : Continuous p₁ := by dsimp only [p₁, R₁]; fun_prop
  have hp2_cont : Continuous p₂ := by dsimp only [p₂, R₁, Θ₁, R₂]; fun_prop
  obtain ⟨M₁, hM₁_pos, hM₁⟩ : ∃ M₁ > 0, ∀ θ ∈ K, |p₁ θ| ≤ M₁ := by
    obtain ⟨θm, -, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, zero_mem_Icc_two_pi⟩
      hp1_cont.abs.continuousOn
    exact ⟨|p₁ θm| + 1, by positivity, fun θ hθ ↦ (hmax hθ).trans (by linarith)⟩
  obtain ⟨M₂, hM₂_pos, hM₂⟩ : ∃ M₂ > 0, ∀ θ ∈ K, |p₂ θ| ≤ M₂ := by
    obtain ⟨θm, -, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, zero_mem_Icc_two_pi⟩
      hp2_cont.abs.continuousOn
    exact ⟨|p₂ θm| + 1, by positivity, fun θ hθ ↦ (hmax hθ).trans (by linarith)⟩
  have hr₀_lip : ∀ᶠ s in 𝓝 (0 : ℝ), ‖r₀ s‖ ≤ (‖u₁‖ + 1) * |s| := by
    have hlo := hu₁_has.isLittleO
    rw [show r₀ 0 = 0 from hρ0] at hlo
    simp only [sub_zero] at hlo
    have h1 := hlo.bound zero_lt_one
    filter_upwards [h1] with s hs
    have htri : ‖r₀ s‖ ≤ ‖r₀ s - s • u₁‖ + ‖s • u₁‖ := by
      have : r₀ s = (r₀ s - s • u₁) + s • u₁ := by abel
      calc ‖r₀ s‖ = ‖(r₀ s - s • u₁) + s • u₁‖ := by rw [← this]
        _ ≤ ‖r₀ s - s • u₁‖ + ‖s • u₁‖ := norm_add_le _ _
    rw [one_mul, Real.norm_eq_abs] at hs
    rw [norm_smul, Real.norm_eq_abs] at htri
    linarith
  have hu₁_eq : ∀ θ : K, u₁ θ = ∫ ϑ in (0 : ℝ)..(θ : ℝ), p₁ ϑ := fun θ ↦
    polarSlope_first_deriv_eq hμ₀_I₀ hr_p hslope_smooth hρ0 hρ_int hr₀_c2 hp1_cont
      hM₁_pos hM₂_pos hM₁ hM₂ h_unif_taylor hr₀_lip θ
  let U₁ : ℝ → ℝ := fun θ ↦ ∫ ϑ in (0 : ℝ)..θ, p₁ ϑ
  have hU₁_deriv : ∀ θ : ℝ, HasDerivAt U₁ (p₁ θ) θ := fun θ ↦
    intervalIntegral.integral_hasDerivAt_right (hp1_cont.intervalIntegrable 0 θ)
      (hp1_cont.stronglyMeasurableAtFilter _ _) hp1_cont.continuousAt
  have hU₁_0 : U₁ 0 = 0 := intervalIntegral.integral_same
  have hU₁_2pi : U₁ (2 * Real.pi) = 0 :=
    integral_polarSlope_first_deriv ω₀ a20 a11 a02 b20 b11 b02
  have h_int_p1_U1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), p₁ θ * U₁ θ = 0 := by
    have hF : ∀ θ : ℝ, HasDerivAt (fun t ↦ U₁ t ^ 2 / 2) (p₁ θ * U₁ θ) θ := fun θ ↦ by
      convert ((hU₁_deriv θ).pow 2).div_const 2 using 1; ring
    have hcont : Continuous fun θ ↦ p₁ θ * U₁ θ :=
      hp1_cont.mul (continuous_iff_continuousAt.mpr fun θ ↦ (hU₁_deriv θ).continuousAt)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF θ)
      (hcont.intervalIntegrable 0 (2 * Real.pi)), hU₁_0, hU₁_2pi]
    norm_num
  have h_int_p2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), p₂ θ / 2 = (2 * Real.pi / ω₀) * l₁ := by
    have h_eq : (fun θ : ℝ ↦ p₂ θ / 2) = fun θ ↦ R₂ θ / ω₀ - R₁ θ * Θ₁ θ / ω₀ ^ 2 := by
      ext θ; dsimp [p₂]; ring
    rw [h_eq]
    simpa [R₁, Θ₁, R₂, l₁] using
      integral_polarSlope_second_deriv hω₀.ne' a20 a11 a02 b20 b11 b02
        a30 a21 a12 a03 b30 b21 b12 b03
  have hφ_lo_exp : (fun s : ℝ ↦ φ s - (2 * Real.pi / ω₀) * l₁ * s ^ 2) =o[𝓝[>] (0 : ℝ)]
      fun s ↦ s ^ 2 :=
    phi_isLittleO_quad hμ₀_I₀ hr_p hslope_smooth hρ0 hρ_int hr₀_c2 hp1_cont hp2_cont
      hU₁_deriv hU₁_2pi h_int_p1_U1 h_int_p2 hu₁_eq hM₁_pos hM₂_pos hM₁ hM₂ h_unif_taylor hr₀_lip
  let evEnd : C(K, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ ⟨2 * Real.pi, two_pi_mem_Icc⟩
  have hφ_c2 : ContDiffAt ℝ 2 φ 0 := by
    change ContDiffAt ℝ 2 (fun s ↦ evEnd (r₀ s)) 0
    exact (evEnd.contDiff.contDiffAt (x := r₀ 0)).comp (0 : ℝ) hr₀_c2
  have hφ0 : φ 0 = 0 := by simp [φ, hρ0]
  have hφ_taylor := peano_taylor_two_zero hφ_c2 hφ0
  have hdiff : (fun s : ℝ ↦
      deriv φ 0 * s + (deriv (deriv φ) 0 / 2 - (2 * Real.pi / ω₀) * l₁) * s ^ 2) =o[𝓝[>] 0]
      fun s ↦ s ^ 2 := by
    have hsub := hφ_lo_exp.sub (hφ_taylor.mono nhdsWithin_le_nhds)
    refine hsub.congr_left fun s ↦ ?_
    ring
  have hd1_zero : deriv φ 0 = 0 := by
    have h1 : (fun s : ℝ ↦
        deriv φ 0 + (deriv (deriv φ) 0 / 2 - (2 * Real.pi / ω₀) * l₁) * s) =o[𝓝[>] 0]
        fun _ ↦ (1 : ℝ) := by
      have h_lin : (fun s : ℝ ↦
          deriv φ 0 * s + (deriv (deriv φ) 0 / 2 - (2 * Real.pi / ω₀) * l₁) * s ^ 2) =o[𝓝[>] 0]
          fun s ↦ s :=
        hdiff.trans_isBigO (Asymptotics.IsBigO.of_bound 1 (by
          filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos),
            self_mem_nhdsWithin] with s hs (hs_pos : 0 < s)
          rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_pos (sq_pos_of_pos hs_pos),
            abs_of_pos hs_pos]
          nlinarith [hs.2]))
      rw [Asymptotics.isLittleO_iff] at h_lin ⊢
      intro ε hε
      filter_upwards [h_lin hε, self_mem_nhdsWithin] with s hs (hs_pos : 0 < s)
      rw [Real.norm_eq_abs, norm_one, mul_one]
      have hmul : s * |deriv φ 0 + (deriv (deriv φ) 0 / 2 - (2 * Real.pi / ω₀) * l₁) * s| ≤
          s * ε := by
        calc s * |deriv φ 0 + (deriv (deriv φ) 0 / 2 - (2 * Real.pi / ω₀) * l₁) * s|
            = |s| * |deriv φ 0 + (deriv (deriv φ) 0 / 2 - (2 * Real.pi / ω₀) * l₁) * s| := by
              rw [abs_of_pos hs_pos]
          _ = |s * (deriv φ 0 + (deriv (deriv φ) 0 / 2 - (2 * Real.pi / ω₀) * l₁) * s)| :=
              (abs_mul _ _).symm
          _ = ‖deriv φ 0 * s + (deriv (deriv φ) 0 / 2 - (2 * Real.pi / ω₀) * l₁) * s ^ 2‖ := by
              rw [Real.norm_eq_abs]; congr 1; ring
          _ ≤ ε * ‖s‖ := hs
          _ = s * ε := by rw [Real.norm_eq_abs, abs_of_pos hs_pos, mul_comm]
      exact le_of_mul_le_mul_left hmul hs_pos
    have h_tend : Tendsto (fun s : ℝ ↦
        deriv φ 0 + (deriv (deriv φ) 0 / 2 - (2 * Real.pi / ω₀) * l₁) * s)
        (𝓝[>] 0) (𝓝 (deriv φ 0)) := by
      have hc : Continuous fun s : ℝ ↦
          deriv φ 0 + (deriv (deriv φ) 0 / 2 - (2 * Real.pi / ω₀) * l₁) * s := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h_tend (h1.tendsto_zero_of_tendsto tendsto_const_nhds)
  have hd2_zero : deriv (deriv φ) 0 / 2 - (2 * Real.pi / ω₀) * l₁ = 0 := by
    have h2 : (fun _ : ℝ ↦ deriv (deriv φ) 0 / 2 - (2 * Real.pi / ω₀) * l₁) =o[𝓝[>] 0]
        fun _ ↦ (1 : ℝ) := by
      rw [Asymptotics.isLittleO_iff] at hdiff ⊢
      intro ε hε
      filter_upwards [hdiff hε, self_mem_nhdsWithin] with s hs (hs_pos : 0 < s)
      have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs_pos
      have hmul : s ^ 2 * |deriv (deriv φ) 0 / 2 - (2 * Real.pi / ω₀) * l₁| ≤ s ^ 2 * ε := by
        rw [hd1_zero, zero_mul, zero_add, Real.norm_eq_abs, abs_mul,
          abs_of_pos hs2, Real.norm_eq_abs, abs_of_pos hs2] at hs
        linarith
      simpa [Real.norm_eq_abs] using le_of_mul_le_mul_left hmul hs2
    exact tendsto_nhds_unique tendsto_const_nhds (h2.tendsto_zero_of_tendsto tendsto_const_nhds)
  refine ⟨hd1_zero, ?_⟩
  have hd2_eq : deriv (deriv φ) 0 = (4 * Real.pi / ω₀) * l₁ := by
    have h := sub_eq_zero.mp hd2_zero
    calc deriv (deriv φ) 0 = 2 * (deriv (deriv φ) 0 / 2) := by ring
      _ = 2 * ((2 * Real.pi / ω₀) * l₁) := by rw [h]
      _ = (4 * Real.pi / ω₀) * l₁ := by ring
  rw [hd2_eq, hl₁_eq]
  field_simp [hω₀.ne']

/-- Constructs the subcritical polar shooting branch `(μ, ρImp)` for a canonical $C^4$ planar Hopf
family `G` with `0 < hopfFirstLyapunov (G (μ₀, ·)) (0, 0)` and negative trace crossing derivative,
yielding `μ₀ < μ s` and outward radial return expansion `0 < ρImp (r, μ s) (2π)` on
`Ioc s (s + η₁)`. -/
theorem exists_subcriticalHopf_return_data {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {Ω : Set (ℝ × (ℝ × ℝ))}
    (hΩ : IsOpen Ω) {μ₀ ω₀ : ℝ} (hω₀ : 0 < ω₀) (hmem : (μ₀, (0, 0)) ∈ Ω)
    (hG : ContDiffOn ℝ 4 G Ω)
    (hzero : ∀ᶠ μ in 𝓝 μ₀, G (μ, (0, 0)) = (0, 0))
    (hLin : PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ₀, y)) (0, 0) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 0 | 0, 1 => -ω₀ | 1, 0 => ω₀ | 1, 1 => 0)
    (htrans : deriv (fun μ ↦
      (PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ, y)) (0, 0)).trace) μ₀ < 0)
    (hlyap : 0 < Bifurcation.hopfFirstLyapunov (fun y ↦ G (μ₀, y)) (0, 0)) :
    ∃ (I₀ : Set ℝ) (δ₁ ε : ℝ) (μ : ℝ → ℝ)
      (ρImp : ℝ × ℝ → C(Icc (0 : ℝ) (2 * Real.pi), ℝ)),
      IsOpen I₀ ∧ μ₀ ∈ I₀ ∧ 0 < δ₁ ∧ 0 < ε ∧
      I₀ ×ˢ Metric.ball (0 : ℝ × ℝ) δ₁ ⊆ Ω ∧
      (∀ μ' ∈ I₀, G (μ', (0, 0)) = (0, 0)) ∧
      (∀ μ' ∈ I₀, ∀ r ∈ Ioo (-δ₁) δ₁, ∀ θ : ℝ,
        (μ', (r * Real.cos θ, r * Real.sin θ)) ∈ Ω ∧
          ω₀ / 2 < Bifurcation.polarAngularVel G μ' r θ) ∧
      ContDiffOn ℝ 2 μ (Ioo (-ε) ε) ∧ μ 0 = μ₀ ∧
      (∀ s ∈ Ioo (-ε) ε, μ s ∈ I₀) ∧
      (∀ s ∈ Ioo 0 ε, μ₀ < μ s) ∧
      (∀ s ∈ Ioo (-ε) ε,
        (∀ ϑ : Icc (0 : ℝ) (2 * Real.pi), |s * Real.exp (ρImp (s, μ s) ϑ)| < δ₁) ∧
        |s| * Real.exp ‖ρImp (s, μ s)‖ < δ₁ ∧ ‖ρImp (s, μ s)‖ < 1) ∧
      ContDiffOn ℝ 2 (fun s ↦ ρImp (s, μ s)) (Ioo (-ε) ε) ∧
      (∀ s ∈ Ioo (-ε) ε,
        ρImp (s, μ s) ⟨0, zero_mem_Icc_two_pi⟩ = 0 ∧
        ρImp (s, μ s) ⟨2 * Real.pi, two_pi_mem_Icc⟩ = 0) ∧
      (∀ s ∈ Ioo (-ε) ε, ∀ θ (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)),
        ρImp (s, μ s) ⟨θ, hθ⟩ = ∫ ϑ in (0 : ℝ)..θ,
          Bifurcation.polarSlope G (μ s)
            (s * Real.exp (ρImp (s, μ s)
              (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le ϑ))) ϑ) ∧
      (∀ s ∈ Ioo 0 ε, ∃ η₂ η₁ : ℝ, 0 < η₂ ∧ η₂ ≤ η₁ / 2 ∧
        (∀ r ∈ Icc s (s + η₁),
          (∀ ϑ : Icc (0 : ℝ) (2 * Real.pi), |r * Real.exp (ρImp (r, μ s) ϑ)| < δ₁) ∧
          ρImp (r, μ s) ⟨0, zero_mem_Icc_two_pi⟩ = 0 ∧
          (∀ θ (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)),
            ρImp (r, μ s) ⟨θ, hθ⟩ = ∫ ϑ in (0 : ℝ)..θ,
              Bifurcation.polarSlope G (μ s)
                (r * Real.exp (ρImp (r, μ s)
                  (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le ϑ))) ϑ)) ∧
        (∀ r ∈ Ioc s (s + η₁),
          0 < ρImp (r, μ s) ⟨2 * Real.pi, two_pi_mem_Icc⟩) ∧
        (∀ r ∈ Icc s (s + η₂),
          r * Real.exp (ρImp (r, μ s) ⟨2 * Real.pi, two_pi_mem_Icc⟩) ≤ s + η₁) ∧
        ContinuousOn (fun r ↦ ρImp (r, μ s) ⟨2 * Real.pi, two_pi_mem_Icc⟩) (Icc s (s + η₁))) := by
  have hG2 : ContDiffOn ℝ 2 G Ω := hG.of_le (by decide)
  obtain ⟨η₁, δ₁, hη₁, hδ₁, hIη_sub, hIη_tube⟩ :=
    polar_tube_of_open hΩ hω₀ hmem hG2 hLin
  obtain ⟨r_z, hr_z, hzero_ball⟩ := Metric.eventually_nhds_iff.mp hzero
  let η₀ : ℝ := min η₁ r_z
  have hη₀ : 0 < η₀ := lt_min hη₁ hr_z
  let I₀ : Set ℝ := Ioo (μ₀ - η₀) (μ₀ + η₀)
  have hI₀ : IsOpen I₀ := isOpen_Ioo
  have hμ₀_I₀ : μ₀ ∈ I₀ := ⟨by linarith, by linarith⟩
  have hI₀_sub : I₀ ×ˢ Metric.ball (0 : ℝ × ℝ) δ₁ ⊆ Ω := fun p hp ↦
    hIη_sub ⟨⟨by linarith [hp.1.1, min_le_left η₁ r_z],
      by linarith [hp.1.2, min_le_left η₁ r_z]⟩, hp.2⟩
  have hI₀_tube : ∀ μ' ∈ I₀, ∀ r ∈ Ioo (-δ₁) δ₁, ∀ θ : ℝ,
      (μ', (r * Real.cos θ, r * Real.sin θ)) ∈ Ω ∧
        ω₀ / 2 < Bifurcation.polarAngularVel G μ' r θ := fun μ' hμ' r hr θ ↦
    hIη_tube μ' ⟨by linarith [hμ'.1, min_le_left η₁ r_z],
      by linarith [hμ'.2, min_le_left η₁ r_z]⟩ r hr θ
  have hzero_I₀ : ∀ μ' ∈ I₀, G (μ', (0, 0)) = (0, 0) := fun μ' hμ' ↦ hzero_ball (by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hμ'.1, min_le_right η₁ r_z], by linarith [hμ'.2, min_le_right η₁ r_z]⟩)
  have hmaps0 : ∀ μ' ∈ I₀, ∀ r ∈ Ioo (-δ₁) δ₁, ∀ θ : ℝ,
      (μ', (r * Real.cos θ, r * Real.sin θ)) ∈ I₀ ×ˢ Metric.ball (0 : ℝ × ℝ) δ₁ :=
    fun μ' hμ' r hr θ ↦ ⟨hμ', Metric.mem_ball.mpr (by
      rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt
        (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
          (Real.abs_cos_le_one θ)).trans_lt (abs_lt.mpr hr))
        (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
          (Real.abs_sin_le_one θ)).trans_lt (abs_lt.mpr hr)))⟩
  have hG4 : ContDiffOn ℝ ((3 + 1 : ℕ∞) : ℕ∞ω) G (I₀ ×ˢ Metric.ball (0 : ℝ × ℝ) δ₁) := by
    have h4 : ((3 + 1 : ℕ∞) : ℕ∞ω) = 4 := by decide
    rw [h4]; exact hG.mono hI₀_sub
  have hslope_smooth : ContDiffOn ℝ (3 : ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ ↦ Bifurcation.polarSlope G q.1.1 q.2 q.1.2)
      ((I₀ ×ˢ univ) ×ˢ Ioo (-δ₁) δ₁) :=
    Bifurcation.contDiffOn_polarSlope hI₀ hmaps0
      (fun μ' hμ' r hr θ ↦ by linarith [hI₀_tube μ' hμ' r hr θ]) hG4
  let K := Icc (0 : ℝ) (2 * Real.pi)
  let L_int := ContinuousMap.intervalIntegralOperator (E := ℝ) 0 (2 * Real.pi) Real.two_pi_pos.le
  let Ψ : (ℝ × ℝ) × C(K, ℝ) → C(K, ℝ) := fun ((s, μ'), ρ) ↦
    ρ - L_int (ContinuousMap.mkD
      (fun θ : K ↦ Bifurcation.polarSlope G μ' (s * Real.exp (ρ θ)) (θ : ℝ)) 0)
  have hk_eq : ((2 : ℕ∞) + 1 : ℕ∞) = 3 := by decide
  obtain ⟨hΨ_smooth, hΨ_deriv⟩ := polarShooting_contDiffOn (k := (2 : ℕ∞)) hI₀
    (hk_eq.symm ▸ hslope_smooth)
  let η' : ℝ := (δ₁ / 2) / Real.exp 1
  have hη' : 0 < η' := div_pos (half_pos hδ₁) (Real.exp_pos 1)
  have hη'_bd : η' * Real.exp 1 < δ₁ := by
    dsimp [η']; rw [div_mul_cancel₀ _ (Real.exp_pos 1).ne']; exact half_lt_self hδ₁
  let DΨ := (Ioo (-η') η' ×ˢ I₀) ×ˢ Metric.ball (0 : C(K, ℝ)) 1
  have hDΨ_open : IsOpen DΨ := (isOpen_Ioo.prod hI₀).prod Metric.isOpen_ball
  have hΨ_on := hΨ_smooth η' hη' hη'_bd
  have h0_in_DΨ : ((0, μ₀), (0 : C(K, ℝ))) ∈ DΨ :=
    ⟨⟨⟨neg_lt_zero.mpr hη', hη'⟩, hμ₀_I₀⟩, Metric.mem_ball_self zero_lt_one⟩
  have hΨ_at : ContDiffAt ℝ ((2 : ℕ∞) : ℕ∞ω) Ψ ((0, μ₀), (0 : C(K, ℝ))) :=
    hΨ_on.contDiffAt (hDΨ_open.mem_nhds h0_in_DΨ)
  have hk_ne0 : ((2 : ℕ∞) : ℕ∞ω) ≠ 0 := by decide
  have hinv_DΨ : (fderiv ℝ Ψ ((0, μ₀), (0 : C(K, ℝ))) ∘SL
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) C(K, ℝ)).IsInvertible := by
    have hslice := (hΨ_at.differentiableAt hk_ne0).hasFDerivAt.comp (0 : C(K, ℝ))
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0, μ₀) (0 : C(K, ℝ)))
    have hid : fderiv ℝ Ψ ((0, μ₀), (0 : C(K, ℝ))) ∘SL
        ContinuousLinearMap.inr ℝ (ℝ × ℝ) C(K, ℝ) = ContinuousLinearMap.id ℝ C(K, ℝ) := by
      rw [← hslice.fderiv]; exact (hΨ_deriv μ₀ hμ₀_I₀).fderiv
    rw [hid]
    exact ContinuousLinearMap.IsInvertible.of_inverse
      (ContinuousLinearMap.id_comp _) (ContinuousLinearMap.id_comp _)
  obtain ⟨U₁, hU₁_open, h0μ₀_U₁, hρ₁_smooth⟩ :=
    hΨ_on.exists_isOpen_contDiffOn_implicitFunction hDΨ_open h0_in_DΨ hk_ne0 hinv_DΨ
  let ρImp : (ℝ × ℝ) → C(K, ℝ) := hΨ_at.implicitFunction hk_ne0 hinv_DΨ
  have hρImp_0 : ρImp (0, μ₀) = 0 := hΨ_at.implicitFunction_apply_self hk_ne0 hinv_DΨ
  have hΨ_zero_center : Ψ ((0, μ₀), (0 : C(K, ℝ))) = 0 := by
    ext θ
    have hcont : Continuous (fun ϑ : K ↦ Bifurcation.polarSlope G μ₀ 0 (ϑ : ℝ)) := by
      have hc : Continuous (fun ϑ : K ↦ ((μ₀, (ϑ : ℝ)), (0 : ℝ))) :=
        (continuous_const.prodMk continuous_subtype_val).prodMk continuous_const
      exact hslope_smooth.continuousOn.comp_continuous hc fun ϑ ↦
        ⟨⟨hμ₀_I₀, mem_univ _⟩, ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩⟩
    have hslope_eq : ∀ ϑ : K, Bifurcation.polarSlope G μ₀ 0 (ϑ : ℝ) = 0 := fun ϑ ↦
      (Bifurcation.polarSlope_zero_center
        ((hG.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt (by simp)) hLin (ϑ : ℝ)).2.2
    change ((0 : C(K, ℝ)) - L_int (ContinuousMap.mkD
      (fun ϑ : K ↦ Bifurcation.polarSlope G μ₀ (0 * Real.exp ((0 : C(K, ℝ)) ϑ)) (ϑ : ℝ)) 0)) θ =
      (0 : C(K, ℝ)) θ
    rw [ContinuousMap.sub_apply, ContinuousMap.zero_apply, zero_sub, neg_eq_zero,
      ContinuousMap.intervalIntegralOperator_apply]
    simp only [zero_mul]
    rw [intervalIntegral.integral_congr fun ϑ _ ↦ by
      rw [ContinuousMap.mkD_apply_of_continuous hcont, hslope_eq]]
    simp
  have hρImp_ev_eq : ∀ᶠ p in 𝓝 ((0 : ℝ), μ₀), Ψ (p, ρImp p) = 0 := by
    filter_upwards [hΨ_at.eventually_apply_implicitFunction hk_ne0 hinv_DΨ] with p hp
    rw [hp, hΨ_zero_center]
  have hρImp_ev_ball : ∀ᶠ p in 𝓝 ((0 : ℝ), μ₀),
      p ∈ (Ioo (-η') η' ×ˢ I₀) ∩ U₁ ∧ ρImp p ∈ Metric.ball (0 : C(K, ℝ)) 1 := by
    have hρ_cont : ContinuousAt ρImp (0, μ₀) :=
      (hρ₁_smooth.contDiffAt (hU₁_open.mem_nhds h0μ₀_U₁)).continuousAt
    have hmem_D : ∀ᶠ p in 𝓝 ((0 : ℝ), μ₀), p ∈ (Ioo (-η') η' ×ˢ I₀) ∩ U₁ :=
      ((isOpen_Ioo.prod hI₀).inter hU₁_open).mem_nhds
        ⟨⟨⟨neg_lt_zero.mpr hη', hη'⟩, hμ₀_I₀⟩, h0μ₀_U₁⟩
    have hmem_B : ∀ᶠ p in 𝓝 ((0 : ℝ), μ₀), ρImp p ∈ Metric.ball (0 : C(K, ℝ)) 1 :=
      hρ_cont.eventually (by rw [hρImp_0]; exact Metric.ball_mem_nhds (0 : C(K, ℝ)) zero_lt_one)
    exact hmem_D.and hmem_B
  obtain ⟨r_p, hr_p, hball_p⟩ := Metric.eventually_nhds_iff.mp (hρImp_ev_eq.and hρImp_ev_ball)
  have hp_rad_bd : ∀ p : ℝ × ℝ, dist p (0, μ₀) < r_p →
      ∀ ϑ : K, |p.1 * Real.exp (ρImp p ϑ)| < δ₁ := fun p hp ϑ ↦ by
    obtain ⟨-, hp_in, hρ_ball⟩ := hball_p hp
    have hρ_bd : |ρImp p ϑ| < 1 := by
      have h1 := Metric.mem_ball.mp hρ_ball; rw [dist_zero_right] at h1
      exact lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (ρImp p) ϑ) h1
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |p.1| * Real.exp (ρImp p ϑ) ≤ η' * Real.exp 1 :=
          mul_le_mul (abs_lt.mpr hp_in.1.1).le (Real.exp_lt_exp.mpr (abs_lt.mp hρ_bd).2).le
            (Real.exp_pos _).le hη'.le
      _ < δ₁ := hη'_bd
  have hp_int_eq : ∀ p : ℝ × ℝ, dist p (0, μ₀) < r_p →
      ∀ θ (hθ : θ ∈ K), ρImp p ⟨θ, hθ⟩ = ∫ ϑ in (0 : ℝ)..θ,
        Bifurcation.polarSlope G p.2
          (p.1 * Real.exp (ρImp p (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le ϑ))) ϑ :=
    fun p hp θ hθ ↦ by
      obtain ⟨hΨp, hp_in, -⟩ := hball_p hp
      have hcont_sl : Continuous (fun ϑ : K ↦
          Bifurcation.polarSlope G p.2 (p.1 * Real.exp (ρImp p ϑ)) (ϑ : ℝ)) := by
        have hc : Continuous (fun ϑ : K ↦ ((p.2, (ϑ : ℝ)), p.1 * Real.exp (ρImp p ϑ))) :=
          (continuous_const.prodMk continuous_subtype_val).prodMk
            (continuous_const.mul (Real.continuous_exp.comp (ρImp p).continuous))
        exact hslope_smooth.continuousOn.comp_continuous hc fun ϑ ↦
          ⟨⟨hp_in.1.2, mem_univ _⟩, abs_lt.mp (hp_rad_bd p hp ϑ)⟩
      have hev := congrArg (fun f : C(K, ℝ) ↦ f ⟨θ, hθ⟩) hΨp
      change (ρImp p - L_int (ContinuousMap.mkD
        (fun ϑ : K ↦ Bifurcation.polarSlope G p.2 (p.1 * Real.exp (ρImp p ϑ)) (ϑ : ℝ)) 0))
        ⟨θ, hθ⟩ = (0 : C(K, ℝ)) ⟨θ, hθ⟩ at hev
      rw [ContinuousMap.sub_apply, ContinuousMap.zero_apply, sub_eq_zero,
        ContinuousMap.intervalIntegralOperator_apply] at hev
      rw [hev]
      refine intervalIntegral.integral_congr fun ϑ hϑ ↦ ?_
      have hϑ_icc : ϑ ∈ K := by
        rw [Set.uIcc_of_le hθ.1] at hϑ
        exact ⟨hϑ.1, hϑ.2.trans hθ.2⟩
      rw [ContinuousMap.mkD_apply_of_continuous hcont_sl]
      exact congrArg (Bifurcation.polarSlope G p.2 _)
        (congrArg Subtype.val (Set.projIcc_of_mem Real.two_pi_pos.le hϑ_icc))
  let evEnd : C(K, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ ⟨2 * Real.pi, two_pi_mem_Icc⟩
  let Φ : ℝ × ℝ → ℝ := fun p ↦ evEnd (ρImp p)
  have hΦ_smooth : ContDiffOn ℝ (2 : ℕ∞) Φ (Metric.ball (0, μ₀) r_p) :=
    evEnd.contDiff.comp_contDiffOn (hρ₁_smooth.mono fun p hp ↦ (hball_p hp).2.1.2)
  have hΦ_at0 : Φ (0, μ₀) = 0 := by simp [Φ, hρImp_0]
  have hΦ_s0_eq : ∀ᶠ μ' in 𝓝 μ₀,
      Φ (0, μ') = ∫ θ in (0 : ℝ)..(2 * Real.pi), Bifurcation.polarSlope G μ' 0 θ := by
    filter_upwards [Metric.ball_mem_nhds μ₀ hr_p] with μ' hμ'
    have hp_ball : dist ((0 : ℝ), μ') (0, μ₀) < r_p := by
      rw [Prod.dist_eq, dist_self]; exact max_lt hr_p hμ'
    simpa [Φ, evEnd] using hp_int_eq (0, μ') hp_ball (2 * Real.pi) two_pi_mem_Icc
  let cΦ : ℝ := (Real.pi / ω₀) *
    deriv (fun μ' ↦ (PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ', y)) (0, 0)).trace) μ₀
  have hcΦ_neg : cΦ < 0 := mul_neg_of_pos_of_neg (div_pos Real.pi_pos hω₀) htrans
  have hcΦ_ne : cΦ ≠ 0 := hcΦ_neg.ne
  have hΦ_deriv_μ : HasDerivAt (fun μ' ↦ Φ (0, μ')) cΦ μ₀ :=
    (polarSlope_mu_deriv_integral hΩ hω₀.ne' hmem (hG2.contDiffAt (hΩ.mem_nhds hmem))
      hLin).congr_of_eventuallyEq hΦ_s0_eq
  have hΦ_at : ContDiffAt ℝ ((2 : ℕ∞) : ℕ∞ω) Φ (0, μ₀) :=
    hΦ_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_p))
  have hΦ_inv : (fderiv ℝ Φ (0, μ₀) ∘SL ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    have hslice := (hΦ_at.differentiableAt hk_ne0).hasFDerivAt.comp μ₀
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) μ₀)
    have hlin : fderiv ℝ Φ (0, μ₀) ∘SL ContinuousLinearMap.inr ℝ ℝ ℝ =
        cΦ • ContinuousLinearMap.id ℝ ℝ := by
      rw [← hslice.fderiv, show (Φ ∘ Prod.mk (0 : ℝ)) = fun μ' ↦ Φ (0, μ') from rfl,
        hΦ_deriv_μ.hasFDerivAt.fderiv]
      ext; simp [cΦ, smul_eq_mul]
    rw [hlin]
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := cΦ⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      ?_ ?_ <;> ext <;> simp [hcΦ_ne]
  obtain ⟨U₂, hU₂_open, h0_U₂, hμ_smooth⟩ :=
    hΦ_smooth.exists_isOpen_contDiffOn_implicitFunction Metric.isOpen_ball
      (Metric.mem_ball_self hr_p) hk_ne0 hΦ_inv
  change 0 ∈ U₂ at h0_U₂
  let μ : ℝ → ℝ := hΦ_at.implicitFunction hk_ne0 hΦ_inv
  have hμ_0 : μ 0 = μ₀ := hΦ_at.implicitFunction_apply_self hk_ne0 hΦ_inv
  have hμ_ev_eq : ∀ᶠ s in 𝓝 (0 : ℝ), Φ (s, μ s) = 0 := by
    filter_upwards [hΦ_at.eventually_apply_implicitFunction hk_ne0 hΦ_inv] with s hs
    rw [hs, hΦ_at0]
  have hμ_cont : ContinuousAt μ 0 := (hμ_smooth.contDiffAt (hU₂_open.mem_nhds h0_U₂)).continuousAt
  have hμ_ev_ball : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ U₂ ∧ dist (s, μ s) (0, μ₀) < r_p := by
    have hev_p : ∀ᶠ s in 𝓝 (0 : ℝ), (s, μ s) ∈ Metric.ball (0, μ₀) r_p :=
      (continuousAt_id.prodMk hμ_cont).eventually
        (by rw [show ((fun x ↦ (id x, μ x)) 0) = ((0 : ℝ), μ₀) from Prod.ext rfl hμ_0]
            exact Metric.ball_mem_nhds ((0 : ℝ), μ₀) hr_p)
    exact Filter.Eventually.and (hU₂_open.mem_nhds h0_U₂) hev_p
  obtain ⟨ε₀, hε₀, hε₀_ball⟩ := Metric.eventually_nhds_iff.mp (hμ_ev_eq.and hμ_ev_ball)
  have hφ_derivs := phi_second_deriv_s_zero hΩ hmem hG (hzero_I₀ μ₀ hμ₀_I₀) hω₀ hLin hI₀ hμ₀_I₀
    hδ₁ hr_p hI₀_sub (fun μ' hμ' r hr θ ↦ (hI₀_tube μ' hμ' r hr θ).2)
    (hρ₁_smooth.mono fun p hp ↦ (hball_p hp).2.1.2) hρImp_0
    (fun s hs ↦ ⟨hp_rad_bd (s, μ₀) hs, hp_int_eq (s, μ₀) hs⟩)
  let κ₂ : ℝ := (4 * Real.pi / ω₀ ^ 3) * Bifurcation.hopfFirstLyapunov (fun y ↦ G (μ₀, y)) (0, 0)
  have hκ₂_pos : 0 < κ₂ := mul_pos (div_pos (by positivity) (pow_pos hω₀ 3)) hlyap
  have hφ1_0 : deriv (fun s ↦ Φ (s, μ₀)) 0 = 0 := hφ_derivs.1
  have hφ2_0 : deriv (deriv (fun s ↦ Φ (s, μ₀))) 0 = κ₂ := hφ_derivs.2
  let Φ₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ Φ p (1, 0)
  let Φ₂ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ Φ p (0, 1)
  have hΦ_fderiv_on : ContDiffOn ℝ 1 (fderiv ℝ Φ) (Metric.ball (0, μ₀) r_p) :=
    hΦ_smooth.fderiv_of_isOpen Metric.isOpen_ball (m := 1) (by decide)
  have hΦ₁_on : ContDiffOn ℝ 1 Φ₁ (Metric.ball (0, μ₀) r_p) := by
    change ContDiffOn ℝ 1 (fun p ↦ ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
      (fderiv ℝ Φ p)) (Metric.ball (0, μ₀) r_p)
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
      hΦ_fderiv_on
  have hΦ₂_on : ContDiffOn ℝ 1 Φ₂ (Metric.ball (0, μ₀) r_p) := by
    change ContDiffOn ℝ 1 (fun p ↦ ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
      (fderiv ℝ Φ p)) (Metric.ball (0, μ₀) r_p)
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
      hΦ_fderiv_on
  have hΦ_has_deriv : ∀ p ∈ Metric.ball ((0 : ℝ), μ₀) r_p,
      HasFDerivAt Φ (fderiv ℝ Φ p) p := fun p hp ↦
    ((hΦ_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hΦ₁_at0 : Φ₁ (0, μ₀) = 0 := by
    have h1 : HasDerivAt (fun s ↦ Φ (s, μ₀)) (Φ₁ (0, μ₀)) 0 := by
      change HasDerivAt (Φ ∘ fun s : ℝ ↦ (id s, μ₀))
        (fderiv ℝ Φ (0, μ₀) ((1 : ℝ), (0 : ℝ))) 0
      exact (hΦ_has_deriv (0, μ₀) (Metric.mem_ball_self hr_p)).comp_hasDerivAt (0 : ℝ)
        (HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) μ₀))
    rw [h1.deriv] at hφ1_0; exact hφ1_0
  have hΦ₂_at0 : Φ₂ (0, μ₀) = cΦ := by
    have h1 : HasDerivAt (fun μ' ↦ Φ (0, μ')) (Φ₂ (0, μ₀)) μ₀ := by
      change HasDerivAt (Φ ∘ fun μ' : ℝ ↦ ((0 : ℝ), id μ'))
        (fderiv ℝ Φ (0, μ₀) ((0 : ℝ), (1 : ℝ))) μ₀
      exact (hΦ_has_deriv (0, μ₀) (Metric.mem_ball_self hr_p)).comp_hasDerivAt μ₀
        (HasDerivAt.prodMk (hasDerivAt_const μ₀ (0 : ℝ)) (hasDerivAt_id μ₀))
    rw [← h1.deriv, hΦ_deriv_μ.deriv]
  have hμ_c2_0 : ContDiffAt ℝ 2 μ 0 :=
    hμ_smooth.contDiffAt (hU₂_open.mem_nhds h0_U₂)
  have hμ_d0 : HasDerivAt μ (deriv μ 0) 0 := (hμ_c2_0.differentiableAt (by simp)).hasDerivAt
  have hcomp_deriv_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
      Φ₁ (s, μ s) + Φ₂ (s, μ s) * deriv μ s = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε₀] with s hs
    have hds : dist s 0 < ε₀ := hs
    obtain ⟨_, hsU₂, hs_ball⟩ := hε₀_ball hds
    have hμ_diff_s : DifferentiableAt ℝ μ s :=
      (hμ_smooth.contDiffAt (hU₂_open.mem_nhds hsU₂)).differentiableAt (by simp)
    have hd_comp :
        HasDerivAt (fun t ↦ Φ (t, μ t)) (Φ₁ (s, μ s) + Φ₂ (s, μ s) * deriv μ s) s := by
      have hc := (hΦ_has_deriv (s, μ s) hs_ball).comp_hasDerivAt s
        (HasDerivAt.prodMk (hasDerivAt_id s) hμ_diff_s.hasDerivAt)
      have hpair : ((1 : ℝ), deriv μ s) =
          ((1 : ℝ), (0 : ℝ)) + (deriv μ s) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      refine hc.congr_deriv ?_
      rw [hpair, map_add, map_smul, smul_eq_mul]
      dsimp [Φ₁, Φ₂]; ring
    have hev0 : (fun t ↦ Φ (t, μ t)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hs] with t ht
      exact (hε₀_ball ht).1
    exact hd_comp.deriv.symm.trans (by rw [hev0.deriv_eq]; simp)
  have hμ'_0 : deriv μ 0 = 0 := by
    have h0 := Filter.Eventually.self_of_nhds hcomp_deriv_ev
    rw [hμ_0, hΦ₁_at0, hΦ₂_at0, zero_add, mul_eq_zero] at h0
    exact h0.resolve_left hcΦ_ne
  have hg₁_deriv : HasDerivAt (fun s ↦ Φ₁ (s, μ s)) κ₂ 0 := by
    have h1 := ((hΦ₁_on.contDiffAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hr_p))).differentiableAt (by simp)).hasFDerivAt
    have h1' : HasFDerivAt Φ₁ (fderiv ℝ Φ₁ (0, μ₀)) (0, μ 0) := by
      rwa [hμ_0]
    have hμ_d0' : HasDerivAt μ 0 0 := by simpa [hμ'_0] using hμ_d0
    have hpair : HasDerivAt (fun s ↦ (s, μ s)) ((1 : ℝ), (0 : ℝ)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) hμ_d0'
    have hcomp := h1'.comp_hasDerivAt (0 : ℝ) hpair
    have hslice : HasDerivAt (fun s ↦ Φ₁ (s, μ₀)) (fderiv ℝ Φ₁ (0, μ₀) ((1 : ℝ), (0 : ℝ))) 0 := by
      change HasDerivAt (Φ₁ ∘ fun s : ℝ ↦ (id s, μ₀))
        (fderiv ℝ Φ₁ (0, μ₀) ((1 : ℝ), (0 : ℝ))) 0
      exact h1.comp_hasDerivAt (0 : ℝ)
        (HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) μ₀))
    have hφ1_ev : (fun s ↦ Φ₁ (s, μ₀)) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ deriv (fun t ↦ Φ (t, μ₀)) s := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_p] with s hs
      have hsb : dist (s, μ₀) (0, μ₀) < r_p := by
        rw [Prod.dist_eq, dist_self]; exact max_lt hs hr_p
      have hd := (hΦ_has_deriv (s, μ₀) hsb).comp_hasDerivAt s
        (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s μ₀))
      exact hd.deriv.symm
    have heq_κ₂ : fderiv ℝ Φ₁ (0, μ₀) ((1 : ℝ), (0 : ℝ)) = κ₂ := by
      rw [← hslice.deriv, hφ1_ev.deriv_eq, hφ2_0]
    rw [heq_κ₂] at hcomp; exact hcomp
  have hg₂_diff : DifferentiableAt ℝ (fun s ↦ Φ₂ (s, μ s)) 0 := by
    have hΦ₂_diff : DifferentiableAt ℝ Φ₂ (0, μ₀) :=
      (hΦ₂_on.contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self hr_p))).differentiableAt (by simp)
    rw [show ((0 : ℝ), μ₀) = (0, μ 0) from Prod.ext rfl hμ_0.symm] at hΦ₂_diff
    exact hΦ₂_diff.comp (0 : ℝ) (differentiableAt_id.prodMk (hμ_c2_0.differentiableAt (by simp)))
  have hμ''_diff : DifferentiableAt ℝ (deriv μ) 0 := by
    have h1 := hμ_c2_0.fderiv_right (m := 1) (by decide)
    have h2 := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp (0 : ℝ)
      (h1.differentiableAt (by simp))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hU₂_open.mem_nhds h0_U₂] with s hs
    have hd := ((hμ_smooth.contDiffAt (hU₂_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    simp
  have hμ''_pos : 0 < deriv (deriv μ) 0 := by
    have hmul := (hg₂_diff.hasDerivAt).mul hμ''_diff.hasDerivAt
    rw [hμ_0] at hmul
    have hd_sum : HasDerivAt (fun s ↦ Φ₁ (s, μ s) + Φ₂ (s, μ s) * deriv μ s)
        (κ₂ + (deriv (fun s ↦ Φ₂ (s, μ s)) 0 * deriv μ 0 +
          Φ₂ (0, μ₀) * deriv (deriv μ) 0)) 0 :=
      hg₁_deriv.add hmul
    have hcomp_eq : (fun s ↦ Φ₁ (s, μ s) + Φ₂ (s, μ s) * deriv μ s) =ᶠ[𝓝 (0 : ℝ)]
        fun _ ↦ (0 : ℝ) := hcomp_deriv_ev
    have hd0 : κ₂ + (deriv (fun s ↦ Φ₂ (s, μ s)) 0 * deriv μ 0 +
        Φ₂ (0, μ₀) * deriv (deriv μ) 0) = 0 := by
      rw [← hd_sum.deriv, hcomp_eq.deriv_eq]; simp
    rw [hμ'_0, mul_zero, zero_add, hΦ₂_at0] at hd0
    have hmul_eq : cΦ * deriv (deriv μ) 0 = -κ₂ := by linarith
    have : deriv (deriv μ) 0 = -κ₂ / cΦ := by field_simp [hcΦ_ne]; linarith
    rw [this]; exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hκ₂_pos) hcΦ_neg
  have hg₁_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < Φ₁ (s, μ s) := by
    have ht := hg₁_deriv.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ (mem_Ioi.mp hx).ne')
    have hpos := ht (Ioi_mem_nhds hκ₂_pos)
    filter_upwards [hpos, self_mem_nhdsWithin] with s hs (hs_pos : 0 < s)
    rw [Set.mem_preimage, zero_add, mem_Ioi, hμ_0, hΦ₁_at0, sub_zero,
      smul_eq_mul, inv_mul_eq_div, div_pos_iff] at hs
    rcases hs with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · linarith
  have hμ'_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < deriv μ s := by
    have ht := hμ''_diff.hasDerivAt.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ (mem_Ioi.mp hx).ne')
    have hpos := ht (Ioi_mem_nhds hμ''_pos)
    filter_upwards [hpos, self_mem_nhdsWithin] with s hs (hs_pos : 0 < s)
    rw [Set.mem_preimage, zero_add, mem_Ioi, hμ'_0, sub_zero,
      smul_eq_mul, inv_mul_eq_div, div_pos_iff] at hs
    rcases hs with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · linarith
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hg₁_pos hμ'_pos
  obtain ⟨ε₁, hε₁, hε₁_spec⟩ := hg₁_pos
  obtain ⟨ε₂, hε₂, hε₂_spec⟩ := hμ'_pos
  let ε : ℝ := min ε₀ (min ε₁ ε₂)
  have hε : 0 < ε := lt_min hε₀ (lt_min hε₁ hε₂)
  have hs_in_ε₀ : ∀ s ∈ Ioo (-ε) ε, dist s 0 < ε₀ := fun s hs ↦ by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hs.1, min_le_left ε₀ (min ε₁ ε₂)],
      by linarith [hs.2, min_le_left ε₀ (min ε₁ ε₂)]⟩
  have hs_spec : ∀ s ∈ Ioo (-ε) ε,
      (s, μ s) ∈ (Ioo (-η') η' ×ˢ I₀) ∩ U₁ ∧
      dist (s, μ s) (0, μ₀) < r_p ∧
      Φ (s, μ s) = 0 := fun s hs ↦ by
    obtain ⟨hΦs, _, hp_ball⟩ := hε₀_ball (hs_in_ε₀ s hs)
    obtain ⟨-, hp_in, -⟩ := hball_p hp_ball
    exact ⟨hp_in, hp_ball, hΦs⟩
  have hμ_smooth_on : ContDiffOn ℝ (2 : ℕ∞) μ (Ioo (-ε) ε) :=
    hμ_smooth.mono fun s hs ↦ (hε₀_ball (hs_in_ε₀ s hs)).2.1
  have hρ_smooth_on : ContDiffOn ℝ (2 : ℕ∞) (fun s ↦ ρImp (s, μ s)) (Ioo (-ε) ε) :=
    hρ₁_smooth.comp (contDiffOn_id.prodMk hμ_smooth_on) fun s hs ↦ (hs_spec s hs).1.2
  have hμ_gt : ∀ s ∈ Ioo 0 ε, μ₀ < μ s := fun s hs ↦ by
    have hsub_icc : Icc (0 : ℝ) s ⊆ Ioo (-ε) ε :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2, hs.2]⟩
    have hmono : StrictMonoOn μ (Icc (0 : ℝ) s) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 s) (hμ_smooth_on.continuousOn.mono hsub_icc)
        fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht2 : dist t 0 < ε₂ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
            exact (ht.2.trans hs.2).trans_le ((min_le_right _ _).trans (min_le_right _ _))
          exact hε₂_spec ht2 ht.1
    rw [← hμ_0]
    exact hmono ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1
  refine ⟨I₀, δ₁, ε, μ, ρImp, hI₀, hμ₀_I₀, hδ₁, hε, hI₀_sub, hzero_I₀, hI₀_tube, hμ_smooth_on,
    hμ_0, fun s hs ↦ (hs_spec s hs).1.1.2, hμ_gt,
    fun s hs ↦ ⟨hp_rad_bd (s, μ s) (hs_spec s hs).2.1, by
      obtain ⟨-, hp_in, hρ_ball⟩ := hball_p (hs_spec s hs).2.1
      have hρ_lt : ‖ρImp (s, μ s)‖ < 1 := by
        simpa [dist_zero_right] using Metric.mem_ball.mp hρ_ball
      refine ⟨?_, hρ_lt⟩
      calc |s| * Real.exp ‖ρImp (s, μ s)‖ ≤ η' * Real.exp 1 :=
            mul_le_mul (abs_lt.mpr hp_in.1.1).le (Real.exp_lt_exp.mpr hρ_lt).le
              (Real.exp_pos _).le hη'.le
        _ < δ₁ := hη'_bd⟩, hρ_smooth_on,
    fun s hs ↦ ⟨by rw [hp_int_eq (s, μ s) (hs_spec s hs).2.1 0 zero_mem_Icc_two_pi,
      intervalIntegral.integral_same], (hs_spec s hs).2.2⟩,
    fun s hs θ hθ ↦ hp_int_eq (s, μ s) (hs_spec s hs).2.1 θ hθ, fun s hs ↦ ?_⟩
  have hs_ball : (s, μ s) ∈ Metric.ball ((0 : ℝ), μ₀) r_p :=
    (hs_spec s ⟨by linarith [hs.1], hs.2⟩).2.1
  obtain ⟨η_b, hη_b, hη_b_ball⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball (s, μ s) hs_ball
  have hΦ₁_s_pos : 0 < Φ₁ (s, μ s) := by
    have hs1 : dist s 0 < ε₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact hε₁_spec hs1 hs.1
  have hr_deriv : HasDerivAt (fun r ↦ Φ (r, μ s)) (Φ₁ (s, μ s)) s := by
    change HasDerivAt (Φ ∘ fun r : ℝ ↦ (id r, μ s))
      (fderiv ℝ Φ (s, μ s) ((1 : ℝ), (0 : ℝ))) s
    exact (hΦ_has_deriv (s, μ s) hs_ball).comp_hasDerivAt s
      (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s (μ s)))
  have hr_pos_ev : ∀ᶠ r in 𝓝[>] s, 0 < Φ (r, μ s) := by
    have ht := hr_deriv.tendsto_slope.mono_left
      (nhdsWithin_mono s fun _ hx ↦ (mem_Ioi.mp hx).ne')
    have hpos := ht (Ioi_mem_nhds hΦ₁_s_pos)
    filter_upwards [hpos, self_mem_nhdsWithin] with r hr (hr_gt : s < r)
    rw [Set.mem_preimage, slope_def_module, mem_Ioi,
      (hs_spec s ⟨by linarith [hs.1], hs.2⟩).2.2, sub_zero, smul_eq_mul,
      inv_mul_eq_div, div_pos_iff] at hr
    rcases hr with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · linarith [sub_pos.mpr hr_gt]
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hr_pos_ev
  obtain ⟨η_p, hη_p, hη_p_spec⟩ := hr_pos_ev
  let η₁' : ℝ := min (η_b / 2) (η_p / 2)
  have hη₁' : 0 < η₁' := lt_min (half_pos hη_b) (half_pos hη_p)
  have hsub_ball : ∀ r ∈ Icc s (s + η₁'), dist (r, μ s) (0, μ₀) < r_p := fun r hr ↦ by
    refine hη_b_ball (Metric.mem_ball.mpr ?_)
    rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
    exact max_lt ((sub_le_iff_le_add'.mpr hr.2).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hη_b))) hη_b
  have hcont_Φ_slice : ContinuousOn (fun r ↦ Φ (r, μ s)) (Icc s (s + η₁')) :=
    hΦ_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ hsub_ball r hr
  have hcont_Φs : ContinuousAt (fun r ↦ Φ (r, μ s)) s :=
    ContinuousAt.comp (f := fun r : ℝ ↦ (r, μ s))
      (hΦ_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hs_ball)).continuousAt
      (continuousAt_id.prodMk continuousAt_const)
  have hcont_exp : ContinuousAt (fun r ↦ r * Real.exp (Φ (r, μ s))) s :=
    continuousAt_id.mul (Real.continuous_exp.continuousAt.comp hcont_Φs)
  have hat_s : s * Real.exp (Φ (s, μ s)) < s + η₁' := by
    rw [(hs_spec s ⟨by linarith [hs.1], hs.2⟩).2.2, Real.exp_zero, mul_one]; linarith
  obtain ⟨η_e, hη_e, hη_e_spec⟩ := Metric.eventually_nhds_iff.mp
    (hcont_exp.eventually (Iio_mem_nhds hat_s))
  let η₂' : ℝ := min (η₁' / 2) (η_e / 2)
  have hη₂' : 0 < η₂' := lt_min (half_pos hη₁') (half_pos hη_e)
  refine ⟨η₂', η₁', hη₂', min_le_left _ _, fun r hr ↦ ⟨hp_rad_bd (r, μ s) (hsub_ball r hr),
    by rw [hp_int_eq (r, μ s) (hsub_ball r hr) 0 zero_mem_Icc_two_pi,
      intervalIntegral.integral_same],
    fun θ hθ ↦ hp_int_eq (r, μ s) (hsub_ball r hr) θ hθ⟩,
    fun r hr ↦ ?_, fun r hr ↦ ?_, hcont_Φ_slice⟩
  · have hdr : dist r s < η_p := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]
      exact (sub_le_iff_le_add'.mpr hr.2).trans_lt
        ((min_le_right _ _).trans_lt (half_lt_self hη_p))
    exact hη_p_spec hdr hr.1
  · have hdr : dist r s < η_e := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
      exact (sub_le_iff_le_add'.mpr hr.2).trans_lt
        ((min_le_right _ _).trans_lt (half_lt_self hη_e))
    exact (hη_e_spec hdr).le

end Papers.arxiv_2205_14982

end



