module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sundar Ganesh, Fabio Nobile,
   "Gradient-based optimisation of the conditional-value-at-risk using the multi-level Monte
   Carlo method", arXiv:2210.03485, https://arxiv.org/abs/2210.03485, DOI:
   https://doi.org/10.1016/j.jcp.2023.112523. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03485.ProblemFormulation

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Parametric Sensitivities, Lipschitz Regularity, and Surrogate Gradients (`arXiv:2210.03485`)

Joint Fréchet differentiability of the penalized CVaR objective $\mathcal{J}(\theta, z)$, partial
sensitivities $\mathcal{J}_\theta$ and $\mathcal{J}_z$, parametric expectation identities via
$\Phi'$ and $\Psi'$, Lipschitz regularity of $\phi, \psi, \Phi, \Psi$, and $\theta$-consistency vs.
$z$-gradient inconsistency of the surrogate objective $\hat{\mathcal{J}}(\theta, z)$ from Section 2
(`sections/ouu_problem_formulation.tex`, lines 73–102) of Sundar
Ganesh and Fabio Nobile (`arXiv:2210.03485`, *J. Comput. Phys.* 495, 112523, 2023).

* **Joint & partial differentiability (`\label{corollary:j_frech}`, `\label{eq:sens_theta}`,
  `\label{eq:sens_z}`)**: `hasFDerivAt_ouuObjective`, `corollary_j_frech`,
  `hasDerivAt_ouuObjective_theta`, `hasFDerivAt_ouuObjective_z`.
* **Parametric sensitivity identities (`\label{eq:par_theta}`, `\label{eq:par_sens_theta}`,
  `\label{eq:psi_def}`) & $p = 1$ boundary sharpness**: `hasDerivAt_cvarPhi_theta_of_integrable`,
  `hasDerivAt_cvarPhi_theta`, `ouuGradTheta_eq_deriv_cvarPhi`,
  `hasDerivAt_parametricSensitivityPsi_theta`, `ouuGradZ_eq_add_deriv_parametricSensitivityPsi`,
  `not_integrable_psi_at_p_one` (proving $2 \le p < \infty$ is needed for $\Psi$, while
  $\mathcal{J}$ and $\Phi'$ hold for all $1 \le p < \infty$).
* **Lipschitz continuity, surrogate gradients & witness (`ouu_problem_formulation.tex` lines
  97–101)**: `lipschitz_phi_theta`, `lipschitz_psi_theta`, `lipschitz_cvarPhi_theta`,
  `lipschitz_parametricSensitivityPsi_theta`, `hasDerivAt_surrogateObjective_theta`,
  `hasFDerivAt_surrogateObjective_z_const_design`, `surrogateObjective_inconsistent_z_grad_witness`,
  `hasFDerivAt_ouuObjective_linear_uniform_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_03485

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-! ### 1. Joint and partial Fréchet differentiability of `ouuObjective` for all `1 ≤ p < ∞` -/

private lemma integrable_max_sub_zero_aux {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (θ : ℝ) : Integrable (fun ω ↦ max (X ω - θ) 0) P :=
  (hX.sub (integrable_const θ)).sup (integrable_zero Ω ℝ P)
private lemma abs_fst_le_norm_lp2 (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    |w.fst| ≤ ‖w‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)
private lemma norm_snd_le_norm_lp2 (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    ‖w.snd‖ ≤ ‖w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _)
private lemma abs_max_sub_max_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  simpa only [Real.dist_eq, one_mul, NNReal.coe_one, id_eq] using
    (LipschitzWith.id.max_const (0 : ℝ)).dist_le_mul a b

private lemma inner_integral_indicator_eq {P : Measure Ω} {A : Set Ω}
    (hA : NullMeasurableSet A P) {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : Integrable g P)
    (δz : EuclideanSpace ℝ (Fin d)) :
    ⟪∫ ω, A.indicator g ω ∂P, δz⟫_ℝ = ∫ ω, A.indicator (fun ω' ↦ ⟪g ω', δz⟫_ℝ) ω ∂P := by
  rw [real_inner_comm]; change (innerSL ℝ δz) (∫ ω, A.indicator g ω ∂P) = _
  rw [((innerSL ℝ δz).integral_comp_comm (hg.integrableOn.integrable_indicator₀ hA)).symm]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : ω ∈ A <;> simp [hω, real_inner_comm]

private lemma hasFDerivAt_integral_excessLoss {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞}
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    (hQ : IsRegularQoI P p Q Qz) (w₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    HasFDerivAt (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦
        ∫ ω, max (Q w.snd ω - w.fst) 0 ∂P)
      (-(P.real {ω | w₀.fst ≤ Q w₀.snd ω}) • WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin d)) +
        (innerSL ℝ (∫ ω, Set.indicator {ω | w₀.fst ≤ Q w₀.snd ω} (Qz w₀.snd) ω ∂P)).comp
          (WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin d)))) w₀ := by
  let θ₀ := w₀.fst; let z₀ := w₀.snd; let A : Set Ω := {ω | θ₀ ≤ Q z₀ ω}
  let G : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    -(P.real A) • WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin d)) +
      (innerSL ℝ (∫ ω, A.indicator (Qz z₀) ω ∂P)).comp (WithLp.sndL 2 ℝ ℝ _)
  have hA_meas : NullMeasurableSet A P :=
    nullMeasurableSet_le aemeasurable_const (hQ.aemeasurable z₀)
  have hQz_int : Integrable (Qz z₀) P := hQ.integrable_grad z₀
  have h_ind_int : ∀ δw : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)),
      Integrable (A.indicator (fun ω ↦ ⟪Qz z₀ ω, δw.snd⟫_ℝ - δw.fst)) P := fun δw ↦ by
    have h_sub : (fun ω ↦ ⟪Qz z₀ ω, δw.snd⟫_ℝ - δw.fst) =
        fun ω ↦ (innerSL ℝ δw.snd) (Qz z₀ ω) - δw.fst := by ext ω; simp [real_inner_comm]
    rw [h_sub]
    exact (((innerSL ℝ δw.snd).integrable_comp hQz_int).sub
      (integrable_const δw.fst)).integrableOn.integrable_indicator₀ hA_meas
  have hG_eq : ∀ δw : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)),
      G δw = ∫ ω, A.indicator (fun ω ↦ ⟪Qz z₀ ω, δw.snd⟫_ℝ - δw.fst) ω ∂P := fun δw ↦ by
    have h_inner := inner_integral_indicator_eq hA_meas hQz_int δw.snd
    have h_fst : -(P.real A) * δw.fst = ∫ ω, A.indicator (fun _ ↦ -δw.fst) ω ∂P := by
      rw [integral_indicator₀ hA_meas, setIntegral_const, smul_eq_mul]; ring
    have h_split : (fun ω ↦ A.indicator (fun ω ↦ ⟪Qz z₀ ω, δw.snd⟫_ℝ - δw.fst) ω) =
        fun ω ↦ A.indicator (fun ω ↦ ⟪Qz z₀ ω, δw.snd⟫_ℝ) ω + A.indicator (fun _ ↦ -δw.fst) ω := by
      ext ω; by_cases hω : ω ∈ A <;> simp [hω, sub_eq_add_neg]
    have h_int1 : Integrable (A.indicator (fun ω ↦ ⟪Qz z₀ ω, δw.snd⟫_ℝ)) P := by
      have h_eq : (fun ω ↦ ⟪Qz z₀ ω, δw.snd⟫_ℝ) = fun ω ↦ (innerSL ℝ δw.snd) (Qz z₀ ω) := by
        ext ω; simp [real_inner_comm]
      rw [h_eq]
      exact ((innerSL ℝ δw.snd).integrable_comp hQz_int).integrableOn.integrable_indicator₀ hA_meas
    simp only [G, add_apply, smul_apply, ContinuousLinearMap.comp_apply, WithLp.fstL_apply,
      WithLp.sndL_apply, innerSL_apply_apply, smul_eq_mul]
    rw [h_inner, h_fst, h_split,
      integral_add h_int1 ((integrable_const (-δw.fst)).integrableOn.integrable_indicator₀ hA_meas)]
    ring
  let F : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → Ω → ℝ := fun δw ω ↦
    ‖δw‖⁻¹ * (max (Q (z₀ + δw.snd) ω - (θ₀ + δw.fst)) 0 - max (Q z₀ ω - θ₀) 0 -
      A.indicator (fun ω ↦ ⟪Qz z₀ ω, δw.snd⟫_ℝ - δw.fst) ω)
  obtain ⟨K, hK_pos, hK_int, r, hr_pos, hr_lip⟩ := hQ.local_lipschitz z₀
  have hF_meas : ∀ᶠ δw in 𝓝[≠] (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))),
      AEStronglyMeasurable (F δw) P := Eventually.of_forall fun δw ↦ by
    have hm1 := Continuous.comp_aestronglyMeasurable
      (by fun_prop : Continuous fun x : ℝ ↦ max (x - (θ₀ + δw.fst)) 0)
      (hQ.memLp (z₀ + δw.snd)).aestronglyMeasurable
    have hm2 := Continuous.comp_aestronglyMeasurable
      (by fun_prop : Continuous fun x : ℝ ↦ max (x - θ₀) 0) (hQ.memLp z₀).aestronglyMeasurable
    exact ((hm1.sub hm2).sub (h_ind_int δw).aestronglyMeasurable).const_mul ‖δw‖⁻¹
  have h_bound : ∀ᶠ δw in 𝓝[≠] (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))),
      ∀ᵐ ω ∂P, ‖F δw ω‖ ≤ K ω + ‖Qz z₀ ω‖ + 2 := by
    have h_nhds : {δw : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) | ‖δw‖ < r} ∈ 𝓝 0 := by
      simpa only [Metric.ball, dist_zero_right] using
        Metric.ball_mem_nhds (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) hr_pos
    filter_upwards [nhdsWithin_le_nhds h_nhds, self_mem_nhdsWithin] with δw hδw_r hδw_ne
    have h_norm_pos : 0 < ‖δw‖ := norm_pos_iff.mpr hδw_ne
    filter_upwards [hr_lip δw.snd ((norm_snd_le_norm_lp2 δw).trans_lt hδw_r)] with ω hω_lip
    have h1 : |max (Q (z₀ + δw.snd) ω - (θ₀ + δw.fst)) 0 - max (Q z₀ ω - θ₀) 0| ≤
        K ω * ‖δw.snd‖ + |δw.fst| := by
      refine (abs_max_sub_max_le _ _).trans ?_
      rw [show (Q (z₀ + δw.snd) ω - (θ₀ + δw.fst)) - (Q z₀ ω - θ₀) =
        (Q (z₀ + δw.snd) ω - Q z₀ ω) - δw.fst by ring]
      exact (abs_sub _ _).trans (by gcongr)
    have h2 : |A.indicator (fun ω ↦ ⟪Qz z₀ ω, δw.snd⟫_ℝ - δw.fst) ω| ≤
        ‖Qz z₀ ω‖ * ‖δw.snd‖ + |δw.fst| := by
      by_cases hωA : ω ∈ A
      · rw [Set.indicator_of_mem hωA]
        exact (abs_sub _ _).trans (by gcongr; exact abs_real_inner_le_norm _ _)
      · rw [Set.indicator_of_notMem hωA, abs_zero]; positivity
    have h3 : ‖F δw ω‖ ≤ ‖δw‖⁻¹ * ((K ω + ‖Qz z₀ ω‖ + 2) * ‖δw‖) := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      refine mul_le_mul_of_nonneg_left (((abs_sub _ _).trans (add_le_add h1 h2)).trans ?_)
        (inv_nonneg.mpr (norm_nonneg _))
      nlinarith [(hK_pos ω).le, norm_nonneg (Qz z₀ ω), abs_fst_le_norm_lp2 δw,
        norm_snd_le_norm_lp2 δw]
    exact h3.trans_eq (by rw [mul_comm, mul_inv_cancel_right₀ h_norm_pos.ne'])
  have hQ_ne_ae : ∀ᵐ ω ∂P, Q z₀ ω ≠ θ₀ :=
    ae_iff.mpr (by simpa [ne_eq] using
      (isAtomFreeRV_iff_measure_eq_zero (hQ.aemeasurable z₀)).mp (hQ.isAtomFreeRV z₀) θ₀)
  have hsnd_tend : Tendsto (fun δw : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ δw.snd)
      (𝓝 0) (𝓝 0) :=
    (WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).continuous.tendsto' 0 0 (map_zero _)
  have hfst_tend : Tendsto (fun δw : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ δw.fst)
      (𝓝 0) (𝓝 0) :=
    (WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).continuous.tendsto' 0 0 (map_zero _)
  have h_lim : ∀ᵐ ω ∂P, Tendsto (fun δw ↦ F δw ω) (𝓝[≠] 0) (𝓝 0) := by
    filter_upwards [hQ.ae_hasFDerivAt, hQ_ne_ae] with ω hω_diff hω_ne
    have hdiff := hω_diff z₀
    have hadd : Tendsto (fun δz : EuclideanSpace ℝ (Fin d) ↦ z₀ + δz) (𝓝 0) (𝓝 z₀) :=
      (continuous_const.add continuous_id').tendsto' 0 z₀ (add_zero z₀)
    have hcont : Tendsto (fun δw : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦
        Q (z₀ + δw.snd) ω - (θ₀ + δw.fst)) (𝓝 0) (𝓝 (Q z₀ ω - θ₀)) :=
      (hdiff.continuousAt.tendsto.comp hadd |>.comp hsnd_tend).sub
        (by simpa using (tendsto_const_nhds (x := θ₀)).add hfst_tend)
    rcases lt_or_gt_of_ne hω_ne with hlt | hgt
    · have hnotA : ω ∉ A := by simp [A, hlt]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hcont.eventually (gt_mem_nhds (sub_neg.mpr hlt)))]
        with δw hδw_neg
      simp [F, max_eq_right hδw_neg.le, max_eq_right (sub_neg.mpr hlt).le, hnotA]
    · have hA : ω ∈ A := by simp [A, hgt.le]
      have h_iso := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hdiff).bound
      rw [Metric.tendsto_nhds]; intro ε hε
      have h_iso_ev : ∀ᶠ δz in 𝓝 (0 : EuclideanSpace ℝ (Fin d)),
          |Q (z₀ + δz) ω - Q z₀ ω - ⟪Qz z₀ ω, δz⟫_ℝ| ≤ (ε / 2) * ‖δz‖ := by
        simpa [Real.norm_eq_abs, innerSL_apply_apply, real_inner_comm] using h_iso (half_pos hε)
      filter_upwards [nhdsWithin_le_nhds (hcont.eventually (lt_mem_nhds (sub_pos.mpr hgt))),
        nhdsWithin_le_nhds (hsnd_tend.eventually h_iso_ev), self_mem_nhdsWithin]
        with δw hpos hlin hne
      have h_num_eq : max (Q (z₀ + δw.snd) ω - (θ₀ + δw.fst)) 0 - max (Q z₀ ω - θ₀) 0 -
          A.indicator (fun ω ↦ ⟪Qz z₀ ω, δw.snd⟫_ℝ - δw.fst) ω =
          Q (z₀ + δw.snd) ω - Q z₀ ω - ⟪Qz z₀ ω, δw.snd⟫_ℝ := by
        rw [max_eq_left hpos.le, max_eq_left (sub_nonneg.mpr hgt.le), Set.indicator_of_mem hA]; ring
      have h_norm_pos : 0 < ‖δw‖ := norm_pos_iff.mpr hne
      rw [Real.dist_eq, sub_zero]
      simp only [F, h_num_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      calc ‖δw‖⁻¹ * |Q (z₀ + δw.snd) ω - Q z₀ ω - ⟪Qz z₀ ω, δw.snd⟫_ℝ|
          ≤ ‖δw‖⁻¹ * ((ε / 2) * ‖δw‖) := mul_le_mul_of_nonneg_left
            (hlin.trans (mul_le_mul_of_nonneg_left (norm_snd_le_norm_lp2 δw) (half_pos hε).le))
            (inv_nonneg.mpr (norm_nonneg _))
        _ = ε / 2 := by rw [mul_comm (ε / 2), ← mul_assoc, inv_mul_cancel₀ h_norm_pos.ne', one_mul]
        _ < ε := half_lt_self hε
  have htend := tendsto_integral_filter_of_dominated_convergence (fun ω ↦ K ω + ‖Qz z₀ ω‖ + 2)
    hF_meas h_bound ((hK_int.add hQz_int.norm).add (integrable_const 2)) h_lim
  rw [integral_zero] at htend
  have hint_eq : ∀ δw : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)),
      ‖∫ ω, F δw ω ∂P‖ = ‖δw‖⁻¹ * ‖(∫ ω, max (Q (z₀ + δw.snd) ω - (θ₀ + δw.fst)) 0 ∂P) -
        (∫ ω, max (Q z₀ ω - θ₀) 0 ∂P) - G δw‖ := fun δw ↦ by
    have hi1 := integrable_max_sub_zero_aux (hQ.integrable (z₀ + δw.snd)) (θ₀ + δw.fst)
    have hi2 := integrable_max_sub_zero_aux (hQ.integrable z₀) θ₀
    have hi12 : Integrable
        (fun ω ↦ max (Q (z₀ + δw.snd) ω - (θ₀ + δw.fst)) 0 - max (Q z₀ ω - θ₀) 0) P := hi1.sub hi2
    have hint_F : ∫ ω, F δw ω ∂P =
        ‖δw‖⁻¹ * ((∫ ω, max (Q (z₀ + δw.snd) ω - (θ₀ + δw.fst)) 0 ∂P) -
          (∫ ω, max (Q z₀ ω - θ₀) 0 ∂P) - G δw) := by
      dsimp only [F]; rw [integral_const_mul]; congr 1
      rw [integral_sub hi12 (h_ind_int δw), integral_sub hi1 hi2, hG_eq]
    rw [hint_F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      Real.norm_eq_abs]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  have ht := htend.norm; rw [norm_zero] at ht
  filter_upwards [eventually_nhdsWithin_iff.mp ((ht.congr hint_eq).eventually (gt_mem_nhds hc))]
    with δw hδw
  by_cases h0 : δw = 0
  · subst h0; simp
  · have hnpos : 0 < ‖δw‖ := norm_pos_iff.mpr h0
    have hmul := mul_le_mul_of_nonneg_left (hδw h0).le hnpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hnpos.ne', one_mul] at hmul
    exact hmul.trans_eq (mul_comm _ _)

/-- Joint Fréchet differentiability of `ouuObjective` on `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`
for all `1 ≤ p < ∞` under `IsRegularQoI P p Q Qz`. -/
theorem hasFDerivAt_ouuObjective {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞}
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    (hQ : IsRegularQoI P p Q Qz) (τ κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    HasFDerivAt (ouuObjective P τ κ zRef Q) (innerSL ℝ (ouuGrad P τ κ zRef Q Qz w)) w := by
  have hsum := ((WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt.add
    ((hasFDerivAt_integral_excessLoss hQ w).const_mul (1 - τ)⁻¹)).add
    (((WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt.sub_const zRef).norm_sq.const_mul
      κ)
  refine (hsum.congr_fderiv (ContinuousLinearMap.ext fun δw ↦ ?_)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp [ouuObjective_apply, cvarPhi_apply])
  simp only [ouuGrad_apply, ouuGradTheta_apply, ouuGradZ_apply, innerSL_apply_apply,
    WithLp.prod_inner_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    WithLp.fstL_apply, WithLp.sndL_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
    inner_add_left, inner_smul_left]
  rw [show δw.ofLp.1 = δw.fst from rfl, show δw.ofLp.2 = δw.snd from rfl]
  simp only [real_inner_comm]; ring

/-- Joint Fréchet differentiability of `ouuObjective` at `(θ, z)` with explicit directional
expectation formula. -/
theorem corollary_j_frech {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞}
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    (hQ : IsRegularQoI P p Q Qz) (τ κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    (θ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (ouuObjective P τ κ zRef Q) (WithLp.toLp 2 (θ, z)) ∧
      ∀ δw : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)),
        fderiv ℝ (ouuObjective P τ κ zRef Q) (WithLp.toLp 2 (θ, z)) δw =
          (1 - (1 - τ)⁻¹ * P.real {ω | θ ≤ Q z ω}) * δw.fst +
            (1 - τ)⁻¹ * (∫ ω, Set.indicator {ω | θ ≤ Q z ω}
              (fun ω' ↦ ⟪Qz z ω', δw.snd⟫_ℝ) ω ∂P) +
            2 * κ * ⟪z - zRef, δw.snd⟫_ℝ := by
  have hf := hasFDerivAt_ouuObjective hQ τ κ zRef (WithLp.toLp 2 (θ, z))
  refine ⟨hf.differentiableAt, fun δw ↦ ?_⟩
  rw [hf.fderiv]
  have h_inner := inner_integral_indicator_eq
    (nullMeasurableSet_le (aemeasurable_const (b := θ)) (hQ.aemeasurable z))
    (hQ.integrable_grad z) δw.snd
  simp only [innerSL_apply_apply, ouuGrad_apply, WithLp.prod_inner_apply, WithLp.toLp_fst,
    WithLp.toLp_snd, ouuGradTheta_apply, ouuGradZ_apply, RCLike.inner_apply, conj_trivial,
    inner_add_left, inner_smul_left]
  rw [show δw.ofLp.1 = δw.fst from rfl, show δw.ofLp.2 = δw.snd from rfl, h_inner]; ring

/-- Partial derivative of `ouuObjective` with respect to the threshold `θ`. -/
theorem hasDerivAt_ouuObjective_theta {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞}
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    (hQ : IsRegularQoI P p Q Qz) (τ κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    (θ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun θ' ↦ ouuObjective P τ κ zRef Q (WithLp.toLp 2 (θ', z)))
      (ouuGradTheta P τ Q θ z) θ := by
  let e₁ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) := WithLp.toLp 2 (1, 0)
  let γ : ℝ → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) := fun θ' ↦ θ' • e₁ + WithLp.toLp 2 (0, z)
  have hγ_eq : ∀ θ', γ θ' = WithLp.toLp 2 (θ', z) := fun θ' ↦ by
    apply (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin d))).injective; ext <;> simp [γ, e₁]
  have hγ : HasDerivAt γ e₁ θ := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id θ).smul_const e₁).add_const _
  have hcomp := (hasFDerivAt_ouuObjective hQ τ κ zRef (γ θ)).comp_hasDerivAt θ hγ
  have hd_eq : ((innerSL ℝ (ouuGrad P τ κ zRef Q Qz (γ θ))) e₁) = ouuGradTheta P τ Q θ z := by
    rw [hγ_eq θ]; simp [e₁, ouuGrad_apply, WithLp.prod_inner_apply]
  rw [hd_eq] at hcomp
  exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun θ' ↦ by simp [hγ_eq θ'])

/-- Partial Fréchet derivative of `ouuObjective` with respect to the design vector `z`. -/
theorem hasFDerivAt_ouuObjective_z {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞}
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    (hQ : IsRegularQoI P p Q Qz) (τ κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    (θ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z' ↦ ouuObjective P τ κ zRef Q (WithLp.toLp 2 (θ, z')))
      (innerSL ℝ (ouuGradZ P τ κ zRef Q Qz θ z)) z := by
  let inrL : EuclideanSpace ℝ (Fin d) →L[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
    LinearMap.mkContinuous
      { toFun := fun δz ↦ WithLp.toLp 2 (0, δz)
        map_add' := fun x y ↦ by
          apply (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin d))).injective; ext <;> simp
        map_smul' := fun c x ↦ by
          apply (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin d))).injective; ext <;> simp }
      1 (fun _ ↦ by simp)
  let γ : EuclideanSpace ℝ (Fin d) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
    fun z' ↦ WithLp.toLp 2 (θ, 0) + inrL z'
  have hγ_eq : ∀ z', γ z' = WithLp.toLp 2 (θ, z') := fun z' ↦ by
    apply (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin d))).injective; ext <;> simp [γ, inrL]
  have hcomp := (hasFDerivAt_ouuObjective hQ τ κ zRef (γ z)).comp z
    (inrL.hasFDerivAt.const_add (WithLp.toLp 2 (θ, 0)))
  have hd_eq : (innerSL ℝ (ouuGrad P τ κ zRef Q Qz (γ z))).comp inrL =
      innerSL ℝ (ouuGradZ P τ κ zRef Q Qz θ z) := by
    ext δz; rw [hγ_eq z]
    simp [inrL, ouuGrad_apply, WithLp.prod_inner_apply, inner_add_left, inner_smul_left,
      inner_sub_left]
  rw [hd_eq] at hcomp
  exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z' ↦ by simp [hγ_eq z'])

/-! ### 2. Parametric sensitivity expectation identities (`Φ'`, `Ψ'`) and $p = 1$ sharpness -/

private lemma ae_hasDerivAt_max_sub {P : Measure Ω} {Y : Ω → ℝ}
    (hY_meas : AEMeasurable Y P) (hY_atom : IsAtomFreeRV P Y) (θ : ℝ) :
    ∀ᵐ ω ∂P, HasDerivAt (fun θ' ↦ max (Y ω - θ') 0)
      (Set.indicator {ω | θ ≤ Y ω} (fun _ ↦ (-1 : ℝ)) ω) θ := by
  have hne : ∀ᵐ ω ∂P, Y ω ≠ θ :=
    ae_iff.mpr (by simpa [ne_eq] using (isAtomFreeRV_iff_measure_eq_zero hY_meas).mp hY_atom θ)
  filter_upwards [hne] with ω hω
  rcases lt_or_gt_of_ne hω with hlt | hgt
  · rw [Set.indicator_of_notMem (by simp [hlt] : ω ∉ {ω | θ ≤ Y ω})]
    refine (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hlt] with θ' hθ'; exact max_eq_right (sub_nonpos.mpr hθ'.le)
  · rw [Set.indicator_of_mem (by simp [hgt.le] : ω ∈ {ω | θ ≤ Y ω})]
    refine ((hasDerivAt_id θ).const_sub (Y ω)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hgt] with θ' hθ'; exact max_eq_left (sub_nonneg.mpr hθ'.le)

/-- Derivative of `θ ↦ cvarPhi P τ Q θ z` for an integrable, atom-free `Q z`. -/
theorem hasDerivAt_cvarPhi_theta_of_integrable {P : Measure Ω} [IsProbabilityMeasure P] (τ : ℝ)
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hQ_int : Integrable (Q z) P) (hQ_atom : IsAtomFreeRV P (Q z)) (θ : ℝ) :
    HasDerivAt (fun θ' ↦ cvarPhi P τ Q θ' z) (ouuGradTheta P τ Q θ z) θ := by
  have hF_meas : ∀ᶠ θ' in 𝓝 θ, AEStronglyMeasurable (fun ω ↦ max (Q z ω - θ') 0) P :=
    Eventually.of_forall fun θ' ↦ Continuous.comp_aestronglyMeasurable
      (by fun_prop : Continuous fun x : ℝ ↦ max (x - θ') 0) hQ_int.aestronglyMeasurable
  have hA_meas : NullMeasurableSet {ω | θ ≤ Q z ω} P :=
    nullMeasurableSet_le aemeasurable_const hQ_int.aemeasurable
  have h_lip : ∀ᵐ ω ∂P, LipschitzOnWith (Real.nnabs 1) (fun θ' ↦ max (Q z ω - θ') 0) Set.univ := by
    refine ae_of_all _ fun ω ↦ lipschitzOnWith_iff_norm_sub_le.mpr fun θ₁ _ θ₂ _ ↦ ?_
    simpa [Real.norm_eq_abs, abs_sub_comm] using abs_max_sub_max_le (Q z ω - θ₁) (Q z ω - θ₂)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_lip Filter.univ_mem hF_meas
    (integrable_max_sub_zero_aux hQ_int θ) (aestronglyMeasurable_const.indicator₀ hA_meas) h_lip
    (integrable_const (1 : ℝ)) (ae_hasDerivAt_max_sub hQ_int.aemeasurable hQ_atom θ)).2
  have h_int_eq : ∫ ω, Set.indicator {ω | θ ≤ Q z ω} (fun _ : Ω ↦ (-1 : ℝ)) ω ∂P =
      - P.real {ω | θ ≤ Q z ω} := by
    rw [integral_indicator₀ hA_meas, setIntegral_const, smul_eq_mul]; ring
  rw [h_int_eq] at hd
  have hfull := (hasDerivAt_id θ).add (hd.const_mul (1 - τ)⁻¹)
  rw [show 1 + (1 - τ)⁻¹ * (-P.real {ω | θ ≤ Q z ω}) = ouuGradTheta P τ Q θ z by
    rw [ouuGradTheta_apply]; ring] at hfull
  exact hfull.congr_of_eventuallyEq (Eventually.of_forall fun θ' ↦ by simp [cvarPhi_apply])

/-- Derivative identity `∂_θ Φ(θ; z) = J_θ(θ, z)` for all `1 ≤ p < ∞` under `IsRegularQoI`. -/
theorem hasDerivAt_cvarPhi_theta {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞}
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    (hQ : IsRegularQoI P p Q Qz) (τ θ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun θ' ↦ cvarPhi P τ Q θ' z) (ouuGradTheta P τ Q θ z) θ :=
  hasDerivAt_cvarPhi_theta_of_integrable τ (hQ.integrable z) (hQ.isAtomFreeRV z) θ

/-- Threshold gradient identity `J_θ(θ, z) = Φ'(θ; z)`. -/
theorem ouuGradTheta_eq_deriv_cvarPhi {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞}
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    (hQ : IsRegularQoI P p Q Qz) (τ θ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ouuGradTheta P τ Q θ z = deriv (fun θ' ↦ cvarPhi P τ Q θ' z) θ :=
  (hasDerivAt_cvarPhi_theta hQ τ θ z).deriv.symm

private lemma integrable_max_sub_smul_grad {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞}
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    (hQ : IsRegularQoI P p Q Qz) (hp2 : 2 ≤ p) (θ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ max (Q z ω - θ) 0 • Qz z ω) P := by
  have hsub : MemLp (fun ω ↦ Q z ω - θ) p P := (hQ.memLp z).sub (memLp_const θ)
  have hmax_p : MemLp (fun ω ↦ max (Q z ω - θ) 0) p P := by
    refine hsub.mono (Continuous.comp_aestronglyMeasurable
      (by fun_prop : Continuous fun x : ℝ ↦ max x 0) hsub.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases h : 0 ≤ Q z ω - θ
    · rw [max_eq_left h]
    · rw [max_eq_right (not_le.mp h).le, abs_zero]; exact abs_nonneg _
  exact memLp_one_iff_integrable.mp
    ((hmax_p.mono_exponent hp2).smul ((hQ.memLp_grad z).mono_exponent hp2))

/-- Derivative of `θ ↦ parametricSensitivityPsi P τ Q Qz θ z` for `2 ≤ p < ∞` under
`IsRegularQoI`. -/
theorem hasDerivAt_parametricSensitivityPsi_theta {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ≥0∞} {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    (hQ : IsRegularQoI P p Q Qz) (hp2 : 2 ≤ p) (τ θ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun θ' ↦ parametricSensitivityPsi P τ Q Qz θ' z)
      ((1 - τ)⁻¹ • ∫ ω, Set.indicator {ω | θ ≤ Q z ω} (Qz z) ω ∂P) θ := by
  have hF_meas : ∀ᶠ θ' in 𝓝 θ, AEStronglyMeasurable (fun ω ↦ max (Q z ω - θ') 0 • Qz z ω) P :=
    Eventually.of_forall fun θ' ↦ (Continuous.comp_aestronglyMeasurable
      (by fun_prop : Continuous fun x : ℝ ↦ max (x - θ') 0)
      (hQ.memLp z).aestronglyMeasurable).smul (hQ.memLp_grad z).aestronglyMeasurable
  have hA_meas : NullMeasurableSet {ω | θ ≤ Q z ω} P :=
    nullMeasurableSet_le aemeasurable_const (hQ.aemeasurable z)
  have hF'_meas : AEStronglyMeasurable (fun ω ↦ - Set.indicator {ω | θ ≤ Q z ω} (Qz z) ω) P :=
    ((hQ.memLp_grad z).aestronglyMeasurable.indicator₀ hA_meas).neg
  have h_lip : ∀ᵐ ω ∂P, LipschitzOnWith (Real.nnabs ‖Qz z ω‖)
      (fun θ' ↦ max (Q z ω - θ') 0 • Qz z ω) Set.univ := by
    refine ae_of_all _ fun ω ↦ lipschitzOnWith_iff_norm_sub_le.mpr fun θ₁ _ θ₂ _ ↦ ?_
    simp only [← sub_smul, norm_smul, Real.norm_eq_abs, Real.coe_nnabs, abs_norm]
    exact (mul_le_mul_of_nonneg_right
      (by simpa [abs_sub_comm] using abs_max_sub_max_le (Q z ω - θ₁) (Q z ω - θ₂))
      (norm_nonneg (Qz z ω))).trans_eq (mul_comm _ _)
  have h_diff : ∀ᵐ ω ∂P, HasDerivAt (fun θ' ↦ max (Q z ω - θ') 0 • Qz z ω)
      (- Set.indicator {ω | θ ≤ Q z ω} (Qz z) ω) θ := by
    filter_upwards [ae_hasDerivAt_max_sub (hQ.aemeasurable z) (hQ.isAtomFreeRV z) θ] with ω hω
    by_cases hmem : ω ∈ {ω | θ ≤ Q z ω} <;> simpa [hmem] using hω.smul_const (Qz z ω)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_lip Filter.univ_mem hF_meas
    (integrable_max_sub_smul_grad hQ hp2 θ z) hF'_meas h_lip
    (hQ.integrable_grad z).norm h_diff).2
  rw [integral_neg] at hd
  have hd_smul := (hd.const_smul (1 - τ)⁻¹).neg
  rw [smul_neg, neg_neg] at hd_smul
  exact hd_smul.congr_of_eventuallyEq
    (Eventually.of_forall fun θ' ↦ by simp [parametricSensitivityPsi_apply])

/-- Design gradient identity `J_z(θ, z) = Ψ'(θ; z) + 2 κ (z - zRef)` for `2 ≤ p < ∞`. -/
theorem ouuGradZ_eq_add_deriv_parametricSensitivityPsi {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ≥0∞} {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    (hQ : IsRegularQoI P p Q Qz) (hp2 : 2 ≤ p) (τ κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    (θ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ouuGradZ P τ κ zRef Q Qz θ z =
      deriv (fun θ' ↦ parametricSensitivityPsi P τ Q Qz θ' z) θ + (2 * κ) • (z - zRef) := by
  rw [(hasDerivAt_parametricSensitivityPsi_theta hQ hp2 τ θ z).deriv, ouuGradZ_apply]

/-- Endpoint $p = 1$ sharpness counterexample: `IsRegularQoI P 1 Q Qz` holds on `[0, 1]` while
`ω ↦ max (Q 0 ω - 0) 0 • Qz 0 ω` is not `P`-integrable. -/
theorem not_integrable_psi_at_p_one :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let Q : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
      fun z ω ↦ (2 + Real.sin (z 0)) * (if 0 < ω then ω ^ (-(2 / 3 : ℝ)) else 0)
    let Qz : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun z ω ↦ Real.cos (z 0) • (if 0 < ω then ω ^ (-(2 / 3 : ℝ)) else 0) •
        WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    IsRegularQoI P 1 Q Qz ∧ ¬ Integrable (fun ω ↦ max (Q 0 ω - 0) 0 • Qz 0 ω) P := by
  intro P Q Qz
  have h_rpow_int : Integrable (fun ω : ℝ ↦ if 0 < ω then ω ^ (-(2 / 3 : ℝ)) else 0) P := by
    have h_ioo : Integrable (fun ω : ℝ ↦ ω ^ (-(2 / 3 : ℝ))) (volume.restrict (Set.Ioo 0 1)) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
    have h_icc : Integrable (fun ω : ℝ ↦ ω ^ (-(2 / 3 : ℝ))) P := by
      simpa only [P, Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))] using h_ioo
    refine h_icc.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
    rcases hω.1.eq_or_lt with rfl | hpos
    · simp [Real.zero_rpow (by norm_num : -(2 / 3 : ℝ) ≠ 0)]
    · simp [hpos]
  have hQ_mem : ∀ z, MemLp (Q z) 1 P := fun z ↦
    memLp_one_iff_integrable.mpr (h_rpow_int.const_mul (2 + Real.sin (z 0)))
  have hQz_mem : ∀ z, MemLp (Qz z) 1 P := fun z ↦
    memLp_one_iff_integrable.mpr
      ((h_rpow_int.smul_const (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))).smul (Real.cos (z 0)))
  have h_atom : ∀ z, IsAtomFreeRV P (Q z) := fun z ↦ by
    rw [isAtomFreeRV_iff_measure_eq_zero (hQ_mem z).aestronglyMeasurable.aemeasurable]; intro c
    have h_pos_coeff : 0 < 2 + Real.sin (z 0) := by linarith [Real.neg_one_le_sin (z 0)]
    have hsub : {ω | Q z ω = c} ∩ Set.Icc 0 1 ⊆
        {0} ∪ ({ω ∈ Set.Ioo 0 1 | Q z ω = c} ∪ {1}) := fun ω ⟨hω, h01⟩ ↦ by
      rcases h01.1.eq_or_lt with rfl | h0
      · exact Or.inl rfl
      · rcases h01.2.eq_or_lt with rfl | h1
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl ⟨⟨h0, h1⟩, hω⟩)
    have hsubsingleton : ({ω ∈ Set.Ioo 0 1 | Q z ω = c}).Subsingleton := by
      intro x ⟨hx01, hxq⟩ y ⟨hy01, hyq⟩; by_contra hne
      have hanti : ∀ u v : ℝ, 0 < u → u < v → v ^ (-(2 / 3 : ℝ)) < u ^ (-(2 / 3 : ℝ)) :=
        fun u v hu huv ↦ by
          rw [Real.rpow_neg hu.le, Real.rpow_neg (hu.trans huv).le]
          exact inv_strictAnti₀ (Real.rpow_pos_of_pos hu _)
            (Real.rpow_lt_rpow hu.le huv (by norm_num))
      have hqx : Q z x = (2 + Real.sin (z 0)) * x ^ (-(2 / 3 : ℝ)) := by simp [Q, hx01.1]
      have hqy : Q z y = (2 + Real.sin (z 0)) * y ^ (-(2 / 3 : ℝ)) := by simp [Q, hy01.1]
      rcases lt_or_gt_of_ne hne with hxy | hyx
      · nlinarith [hanti x y hx01.1 hxy]
      · nlinarith [hanti y x hy01.1 hyx]
    have hcnt : ({0} ∪ ({ω ∈ Set.Ioo 0 1 | Q z ω = c} ∪ ({1} : Set ℝ))).Countable :=
      (Set.countable_singleton 0).union (hsubsingleton.countable.union (Set.countable_singleton 1))
    rw [Measure.restrict_apply₀' measurableSet_Icc.nullMeasurableSet]
    exact measure_mono_null hsub (hcnt.measure_zero volume)
  have h_lip : ∀ z, ∃ K : ℝ → ℝ, (∀ ω, 0 < K ω) ∧ Integrable K P ∧
      ∃ r > 0, ∀ Δz : EuclideanSpace ℝ (Fin 1), ‖Δz‖ < r →
        ∀ᵐ ω ∂P, |Q (z + Δz) ω - Q z ω| ≤ K ω * ‖Δz‖ := fun z ↦ by
    let K : ℝ → ℝ := fun ω ↦ (if 0 < ω then ω ^ (-(2 / 3 : ℝ)) else 0) + 1
    refine ⟨K, fun ω ↦ ?_, h_rpow_int.add (integrable_const 1), 1, zero_lt_one,
      fun Δz _ ↦ ae_of_all _ fun ω ↦ ?_⟩
    · dsimp only [K]; split_ifs with hω
      · linarith [Real.rpow_pos_of_pos hω (-(2 / 3 : ℝ))]
      · norm_num
    · have h1 : |Real.sin ((z + Δz) 0) - Real.sin (z 0)| ≤ |Δz 0| := by
        simpa [PiLp.add_apply] using Real.abs_sin_sub_sin_le ((z + Δz) 0) (z 0)
      have h_sin : |Real.sin ((z + Δz) 0) - Real.sin (z 0)| ≤ ‖Δz‖ :=
        h1.trans (by simpa using PiLp.norm_apply_le Δz 0)
      have h_nn : 0 ≤ (if 0 < ω then ω ^ (-(2 / 3 : ℝ)) else 0) := by
        split_ifs with hω; exacts [(Real.rpow_pos_of_pos hω _).le, le_rfl]
      calc |Q (z + Δz) ω - Q z ω|
          = |Real.sin ((z + Δz) 0) - Real.sin (z 0)| *
              (if 0 < ω then ω ^ (-(2 / 3 : ℝ)) else 0) := by
            simp only [Q, ← sub_mul, abs_mul, add_sub_add_left_eq_sub, abs_of_nonneg h_nn]
        _ ≤ ‖Δz‖ * (if 0 < ω then ω ^ (-(2 / 3 : ℝ)) else 0) :=
            mul_le_mul_of_nonneg_right h_sin h_nn
        _ ≤ K ω * ‖Δz‖ := by dsimp only [K]; nlinarith [norm_nonneg Δz]
  have h_diff : ∀ᵐ ω ∂P, ∀ z, HasFDerivAt (fun z' ↦ Q z' ω) (innerSL ℝ (Qz z ω)) z := by
    refine ae_of_all _ fun ω z ↦ ?_
    let c₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
    have hsin : HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (z' 0))
        (Real.cos (z 0) • c₀) z := by
      have h1 := (Real.hasDerivAt_sin (z 0)).hasFDerivAt.comp z c₀.hasFDerivAt
      rwa [show (ContinuousLinearMap.toSpanSingleton ℝ (Real.cos (z 0))).comp c₀ =
        Real.cos (z 0) • c₀ by ext δz; simp [c₀, mul_comm]] at h1
    refine ((hsin.const_add 2).mul_const
      (if 0 < ω then ω ^ (-(2 / 3 : ℝ)) else 0)).congr_fderiv ?_
    ext δz; by_cases hω : 0 < ω <;> simp [hω, c₀, Qz, innerSL_apply_apply, PiLp.inner_apply]; ring
  refine ⟨isRegularQoI_iff.mpr ⟨⟨le_rfl, ENNReal.one_ne_top⟩, fun z ↦ ⟨hQ_mem z, h_atom z⟩,
    h_lip, h_diff, hQz_mem⟩, fun hint ↦ ?_⟩
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hint_ioo : Integrable (fun ω ↦ proj (max (Q 0 ω - 0) 0 • Qz 0 ω))
      (volume.restrict (Set.Ioo 0 1)) := by
    simpa only [P, Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))] using
      proj.integrable_comp hint
  have h_not : IntegrableOn (fun ω : ℝ ↦ ω ^ (-(4 / 3 : ℝ))) (Set.Ioo 0 1) volume := by
    refine (hint_ioo.const_mul (2 : ℝ)⁻¹).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ω hω
    have hpos : 0 < ω := hω.1
    have hnn : 0 ≤ 2 * ω ^ (-(2 / 3 : ℝ)) := by positivity
    simp only [proj, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, Q, Qz, PiLp.zero_apply,
      Real.sin_zero, Real.cos_zero, add_zero, one_smul, sub_zero, hpos, ↓reduceIte, max_eq_left hnn]
    rw [show ω ^ (-(4 / 3 : ℝ)) = ω ^ (-(2 / 3 : ℝ)) * ω ^ (-(2 / 3 : ℝ)) by
      rw [← Real.rpow_add hpos]; norm_num]; ring
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at h_not; norm_num at h_not

/-! ### 3. Lipschitz regularity, surrogate gradient properties, and linear-uniform witness -/

/-- Lipschitz continuity of `θ ↦ cvarPhiKernel τ θ q` with constant `max 1 |1 - (1 - τ)⁻¹|`. -/
theorem lipschitz_phi_theta (τ q : ℝ) :
    LipschitzWith (Real.toNNReal (max 1 |1 - (1 - τ)⁻¹|)) (fun θ ↦ cvarPhiKernel τ θ q) := by
  rw [lipschitzWith_iff_norm_sub_le]; intro θ₁ θ₂
  set c := (1 - τ)⁻¹; set L := max 1 |1 - c|
  rw [Real.coe_toNNReal L (by positivity), Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [cvarPhiKernel_apply]
  have h_piece : ∀ a b : ℝ, a ≤ q → q < b →
      |a + c * (q - a) - b| ≤ L * (b - a) := fun a b ha hb ↦ by
    rw [show a + c * (q - a) - b = (1 - c) * (a - q) + (q - b) by ring]
    have htri : |(1 - c) * (a - q) + (q - b)| ≤ |1 - c| * (q - a) + (b - q) := by
      simpa only [abs_mul, abs_of_nonpos (sub_nonpos.mpr ha), abs_of_neg (sub_neg.mpr hb),
        neg_sub] using abs_add_le ((1 - c) * (a - q)) (q - b)
    calc |(1 - c) * (a - q) + (q - b)|
        ≤ L * (q - a) + L * (b - q) := htri.trans (add_le_add
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr ha))
          (by nlinarith [le_max_left (1 : ℝ) |1 - c|, hb]))
      _ = L * (b - a) := by ring
  rcases le_or_gt θ₁ q with h1 | h1 <;> rcases le_or_gt θ₂ q with h2 | h2
  · rw [max_eq_left (sub_nonneg.mpr h1), max_eq_left (sub_nonneg.mpr h2),
      show θ₁ + c * (q - θ₁) - (θ₂ + c * (q - θ₂)) = (1 - c) * (θ₁ - θ₂) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  · rw [max_eq_left (sub_nonneg.mpr h1), max_eq_right (sub_neg.mpr h2).le, mul_zero, add_zero,
      abs_of_neg (by linarith : θ₁ - θ₂ < 0), neg_sub]; exact h_piece θ₁ θ₂ h1 h2
  · rw [max_eq_right (sub_neg.mpr h1).le, max_eq_left (sub_nonneg.mpr h2), mul_zero, add_zero,
      abs_sub_comm, abs_of_pos (by linarith : 0 < θ₁ - θ₂)]; exact h_piece θ₂ θ₁ h2 h1
  · rw [max_eq_right (sub_neg.mpr h1).le, max_eq_right (sub_neg.mpr h2).le, mul_zero, add_zero,
      add_zero]; exact le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)

/-- Lipschitz continuity of `θ ↦ cvarPsiKernel τ θ q qz` with constant `|(1 - τ)⁻¹ * qz|`. -/
theorem lipschitz_psi_theta (τ q qz : ℝ) :
    LipschitzWith (Real.toNNReal |(1 - τ)⁻¹ * qz|) (fun θ ↦ cvarPsiKernel τ θ q qz) := by
  rw [lipschitzWith_iff_norm_sub_le]; intro θ₁ θ₂
  rw [Real.coe_toNNReal _ (abs_nonneg _), Real.norm_eq_abs, Real.norm_eq_abs, cvarPsiKernel_apply,
    cvarPsiKernel_apply,
    show -((1 - τ)⁻¹ * (max (q - θ₁) 0 * qz)) - -((1 - τ)⁻¹ * (max (q - θ₂) 0 * qz)) =
      ((1 - τ)⁻¹ * qz) * (max (q - θ₂) 0 - max (q - θ₁) 0) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (by simpa [abs_sub_comm] using abs_max_sub_max_le (q - θ₂) (q - θ₁)) (abs_nonneg _)

/-- Lipschitz continuity of the parametric expectation `θ ↦ cvarPhi P τ Q θ z`. -/
theorem lipschitz_cvarPhi_theta {P : Measure Ω} [IsProbabilityMeasure P] (τ : ℝ)
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hQ : Integrable (Q z) P) :
    LipschitzWith (Real.toNNReal (max 1 |1 - (1 - τ)⁻¹|)) (fun θ ↦ cvarPhi P τ Q θ z) := by
  rw [lipschitzWith_iff_norm_sub_le]; intro θ₁ θ₂
  rw [cvarPhi_eq_integral_cvarPhiKernel τ hQ θ₁, cvarPhi_eq_integral_cvarPhiKernel τ hQ θ₂]
  have hint : ∀ θ, Integrable (fun ω ↦ cvarPhiKernel τ θ (Q z ω)) P := fun θ ↦
    ((integrable_const θ).add ((integrable_max_sub_zero_aux hQ θ).const_mul (1 - τ)⁻¹)).congr
      (ae_of_all _ fun _ ↦ by simp [cvarPhiKernel_apply])
  rw [← integral_sub (hint θ₁) (hint θ₂)]
  calc ‖∫ ω, (cvarPhiKernel τ θ₁ (Q z ω) - cvarPhiKernel τ θ₂ (Q z ω)) ∂P‖
      ≤ ∫ ω, ‖cvarPhiKernel τ θ₁ (Q z ω) - cvarPhiKernel τ θ₂ (Q z ω)‖ ∂P :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Ω, ↑(Real.toNNReal (max 1 |1 - (1 - τ)⁻¹|)) * ‖θ₁ - θ₂‖ ∂P :=
        integral_mono ((hint θ₁).sub (hint θ₂)).norm (integrable_const _)
          fun ω ↦ (lipschitz_phi_theta τ (Q z ω)).norm_sub_le θ₁ θ₂
    _ = ↑(Real.toNNReal (max 1 |1 - (1 - τ)⁻¹|)) * ‖θ₁ - θ₂‖ := by
        rw [integral_const, probReal_univ, one_smul]

/-- Lipschitz continuity of `θ ↦ parametricSensitivityPsi P τ Q Qz θ z` for `2 ≤ p < ∞`. -/
theorem lipschitz_parametricSensitivityPsi_theta {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ≥0∞} {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {Qz : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    (hQ : IsRegularQoI P p Q Qz) (hp2 : 2 ≤ p) (τ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    LipschitzWith (Real.toNNReal (|(1 - τ)⁻¹| * ∫ ω, ‖Qz z ω‖ ∂P))
      (fun θ ↦ parametricSensitivityPsi P τ Q Qz θ z) := by
  rw [lipschitzWith_iff_norm_sub_le]; intro θ₁ θ₂
  rw [Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))]
  have hi1 := integrable_max_sub_smul_grad hQ hp2 θ₁ z
  have hi2 := integrable_max_sub_smul_grad hQ hp2 θ₂ z
  simp only [parametricSensitivityPsi_apply, ← smul_sub, ← integral_sub hi1 hi2, norm_smul,
    Real.norm_eq_abs, abs_neg]
  have hint_norm : ‖∫ ω, (max (Q z ω - θ₁) 0 • Qz z ω - max (Q z ω - θ₂) 0 • Qz z ω) ∂P‖ ≤
      (∫ ω, ‖Qz z ω‖ ∂P) * |θ₁ - θ₂| := by
    calc ‖∫ ω, (max (Q z ω - θ₁) 0 • Qz z ω - max (Q z ω - θ₂) 0 • Qz z ω) ∂P‖
        ≤ ∫ ω, ‖max (Q z ω - θ₁) 0 • Qz z ω - max (Q z ω - θ₂) 0 • Qz z ω‖ ∂P :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ‖Qz z ω‖ * |θ₁ - θ₂| ∂P := by
          refine integral_mono (hi1.sub hi2).norm ((hQ.integrable_grad z).norm.mul_const _)
            fun ω ↦ ?_
          rw [← sub_smul, norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right
            (by simpa [abs_sub_comm] using abs_max_sub_max_le (Q z ω - θ₁) (Q z ω - θ₂))
            (norm_nonneg (Qz z ω))).trans_eq (mul_comm _ _)
      _ = (∫ ω, ‖Qz z ω‖ ∂P) * |θ₁ - θ₂| := integral_mul_const _ _
  exact (mul_le_mul_of_nonneg_left hint_norm (abs_nonneg _)).trans_eq (by ring)

/-- Threshold gradient consistency for `surrogateObjective`: `∂_θ Ĵ(θ, z) = ∂_θ Φ̂(θ; z)`. -/
theorem hasDerivAt_surrogateObjective_theta (κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    {PhiHat PhiHat' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hPhi : HasDerivAt (fun θ' ↦ PhiHat θ' z) (PhiHat' θ z) θ) :
    HasDerivAt (fun θ' ↦ surrogateObjective κ zRef PhiHat θ' z) (PhiHat' θ z) θ := by
  simpa only [surrogateObjective_apply] using hPhi.add_const (κ * ‖z - zRef‖ ^ 2)

/-- For a fixed-design threshold estimator `PhiHat θ _ = phiEst θ`, `∂_z Ĵ(θ, z)` equals
`innerSL ℝ ((2 * κ) • (z - zRef))` and differs from `innerSL ℝ (psiHatDeriv θ + (2 * κ) • (z -
zRef))` whenever `psiHatDeriv θ ≠ 0`. -/
theorem hasFDerivAt_surrogateObjective_z_const_design (κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    (phiEst : ℝ → ℝ) (θ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (surrogateObjective κ zRef (fun θ' _ ↦ phiEst θ') θ)
        (innerSL ℝ ((2 * κ) • (z - zRef))) z ∧
      ∀ psiHatDeriv : ℝ → EuclideanSpace ℝ (Fin d), psiHatDeriv θ ≠ 0 →
        innerSL ℝ (psiHatDeriv θ + (2 * κ) • (z - zRef)) ≠
          fderiv ℝ (surrogateObjective κ zRef (fun θ' _ ↦ phiEst θ') θ) z := by
  have hquad : HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin d) ↦ κ * ‖z' - zRef‖ ^ 2)
      (innerSL ℝ ((2 * κ) • (z - zRef))) z :=
    (((hasFDerivAt_id z).sub_const zRef).norm_sq.const_mul κ).congr_fderiv (by
      ext δz; simp [innerSL_apply_apply]; ring)
  have hsurr : HasFDerivAt (surrogateObjective κ zRef (fun θ' _ ↦ phiEst θ') θ)
      (innerSL ℝ ((2 * κ) • (z - zRef))) z :=
    (hquad.const_add (phiEst θ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [surrogateObjective_apply])
  refine ⟨hsurr, fun psiHatDeriv hne heq ↦ hne ?_⟩
  rw [hsurr.fderiv] at heq
  have h_eval := DFunLike.congr_fun heq (psiHatDeriv θ)
  simp only [innerSL_apply_apply, inner_add_left] at h_eval
  exact inner_self_eq_zero.mp (by linarith : ⟪psiHatDeriv θ, psiHatDeriv θ⟫_ℝ = 0)

/-- Concrete witness in dimension `d = 2` confirming `∂_θ Ĵ(θ, z) = Φ̂'(θ; z)` while
`Ψ̂'(θ; z) + 2 κ (z - zRef)` differs from `∂_z Ĵ(θ, z)`. -/
theorem surrogateObjective_inconsistent_z_grad_witness :
    let PhiHat : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun θ _ ↦ θ ^ 2
    let PsiHat : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun θ _ ↦ θ • WithLp.toLp 2 ![1, 2]
    let θ₀ : ℝ := 1 / 2; let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    HasDerivAt (fun θ ↦ surrogateObjective 1 0 PhiHat θ z₀)
        (deriv (fun θ ↦ PhiHat θ z₀) θ₀) θ₀ ∧
      fderiv ℝ (surrogateObjective 1 0 PhiHat θ₀) z₀ = innerSL ℝ ((2 : ℝ) • z₀) ∧
      deriv (fun θ ↦ PsiHat θ z₀) θ₀ ≠ 0 ∧
      innerSL ℝ (deriv (fun θ ↦ PsiHat θ z₀) θ₀ + (2 : ℝ) • z₀) ≠
        fderiv ℝ (surrogateObjective 1 0 PhiHat θ₀) z₀ := by
  intro PhiHat PsiHat θ₀ z₀
  have h_phi : HasDerivAt (fun θ ↦ PhiHat θ z₀) (2 * θ₀) θ₀ := by
    simpa [PhiHat] using (hasDerivAt_pow 2 θ₀)
  have h_surr_θ : HasDerivAt (fun θ ↦ surrogateObjective 1 0 PhiHat θ z₀)
      (deriv (fun θ ↦ PhiHat θ z₀) θ₀) θ₀ := by
    rw [h_phi.deriv]
    exact hasDerivAt_surrogateObjective_theta 1 0 (PhiHat' := fun θ _ ↦ 2 * θ) h_phi
  have h_psi : HasDerivAt (fun θ ↦ PsiHat θ z₀) (WithLp.toLp 2 ![1, 2]) θ₀ := by
    simpa only [PsiHat, one_smul, id_eq] using
      (hasDerivAt_id θ₀).smul_const (WithLp.toLp 2 ![1, 2])
  have h_psi_ne : deriv (fun θ ↦ PsiHat θ z₀) θ₀ ≠ 0 := by
    rw [h_psi.deriv]
    intro h0; have h_coord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp at h_coord
  obtain ⟨h_fderiv_z, h_incons⟩ :=
    hasFDerivAt_surrogateObjective_z_const_design 1 0 (fun θ ↦ θ ^ 2) θ₀ z₀
  have h_fderiv_eq : fderiv ℝ (surrogateObjective 1 0 PhiHat θ₀) z₀ = innerSL ℝ ((2 : ℝ) • z₀) := by
    simpa [PhiHat, sub_zero, mul_one] using h_fderiv_z.fderiv
  have h_ne := h_incons (fun θ ↦ deriv (fun θ' ↦ PsiHat θ' z₀) θ) h_psi_ne
  simp only [sub_zero, mul_one] at h_ne; exact ⟨h_surr_θ, h_fderiv_eq, h_psi_ne, h_ne⟩

/-- Non-degenerate `d = 2` linear-uniform check completing `isRegularQoI_linear_uniform_witness`
with joint Fréchet differentiability of `ouuObjective` at `(1 / 2, 0)` and `Φ'`, `Ψ'` values. -/
theorem hasFDerivAt_ouuObjective_linear_uniform_witness :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let Q : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun z ω ↦ ⟪c, z⟫_ℝ + ω
    let Qz : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ c
    let w₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (1 / 2, 0)
    HasFDerivAt (ouuObjective P (7 / 10) 1 0 Q)
        (innerSL ℝ (ouuGrad P (7 / 10) 1 0 Q Qz w₀)) w₀ ∧
      deriv (fun θ ↦ cvarPhi P (7 / 10) Q θ 0) (1 / 2) = -(2 / 3 : ℝ) ∧
      deriv (fun θ ↦ parametricSensitivityPsi P (7 / 10) Q Qz θ 0) (1 / 2) =
        (5 / 3 : ℝ) • c := by
  intro P c Q Qz w₀
  have hprob : IsProbabilityMeasure P := ⟨by simp [P]⟩
  obtain ⟨hreg, _, _, h_theta, h_gradz, _⟩ := isRegularQoI_linear_uniform_witness
  have hd_phi : deriv (fun θ ↦ cvarPhi P (7 / 10) Q θ 0) (1 / 2) = -(2 / 3 : ℝ) := by
    rw [← ouuGradTheta_eq_deriv_cvarPhi hreg (7 / 10) (1 / 2) 0, h_theta]
  have hd_psi : deriv (fun θ ↦ parametricSensitivityPsi P (7 / 10) Q Qz θ 0) (1 / 2) =
      (5 / 3 : ℝ) • c := by
    have hz := ouuGradZ_eq_add_deriv_parametricSensitivityPsi hreg le_rfl (7 / 10) 1 0 (1 / 2) 0
    rw [h_gradz, sub_zero, smul_zero, add_zero] at hz; exact hz.symm
  exact ⟨hasFDerivAt_ouuObjective hreg (7 / 10) 1 0 w₀, hd_phi, hd_psi⟩

end Papers.arxiv_2210_03485
