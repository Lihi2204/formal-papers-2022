module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Banawan, Ahmed Arafa, and Karim G. Seddik, "Timely Multi-Process Estimation with Erasures",
arXiv:2209.11213 (v1), https://arxiv.org/abs/2209.11213. Original paper copyright (c) 2022 Karim
Banawan, Ahmed Arafa, and Karim G. Seddik, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_11213.ComparativeStatics

/-!
# Mean-Reversion Comparative Statics and Section V Benchmark Systems (Figures 2–4)

This module completes Section V (Numerical Results) of Banawan, Arafa, and Seddik, *"Timely
Multi-Process Estimation with Erasures"* (`arXiv:2209.11213v1`), proving strict monotonicity with
respect to process mean-reversion rates $\theta_k$ and instantiating all three concrete benchmark
systems analyzed in Figures 2, 3, and 4 together with full Theorem 1 non-vacuity:

1. **Mean-Reversion Rate Comparative Statics**:
   `strictAntiOn_ouStationaryVar_theta`, `totalStationaryVar_lt_of_theta_lt`,
   `marginalMSEG_lt_of_theta_lt`, `cumMarginalMSE_lt_of_theta_lt`, and
   `optimalSumMSE_lt_of_theta_lt`.
2. **Figure 2 Asymmetric 2-Process Benchmark System**:
   `fig2Theta`, `fig2Sigma`, exact stationary variance $7$, initial marginal MSE $11/6$, binding
   and inactive constraint identities, strict binding threshold certification at $\epsilon = 0$
   (`fig2_binding_threshold_zero`), strict monotonicity in $\epsilon$, and full Theorem 1
   non-vacuity (`thm1_nonvacuous_fig2`).
3. **Figure 3 Symmetric $K$-Process Benchmark System**:
   Closed-form $G(\tau)$ and $G^{-1}(\beta) = -\ln(2(1 - \beta / K))$, strict increase of both
   $\tau^*$ and $\beta^*$ in $K \ge 1$, and strict binding certification at $K = 2$,
   $f_{\max} = 0.95$, $\epsilon = 0$ (`fig3_K2_fmax095_eps0_binding`).
4. **Figure 4 Parametric 2-Process Benchmark System**:
   `fig4Theta`, `fig4Sigma`, exact stationary variance $2 + 1 / (2\theta_2)$, binding-regime
   threshold invariance across the full interval $\theta_2 \in [0.1, 1]$
   (`fig4_binding_threshold_of_mem_Icc`), strict decrease of both stationary variance and Theorem 1
   optimal sum MSE $\beta^*$ across $\theta_2 \in [0.1, 1]$, and refutation of the unconstrained
   threshold monotonicity claim at $f_{\max} = 1.5$, $\epsilon = 0$
   (`fig4_optimalThreshold_15_eps0_lt`, `not_antitoneOn_fig4_optimalThreshold_15_eps0`).

## Main declarations

* `Papers.arxiv_2209_11213.strictAntiOn_ouStationaryVar_theta`,
  `Papers.arxiv_2209_11213.totalStationaryVar_lt_of_theta_lt`,
  `Papers.arxiv_2209_11213.marginalMSEG_lt_of_theta_lt`,
  `Papers.arxiv_2209_11213.cumMarginalMSE_lt_of_theta_lt`,
  `Papers.arxiv_2209_11213.optimalSumMSE_lt_of_theta_lt`:
  strict decrease of stationary variance, marginal MSE, cumulative MSE, and Theorem 1 optimal sum
  MSE in $\theta_{k_0}$.
* `Papers.arxiv_2209_11213.fig2Theta`, `Papers.arxiv_2209_11213.fig2Sigma`,
  `Papers.arxiv_2209_11213.fig2_binding_threshold_zero`,
  `Papers.arxiv_2209_11213.thm1_nonvacuous_fig2`:
  Figure 2 benchmark system, $\epsilon = 0$ binding certification, and Theorem 1 non-vacuity
  witness.
* `Papers.arxiv_2209_11213.fig3_marginalMSEGInv`,
  `Papers.arxiv_2209_11213.fig3_optimalThreshold_lt_succ`,
  `Papers.arxiv_2209_11213.fig3_optimalSumMSE_lt_succ`,
  `Papers.arxiv_2209_11213.fig3_K2_fmax095_eps0_binding`:
  Figure 3 symmetric $K$-process benchmark system and $K = 2, f_{\max} = 0.95, \epsilon = 0$
  binding certification.
* `Papers.arxiv_2209_11213.fig4Theta`, `Papers.arxiv_2209_11213.fig4Sigma`,
  `Papers.arxiv_2209_11213.fig4_binding_threshold_indep_theta2`,
  `Papers.arxiv_2209_11213.fig4_binding_threshold_of_mem_Icc`,
  `Papers.arxiv_2209_11213.fig4_binding_witness_half_zero`,
  `Papers.arxiv_2209_11213.strictAntiOn_fig4_optimalSumMSE`,
  `Papers.arxiv_2209_11213.fig4_optimalThreshold_15_eps0_lt`,
  `Papers.arxiv_2209_11213.not_antitoneOn_fig4_optimalThreshold_15_eps0`:
  Figure 4 parametric 2-process benchmark system, full-interval binding certification, and
  unconstrained threshold non-monotonicity disproof.

## Source correspondence

* Section V, Fig. 2 (lines 281–289): `fig2Theta`, `fig2Sigma`, `fig2_totalStationaryVar`,
  `fig2_marginalMSEG_zero`, `fig2_binding_arg_half`, `fig2_constrainedThreshold_half`,
  `fig2_binding_arg_095`, `fig2_optimalThreshold_15_eq_unconstrained`,
  `fig2_strictMonoOn_optimalThreshold_eps`, `fig2_binding_threshold_zero`, `thm1_nonvacuous_fig2`.
* Section V, Fig. 3 (lines 290–299): `fig3_totalStationaryVar`, `fig3_marginalMSEG`,
  `fig3_marginalMSEGInv`, `fig3_optimalThreshold_lt_succ`, `fig3_optimalSumMSE_lt_succ`,
  `fig3_K2_fmax095_eps0_binding`.
* Section V, Fig. 4 (lines 301–315): `strictAntiOn_ouStationaryVar_theta`,
  `totalStationaryVar_lt_of_theta_lt`, `marginalMSEG_lt_of_theta_lt`,
  `cumMarginalMSE_lt_of_theta_lt`, `optimalSumMSE_lt_of_theta_lt`, `fig4Theta`, `fig4Sigma`,
  `fig4_totalStationaryVar`, `strictAntiOn_fig4_totalStationaryVar`, `fig4_marginalMSEG_zero`,
  `fig4_binding_threshold_indep_theta2`, `fig4_binding_threshold_of_mem_Icc`,
  `fig4_binding_witness_half_zero`, `strictAntiOn_fig4_optimalSumMSE`,
  `fig4_optimalThreshold_15_eps0_lt`, `not_antitoneOn_fig4_optimalThreshold_15_eps0`.

## Formalization notes

* **Figure 3 ($K = 2$, $f_{\max} = 0.95$, $\epsilon = 0$; `main_Asilomar.tex:299`,
  `arXiv:2209.11213v1`)**: The prose remarks that the $f_{\max} = 0.95$ curve coincides with the
  unconstrained curve $f_{\max} = 1.5$ for small $K$ (including $K = 2$). In fact, at $K = 2$,
  $\mu = 1$, $\epsilon = 0$, the constraint is already strictly binding:
  $\tau_0 \approx 0.9651 < 1 < 1.0061 \approx H^{-1}(2/19)$ (`fig3_K2_fmax095_eps0_binding`).
* **Figure 4 ($f_{\max} = 1.5$, $\epsilon = 0$; `main_Asilomar.tex:301`, `arXiv:2209.11213v1`)**:
  The prose states that the optimal threshold $\tau^*$ decreases with $\theta_2$ when
  $f_{\max} = 1.5$. While the optimal sum MSE $\beta^*$ strictly decreases on $[0.1, 1]$
  (`strictAntiOn_fig4_optimalSumMSE`), the unconstrained threshold $\tau^*$ is not antitone on
  $[0.1, 1]$ at $\epsilon = 0$: $\tau^*(19/20) \le 43/46 < \tau^*(1)$
  (`fig4_optimalThreshold_15_eps0_lt`, `not_antitoneOn_fig4_optimalThreshold_15_eps0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2209_11213

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. True Monotonicity in Mean-Reversion Rate $\theta_{k_0}$ -/

/-- Strict decrease of the per-process OU stationary variance $\sigma_k^2 / (2\theta_k)$ in
$\theta_k \in (0, \infty)$. -/
theorem strictAntiOn_ouStationaryVar_theta {σ_k : ℝ} (hσ : 0 < σ_k) :
    StrictAntiOn (fun θ_k ↦ ouStationaryVar θ_k σ_k) (Set.Ioi 0) := by
  intro θ₁ hθ₁ θ₂ _ hlt
  dsimp only
  rw [ouStationaryVar_def, ouStationaryVar_def]
  have hθ₁_pos : 0 < θ₁ := hθ₁
  exact div_lt_div_of_pos_left (sq_pos_of_pos hσ) (by linarith) (by linarith)

/-- Increasing $\theta_{k_0}$ strictly decreases `totalStationaryVar`. -/
theorem totalStationaryVar_lt_of_theta_lt {K : ℕ} {θ₁ θ₂ σ : Fin K → ℝ} (k₀ : Fin K)
    (hθ₁_pos : 0 < θ₁ k₀) (hσ_pos : 0 < σ k₀)
    (hlt : θ₁ k₀ < θ₂ k₀) (hother : ∀ k ≠ k₀, θ₁ k = θ₂ k) :
    totalStationaryVar θ₂ σ < totalStationaryVar θ₁ σ := by
  rw [totalStationaryVar_def, totalStationaryVar_def]
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · by_cases hk : k = k₀
    · subst hk
      exact (div_lt_div_of_pos_left (sq_pos_of_pos hσ_pos) (by linarith) (by linarith)).le
    · rw [hother k hk]
  · exact div_lt_div_of_pos_left (sq_pos_of_pos hσ_pos) (by linarith) (by linarith)

/-- Strict decrease of the per-process marginal MSE factor $a \mapsto \frac{1}{a}\left(1 -
\frac{\mu}{a + \mu} e^{-a u}\right)$ on $(0, \infty)$ for all $\mu > 0$ and $u \ge 0$. -/
private theorem strictAntiOn_singleMarginalFactor {μ u : ℝ} (hμ : 0 < μ) (hu : 0 ≤ u) :
    StrictAntiOn (fun a : ℝ ↦ (1 / a) * (1 - (μ / (a + μ)) * Real.exp (-a * u))) (Set.Ioi 0) := by
  set f : ℝ → ℝ := fun a ↦ (1 / a) * (1 - (μ / (a + μ)) * Real.exp (-a * u))
  have hf_eq : ∀ a ∈ Set.Ioi (0 : ℝ),
      f a = a⁻¹ - μ * (Real.exp (-a * u) / (a * (a + μ))) := fun a ha ↦ by
    have ha_pos : 0 < a := ha
    have haμ : 0 < a + μ := by linarith
    dsimp [f]; field_simp [ha_pos.ne', haμ.ne']
  have hderiv : ∀ a ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f (Real.exp (-a * u) / (a ^ 2 * (a + μ) ^ 2) *
        (μ * (2 * a + μ + a * (a + μ) * u) - (a + μ) ^ 2 * Real.exp (a * u))) a := by
    intro a ha
    have ha_pos : 0 < a := ha
    have haμ : 0 < a + μ := by linarith
    have h1 : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(a ^ 2)⁻¹) a := hasDerivAt_inv ha_pos.ne'
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x * u)) (-u * Real.exp (-a * u)) a := by
      have hlin : HasDerivAt (fun x : ℝ ↦ -x * u) (-u) a := by
        simpa using ((hasDerivAt_id a).neg.mul_const u)
      simpa [mul_comm] using hlin.exp
    have hden : HasDerivAt (fun x : ℝ ↦ x * (x + μ)) (2 * a + μ) a := by
      have h := (hasDerivAt_id a).mul ((hasDerivAt_id a).add_const μ)
      exact h.congr_deriv (by simp only [id]; ring)
    have hquot := hexp.div hden (mul_pos ha_pos haμ).ne'
    have hsub := h1.sub (hquot.const_mul μ)
    have hcongr : ∀ᶠ x in 𝓝 a, f x = x⁻¹ - μ * (Real.exp (-x * u) / (x * (x + μ))) := by
      filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
      exact hf_eq x hx
    refine (hsub.congr_of_eventuallyEq hcongr).congr_deriv ?_
    have hneg_arg : -a * u = -(a * u) := by ring
    have hexp_mul : Real.exp (-(a * u)) * Real.exp (a * u) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : a ^ 2 * (a + μ) ^ 2 ≠ 0 := (mul_pos (sq_pos_of_pos ha_pos) (sq_pos_of_pos haμ)).ne'
    have h3 : (a * (a + μ)) ^ 2 = a ^ 2 * (a + μ) ^ 2 := by ring
    rw [h3, hneg_arg]
    field_simp [ha_pos.ne', haμ.ne', h2]
    nlinarith [hexp_mul]
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ fun a ha ↦ ?_
  · exact fun a ha ↦ (hderiv a ha).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at ha
    rw [(hderiv a ha).deriv]
    have ha_pos : 0 < a := ha
    have haμ : 0 < a + μ := by linarith
    have hexp_ge : 1 + a * u ≤ Real.exp (a * u) := by linarith [Real.add_one_le_exp (a * u)]
    have hneg : μ * (2 * a + μ + a * (a + μ) * u) - (a + μ) ^ 2 * Real.exp (a * u) < 0 := by
      have hmul : (a + μ) ^ 2 * (1 + a * u) ≤ (a + μ) ^ 2 * Real.exp (a * u) :=
        mul_le_mul_of_nonneg_left hexp_ge (sq_nonneg _)
      have hdiff : (a + μ) ^ 2 * (1 + a * u) - μ * (2 * a + μ + a * (a + μ) * u) =
          a ^ 2 * (1 + (a + μ) * u) := by ring
      have hpos : 0 < a ^ 2 * (1 + (a + μ) * u) :=
        mul_pos (sq_pos_of_pos ha_pos) (by nlinarith)
      linarith
    exact mul_neg_of_pos_of_neg (div_pos (Real.exp_pos _) (by positivity)) hneg

/-- Increasing $\theta_{k_0}$ strictly decreases `marginalMSEG θ σ μ u` for every $u \ge 0$. -/
theorem marginalMSEG_lt_of_theta_lt {K : ℕ} {θ₁ θ₂ σ : Fin K → ℝ} {μ u : ℝ} (k₀ : Fin K)
    (hθ₁_pos : 0 < θ₁ k₀) (hσ_pos : 0 < σ k₀) (hμ : 0 < μ) (hu : 0 ≤ u)
    (hlt : θ₁ k₀ < θ₂ k₀) (hother : ∀ k ≠ k₀, θ₁ k = θ₂ k) :
    marginalMSEG θ₂ σ μ u < marginalMSEG θ₁ σ μ u := by
  have hk₀_lt : (σ k₀ ^ 2 / (2 * θ₂ k₀)) *
        (1 - (μ / (2 * θ₂ k₀ + μ)) * Real.exp (-2 * θ₂ k₀ * u)) <
      (σ k₀ ^ 2 / (2 * θ₁ k₀)) *
        (1 - (μ / (2 * θ₁ k₀ + μ)) * Real.exp (-2 * θ₁ k₀ * u)) := by
    have hanti := strictAntiOn_singleMarginalFactor hμ hu
      (show 0 < 2 * θ₁ k₀ by linarith) (show 0 < 2 * θ₂ k₀ by linarith) (by linarith)
    have hscaled := mul_lt_mul_of_pos_left hanti (sq_pos_of_pos hσ_pos)
    have h1 : σ k₀ ^ 2 * ((1 / (2 * θ₂ k₀)) *
        (1 - (μ / (2 * θ₂ k₀ + μ)) * Real.exp (-(2 * θ₂ k₀) * u))) =
        (σ k₀ ^ 2 / (2 * θ₂ k₀)) * (1 - (μ / (2 * θ₂ k₀ + μ)) * Real.exp (-2 * θ₂ k₀ * u)) := by
      have : -(2 * θ₂ k₀) * u = -2 * θ₂ k₀ * u := by ring
      rw [this]; ring
    have h2 : σ k₀ ^ 2 * ((1 / (2 * θ₁ k₀)) *
        (1 - (μ / (2 * θ₁ k₀ + μ)) * Real.exp (-(2 * θ₁ k₀) * u))) =
        (σ k₀ ^ 2 / (2 * θ₁ k₀)) * (1 - (μ / (2 * θ₁ k₀ + μ)) * Real.exp (-2 * θ₁ k₀ * u)) := by
      have : -(2 * θ₁ k₀) * u = -2 * θ₁ k₀ * u := by ring
      rw [this]; ring
    linarith
  rw [marginalMSEG_def, marginalMSEG_def]
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, hk₀_lt⟩
  by_cases hk : k = k₀
  · subst hk; exact hk₀_lt.le
  · rw [hother k hk]

/-- Increasing $\theta_{k_0}$ strictly decreases `cumMarginalMSE θ σ μ Δ` for every $\Delta > 0$. -/
theorem cumMarginalMSE_lt_of_theta_lt {K : ℕ} {θ₁ θ₂ σ : Fin K → ℝ} {μ Δ : ℝ} (k₀ : Fin K)
    (hθ₁ : ∀ k, 0 < θ₁ k) (hσ_pos : 0 < σ k₀) (hμ : 0 < μ) (hΔ : 0 < Δ)
    (hlt : θ₁ k₀ < θ₂ k₀) (hother : ∀ k ≠ k₀, θ₁ k = θ₂ k) :
    cumMarginalMSE θ₂ σ μ Δ < cumMarginalMSE θ₁ σ μ Δ := by
  have hftc : ∫ u in (0 : ℝ)..Δ, (marginalMSEG θ₁ σ μ u - marginalMSEG θ₂ σ μ u) =
      cumMarginalMSE θ₁ σ μ Δ - cumMarginalMSE θ₂ σ μ Δ := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ cumMarginalMSE θ₁ σ μ u - cumMarginalMSE θ₂ σ μ u)
      (f' := fun u ↦ marginalMSEG θ₁ σ μ u - marginalMSEG θ₂ σ μ u)
      (fun u _ ↦ (hasDerivAt_cumMarginalMSE θ₁ σ μ u).sub
        (hasDerivAt_cumMarginalMSE θ₂ σ μ u))
      (((continuous_marginalMSEG θ₁ σ μ).sub (continuous_marginalMSEG θ₂ σ μ)).intervalIntegrable
        0 Δ)
    rw [cumMarginalMSE_zero, cumMarginalMSE_zero, sub_self, sub_zero] at h1
    exact h1
  have hpos : 0 < ∫ u in (0 : ℝ)..Δ, (marginalMSEG θ₁ σ μ u - marginalMSEG θ₂ σ μ u) := by
    refine intervalIntegral.integral_pos hΔ
      ((continuous_marginalMSEG θ₁ σ μ).sub (continuous_marginalMSEG θ₂ σ μ)).continuousOn
      (fun u hu ↦ sub_nonneg.mpr
        (marginalMSEG_lt_of_theta_lt k₀ (hθ₁ k₀) hσ_pos hμ hu.1.le hlt hother).le)
      ⟨0, ⟨le_rfl, hΔ.le⟩,
        sub_pos.mpr (marginalMSEG_lt_of_theta_lt k₀ (hθ₁ k₀) hσ_pos hμ le_rfl hlt hother)⟩
  linarith

/-- True strict decrease of the Theorem 1 optimal sum MSE $\beta^*$ when increasing the
mean-reversion rate $\theta_{k_0}$ of process $k_0$, for every sampling budget $f_{\max} > 0$. -/
theorem optimalSumMSE_lt_of_theta_lt {K : ℕ} {θ₁ θ₂ σ : Fin K → ℝ} {μ ε fmax : ℝ} (k₀ : Fin K)
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ₁ : ∀ k, 0 < θ₁ k) (hθ₂ : ∀ k, 0 < θ₂ k) (hσ : ∀ k, 0 < σ k) (hfmax : 0 < fmax)
    (hlt : θ₁ k₀ < θ₂ k₀) (hother : ∀ k ≠ k₀, θ₁ k = θ₂ k) :
    optimalSumMSE θ₂ σ μ ε fmax < optimalSumMSE θ₁ σ μ ε fmax := by
  have hopt₁ := thm1_optimalWaitPolicy_minimizes_sumMSE hK hμ hε₀ hε₁ hθ₁ hσ hfmax
  have hopt₂ := thm1_optimalWaitPolicy_minimizes_sumMSE hK hμ hε₀ hε₁ hθ₂ hσ hfmax
  set w₁ := optimalWaitPolicy θ₁ σ μ ε fmax
  have hw₁_feas : w₁ ∈ feasibleWaitPolicies K μ ε fmax := hopt₁.1
  have hle₂ : optimalSumMSE θ₂ σ μ ε fmax ≤ policySumMSE θ₂ σ μ ε w₁ := by
    rw [← hopt₂.2.1]; exact hopt₂.2.2 hw₁_feas
  rw [mem_feasibleWaitPolicies_iff] at hw₁_feas
  have hD_pos : 0 < policyExpectedDuration K μ ε w₁ :=
    policyExpectedDuration_pos_of_ae_nonneg hK hμ hε₀ hε₁ hw₁_feas.1 hw₁_feas.2.1
  have hN_lt : policyExpectedMSENum θ₂ σ μ ε w₁ < policyExpectedMSENum θ₁ σ μ ε w₁ := by
    have hint₁ := integrable_cumMarginalMSE_of_integrable (σ := σ) hK hμ hε₀ hε₁ hθ₁
      hw₁_feas.1 hw₁_feas.2.1
    have hint₂ := integrable_cumMarginalMSE_of_integrable (σ := σ) hK hμ hε₀ hε₁ hθ₂
      hw₁_feas.1 hw₁_feas.2.1
    let d : ℝ → ℝ := fun z ↦
      cumMarginalMSE θ₁ σ μ (z + w₁ z) - cumMarginalMSE θ₂ σ μ (z + w₁ z)
    have hd_pos : ∀ᵐ z ∂(epochServiceMeasure K μ ε), 0 < d z := by
      filter_upwards [ae_pos_epochServiceMeasure K μ ε, hw₁_feas.1] with z hz hwz
      exact sub_pos.mpr
        (cumMarginalMSE_lt_of_theta_lt k₀ hθ₁ (hσ k₀) hμ (by linarith) hlt hother)
    have hd_nn : ∀ᵐ z ∂(epochServiceMeasure K μ ε), 0 ≤ d z := hd_pos.mono fun _ h ↦ h.le
    have hd_int : Integrable d (epochServiceMeasure K μ ε) := hint₁.sub hint₂
    have hint_pos : 0 < ∫ z, d z ∂(epochServiceMeasure K μ ε) := by
      refine lt_of_le_of_ne (integral_nonneg_of_ae hd_nn) fun heq ↦ ?_
      have hae0 : d =ᵐ[epochServiceMeasure K μ ε] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hd_nn hd_int).mp heq.symm
      have hfalse : ∀ᵐ z ∂(epochServiceMeasure K μ ε), False := by
        filter_upwards [hd_pos, hae0] with z hz hz0
        exact (hz0 ▸ hz).false
      have := isProbabilityMeasure_epochServiceMeasure hK hμ hε₀ hε₁
      simp [MeasureTheory.ae_iff] at hfalse
    rw [policyExpectedMSENum_def, policyExpectedMSENum_def, ← sub_pos, ← integral_sub hint₁ hint₂]
    exact hint_pos
  have hmse_lt : policySumMSE θ₂ σ μ ε w₁ < policySumMSE θ₁ σ μ ε w₁ := by
    rw [policySumMSE_def, policySumMSE_def]
    exact div_lt_div_of_pos_right hN_lt hD_pos
  rw [hopt₁.2.1] at hmse_lt
  exact lt_of_le_of_lt hle₂ hmse_lt

/-! ### Private `K = 2, μ = 1, ε = 0` Closed-Form Helpers -/

private theorem tsum_negBinom_two_zero (f : ℕ → ℝ) :
    (∑' n : ℕ, negBinomWeight 2 0 n * f (n + 2)) = f 2 := by
  rw [tsum_eq_single 0 fun n hn ↦ by
    rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨m, rfl⟩; simp [negBinomWeight_def]]
  simp [negBinomWeight_def]

private theorem epochWaitH_two_one_zero {τ : ℝ} (hτ : 0 ≤ τ) :
    epochWaitH 2 1 0 τ = τ - 2 + (2 + τ) * Real.exp (-τ) := by
  rw [epochWaitH_def, tsum_negBinom_two_zero, erlangWaitTerm_def, normIncompleteGamma_def,
    normIncompleteGamma_def, TauCeti.regularizedGamma_natCast (by decide) (by linarith),
    TauCeti.regularizedGamma_natCast (by decide) (by linarith)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_ofNat, Nat.cast_one, pow_zero, pow_one, one_mul, div_one]
  ring

private theorem thresholdEpochDuration_two_one_zero {τ : ℝ} (hτ : 0 ≤ τ) :
    thresholdEpochDuration 2 1 0 τ = τ + (2 + τ) * Real.exp (-τ) := by
  rw [thresholdEpochDuration_def, epochWaitH_two_one_zero hτ]
  norm_num; ring

private theorem epochLaplaceF_two_one_zero {θk τ : ℝ} (hθ : 0 < θk) (hτ : 0 ≤ τ) :
    epochLaplaceF 2 1 0 θk τ =
      Real.exp (-2 * θk * τ) *
        (1 - Real.exp (-τ) * (1 + τ - (1 + (2 * θk + 1) * τ) / (2 * θk + 1) ^ 2)) := by
  rw [epochLaplaceF_def, tsum_negBinom_two_zero, erlangLaplaceTerm_def, normIncompleteGamma_def,
    normIncompleteGamma_def, TauCeti.regularizedGamma_natCast (by decide) (by linarith),
    TauCeti.regularizedGamma_natCast (by decide) (by nlinarith)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one, one_mul, div_one]
  have hexp : Real.exp (-((2 * θk + 1) * τ)) = Real.exp (-2 * θk * τ) * Real.exp (-τ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hden : (2 * θk + 1 : ℝ) ≠ 0 := by linarith
  rw [hexp]; field_simp [hden]; ring

private theorem exp_neg_three_lt : Real.exp (-3) < 1 / 16 := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)

private theorem epochWaitH_two_one_zero_three_lt : epochWaitH 2 1 0 3 < 2 := by
  rw [epochWaitH_two_one_zero (by norm_num)]
  linarith [exp_neg_three_lt]

private theorem three_lt_constrainedThreshold_two_one_zero_half :
    (3 : ℝ) < constrainedThreshold 2 1 0 (1 / 2) := by
  rw [constrainedThreshold_eq_epochWaitHInv_samplingConstraintArg, samplingConstraintArg_def]
  have hmax : max (((2 : ℕ) : ℝ) / (1 / 2 : ℝ) - ((2 : ℕ) : ℝ) / (1 : ℝ)) 0 = 2 := by norm_num
  rw [hmax, sub_zero, div_one, one_mul, ← not_le,
    epochWaitHInv_le_iff (by decide) zero_lt_one le_rfl zero_lt_one (by norm_num) (by norm_num)]
  exact not_le.mpr epochWaitH_two_one_zero_three_lt

private theorem inner_gap_three_pos {θk : ℝ} (hθ : (1 / 10 : ℝ) ≤ θk) :
    0 < (1 / (2 * θk)) * (1 - epochLaplaceF 2 1 0 θk 3) -
      Real.exp (-2 * θk * 3) * thresholdEpochDuration 2 1 0 3 := by
  have hθ_pos : 0 < θk := by linarith
  have hden : 0 < 2 * θk + 1 := by linarith
  have hF_le : epochLaplaceF 2 1 0 θk 3 ≤ Real.exp (-2 * θk * 3) := by
    rw [epochLaplaceF_two_one_zero hθ_pos (by norm_num)]
    have hcoeff : 0 ≤ 1 + (3 : ℝ) - (1 + (2 * θk + 1) * 3) / (2 * θk + 1) ^ 2 := by
      have heq : 1 + (3 : ℝ) - (1 + (2 * θk + 1) * 3) / (2 * θk + 1) ^ 2 =
          (16 * θk ^ 2 + 10 * θk) / (2 * θk + 1) ^ 2 := by
        field_simp [hden.ne']; ring
      rw [heq]; positivity
    have hmul : 0 ≤ Real.exp (-3) * (1 + (3 : ℝ) - (1 + (2 * θk + 1) * 3) / (2 * θk + 1) ^ 2) :=
      mul_nonneg (Real.exp_pos _).le hcoeff
    nlinarith [Real.exp_pos (-2 * θk * 3)]
  have hD_lt : thresholdEpochDuration 2 1 0 3 < 53 / 16 := by
    rw [thresholdEpochDuration_two_one_zero (by norm_num)]
    linarith [exp_neg_three_lt]
  have hquad : 1 + 2 * θk * 3 + (2 * θk * 3) ^ 2 / 2 ≤ Real.exp (2 * θk * 3) := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 * θk * 3 by linarith) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hgt : 1 + (53 / 16 : ℝ) * (2 * θk) < Real.exp (2 * θk * 3) := by nlinarith
  have hprod : Real.exp (-(2 * θk * 3)) * Real.exp (2 * θk * 3) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hstep : 0 < (1 / (2 * θk)) * (1 - Real.exp (-2 * θk * 3)) -
      Real.exp (-2 * θk * 3) * (53 / 16) := by
    have hneg : -2 * θk * 3 = -(2 * θk * 3) := by ring
    have hfac : (1 / (2 * θk)) * (1 - Real.exp (-2 * θk * 3)) -
        Real.exp (-2 * θk * 3) * (53 / 16) =
        Real.exp (-2 * θk * 3) / (2 * θk) *
          (Real.exp (2 * θk * 3) - (1 + (53 / 16) * (2 * θk))) := by
      have h2θ : (2 * θk) ≠ 0 := by linarith
      rw [hneg]
      field_simp [h2θ]
      nlinarith [hprod]
    rw [hfac]
    exact mul_pos (div_pos (Real.exp_pos _) (by linarith)) (by linarith)
  have hF_term : (1 / (2 * θk)) * (1 - Real.exp (-2 * θk * 3)) ≤
      (1 / (2 * θk)) * (1 - epochLaplaceF 2 1 0 θk 3) := by
    refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hD_term : Real.exp (-2 * θk * 3) * thresholdEpochDuration 2 1 0 3 <
      Real.exp (-2 * θk * 3) * (53 / 16) :=
    mul_lt_mul_of_pos_left hD_lt (Real.exp_pos _)
  linarith

/-! ### 2. Figure 2: Asymmetric 2-Process Benchmark System -/

/-- Mean-reversion rate vector $\boldsymbol{\theta} = [0.1, 0.5]$ for Figure 2. -/
def fig2Theta : Fin 2 → ℝ := ![1 / 10, 1 / 2]

/-- Unfolding lemma for `fig2Theta`. -/
theorem fig2Theta_def : fig2Theta = ![1 / 10, 1 / 2] := by rfl

/-- First process mean-reversion rate $\theta_1 = 0.1$ in Figure 2. -/
@[simp, grind =]
theorem fig2Theta_zero : fig2Theta 0 = 1 / 10 := by rfl

/-- Second process mean-reversion rate $\theta_2 = 0.5$ in Figure 2. -/
@[simp, grind =]
theorem fig2Theta_one : fig2Theta 1 = 1 / 2 := by rfl

/-- Volatility vector $(\sigma_1, \sigma_2) = (1, \sqrt{2})$ ($\sigma_1^2 = 1, \sigma_2^2 = 2$)
for Figure 2. -/
def fig2Sigma : Fin 2 → ℝ := ![1, Real.sqrt 2]

/-- Unfolding lemma for `fig2Sigma`. -/
theorem fig2Sigma_def : fig2Sigma = ![1, Real.sqrt 2] := by rfl

/-- First process volatility $\sigma_1 = 1$ in Figure 2. -/
@[simp, grind =]
theorem fig2Sigma_zero : fig2Sigma 0 = 1 := by rfl

/-- Second process volatility $\sigma_2 = \sqrt{2}$ in Figure 2. -/
@[simp, grind =]
theorem fig2Sigma_one : fig2Sigma 1 = Real.sqrt 2 := by rfl

/-- First squared volatility $\sigma_1^2 = 1$ in Figure 2. -/
theorem fig2_sigma_sq_zero : fig2Sigma 0 ^ 2 = 1 := by rw [fig2Sigma_zero, one_pow]

/-- Second squared volatility $\sigma_2^2 = 2$ in Figure 2. -/
theorem fig2_sigma_sq_one : fig2Sigma 1 ^ 2 = 2 := by
  rw [fig2Sigma_one, Real.sq_sqrt (by norm_num)]

/-- Positivity of $\theta_k$ in Figure 2. -/
theorem fig2_theta_pos (k : Fin 2) : 0 < fig2Theta k := by
  fin_cases k <;> norm_num [fig2Theta_zero, fig2Theta_one]

/-- Positivity of $\sigma_k$ in Figure 2. -/
theorem fig2_sigma_pos (k : Fin 2) : 0 < fig2Sigma k := by
  fin_cases k
  · simp [fig2Sigma_zero]
  · simp [fig2Sigma_one]

/-- Total stationary variance of Figure 2: $\frac{1}{0.2} + \frac{2}{1} = 7$. -/
theorem fig2_totalStationaryVar : totalStationaryVar fig2Theta fig2Sigma = 7 := by
  rw [totalStationaryVar_def, Fin.sum_univ_two, fig2Theta_zero, fig2Theta_one,
    fig2_sigma_sq_zero, fig2_sigma_sq_one]; norm_num

/-- Initial marginal sum-MSE of Figure 2 at $\mu = 1$: $G(0) = 11 / 6$. -/
theorem fig2_marginalMSEG_zero : marginalMSEG fig2Theta fig2Sigma 1 0 = 11 / 6 := by
  rw [marginalMSEG_zero fig2_theta_pos zero_lt_one, Fin.sum_univ_two,
    fig2Theta_zero, fig2Theta_one, fig2_sigma_sq_zero, fig2_sigma_sq_one]; norm_num

/-- Binding sampling constraint argument for Figure 2 at $f_{\max} = 1 / 2$:
$2 / (1 - \epsilon)$. -/
theorem fig2_binding_arg_half (ε : ℝ) :
    samplingConstraintArg 2 1 ε (1 / 2) = 2 / (1 - ε) := by
  rw [samplingConstraintArg_def]
  have hmax : max (((2 : ℕ) : ℝ) / (1 / 2 : ℝ) - ((2 : ℕ) : ℝ) / (1 : ℝ)) 0 = 2 := by norm_num
  rw [hmax]; ring

/-- Constrained threshold identity for Figure 2 at $f_{\max} = 1 / 2$. -/
theorem fig2_constrainedThreshold_half (ε : ℝ) :
    constrainedThreshold 2 1 ε (1 / 2) = epochWaitHInv 2 1 ε (2 / (1 - ε)) := by
  rw [constrainedThreshold_eq_epochWaitHInv_samplingConstraintArg, fig2_binding_arg_half]

/-- Sampling constraint argument for Figure 2 at $f_{\max} = 19 / 20$:
$(2 / 19) / (1 - \epsilon)$. -/
theorem fig2_binding_arg_095 (ε : ℝ) :
    samplingConstraintArg 2 1 ε (19 / 20) = (2 / 19) / (1 - ε) := by
  rw [samplingConstraintArg_def]
  have hmax : max (((2 : ℕ) : ℝ) / (19 / 20 : ℝ) - ((2 : ℕ) : ℝ) / (1 : ℝ)) 0 = 2 / 19 := by
    norm_num
  rw [hmax]; ring

/-- Inactive constraint regime for Figure 2 at $f_{\max} = 3 / 2 > \mu = 1$: `optimalThreshold`
equals `unconstrainedOptThreshold`. -/
theorem fig2_optimalThreshold_15_eq_unconstrained {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    optimalThreshold fig2Theta fig2Sigma 1 ε (3 / 2) =
      unconstrainedOptThreshold fig2Theta fig2Sigma 1 ε :=
  optimalThreshold_eq_unconstrained_of_mu_le_fmax (by decide) zero_lt_one (by norm_num) hε₀ hε₁
    fig2_theta_pos fig2_sigma_pos

/-- Strict monotonicity of the Figure 2 optimal threshold in $\epsilon \in [0, 1)$ for every
$f_{\max} > 0$ (including $f_{\max} \in \{0.5, 0.95, 1.5\}$). -/
theorem fig2_strictMonoOn_optimalThreshold_eps {fmax : ℝ} (hfmax : 0 < fmax) :
    StrictMonoOn (fun ε ↦ optimalThreshold fig2Theta fig2Sigma 1 ε fmax) (Set.Ico 0 1) :=
  strictMonoOn_optimalThreshold_eps (by decide) zero_lt_one fig2_theta_pos fig2_sigma_pos hfmax

/-- Binding-regime certification for Figure 2 at $\epsilon = 0$ and $f_{\max} = 1 / 2$:
`unconstrainedOptThreshold < constrainedThreshold` and `optimalThreshold = epochWaitHInv 2 1 0 2`.
-/
theorem fig2_binding_threshold_zero :
    unconstrainedOptThreshold fig2Theta fig2Sigma 1 0 < constrainedThreshold 2 1 0 (1 / 2) ∧
      optimalThreshold fig2Theta fig2Sigma 1 0 (1 / 2) = epochWaitHInv 2 1 0 2 := by
  have hgap : 0 < unconstrainedThresholdGap fig2Theta fig2Sigma 1 0 3 := by
    rw [unconstrainedThresholdGap_eq_sum]
    refine Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty
    have hk_ge : (1 / 10 : ℝ) ≤ fig2Theta k := by
      fin_cases k <;> norm_num [fig2Theta_zero, fig2Theta_one]
    have hpref : 0 < (fig2Sigma k ^ 2 / (2 * fig2Theta k)) * ((1 : ℝ) / (2 * fig2Theta k + 1)) :=
      mul_pos (div_pos (sq_pos_of_pos (fig2_sigma_pos k)) (by linarith [fig2_theta_pos k]))
        (div_pos zero_lt_one (by linarith [fig2_theta_pos k]))
    exact mul_pos hpref (inner_gap_three_pos hk_ge)
  have hbind : unconstrainedOptThreshold fig2Theta fig2Sigma 1 0 <
      constrainedThreshold 2 1 0 (1 / 2) :=
    ((unconstrainedThresholdGap_nonneg_iff (by decide) zero_lt_one le_rfl zero_lt_one
      fig2_theta_pos fig2_sigma_pos (by norm_num)).mp hgap.le).trans_lt
      three_lt_constrainedThreshold_two_one_zero_half
  refine ⟨hbind, ?_⟩
  rw [optimalThreshold_eq_constrained_of_le _ _ _ _ _ hbind.le, fig2_constrainedThreshold_half,
    sub_zero, div_one]

/-- Intended-domain non-vacuity witness for Theorem 1 instantiated on the Figure 2 asymmetric
2-process system at $\mu = 1$, $\epsilon = 1 / 2$, $f_{\max} = 1 / 2$: jointly verifies strict
positivity of $\tau^*$, strict bounds $11 / 6 < \beta^* < 7$, global optimality of $w^*$,
and vanishing of the canonical Dinkelbach value `Optimization.dinkelbachVal`. -/
theorem thm1_nonvacuous_fig2 :
    0 < optimalThreshold fig2Theta fig2Sigma 1 (1 / 2) (1 / 2) ∧
    (11 / 6 : ℝ) < optimalSumMSE fig2Theta fig2Sigma 1 (1 / 2) (1 / 2) ∧
    optimalSumMSE fig2Theta fig2Sigma 1 (1 / 2) (1 / 2) < 7 ∧
    optimalWaitPolicy fig2Theta fig2Sigma 1 (1 / 2) (1 / 2) ∈
      feasibleWaitPolicies 2 1 (1 / 2) (1 / 2) ∧
    IsMinOn (policySumMSE fig2Theta fig2Sigma 1 (1 / 2))
      (feasibleWaitPolicies 2 1 (1 / 2) (1 / 2))
      (optimalWaitPolicy fig2Theta fig2Sigma 1 (1 / 2) (1 / 2)) ∧
    Optimization.dinkelbachVal (policyExpectedMSENum fig2Theta fig2Sigma 1 (1 / 2))
      (policyExpectedDuration 2 1 (1 / 2)) (feasibleWaitPolicies 2 1 (1 / 2) (1 / 2))
      (optimalSumMSE fig2Theta fig2Sigma 1 (1 / 2) (1 / 2)) = 0 := by
  have hK : (1 : ℕ) ≤ 2 := by decide
  have hμ : (0 : ℝ) < 1 := zero_lt_one
  have hε₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hε₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hf : (0 : ℝ) < 1 / 2 := by norm_num
  have hopt := thm1_optimalWaitPolicy_minimizes_sumMSE hK hμ hε₀ hε₁
    fig2_theta_pos fig2_sigma_pos hf
  refine ⟨optimalThreshold_pos hK hμ hε₀ hε₁ fig2_theta_pos fig2_sigma_pos (1 / 2), ?_, ?_,
    hopt.1, hopt.2.2,
    thm1_dinkelbachVal_eq_zero hK hμ hε₀ hε₁ fig2_theta_pos fig2_sigma_pos hf⟩
  · rw [← fig2_marginalMSEG_zero]
    exact marginalMSEG_zero_lt_optimalSumMSE hK hμ hε₀ hε₁ fig2_theta_pos fig2_sigma_pos (1 / 2)
  · rw [← fig2_totalStationaryVar]
    exact optimalSumMSE_lt_totalStationaryVar hK hμ hε₀ hε₁ fig2_theta_pos fig2_sigma_pos (1 / 2)

/-! ### 3. Figure 3: Symmetric $K$-Process Benchmark System -/

/-- Total stationary variance of Figure 3 ($\theta_k = 1 / 2$, $\sigma_k = 1$): $K$. -/
theorem fig3_totalStationaryVar (K : ℕ) :
    totalStationaryVar (fun _ : Fin K ↦ (1 / 2 : ℝ)) (fun _ : Fin K ↦ (1 : ℝ)) = K := by
  rw [totalStationaryVar_const]; ring

/-- Marginal sum-MSE of Figure 3 ($\theta_k = 1 / 2$, $\sigma_k = 1$, $\mu = 1$):
$K(1 - \frac{1}{2} e^{-\tau})$. -/
theorem fig3_marginalMSEG (K : ℕ) (τ : ℝ) :
    marginalMSEG (fun _ : Fin K ↦ (1 / 2 : ℝ)) (fun _ : Fin K ↦ (1 : ℝ)) 1 τ =
      (K : ℝ) * (1 - (1 / 2) * Real.exp (-τ)) := by
  rw [marginalMSEG_const]
  have hexp : -2 * (1 / 2 : ℝ) * τ = -τ := by ring
  rw [hexp]; ring

/-- Closed-form inverse threshold $G^{-1}(\beta) = -\ln(2(1 - \beta / K))$ for Figure 3. -/
theorem fig3_marginalMSEGInv (K : ℕ) (hK : 1 ≤ K) {β : ℝ} (hβ : β < (K : ℝ)) :
    marginalMSEGInv (fun _ : Fin K ↦ (1 / 2 : ℝ)) (fun _ : Fin K ↦ (1 : ℝ)) 1 β =
      -Real.log (2 * (1 - β / (K : ℝ))) := by
  have hβ' : β < (K : ℝ) * ((1 : ℝ) ^ 2 / (2 * (1 / 2 : ℝ))) := by linarith
  rw [marginalMSEGInv_const_eq_log hK (by norm_num) zero_lt_one zero_lt_one hβ']
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : ((2 * (1 / 2 : ℝ) + 1) / 1) * (1 - 2 * (1 / 2 : ℝ) * β / ((K : ℝ) * (1 : ℝ) ^ 2)) =
      2 * (1 - β / (K : ℝ)) := by field_simp [hK_ne]; ring
  rw [harg]; ring

/-- Strict monotonicity of the Figure 3 optimal threshold $\tau^*$ in $K \ge 1$ for every
$f_{\max} > 0$. -/
theorem fig3_optimalThreshold_lt_succ {K : ℕ} {ε fmax : ℝ}
    (hK : 1 ≤ K) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hfmax : 0 < fmax) :
    optimalThreshold (fun _ : Fin K ↦ (1 / 2 : ℝ)) (fun _ : Fin K ↦ (1 : ℝ)) 1 ε fmax <
      optimalThreshold (fun _ : Fin (K + 1) ↦ (1 / 2 : ℝ)) (fun _ : Fin (K + 1) ↦ (1 : ℝ))
        1 ε fmax :=
  optimalThreshold_sym_lt_succ hK zero_lt_one hε₀ hε₁ (by norm_num) zero_lt_one hfmax

/-- Strict monotonicity of the Figure 3 optimal sum MSE $\beta^*$ in $K \ge 1$ for every
$f_{\max} > 0$. -/
theorem fig3_optimalSumMSE_lt_succ {K : ℕ} {ε fmax : ℝ}
    (hK : 1 ≤ K) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hfmax : 0 < fmax) :
    optimalSumMSE (fun _ : Fin K ↦ (1 / 2 : ℝ)) (fun _ : Fin K ↦ (1 : ℝ)) 1 ε fmax <
      optimalSumMSE (fun _ : Fin (K + 1) ↦ (1 / 2 : ℝ)) (fun _ : Fin (K + 1) ↦ (1 : ℝ))
        1 ε fmax :=
  optimalSumMSE_sym_lt_succ hK zero_lt_one hε₀ hε₁ (by norm_num) zero_lt_one hfmax

/-- Binding-regime disproof for Figure 3 at $K = 2$, $f_{\max} = 19 / 20$, and $\epsilon = 0$:
the sampling constraint is already strictly active
($\tau_0 \le 1 < H^{-1}(2 / 19)$), so `optimalThreshold = epochWaitHInv 2 1 0 (2 / 19)`. -/
theorem fig3_K2_fmax095_eps0_binding :
    unconstrainedOptThreshold (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) 1 0 <
        constrainedThreshold 2 1 0 (19 / 20) ∧
      optimalThreshold (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) 1 0 (19 / 20) =
        epochWaitHInv 2 1 0 (2 / 19) := by
  have hexp : Real.exp (-1) < 7 / 19 := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  have hcon : constrainedThreshold 2 1 0 (19 / 20) = epochWaitHInv 2 1 0 (2 / 19) := by
    rw [constrainedThreshold_eq_epochWaitHInv_samplingConstraintArg, fig2_binding_arg_095,
      sub_zero, div_one]
  have h1_lt : (1 : ℝ) < constrainedThreshold 2 1 0 (19 / 20) := by
    rw [hcon, ← not_le,
      epochWaitHInv_le_iff (by decide) zero_lt_one le_rfl zero_lt_one (by norm_num) (by norm_num),
      epochWaitH_two_one_zero (by norm_num)]
    exact not_le.mpr (by linarith)
  have hgap : 0 < unconstrainedThresholdGap (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      (fun _ : Fin 2 ↦ (1 : ℝ)) 1 0 1 := by
    rw [unconstrainedThresholdGap_eq_sum]
    refine Finset.sum_pos (fun _ _ ↦ ?_) Finset.univ_nonempty
    rw [epochLaplaceF_two_one_zero (by norm_num) (by norm_num),
      thresholdEpochDuration_two_one_zero (by norm_num)]
    have harg : -2 * (1 / 2 : ℝ) * 1 = -1 := by norm_num
    rw [harg]
    have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hsq : Real.exp (-1) * Real.exp (-1) < (7 / 19 : ℝ) * (7 / 19) := by nlinarith
    nlinarith
  have hbind : unconstrainedOptThreshold (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      (fun _ : Fin 2 ↦ (1 : ℝ)) 1 0 < constrainedThreshold 2 1 0 (19 / 20) :=
    ((unconstrainedThresholdGap_nonneg_iff (by decide) zero_lt_one le_rfl zero_lt_one
      (fun _ ↦ by norm_num) (fun _ ↦ zero_lt_one) (by norm_num)).mp hgap.le).trans_lt h1_lt
  exact ⟨hbind, by rw [optimalThreshold_eq_constrained_of_le _ _ _ _ _ hbind.le, hcon]⟩

/-! ### 4. Figure 4: Parametric 2-Process Benchmark System -/

/-- Parametric mean-reversion rate vector $\boldsymbol{\theta}(\theta_2) = [0.5, \theta_2]$ for
Figure 4. -/
def fig4Theta (θ₂ : ℝ) : Fin 2 → ℝ := ![1 / 2, θ₂]

/-- Unfolding lemma for `fig4Theta`. -/
theorem fig4Theta_def (θ₂ : ℝ) : fig4Theta θ₂ = ![1 / 2, θ₂] := by rfl

/-- First process mean-reversion rate $\theta_1 = 0.5$ in Figure 4. -/
@[simp, grind =]
theorem fig4Theta_zero (θ₂ : ℝ) : fig4Theta θ₂ 0 = 1 / 2 := by rfl

/-- Second process mean-reversion rate $\theta_2$ in Figure 4. -/
@[simp, grind =]
theorem fig4Theta_one (θ₂ : ℝ) : fig4Theta θ₂ 1 = θ₂ := by rfl

/-- Volatility vector $(\sigma_1, \sigma_2) = (\sqrt{2}, 1)$ ($\sigma_1^2 = 2, \sigma_2^2 = 1$)
for Figure 4. -/
def fig4Sigma : Fin 2 → ℝ := ![Real.sqrt 2, 1]

/-- Unfolding lemma for `fig4Sigma`. -/
theorem fig4Sigma_def : fig4Sigma = ![Real.sqrt 2, 1] := by rfl

/-- First process volatility $\sigma_1 = \sqrt{2}$ in Figure 4. -/
@[simp, grind =]
theorem fig4Sigma_zero : fig4Sigma 0 = Real.sqrt 2 := by rfl

/-- Second process volatility $\sigma_2 = 1$ in Figure 4. -/
@[simp, grind =]
theorem fig4Sigma_one : fig4Sigma 1 = 1 := by rfl

/-- First squared volatility $\sigma_1^2 = 2$ in Figure 4. -/
theorem fig4_sigma_sq_zero : fig4Sigma 0 ^ 2 = 2 := by
  rw [fig4Sigma_zero, Real.sq_sqrt (by norm_num)]

/-- Second squared volatility $\sigma_2^2 = 1$ in Figure 4. -/
theorem fig4_sigma_sq_one : fig4Sigma 1 ^ 2 = 1 := by rw [fig4Sigma_one, one_pow]

/-- Positivity of $\theta_k$ in Figure 4 for $\theta_2 > 0$. -/
theorem fig4_theta_pos {θ₂ : ℝ} (hθ₂ : 0 < θ₂) (k : Fin 2) : 0 < fig4Theta θ₂ k := by
  fin_cases k
  · norm_num [fig4Theta_zero]
  · simpa only [Fin.mk_one, fig4Theta_one] using hθ₂

/-- Positivity of $\sigma_k$ in Figure 4. -/
theorem fig4_sigma_pos (k : Fin 2) : 0 < fig4Sigma k := by
  fin_cases k
  · simp [fig4Sigma_zero]
  · simp [fig4Sigma_one]

/-- Exact total stationary variance of Figure 4: $2 + 1 / (2\theta_2)$. -/
theorem fig4_totalStationaryVar (θ₂ : ℝ) :
    totalStationaryVar (fig4Theta θ₂) fig4Sigma = 2 + 1 / (2 * θ₂) := by
  rw [totalStationaryVar_def, Fin.sum_univ_two, fig4Theta_zero, fig4Theta_one,
    fig4_sigma_sq_zero, fig4_sigma_sq_one]; norm_num

/-- Strict decrease of the Figure 4 total stationary variance across $\theta_2 \in [1 / 10, 1]$. -/
theorem strictAntiOn_fig4_totalStationaryVar :
    StrictAntiOn (fun θ₂ ↦ totalStationaryVar (fig4Theta θ₂) fig4Sigma)
      (Set.Icc (1 / 10 : ℝ) 1) := by
  intro a ha b _ hab
  dsimp only
  refine totalStationaryVar_lt_of_theta_lt (1 : Fin 2)
    (show 0 < fig4Theta a 1 by rw [fig4Theta_one]; linarith [ha.1])
    (fig4_sigma_pos 1) (by simpa only [fig4Theta_one] using hab) fun k hk ↦ ?_
  fin_cases k
  · rfl
  · exact False.elim (hk rfl)

/-- Zero-threshold marginal sum-MSE of Figure 4 at $\mu = 1$: $1 + 1 / (2\theta_2 + 1)$. -/
theorem fig4_marginalMSEG_zero {θ₂ : ℝ} (hθ₂ : 0 < θ₂) :
    marginalMSEG (fig4Theta θ₂) fig4Sigma 1 0 = 1 + 1 / (2 * θ₂ + 1) := by
  rw [marginalMSEG_zero (fig4_theta_pos hθ₂) zero_lt_one, Fin.sum_univ_two,
    fig4Theta_zero, fig4Theta_one, fig4_sigma_sq_zero, fig4_sigma_sq_one]; norm_num

/-- Binding-regime invariance of the Figure 4 optimal threshold at $f_{\max} = 1 / 2$ with respect
to $\theta_2$: whenever `unconstrainedOptThreshold ≤ constrainedThreshold`, the optimal threshold
equals $H^{-1}(2 / (1 - \epsilon))$, independent of $\theta_2$. -/
theorem fig4_binding_threshold_indep_theta2 (θ₂ ε : ℝ)
    (hbind : unconstrainedOptThreshold (fig4Theta θ₂) fig4Sigma 1 ε ≤
      constrainedThreshold 2 1 ε (1 / 2)) :
    optimalThreshold (fig4Theta θ₂) fig4Sigma 1 ε (1 / 2) =
      epochWaitHInv 2 1 ε (2 / (1 - ε)) := by
  rw [optimalThreshold_eq_constrained_of_le _ _ _ _ _ hbind, fig2_constrainedThreshold_half]

/-- Non-vacuity of `fig4_binding_threshold_indep_theta2` for all $\theta_2 \in [1 / 10, 1]$ at
$\epsilon = 0$ and $f_{\max} = 1 / 2$: `unconstrainedOptThreshold < constrainedThreshold`. -/
theorem fig4_binding_threshold_of_mem_Icc {θ₂ : ℝ} (hθ₂ : θ₂ ∈ Set.Icc (1 / 10 : ℝ) 1) :
    unconstrainedOptThreshold (fig4Theta θ₂) fig4Sigma 1 0 <
        constrainedThreshold 2 1 0 (1 / 2) ∧
      optimalThreshold (fig4Theta θ₂) fig4Sigma 1 0 (1 / 2) = epochWaitHInv 2 1 0 2 := by
  have hθ₂_pos : 0 < θ₂ := by linarith [hθ₂.1]
  have hgap : 0 < unconstrainedThresholdGap (fig4Theta θ₂) fig4Sigma 1 0 3 := by
    rw [unconstrainedThresholdGap_eq_sum]
    refine Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty
    have hk_ge : (1 / 10 : ℝ) ≤ fig4Theta θ₂ k := by
      fin_cases k
      · norm_num [fig4Theta_zero]
      · simpa only [Fin.mk_one, fig4Theta_one] using hθ₂.1
    set θk := fig4Theta θ₂ k
    have hpref : 0 < (fig4Sigma k ^ 2 / (2 * θk)) * ((1 : ℝ) / (2 * θk + 1)) :=
      mul_pos (div_pos (sq_pos_of_pos (fig4_sigma_pos k)) (by linarith))
        (div_pos zero_lt_one (by linarith))
    exact mul_pos hpref (inner_gap_three_pos hk_ge)
  have hbind : unconstrainedOptThreshold (fig4Theta θ₂) fig4Sigma 1 0 <
      constrainedThreshold 2 1 0 (1 / 2) :=
    ((unconstrainedThresholdGap_nonneg_iff (by decide) zero_lt_one le_rfl zero_lt_one
      (fig4_theta_pos hθ₂_pos) fig4_sigma_pos (by norm_num)).mp hgap.le).trans_lt
      three_lt_constrainedThreshold_two_one_zero_half
  exact ⟨hbind, by rw [fig4_binding_threshold_indep_theta2 θ₂ 0 hbind.le, sub_zero, div_one]⟩

/-- Figure 4 binding-regime witness at $\theta_2 = 1 / 2$, $\epsilon = 0$, $f_{\max} = 1 / 2$. -/
theorem fig4_binding_witness_half_zero :
    unconstrainedOptThreshold (fig4Theta (1 / 2)) fig4Sigma 1 0 <
        constrainedThreshold 2 1 0 (1 / 2) ∧
      optimalThreshold (fig4Theta (1 / 2)) fig4Sigma 1 0 (1 / 2) = epochWaitHInv 2 1 0 2 :=
  fig4_binding_threshold_of_mem_Icc ⟨by norm_num, by norm_num⟩

/-- True strict decrease of the Figure 4 Theorem 1 optimal sum MSE $\beta^*$ across
$\theta_2 \in [1 / 10, 1]$ for every $\epsilon \in [0, 1)$ and every $f_{\max} > 0$ (including
both $f_{\max} = 0.5$ and $f_{\max} = 1.5$). -/
theorem strictAntiOn_fig4_optimalSumMSE {ε fmax : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hfmax : 0 < fmax) :
    StrictAntiOn (fun θ₂ ↦ optimalSumMSE (fig4Theta θ₂) fig4Sigma 1 ε fmax)
      (Set.Icc (1 / 10 : ℝ) 1) := by
  intro a ha b hb hab
  dsimp only
  have ha_pos : 0 < a := by linarith [ha.1]
  have hb_pos : 0 < b := by linarith [hb.1]
  refine optimalSumMSE_lt_of_theta_lt (1 : Fin 2) (by decide) zero_lt_one hε₀ hε₁
    (fig4_theta_pos ha_pos) (fig4_theta_pos hb_pos) fig4_sigma_pos hfmax
    (by simpa only [fig4Theta_one] using hab) fun k hk ↦ ?_
  fin_cases k
  · rfl
  · exact False.elim (hk rfl)

private theorem exp_neg_43_div_46_bounds :
    (39267 / 100000 : ℝ) ≤ Real.exp (-(43 / 46 : ℝ)) ∧
      Real.exp (-(43 / 46 : ℝ)) ≤ 39268 / 100000 := by
  have hb := Real.exp_bound (x := -(43 / 46 : ℝ)) (by norm_num) (n := 9) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  rw [abs_le] at hb
  constructor <;> linarith

private theorem exp_neg_387_div_460_le : Real.exp (-(387 / 460 : ℝ)) ≤ 4312 / 10000 := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 387 / 460 by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (by norm_num) (by linarith)

private theorem fig4_gap_19_20_nonneg :
    0 ≤ unconstrainedThresholdGap (fig4Theta (19 / 20)) fig4Sigma 1 0 (43 / 46) := by
  set x : ℝ := Real.exp (-(43 / 46 : ℝ))
  set y : ℝ := Real.exp (-2 * (19 / 20 : ℝ) * (43 / 46 : ℝ))
  have hpoly : unconstrainedThresholdGap (fig4Theta (19 / 20)) fig4Sigma 1 0 (43 / 46) =
      11469 / 10469 - (89 / 46) * x - (79 / 46) * x ^ 2 -
        (63850 / 240787) * y - (218750 / 560947) * (y * x) := by
    rw [unconstrainedThresholdGap_eq_sum, Fin.sum_univ_two, fig4Theta_zero, fig4Theta_one,
      fig4_sigma_sq_zero, fig4_sigma_sq_one,
      epochLaplaceF_two_one_zero (by norm_num) (by norm_num),
      epochLaplaceF_two_one_zero (by norm_num) (by norm_num),
      thresholdEpochDuration_two_one_zero (by norm_num)]
    have hx_arg : Real.exp (-2 * (1 / 2 : ℝ) * (43 / 46 : ℝ)) = x := by
      dsimp [x]; congr 1; ring
    rw [hx_arg]
    change _ = 11469 / 10469 - (89 / 46) * x - (79 / 46) * x ^ 2 -
      (63850 / 240787) * y - (218750 / 560947) * (y * x)
    ring
  rw [hpoly]
  have hx_nn : 0 ≤ x := (Real.exp_pos _).le
  have hy_nn : 0 ≤ y := (Real.exp_pos _).le
  have hx_hi : x ≤ 39268 / 100000 := exp_neg_43_div_46_bounds.2
  have hy_eq : y = x * Real.exp (-(387 / 460 : ℝ)) := by
    dsimp [x, y]; rw [← Real.exp_add]; congr 1; ring
  have hy_hi : y ≤ (39268 / 100000 : ℝ) * (4312 / 10000) := by
    rw [hy_eq]
    exact mul_le_mul hx_hi exp_neg_387_div_460_le (Real.exp_pos _).le (by norm_num)
  have hx2_hi : x ^ 2 ≤ (39268 / 100000 : ℝ) ^ 2 := pow_le_pow_left₀ hx_nn hx_hi 2
  have hyx_hi : y * x ≤ (39268 / 100000 : ℝ) * (4312 / 10000) * (39268 / 100000) :=
    mul_le_mul hy_hi hx_hi hx_nn (by norm_num)
  linarith

private theorem fig4_gap_one_neg :
    unconstrainedThresholdGap (fig4Theta 1) fig4Sigma 1 0 (43 / 46) < 0 := by
  set x : ℝ := Real.exp (-(43 / 46 : ℝ))
  have hpoly : unconstrainedThresholdGap (fig4Theta 1) fig4Sigma 1 0 (43 / 46) =
      13 / 12 - (89 / 46) * x - (45 / 23) * x ^ 2 - (451 / 1242) * x ^ 3 := by
    rw [unconstrainedThresholdGap_eq_sum, Fin.sum_univ_two, fig4Theta_zero, fig4Theta_one,
      fig4_sigma_sq_zero, fig4_sigma_sq_one,
      epochLaplaceF_two_one_zero (by norm_num) (by norm_num),
      epochLaplaceF_two_one_zero (by norm_num) (by norm_num),
      thresholdEpochDuration_two_one_zero (by norm_num)]
    have hx_arg : Real.exp (-2 * (1 / 2 : ℝ) * (43 / 46 : ℝ)) = x := by
      dsimp [x]; congr 1; ring
    have hx2_arg : Real.exp (-2 * (1 : ℝ) * (43 / 46 : ℝ)) = x ^ 2 := by
      dsimp [x]; rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hx_arg, hx2_arg]
    ring
  rw [hpoly]
  have hx_lo : (39267 / 100000 : ℝ) ≤ x := exp_neg_43_div_46_bounds.1
  have hx2_lo : (39267 / 100000 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx_lo 2
  have hx3_lo : (39267 / 100000 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx_lo 3
  linarith

/-- Strict reversal of the Figure 4 unconstrained optimal threshold at $f_{\max} = 3 / 2$ and
$\epsilon = 0$: $\tau^*(19 / 20) \le 43 / 46 < \tau^*(1)$. -/
theorem fig4_optimalThreshold_15_eps0_lt :
    optimalThreshold (fig4Theta (19 / 20)) fig4Sigma 1 0 (3 / 2) <
      optimalThreshold (fig4Theta 1) fig4Sigma 1 0 (3 / 2) := by
  rw [optimalThreshold_eq_unconstrained_of_mu_le_fmax (by decide) zero_lt_one (by norm_num)
      le_rfl zero_lt_one (fig4_theta_pos (by norm_num)) fig4_sigma_pos,
    optimalThreshold_eq_unconstrained_of_mu_le_fmax (by decide) zero_lt_one (by norm_num)
      le_rfl zero_lt_one (fig4_theta_pos (by norm_num)) fig4_sigma_pos]
  have hle : unconstrainedOptThreshold (fig4Theta (19 / 20)) fig4Sigma 1 0 ≤ 43 / 46 :=
    (unconstrainedThresholdGap_nonneg_iff (by decide) zero_lt_one le_rfl zero_lt_one
      (fig4_theta_pos (by norm_num)) fig4_sigma_pos (by norm_num)).mp fig4_gap_19_20_nonneg
  have hlt : (43 / 46 : ℝ) < unconstrainedOptThreshold (fig4Theta 1) fig4Sigma 1 0 :=
    (unconstrainedThresholdGap_neg_iff (by decide) zero_lt_one le_rfl zero_lt_one
      (fig4_theta_pos (by norm_num)) fig4_sigma_pos (by norm_num)).mp fig4_gap_one_neg
  exact hle.trans_lt hlt

/-- Disproof of antitonicity of the Figure 4 optimal threshold $\theta_2 \mapsto \tau^*(\theta_2)$
on $[1 / 10, 1]$ at $f_{\max} = 3 / 2$ and $\epsilon = 0$. -/
theorem not_antitoneOn_fig4_optimalThreshold_15_eps0 :
    ¬ AntitoneOn (fun θ₂ : ℝ ↦ optimalThreshold (fig4Theta θ₂) fig4Sigma 1 0 (3 / 2))
      (Set.Icc (1 / 10 : ℝ) 1) := by
  intro hanti
  have hle := hanti (show (19 / 20 : ℝ) ∈ Set.Icc (1 / 10 : ℝ) 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc (1 / 10 : ℝ) 1 by norm_num) (by norm_num)
  exact (not_le_of_gt fig4_optimalThreshold_15_eps0_lt) hle

end Papers.arxiv_2209_11213

end
