module

/- Source paper attribution (adapted work):
Authors/Creators: Hailiang Liu, Xuping Tian
Title: An Adaptive Gradient Method with Energy and Momentum
Source: arXiv:2203.12191 (2022-03-23), https://arxiv.org/abs/2203.12191
Journal: Ann. Appl. Math. 38(2022)1-40, DOI: 10.4208/aam.OA-2021-0095
Copyright © 2022 Hailiang Liu and Xuping Tian
License: CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: provided without warranties (CC BY 4.0 Section 5).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: no endorsement by the original authors or publisher is implied.
See README.md. -/

public import Papers.arxiv_2203_12191.Algorithm
public import Papers.arxiv_2203_12191.StochasticAssumptions
public import Papers.arxiv_2203_12191.StochasticConvergencePrep
public import Papers.arxiv_2203_12191.StochasticStability

import Papers.arxiv_2203_12191.EnergyBounds

/-!
# Stochastic Non-Convex Convergence Rate for AEGDM (Theorem 4.6)

This module formalizes Theorem 4.6 (Stochastic non-convex convergence rate, ,
Appendix E ) from Hailiang Liu and Xuping Tian, *An Adaptive Gradient Method with
Energy and Momentum* (`arXiv:2203.12191`).

## Main declarations

- **Stochastic convergence rate (Theorem 4.6 , Appendix E )**:
  `stochAegdm_convergence_rate`.

## Source correspondence

Anchored to `AEGDM.tex`:
- Section 4.2 & Appendix E (, , lines 550–563, 1441–1595):
  `stochAegdm_convergence_rate`.

## Formalization Notes

See `README.md#formalization-notes`: Theorem 4.6 states `\mu < 1` without
`0 \le \mu`, whereas the auxiliary energy-momentum bound  uses `0 \le \mu < 1`
(stated explicitly on `stochAegdm_convergence_rate`).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2203_12191

section Theorem46

/-- **Theorem 4.6 (Stochastic non-convex convergence rate, , Appendix E
)**: under Assumption 4.1 (`IsStochasticSmoothObj`), `0 < η`, `0 ≤ μ < 1`,
trajectory-level bounded stochastic objective `0 < a ≤ fStoch (ξ_t ω) (θ_t ω) + c ≤ B` and
bounded stochastic gradient `‖∇f(θ_t ω; ξ_t ω)‖ ≤ Ginf` for `t < T`, and global lower bound
`fMin ≤ f θ`, the energy-weighted gradient-norm average over `T ≥ 1` steps satisfies
`T⁻¹ E[min_i r_{T,i} ∑_{t=0}^{T-1} ‖∇f(θ_t)‖^2] ≤ (C₁ + C₂ n + C₃ σ_g √(n T)) / (η T)`. -/
theorem stochAegdm_convergence_rate {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : ℕ → Ω → Ξ) {η μ c L σg σf a B Ginf fMin : ℝ}
    (hasp : IsStochasticSmoothObj f fStoch P ξ L σg σf) (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (ha : 0 < a) {θ₀ : EuclideanSpace ℝ (Fin n)} {T : ℕ} (hT : 1 ≤ T)
    (ha_stoch : ∀ t < T, ∀ ω,
      a ≤ fStoch (ξ t ω) (stochAegdmTraj fStoch η μ c θ₀ ξ t ω).theta + c)
    (hB_stoch : ∀ t < T, ∀ ω,
      fStoch (ξ t ω) (stochAegdmTraj fStoch η μ c θ₀ ξ t ω).theta + c ≤ B)
    (hg_bdd : ∀ t < T, ∀ ω,
      ‖gradient (fStoch (ξ t ω)) (stochAegdmTraj fStoch η μ c θ₀ ξ t ω).theta‖ ≤ Ginf)
    (hfMin : ∀ θ, fMin ≤ f θ) :
    (T : ℝ)⁻¹ * ∫ ω, minCoord (stochAegdmTraj fStoch η μ c θ₀ ξ T ω).energy *
        ∑ t ∈ Finset.range T,
          ‖gradient f (stochAegdmTraj fStoch η μ c θ₀ ξ t ω).theta‖ ^ 2 ∂P ≤
      (stochConvConstC1 (f θ₀) fMin B +
          stochConvConstC2 η μ L Ginf a B (f θ₀ + c) * (n : ℝ) +
          stochConvConstC3 μ η a B (f θ₀ + c) * σg * Real.sqrt ((n : ℝ) * (T : ℝ))) /
        (η * (T : ℝ)) := by
  have hσg_nn : 0 ≤ σg := hasp.σg_nonneg
  have hL : TauCeti.HasLipschitzGrad L f (gradient f) := hasp.hasLipschitzGrad
  have hξm : ∀ t, Measurable (ξ t) := hasp.measurable_sample
  have hindep : iIndepFun ξ P := hasp.iIndepFun
  have hf_unc : Measurable (Function.uncurry fStoch) := hasp.measurable_uncurry_fStoch
  have hg_unc : Measurable (Function.uncurry fun z θ ↦ gradient (fStoch z) θ) :=
    hasp.measurable_uncurry_gradient
  have h_omega : Nonempty Ω := by
    by_contra hne
    have he : IsEmpty Ω := not_nonempty_iff.mp hne
    have h1 := measure_univ (μ := P)
    rw [Set.univ_eq_empty_iff.mpr he, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := h_omega
  have ha0 : ∀ ω, a ≤ fStoch (ξ 0 ω) θ₀ + c := fun ω ↦ by
    simpa [stochAegdmTraj_zero, AEGDMState.init_theta] using ha_stoch 0 hT ω
  have hB0 : ∀ ω, fStoch (ξ 0 ω) θ₀ + c ≤ B := fun ω ↦ by
    simpa [stochAegdmTraj_zero, AEGDMState.init_theta] using hB_stoch 0 hT ω
  have hg0 : ∀ ω, ‖gradient (fStoch (ξ 0 ω)) θ₀‖ ≤ Ginf := fun ω ↦ by
    simpa [stochAegdmTraj_zero, AEGDMState.init_theta] using hg_bdd 0 hT ω
  have ha_le_B : a ≤ B := (ha0 ω₀).trans (hB0 ω₀)
  have hB_pos : 0 < B := ha.trans_le ha_le_B
  have ha_mean0 : a ≤ f θ₀ + c := by
    have hle : ∫ _ω, a ∂P ≤ ∫ ω, (fStoch (ξ 0 ω) θ₀ + c) ∂P :=
      integral_mono (integrable_const a) ((hasp.integrable_fStoch 0 θ₀).add (integrable_const c))
        ha0
    rw [integral_const, probReal_univ, one_smul,
      integral_add (hasp.integrable_fStoch 0 θ₀) (integrable_const c),
      hasp.integral_fStoch 0 θ₀, integral_const, probReal_univ, one_smul] at hle
    exact hle
  have hGinf_mean0 : ‖gradient f θ₀‖ ≤ Ginf :=
    (stochAegdm_gradient_norm_le_of_bound (P := P) hasp Ginf 0 θ₀ hg0).1
  have hGinf_nn : 0 ≤ Ginf := (norm_nonneg (gradient f θ₀)).trans hGinf_mean0
  have hf0c_pos : 0 < f θ₀ + c := ha.trans_le ha_mean0
  have h0_pos : ∀ ω, 0 < fStoch (ξ 0 ω) θ₀ + c := fun ω ↦ ha.trans_le (ha0 ω)
  have hfMin_le0 : fMin ≤ f θ₀ := hfMin θ₀
  let traj := stochAegdmTraj fStoch η μ c θ₀ ξ
  let r t ω i := (traj t ω).energy i
  let m t ω i := (traj t ω).momentum i
  let θ t ω := (traj t ω).theta
  let g t ω := gradient (fStoch (ξ t ω)) (θ t ω)
  have hθ_m : ∀ t, Measurable (θ t) := fun t ↦
    (measurable_stochAegdmTraj_theta hf_unc hg_unc η μ c θ₀ ξ t).mono (sampleSigma_le hξm t) le_rfl
  have hr_m : ∀ t, Measurable (fun ω ↦ (traj t ω).energy) := fun t ↦
    (measurable_stochAegdmTraj_energy hf_unc hg_unc η μ c θ₀ ξ t).mono
      (sampleSigma_le hξm (max t 1)) le_rfl
  have hm_m : ∀ t, Measurable (fun ω ↦ (traj t ω).momentum) := fun t ↦
    (measurable_stochAegdmTraj_momentum hf_unc hg_unc η μ c θ₀ ξ t).mono
      (sampleSigma_le hξm t) le_rfl
  have hg_m : ∀ t, Measurable (g t) := fun t ↦ by
    have hcomp : g t = (Function.uncurry fun z x ↦ gradient (fStoch z) x) ∘
        fun ω ↦ (ξ t ω, θ t ω) := rfl
    rw [hcomp]
    exact hg_unc.comp ((hξm t).prodMk (hθ_m t))
  have hf_m : ∀ t, Measurable (fun ω ↦ f (θ t ω)) := fun t ↦
    hL.continuous.measurable.comp (hθ_m t)
  have hGinf_mean_ae : ∀ t < T, ∀ᵐ ω ∂P, ‖gradient f (θ t ω)‖ ≤ Ginf := fun t ht ↦
    stochAegdm_norm_gradient_le_ae hasp le_rfl
      (measurable_stochAegdmTraj_theta hf_unc hg_unc η μ c θ₀ ξ t) (hg_bdd t ht)
  have hGinf_all_ae : ∀ᵐ ω ∂P, ∀ t ∈ Finset.range T, ‖gradient f (θ t ω)‖ ≤ Ginf := by
    rw [eventually_all_finset]
    exact fun t ht ↦ hGinf_mean_ae t (Finset.mem_range.mp ht)
  have hr_le_B : ∀ t ω i, r t ω i ≤ Real.sqrt B := fun t ω i ↦
    (stochAegdmTraj_energy_antitone fStoch hη.le μ c ξ (h0_pos ω) i (Nat.zero_le t)).trans
      (Real.sqrt_le_sqrt (hB0 ω))
  have hr_pos : ∀ t ω i, 0 < r t ω i := fun t ω i ↦
    stochAegdmTraj_energy_pos fStoch hη.le μ c ξ (h0_pos ω) t i
  have hstep_le : ∀ t < T, ∀ ω i,
      stochStepScale fStoch η μ c θ₀ ξ t ω i ≤ η / Real.sqrt a * Real.sqrt B := by
    intro t ht ω i
    cases t with
    | zero =>
      rw [stochStepScale_zero]
      have h1 : 1 ≤ Real.sqrt B / Real.sqrt a := by
        rw [one_le_div (Real.sqrt_pos.mpr ha)]
        exact Real.sqrt_le_sqrt ha_le_B
      calc η = η * 1 := (mul_one η).symm
        _ ≤ η * (Real.sqrt B / Real.sqrt a) := mul_le_mul_of_nonneg_left h1 hη.le
        _ = η / Real.sqrt a * Real.sqrt B := by ring
    | succ k =>
      rw [stochStepScale_succ]
      have hden : η / Real.sqrt (fStoch (ξ k ω) (θ k ω) + c) ≤ η / Real.sqrt a :=
        div_le_div_of_nonneg_left hη.le (Real.sqrt_pos.mpr ha)
          (Real.sqrt_le_sqrt (ha_stoch k (Nat.lt_of_succ_lt ht) ω))
      exact mul_le_mul hden (hr_le_B (k + 1) ω i) (hr_pos (k + 1) ω i).le (by positivity)
  have hstep_nn : ∀ t ω i, 0 ≤ stochStepScale fStoch η μ c θ₀ ξ t ω i := by
    intro t ω i
    cases t with
    | zero => rw [stochStepScale_zero]; exact hη.le
    | succ k =>
      rw [stochStepScale_succ]
      exact mul_nonneg (div_nonneg hη.le (Real.sqrt_nonneg _)) (hr_pos (k + 1) ω i).le
  have hstep_m : ∀ t i, Measurable (fun ω ↦ stochStepScale fStoch η μ c θ₀ ξ t ω i) := fun t i ↦
    (measurable_stochStepScale hf_unc hg_unc η μ c θ₀ ξ t i).mono (sampleSigma_le hξm t) le_rfl
  have hm_bdd : ∀ t ≤ T, ∀ ω i, |m t ω i| ≤ (t : ℝ) * (Ginf / (2 * Real.sqrt a)) := by
    intro t ht ω i
    induction t with
    | zero => simp [m, traj]
    | succ k ih =>
      have hk_lt : k < T := Nat.lt_of_succ_le ht
      have hm_s : m (k + 1) ω i = μ * m k ω i + transformedGrad (fStoch (ξ k ω)) c (θ k ω) i := by
        simp [m, θ, traj, stochAegdmTraj_succ, aegdmStep_momentum]
      have hv_bd : |transformedGrad (fStoch (ξ k ω)) c (θ k ω) i| ≤ Ginf / (2 * Real.sqrt a) := by
        rw [transformedGrad_apply, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
          abs_of_pos (Real.sqrt_pos.mpr (ha.trans_le (ha_stoch k hk_lt ω)))]
        have hg_bd : |g k ω i| ≤ Ginf :=
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g k ω) i :
            |g k ω i| ≤ ‖g k ω‖).trans (hg_bdd k hk_lt ω)
        exact div_le_div₀ (by positivity) hg_bd (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ha_stoch k hk_lt ω)) two_pos.le)
      calc |m (k + 1) ω i|
          = |μ * m k ω i + transformedGrad (fStoch (ξ k ω)) c (θ k ω) i| := by rw [hm_s]
        _ ≤ |μ * m k ω i| + |transformedGrad (fStoch (ξ k ω)) c (θ k ω) i| := abs_add_le _ _
        _ = μ * |m k ω i| + |transformedGrad (fStoch (ξ k ω)) c (θ k ω) i| := by
            rw [abs_mul, abs_of_nonneg hμ0]
        _ ≤ 1 * ((k : ℝ) * (Ginf / (2 * Real.sqrt a))) + Ginf / (2 * Real.sqrt a) :=
            add_le_add (mul_le_mul hμ1.le (ih hk_lt.le) (abs_nonneg _) zero_le_one) hv_bd
        _ = ((k + 1 : ℕ) : ℝ) * (Ginf / (2 * Real.sqrt a)) := by push_cast; ring
  -- Bound `‖θ T ω - θ₀‖` uniformly via Cauchy–Schwarz and Theorem 4.1(i):
  have hθT_dist_sq : ∀ ω, ‖θ T ω - θ₀‖ ^ 2 ≤
      (T : ℝ) * (2 * η * (n : ℝ) / (1 - μ) ^ 2 * B) := fun ω ↦ by
    have htel : θ T ω - θ₀ = ∑ t ∈ Finset.range T, (θ (t + 1) ω - θ t ω) := by
      have hsub := Finset.sum_range_sub (fun t ↦ θ t ω) T
      simpa [θ, traj, stochAegdmTraj_zero, AEGDMState.init_theta] using hsub.symm
    have hnorm : ‖θ T ω - θ₀‖ ≤ ∑ t ∈ Finset.range T, ‖θ (t + 1) ω - θ t ω‖ := by
      rw [htel]
      exact norm_sum_le _ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T) (fun _ ↦ (1 : ℝ))
      (fun t ↦ ‖θ (t + 1) ω - θ t ω‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at hcs
    have hstep_sum := (aegdm_step_sq_sum_le (fun s x ↦ fStoch (ξ s ω) x) hη hμ0 hμ1 c
      (h0_pos ω) T).trans (mul_le_mul_of_nonneg_left (hB0 ω) (by positivity))
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hstep_sum (Nat.cast_nonneg T)))
  -- Establish all integrabilities on `P` via boundedness (or a.e. boundedness) + measurability:
  have hint_fT : Integrable (fun ω ↦ f (θ T ω)) P := by
    set R := Real.sqrt ((T : ℝ) * (2 * η * (n : ℝ) / (1 - μ) ^ 2 * B))
    refine integrable_of_measurable_norm_le (hf_m T)
      (C := |f θ₀| + Ginf * R + L / 2 * R ^ 2) fun ω ↦ ?_
    have hdist : ‖θ T ω - θ₀‖ ≤ R := Real.le_sqrt_of_sq_le (hθT_dist_sq ω)
    have hdist_sq : ‖θ T ω - θ₀‖ ^ 2 ≤ R ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      exact hθT_dist_sq ω
    have hsand := hL.abs_sub_sub_inner_le θ₀ (θ T ω)
    have hip : |⟪gradient f θ₀, θ T ω - θ₀⟫| ≤ Ginf * R :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hGinf_mean0 hdist (norm_nonneg _) hGinf_nn)
    have hdiff : |f (θ T ω) - f θ₀| ≤ Ginf * R + L / 2 * R ^ 2 := by
      have h1 : |f (θ T ω) - f θ₀| ≤
          |f (θ T ω) - f θ₀ - ⟪gradient f θ₀, θ T ω - θ₀⟫| + |⟪gradient f θ₀, θ T ω - θ₀⟫| := by
        simpa [sub_add_cancel] using abs_add_le
          (f (θ T ω) - f θ₀ - ⟪gradient f θ₀, θ T ω - θ₀⟫) ⟪gradient f θ₀, θ T ω - θ₀⟫
      have h2 : L / 2 * ‖θ T ω - θ₀‖ ^ 2 ≤ L / 2 * R ^ 2 :=
        mul_le_mul_of_nonneg_left hdist_sq (div_nonneg hL.nonneg two_pos.le)
      linarith
    rw [Real.norm_eq_abs]
    have h3 : |f (θ T ω)| ≤ |f θ₀| + |f (θ T ω) - f θ₀| := by
      simpa [add_sub_cancel] using abs_add_le (f θ₀) (f (θ T ω) - f θ₀)
    linarith
  have hint_inner_g : ∀ t < T, Integrable (fun ω ↦ ∑ i : Fin n,
      stochStepScale fStoch η μ c θ₀ ξ t ω i * gradient f (θ t ω) i * g t ω i) P := fun t ht ↦ by
    have hm_int : Measurable (fun ω ↦ ∑ i : Fin n,
        stochStepScale fStoch η μ c θ₀ ξ t ω i * gradient f (θ t ω) i * g t ω i) := by
      refine Finset.measurable_sum _ fun i _ ↦ ?_
      have hgfi : Measurable (fun ω ↦ gradient f (θ t ω) i) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp
          hL.continuous_grad.measurable).comp (hθ_m t)
      have hgi : Measurable (fun ω ↦ g t ω i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hg_m t)
      exact ((hstep_m t i).mul hgfi).mul hgi
    refine (MemLp.of_bound hm_int.aestronglyMeasurable
      ((n : ℝ) * ((η / Real.sqrt a * Real.sqrt B) * Ginf * Ginf)) ?_).integrable le_rfl
    filter_upwards [hGinf_mean_ae t ht] with ω hGm
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin n, |stochStepScale fStoch η μ c θ₀ ξ t ω i * gradient f (θ t ω) i * g t ω i|
        ≤ ∑ _i : Fin n, ((η / Real.sqrt a * Real.sqrt B) * Ginf * Ginf) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hstep_nn t ω i)]
          have hg1 : |gradient f (θ t ω) i| ≤ Ginf :=
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient f (θ t ω)) i :
              |gradient f (θ t ω) i| ≤ ‖gradient f (θ t ω)‖).trans hGm
          have hg2 : |g t ω i| ≤ Ginf :=
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g t ω) i :
              |g t ω i| ≤ ‖g t ω‖).trans (hg_bdd t ht ω)
          exact mul_le_mul (mul_le_mul (hstep_le t ht ω i) hg1 (abs_nonneg _) (by positivity))
            hg2 (abs_nonneg _) (by positivity)
      _ = (n : ℝ) * ((η / Real.sqrt a * Real.sqrt B) * Ginf * Ginf) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hint_inner_det : ∀ t < T, Integrable (fun ω ↦ ∑ i : Fin n,
      stochStepScale fStoch η μ c θ₀ ξ t ω i * (gradient f (θ t ω) i) ^ 2) P := fun t ht ↦ by
    have hm_int : Measurable (fun ω ↦ ∑ i : Fin n,
        stochStepScale fStoch η μ c θ₀ ξ t ω i * (gradient f (θ t ω) i) ^ 2) := by
      refine Finset.measurable_sum _ fun i _ ↦ ?_
      have hgfi : Measurable (fun ω ↦ gradient f (θ t ω) i) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp
          hL.continuous_grad.measurable).comp (hθ_m t)
      exact (hstep_m t i).mul (hgfi.pow_const 2)
    refine (MemLp.of_bound hm_int.aestronglyMeasurable
      ((n : ℝ) * ((η / Real.sqrt a * Real.sqrt B) * Ginf ^ 2)) ?_).integrable le_rfl
    filter_upwards [hGinf_mean_ae t ht] with ω hGm
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hstep_nn t ω i) (sq_nonneg _))]
    calc ∑ i : Fin n, stochStepScale fStoch η μ c θ₀ ξ t ω i * (gradient f (θ t ω) i) ^ 2
        ≤ ∑ _i : Fin n, ((η / Real.sqrt a * Real.sqrt B) * Ginf ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hg1 : |gradient f (θ t ω) i| ≤ Ginf :=
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient f (θ t ω)) i :
              |gradient f (θ t ω) i| ≤ ‖gradient f (θ t ω)‖).trans hGm
          have hgsq : (gradient f (θ t ω) i) ^ 2 ≤ Ginf ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hg1 2
          exact mul_le_mul (hstep_le t ht ω i) hgsq (sq_nonneg _) (by positivity)
      _ = (n : ℝ) * ((η / Real.sqrt a * Real.sqrt B) * Ginf ^ 2) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  -- Pathwise sum over t < T and expectation of each RHS term:
  have hint_r_sum : Integrable (fun ω ↦ ∑ i : Fin n, (r 0 ω i - r T ω i)) P := by
    have hm_int : Measurable (fun ω ↦ ∑ i : Fin n, (r 0 ω i - r T ω i)) := by
      refine Finset.measurable_sum _ fun i _ ↦ ?_
      exact ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hr_m 0)).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hr_m T))
    refine integrable_of_measurable_norm_le hm_int (C := (n : ℝ) * Real.sqrt B) fun ω ↦ ?_
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr
      (stochAegdmTraj_energy_antitone fStoch hη.le μ c ξ (h0_pos ω) i (Nat.zero_le T)))]
    calc ∑ i : Fin n, (r 0 ω i - r T ω i)
        ≤ ∑ _i : Fin n, Real.sqrt B := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          linarith [hr_le_B 0 ω i, (hr_pos T ω i).le]
      _ = (n : ℝ) * Real.sqrt B := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hint_rg : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ∑ i : Fin n,
      r (t + 1) ω i * (g t ω i) ^ 2) P := by
    have hm_int : Measurable (fun ω ↦ ∑ t ∈ Finset.range T, ∑ i : Fin n,
        r (t + 1) ω i * (g t ω i) ^ 2) := by
      refine Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun i _ ↦ ?_
      exact ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hr_m (t + 1))).mul
        (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hg_m t)).pow_const 2)
    refine integrable_of_measurable_norm_le hm_int
      (C := (T : ℝ) * ((n : ℝ) * (Real.sqrt B * Ginf ^ 2))) fun ω ↦ ?_
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hr_pos (t + 1) ω i).le (sq_nonneg _))]
    calc ∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) ω i * (g t ω i) ^ 2
        ≤ ∑ _t ∈ Finset.range T, ∑ _i : Fin n, (Real.sqrt B * Ginf ^ 2) := by
          refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun i _ ↦ ?_
          have hg2 : (g t ω i) ^ 2 ≤ Ginf ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g t ω) i :
                |g t ω i| ≤ ‖g t ω‖).trans (hg_bdd t (Finset.mem_range.mp ht) ω)) 2
          exact mul_le_mul (hr_le_B (t + 1) ω i) hg2 (sq_nonneg _) (Real.sqrt_nonneg _)
      _ = (T : ℝ) * ((n : ℝ) * (Real.sqrt B * Ginf ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hint_rm : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ∑ i : Fin n,
      r (t + 1) ω i * (m t ω i) ^ 2) P := by
    have hm_int : Measurable (fun ω ↦ ∑ t ∈ Finset.range T, ∑ i : Fin n,
        r (t + 1) ω i * (m t ω i) ^ 2) := by
      refine Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun i _ ↦ ?_
      exact ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hr_m (t + 1))).mul
        (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hm_m t)).pow_const 2)
    refine integrable_of_measurable_norm_le hm_int
      (C := (T : ℝ) * ((n : ℝ) * (Real.sqrt B * ((T : ℝ) * (Ginf / (2 * Real.sqrt a))) ^ 2)))
      fun ω ↦ ?_
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hr_pos (t + 1) ω i).le (sq_nonneg _))]
    calc ∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) ω i * (m t ω i) ^ 2
        ≤ ∑ _t ∈ Finset.range T,
            ∑ _i : Fin n, (Real.sqrt B * ((T : ℝ) * (Ginf / (2 * Real.sqrt a))) ^ 2) := by
          refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun i _ ↦ ?_
          have ht_lt : t < T := Finset.mem_range.mp ht
          have htk : (t : ℝ) ≤ T := Nat.cast_le.mpr ht_lt.le
          have hm1 : |m t ω i| ≤ (T : ℝ) * (Ginf / (2 * Real.sqrt a)) :=
            (hm_bdd t ht_lt.le ω i).trans (mul_le_mul_of_nonneg_right htk (by positivity))
          have hmsq : (m t ω i) ^ 2 ≤ ((T : ℝ) * (Ginf / (2 * Real.sqrt a))) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hm1 2
          exact mul_le_mul (hr_le_B (t + 1) ω i) hmsq (sq_nonneg _) (Real.sqrt_nonneg _)
      _ = (T : ℝ) * ((n : ℝ) * (Real.sqrt B * ((T : ℝ) * (Ginf / (2 * Real.sqrt a))) ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hint_rg_sq : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ∑ i : Fin n,
      (r (t + 1) ω i * g t ω i) ^ 2) P := by
    refine (hint_rg.const_mul (Real.sqrt B)).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · refine (Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun i _ ↦ ?_
        ).aestronglyMeasurable
      exact (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hr_m (t + 1))).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hg_m t))).pow_const 2
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq : (r (t + 1) ω i * g t ω i) ^ 2 =
          r (t + 1) ω i * (r (t + 1) ω i * (g t ω i) ^ 2) := by
        ring
      rw [hsq]
      exact mul_le_mul_of_nonneg_right (hr_le_B (t + 1) ω i)
        (mul_nonneg (hr_pos (t + 1) ω i).le (sq_nonneg _))
  have hint_rm_sq : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ∑ i : Fin n,
      (r (t + 1) ω i * m t ω i) ^ 2) P := by
    refine (hint_rm.const_mul (Real.sqrt B)).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · refine (Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun i _ ↦ ?_
        ).aestronglyMeasurable
      exact (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hr_m (t + 1))).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hm_m t))).pow_const 2
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq : (r (t + 1) ω i * m t ω i) ^ 2 =
          r (t + 1) ω i * (r (t + 1) ω i * (m t ω i) ^ 2) := by
        ring
      rw [hsq]
      exact mul_le_mul_of_nonneg_right (hr_le_B (t + 1) ω i)
        (mul_nonneg (hr_pos (t + 1) ω i).le (sq_nonneg _))
  have hint_noise1 : Integrable (fun ω ↦ ∑ t ∈ Finset.range T,
      |∑ i : Fin n, (gradient f (θ t ω) i - g t ω i) * (r (t + 1) ω i * g t ω i)|) P := by
    have hm_int : Measurable (fun ω ↦ ∑ t ∈ Finset.range T,
        |∑ i : Fin n, (gradient f (θ t ω) i - g t ω i) * (r (t + 1) ω i * g t ω i)|) := by
      refine Finset.measurable_sum _ fun t _ ↦ continuous_abs.measurable.comp ?_
      refine Finset.measurable_sum _ fun i _ ↦ ?_
      have hgfi : Measurable (fun ω ↦ gradient f (θ t ω) i) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp
          hL.continuous_grad.measurable).comp (hθ_m t)
      have hgi : Measurable (fun ω ↦ g t ω i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hg_m t)
      have hri : Measurable (fun ω ↦ r (t + 1) ω i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hr_m (t + 1))
      exact (hgfi.sub hgi).mul (hri.mul hgi)
    refine (MemLp.of_bound hm_int.aestronglyMeasurable
      ((T : ℝ) * ((n : ℝ) * ((2 * Ginf) * (Real.sqrt B * Ginf)))) ?_).integrable le_rfl
    filter_upwards [hGinf_all_ae] with ω hGall
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    calc ∑ t ∈ Finset.range T,
          |∑ i : Fin n, (gradient f (θ t ω) i - g t ω i) * (r (t + 1) ω i * g t ω i)|
        ≤ ∑ _t ∈ Finset.range T, ((n : ℝ) * ((2 * Ginf) * (Real.sqrt B * Ginf))) := by
          refine Finset.sum_le_sum fun t ht ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ i : Fin n, |(gradient f (θ t ω) i - g t ω i) * (r (t + 1) ω i * g t ω i)|
              ≤ ∑ _i : Fin n, ((2 * Ginf) * (Real.sqrt B * Ginf)) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [abs_mul, abs_mul, abs_of_nonneg (hr_pos (t + 1) ω i).le]
                have hg1 : |gradient f (θ t ω) i| ≤ Ginf :=
                  (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient f (θ t ω)) i :
                    |gradient f (θ t ω) i| ≤ ‖gradient f (θ t ω)‖).trans (hGall t ht)
                have hg2 : |g t ω i| ≤ Ginf :=
                  (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g t ω) i :
                    |g t ω i| ≤ ‖g t ω‖).trans (hg_bdd t (Finset.mem_range.mp ht) ω)
                have hd : |gradient f (θ t ω) i - g t ω i| ≤ 2 * Ginf :=
                  (abs_sub _ _).trans (by linarith)
                exact mul_le_mul hd (mul_le_mul (hr_le_B (t + 1) ω i) hg2 (abs_nonneg _)
                  (Real.sqrt_nonneg _)) (mul_nonneg (hr_pos (t + 1) ω i).le (abs_nonneg _))
                  (by positivity)
            _ = (n : ℝ) * ((2 * Ginf) * (Real.sqrt B * Ginf)) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = (T : ℝ) * ((n : ℝ) * ((2 * Ginf) * (Real.sqrt B * Ginf))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hint_noise2 : Integrable (fun ω ↦ ∑ t ∈ Finset.range T,
      |∑ i : Fin n, (g t ω i - gradient f (θ t ω) i) * (r (t + 1) ω i * m t ω i)|) P := by
    have hm_int : Measurable (fun ω ↦ ∑ t ∈ Finset.range T,
        |∑ i : Fin n, (g t ω i - gradient f (θ t ω) i) * (r (t + 1) ω i * m t ω i)|) := by
      refine Finset.measurable_sum _ fun t _ ↦ continuous_abs.measurable.comp ?_
      refine Finset.measurable_sum _ fun i _ ↦ ?_
      have hgfi : Measurable (fun ω ↦ gradient f (θ t ω) i) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp
          hL.continuous_grad.measurable).comp (hθ_m t)
      have hgi : Measurable (fun ω ↦ g t ω i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hg_m t)
      have hri : Measurable (fun ω ↦ r (t + 1) ω i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hr_m (t + 1))
      have hmi : Measurable (fun ω ↦ m t ω i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hm_m t)
      exact (hgi.sub hgfi).mul (hri.mul hmi)
    refine (MemLp.of_bound hm_int.aestronglyMeasurable
      ((T : ℝ) * ((n : ℝ) * ((2 * Ginf) *
        (Real.sqrt B * ((T : ℝ) * (Ginf / (2 * Real.sqrt a))))))) ?_).integrable le_rfl
    filter_upwards [hGinf_all_ae] with ω hGall
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    calc ∑ t ∈ Finset.range T,
          |∑ i : Fin n, (g t ω i - gradient f (θ t ω) i) * (r (t + 1) ω i * m t ω i)|
        ≤ ∑ _t ∈ Finset.range T, ((n : ℝ) * ((2 * Ginf) *
            (Real.sqrt B * ((T : ℝ) * (Ginf / (2 * Real.sqrt a)))))) := by
          refine Finset.sum_le_sum fun t ht ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ i : Fin n, |(g t ω i - gradient f (θ t ω) i) * (r (t + 1) ω i * m t ω i)|
              ≤ ∑ _i : Fin n, ((2 * Ginf) *
                  (Real.sqrt B * ((T : ℝ) * (Ginf / (2 * Real.sqrt a))))) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [abs_mul, abs_mul, abs_of_nonneg (hr_pos (t + 1) ω i).le]
                have ht_lt : t < T := Finset.mem_range.mp ht
                have hg1 : |gradient f (θ t ω) i| ≤ Ginf :=
                  (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient f (θ t ω)) i :
                    |gradient f (θ t ω) i| ≤ ‖gradient f (θ t ω)‖).trans (hGall t ht)
                have hg2 : |g t ω i| ≤ Ginf :=
                  (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g t ω) i :
                    |g t ω i| ≤ ‖g t ω‖).trans (hg_bdd t ht_lt ω)
                have hd : |g t ω i - gradient f (θ t ω) i| ≤ 2 * Ginf :=
                  (abs_sub _ _).trans (by linarith)
                have htk : (t : ℝ) ≤ T := Nat.cast_le.mpr ht_lt.le
                have hm1 : |m t ω i| ≤ (T : ℝ) * (Ginf / (2 * Real.sqrt a)) :=
                  (hm_bdd t ht_lt.le ω i).trans (mul_le_mul_of_nonneg_right htk (by positivity))
                exact mul_le_mul hd (mul_le_mul (hr_le_B (t + 1) ω i) hm1 (abs_nonneg _)
                  (Real.sqrt_nonneg _)) (mul_nonneg (hr_pos (t + 1) ω i).le (abs_nonneg _))
                  (by positivity)
            _ = (n : ℝ) * ((2 * Ginf) *
                  (Real.sqrt B * ((T : ℝ) * (Ginf / (2 * Real.sqrt a))))) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = (T : ℝ) * ((n : ℝ) * ((2 * Ginf) *
            (Real.sqrt B * ((T : ℝ) * (Ginf / (2 * Real.sqrt a)))))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hint_step_sq : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ‖θ (t + 1) ω - θ t ω‖ ^ 2) P := by
    refine integrable_finsetSum _ fun t _ ↦ ?_
    have hm_t : Measurable (fun ω ↦ ‖θ (t + 1) ω - θ t ω‖ ^ 2) :=
      (((hθ_m (t + 1)).sub (hθ_m t)).norm).pow_const 2
    refine integrable_of_measurable_norm_le hm_t
      (C := 2 * η * (n : ℝ) / (1 - μ) ^ 2 * B) fun ω ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsum := aegdm_step_sq_sum_le (fun s x ↦ fStoch (ξ s ω) x) hη hμ0 hμ1 c (h0_pos ω) (t + 1)
    have hterm : ‖θ (t + 1) ω - θ t ω‖ ^ 2 ≤ ∑ s ∈ Finset.range (t + 1),
        ‖θ (s + 1) ω - θ s ω‖ ^ 2 :=
      Finset.single_le_sum (f := fun s ↦ ‖θ (s + 1) ω - θ s ω‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self t))
    exact (hterm.trans hsum).trans (mul_le_mul_of_nonneg_left (hB0 ω) (by positivity))
  -- Pathwise a.e. sum inequality:
  have hpath_sum : ∀ᵐ ω ∂P,
      ∑ t ∈ Finset.range T, ∑ i : Fin n,
          stochStepScale fStoch η μ c θ₀ ξ t ω i * gradient f (θ t ω) i * g t ω i ≤
        (f θ₀ - f (θ T ω)) +
          (η * Ginf ^ 2 / Real.sqrt a) * ∑ i : Fin n, (r 0 ω i - r T ω i) +
          (2 * η / Real.sqrt a + μ * η) *
            ∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) ω i * (g t ω i) ^ 2 +
          (μ * η) * ∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) ω i * (m t ω i) ^ 2 +
          (2 * η / Real.sqrt a) * ∑ t ∈ Finset.range T,
            |∑ i : Fin n, (gradient f (θ t ω) i - g t ω i) * (r (t + 1) ω i * g t ω i)| +
          (2 * μ * η) * ∑ t ∈ Finset.range T,
            |∑ i : Fin n, (g t ω i - gradient f (θ t ω) i) * (r (t + 1) ω i * m t ω i)| +
          (L / 2) * ∑ t ∈ Finset.range T, ‖θ (t + 1) ω - θ t ω‖ ^ 2 := by
    filter_upwards [hGinf_all_ae] with ω hGall
    have h0 := Finset.sum_le_sum (s := Finset.range T) fun t ht ↦
      stochAegdm_pathwise_step_bound (ξ := ξ) hL hη hμ0 ha θ₀ ω t (hGall t ht)
        (fun s hs ↦ ha_stoch s (Nat.lt_of_le_of_lt hs (Finset.mem_range.mp ht)) ω)
        (hg_bdd t (Finset.mem_range.mp ht) ω)
    have htel_f : ∑ t ∈ Finset.range T, (f (θ t ω) - f (θ (t + 1) ω)) = f θ₀ - f (θ T ω) := by
      rw [Finset.sum_range_sub' (fun t ↦ f (θ t ω)) T]
      simp [θ, traj]
    have htel_r : ∑ t ∈ Finset.range T, ∑ i : Fin n, (r t ω i - r (t + 1) ω i) =
        ∑ i : Fin n, (r 0 ω i - r T ω i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_range_sub' (fun t ↦ r t ω i) T
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h0
    rw [htel_f, htel_r] at h0
    exact h0
  -- Integrate pathwise sum:
  let F1 : Ω → ℝ := fun ω ↦ f θ₀ - f (θ T ω)
  let F2 : Ω → ℝ := fun ω ↦ (η * Ginf ^ 2 / Real.sqrt a) * ∑ i : Fin n, (r 0 ω i - r T ω i)
  let F3 : Ω → ℝ := fun ω ↦ (2 * η / Real.sqrt a + μ * η) *
    ∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) ω i * (g t ω i) ^ 2
  let F4 : Ω → ℝ := fun ω ↦ (μ * η) *
    ∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) ω i * (m t ω i) ^ 2
  let F5 : Ω → ℝ := fun ω ↦ (2 * η / Real.sqrt a) * ∑ t ∈ Finset.range T,
    |∑ i : Fin n, (gradient f (θ t ω) i - g t ω i) * (r (t + 1) ω i * g t ω i)|
  let F6 : Ω → ℝ := fun ω ↦ (2 * μ * η) * ∑ t ∈ Finset.range T,
    |∑ i : Fin n, (g t ω i - gradient f (θ t ω) i) * (r (t + 1) ω i * m t ω i)|
  let F7 : Ω → ℝ := fun ω ↦ (L / 2) * ∑ t ∈ Finset.range T, ‖θ (t + 1) ω - θ t ω‖ ^ 2
  have hint_t1 : Integrable F1 P := (integrable_const (f θ₀)).sub hint_fT
  have hint_t2 : Integrable F2 P := hint_r_sum.const_mul _
  have hint_t3 : Integrable F3 P := hint_rg.const_mul _
  have hint_t4 : Integrable F4 P := hint_rm.const_mul _
  have hint_t5 : Integrable F5 P := hint_noise1.const_mul _
  have hint_t6 : Integrable F6 P := hint_noise2.const_mul _
  have hint_t7 : Integrable F7 P := hint_step_sq.const_mul _
  have hRHS_int : Integrable (F1 + F2 + F3 + F4 + F5 + F6 + F7) P :=
    (((((hint_t1.add hint_t2).add hint_t3).add hint_t4).add hint_t5).add hint_t6).add hint_t7
  have hint_mono := integral_mono_ae
    (integrable_finsetSum _ fun t ht ↦ hint_inner_g t (Finset.mem_range.mp ht)) hRHS_int hpath_sum
  rw [integral_finsetSum _ fun t ht ↦ hint_inner_g t (Finset.mem_range.mp ht)] at hint_mono
  have hLHS_freeze : ∑ t ∈ Finset.range T, ∫ ω, ∑ i : Fin n,
        stochStepScale fStoch η μ c θ₀ ξ t ω i * gradient f (θ t ω) i * g t ω i ∂P =
      ∫ ω, ∑ t ∈ Finset.range T, ∑ i : Fin n,
        stochStepScale fStoch η μ c θ₀ ξ t ω i * (gradient f (θ t ω) i) ^ 2 ∂P := by
    have h1 : ∀ t ∈ Finset.range T, ∫ ω, ∑ i : Fin n,
          stochStepScale fStoch η μ c θ₀ ξ t ω i * gradient f (θ t ω) i * g t ω i ∂P =
        ∫ ω, ∑ i : Fin n,
          stochStepScale fStoch η μ c θ₀ ξ t ω i * (gradient f (θ t ω) i) ^ 2 ∂P :=
      fun t ht ↦ integral_stochStepScale_inner_eq hasp θ₀ t
        (hint_inner_g t (Finset.mem_range.mp ht))
    rw [Finset.sum_congr rfl h1,
      ← integral_finsetSum _ fun t ht ↦ hint_inner_det t (Finset.mem_range.mp ht)]
  have hRHS_eq : ∫ ω, (F1 + F2 + F3 + F4 + F5 + F6 + F7) ω ∂P =
      (f θ₀ - ∫ ω, f (θ T ω) ∂P) +
        (η * Ginf ^ 2 / Real.sqrt a) * ∫ ω, ∑ i : Fin n, (r 0 ω i - r T ω i) ∂P +
        (2 * η / Real.sqrt a + μ * η) *
          ∫ ω, ∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) ω i * (g t ω i) ^ 2 ∂P +
        (μ * η) *
          ∫ ω, ∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) ω i * (m t ω i) ^ 2 ∂P +
        (2 * η / Real.sqrt a) * ∫ ω, ∑ t ∈ Finset.range T,
          |∑ i : Fin n, (gradient f (θ t ω) i - g t ω i) * (r (t + 1) ω i * g t ω i)| ∂P +
        (2 * μ * η) * ∫ ω, ∑ t ∈ Finset.range T,
          |∑ i : Fin n, (g t ω i - gradient f (θ t ω) i) * (r (t + 1) ω i * m t ω i)| ∂P +
        (L / 2) * ∫ ω, ∑ t ∈ Finset.range T, ‖θ (t + 1) ω - θ t ω‖ ^ 2 ∂P := by
    have hadd : ∀ {A B : Ω → ℝ}, Integrable A P → Integrable B P →
        ∫ ω, (A + B) ω ∂P = ∫ ω, A ω ∂P + ∫ ω, B ω ∂P :=
      fun hA hB ↦ integral_add hA hB
    rw [hadd (((((hint_t1.add hint_t2).add hint_t3).add hint_t4).add hint_t5).add hint_t6) hint_t7,
      hadd ((((hint_t1.add hint_t2).add hint_t3).add hint_t4).add hint_t5) hint_t6,
      hadd (((hint_t1.add hint_t2).add hint_t3).add hint_t4) hint_t5,
      hadd ((hint_t1.add hint_t2).add hint_t3) hint_t4,
      hadd (hint_t1.add hint_t2) hint_t3,
      hadd hint_t1 hint_t2]
    dsimp [F1, F2, F3, F4, F5, F6, F7]
    rw [integral_sub (integrable_const (f θ₀)) hint_fT, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
  have hint_main : ∫ ω, ∑ t ∈ Finset.range T, ∑ i : Fin n,
        stochStepScale fStoch η μ c θ₀ ξ t ω i * (gradient f (θ t ω) i) ^ 2 ∂P ≤
      (f θ₀ - ∫ ω, f (θ T ω) ∂P) +
        (η * Ginf ^ 2 / Real.sqrt a) * ∫ ω, ∑ i : Fin n, (r 0 ω i - r T ω i) ∂P +
        (2 * η / Real.sqrt a + μ * η) *
          ∫ ω, ∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) ω i * (g t ω i) ^ 2 ∂P +
        (μ * η) *
          ∫ ω, ∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) ω i * (m t ω i) ^ 2 ∂P +
        (2 * η / Real.sqrt a) * ∫ ω, ∑ t ∈ Finset.range T,
          |∑ i : Fin n, (gradient f (θ t ω) i - g t ω i) * (r (t + 1) ω i * g t ω i)| ∂P +
        (2 * μ * η) * ∫ ω, ∑ t ∈ Finset.range T,
          |∑ i : Fin n, (g t ω i - gradient f (θ t ω) i) * (r (t + 1) ω i * m t ω i)| ∂P +
        (L / 2) * ∫ ω, ∑ t ∈ Finset.range T, ‖θ (t + 1) ω - θ t ω‖ ^ 2 ∂P := by
    rw [← hLHS_freeze, ← hRHS_eq]
    exact hint_mono
  -- Bound each of the 7 expectation terms on the RHS:
  have hF0_int_le : ∫ ω, Real.sqrt (fStoch (ξ 0 ω) θ₀ + c) ∂P ≤ Real.sqrt (f θ₀ + c) := by
    have hF0_det : Integrable (fun ω ↦ Real.sqrt (f θ₀ + c)) P := integrable_const _
    have hf0_pt : Integrable (fun ω ↦ fStoch (ξ 0 ω) θ₀) P := hasp.integrable_fStoch 0 θ₀
    have hle := stochAegdm_integral_sqrt_le (P := P) hasp (k := 0) (t := 0) le_rfl
      (measurable_const : Measurable[sampleSigma ξ 0] fun _ ↦ θ₀)
      (fun ω ↦ (h0_pos ω).le) hf0_pt hF0_det
    simpa only [integral_const, probReal_univ, one_smul] using hle
  have hF0_sq_int_eq : ∫ ω, (Real.sqrt (fStoch (ξ 0 ω) θ₀ + c)) ^ 2 ∂P = f θ₀ + c := by
    have hsq := stochAegdm_integral_sqrt_sq_eq (P := P) hasp (k := 0) (t := 0) le_rfl
      (measurable_const : Measurable[sampleSigma ξ 0] fun _ ↦ θ₀)
      (fun ω ↦ (h0_pos ω).le) (hasp.integrable_fStoch 0 θ₀)
    simpa only [integral_const, probReal_univ, one_smul] using hsq
  -- Pathwise bounds for terms 3, 4 and second-moment bounds:
  have hps : ∀ ω,
      (∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) ω i * (g t ω i) ^ 2 ≤
          2 * (n : ℝ) * B * Real.sqrt (fStoch (ξ 0 ω) θ₀ + c) / η) ∧
        (∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) ω i * (m t ω i) ^ 2 ≤
          (n : ℝ) * Real.sqrt (fStoch (ξ 0 ω) θ₀ + c) / (2 * η * (1 - μ) ^ 2)) ∧
        (∑ t ∈ Finset.range T, ∑ i : Fin n, (r (t + 1) ω i * g t ω i) ^ 2 ≤
          2 * (n : ℝ) * B * (Real.sqrt (fStoch (ξ 0 ω) θ₀ + c)) ^ 2 / η) ∧
        (∑ t ∈ Finset.range T, ∑ i : Fin n, (r (t + 1) ω i * m t ω i) ^ 2 ≤
          (n : ℝ) * (Real.sqrt (fStoch (ξ 0 ω) θ₀ + c)) ^ 2 / (2 * η * (1 - μ) ^ 2)) := fun ω ↦
    stochAegdm_pathwise_sums fStoch hη hμ0 hμ1 (fun s ↦ ξ s ω) θ₀ (h0_pos ω) T
      (fun s hs ↦ ha.trans_le (ha_stoch s hs ω)) (fun s hs ↦ hB_stoch s hs ω) (hB0 ω)
  have hF0_m : Measurable (fun ω ↦ Real.sqrt (fStoch (ξ 0 ω) θ₀ + c)) :=
    ((hf_unc.comp ((hξm 0).prodMk measurable_const)).add_const c).sqrt
  have hF0_int : Integrable (fun ω ↦ Real.sqrt (fStoch (ξ 0 ω) θ₀ + c)) P :=
    integrable_of_measurable_norm_le hF0_m (C := Real.sqrt B) fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hB0 ω)
  have hF0_sq_int : Integrable (fun ω ↦ (Real.sqrt (fStoch (ξ 0 ω) θ₀ + c)) ^ 2) P :=
    integrable_of_measurable_norm_le (hF0_m.pow_const 2) (C := B) fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.sq_sqrt (h0_pos ω).le]
      exact hB0 ω
  have hTerm1 : f θ₀ - ∫ ω, f (θ T ω) ∂P ≤ f θ₀ - fMin := by
    have hle : fMin ≤ ∫ ω, f (θ T ω) ∂P := by
      calc fMin = ∫ _ω, fMin ∂P := by simp
        _ ≤ ∫ ω, f (θ T ω) ∂P := integral_mono (integrable_const _) hint_fT fun ω ↦ hfMin (θ T ω)
    linarith
  have hTerm2 : ∫ ω, ∑ i : Fin n, (r 0 ω i - r T ω i) ∂P ≤ (n : ℝ) * Real.sqrt (f θ₀ + c) := by
    have hpt : ∀ ω, ∑ i : Fin n, (r 0 ω i - r T ω i) ≤
        (n : ℝ) * Real.sqrt (fStoch (ξ 0 ω) θ₀ + c) := by
      intro ω
      calc ∑ i : Fin n, (r 0 ω i - r T ω i)
          ≤ ∑ _i : Fin n, Real.sqrt (fStoch (ξ 0 ω) θ₀ + c) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hr0_i : r 0 ω i = Real.sqrt (fStoch (ξ 0 ω) θ₀ + c) := by
              simp [r, traj]
            linarith [(hr_pos T ω i).le]
        _ = (n : ℝ) * Real.sqrt (fStoch (ξ 0 ω) θ₀ + c) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    calc ∫ ω, ∑ i : Fin n, (r 0 ω i - r T ω i) ∂P
        ≤ ∫ ω, (n : ℝ) * Real.sqrt (fStoch (ξ 0 ω) θ₀ + c) ∂P :=
          integral_mono hint_r_sum (hF0_int.const_mul _) hpt
      _ = (n : ℝ) * ∫ ω, Real.sqrt (fStoch (ξ 0 ω) θ₀ + c) ∂P := integral_const_mul _ _
      _ ≤ (n : ℝ) * Real.sqrt (f θ₀ + c) := mul_le_mul_of_nonneg_left hF0_int_le (Nat.cast_nonneg n)
  have hTerm3 : ∫ ω, ∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) ω i * (g t ω i) ^ 2 ∂P ≤
      2 * (n : ℝ) * B * Real.sqrt (f θ₀ + c) / η := by
    calc ∫ ω, ∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) ω i * (g t ω i) ^ 2 ∂P
        ≤ ∫ ω, (2 * (n : ℝ) * B / η) * Real.sqrt (fStoch (ξ 0 ω) θ₀ + c) ∂P := by
          refine integral_mono hint_rg (hF0_int.const_mul _) fun ω ↦ ?_
          exact (hps ω).1.trans_eq (by ring)
      _ = (2 * (n : ℝ) * B / η) * ∫ ω, Real.sqrt (fStoch (ξ 0 ω) θ₀ + c) ∂P :=
          integral_const_mul _ _
      _ ≤ (2 * (n : ℝ) * B / η) * Real.sqrt (f θ₀ + c) :=
          mul_le_mul_of_nonneg_left hF0_int_le (by positivity)
      _ = 2 * (n : ℝ) * B * Real.sqrt (f θ₀ + c) / η := by ring
  have h1m_pos : 0 < 1 - μ := sub_pos.mpr hμ1
  have hTerm4 : ∫ ω, ∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) ω i * (m t ω i) ^ 2 ∂P ≤
      (n : ℝ) * Real.sqrt (f θ₀ + c) / (2 * η * (1 - μ) ^ 2) := by
    calc ∫ ω, ∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) ω i * (m t ω i) ^ 2 ∂P
        ≤ ∫ ω, ((n : ℝ) / (2 * η * (1 - μ) ^ 2)) * Real.sqrt (fStoch (ξ 0 ω) θ₀ + c) ∂P := by
          refine integral_mono hint_rm (hF0_int.const_mul _) fun ω ↦ ?_
          exact (hps ω).2.1.trans_eq (by ring)
      _ = ((n : ℝ) / (2 * η * (1 - μ) ^ 2)) * ∫ ω, Real.sqrt (fStoch (ξ 0 ω) θ₀ + c) ∂P :=
          integral_const_mul _ _
      _ ≤ ((n : ℝ) / (2 * η * (1 - μ) ^ 2)) * Real.sqrt (f θ₀ + c) :=
          mul_le_mul_of_nonneg_left hF0_int_le (by positivity)
      _ = (n : ℝ) * Real.sqrt (f θ₀ + c) / (2 * η * (1 - μ) ^ 2) := by ring
  -- Second-moment bounds on noise factors:
  have h_diff_sq : ∀ t,
      Integrable (fun ω ↦ ∑ i : Fin n, (gradient f (θ t ω) i - g t ω i) ^ 2) P ∧
        ∫ ω, ∑ i : Fin n, (gradient f (θ t ω) i - g t ω i) ^ 2 ∂P ≤ σg ^ 2 := by
    intro t
    have hΦ_m : Measurable (fun p : EuclideanSpace ℝ (Fin n) × Ξ ↦
        ∑ i : Fin n, (gradient f p.1 i - gradient (fStoch p.2) p.1 i) ^ 2) := by
      refine Finset.measurable_sum _ fun i _ ↦ ?_
      have hgfi : Measurable (fun p : EuclideanSpace ℝ (Fin n) × Ξ ↦ gradient f p.1 i) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp
          hL.continuous_grad.measurable).comp measurable_fst
      have hgi : Measurable (fun p : EuclideanSpace ℝ (Fin n) × Ξ ↦ gradient (fStoch p.2) p.1 i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp
          (hg_unc.comp measurable_swap)
      exact (hgfi.sub hgi).pow_const 2
    have h_eq : (fun p : EuclideanSpace ℝ (Fin n) × Ξ ↦
          ∑ i : Fin n, (gradient f p.1 i - gradient (fStoch p.2) p.1 i) ^ 2) =
        fun p ↦ ‖gradient (fStoch p.2) p.1 - gradient f p.1‖ ^ 2 := by
      ext ⟨x, z⟩
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply]
      ring
    have hΦ_int : ∀ x : EuclideanSpace ℝ (Fin n),
        Integrable (fun ω ↦
          ∑ i : Fin n, (gradient f x i - gradient (fStoch (ξ t ω)) x i) ^ 2) P := by
      intro x
      have h1 : (fun ω ↦ ∑ i : Fin n, (gradient f x i - gradient (fStoch (ξ t ω)) x i) ^ 2) =
          fun ω ↦ ‖gradient (fStoch (ξ t ω)) x - gradient f x‖ ^ 2 := by
        ext ω
        exact congrFun h_eq (x, ξ t ω)
      rw [h1]
      exact (memLp_two_iff_integrable_sq
        (hasp.memLp_gradient_sub t x).aestronglyMeasurable.norm).mp
        (hasp.memLp_gradient_sub t x).norm
    have hΦ_le : ∀ x : EuclideanSpace ℝ (Fin n),
        ∫ ω, ∑ i : Fin n, (gradient f x i - gradient (fStoch (ξ t ω)) x i) ^ 2 ∂P ≤ σg ^ 2 := by
      intro x
      have h1 : (fun ω ↦ ∑ i : Fin n, (gradient f x i - gradient (fStoch (ξ t ω)) x i) ^ 2) =
          fun ω ↦ ‖gradient (fStoch (ξ t ω)) x - gradient f x‖ ^ 2 := by
        ext ω
        exact congrFun h_eq (x, ξ t ω)
      rw [h1]
      exact hasp.variance_gradient_le t x
    exact integral_prod_bound_of_indep hξm hindep
      (measurable_stochAegdmTraj_theta hf_unc hg_unc η μ c θ₀ ξ t) hΦ_m
      (fun p ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hΦ_int (sq_nonneg σg) hΦ_le
  have h_rg_sq_int : ∫ ω, ∑ t ∈ Finset.range T, ∑ i : Fin n, (r (t + 1) ω i * g t ω i) ^ 2 ∂P ≤
      2 * (n : ℝ) * B * (f θ₀ + c) / η := by
    calc ∫ ω, ∑ t ∈ Finset.range T, ∑ i : Fin n, (r (t + 1) ω i * g t ω i) ^ 2 ∂P
        ≤ ∫ ω, (2 * (n : ℝ) * B / η) * (Real.sqrt (fStoch (ξ 0 ω) θ₀ + c)) ^ 2 ∂P := by
          refine integral_mono hint_rg_sq (hF0_sq_int.const_mul _) fun ω ↦ ?_
          exact (hps ω).2.2.1.trans_eq (by ring)
      _ = (2 * (n : ℝ) * B / η) * ∫ ω, (Real.sqrt (fStoch (ξ 0 ω) θ₀ + c)) ^ 2 ∂P :=
          integral_const_mul _ _
      _ = (2 * (n : ℝ) * B / η) * (f θ₀ + c) := by rw [hF0_sq_int_eq]
      _ = 2 * (n : ℝ) * B * (f θ₀ + c) / η := by ring
  have h_rm_sq_int : ∫ ω, ∑ t ∈ Finset.range T, ∑ i : Fin n, (r (t + 1) ω i * m t ω i) ^ 2 ∂P ≤
      (n : ℝ) * (f θ₀ + c) / (2 * η * (1 - μ) ^ 2) := by
    calc ∫ ω, ∑ t ∈ Finset.range T, ∑ i : Fin n, (r (t + 1) ω i * m t ω i) ^ 2 ∂P
        ≤ ∫ ω, ((n : ℝ) / (2 * η * (1 - μ) ^ 2)) *
            (Real.sqrt (fStoch (ξ 0 ω) θ₀ + c)) ^ 2 ∂P := by
          refine integral_mono hint_rm_sq (hF0_sq_int.const_mul _) fun ω ↦ ?_
          exact (hps ω).2.2.2.trans_eq (by ring)
      _ = ((n : ℝ) / (2 * η * (1 - μ) ^ 2)) *
            ∫ ω, (Real.sqrt (fStoch (ξ 0 ω) θ₀ + c)) ^ 2 ∂P := integral_const_mul _ _
      _ = ((n : ℝ) / (2 * η * (1 - μ) ^ 2)) * (f θ₀ + c) := by rw [hF0_sq_int_eq]
      _ = (n : ℝ) * (f θ₀ + c) / (2 * η * (1 - μ) ^ 2) := by ring
  have hTerm5 : ∫ ω, ∑ t ∈ Finset.range T,
        |∑ i : Fin n, (gradient f (θ t ω) i - g t ω i) * (r (t + 1) ω i * g t ω i)| ∂P ≤
      σg * Real.sqrt (2 * B * (n : ℝ) * (T : ℝ) / η) * Real.sqrt (f θ₀ + c) := by
    have ha_m : ∀ t, Measurable (fun ω i ↦ gradient f (θ t ω) i - g t ω i) := fun t ↦
      measurable_pi_iff.mpr fun i ↦
        (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp
          hL.continuous_grad.measurable).comp (hθ_m t)).sub
          ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hg_m t))
    have hb_m : ∀ t, Measurable (fun ω i ↦ r (t + 1) ω i * g t ω i) := fun t ↦
      measurable_pi_iff.mpr fun i ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hr_m (t + 1))).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hg_m t))
    have hcs := integral_sum_abs_sum_mul_le T ha_m hb_m
      (fun t ↦ (h_diff_sq t).1) hint_rg_sq (sq_nonneg σg)
      (fun t _ ↦ (h_diff_sq t).2) h_rg_sq_int
    refine hcs.trans_eq ?_
    have hsplitA : Real.sqrt ((T : ℝ) * σg ^ 2) = σg * Real.sqrt (T : ℝ) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg T), Real.sqrt_sq hσg_nn, mul_comm]
    have hsplitB : Real.sqrt (2 * (n : ℝ) * B * (f θ₀ + c) / η) =
        Real.sqrt (2 * B * (n : ℝ) / η) * Real.sqrt (f θ₀ + c) := by
      rw [show 2 * (n : ℝ) * B * (f θ₀ + c) / η = (2 * B * (n : ℝ) / η) * (f θ₀ + c) by ring,
        Real.sqrt_mul (by positivity)]
    rw [hsplitA, hsplitB]
    have hmul : Real.sqrt (T : ℝ) * Real.sqrt (2 * B * (n : ℝ) / η) =
        Real.sqrt (2 * B * (n : ℝ) * (T : ℝ) / η) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg T)]
      congr 1
      ring
    calc σg * Real.sqrt (T : ℝ) * (Real.sqrt (2 * B * (n : ℝ) / η) * Real.sqrt (f θ₀ + c))
        = σg * (Real.sqrt (T : ℝ) * Real.sqrt (2 * B * (n : ℝ) / η)) * Real.sqrt (f θ₀ + c) := by
          ring
      _ = σg * Real.sqrt (2 * B * (n : ℝ) * (T : ℝ) / η) * Real.sqrt (f θ₀ + c) := by rw [hmul]
  have hTerm6 : ∫ ω, ∑ t ∈ Finset.range T,
        |∑ i : Fin n, (g t ω i - gradient f (θ t ω) i) * (r (t + 1) ω i * m t ω i)| ∂P ≤
      σg * Real.sqrt ((n : ℝ) * (T : ℝ) / (2 * η)) * Real.sqrt (f θ₀ + c) / (1 - μ) := by
    have ha_m : ∀ t, Measurable (fun ω i ↦ g t ω i - gradient f (θ t ω) i) := fun t ↦
      measurable_pi_iff.mpr fun i ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hg_m t)).sub
          (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp
            hL.continuous_grad.measurable).comp (hθ_m t))
    have hb_m : ∀ t, Measurable (fun ω i ↦ r (t + 1) ω i * m t ω i) := fun t ↦
      measurable_pi_iff.mpr fun i ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hr_m (t + 1))).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hm_m t))
    have ha_int_sw : ∀ t,
        Integrable (fun ω ↦ ∑ i : Fin n, (g t ω i - gradient f (θ t ω) i) ^ 2) P := by
      intro t
      simpa only [sub_sq, add_comm] using
        ((h_diff_sq t).1.congr
          (Eventually.of_forall fun ω ↦ Finset.sum_congr rfl fun i _ ↦ by ring))
    have ha_le_sw : ∀ t < T,
        ∫ ω, ∑ i : Fin n, (g t ω i - gradient f (θ t ω) i) ^ 2 ∂P ≤ σg ^ 2 := by
      intro t _
      have heq : (fun ω ↦ ∑ i : Fin n, (g t ω i - gradient f (θ t ω) i) ^ 2) =
          fun ω ↦ ∑ i : Fin n, (gradient f (θ t ω) i - g t ω i) ^ 2 := by
        ext ω
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [heq]
      exact (h_diff_sq t).2
    have hcs := integral_sum_abs_sum_mul_le T ha_m hb_m ha_int_sw hint_rm_sq
      (sq_nonneg σg) ha_le_sw h_rm_sq_int
    refine hcs.trans_eq ?_
    have hsplitA : Real.sqrt ((T : ℝ) * σg ^ 2) = σg * Real.sqrt (T : ℝ) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg T), Real.sqrt_sq hσg_nn, mul_comm]
    have hsplitB : Real.sqrt ((n : ℝ) * (f θ₀ + c) / (2 * η * (1 - μ) ^ 2)) =
        Real.sqrt ((n : ℝ) / (2 * η)) * Real.sqrt (f θ₀ + c) / (1 - μ) := by
      rw [show (n : ℝ) * (f θ₀ + c) / (2 * η * (1 - μ) ^ 2) =
            ((n : ℝ) / (2 * η)) * (f θ₀ + c) / (1 - μ) ^ 2 by
            field_simp [hη.ne', h1m_pos.ne'],
        Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq h1m_pos.le]
    rw [hsplitA, hsplitB]
    have hmul : Real.sqrt (T : ℝ) * Real.sqrt ((n : ℝ) / (2 * η)) =
        Real.sqrt ((n : ℝ) * (T : ℝ) / (2 * η)) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg T)]
      congr 1
      ring
    calc σg * Real.sqrt (T : ℝ) * (Real.sqrt ((n : ℝ) / (2 * η)) * Real.sqrt (f θ₀ + c) / (1 - μ))
        = σg * (Real.sqrt (T : ℝ) * Real.sqrt ((n : ℝ) / (2 * η))) * Real.sqrt (f θ₀ + c) /
            (1 - μ) := by ring
      _ = σg * Real.sqrt ((n : ℝ) * (T : ℝ) / (2 * η)) * Real.sqrt (f θ₀ + c) / (1 - μ) := by
          rw [hmul]
  have hTerm7 : ∫ ω, ∑ t ∈ Finset.range T, ‖θ (t + 1) ω - θ t ω‖ ^ 2 ∂P ≤
      2 * η * (n : ℝ) / (1 - μ) ^ 2 * (f θ₀ + c) := by
    have hθ_sum := stochAegdm_integral_step_sq_sum_le (P := P) fStoch hη hμ0 hμ1 c h0_pos
      (hasp.integrable_fStoch 0 θ₀) hθ_m (hasp.integral_fStoch 0 θ₀) T
    rw [integral_finsetSum _ fun t _ ↦ by
      have hm_t : Measurable (fun ω ↦ ‖θ (t + 1) ω - θ t ω‖ ^ 2) :=
        (((hθ_m (t + 1)).sub (hθ_m t)).norm).pow_const 2
      refine integrable_of_measurable_norm_le hm_t
        (C := 2 * η * (n : ℝ) / (1 - μ) ^ 2 * B) fun ω ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsum := aegdm_step_sq_sum_le (fun s x ↦ fStoch (ξ s ω) x) hη hμ0 hμ1 c (h0_pos ω)
        (t + 1)
      have hterm : ‖θ (t + 1) ω - θ t ω‖ ^ 2 ≤ ∑ s ∈ Finset.range (t + 1),
          ‖θ (s + 1) ω - θ s ω‖ ^ 2 :=
        Finset.single_le_sum (f := fun s ↦ ‖θ (s + 1) ω - θ s ω‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self t))
      exact (hterm.trans hsum).trans
        (mul_le_mul_of_nonneg_left (hB0 ω) (by positivity))]
    exact hθ_sum
  -- Combine RHS bounds:
  have hRHS_bound :
      (f θ₀ - ∫ ω, f (θ T ω) ∂P) +
        (η * Ginf ^ 2 / Real.sqrt a) * ∫ ω, ∑ i : Fin n, (r 0 ω i - r T ω i) ∂P +
        (2 * η / Real.sqrt a + μ * η) *
          ∫ ω, ∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) ω i * (g t ω i) ^ 2 ∂P +
        (μ * η) *
          ∫ ω, ∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) ω i * (m t ω i) ^ 2 ∂P +
        (2 * η / Real.sqrt a) * ∫ ω, ∑ t ∈ Finset.range T,
          |∑ i : Fin n, (gradient f (θ t ω) i - g t ω i) * (r (t + 1) ω i * g t ω i)| ∂P +
        (2 * μ * η) * ∫ ω, ∑ t ∈ Finset.range T,
          |∑ i : Fin n, (g t ω i - gradient f (θ t ω) i) * (r (t + 1) ω i * m t ω i)| ∂P +
        (L / 2) * ∫ ω, ∑ t ∈ Finset.range T, ‖θ (t + 1) ω - θ t ω‖ ^ 2 ∂P ≤
      (f θ₀ - fMin) +
        (η * Ginf ^ 2 / Real.sqrt a + 4 * B / Real.sqrt a + 2 * μ * B +
          μ / (2 * (1 - μ) ^ 2)) * (n : ℝ) * Real.sqrt (f θ₀ + c) +
        (2 * Real.sqrt (2 * B / a) + Real.sqrt 2 * μ / (1 - μ)) * σg *
          Real.sqrt (η * (n : ℝ) * (T : ℝ)) * Real.sqrt (f θ₀ + c) +
        L * η * (n : ℝ) * (f θ₀ + c) / (1 - μ) ^ 2 := by
    have hT3' := mul_le_mul_of_nonneg_left hTerm3 (by positivity : 0 ≤ 2 * η / Real.sqrt a + μ * η)
    have hT4' := mul_le_mul_of_nonneg_left hTerm4 (by positivity : 0 ≤ μ * η)
    have hT5' := mul_le_mul_of_nonneg_left hTerm5 (by positivity : 0 ≤ 2 * η / Real.sqrt a)
    have hT6' := mul_le_mul_of_nonneg_left hTerm6 (by positivity : 0 ≤ 2 * μ * η)
    have hT7' := mul_le_mul_of_nonneg_left hTerm7 (div_nonneg hL.nonneg two_pos.le)
    have hT2' := mul_le_mul_of_nonneg_left hTerm2 (by positivity : 0 ≤ η * Ginf ^ 2 / Real.sqrt a)
    have hid3 : (2 * η / Real.sqrt a + μ * η) * (2 * (n : ℝ) * B * Real.sqrt (f θ₀ + c) / η) =
        (4 * B / Real.sqrt a + 2 * μ * B) * (n : ℝ) * Real.sqrt (f θ₀ + c) := by
      field_simp [hη.ne']
      ring
    have hid4 : (μ * η) * ((n : ℝ) * Real.sqrt (f θ₀ + c) / (2 * η * (1 - μ) ^ 2)) =
        (μ / (2 * (1 - μ) ^ 2)) * (n : ℝ) * Real.sqrt (f θ₀ + c) := by
      field_simp [hη.ne', h1m_pos.ne']
    have hid5 : (2 * η / Real.sqrt a) *
          (σg * Real.sqrt (2 * B * (n : ℝ) * (T : ℝ) / η) * Real.sqrt (f θ₀ + c)) =
        2 * Real.sqrt (2 * B / a) * σg * Real.sqrt (η * (n : ℝ) * (T : ℝ)) *
          Real.sqrt (f θ₀ + c) := by
      have hsq_η : η / Real.sqrt η = Real.sqrt η := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hη).ne', Real.mul_self_sqrt hη.le]
      have hsplit_l : Real.sqrt (2 * B * (n : ℝ) * (T : ℝ) / η) =
          Real.sqrt (2 * B) * Real.sqrt ((n : ℝ) * (T : ℝ)) / Real.sqrt η := by
        rw [Real.sqrt_div (by positivity),
          show 2 * B * (n : ℝ) * (T : ℝ) = (2 * B) * ((n : ℝ) * (T : ℝ)) by ring,
          Real.sqrt_mul (by positivity)]
      have hsplit_r : Real.sqrt (η * (n : ℝ) * (T : ℝ)) =
          Real.sqrt η * Real.sqrt ((n : ℝ) * (T : ℝ)) := by
        rw [show η * (n : ℝ) * (T : ℝ) = η * ((n : ℝ) * (T : ℝ)) by ring,
          Real.sqrt_mul hη.le]
      have hba : Real.sqrt (2 * B / a) = Real.sqrt (2 * B) / Real.sqrt a :=
        Real.sqrt_div (by positivity) a
      rw [hsplit_l, hsplit_r, hba]
      calc (2 * η / Real.sqrt a) *
            (σg * (Real.sqrt (2 * B) * Real.sqrt ((n : ℝ) * (T : ℝ)) / Real.sqrt η) *
              Real.sqrt (f θ₀ + c))
          = 2 * (Real.sqrt (2 * B) / Real.sqrt a) * σg *
              ((η / Real.sqrt η) * Real.sqrt ((n : ℝ) * (T : ℝ))) * Real.sqrt (f θ₀ + c) := by ring
        _ = 2 * (Real.sqrt (2 * B) / Real.sqrt a) * σg *
              (Real.sqrt η * Real.sqrt ((n : ℝ) * (T : ℝ))) * Real.sqrt (f θ₀ + c) := by rw [hsq_η]
    have hid6 : (2 * μ * η) *
          (σg * Real.sqrt ((n : ℝ) * (T : ℝ) / (2 * η)) * Real.sqrt (f θ₀ + c) / (1 - μ)) =
        (Real.sqrt 2 * μ / (1 - μ)) * σg * Real.sqrt (η * (n : ℝ) * (T : ℝ)) *
          Real.sqrt (f θ₀ + c) := by
      have hsq_η : η / Real.sqrt η = Real.sqrt η := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hη).ne', Real.mul_self_sqrt hη.le]
      have hsq_2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
        rw [div_eq_iff (Real.sqrt_pos.mpr two_pos).ne', Real.mul_self_sqrt two_pos.le]
      have hsplit_l : Real.sqrt ((n : ℝ) * (T : ℝ) / (2 * η)) =
          Real.sqrt ((n : ℝ) * (T : ℝ)) / (Real.sqrt 2 * Real.sqrt η) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul two_pos.le]
      have hsplit_r : Real.sqrt (η * (n : ℝ) * (T : ℝ)) =
          Real.sqrt η * Real.sqrt ((n : ℝ) * (T : ℝ)) := by
        rw [show η * (n : ℝ) * (T : ℝ) = η * ((n : ℝ) * (T : ℝ)) by ring,
          Real.sqrt_mul hη.le]
      rw [hsplit_l, hsplit_r]
      calc (2 * μ * η) *
            (σg * (Real.sqrt ((n : ℝ) * (T : ℝ)) / (Real.sqrt 2 * Real.sqrt η)) *
              Real.sqrt (f θ₀ + c) / (1 - μ))
          = (((2 : ℝ) / Real.sqrt 2) * μ / (1 - μ)) * σg *
              ((η / Real.sqrt η) * Real.sqrt ((n : ℝ) * (T : ℝ))) * Real.sqrt (f θ₀ + c) := by ring
        _ = (Real.sqrt 2 * μ / (1 - μ)) * σg *
              (Real.sqrt η * Real.sqrt ((n : ℝ) * (T : ℝ))) * Real.sqrt (f θ₀ + c) := by
            rw [hsq_2, hsq_η]
    have hid7 : L / 2 * (2 * η * (n : ℝ) / (1 - μ) ^ 2 * (f θ₀ + c)) =
        L * η * (n : ℝ) * (f θ₀ + c) / (1 - μ) ^ 2 := by ring
    linarith
  -- Lower bound LHS by η * B^(-1/2) * E[min_i r_{T,i} ∑ ||∇f(θ_t)||^2]:
  have hLHS_lower : η / Real.sqrt B * ∫ ω, minCoord (traj T ω).energy *
        ∑ t ∈ Finset.range T, ‖gradient f (θ t ω)‖ ^ 2 ∂P ≤
      ∫ ω, ∑ t ∈ Finset.range T, ∑ i : Fin n,
        stochStepScale fStoch η μ c θ₀ ξ t ω i * (gradient f (θ t ω) i) ^ 2 ∂P := by
    have hL_int : Integrable (fun ω ↦ minCoord (traj T ω).energy *
        ∑ t ∈ Finset.range T, ‖gradient f (θ t ω)‖ ^ 2) P := by
      have hm_l : Measurable (fun ω ↦ minCoord (traj T ω).energy *
          ∑ t ∈ Finset.range T, ‖gradient f (θ t ω)‖ ^ 2) :=
        (measurable_minCoord (hr_m T)).mul (Finset.measurable_sum _ fun t _ ↦
          (hL.continuous_grad.measurable.comp (hθ_m t)).norm.pow_const 2)
      refine (MemLp.of_bound hm_l.aestronglyMeasurable
        (Real.sqrt B * ((T : ℝ) * Ginf ^ 2)) ?_).integrable le_rfl
      filter_upwards [hGinf_all_ae] with ω hGall
      have hmin_nn : 0 ≤ minCoord (traj T ω).energy := by
        cases n with
        | zero => simp [minCoord_def]
        | succ k => exact le_minCoord (Nat.succ_pos k) fun i ↦ (hr_pos T ω i).le
      have hmin_leB : minCoord (traj T ω).energy ≤ Real.sqrt B := by
        cases n with
        | zero => simp [minCoord_def, Real.sqrt_nonneg]
        | succ k => exact (minCoord_le (traj T ω).energy 0).trans (hr_le_B T ω 0)
      rw [Real.norm_of_nonneg (mul_nonneg hmin_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      have hgs : ∑ t ∈ Finset.range T, ‖gradient f (θ t ω)‖ ^ 2 ≤ (T : ℝ) * Ginf ^ 2 := by
        calc ∑ t ∈ Finset.range T, ‖gradient f (θ t ω)‖ ^ 2
            ≤ ∑ _t ∈ Finset.range T, Ginf ^ 2 := Finset.sum_le_sum fun t ht ↦
              pow_le_pow_left₀ (norm_nonneg _) (hGall t ht) 2
          _ = (T : ℝ) * Ginf ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul hmin_leB hgs (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.sqrt_nonneg _)
    rw [← integral_const_mul]
    refine integral_mono (hL_int.const_mul _)
      (integrable_finsetSum _ fun t ht ↦ hint_inner_det t (Finset.mem_range.mp ht)) fun ω ↦ ?_
    have hpt_t : ∀ t ∈ Finset.range T,
        (η / Real.sqrt B) * minCoord (traj T ω).energy * ‖gradient f (θ t ω)‖ ^ 2 ≤
          ∑ i : Fin n, stochStepScale fStoch η μ c θ₀ ξ t ω i * (gradient f (θ t ω) i) ^ 2 := by
      intro t htT
      have ht_lt : t < T := Finset.mem_range.mp htT
      have hscale_ge : ∀ i : Fin n,
          (η / Real.sqrt B) * minCoord (traj T ω).energy ≤
            stochStepScale fStoch η μ c θ₀ ξ t ω i := by
        intro i
        cases t with
        | zero =>
          rw [stochStepScale_zero]
          have hr_le : minCoord (traj T ω).energy ≤ Real.sqrt B :=
            (minCoord_le (traj T ω).energy i).trans (hr_le_B T ω i)
          calc (η / Real.sqrt B) * minCoord (traj T ω).energy
              ≤ (η / Real.sqrt B) * Real.sqrt B :=
                mul_le_mul_of_nonneg_left hr_le (by positivity)
            _ = η := by field_simp [(Real.sqrt_pos.mpr hB_pos).ne']
        | succ k =>
          rw [stochStepScale_succ]
          have hk_lt : k < T := Nat.lt_of_succ_lt ht_lt
          have hη_ge : η / Real.sqrt B ≤ η / Real.sqrt (fStoch (ξ k ω) (θ k ω) + c) :=
            div_le_div_of_nonneg_left hη.le
              (Real.sqrt_pos.mpr (ha.trans_le (ha_stoch k hk_lt ω)))
              (Real.sqrt_le_sqrt (hB_stoch k hk_lt ω))
          have hr_ge : minCoord (traj T ω).energy ≤ r (k + 1) ω i :=
            (minCoord_le (traj T ω).energy i).trans
              (stochAegdmTraj_energy_antitone fStoch hη.le μ c ξ (h0_pos ω) i ht_lt.le)
          have hmin_nn : 0 ≤ minCoord (traj T ω).energy :=
            le_minCoord (Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 i)
              fun j ↦ (hr_pos T ω j).le
          exact mul_le_mul hη_ge hr_ge hmin_nn (by positivity)
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hscale_ge i) (sq_nonneg _)
    calc η / Real.sqrt B * (minCoord (traj T ω).energy *
          ∑ t ∈ Finset.range T, ‖gradient f (θ t ω)‖ ^ 2)
        = ∑ t ∈ Finset.range T,
            ((η / Real.sqrt B) * minCoord (traj T ω).energy * ‖gradient f (θ t ω)‖ ^ 2) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ ∑ t ∈ Finset.range T, ∑ i : Fin n,
            stochStepScale fStoch η μ c θ₀ ξ t ω i * (gradient f (θ t ω) i) ^ 2 :=
          Finset.sum_le_sum hpt_t
  have hcomb := (hLHS_lower.trans hint_main).trans hRHS_bound
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsqrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  have hmulB := mul_le_mul_of_nonneg_right hcomb hsqrtB_pos.le
  have hLHS_simp :
      (η / Real.sqrt B * ∫ ω, minCoord (traj T ω).energy *
          ∑ t ∈ Finset.range T, ‖gradient f (θ t ω)‖ ^ 2 ∂P) * Real.sqrt B =
        (η * (T : ℝ)) * ((T : ℝ)⁻¹ * ∫ ω, minCoord (traj T ω).energy *
          ∑ t ∈ Finset.range T, ‖gradient f (θ t ω)‖ ^ 2 ∂P) := by
    field_simp [hsqrtB_pos.ne', hT_pos.ne']
  rw [hLHS_simp] at hmulB
  rw [le_div_iff₀ (mul_pos hη hT_pos), mul_comm _ (η * (T : ℝ))]
  refine hmulB.trans_eq ?_
  rw [stochConvConstC1_def, stochConvConstC2_def, stochConvConstC3_def]
  have hsq2 : Real.sqrt (2 * η * B) = Real.sqrt 2 * Real.sqrt η * Real.sqrt B := by
    rw [show 2 * η * B = (2 * η) * B by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul two_pos.le]
  have hba : Real.sqrt (B / a) = Real.sqrt B / Real.sqrt a := Real.sqrt_div hB_pos.le a
  have hnt : Real.sqrt (η * (n : ℝ) * (T : ℝ)) =
      Real.sqrt η * Real.sqrt ((n : ℝ) * (T : ℝ)) := by
    rw [show η * (n : ℝ) * (T : ℝ) = η * ((n : ℝ) * (T : ℝ)) by ring, Real.sqrt_mul hη.le]
  have h2ba : Real.sqrt (2 * B / a) = Real.sqrt 2 * (Real.sqrt B / Real.sqrt a) := by
    rw [show 2 * B / a = 2 * (B / a) by ring, Real.sqrt_mul two_pos.le, hba]
  rw [hsq2, hba, hnt, h2ba]
  ring

end Theorem46

end Papers.arxiv_2203_12191
