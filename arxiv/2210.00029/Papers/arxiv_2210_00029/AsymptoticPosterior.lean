module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harlan Campbell, Paul Gustafson, "Defining
   a credible interval is not always possible with "point-null'' priors: A lesser-known
   correlate of the Jeffreys-Lindley paradox", arXiv:2210.00029 (v2),
   https://arxiv.org/abs/2210.00029. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00029.NormalMixture

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Asymptotic Posterior Equivalence to Frequentist Confidence Bounds

Formalizes Section 2 (lines 234–235) and the Appendix (lines 494–532) of Campbell and Gustafson
(`arXiv:2210.00029v2`): under any integrable prior density `prior` continuous and positive at `a`,
along the fixed-`p`-value sequence `ȳ = a + b / √n`, the posterior left-tail probability
`Pr(θ < a + (b - k) / √n | ȳ = a + b / √n)` converges as `n → ∞` to the standard normal
left-tail probability `Φ(-k)`. Specializing to the two-Normal mixture prior yields the
asymptotic agreement between model-averaged credible tails and frequentist confidence levels
`Pr(θ < CI_A | data) → A`, as well as `Pr(θ < 0 | data) → Φ(-b)` when `a = 0`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2210.00029».tendsto_posterior_leftTail_freq_ci` and
  `tendsto_posterior_leftTail_freq_ci_cdf`: general Appendix theorem showing convergence of the
  normalized prior-weighted Gaussian likelihood left-tail integral to
  `(gaussianReal 0 1).real (Set.Iio (-k))` and `cdf (gaussianReal 0 1) (-k)`.
* `Papers.«arxiv-2210.00029».tendsto_twoNormalPrior_leftTail_freq_ci` and
  `tendsto_normalMixturePosterior_freqLowerBound`: specialization to the two-Normal mixture
  prior and posterior along `ȳ = a + b / √n`, proving `Pr(θ < CI_A | data) → A`.
* `Papers.«arxiv-2210.00029».tendsto_normalMixturePosterior_zero_of_fixed_z` and
  `tendsto_normalMixturePosterior_zero_of_fixed_z_cdf`: specialization at `a = 0` showing
  `Pr(θ < 0 | data) → Φ(-b)` for fixed standardized statistic `z = b`.

## Source correspondence

* Section 2 (lines 234–235) and Section 5 / Appendix (lines 494–532) in
  `main.tex`.
-/

public section

open scoped ENNReal NNReal Real

open MeasureTheory ProbabilityTheory Filter Topology

namespace Papers.arxiv_2210_00029

section GeneralAppendixAsymptotics

/-- Affine rescaling identity for `gaussianPDFReal` at variance `1 / n`: substituting
`θ = a + (b + s) / √n` extracts a Jacobian factor `√n` times the standard normal density. -/
private lemma gaussianPDFReal_affine_eq {n : ℕ} (hn : n ≠ 0) (a b s : ℝ) :
    gaussianPDFReal (a + b / √n) (Real.toNNReal (1 / (n : ℝ))) (a + (b + s) / √n) =
      √n * gaussianPDFReal 0 1 s := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hv_nonneg : 0 ≤ 1 / (n : ℝ) := by positivity
  have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn_pos.le
  simp only [gaussianPDFReal_def, Real.coe_toNNReal _ hv_nonneg, NNReal.coe_one, sub_zero, mul_one]
  have hsqrt_pref : (√(2 * Real.pi * (1 / (n : ℝ))))⁻¹ = √(n : ℝ) * (√(2 * Real.pi))⁻¹ := by
    have hmul : 2 * Real.pi * (1 / (n : ℝ)) = (2 * Real.pi) * (√(n : ℝ))⁻¹ ^ 2 := by
      have : (√(n : ℝ))⁻¹ ^ 2 = 1 / (n : ℝ) := by
        rw [inv_pow, Real.sq_sqrt hn_pos.le, one_div]
      rw [this]
    rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.mpr hsqrt_pos.le)]
    field_simp [hsqrt_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
  have hexp_arg :
      -(a + (b + s) / √(n : ℝ) - (a + b / √(n : ℝ))) ^ 2 / (2 * (1 / (n : ℝ))) = -s ^ 2 / 2 := by
    have hdiff : a + (b + s) / √(n : ℝ) - (a + b / √(n : ℝ)) = s / √(n : ℝ) := by ring
    rw [hdiff]
    field_simp [hsqrt_pos.ne', hn_pos.ne']
    calc
      -(s ^ 2 * (n : ℝ)) = -(s ^ 2 * (√(n : ℝ) * √(n : ℝ))) := by rw [hsq]
      _ = -(s ^ 2 * √(n : ℝ) ^ 2) := by ring
  rw [hsqrt_pref, hexp_arg, mul_assoc]

/-- Change of variables `θ = a + (b + s) / √n` in Lebesgue integrals over `ℝ`. -/
private lemma integral_affine_eq {n : ℕ} (hn : n ≠ 0) (a b : ℝ) (f : ℝ → ℝ) :
    (∫ θ, f θ) = (√n)⁻¹ * ∫ s, f (a + (b + s) / √n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hshift : (∫ θ, f θ) = ∫ u, f ((a + b / √(n : ℝ)) + u) :=
    (integral_add_left_eq_self f (a + b / √(n : ℝ))).symm
  have hscale :
      (∫ s, f ((a + b / √(n : ℝ)) + (√(n : ℝ))⁻¹ * s)) =
        √(n : ℝ) * ∫ u, f ((a + b / √(n : ℝ)) + u) := by
    rw [Measure.integral_comp_mul_left (fun u ↦ f ((a + b / √(n : ℝ)) + u)) (√(n : ℝ))⁻¹]
    simp [abs_of_pos hsqrt_pos]
  have hform :
      ∀ s : ℝ, a + (b + s) / √(n : ℝ) = (a + b / √(n : ℝ)) + (√(n : ℝ))⁻¹ * s := by
    intro s
    ring
  simp_rw [hform]
  rw [hshift, hscale]
  field_simp [hsqrt_pos.ne']

/-- Exact change-of-variables identity (`main.tex`, lines 520–524): for `n ≠ 0`, integrating
`gaussianPDFReal (a + b / √n) (1 / n) θ * g θ` equals integrating
`gaussianPDFReal 0 1 s * g (a + (b + s) / √n)`. -/
private lemma integral_gaussianPDFReal_mul_affine_eq {n : ℕ} (hn : n ≠ 0) (a b : ℝ) (g : ℝ → ℝ) :
    (∫ θ, gaussianPDFReal (a + b / √n) (Real.toNNReal (1 / (n : ℝ))) θ * g θ) =
      ∫ s, gaussianPDFReal 0 1 s * g (a + (b + s) / √n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [integral_affine_eq hn a b]
  simp_rw [gaussianPDFReal_affine_eq hn a b, mul_assoc]
  rw [integral_const_mul]
  field_simp [hsqrt_pos.ne']

/-- Integrability of the rescaled prior `s ↦ prior (a + (b + s) / √n)` for `n ≠ 0`. -/
private lemma integrable_prior_affine {prior : ℝ → ℝ} (hprior_int : Integrable prior volume)
    {n : ℕ} (hn : n ≠ 0) (a b : ℝ) :
    Integrable (fun s : ℝ ↦ prior (a + (b + s) / √n)) volume := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h1 : Integrable (fun u : ℝ ↦ prior ((a + b / √(n : ℝ)) + u)) volume :=
    hprior_int.comp_add_left (a + b / √(n : ℝ))
  have h2 : Integrable (fun s : ℝ ↦ prior ((a + b / √(n : ℝ)) + (√(n : ℝ))⁻¹ * s)) volume :=
    h1.comp_mul_left' (inv_ne_zero hsqrt_pos.ne')
  convert h2 using 3 with s
  ring

/-- Integrability of `s ↦ gaussianPDFReal 0 1 s * prior (a + (b + s) / √n)` for `n ≠ 0`. -/
private lemma integrable_gaussianPDFReal_mul_prior_affine {prior : ℝ → ℝ}
    (hprior_nonneg : ∀ θ, 0 ≤ prior θ) (hprior_int : Integrable prior volume)
    {n : ℕ} (hn : n ≠ 0) (a b : ℝ) :
    Integrable (fun s : ℝ ↦ gaussianPDFReal 0 1 s * prior (a + (b + s) / √n)) volume := by
  have haff := integrable_prior_affine hprior_int hn a b
  have haes :
      AEStronglyMeasurable
        (fun s : ℝ ↦ gaussianPDFReal 0 1 s * prior (a + (b + s) / √n)) volume :=
    (measurable_gaussianPDFReal 0 1).aestronglyMeasurable.mul haff.aestronglyMeasurable
  refine (haff.const_mul (√(2 * Real.pi))⁻¹).mono' haes (ae_of_all _ fun s ↦ ?_)
  have h_nn : 0 ≤ gaussianPDFReal 0 1 s * prior (a + (b + s) / √n) :=
    mul_nonneg (gaussianPDFReal_nonneg _ _ _) (hprior_nonneg _)
  rw [Real.norm_of_nonneg h_nn, gaussianPDFReal_def]
  simp only [NNReal.coe_one, sub_zero, mul_one]
  have hexp_le : Real.exp (-s ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have : 0 ≤ s ^ 2 := sq_nonneg s; linarith)
  calc
    (√(2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2) * prior (a + (b + s) / √(n : ℝ))
        ≤ (√(2 * Real.pi))⁻¹ * 1 * prior (a + (b + s) / √(n : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (hprior_nonneg _)
    _ = (√(2 * Real.pi))⁻¹ * prior (a + (b + s) / √(n : ℝ)) := by ring

/-- Gaussian tail bound factor `gaussianPDFReal 0 1 (δ * √n - |b|) * √n → 0` as `n → ∞` when
`0 < δ`. -/
private lemma tendsto_gaussianPDFReal_mul_sqrt_atTop {δ : ℝ} (hδ : 0 < δ) (b : ℝ) :
    Tendsto (fun n : ℕ ↦ gaussianPDFReal 0 1 (δ * √n - |b|) * √n) atTop (𝓝 0) := by
  have hsqrt_top : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h_upper :
      ∀ᶠ n : ℕ in atTop,
        gaussianPDFReal 0 1 (δ * √(n : ℝ) - |b|) * √(n : ℝ) ≤
          (√(2 * Real.pi))⁻¹ * (8 / δ ^ 2) *
            (((δ ^ 2 / 8) * √(n : ℝ)) ^ 1 * Real.exp (-((δ ^ 2 / 8) * √(n : ℝ)))) := by
    filter_upwards [hsqrt_top.eventually (eventually_ge_atTop (max 1 (2 * |b| / δ)))] with n hx
    have hx1 : 1 ≤ √(n : ℝ) := (le_max_left _ _).trans hx
    have hxb : 2 * |b| / δ ≤ √(n : ℝ) := (le_max_right _ _).trans hx
    have hx_pos : 0 < √(n : ℝ) := zero_lt_one.trans_le hx1
    have hlin : (δ / 2) * √(n : ℝ) ≤ δ * √(n : ℝ) - |b| := by
      have h1 : |b| ≤ (δ / 2) * √(n : ℝ) := by
        rw [div_le_iff₀ hδ] at hxb
        linarith
      linarith
    have hsq1 : (δ ^ 2 / 4) * (√(n : ℝ)) ^ 2 ≤ (δ * √(n : ℝ) - |b|) ^ 2 := by
      have hpos1 : 0 ≤ (δ / 2) * √(n : ℝ) := by positivity
      calc
        (δ ^ 2 / 4) * (√(n : ℝ)) ^ 2 = ((δ / 2) * √(n : ℝ)) ^ 2 := by ring
        _ ≤ (δ * √(n : ℝ) - |b|) ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg hpos1, abs_of_nonneg (hpos1.trans hlin)]
          exact hlin)
    have hsq2 : (δ ^ 2 / 8) * √(n : ℝ) ≤ (δ * √(n : ℝ) - |b|) ^ 2 / 2 := by
      have hx_le : √(n : ℝ) ≤ (√(n : ℝ)) ^ 2 := by nlinarith
      have hmul : (δ ^ 2 / 8) * √(n : ℝ) ≤ (δ ^ 2 / 8) * (√(n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hx_le (by positivity)
      linarith
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, sub_zero, mul_one, pow_one]
    have hexp :
        Real.exp (-(δ * √(n : ℝ) - |b|) ^ 2 / 2) ≤ Real.exp (-((δ ^ 2 / 8) * √(n : ℝ))) := by
      apply Real.exp_le_exp.mpr
      linarith
    have hpref : 0 ≤ (√(2 * Real.pi))⁻¹ := by positivity
    calc
      (√(2 * Real.pi))⁻¹ * Real.exp (-(δ * √(n : ℝ) - |b|) ^ 2 / 2) * √(n : ℝ)
          ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-((δ ^ 2 / 8) * √(n : ℝ))) * √(n : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hpref) hx_pos.le
      _ = (√(2 * Real.pi))⁻¹ * (8 / δ ^ 2) *
            ((δ ^ 2 / 8) * √(n : ℝ) * Real.exp (-((δ ^ 2 / 8) * √(n : ℝ)))) := by
            field_simp [hδ.ne']
  have h_arg_top : Tendsto (fun n : ℕ ↦ (δ ^ 2 / 8) * √(n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) hsqrt_top
  have h_rhs :
      Tendsto (fun n : ℕ ↦
        (√(2 * Real.pi))⁻¹ * (8 / δ ^ 2) *
          (((δ ^ 2 / 8) * √(n : ℝ)) ^ 1 * Real.exp (-((δ ^ 2 / 8) * √(n : ℝ)))))
        atTop (𝓝 0) := by
    have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h_arg_top
    simpa using tendsto_const_nhds.mul hcomp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs
    (Eventually.of_forall fun _ ↦ mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.sqrt_nonneg _))
    h_upper

/-- Core Appendix Laplace/dominated-convergence step (`main.tex`, lines 523–527): for any
measurable set `S : Set ℝ`, `∫ s in S, gaussianPDFReal 0 1 s * prior (a + (b + s) / √n)` converges
to `prior a * ∫ s in S, gaussianPDFReal 0 1 s` as `n → ∞`. -/
private lemma tendsto_setIntegral_gaussianPDFReal_mul_prior
    {prior : ℝ → ℝ} (hprior_nonneg : ∀ θ, 0 ≤ prior θ) (hprior_int : Integrable prior volume)
    {a : ℝ} (hprior_cont : ContinuousAt prior a) (b : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    Tendsto (fun n : ℕ ↦
      ∫ s in S, gaussianPDFReal 0 1 s * prior (a + (b + s) / √n)) atTop
      (𝓝 (prior a * ∫ s in S, gaussianPDFReal 0 1 s)) := by
  obtain ⟨δ, hδ_pos, hδ_dist⟩ := Metric.continuousAt_iff.mp hprior_cont 1 zero_lt_one
  set δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hprior_local : ∀ θ : ℝ, |θ - a| ≤ δ' → prior θ ≤ prior a + 1 := by
    intro θ hθ
    dsimp [δ'] at hθ
    have hdist : dist θ a < δ := by
      rw [Real.dist_eq]
      linarith
    have hval := hδ_dist hdist
    rw [Real.dist_eq, abs_lt] at hval
    linarith [hval.2]
  let G : ℕ → Set ℝ := fun n ↦ {s : ℝ | |(b + s) / √(n : ℝ)| ≤ δ'}
  have hGn_meas : ∀ n : ℕ, MeasurableSet (G n) := fun n ↦
    measurableSet_le (by fun_prop) measurable_const
  let F : ℕ → ℝ → ℝ := fun n s ↦ gaussianPDFReal 0 1 s * prior (a + (b + s) / √n)
  let f₁ : ℕ → ℝ → ℝ := fun n ↦ (G n).indicator (F n)
  let f₂ : ℕ → ℝ → ℝ := fun n ↦ (G n)ᶜ.indicator (F n)
  have h_lim₁ :
      Tendsto (fun n : ℕ ↦ ∫ s in S, f₁ n s) atTop
        (𝓝 (prior a * ∫ s in S, gaussianPDFReal 0 1 s)) := by
    have h_dom :=
      tendsto_integral_of_dominated_convergence (μ := volume.restrict S)
        (F := f₁)
        (f := fun s ↦ gaussianPDFReal 0 1 s * prior a)
        (fun s ↦ (prior a + 1) * gaussianPDFReal 0 1 s)
        (fun n ↦ by
          by_cases hn : n = 0
          · subst hn
            have hconst : F 0 = fun s ↦ gaussianPDFReal 0 1 s * prior a := by
              ext s
              simp [F]
            rw [show f₁ 0 = (G 0).indicator (F 0) from rfl, hconst]
            exact (((measurable_gaussianPDFReal 0 1).aestronglyMeasurable.mul_const
              (prior a)).indicator (hGn_meas 0)).restrict
          · exact ((integrable_gaussianPDFReal_mul_prior_affine hprior_nonneg hprior_int hn a
              b).aestronglyMeasurable.indicator (hGn_meas n)).restrict)
        (((integrable_gaussianPDFReal 0 1).const_mul (prior a + 1)).integrableOn)
        (fun n ↦ ae_of_all _ fun s ↦ by
          by_cases hs : s ∈ G n
          · have hθ : |(a + (b + s) / √(n : ℝ)) - a| ≤ δ' := by
              simpa [G] using hs
            have hnn : 0 ≤ F n s := mul_nonneg (gaussianPDFReal_nonneg _ _ _) (hprior_nonneg _)
            simp only [f₁, Set.indicator_of_mem hs, Real.norm_of_nonneg hnn, F]
            calc
              gaussianPDFReal 0 1 s * prior (a + (b + s) / √(n : ℝ))
                  ≤ gaussianPDFReal 0 1 s * (prior a + 1) :=
                    mul_le_mul_of_nonneg_left (hprior_local _ hθ) (gaussianPDFReal_nonneg _ _ _)
              _ = (prior a + 1) * gaussianPDFReal 0 1 s := mul_comm _ _
          · simp only [f₁, Set.indicator_of_notMem hs, norm_zero]
            exact mul_nonneg (by linarith [hprior_nonneg a]) (gaussianPDFReal_nonneg _ _ _))
        (ae_of_all _ fun s ↦ by
          have hsqrt_top : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
            Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
          have hquot : Tendsto (fun n : ℕ ↦ (b + s) / √(n : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop hsqrt_top
          have hev_mem : ∀ᶠ n : ℕ in atTop, s ∈ G n := by
            have habs : Tendsto (fun n : ℕ ↦ |(b + s) / √(n : ℝ)|) atTop (𝓝 0) := by
              simpa using hquot.abs
            exact habs.eventually (Iic_mem_nhds hδ'_pos)
          have harg : Tendsto (fun n : ℕ ↦ a + (b + s) / √(n : ℝ)) atTop (𝓝 a) := by
            simpa using tendsto_const_nhds.add hquot
          have hF_lim :
              Tendsto (fun n : ℕ ↦ F n s) atTop (𝓝 (gaussianPDFReal 0 1 s * prior a)) :=
            tendsto_const_nhds.mul (hprior_cont.tendsto.comp harg)
          refine hF_lim.congr' (hev_mem.mono fun n hs ↦ ?_)
          simp [f₁, hs])
    have heq_rhs :
        (∫ s in S, gaussianPDFReal 0 1 s * prior a) =
          prior a * ∫ s in S, gaussianPDFReal 0 1 s := by
      simp_rw [mul_comm (gaussianPDFReal 0 1 _) (prior a)]
      exact integral_const_mul (prior a) _
    rwa [heq_rhs] at h_dom
  have h_lim₂ : Tendsto (fun n : ℕ ↦ ∫ s in S, f₂ n s) atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have h_upper :
        ∀ᶠ n : ℕ in atTop,
          ∫ s in S, f₂ n s ≤
            (gaussianPDFReal 0 1 (δ' * √(n : ℝ) - |b|) * √(n : ℝ)) * ∫ θ, prior θ := by
      filter_upwards [eventually_ne_atTop 0,
        hsqrt_top.eventually (eventually_ge_atTop (|b| / δ'))] with n hn hnb
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hR_nonneg : 0 ≤ δ' * √(n : ℝ) - |b| := by
        rw [div_le_iff₀ hδ'_pos] at hnb
        linarith
      have hpt :
          ∀ s : ℝ,
            f₂ n s ≤
              gaussianPDFReal 0 1 (δ' * √(n : ℝ) - |b|) * prior (a + (b + s) / √(n : ℝ)) := by
        intro s
        by_cases hs : s ∈ (G n)ᶜ
        · simp only [f₂, Set.indicator_of_mem hs, F]
          have hgt : δ' < |(b + s) / √(n : ℝ)| := not_le.mp hs
          rw [abs_div, abs_of_pos hsqrt_pos, lt_div_iff₀ hsqrt_pos] at hgt
          have habs_le : |b + s| ≤ |b| + |s| := abs_add_le b s
          have hR_le_abs : δ' * √(n : ℝ) - |b| ≤ |s| := by linarith
          have hsq_le : (δ' * √(n : ℝ) - |b|) ^ 2 ≤ s ^ 2 := by
            calc
              (δ' * √(n : ℝ) - |b|) ^ 2 ≤ |s| ^ 2 := sq_le_sq.mpr (by
                rw [abs_of_nonneg hR_nonneg, abs_abs]
                exact hR_le_abs)
              _ = s ^ 2 := sq_abs s
          have hpdf_le :
              gaussianPDFReal 0 1 s ≤ gaussianPDFReal 0 1 (δ' * √(n : ℝ) - |b|) := by
            simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
          exact mul_le_mul_of_nonneg_right hpdf_le (hprior_nonneg _)
        · simp only [f₂, Set.indicator_of_notMem hs]
          exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (hprior_nonneg _)
      have haff_int := integrable_prior_affine hprior_int hn a b
      have hf₂_int : Integrable (f₂ n) volume :=
        (integrable_gaussianPDFReal_mul_prior_affine hprior_nonneg hprior_int hn a b).indicator
          (hGn_meas n).compl
      calc
        ∫ s in S, f₂ n s
            ≤ ∫ s in S,
                gaussianPDFReal 0 1 (δ' * √(n : ℝ) - |b|) * prior (a + (b + s) / √(n : ℝ)) :=
              setIntegral_mono_on hf₂_int.integrableOn
                (haff_int.const_mul _).integrableOn hS fun s _ ↦ hpt s
        _ ≤ ∫ s,
              gaussianPDFReal 0 1 (δ' * √(n : ℝ) - |b|) * prior (a + (b + s) / √(n : ℝ)) :=
              setIntegral_le_integral (haff_int.const_mul _)
                (ae_of_all _ fun _ ↦ mul_nonneg (gaussianPDFReal_nonneg _ _ _) (hprior_nonneg _))
        _ = gaussianPDFReal 0 1 (δ' * √(n : ℝ) - |b|) * ∫ s, prior (a + (b + s) / √(n : ℝ)) :=
              integral_const_mul _ _
        _ = (gaussianPDFReal 0 1 (δ' * √(n : ℝ) - |b|) * √(n : ℝ)) * ∫ θ, prior θ := by
              rw [integral_affine_eq hn a b prior]
              field_simp [hsqrt_pos.ne']
    have h_rhs :
        Tendsto (fun n : ℕ ↦
          (gaussianPDFReal 0 1 (δ' * √(n : ℝ) - |b|) * √(n : ℝ)) * ∫ θ, prior θ)
          atTop (𝓝 0) := by
      simpa using (tendsto_gaussianPDFReal_mul_sqrt_atTop hδ'_pos b).mul_const (∫ θ, prior θ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs ?_ h_upper
    exact Eventually.of_forall fun n ↦ setIntegral_nonneg hS fun s _ ↦
      Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (gaussianPDFReal_nonneg _ _ _) (hprior_nonneg _)) s
  have h_sum :
      ∀ᶠ n : ℕ in atTop,
        (∫ s in S, F n s) = (∫ s in S, f₁ n s) + (∫ s in S, f₂ n s) := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hF_int := integrable_gaussianPDFReal_mul_prior_affine hprior_nonneg hprior_int hn a b
    have hf₁_int : IntegrableOn (f₁ n) S := (hF_int.indicator (hGn_meas n)).integrableOn
    have hf₂_int : IntegrableOn (f₂ n) S := (hF_int.indicator (hGn_meas n).compl).integrableOn
    have h_eq : F n = fun s ↦ f₁ n s + f₂ n s := by
      ext s
      exact congr_fun (Set.indicator_self_add_compl (G n) (F n)).symm s
    conv_lhs => rw [h_eq]
    exact integral_add hf₁_int hf₂_int
  simpa using (h_lim₁.add h_lim₂).congr' (EventuallyEq.symm h_sum)

/-- Appendix asymptotic equivalence (`main.tex`, lines 494–530): for any integrable nonnegative
prior density `prior` continuous and strictly positive at `a`, and any `a, b, k : ℝ`, the
posterior left-tail probability `Pr(θ < a + (b - k) / √n | ȳ = a + b / √n)` converges as `n → ∞`
to the standard normal left-tail probability `(gaussianReal 0 1).real (Set.Iio (-k))`. -/
theorem tendsto_posterior_leftTail_freq_ci {prior : ℝ → ℝ} (hprior_nonneg : ∀ θ, 0 ≤ prior θ)
    (hprior_int : Integrable prior volume) {a : ℝ} (hprior_cont : ContinuousAt prior a)
    (hprior_pos : 0 < prior a) (b k : ℝ) :
    Tendsto (fun n : ℕ ↦
      (∫ θ in Set.Iio (a + (b - k) / √n),
          gaussianPDFReal (a + b / √n) (Real.toNNReal (1 / (n : ℝ))) θ * prior θ) /
        (∫ θ, gaussianPDFReal (a + b / √n) (Real.toNNReal (1 / (n : ℝ))) θ * prior θ))
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iio (-k)))) := by
  have h_num_eq :
      ∀ᶠ n : ℕ in atTop,
        (∫ θ in Set.Iio (a + (b - k) / √(n : ℝ)),
            gaussianPDFReal (a + b / √(n : ℝ)) (Real.toNNReal (1 / (n : ℝ))) θ * prior θ) =
          ∫ s in Set.Iio (-k), gaussianPDFReal 0 1 s * prior (a + (b + s) / √(n : ℝ)) := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Iio]
    have h_mul_ind :
        ∀ θ : ℝ,
          (Set.Iio (a + (b - k) / √(n : ℝ))).indicator
              (fun θ ↦
                gaussianPDFReal (a + b / √(n : ℝ)) (Real.toNNReal (1 / (n : ℝ))) θ * prior θ) θ =
            gaussianPDFReal (a + b / √(n : ℝ)) (Real.toNNReal (1 / (n : ℝ))) θ *
              (Set.Iio (a + (b - k) / √(n : ℝ))).indicator prior θ := by
      intro θ
      by_cases hθ : θ ∈ Set.Iio (a + (b - k) / √(n : ℝ)) <;> simp [hθ]
    simp_rw [h_mul_ind]
    rw [integral_gaussianPDFReal_mul_affine_eq hn a b]
    congr 1 with s
    have hmem : a + (b + s) / √(n : ℝ) ∈ Set.Iio (a + (b - k) / √(n : ℝ)) ↔ s ∈ Set.Iio (-k) := by
      simp only [Set.mem_Iio, add_lt_add_iff_left, div_lt_div_iff_of_pos_right hsqrt_pos]
      constructor <;> intro h <;> linarith
    by_cases hs : s ∈ Set.Iio (-k)
    · have hs' := hmem.mpr hs
      simp [hs, hs']
    · have hs' : a + (b + s) / √(n : ℝ) ∉ Set.Iio (a + (b - k) / √(n : ℝ)) := mt hmem.mp hs
      simp [hs, hs']
  have h_den_eq :
      ∀ᶠ n : ℕ in atTop,
        (∫ θ, gaussianPDFReal (a + b / √(n : ℝ)) (Real.toNNReal (1 / (n : ℝ))) θ * prior θ) =
          ∫ s in Set.univ, gaussianPDFReal 0 1 s * prior (a + (b + s) / √(n : ℝ)) := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [setIntegral_univ]
    exact integral_gaussianPDFReal_mul_affine_eq hn a b prior
  have h_num :
      Tendsto (fun n : ℕ ↦
        ∫ θ in Set.Iio (a + (b - k) / √(n : ℝ)),
          gaussianPDFReal (a + b / √(n : ℝ)) (Real.toNNReal (1 / (n : ℝ))) θ * prior θ)
        atTop (𝓝 (prior a * ∫ s in Set.Iio (-k), gaussianPDFReal 0 1 s)) :=
    (tendsto_setIntegral_gaussianPDFReal_mul_prior hprior_nonneg hprior_int hprior_cont b
      measurableSet_Iio).congr' (EventuallyEq.symm h_num_eq)
  have h_den :
      Tendsto (fun n : ℕ ↦
        ∫ θ, gaussianPDFReal (a + b / √(n : ℝ)) (Real.toNNReal (1 / (n : ℝ))) θ * prior θ)
        atTop (𝓝 (prior a)) := by
    have h1 :=
      (tendsto_setIntegral_gaussianPDFReal_mul_prior hprior_nonneg hprior_int hprior_cont b
        MeasurableSet.univ).congr' (EventuallyEq.symm h_den_eq)
    rw [setIntegral_univ, integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one] at h1
    exact h1
  have h_ratio := h_num.div h_den hprior_pos.ne'
  have h_lim_eq :
      (prior a * ∫ s in Set.Iio (-k), gaussianPDFReal 0 1 s) / prior a =
        (gaussianReal 0 1).real (Set.Iio (-k)) := by
    rw [mul_div_cancel_left₀ _ hprior_pos.ne', measureReal_def,
      gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Iio (-k)),
      ENNReal.toReal_ofReal
        (setIntegral_nonneg measurableSet_Iio fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)]
  rwa [h_lim_eq] at h_ratio

/-- Appendix asymptotic equivalence in CDF form (`main.tex:528`): under the hypotheses of
`tendsto_posterior_leftTail_freq_ci`, the posterior left-tail probability converges to
`cdf (gaussianReal 0 1) (-k)`. -/
theorem tendsto_posterior_leftTail_freq_ci_cdf {prior : ℝ → ℝ} (hprior_nonneg : ∀ θ, 0 ≤ prior θ)
    (hprior_int : Integrable prior volume) {a : ℝ} (hprior_cont : ContinuousAt prior a)
    (hprior_pos : 0 < prior a) (b k : ℝ) :
    Tendsto (fun n : ℕ ↦
      (∫ θ in Set.Iio (a + (b - k) / √n),
          gaussianPDFReal (a + b / √n) (Real.toNNReal (1 / (n : ℝ))) θ * prior θ) /
        (∫ θ, gaussianPDFReal (a + b / √n) (Real.toNNReal (1 / (n : ℝ))) θ * prior θ))
      atTop (𝓝 (cdf (gaussianReal 0 1) (-k))) := by
  have hns : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [← show (gaussianReal 0 1).real (Set.Iio (-k)) = cdf (gaussianReal 0 1) (-k) by
    rw [measureReal_congr (Iio_ae_eq_Iic' (hns.measure_singleton (-k))), ← cdf_eq_real]]
  exact tendsto_posterior_leftTail_freq_ci hprior_nonneg hprior_int hprior_cont hprior_pos b k

end GeneralAppendixAsymptotics

section TwoNormalMixtureAsymptotics

/-- The two-Normal mixture prior density satisfies the regularity and positivity conditions of
`tendsto_posterior_leftTail_freq_ci` at every point `a : ℝ` when `0 < p₀, 0 < p₁, 0 < g₀`. -/
private lemma twoModelPriorDensity_gaussian_regularity {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    {g₀ : ℝ} (hg₀ : 0 < g₀) (g₁ a : ℝ) :
    let prior := twoModelPriorDensity p₀ p₁
      (gaussianPDFReal 0 (Real.toNNReal g₀)) (gaussianPDFReal 0 (Real.toNNReal g₁))
    (∀ θ, 0 ≤ prior θ) ∧ Integrable prior volume ∧ ContinuousAt prior a ∧ 0 < prior a := by
  intro prior
  have h_eq :
      prior = fun θ ↦
        p₀ * gaussianPDFReal 0 (Real.toNNReal g₀) θ +
          p₁ * gaussianPDFReal 0 (Real.toNNReal g₁) θ := by
    ext θ
    simp [prior]
  refine ⟨fun θ ↦ ?_, ?_, ?_, ?_⟩
  · rw [h_eq]
    exact add_nonneg (mul_nonneg hp₀.le (gaussianPDFReal_nonneg _ _ _))
      (mul_nonneg hp₁.le (gaussianPDFReal_nonneg _ _ _))
  · rw [h_eq]
    exact ((integrable_gaussianPDFReal 0 _).const_mul p₀).add
      ((integrable_gaussianPDFReal 0 _).const_mul p₁)
  · have hcont : Continuous prior := by
      rw [h_eq]
      simp only [gaussianPDFReal_def]
      fun_prop
    exact hcont.continuousAt
  · rw [h_eq]
    have hg₀_ne : Real.toNNReal g₀ ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero]
      exact not_le.mpr hg₀
    have h0 : 0 < p₀ * gaussianPDFReal 0 (Real.toNNReal g₀) a :=
      mul_pos hp₀ (gaussianPDFReal_pos 0 _ a hg₀_ne)
    have h1 : 0 ≤ p₁ * gaussianPDFReal 0 (Real.toNNReal g₁) a :=
      mul_nonneg hp₁.le (gaussianPDFReal_nonneg _ _ _)
    linarith

/-- Expresses `(normalMixturePosterior p₀ p₁ n (zStat y) g₀ g₁).real s` for `n ≠ 0` and sample
`y : Fin n → ℝ` as a ratio of `gaussianPDFReal (sampleMean y) (1 / n)`-weighted integrals
whenever `zStat y = √n * sampleMean y`. -/
private lemma normalMixturePosterior_real_eq_gaussianPDFReal_ratio {p₀ p₁ : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) {n : ℕ} (hn : n ≠ 0) (y : Fin n → ℝ)
    (hz : zStat y = √n * sampleMean y) {g₀ g₁ : ℝ} (hg₀ : 0 < g₀) (hg₁ : 0 < g₁)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (normalMixturePosterior p₀ p₁ n (zStat y) g₀ g₁).real s =
      (∫ θ in s, gaussianPDFReal (sampleMean y) (Real.toNNReal (1 / (n : ℝ))) θ *
          twoModelPriorDensity p₀ p₁
            (gaussianPDFReal 0 (Real.toNNReal g₀)) (gaussianPDFReal 0 (Real.toNNReal g₁)) θ) /
        (∫ θ, gaussianPDFReal (sampleMean y) (Real.toNNReal (1 / (n : ℝ))) θ *
          twoModelPriorDensity p₀ p₁
            (gaussianPDFReal 0 (Real.toNNReal g₀)) (gaussianPDFReal 0 (Real.toNNReal g₁)) θ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [normalMixturePosterior_real_eq_integral_ratio hp₀ hp₁ hn y hg₀ hg₁ hs]
  let c : ℝ :=
    (√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i, (y i - sampleMean y) ^ 2) / 2) *
      √(2 * Real.pi * (1 / (n : ℝ)))
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  have h_lik_eq :
      ∀ θ : ℝ,
        normalLikProd y θ =
          c * gaussianPDFReal (sampleMean y) (Real.toNNReal (1 / (n : ℝ))) θ := by
    intro θ
    rw [normalLikProd_eq hn y θ, hz, gaussianPDFReal_def, Real.coe_toNNReal _ (by positivity)]
    have hsqrt_2pin : 0 < √(2 * Real.pi * (1 / (n : ℝ))) := by positivity
    have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn_pos.le
    have hexp_eq :
        -(√(n : ℝ) * sampleMean y - θ * √(n : ℝ)) ^ 2 / 2 =
          -(θ - sampleMean y) ^ 2 / (2 * (1 / (n : ℝ))) := by
      have hsub : (√(n : ℝ) * sampleMean y - θ * √(n : ℝ)) ^ 2 =
          (√(n : ℝ) * √(n : ℝ)) * (θ - sampleMean y) ^ 2 := by ring
      rw [hsub, hsq]
      field_simp [hn_pos.ne']
    dsimp [c]
    rw [hexp_eq]
    field_simp [hsqrt_2pin.ne']
  simp_rw [h_lik_eq, mul_assoc, integral_const_mul]
  exact mul_div_mul_left _ _ hc_pos.ne'

/-- Direct two-Normal mixture prior specialization of `tendsto_posterior_leftTail_freq_ci`
(`main.tex`, lines 234–235 and 531): the normalized prior-weighted Gaussian likelihood left-tail
probability below `freqLowerBound (a + b / √n) n A` converges to `A` as `n → ∞`. -/
theorem tendsto_twoNormalPrior_leftTail_freqLowerBound {p₀ p₁ : ℝ} (hp₀ : 0 < p₀)
    (hp₁ : 0 < p₁) {g₀ : ℝ} (hg₀ : 0 < g₀) (g₁ a b : ℝ) {A : ℝ}
    (hA0 : 0 < A) (hA1 : A < 1) :
    Tendsto (fun n : ℕ ↦
      (∫ θ in Set.Iio (freqLowerBound (a + b / √n) n A),
          gaussianPDFReal (a + b / √n) (Real.toNNReal (1 / (n : ℝ))) θ *
            twoModelPriorDensity p₀ p₁
              (gaussianPDFReal 0 (Real.toNNReal g₀)) (gaussianPDFReal 0 (Real.toNNReal g₁)) θ) /
        (∫ θ, gaussianPDFReal (a + b / √n) (Real.toNNReal (1 / (n : ℝ))) θ *
          twoModelPriorDensity p₀ p₁
            (gaussianPDFReal 0 (Real.toNNReal g₀)) (gaussianPDFReal 0 (Real.toNNReal g₁)) θ))
      atTop (𝓝 A) := by
  obtain ⟨hnn, hint, hcont, hpos⟩ := twoModelPriorDensity_gaussian_regularity hp₀ hp₁ hg₀ g₁ a
  let k : ℝ := -(gaussianReal 0 1).quantile A
  have h_gen := tendsto_posterior_leftTail_freq_ci hnn hint hcont hpos b k
  have hns : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h_lim_A : (gaussianReal 0 1).real (Set.Iio (-k)) = A := by
    have hnegk : -k = (gaussianReal 0 1).quantile A := neg_neg _
    rw [hnegk, measureReal_congr (Iio_ae_eq_Iic' (hns.measure_singleton _)), ← cdf_eq_real,
      Measure.cdf_quantile_of_noAtoms _ hA0 hA1]
  rw [h_lim_A] at h_gen
  refine h_gen.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n _
  have hci_eq : freqLowerBound (a + b / √(n : ℝ)) n A = a + (b - k) / √(n : ℝ) := by
    rw [freqLowerBound_eq_add n hA0 hA1]
    dsimp [k]
    ring
  rw [hci_eq]

/-- Asymptotic equivalence of model-averaged posterior tail probability and frequentist
confidence level (`main.tex`, lines 234–235 and 531): along any sample trajectory `y n : Fin n → ℝ`
with sample mean `sampleMean (y n) = a + b / √n` and `zStat (y n) = a * √n + b`, the two-Normal
mixture posterior probability `Pr(θ < CI_A | data)` converges to `A` as `n → ∞` for `0 < A < 1`. -/
theorem tendsto_normalMixturePosterior_freqLowerBound {p₀ p₁ : ℝ} (hp₀ : 0 < p₀)
    (hp₁ : 0 < p₁) {g₀ g₁ : ℝ} (hg₀ : 0 < g₀) (hg₁ : 0 < g₁)
    (y : (n : ℕ) → Fin n → ℝ) (a b : ℝ)
    (hmean : ∀ᶠ n : ℕ in atTop, sampleMean (y n) = a + b / √n)
    (hz : ∀ᶠ n : ℕ in atTop, zStat (y n) = a * √n + b) {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1) :
    Tendsto (fun n : ℕ ↦
      (normalMixturePosterior p₀ p₁ n (a * √n + b) g₀ g₁).real
        (Set.Iio (freqLowerBound (a + b / √n) n A)))
      atTop (𝓝 A) := by
  refine (tendsto_twoNormalPrior_leftTail_freqLowerBound hp₀ hp₁ hg₀ g₁ a b hA0 hA1).congr' ?_
  filter_upwards [eventually_ne_atTop 0, hmean, hz] with n hn hmean_n hz_n
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  have hz_rel : zStat (y n) = √(n : ℝ) * sampleMean (y n) := by
    rw [hz_n, hmean_n]; field_simp [hsqrt_pos.ne']
  rw [← hz_n, normalMixturePosterior_real_eq_gaussianPDFReal_ratio hp₀ hp₁ hn (y n) hz_rel hg₀ hg₁
    measurableSet_Iio, hmean_n]

/-- Specialization at `a = 0` (`main.tex`, lines 234 and 531): for any sample trajectory
`y n : Fin n → ℝ` with `sampleMean (y n) = b / √n` and fixed standardized statistic
`zStat (y n) = b`, the two-Normal mixture posterior probability `Pr(θ < 0 | data)` converges as
`n → ∞` to `(gaussianReal 0 1).real (Set.Iio (-b))` (which equals `Φ(-b)`, e.g.,
`Φ(-1.645) ≈ 0.05` when `b = 1.645`), rather than `0`. -/
theorem tendsto_normalMixturePosterior_zero_of_fixed_z {p₀ p₁ : ℝ} (hp₀ : 0 < p₀)
    (hp₁ : 0 < p₁) {g₀ g₁ : ℝ} (hg₀ : 0 < g₀) (hg₁ : 0 < g₁)
    (y : (n : ℕ) → Fin n → ℝ) (b : ℝ)
    (hmean : ∀ᶠ n : ℕ in atTop, sampleMean (y n) = b / √n)
    (hz : ∀ᶠ n : ℕ in atTop, zStat (y n) = b) :
    Tendsto (fun n : ℕ ↦
      (normalMixturePosterior p₀ p₁ n b g₀ g₁).real (Set.Iio 0))
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iio (-b)))) := by
  obtain ⟨hnn, hint, hcont, hpos⟩ := twoModelPriorDensity_gaussian_regularity hp₀ hp₁ hg₀ g₁ 0
  refine (tendsto_posterior_leftTail_freq_ci hnn hint hcont hpos b b).congr' ?_
  filter_upwards [eventually_ne_atTop 0, hmean, hz] with n hn hmean_n hz_n
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  have hz_rel : zStat (y n) = √(n : ℝ) * sampleMean (y n) := by
    rw [hz_n, hmean_n]; field_simp [hsqrt_pos.ne']
  conv_rhs => rw [← hz_n]
  rw [normalMixturePosterior_real_eq_gaussianPDFReal_ratio hp₀ hp₁ hn (y n) hz_rel hg₀ hg₁
    measurableSet_Iio, hmean_n]
  simp only [zero_add, sub_self, zero_div]

/-- Specialization at `a = 0` in CDF form (`main.tex`, lines 234 and 531):
`Pr(θ < 0 | data) → cdf (gaussianReal 0 1) (-b)` as `n → ∞` for fixed `z = b`. -/
theorem tendsto_normalMixturePosterior_zero_of_fixed_z_cdf {p₀ p₁ : ℝ} (hp₀ : 0 < p₀)
    (hp₁ : 0 < p₁) {g₀ g₁ : ℝ} (hg₀ : 0 < g₀) (hg₁ : 0 < g₁)
    (y : (n : ℕ) → Fin n → ℝ) (b : ℝ)
    (hmean : ∀ᶠ n : ℕ in atTop, sampleMean (y n) = b / √n)
    (hz : ∀ᶠ n : ℕ in atTop, zStat (y n) = b) :
    Tendsto (fun n : ℕ ↦
      (normalMixturePosterior p₀ p₁ n b g₀ g₁).real (Set.Iio 0))
      atTop (𝓝 (cdf (gaussianReal 0 1) (-b))) := by
  have hns : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [← show (gaussianReal 0 1).real (Set.Iio (-b)) = cdf (gaussianReal 0 1) (-b) by
    rw [measureReal_congr (Iio_ae_eq_Iic' (hns.measure_singleton (-b))), ← cdf_eq_real]]
  exact tendsto_normalMixturePosterior_zero_of_fixed_z hp₀ hp₁ hg₀ hg₁ y b hmean hz

end TwoNormalMixtureAsymptotics

end Papers.arxiv_2210_00029
