module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Krzysztof Burnecki,
   Samudrajit Thapa, Agnieszka Wyłomańska, Aleksei Chechkin, "Fractional Brownian motion with
   random Hurst exponent: accelerating diffusion and persistence transitions", arXiv:2206.03818
   (v1), https://arxiv.org/abs/2206.03818v1, DOI: https://doi.org/10.1063/5.0101913. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Papers.arxiv_2206_03818.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Fractional Gaussian Noise: Stationarity, Autocovariance, Asymptotics, and Persistence

Formalization of Section 2 (`\label{inc}`, `\label{ACVF_FGN}`–`\label{ACVF_FGN_2}`, ll. 180–199)
of Balcerek et al. (`arXiv:2206.03818v1`):

1. **Stationarity** (`fgnIncrement_stationary`): finite-dimensional distributions of the increment
   process `b_H^Δ(t) = B_H(t + Δ) - B_H(t)` are invariant under time shifts `t ↦ t + h`.
2. **Autocovariance function** (`fgnIncrement_covariance`):
   `Cov(b_H^Δ(0), b_H^Δ(τ)) = fgnACVF H τ Δ`.
3. **Small- and large-lag asymptotics** (`tendsto_fgnACVF_shortLag`, `tendsto_fgnACVF_longLag`):
   `C_H(τ, Δ) ~ Δ^{2H} (1 - (τ/Δ)^{2H})` as `τ → 0⁺` and
   `C_H(τ, Δ) ~ Δ^2 H (2H - 1) τ^{2H - 2}` as `τ → ∞`.
4. **Persistence vs. anti-persistence** (`fgnACVF_pos_of_gt_half`,
   `not_summable_fgnACVF_of_gt_half`, `fgnACVF_neg_of_lt_half`, `summable_abs_fgnACVF_of_lt_half`):
   positive correlation and non-summable long-range dependence for `1 / 2 < H < 1`, versus
   negative correlation for `τ ≥ Δ` and summable short-range dependence for `0 < H < 1 / 2`.

## Main declarations

* `Papers.arxiv_2206_03818.fgnIncrement_stationary`
* `Papers.arxiv_2206_03818.fgnIncrement_covariance`
* `Papers.arxiv_2206_03818.tendsto_fgnACVF_shortLag`
* `Papers.arxiv_2206_03818.tendsto_fgnACVF_longLag`
* `Papers.arxiv_2206_03818.fgnACVF_pos_of_gt_half`
* `Papers.arxiv_2206_03818.not_summable_fgnACVF_of_gt_half`
* `Papers.arxiv_2206_03818.fgnACVF_neg_of_lt_half`
* `Papers.arxiv_2206_03818.summable_abs_fgnACVF_of_lt_half`

## Source correspondence

Compiled source `Chaos_text.tex` (`arXiv:2206.03818v1`):
* Section 2, ll. 180–199: FGN stationarity, ACVF, small/large-lag asymptotics, and persistence.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_03818

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Fractional Gaussian noise: stationarity, ACVF, asymptotics & persistence (ll. 180–199) -/

section FractionalGaussianNoise

private lemma isGaussianProcess_fgnIncrement_shift {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hgp : IsGaussianProcess X P) (Δ h : ℝ≥0) :
    IsGaussianProcess (fun t ω ↦ fgnIncrement X Δ (t + h) ω) P := by
  classical
  refine hgp.of_isGaussianProcess fun t ↦ ?_
  let I : Finset ℝ≥0 := {t + h, t + h + Δ}
  refine ⟨I, ContinuousLinearMap.proj ⟨t + h + Δ, Finset.mem_insert_of_mem (by simp)⟩ -
    ContinuousLinearMap.proj ⟨t + h, Finset.mem_insert_self _ _⟩, fun ω ↦ ?_⟩
  simp [fgnIncrement_apply, I]

private lemma covariance_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ g₁ g₂ : Ω → ℝ} (hf : f₁ =ᵐ[P] f₂) (hg : g₁ =ᵐ[P] g₂) :
    cov[f₁, g₁; P] = cov[f₂, g₂; P] := by
  simp only [covariance, integral_congr_ae hf, integral_congr_ae hg]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with ω hωf hωg
  rw [hωf, hωg]

private lemma covariance_fgnIncrement_shift {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ} {Z : ℝ≥0 → Ω → ℝ}
    (hZ_mem : ∀ r : ℝ≥0, MemLp (Z r) 2 P)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = fbmCov H s t)
    (Δ h s t : ℝ≥0) :
    cov[fgnIncrement Z Δ (s + h), fgnIncrement Z Δ (t + h); P] =
      cov[fgnIncrement Z Δ s, fgnIncrement Z Δ t; P] := by
  have hexp : ∀ r₁ r₂ : ℝ≥0,
      cov[fgnIncrement Z Δ r₁, fgnIncrement Z Δ r₂; P] =
        fbmCov H (r₁ + Δ) (r₂ + Δ) - fbmCov H (r₁ + Δ) r₂ -
          fbmCov H r₁ (r₂ + Δ) + fbmCov H r₁ r₂ := fun r₁ r₂ ↦ by
    change cov[Z (r₁ + Δ) - Z r₁, Z (r₂ + Δ) - Z r₂; P] = _
    rw [covariance_sub_left (hZ_mem _) (hZ_mem _) ((hZ_mem _).sub (hZ_mem _)),
      covariance_sub_right (hZ_mem _) (hZ_mem _) (hZ_mem _),
      covariance_sub_right (hZ_mem _) (hZ_mem _) (hZ_mem _),
      hZ_cov, hZ_cov, hZ_cov, hZ_cov]
    ring
  rw [hexp (s + h) (t + h), hexp s t]
  simp only [fbmCov_apply]
  push_cast
  have e1 : |(t : ℝ) + (h : ℝ) + (Δ : ℝ) - ((s : ℝ) + (h : ℝ) + (Δ : ℝ))| =
      |(t : ℝ) + (Δ : ℝ) - ((s : ℝ) + (Δ : ℝ))| := by congr 1; ring
  have e2 : |(t : ℝ) + (h : ℝ) - ((s : ℝ) + (h : ℝ) + (Δ : ℝ))| =
      |(t : ℝ) - ((s : ℝ) + (Δ : ℝ))| := by congr 1; ring
  have e3 : |(t : ℝ) + (h : ℝ) + (Δ : ℝ) - ((s : ℝ) + (h : ℝ))| =
      |(t : ℝ) + (Δ : ℝ) - (s : ℝ)| := by congr 1; ring
  have e4 : |(t : ℝ) + (h : ℝ) - ((s : ℝ) + (h : ℝ))| = |(t : ℝ) - (s : ℝ)| := by
    congr 1; ring
  rw [e1, e2, e3, e4]; ring

/-- **Stationarity of fractional Gaussian noise** (`\label{inc}`, ll. 180–185): for any FBM `X`
and step `Δ : ℝ≥0`, the shifted increment process `{b_H^Δ(t + h)}_{t ≥ 0}` has the same
finite-dimensional distributions as `{b_H^Δ(t)}_{t ≥ 0}` for every `h : ℝ≥0`. -/
theorem fgnIncrement_stationary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (Δ h : ℝ≥0) (I : Finset ℝ≥0) :
    P.map (fun ω ↦ I.restrict (fun t ↦ fgnIncrement X Δ (t + h) ω)) =
      P.map (fun ω ↦ I.restrict (fun t ↦ fgnIncrement X Δ t ω)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ (hX.aemeasurable t).mk (X t) ω
  have hZ_meas : ∀ t, Measurable (Z t) := fun t ↦ (hX.aemeasurable t).measurable_mk
  have hXZ : ∀ t, X t =ᵐ[P] Z t := fun t ↦ (hX.aemeasurable t).ae_eq_mk
  have hZ_gp : IsGaussianProcess Z P := hX.isGaussianProcess.congr hXZ
  have hZ_mem : ∀ r, MemLp (Z r) 2 P := fun r ↦ (hZ_gp.hasGaussianLaw_eval r).memLp_two
  have hZ_int : ∀ r, Integrable (Z r) P := fun r ↦ (hZ_mem r).integrable one_le_two
  have hZ_mean : ∀ t, ∫ ω, Z t ω ∂P = 0 := fun t ↦ by
    rw [← integral_congr_ae (hXZ t), hX.integral_eval t]
  have hZ_cov : ∀ s t, cov[Z s, Z t; P] = fbmCov H s t := fun s t ↦ by
    rw [← covariance_congr_ae (hXZ s) (hXZ t), hX.covariance_eval s t]
  let Y₁ : ℝ≥0 → Ω → ℝ := fun t ω ↦ fgnIncrement Z Δ (t + h) ω
  let Y₂ : ℝ≥0 → Ω → ℝ := fun t ω ↦ fgnIncrement Z Δ t ω
  have hm_inc : ∀ r, Measurable (fgnIncrement Z Δ r) :=
    fun r ↦ (hZ_meas (r + Δ)).sub (hZ_meas r)
  have hm1 : ∀ t, ∫ ω, Y₁ t ω ∂P = 0 := fun t ↦ by
    simp only [Y₁, fgnIncrement_apply, integral_sub (hZ_int _) (hZ_int _), hZ_mean, sub_self]
  have hm2 : ∀ t, ∫ ω, Y₂ t ω ∂P = 0 := fun t ↦ by
    simp only [Y₂, fgnIncrement_apply, integral_sub (hZ_int _) (hZ_int _), hZ_mean, sub_self]
  have hgp0 : IsGaussianProcess Y₂ P := by
    have h0 := isGaussianProcess_fgnIncrement_shift hZ_gp Δ 0
    simpa only [add_zero] using h0
  obtain ⟨hK, hmap1⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    (fun t ↦ hm_inc (t + h)) (isGaussianProcess_fgnIncrement_shift hZ_gp Δ h)
    hm1 (fun s t ↦ covariance_fgnIncrement_shift hZ_mem hZ_cov Δ h s t)
  obtain ⟨_, hmap2⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    hm_inc hgp0 hm2 (fun _ _ ↦ rfl)
  have hpath : P.map (fun ω t ↦ Y₁ t ω) = P.map (fun ω t ↦ Y₂ t ω) := hmap1.trans hmap2.symm
  have h_ae1 : P.map (fun ω ↦ I.restrict (fun t ↦ fgnIncrement X Δ (t + h) ω)) =
      P.map (fun ω ↦ I.restrict (fun t ↦ Y₁ t ω)) := by
    refine Measure.map_congr ?_
    have hall : ∀ᵐ ω ∂P, ∀ i : I,
        X (i.1 + h + Δ) ω = Z (i.1 + h + Δ) ω ∧ X (i.1 + h) ω = Z (i.1 + h) ω :=
      ae_all_iff.mpr fun i ↦ (hXZ (i.1 + h + Δ)).and (hXZ (i.1 + h))
    filter_upwards [hall] with ω hω
    ext i
    exact congrArg₂ (· - ·) (hω i).1 (hω i).2
  have h_ae2 : P.map (fun ω ↦ I.restrict (fun t ↦ fgnIncrement X Δ t ω)) =
      P.map (fun ω ↦ I.restrict (fun t ↦ Y₂ t ω)) := by
    refine Measure.map_congr ?_
    have hall : ∀ᵐ ω ∂P, ∀ i : I,
        X (i.1 + Δ) ω = Z (i.1 + Δ) ω ∧ X i.1 ω = Z i.1 ω :=
      ae_all_iff.mpr fun i ↦ (hXZ (i.1 + Δ)).and (hXZ i.1)
    filter_upwards [hall] with ω hω
    ext i
    exact congrArg₂ (· - ·) (hω i).1 (hω i).2
  rw [h_ae1, h_ae2]
  change P.map (I.restrict ∘ fun ω t ↦ Y₁ t ω) = P.map (I.restrict ∘ fun ω t ↦ Y₂ t ω)
  rw [← Measure.map_map (Finset.measurable_restrict I)
      (measurable_pi_iff.mpr fun t ↦ hm_inc (t + h)),
    ← Measure.map_map (Finset.measurable_restrict I) (measurable_pi_iff.mpr hm_inc)]
  exact congrArg (Measure.map I.restrict) hpath

/-- **Autocovariance function of fractional Gaussian noise** (`\label{ACVF_FGN}`, ll. 186–189):
for `0 < H` and `Δ, τ : ℝ≥0`, `cov[b_H^Δ(0), b_H^Δ(τ); P] = fgnACVF H (τ : ℝ) (Δ : ℝ)`. -/
theorem fgnIncrement_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ}
    (hH0 : 0 < H) {X : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P) (Δ τ : ℝ≥0) :
    cov[fgnIncrement X Δ 0, fgnIncrement X Δ τ; P] = fgnACVF H (τ : ℝ) (Δ : ℝ) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hi : ∀ r : ℝ≥0, MemLp (X r) 2 P :=
    fun r ↦ (hX.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
  change cov[X (0 + Δ) - X 0, X (τ + Δ) - X τ; P] = _
  rw [covariance_sub_left (hi _) (hi _) ((hi _).sub (hi _)),
    covariance_sub_right (hi _) (hi _) (hi _),
    covariance_sub_right (hi _) (hi _) (hi _),
    zero_add, hX.covariance_eval, hX.covariance_eval, hX.covariance_eval, hX.covariance_eval,
    fbmCov_zero_left hH0.ne', fbmCov_zero_left hH0.ne',
    fbmCov_apply, fbmCov_apply, fgnACVF_apply]
  push_cast
  have habs : |(τ : ℝ) + (Δ : ℝ) - (Δ : ℝ)| = (τ : ℝ) := by
    rw [add_sub_cancel_right, abs_of_nonneg (NNReal.coe_nonneg τ)]
  rw [habs]; ring

/-- **Small-lag asymptotic of the FGN autocovariance** (`\label{ACVF_FGN_1}`, ll. 190–193): for
`0 < H < 1` and `0 < Δ`,
`(C_H(τ, Δ) - Δ^{2H}(1 - (τ/Δ)^{2H})) / τ^{2H} → 0` as `τ → 0⁺`. -/
theorem tendsto_fgnACVF_shortLag {H Δ : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hΔ : 0 < Δ) :
    Tendsto
      (fun τ : ℝ ↦
        (fgnACVF H τ Δ - Δ ^ (2 * H) * (1 - (τ / Δ) ^ (2 * H))) / τ ^ (2 * H))
      (𝓝[>] 0) (𝓝 0) := by
  let C : ℝ := 2 * H * |2 * H - 1| * (Δ / 2) ^ (2 * H - 2)
  have hbound : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      |(fgnACVF H τ Δ - Δ ^ (2 * H) * (1 - (τ / Δ) ^ (2 * H))) / τ ^ (2 * H)| ≤
        C * τ ^ (2 - 2 * H) := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (half_pos hΔ)] with τ (hτ0 : 0 < τ) hτ_half
    have hτΔ : τ < Δ := by linarith [hτ_half.2]
    have habs : |τ - Δ| = Δ - τ := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hτΔ)]
    have hdiff : fgnACVF H τ Δ - Δ ^ (2 * H) * (1 - (τ / Δ) ^ (2 * H)) =
        (1 / 2 : ℝ) * (((Δ + τ) ^ (2 * H) - Δ ^ (2 * H)) +
          ((Δ - τ) ^ (2 * H) - Δ ^ (2 * H))) := by
      rw [fgnACVF_apply, add_comm τ Δ, habs, Real.div_rpow hτ0.le hΔ.le]
      have hdiv : Δ ^ (2 * H) * (τ ^ (2 * H) / Δ ^ (2 * H)) = τ ^ (2 * H) :=
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hΔ _).ne'
      linarith [hdiv]
    obtain ⟨c₁, hc₁, hmvt₁⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (2 * H))
      (fun x : ℝ ↦ 2 * H * x ^ (2 * H - 1)) (by linarith : Δ < Δ + τ)
      (fun x hx ↦ (Real.continuousAt_rpow_const x (2 * H)
        (Or.inl (by linarith [hx.1] : x ≠ 0))).continuousWithinAt)
      fun x hx ↦ hasDerivAt_rpow_const (p := 2 * H) (Or.inl (by linarith [hx.1] : x ≠ 0))
    obtain ⟨c₂, hc₂, hmvt₂⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (2 * H))
      (fun x : ℝ ↦ 2 * H * x ^ (2 * H - 1)) (by linarith : Δ - τ < Δ)
      (fun x hx ↦ (Real.continuousAt_rpow_const x (2 * H)
        (Or.inl (by linarith [hx.1, hτ_half.2] : x ≠ 0))).continuousWithinAt)
      fun x hx ↦ hasDerivAt_rpow_const (p := 2 * H)
        (Or.inl (by linarith [hx.1, hτ_half.2] : x ≠ 0))
    have hc₂_pos : 0 < c₂ := by linarith [hc₂.1, hτ_half.2]
    have hc₁_pos : 0 < c₁ := by linarith [hc₁.1]
    obtain ⟨c₃, hc₃, hmvt₃⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (2 * H - 1))
      (fun x : ℝ ↦ (2 * H - 1) * x ^ (2 * H - 2)) (hc₂.2.trans hc₁.1)
      (fun x hx ↦ (Real.continuousAt_rpow_const x (2 * H - 1)
        (Or.inl (by linarith [hx.1] : x ≠ 0))).continuousWithinAt)
      fun x hx ↦ (hasDerivAt_rpow_const (p := 2 * H - 1)
        (Or.inl (by linarith [hx.1] : x ≠ 0))).congr_deriv (by ring_nf)
    have hc₃_ge : Δ / 2 ≤ c₃ := by linarith [hc₃.1, hc₂.1, hτ_half.2]
    have hcomb : ((Δ + τ) ^ (2 * H) - Δ ^ (2 * H)) + ((Δ - τ) ^ (2 * H) - Δ ^ (2 * H)) =
        2 * H * (2 * H - 1) * c₃ ^ (2 * H - 2) * (c₁ - c₂) * τ := by
      have ha : (Δ + τ) ^ (2 * H) - Δ ^ (2 * H) = 2 * H * c₁ ^ (2 * H - 1) * τ := by
        have h1' := (eq_div_iff (by linarith : Δ + τ - Δ ≠ 0)).mp hmvt₁
        linarith
      have hb : (Δ - τ) ^ (2 * H) - Δ ^ (2 * H) = -(2 * H * c₂ ^ (2 * H - 1) * τ) := by
        have h2' := (eq_div_iff (by linarith : Δ - (Δ - τ) ≠ 0)).mp hmvt₂
        linarith
      have hc' : c₁ ^ (2 * H - 1) - c₂ ^ (2 * H - 1) =
          (2 * H - 1) * c₃ ^ (2 * H - 2) * (c₁ - c₂) :=
        ((eq_div_iff (sub_ne_zero.mpr (hc₂.2.trans hc₁.1).ne')).mp hmvt₃).symm
      rw [ha, hb]
      have hfac : 2 * H * c₁ ^ (2 * H - 1) * τ + -(2 * H * c₂ ^ (2 * H - 1) * τ) =
          2 * H * (c₁ ^ (2 * H - 1) - c₂ ^ (2 * H - 1)) * τ := by ring
      rw [hfac, hc']; ring
    have hc_gap : |c₁ - c₂| ≤ 2 * τ := by
      rw [abs_le]; constructor <;> linarith [hc₁.1, hc₁.2, hc₂.1, hc₂.2]
    have hc₃_pow : c₃ ^ (2 * H - 2) ≤ (Δ / 2) ^ (2 * H - 2) :=
      Real.rpow_le_rpow_of_nonpos (half_pos hΔ) hc₃_ge (by linarith)
    have hnum_le : |fgnACVF H τ Δ - Δ ^ (2 * H) * (1 - (τ / Δ) ^ (2 * H))| ≤
        C * τ ^ 2 := by
      rw [hdiff, hcomb]
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hH0,
        abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le (half_pos hΔ) hc₃_ge) _),
        abs_of_pos hτ0]
      calc (1 / 2 : ℝ) * (2 * H * |2 * H - 1| * c₃ ^ (2 * H - 2) * |c₁ - c₂| * τ)
          ≤ (1 / 2 : ℝ) * (2 * H * |2 * H - 1| * (Δ / 2) ^ (2 * H - 2) * (2 * τ) * τ) := by
              gcongr
        _ = C * τ ^ 2 := by dsimp [C]; ring
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ0 _)]
    calc |fgnACVF H τ Δ - Δ ^ (2 * H) * (1 - (τ / Δ) ^ (2 * H))| / τ ^ (2 * H)
        ≤ (C * τ ^ 2) / τ ^ (2 * H) := div_le_div_of_nonneg_right hnum_le
            (Real.rpow_pos_of_pos hτ0 _).le
      _ = C * τ ^ (2 - 2 * H) := by
          rw [mul_div_assoc, Real.rpow_sub hτ0, Real.rpow_two]
  have hzero : Tendsto (fun τ : ℝ ↦ C * τ ^ (2 - 2 * H)) (𝓝[>] 0) (𝓝 0) := by
    have hp : ContinuousAt (fun τ : ℝ ↦ τ ^ (2 - 2 * H)) 0 :=
      continuousAt_rpow_const 0 (2 - 2 * H) (Or.inr (by linarith))
    rw [ContinuousAt, Real.zero_rpow (by linarith)] at hp
    simpa [mul_zero] using (hp.mono_left nhdsWithin_le_nhds).const_mul C
  exact squeeze_zero_norm' hbound hzero

/-- **Large-lag asymptotic of the FGN autocovariance** (`\label{ACVF_FGN_2}`, ll. 194–197): for
`0 < H < 1`, `H ≠ 1 / 2`, and `0 < Δ`,
`C_H(τ, Δ) / (Δ^2 H (2H - 1) τ^{2H - 2}) → 1` as `τ → ∞`. -/
theorem tendsto_fgnACVF_longLag {H Δ : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hH_half : H ≠ 1 / 2)
    (hΔ : 0 < Δ) :
    Tendsto
      (fun τ : ℝ ↦ fgnACVF H τ Δ / (Δ ^ 2 * H * (2 * H - 1) * τ ^ (2 * H - 2)))
      atTop (𝓝 1) := by
  have h2H_ne : 2 * H - 1 ≠ 0 := fun h ↦ hH_half (by linarith)
  let φ : ℝ → ℝ := fun x ↦ (1 + x) ^ (2 * H) + (1 - x) ^ (2 * H) - 2 -
    2 * H * (2 * H - 1) * x ^ 2
  let φ' : ℝ → ℝ := fun x ↦ 2 * H * ((1 + x) ^ (2 * H - 1) - (1 - x) ^ (2 * H - 1)) -
    4 * H * (2 * H - 1) * x
  have hφ_deriv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt φ (φ' x) x := fun x hx ↦ by
    have ha : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ (2 * H)) (2 * H * (1 + x) ^ (2 * H - 1)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).rpow_const
        (p := 2 * H) (Or.inl (by dsimp; linarith [hx.1]))
    have hb : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (2 * H)) (-(2 * H * (1 - x) ^ (2 * H - 1))) x := by
      simpa [mul_neg] using ((hasDerivAt_id x).const_sub 1).rpow_const
        (p := 2 * H) (Or.inl (by dsimp; linarith [hx.2]))
    have hc : HasDerivAt (fun y : ℝ ↦ 2 * H * (2 * H - 1) * y ^ 2)
        (2 * H * (2 * H - 1) * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (2 * H * (2 * H - 1))
    exact (((ha.add hb).sub_const 2).sub hc).congr_deriv (by dsimp [φ']; ring)
  have hφ'_slope : Tendsto (fun c : ℝ ↦ φ' c / c) (𝓝[>] 0) (𝓝 0) := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (2 * H - 1)) (2 * H - 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const
        (p := 2 * H - 1) (Or.inl (by simp))
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (2 * H - 1)) (-(2 * H - 1)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).rpow_const
        (p := 2 * H - 1) (Or.inl (by simp))
    have hs1 := hd1.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 (fun _ hx ↦ (Set.mem_Ioi.mp hx).ne'))
    have hs2 := hd2.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 (fun _ hx ↦ (Set.mem_Ioi.mp hx).ne'))
    have hcomb := ((hs1.sub hs2).const_mul (2 * H)).sub_const (4 * H * (2 * H - 1))
    have hzero_lim : 2 * H * ((2 * H - 1) - -(2 * H - 1)) - 4 * H * (2 * H - 1) = 0 := by ring
    rw [hzero_lim] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    simp only [smul_eq_mul, sub_zero, zero_add, add_zero, Real.one_rpow, φ']
    field_simp [hc.ne']; ring
  have hL1 : Tendsto (fun x : ℝ ↦ φ x / x ^ 2) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    rw [tendsto_order]
    refine ⟨fun a ha ↦ Filter.Eventually.of_forall fun _ ↦ lt_of_lt_of_le ha (norm_nonneg _),
      fun ε hε ↦ ?_⟩
    have h_ev := (tendsto_order.mp (tendsto_norm.comp hφ'_slope)).2 ε (by simpa using hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
    obtain ⟨δ, hδ0, hδ⟩ := h_ev
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ0 zero_lt_one)] with x hx
    have hx0 : 0 < x := hx.1
    have hxδ : x < δ := lt_of_lt_of_le hx.2 (min_le_left _ _)
    have hx1 : x < 1 := lt_of_lt_of_le hx.2 (min_le_right _ _)
    obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope φ φ' hx0
      (fun t ht ↦
        (hφ_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
      fun t ht ↦ hφ_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hφ0 : φ 0 = 0 := by norm_num [φ]
    rw [hφ0, sub_zero, sub_zero] at hmvt
    have hc_dist : dist c 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact lt_trans hc.2 hxδ
    have hc_bd : ‖φ' c / c‖ < ε := hδ hc_dist hc.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hx0)]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hc.1] at hc_bd
    have hφx : φ x = φ' c * x := ((eq_div_iff hx0.ne').mp hmvt).symm
    rw [hφx, abs_mul, abs_of_pos hx0]
    calc |φ' c| * x / x ^ 2 = |φ' c| / x := by field_simp [hx0.ne']
      _ ≤ |φ' c| / c := div_le_div_of_nonneg_left (abs_nonneg _) hc.1 hc.2.le
      _ < ε := hc_bd
  have hx_tendsto : Tendsto (fun τ : ℝ ↦ Δ / τ) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun τ : ℝ ↦ Δ * τ⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul Δ
      exact h0.congr fun τ ↦ (div_eq_mul_inv Δ τ).symm
    · filter_upwards [eventually_gt_atTop 0] with τ hτ
      exact div_pos hΔ hτ
  have hcomp := (((hL1.comp hx_tendsto).div_const (2 * (2 * H * (2 * H - 1)))).add_const
    (1 / 2 : ℝ)).mul_const (2 : ℝ)
  rw [zero_div, zero_add, one_div_mul_cancel two_ne_zero] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop Δ] with τ hτΔ
  have hτ0 : 0 < τ := hΔ.trans hτΔ
  rw [fgnACVF_apply, abs_of_pos (sub_pos.mpr hτΔ)]
  dsimp only [Function.comp_def, φ]
  have hnum : (1 + Δ / τ) ^ (2 * H) + (1 - Δ / τ) ^ (2 * H) - 2 =
      ((τ + Δ) ^ (2 * H) + (τ - Δ) ^ (2 * H) - 2 * τ ^ (2 * H)) / τ ^ (2 * H) := by
    have e1 : 1 + Δ / τ = (τ + Δ) / τ := by field_simp [hτ0.ne']
    have e2 : 1 - Δ / τ = (τ - Δ) / τ := by field_simp [hτ0.ne']
    rw [e1, e2, Real.div_rpow (by positivity) hτ0.le,
      Real.div_rpow (sub_nonneg.mpr hτΔ.le) hτ0.le]
    field_simp [(Real.rpow_pos_of_pos hτ0 _).ne']
  have hden : (Δ / τ) ^ 2 * (2 * (2 * H * (2 * H - 1))) =
      (4 * (Δ ^ 2 * H * (2 * H - 1) * τ ^ (2 * H - 2))) / τ ^ (2 * H) := by
    have hq : τ ^ (2 * H - 2) = τ ^ (2 * H) / τ ^ 2 := by
      rw [← Real.rpow_natCast τ 2, Nat.cast_ofNat, ← Real.rpow_sub hτ0]
    rw [hq, div_pow]
    field_simp [hτ0.ne', (Real.rpow_pos_of_pos hτ0 _).ne']; ring
  have hstep1 : (((1 + Δ / τ) ^ (2 * H) + (1 - Δ / τ) ^ (2 * H) - 2 -
      2 * H * (2 * H - 1) * (Δ / τ) ^ 2) / (Δ / τ) ^ 2) /
      (2 * (2 * H * (2 * H - 1))) + 1 / 2 =
      ((1 + Δ / τ) ^ (2 * H) + (1 - Δ / τ) ^ (2 * H) - 2) /
        ((Δ / τ) ^ 2 * (2 * (2 * H * (2 * H - 1)))) := by
    set x := Δ / τ
    set D := H * (2 * H - 1)
    have hx0 : x ≠ 0 := div_ne_zero hΔ.ne' hτ0.ne'
    have hD0 : D ≠ 0 := mul_ne_zero hH0.ne' h2H_ne
    field_simp; ring
  calc ((((1 + Δ / τ) ^ (2 * H) + (1 - Δ / τ) ^ (2 * H) - 2 -
          2 * H * (2 * H - 1) * (Δ / τ) ^ 2) / (Δ / τ) ^ 2) /
          (2 * (2 * H * (2 * H - 1))) + 1 / 2) * 2
      = (((1 + Δ / τ) ^ (2 * H) + (1 - Δ / τ) ^ (2 * H) - 2) /
          ((Δ / τ) ^ 2 * (2 * (2 * H * (2 * H - 1))))) * 2 := by rw [hstep1]
    _ = (((τ + Δ) ^ (2 * H) + (τ - Δ) ^ (2 * H) - 2 * τ ^ (2 * H)) / τ ^ (2 * H)) /
          ((4 * (Δ ^ 2 * H * (2 * H - 1) * τ ^ (2 * H - 2))) / τ ^ (2 * H)) * 2 := by
          rw [hnum, hden]
    _ = ((τ + Δ) ^ (2 * H) + (τ - Δ) ^ (2 * H) - 2 * τ ^ (2 * H)) /
          (4 * (Δ ^ 2 * H * (2 * H - 1) * τ ^ (2 * H - 2))) * 2 := by
          rw [div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hτ0 _).ne']
    _ = ((1 / 2 : ℝ) * ((τ + Δ) ^ (2 * H) + (τ - Δ) ^ (2 * H) - 2 * τ ^ (2 * H))) /
          (Δ ^ 2 * H * (2 * H - 1) * τ ^ (2 * H - 2)) := by
          have hpow0 : τ ^ (2 * H - 2) ≠ 0 := (Real.rpow_pos_of_pos hτ0 _).ne'
          have hD0 : H * (2 * H - 1) ≠ 0 := mul_ne_zero hH0.ne' h2H_ne
          field_simp [hD0, hΔ.ne', hpow0]; ring

/-- **Positive correlation (persistence) of FGN for `1 / 2 < H < 1`** (Section 2, l. 198):
`C_H(τ, Δ) > 0` for all `Δ > 0` and `τ ≥ 0`. -/
theorem fgnACVF_pos_of_gt_half {H Δ τ : ℝ} (hH : 1 / 2 < H) (hΔ : 0 < Δ) (hτ : 0 ≤ τ) :
    0 < fgnACVF H τ Δ := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · rw [fgnACVF_apply, zero_add, zero_sub, abs_neg, abs_of_pos hΔ,
      Real.zero_rpow (by linarith), mul_zero, sub_zero]
    positivity
  have hconv := strictConvexOn_rpow (by linarith : 1 < 2 * H)
  have hne : τ + Δ ≠ |τ - Δ| := by
    rcases le_total τ Δ with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  have hstrict := hconv.2 (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (abs_nonneg _)) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hstrict
  have hmid_le : τ ≤ (1 / 2 : ℝ) * (τ + Δ) + (1 / 2 : ℝ) * |τ - Δ| := by
    rcases le_total τ Δ with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  have hpow_le : τ ^ (2 * H) ≤ ((1 / 2 : ℝ) * (τ + Δ) + (1 / 2 : ℝ) * |τ - Δ|) ^ (2 * H) :=
    Real.rpow_le_rpow hτ hmid_le (by positivity)
  rw [fgnACVF_apply]
  linarith

/-- **Long-range dependence of FGN for `1 / 2 < H < 1`** (Section 2, l. 198): the lag series
`∑_{n=0}^∞ C_H(n, Δ)` diverges for every `Δ > 0`. -/
theorem not_summable_fgnACVF_of_gt_half {H Δ : ℝ} (hH : 1 / 2 < H) (hH1 : H < 1) (hΔ : 0 < Δ) :
    ¬ Summable (fun n : ℕ ↦ fgnACVF H (n : ℝ) Δ) := by
  intro hsum
  set c : ℝ := Δ ^ 2 * H * (2 * H - 1)
  have hc : 0 < c := mul_pos (mul_pos (sq_pos_of_pos hΔ) (by linarith)) (by linarith)
  have hlim : Tendsto (fun n : ℕ ↦ fgnACVF H (n : ℝ) Δ / (c * (n : ℝ) ^ (2 * H - 2)))
      atTop (𝓝 1) :=
    (tendsto_fgnACVF_longLag (by linarith) hH1 (by linarith) hΔ).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * c * (n : ℝ) ^ (2 * H - 2) ≤ fgnACVF H (n : ℝ) Δ := by
    filter_upwards [eventually_gt_atTop 0, (tendsto_order.mp hlim).1 (1 / 2) (by norm_num)]
      with n hn hgt
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hden : 0 < c * (n : ℝ) ^ (2 * H - 2) := mul_pos hc (Real.rpow_pos_of_pos hn0 _)
    have h1 := (lt_div_iff₀ hden).mp hgt
    linarith
  have hsum_p : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) * c * (n : ℝ) ^ (2 * H - 2)) :=
    Summable.of_norm_bounded_eventually (g := fun n : ℕ ↦ fgnACVF H (n : ℝ) Δ)
      hsum (Nat.cofinite_eq_atTop.symm ▸ hev.mono fun n hn ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg n.cast_nonneg _))]
        exact hn)
  have hsum_rpow : Summable (fun n : ℕ ↦ (n : ℝ) ^ (2 * H - 2)) := by
    have h := hsum_p.mul_left (((1 / 2 : ℝ) * c)⁻¹)
    refine h.congr fun n ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact (not_iff_not.mpr Real.summable_nat_rpow).mpr (by linarith) hsum_rpow

/-- **Negative correlation (anti-persistence) of FGN for `0 < H < 1 / 2`** (Section 2, l. 198):
non-overlapping increments at lag `τ ≥ Δ > 0` satisfy `C_H(τ, Δ) < 0`. -/
theorem fgnACVF_neg_of_lt_half {H Δ τ : ℝ} (hH0 : 0 < H) (hH : H < 1 / 2) (hΔ : 0 < Δ)
    (hΔτ : Δ ≤ τ) :
    fgnACVF H τ Δ < 0 := by
  have hconc := Real.strictConcaveOn_rpow (by linarith : 0 < 2 * H) (by linarith : 2 * H < 1)
  have hstrict := hconc.2 (Set.mem_Ici.mpr (by linarith : 0 ≤ τ + Δ))
    (Set.mem_Ici.mpr (sub_nonneg.mpr hΔτ)) (by linarith : τ + Δ ≠ τ - Δ)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hstrict
  have hmid : (1 / 2 : ℝ) * (τ + Δ) + (1 / 2 : ℝ) * (τ - Δ) = τ := by ring
  rw [hmid] at hstrict
  rw [fgnACVF_apply, abs_of_nonneg (sub_nonneg.mpr hΔτ)]
  linarith

/-- **Short-range dependence of FGN for `0 < H < 1 / 2`** (Section 2, l. 198): the lag series
`∑_{n=0}^∞ |C_H(n, Δ)|` converges for every `Δ > 0`. -/
theorem summable_abs_fgnACVF_of_lt_half {H Δ : ℝ} (hH0 : 0 < H) (hH : H < 1 / 2) (hΔ : 0 < Δ) :
    Summable (fun n : ℕ ↦ |fgnACVF H (n : ℝ) Δ|) := by
  set c : ℝ := Δ ^ 2 * H * (2 * H - 1)
  have hc_neg : c < 0 := mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hΔ) (by positivity))
    (by linarith)
  have hlim : Tendsto (fun n : ℕ ↦ fgnACVF H (n : ℝ) Δ / (c * (n : ℝ) ^ (2 * H - 2)))
      atTop (𝓝 1) :=
    (tendsto_fgnACVF_longLag hH0 (by linarith) (by linarith) hΔ).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop,
      |fgnACVF H (n : ℝ) Δ| ≤ (2 * |c|) * (n : ℝ) ^ (2 * H - 2) := by
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (Nat.ceil Δ),
      (tendsto_order.mp hlim).2 2 one_lt_two] with n hn hΔn hlt
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hden_neg : c * (n : ℝ) ^ (2 * H - 2) < 0 :=
      mul_neg_of_neg_of_pos hc_neg (Real.rpow_pos_of_pos hn0 _)
    have h1 : 2 * (c * (n : ℝ) ^ (2 * H - 2)) < fgnACVF H (n : ℝ) Δ :=
      (div_lt_iff_of_neg hden_neg).mp hlt
    have hneg : fgnACVF H (n : ℝ) Δ < 0 :=
      fgnACVF_neg_of_lt_half hH0 hH hΔ (Nat.le_of_ceil_le hΔn)
    have habs_le : |fgnACVF H (n : ℝ) Δ| ≤ -(2 * (c * (n : ℝ) ^ (2 * H - 2))) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc |fgnACVF H (n : ℝ) Δ|
        ≤ -(2 * (c * (n : ℝ) ^ (2 * H - 2))) := habs_le
      _ = 2 * (-c) * (n : ℝ) ^ (2 * H - 2) := by ring
      _ = (2 * |c|) * (n : ℝ) ^ (2 * H - 2) := by rw [abs_of_neg hc_neg]
  exact Summable.of_norm_bounded_eventually
    ((Real.summable_nat_rpow.mpr (by linarith : 2 * H - 2 < -1)).mul_left (2 * |c|))
    (Nat.cofinite_eq_atTop.symm ▸ hev.mono fun n hn ↦ by rwa [Real.norm_eq_abs, abs_abs])

end FractionalGaussianNoise

end Papers.arxiv_2206_03818
