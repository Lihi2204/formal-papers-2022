module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Li, Hao Cheng, Xiaoxiao Geng, "An
   inverse random source problem for the Helium production-diffusion equation driven by a
   fractional Brownian motion", arXiv:2206.02359, https://arxiv.org/abs/2206.02359. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Finance.SimpleStrategy.Refinement

/-!
# Fractional Brownian Motion Preliminaries and Deterministic Wiener Integral Covariance Formulas

This module formalizes the stochastic-calculus preliminaries of Jing Li, Hao Cheng, and Xiaoxiao
Geng, *"An inverse random source problem for the Helium production-diffusion equation driven by a
fractional Brownian motion"* (`arXiv:2206.02359`):

1. **Increment covariance and $L^2(\mathbb{P})$ path curve**: adjacent-increment covariance and
   second-moment formulas for a fractional Brownian motion `X` with Hurst parameter `0 < H < 1`,
   together with the continuous $L^2(\mathbb{P})$-valued curve `t ↦ fbmToL2 hX hH t`.
2. **Deterministic Wiener integral via integration by parts**: for absolutely continuous integrands
   `φ` with interval-integrable derivative `φ'`, we define
   `wienerIntegralFbm hX hH t φ φ' = φ t • fbmToL2 hX hH t - ∫ u in 0..t, φ' u • fbmToL2 hX hH u`,
   prove mean-square convergence of equidistant left-endpoint Riemann–Stieltjes sums, establish
   linearity, zero expectation, centered Gaussianity, and the fundamental double-integral inner
   product identity.
3. **Covariance identities**:
   - Standard Brownian regime `H = 1 / 2`: identification with the Paley–Wiener–Zygmund integral
     `IsPreBrownianReal.wienerIntegralL2` (`wienerIntegralFbm_eq_wienerIntegralL2`) and the Itô
     isometry `∫ s in 0..t, ψ s * φ s` (`covariance_wienerIntegralFbm_half`).
   - General `H > 0`: the all-`H` double-integral representation
     `inner_wienerIntegralFbm_eq_double_integral` (the regime-specific formulas for
     `H ∈ (1 / 2, 1)` and `H ∈ (0, 1 / 2)` are formalized in
     `Papers.arxiv_2206_02359.FbmRegularRegime` and
     `Papers.arxiv_2206_02359.FbmSingularRegime`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability TauCeti.Finance
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2206_02359

/-! ### Fractional Brownian motion increment moments and $L^2(\mathbb{P})$ curve -/

section FbmPreliminaries

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Adjacent-increment covariance of fractional Brownian motion: for `0 ≤ r ≤ s ≤ t`,
`cov[X t - X s, X s - X r; P]` equals
`(1 / 2) * ((t - r) ^ (2 * H) - (t - s) ^ (2 * H) - (s - r) ^ (2 * H))`. -/
theorem fbm_covariance_sub_adjacent (hX : IsFractionalBrownianMotion H X P) (hH : H ≠ 0)
    {r s t : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) :
    cov[X t - X s, X s - X r; P] =
      (1 / 2 : ℝ) *
        (((t : ℝ) - (r : ℝ)) ^ (2 * H) - ((t : ℝ) - (s : ℝ)) ^ (2 * H) -
          ((s : ℝ) - (r : ℝ)) ^ (2 * H)) := by
  have := hX.isProbabilityMeasure
  have ht := (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hs := (hX.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hr := (hX.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
  rw [covariance_sub_left ht hs (hs.sub hr), covariance_sub_right ht hs hr,
    covariance_sub_right hs hs hr, hX.covariance_eval t s, hX.covariance_eval t r,
    hX.covariance_eval s s, hX.covariance_eval s r, fbmCov_symm H t s, fbmCov_symm H t r,
    fbmCov_apply, fbmCov_apply, fbmCov_apply, fbmCov_apply]
  have hts : (0 : ℝ) ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (by exact_mod_cast hst)
  have htr : (0 : ℝ) ≤ (t : ℝ) - (r : ℝ) := sub_nonneg.mpr (by exact_mod_cast hrs.trans hst)
  have hsr : (0 : ℝ) ≤ (s : ℝ) - (r : ℝ) := sub_nonneg.mpr (by exact_mod_cast hrs)
  rw [sub_self, abs_zero, Real.zero_rpow (mul_ne_zero two_ne_zero hH),
    abs_sub_comm (r : ℝ) (s : ℝ), abs_of_nonneg hts, abs_of_nonneg htr, abs_of_nonneg hsr]
  ring

/-- Second increment moment of fractional Brownian motion for `H ≠ 0`:
`∫ ω, (X t ω - X s ω) ^ 2 ∂P = |(t : ℝ) - (s : ℝ)| ^ (2 * H)`. -/
theorem fbm_integral_sub_sq (hX : IsFractionalBrownianMotion H X P) (hH : H ≠ 0) (s t : ℝ≥0) :
    ∫ ω, (X t ω - X s ω) ^ 2 ∂P = |(t : ℝ) - (s : ℝ)| ^ (2 * H) :=
  hX.integral_sub_sq hH s t

/-- The $L^2(\mathbb{P})$ equivalence class of `X t` for a fractional Brownian motion `X` with
Hurst parameter `0 < H`. -/
noncomputable def fbmToL2 (hX : IsFractionalBrownianMotion H X P) (_hH : 0 < H) (t : ℝ≥0) :
    Lp ℝ 2 P :=
  (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.toLp (X t)

/-- Almost-everywhere pointwise representative of `fbmToL2 hX hH t`. -/
theorem coeFn_fbmToL2 (hX : IsFractionalBrownianMotion H X P) (_hH : 0 < H) (t : ℝ≥0) :
    (fbmToL2 hX _hH t : Ω → ℝ) =ᵐ[P] X t :=
  (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.coeFn_toLp

/-- At time `0`, `fbmToL2 hX hH 0` vanishes in `Lp ℝ 2 P`. -/
@[simp]
theorem fbmToL2_zero (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H) :
    fbmToL2 hX hH 0 = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_fbmToL2 hX hH 0, hX.eval_zero_ae_eq_zero hH,
    Lp.coeFn_zero ℝ 2 P] with ω h1 h2 h3
  rw [h1, h2, h3, Pi.zero_apply]

/-- The `Lp ℝ 2 P` inner product of `fbmToL2 hX hH s` and `fbmToL2 hX hH t` equals
`fbmCov H s t`. -/
theorem inner_fbmToL2 (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H) (s t : ℝ≥0) :
    ⟪fbmToL2 hX hH s, fbmToL2 hX hH t⟫_ℝ = fbmCov H s t := by
  have := hX.isProbabilityMeasure
  rw [L2.inner_def]
  have hae :
      (fun ω ↦ ⟪(fbmToL2 hX hH s : Ω → ℝ) ω, (fbmToL2 hX hH t : Ω → ℝ) ω⟫_ℝ) =ᵐ[P]
        fun ω ↦ X s ω * X t ω := by
    filter_upwards [coeFn_fbmToL2 hX hH s, coeFn_fbmToL2 hX hH t] with ω hs ht
    rw [hs, ht, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← hX.covariance_eval s t,
    covariance_eq_sub (hX.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
      (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two,
    hX.integral_eval s, hX.integral_eval t, mul_zero, sub_zero]
  simp_rw [Pi.mul_apply]
  exact integral_congr_ae hae

/-- Squared $L^2(\mathbb{P})$ increment norm `‖fbmToL2 hX hH t - fbmToL2 hX hH s‖ ^ 2`. -/
theorem norm_fbmToL2_sub_sq (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H) (s t : ℝ≥0) :
    ‖fbmToL2 hX hH t - fbmToL2 hX hH s‖ ^ 2 = |(t : ℝ) - (s : ℝ)| ^ (2 * H) := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_fbmToL2 hX hH t t, inner_fbmToL2 hX hH t s, inner_fbmToL2 hX hH s t,
    inner_fbmToL2 hX hH s s, fbmCov_self hH.ne' t, fbmCov_self hH.ne' s, fbmCov_symm H s t,
    fbmCov_apply, abs_sub_comm (s : ℝ) (t : ℝ)]
  ring_nf

/-- The map `u ↦ fbmToL2 hX hH u.toNNReal` is norm-continuous from `ℝ` into `Lp ℝ 2 P`. -/
theorem continuous_fbmToL2_toNNReal (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H) :
    Continuous fun u : ℝ ↦ fbmToL2 hX hH u.toNNReal := by
  have h1 : Continuous fun p : ℝ × ℝ ↦
      |(p.2.toNNReal : ℝ) - (p.1.toNNReal : ℝ)| ^ (2 * H) := by
    have hcoe : Continuous fun x : ℝ ↦ (x.toNNReal : ℝ) :=
      NNReal.continuous_coe.comp continuous_real_toNNReal
    exact ((hcoe.comp continuous_snd).sub (hcoe.comp continuous_fst)).abs.rpow_const
      fun _ ↦ Or.inr (by positivity)
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hlim : Tendsto (fun u : ℝ ↦ |(u.toNNReal : ℝ) - (u₀.toNNReal : ℝ)| ^ (2 * H))
      (𝓝 u₀) (𝓝 0) := by
    have hc : Tendsto (fun u : ℝ ↦ |(u.toNNReal : ℝ) - (u₀.toNNReal : ℝ)| ^ (2 * H))
        (𝓝 u₀) (𝓝 (|(u₀.toNNReal : ℝ) - (u₀.toNNReal : ℝ)| ^ (2 * H))) :=
      (h1.comp (Continuous.prodMk (continuous_const (y := u₀)) continuous_id)).tendsto u₀
    simpa [Real.zero_rpow (by positivity : (2 : ℝ) * H ≠ 0)] using hc
  have hten := Metric.tendsto_nhds.mp hlim (ε ^ 2) (sq_pos_of_pos hε)
  rw [Metric.eventually_nhds_iff] at hten
  obtain ⟨δ, hδ_pos, hδ⟩ := hten
  refine ⟨δ, hδ_pos, fun {u} hu ↦ ?_⟩
  have hsq_lt : ‖fbmToL2 hX hH u.toNNReal - fbmToL2 hX hH u₀.toNNReal‖ ^ 2 < ε ^ 2 := by
    rw [norm_fbmToL2_sub_sq hX hH u₀.toNNReal u.toNNReal]
    have hsub := hδ hu
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at hsub
    exact hsub
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (fbmToL2 hX hH u.toNNReal - fbmToL2 hX hH u₀.toNNReal)]

end FbmPreliminaries

/-! ### Deterministic Wiener integral against fractional Brownian motion -/

section WienerIntegralFbm

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- The deterministic Wiener integral `∫_0^t φ(u) dB^H(u)` in `Lp ℝ 2 P` defined via integration
by parts for an integrand `φ` with derivative `φ'`:
`φ t • fbmToL2 hX hH t - ∫ u in 0..t, φ' u • fbmToL2 hX hH u.toNNReal`. -/
@[expose] noncomputable def wienerIntegralFbm (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H)
    (t : ℝ≥0) (φ φ' : ℝ → ℝ) : Lp ℝ 2 P :=
  φ (t : ℝ) • fbmToL2 hX hH t - ∫ u in (0 : ℝ)..(t : ℝ), φ' u • fbmToL2 hX hH u.toNNReal

/-- At horizon `t = 0`, `wienerIntegralFbm` vanishes. -/
@[simp]
theorem wienerIntegralFbm_zero (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H)
    (φ φ' : ℝ → ℝ) :
    wienerIntegralFbm hX hH 0 φ φ' = 0 := by
  simp [wienerIntegralFbm]

private lemma intervalIntegrable_smul_fbmToL2 (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H)
    (a b : ℝ) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun u ↦ g u • fbmToL2 hX hH u.toNNReal) volume a b :=
  hg.smul_continuousOn (continuous_fbmToL2_toNNReal hX hH).continuousOn

/-- Additivity of `wienerIntegralFbm` in the integrand–derivative pair `(φ, φ')`. -/
theorem wienerIntegralFbm_add (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H) (t : ℝ≥0)
    {ψ ψ' φ φ' : ℝ → ℝ}
    (hψ' : IntervalIntegrable ψ' volume 0 (t : ℝ))
    (hφ' : IntervalIntegrable φ' volume 0 (t : ℝ)) :
    wienerIntegralFbm hX hH t (ψ + φ) (ψ' + φ') =
      wienerIntegralFbm hX hH t ψ ψ' + wienerIntegralFbm hX hH t φ φ' := by
  simp only [wienerIntegralFbm, Pi.add_apply, add_smul]
  rw [intervalIntegral.integral_add (intervalIntegrable_smul_fbmToL2 hX hH 0 t hψ')
    (intervalIntegrable_smul_fbmToL2 hX hH 0 t hφ')]
  abel

/-- Scalar homogeneity of `wienerIntegralFbm` in the integrand–derivative pair `(φ, φ')`. -/
theorem wienerIntegralFbm_smul (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H) (t : ℝ≥0)
    (c : ℝ) (φ φ' : ℝ → ℝ) :
    wienerIntegralFbm hX hH t (c • φ) (c • φ') = c • wienerIntegralFbm hX hH t φ φ' := by
  simp only [wienerIntegralFbm, Pi.smul_apply, smul_eq_mul, mul_smul,
    intervalIntegral.integral_smul, smul_sub]

/-- Subtraction formula for `wienerIntegralFbm`. -/
theorem wienerIntegralFbm_sub (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H) (t : ℝ≥0)
    {ψ ψ' φ φ' : ℝ → ℝ}
    (hψ' : IntervalIntegrable ψ' volume 0 (t : ℝ))
    (hφ' : IntervalIntegrable φ' volume 0 (t : ℝ)) :
    wienerIntegralFbm hX hH t (ψ - φ) (ψ' - φ') =
      wienerIntegralFbm hX hH t ψ ψ' - wienerIntegralFbm hX hH t φ φ' := by
  rw [sub_eq_add_neg, sub_eq_add_neg, wienerIntegralFbm_add hX hH t hψ' hφ'.neg,
    show (-φ : ℝ → ℝ) = (-1 : ℝ) • φ by ext; simp,
    show (-φ' : ℝ → ℝ) = (-1 : ℝ) • φ' by ext; simp,
    wienerIntegralFbm_smul, neg_one_smul, ← sub_eq_add_neg]

private lemma sum_left_smul_sub_eq_by_parts {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : ℕ → ℝ) (Y : ℕ → E) (hY0 : Y 0 = 0) (M : ℕ) :
    ∑ k ∈ Finset.range M, a k • (Y (k + 1) - Y k) =
      a M • Y M - ∑ k ∈ Finset.range M, (a (k + 1) - a k) • Y (k + 1) := by
  induction M with
  | zero => simp [hY0]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [smul_sub, sub_smul]
    abel

private lemma tau_equidistant_end (t : ℝ≥0) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ≥0) * t / (m + 1) = t := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  ext
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one,
    Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel_left₀ (t : ℝ) hm

private lemma tau_equidistant_coe (t : ℝ≥0) (m k : ℕ) :
    (((k : ℝ≥0) * t / (m + 1) : ℝ≥0) : ℝ) = (k : ℝ) * (t : ℝ) / (m + 1) := by
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]

private lemma tendsto_diff_smul_fbmToL2_intervalIntegral
    (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H) {t : ℝ≥0} (ht : 0 < t)
    {φ φ' : ℝ → ℝ}
    (hftc : ∀ u ∈ Set.Icc (0 : ℝ) (t : ℝ), φ u - φ 0 = ∫ s in (0 : ℝ)..u, φ' s)
    (hint : IntervalIntegrable φ' volume 0 (t : ℝ)) :
    Tendsto
      (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
        (φ ((((k + 1 : ℕ) : ℝ≥0) * t / (m + 1) : ℝ≥0) : ℝ) -
          φ (((k : ℝ≥0) * t / (m + 1) : ℝ≥0) : ℝ)) •
          fbmToL2 hX hH (((k + 1 : ℕ) : ℝ≥0) * t / (m + 1)))
      atTop (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), φ' u • fbmToL2 hX hH u.toNNReal)) := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  let τ : ℕ → ℕ → ℝ≥0 := fun m k ↦ (k : ℝ≥0) * t / (m + 1)
  let F : ℝ → Lp ℝ 2 P := fun u ↦ φ' u • fbmToL2 hX hH u.toNNReal
  have hX_uc : UniformContinuousOn (fun u : ℝ ↦ fbmToL2 hX hH u.toNNReal) (Icc 0 (t : ℝ)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (continuous_fbmToL2_toNNReal hX hH).continuousOn
  change Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
    (φ (τ m (k + 1)) - φ (τ m k)) • fbmToL2 hX hH (τ m (k + 1)))
    atTop (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), F u))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K : ℝ := (∫ u in (0 : ℝ)..(t : ℝ), ‖φ' u‖) + 1
  have hK_pos : 0 < K := by
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..(t : ℝ), ‖φ' u‖ :=
      intervalIntegral.integral_nonneg ht_pos.le fun _ _ ↦ norm_nonneg _
    linarith
  have hε_rad : 0 < ε / (2 * K) := div_pos hε (by positivity)
  rw [Metric.uniformContinuousOn_iff] at hX_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hX_uc (ε / (2 * K)) hε_rad
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
  filter_upwards [eventually_ge_atTop N] with m hm
  let M : ℕ := m + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  have hmesh : (t : ℝ) / M < δ := by
    rw [div_lt_iff₀ hM_pos]
    have h1 : (t : ℝ) < N * δ := (div_lt_iff₀ hδ_pos).mp hN
    have h2 : (N : ℝ) ≤ M := by exact_mod_cast (hm.trans (Nat.le_succ m))
    exact h1.trans_le (by nlinarith)
  have hτ_mono : Monotone (τ m) := fun i j hij ↦ by dsimp only [τ]; gcongr
  have hτ0 : τ m 0 = 0 := by simp [τ]
  have hτM : τ m M = t := tau_equidistant_end t m
  have hcell_int (k : ℕ) (hk : k < M) :
      IntervalIntegrable φ' volume (τ m k : ℝ) (τ m (k + 1) : ℝ) := by
    have hk_le : (τ m k : ℝ) ≤ (τ m (k + 1) : ℝ) := by exact_mod_cast hτ_mono (Nat.le_succ k)
    have hk1_T : (τ m (k + 1) : ℝ) ≤ t := by rw [← hτM]; exact_mod_cast hτ_mono hk
    exact hint.mono_set (uIcc_subset_uIcc
      (Set.mem_uIcc_of_le (τ m k).coe_nonneg (hk_le.trans hk1_T))
      (Set.mem_uIcc_of_le (τ m (k + 1)).coe_nonneg hk1_T))
  have hterm_int (k : ℕ) (hk : k < M) :
      (φ (τ m (k + 1)) - φ (τ m k)) • fbmToL2 hX hH (τ m (k + 1)) =
        ∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), φ' u • fbmToL2 hX hH (τ m (k + 1)) := by
    have hk_le : (τ m k : ℝ) ≤ (τ m (k + 1) : ℝ) := by exact_mod_cast hτ_mono (Nat.le_succ k)
    have hk1_T : (τ m (k + 1) : ℝ) ≤ t := by rw [← hτM]; exact_mod_cast hτ_mono hk
    have h0k : IntervalIntegrable φ' volume 0 (τ m k : ℝ) :=
      hint.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc_of_le (τ m k).coe_nonneg (hk_le.trans hk1_T)))
    have hftc_cell : ∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), φ' u =
        φ (τ m (k + 1)) - φ (τ m k) := by
      have h1 := hftc (τ m (k + 1)) ⟨(τ m (k + 1)).coe_nonneg, hk1_T⟩
      have h0 := hftc (τ m k) ⟨(τ m k).coe_nonneg, hk_le.trans hk1_T⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals h0k (hcell_int k hk)
      linarith
    rw [← hftc_cell, intervalIntegral.integral_smul_const]
  have hsum_int :
      (∑ k ∈ Finset.range M, (φ (τ m (k + 1)) - φ (τ m k)) • fbmToL2 hX hH (τ m (k + 1))) =
        ∑ k ∈ Finset.range M,
          ∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), φ' u • fbmToL2 hX hH (τ m (k + 1)) :=
    Finset.sum_congr rfl fun k hk ↦ hterm_int k (Finset.mem_range.mp hk)
  have htarget_split : (∫ u in (0 : ℝ)..(t : ℝ), F u) =
      ∑ k ∈ Finset.range M, ∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), F u := by
    have h0_coe : ((0 : ℝ)) = (τ m 0 : ℝ) := by simp [hτ0]
    have hM_coe : ((t : ℝ)) = (τ m M : ℝ) := by simp [hτM]
    rw [h0_coe, hM_coe]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k ↦ (τ m k : ℝ)) fun k hk ↦
        intervalIntegrable_smul_fbmToL2 hX hH _ _ (hcell_int k hk)).symm
  rw [dist_eq_norm]
  change ‖(∑ k ∈ Finset.range M, (φ (τ m (k + 1)) - φ (τ m k)) • fbmToL2 hX hH (τ m (k + 1))) -
    ∫ u in (0 : ℝ)..(t : ℝ), F u‖ < ε
  rw [hsum_int, htarget_split, ← Finset.sum_sub_distrib]
  have hcell_bound (k : ℕ) (hk : k ∈ Finset.range M) :
      ‖(∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), φ' u • fbmToL2 hX hH (τ m (k + 1))) -
        ∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), F u‖ ≤
        (ε / (2 * K)) * ∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), ‖φ' u‖ := by
    have hkM : k < M := Finset.mem_range.mp hk
    have hk_le : (τ m k : ℝ) ≤ (τ m (k + 1) : ℝ) := by exact_mod_cast hτ_mono (Nat.le_succ k)
    have hint_diff :
        (∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), φ' u • fbmToL2 hX hH (τ m (k + 1))) -
          (∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), F u) =
          ∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ),
            (φ' u • fbmToL2 hX hH (τ m (k + 1)) - F u) :=
      (intervalIntegral.integral_sub
        ((hcell_int k hkM).smul_continuousOn continuousOn_const)
        (intervalIntegrable_smul_fbmToL2 hX hH _ _ (hcell_int k hkM))).symm
    rw [hint_diff, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hk_le (ae_of_all _ fun u hu ↦ ?_)
      ((hcell_int k hkM).norm.const_mul (ε / (2 * K)))
    have hk1_T : (τ m (k + 1) : ℝ) ≤ t := by rw [← hτM]; exact_mod_cast hτ_mono hkM
    have hτk1_Icc : (τ m (k + 1) : ℝ) ∈ Icc 0 (t : ℝ) :=
      ⟨(τ m (k + 1)).coe_nonneg, hk1_T⟩
    have hu_Icc : u ∈ Icc 0 (t : ℝ) :=
      ⟨(τ m k).coe_nonneg.trans hu.1.le, hu.2.trans hk1_T⟩
    have hdist_uk : dist (τ m (k + 1) : ℝ) u < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.2)]
      have hstep_len : (τ m (k + 1) : ℝ) - (τ m k : ℝ) = (t : ℝ) / M := by
        dsimp only [τ, M]
        rw [tau_equidistant_coe, tau_equidistant_coe, Nat.cast_add, Nat.cast_one]
        push_cast
        ring
      linarith [hu.1]
    have hX_diff : ‖fbmToL2 hX hH (τ m (k + 1)) - fbmToL2 hX hH u.toNNReal‖ < ε / (2 * K) := by
      have htnn : ((τ m (k + 1) : ℝ)).toNNReal = τ m (k + 1) := Real.toNNReal_coe
      simpa only [dist_eq_norm, htnn] using hδ _ hτk1_Icc _ hu_Icc hdist_uk
    dsimp only [F]
    rw [← smul_sub, norm_smul, mul_comm (ε / (2 * K))]
    exact mul_le_mul_of_nonneg_left hX_diff.le (norm_nonneg _)
  have hsum_norm :
      (∑ k ∈ Finset.range M, ∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), ‖φ' u‖) =
        ∫ u in (0 : ℝ)..(t : ℝ), ‖φ' u‖ := by
    have h0_coe : ((0 : ℝ)) = (τ m 0 : ℝ) := by simp [hτ0]
    have hM_coe : ((t : ℝ)) = (τ m M : ℝ) := by simp [hτM]
    rw [h0_coe, hM_coe]
    exact intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k ↦ (τ m k : ℝ)) fun k hk ↦ (hcell_int k hk).norm
  have hnorm_nonneg : 0 ≤ ∫ u in (0 : ℝ)..(t : ℝ), ‖φ' u‖ :=
    intervalIntegral.integral_nonneg ht_pos.le fun _ _ ↦ norm_nonneg _
  calc ‖∑ k ∈ Finset.range M,
      ((∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), φ' u • fbmToL2 hX hH (τ m (k + 1))) -
        ∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), F u)‖
    _ ≤ ∑ k ∈ Finset.range M,
        ‖(∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), φ' u • fbmToL2 hX hH (τ m (k + 1))) -
          ∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), F u‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range M,
        (ε / (2 * K)) * ∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), ‖φ' u‖ :=
      Finset.sum_le_sum hcell_bound
    _ = (ε / (2 * K)) * ∫ u in (0 : ℝ)..(t : ℝ), ‖φ' u‖ := by
      rw [← Finset.mul_sum, hsum_norm]
    _ ≤ (ε / (2 * K)) * K :=
      mul_le_mul_of_nonneg_left (by dsimp only [K]; linarith) (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- **Mean-square convergence of Riemann–Stieltjes step sums**: for any integrand `φ` satisfying
`φ u - φ 0 = ∫ s in 0..u, φ' s` on `[0, t]` with `IntervalIntegrable φ' volume 0 t`, the
equidistant left-endpoint step sums converge in `Lp ℝ 2 P` to `wienerIntegralFbm hX hH t φ φ'`. -/
theorem tendsto_stepSum_wienerIntegralFbm
    (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H) (t : ℝ≥0)
    {φ φ' : ℝ → ℝ}
    (hftc : ∀ u ∈ Set.Icc (0 : ℝ) (t : ℝ), φ u - φ 0 = ∫ s in (0 : ℝ)..u, φ' s)
    (hint : IntervalIntegrable φ' volume 0 (t : ℝ)) :
    Tendsto
      (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
        φ ((k : ℝ) * (t : ℝ) / (m + 1)) •
          (fbmToL2 hX hH (((k + 1 : ℕ) : ℝ≥0) * t / (m + 1)) -
            fbmToL2 hX hH ((k : ℝ≥0) * t / (m + 1))))
      atTop (𝓝 (wienerIntegralFbm hX hH t φ φ')) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · simp [wienerIntegralFbm_zero]
  let τ : ℕ → ℕ → ℝ≥0 := fun m k ↦ (k : ℝ≥0) * t / (m + 1)
  have hτ_end (m : ℕ) : τ m (m + 1) = t := tau_equidistant_end t m
  have hrewrite (m : ℕ) :
      (∑ k ∈ Finset.range (m + 1),
        φ ((k : ℝ) * (t : ℝ) / (m + 1)) •
          (fbmToL2 hX hH (((k + 1 : ℕ) : ℝ≥0) * t / (m + 1)) -
            fbmToL2 hX hH ((k : ℝ≥0) * t / (m + 1)))) =
        φ (t : ℝ) • fbmToL2 hX hH t -
          ∑ k ∈ Finset.range (m + 1),
            (φ (τ m (k + 1)) - φ (τ m k)) • fbmToL2 hX hH (τ m (k + 1)) := by
    have hsum_eq :
        (∑ k ∈ Finset.range (m + 1),
          φ ((k : ℝ) * (t : ℝ) / (m + 1)) •
            (fbmToL2 hX hH (((k + 1 : ℕ) : ℝ≥0) * t / (m + 1)) -
              fbmToL2 hX hH ((k : ℝ≥0) * t / (m + 1)))) =
          ∑ k ∈ Finset.range (m + 1),
            φ (τ m k) • (fbmToL2 hX hH (τ m (k + 1)) - fbmToL2 hX hH (τ m k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [τ]
      rw [tau_equidistant_coe]
    rw [hsum_eq, sum_left_smul_sub_eq_by_parts (fun k ↦ φ (τ m k)) (fun k ↦ fbmToL2 hX hH (τ m k))
      (by simp [τ]) (m + 1), hτ_end m]
  simp_rw [hrewrite]
  exact tendsto_const_nhds.sub (tendsto_diff_smul_fbmToL2_intervalIntegral hX hH ht hftc hint)

/-- Every deterministic fBm Wiener integral has expectation zero under `P`. -/
theorem integral_wienerIntegralFbm_eq_zero
    (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H) (t : ℝ≥0)
    {φ φ' : ℝ → ℝ} (hint : IntervalIntegrable φ' volume 0 (t : ℝ)) :
    ∫ ω, wienerIntegralFbm hX hH t φ φ' ω ∂P = 0 := by
  have := hX.isProbabilityMeasure
  let oneP : Lp ℝ 2 P := Lp.const 2 P (1 : ℝ)
  let Φ : Lp ℝ 2 P →L[ℝ] ℝ := innerSL ℝ oneP
  have hΦ_eq (Y : Lp ℝ 2 P) : Φ Y = ∫ ω, Y ω ∂P := by
    rw [innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω h1
    rw [h1]
    simp [RCLike.inner_apply]
  have hΦ_fbm (s : ℝ≥0) : Φ (fbmToL2 hX hH s) = 0 := by
    rw [hΦ_eq, integral_congr_ae (coeFn_fbmToL2 hX hH s), hX.integral_eval s]
  rw [← hΦ_eq, wienerIntegralFbm, map_sub, map_smul, hΦ_fbm, smul_zero, zero_sub, neg_eq_zero]
  rw [← Φ.intervalIntegral_comp_comm (intervalIntegrable_smul_fbmToL2 hX hH 0 t hint)]
  have hzero : (fun u : ℝ ↦ Φ (φ' u • fbmToL2 hX hH u.toNNReal)) = fun _ ↦ 0 := by
    ext u; simp [map_smul, hΦ_fbm]
  rw [hzero, intervalIntegral.integral_zero]

private lemma norm_charFun_Lp_sub_le [IsProbabilityMeasure P] (Y Z : Lp ℝ 2 P) (r : ℝ) :
    ‖charFun (P.map (⇑Y)) r - charFun (P.map (⇑Z)) r‖ ≤ |r| * ‖Y - Z‖ := by
  rw [charFun_apply_real, charFun_apply_real,
    integral_map (Lp.stronglyMeasurable Y).aemeasurable (by fun_prop),
    integral_map (Lp.stronglyMeasurable Z).aemeasurable (by fun_prop),
    ← integral_sub
      ((integrable_const (1 : ℝ)).mono' (by fun_prop)
        (ae_of_all _ fun ω ↦ by rw [Complex.norm_exp]; simp))
      ((integrable_const (1 : ℝ)).mono' (by fun_prop)
        (ae_of_all _ fun ω ↦ by rw [Complex.norm_exp]; simp))]
  have hpt : ∀ ω,
      ‖Complex.exp (Complex.ofReal r * Complex.ofReal ((Y : Ω → ℝ) ω) * Complex.I) -
        Complex.exp (Complex.ofReal r * Complex.ofReal ((Z : Ω → ℝ) ω) * Complex.I)‖ ≤
        |r| * |(Y : Ω → ℝ) ω - (Z : Ω → ℝ) ω| := by
    intro ω
    have hderiv : ∀ x ∈ Set.univ, HasDerivWithinAt
        (fun s : ℝ ↦ Complex.exp (Complex.ofReal s * Complex.I))
        (Complex.exp (Complex.ofReal x * Complex.I) * Complex.I) Set.univ x := fun x _ ↦ by
      have hd := (((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I).cexp)
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using hd.hasDerivWithinAt
    have hlip := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1) hderiv
      (fun x _ ↦ by rw [norm_mul, Complex.norm_exp]; simp) (Set.mem_univ (r * (Z : Ω → ℝ) ω))
      (Set.mem_univ (r * (Y : Ω → ℝ) ω))
    simpa only [Complex.ofReal_mul, Real.norm_eq_abs, ← mul_sub, abs_mul, one_mul] using hlip
  calc ‖∫ ω, (Complex.exp (Complex.ofReal r * Complex.ofReal ((Y : Ω → ℝ) ω) * Complex.I) -
        Complex.exp (Complex.ofReal r * Complex.ofReal ((Z : Ω → ℝ) ω) * Complex.I)) ∂P‖
    _ ≤ ∫ ω, ‖Complex.exp (Complex.ofReal r * Complex.ofReal ((Y : Ω → ℝ) ω) * Complex.I) -
        Complex.exp (Complex.ofReal r * Complex.ofReal ((Z : Ω → ℝ) ω) * Complex.I)‖ ∂P :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, |r| * |(Y : Ω → ℝ) ω - (Z : Ω → ℝ) ω| ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          ((((Lp.memLp Y).sub (Lp.memLp Z)).integrable one_le_two).norm.const_mul |r|)
          (ae_of_all _ hpt)
    _ = |r| * ∫ ω, |(Y - Z : Lp ℝ 2 P) ω| ∂P := by
        rw [integral_const_mul]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub Y Z] with ω hω
        rw [hω, Pi.sub_apply]
    _ ≤ |r| * ‖Y - Z‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
        have h1 : eLpNorm (⇑(Y - Z)) 1 P ≤ eLpNorm (⇑(Y - Z)) 2 P :=
          eLpNorm_le_eLpNorm_of_exponent_le one_le_two
        rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (Y - Z)), ← Lp.norm_def,
          eLpNorm_one_eq_lintegral_eNorm (Lp.stronglyMeasurable (Y - Z)).aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp (Y - Z)).integrable one_le_two)]
          at h1
        exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp h1

/-- **Centered Gaussian law of `wienerIntegralFbm`**: for any integrand `φ` with
`φ u - φ 0 = ∫ s in 0..u, φ' s` on `[0, t]` and `IntervalIntegrable φ' volume 0 t`,
`wienerIntegralFbm hX hH t φ φ'` has a Gaussian law under `P`. -/
theorem hasGaussianLaw_wienerIntegralFbm
    (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H) (t : ℝ≥0)
    {φ φ' : ℝ → ℝ}
    (hftc : ∀ u ∈ Set.Icc (0 : ℝ) (t : ℝ), φ u - φ 0 = ∫ s in (0 : ℝ)..u, φ' s)
    (hint : IntervalIntegrable φ' volume 0 (t : ℝ)) :
    HasGaussianLaw (wienerIntegralFbm hX hH t φ φ') P := by
  classical
  have := hX.isProbabilityMeasure
  let τ : ℕ → ℕ → ℝ≥0 := fun m k ↦ (k : ℝ≥0) * t / (m + 1)
  let g : ℕ → Lp ℝ 2 P := fun m ↦
    ∑ k ∈ Finset.range (m + 1),
      φ ((k : ℝ) * (t : ℝ) / (m + 1)) • (fbmToL2 hX hH (τ m (k + 1)) - fbmToL2 hX hH (τ m k))
  let target : Lp ℝ 2 P := wienerIntegralFbm hX hH t φ φ'
  have hg_tend : Tendsto g atTop (𝓝 target) :=
    tendsto_stepSum_wienerIntegralFbm hX hH t hftc hint
  have hg_gauss (m : ℕ) : HasGaussianLaw (g m) P := by
    let J : Finset ℝ≥0 := (Finset.range (m + 2)).image (τ m)
    have hmem (j : ℕ) (hj : j < m + 2) : τ m j ∈ J :=
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    let termCLM (k : {k // k ∈ Finset.range (m + 1)}) : (J → ℝ) →L[ℝ] ℝ :=
      φ ((k.1 : ℝ) * (t : ℝ) / (m + 1)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ)
            ⟨τ m (k.1 + 1), hmem (k.1 + 1) (by have := Finset.mem_range.mp k.2; omega)⟩ -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ)
            ⟨τ m k.1, hmem k.1 (by have := Finset.mem_range.mp k.2; omega)⟩)
    let L : (J → ℝ) →L[ℝ] ℝ := ∑ k ∈ (Finset.range (m + 1)).attach, termCLM k
    have hG : HasGaussianLaw (fun ω ↦ L (J.restrict (X · ω))) P :=
      HasGaussianLaw.map_fun (hX.isGaussianProcess.hasGaussianLaw J) L
    refine HasGaussianLaw.congr hG ?_
    have hcoe_sum := Lp.coeFn_finsetSum (s := Finset.range (m + 1))
      (fun k ↦ φ ((k : ℝ) * (t : ℝ) / (m + 1)) •
        (fbmToL2 hX hH (τ m (k + 1)) - fbmToL2 hX hH (τ m k)))
    have hcoe_terms : ∀ᶠ ω in ae P, ∀ k ∈ Finset.range (m + 1),
        (φ ((k : ℝ) * (t : ℝ) / (m + 1)) •
          (fbmToL2 hX hH (τ m (k + 1)) - fbmToL2 hX hH (τ m k)) : Lp ℝ 2 P) ω =
          φ ((k : ℝ) * (t : ℝ) / (m + 1)) * (X (τ m (k + 1)) ω - X (τ m k) ω) := by
      refine eventually_all_finset (Finset.range (m + 1)) |>.mpr fun k _ ↦ ?_
      filter_upwards [Lp.coeFn_smul (φ ((k : ℝ) * (t : ℝ) / (m + 1)))
          (fbmToL2 hX hH (τ m (k + 1)) - fbmToL2 hX hH (τ m k)),
        Lp.coeFn_sub (fbmToL2 hX hH (τ m (k + 1))) (fbmToL2 hX hH (τ m k)),
        coeFn_fbmToL2 hX hH (τ m (k + 1)), coeFn_fbmToL2 hX hH (τ m k)] with ω h1 h2 h3 h4
      rw [h1]; simp only [Pi.smul_apply, smul_eq_mul]; rw [h2, Pi.sub_apply, h3, h4]
    filter_upwards [hcoe_sum, hcoe_terms] with ω hsum hterms
    dsimp only [g]
    rw [hsum, Finset.sum_apply, Finset.sum_congr rfl hterms]
    simp only [L, termCLM, sum_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
      Finset.restrict_def, smul_eq_mul]
    exact Finset.sum_attach (Finset.range (m + 1)) fun k ↦
      φ ((k : ℝ) * (t : ℝ) / (m + 1)) * (X (τ m (k + 1)) ω - X (τ m k) ω)
  refine ⟨(Lp.stronglyMeasurable target).aemeasurable, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  let c : ℝ := L 1
  have hL_eq (x : ℝ) : L x = c * x := by
    have hx : x = x • (1 : ℝ) := by simp
    conv_lhs => rw [hx, map_smul, smul_eq_mul, mul_comm]
  refine ⟨0, (‖c‖₊ * ‖target‖₊) ^ 2, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable
    (Lp.stronglyMeasurable target).aemeasurable]
  apply Measure.ext_of_charFun
  ext ξ
  have hcf : Tendsto (fun m ↦ charFun (P.map (⇑(g m))) (c * ξ)) atTop
      (𝓝 (charFun (P.map (⇑target)) (c * ξ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ norm_charFun_Lp_sub_le (g m) target (c * ξ)) ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hg_tend).const_mul (|c * ξ|)
  have hcf_m : (fun m ↦ charFun (P.map (⇑(g m))) (c * ξ)) =
      fun m ↦ Complex.exp (Complex.ofReal (-(c ^ 2 * ‖g m‖ ^ 2 * ξ ^ 2 / 2))) := by
    ext m
    have hgm := hg_gauss m
    rw [hgm.map_eq_gaussianReal, charFun_gaussianReal]
    have hmean_m : ∫ ω, (g m : Ω → ℝ) ω ∂P = 0 := by
      have hgm_sum := Lp.coeFn_finsetSum (s := Finset.range (m + 1))
        (fun k ↦ φ ((k : ℝ) * (t : ℝ) / (m + 1)) •
          (fbmToL2 hX hH (τ m (k + 1)) - fbmToL2 hX hH (τ m k)))
      rw [integral_congr_ae hgm_sum]
      simp_rw [Finset.sum_apply]
      rw [integral_finsetSum _ fun k _ ↦ (Lp.memLp _).integrable one_le_two]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hterm : ∫ ω, ((φ ((k : ℝ) * (t : ℝ) / (m + 1)) •
          (fbmToL2 hX hH (τ m (k + 1)) - fbmToL2 hX hH (τ m k)) : Lp ℝ 2 P) ω) ∂P =
          φ ((k : ℝ) * (t : ℝ) / (m + 1)) * (∫ ω, X (τ m (k + 1)) ω ∂P - ∫ ω, X (τ m k) ω ∂P) := by
        have hae : (fun ω ↦ ((φ ((k : ℝ) * (t : ℝ) / (m + 1)) •
            (fbmToL2 hX hH (τ m (k + 1)) - fbmToL2 hX hH (τ m k)) : Lp ℝ 2 P) ω)) =ᵐ[P]
            fun ω ↦ φ ((k : ℝ) * (t : ℝ) / (m + 1)) * (X (τ m (k + 1)) ω - X (τ m k) ω) := by
          filter_upwards [Lp.coeFn_smul (φ ((k : ℝ) * (t : ℝ) / (m + 1)))
              (fbmToL2 hX hH (τ m (k + 1)) - fbmToL2 hX hH (τ m k)),
            Lp.coeFn_sub (fbmToL2 hX hH (τ m (k + 1))) (fbmToL2 hX hH (τ m k)),
            coeFn_fbmToL2 hX hH (τ m (k + 1)), coeFn_fbmToL2 hX hH (τ m k)] with ω h1 h2 h3 h4
          rw [h1]; simp only [Pi.smul_apply, smul_eq_mul]; rw [h2, Pi.sub_apply, h3, h4]
        rw [integral_congr_ae hae, integral_const_mul,
          integral_sub (hX.integrable_eval _) (hX.integrable_eval _)]
      rw [hterm, hX.integral_eval, hX.integral_eval, sub_self, mul_zero]
    have hvar_m : Var[(g m : Ω → ℝ); P] = ‖g m‖ ^ 2 := by
      rw [variance_eq_sub (Lp.memLp (g m)), hmean_m, zero_pow two_ne_zero, sub_zero,
        ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp [sq]
    rw [hmean_m, hvar_m, Real.coe_toNNReal _ (sq_nonneg _)]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, zero_sub]
    congr 2; ring
  rw [hcf_m] at hcf
  have hcf_lim : Tendsto (fun m ↦ Complex.exp (Complex.ofReal (-(c ^ 2 * ‖g m‖ ^ 2 * ξ ^ 2 / 2))))
      atTop (𝓝 (Complex.exp (Complex.ofReal (-(c ^ 2 * ‖target‖ ^ 2 * ξ ^ 2 / 2))))) := by
    have hnorm_t : Tendsto (fun m ↦ ‖g m‖) atTop (𝓝 ‖target‖) :=
      (continuous_norm.tendsto target).comp hg_tend
    have hr : Tendsto (fun m ↦ -(c ^ 2 * ‖g m‖ ^ 2 * ξ ^ 2 / 2)) atTop
        (𝓝 (-(c ^ 2 * ‖target‖ ^ 2 * ξ ^ 2 / 2))) :=
      ((((hnorm_t.pow 2).const_mul (c ^ 2)).mul_const (ξ ^ 2)).div_const 2).neg
    exact (Complex.continuous_exp.tendsto _).comp ((Complex.continuous_ofReal.tendsto _).comp hr)
  have hchar_eq : charFun (P.map (⇑target)) (c * ξ) =
      Complex.exp (Complex.ofReal (-(c ^ 2 * ‖target‖ ^ 2 * ξ ^ 2 / 2))) :=
    tendsto_nhds_unique hcf hcf_lim
  have hmap_char : charFun (P.map (L ∘ ⇑target)) ξ = charFun (P.map (⇑target)) (c * ξ) := by
    rw [charFun_apply_real, charFun_apply_real,
      integral_map
        (L.continuous.measurable.comp (Lp.stronglyMeasurable target).measurable).aemeasurable
        (by fun_prop),
      integral_map (Lp.stronglyMeasurable target).aemeasurable (by fun_prop)]
    congr 1; ext ω; simp only [Function.comp_apply, hL_eq]; congr 2; push_cast; ring
  rw [hmap_char, hchar_eq, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_pow, NNReal.coe_mul, coe_nnNorm,
    Real.norm_eq_abs, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_ofNat, zero_sub]
  congr 2; rw [mul_pow, ← Complex.ofReal_pow |c|, ← Complex.ofReal_pow c, sq_abs]

/-- Expectation of the product of two deterministic fBm Wiener integrals equals their
`Lp ℝ 2 P` inner product. -/
theorem integral_wienerIntegralFbm_mul_eq_inner
    (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H) (t : ℝ≥0)
    (ψ ψ' φ φ' : ℝ → ℝ) :
    ∫ ω, wienerIntegralFbm hX hH t ψ ψ' ω * wienerIntegralFbm hX hH t φ φ' ω ∂P =
      ⟪wienerIntegralFbm hX hH t ψ ψ', wienerIntegralFbm hX hH t φ φ'⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial]
  exact mul_comm _ _

/-- Covariance of two deterministic fBm Wiener integrals equals their `Lp ℝ 2 P` inner product. -/
theorem covariance_wienerIntegralFbm_eq_inner
    (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H) (t : ℝ≥0)
    {ψ ψ' φ φ' : ℝ → ℝ}
    (hψ_int : IntervalIntegrable ψ' volume 0 (t : ℝ))
    (hφ_int : IntervalIntegrable φ' volume 0 (t : ℝ)) :
    cov[wienerIntegralFbm hX hH t ψ ψ', wienerIntegralFbm hX hH t φ φ'; P] =
      ⟪wienerIntegralFbm hX hH t ψ ψ', wienerIntegralFbm hX hH t φ φ'⟫_ℝ := by
  have := hX.isProbabilityMeasure
  rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _),
    integral_wienerIntegralFbm_eq_zero hX hH t hψ_int,
    integral_wienerIntegralFbm_eq_zero hX hH t hφ_int, mul_zero, sub_zero]
  simp_rw [Pi.mul_apply]
  exact integral_wienerIntegralFbm_mul_eq_inner hX hH t ψ ψ' φ φ'

/-- **Fundamental integration-by-parts inner product formula**: for `0 < H`, the `Lp ℝ 2 P`
inner product of `wienerIntegralFbm hX hH t ψ ψ'` and `wienerIntegralFbm hX hH t φ φ'` expands
into boundary and double-integral pairings against the covariance kernel `fbmCov H`. -/
theorem inner_wienerIntegralFbm_eq_double_integral
    (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H) (t : ℝ≥0)
    {ψ ψ' φ φ' : ℝ → ℝ}
    (hψ_int : IntervalIntegrable ψ' volume 0 (t : ℝ))
    (hφ_int : IntervalIntegrable φ' volume 0 (t : ℝ)) :
    ⟪wienerIntegralFbm hX hH t ψ ψ', wienerIntegralFbm hX hH t φ φ'⟫_ℝ =
      ψ (t : ℝ) * φ (t : ℝ) * fbmCov H t t -
        ψ (t : ℝ) * (∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov H t u.toNNReal) -
        φ (t : ℝ) * (∫ r in (0 : ℝ)..(t : ℝ), ψ' r * fbmCov H r.toNNReal t) +
        ∫ r in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
          ψ' r * φ' u * fbmCov H r.toNNReal u.toNNReal := by
  let Iψ := ∫ r in (0 : ℝ)..(t : ℝ), ψ' r • fbmToL2 hX hH r.toNNReal
  let Iφ := ∫ u in (0 : ℝ)..(t : ℝ), φ' u • fbmToL2 hX hH u.toNNReal
  have hψ_i := intervalIntegrable_smul_fbmToL2 hX hH 0 t hψ_int
  have hφ_i := intervalIntegrable_smul_fbmToL2 hX hH 0 t hφ_int
  have h1 : ⟪fbmToL2 hX hH t, Iφ⟫_ℝ = ∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov H t u.toNNReal := by
    dsimp only [Iφ]
    rw [← innerSL_apply_apply (𝕜 := ℝ),
      ← (innerSL ℝ (fbmToL2 hX hH t)).intervalIntegral_comp_comm hφ_i]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [innerSL_apply_apply, inner_smul_right, inner_fbmToL2]
  have h2 : ⟪Iψ, fbmToL2 hX hH t⟫_ℝ = ∫ r in (0 : ℝ)..(t : ℝ), ψ' r * fbmCov H r.toNNReal t := by
    dsimp only [Iψ]
    rw [real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ),
      ← (innerSL ℝ (fbmToL2 hX hH t)).intervalIntegral_comp_comm hψ_i]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [innerSL_apply_apply, inner_smul_right, inner_fbmToL2, fbmCov_symm]
  have h3 : ⟪Iψ, Iφ⟫_ℝ =
      ∫ r in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
        ψ' r * φ' u * fbmCov H r.toNNReal u.toNNReal := by
    dsimp only [Iψ]
    rw [real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ),
      ← (innerSL ℝ Iφ).intervalIntegral_comp_comm hψ_i]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    dsimp only [Iφ]
    rw [innerSL_apply_apply, inner_smul_right, real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ),
      ← (innerSL ℝ (fbmToL2 hX hH r.toNNReal)).intervalIntegral_comp_comm hφ_i,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [innerSL_apply_apply, inner_smul_right, inner_fbmToL2]
    ring
  rw [wienerIntegralFbm, wienerIntegralFbm]
  change ⟪ψ (t : ℝ) • fbmToL2 hX hH t - Iψ, φ (t : ℝ) • fbmToL2 hX hH t - Iφ⟫_ℝ = _
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_fbmToL2 hX hH t t]
  simp only [starRingEnd_apply, star_trivial]
  rw [h1, h2, h3]
  ring

end WienerIntegralFbm

/-! ### 1D Integration-by-parts helper for primitives -/

section IntegrationByPartsHelper

private lemma continuousOn_of_intervalIntegral_sub {a b : ℝ} (hab : a ≤ b) {φ φ' : ℝ → ℝ}
    (hftc : ∀ u ∈ Set.Icc a b, φ u - φ a = ∫ s in a..u, φ' s)
    (hint : IntervalIntegrable φ' volume a b) :
    ContinuousOn φ (Icc a b) := by
  have hcont_int : ContinuousOn (fun u ↦ φ a + ∫ s in a..u, φ' s) (Icc a b) :=
    continuousOn_const.add ((intervalIntegral.continuousOn_primitive_interval' hint
      (Set.left_mem_uIcc)).mono (by rw [uIcc_of_le hab]))
  refine hcont_int.congr fun u hu ↦ ?_
  linarith [hftc u hu]

private lemma intervalIntegral_mul_deriv_add_deriv_mul {a b : ℝ} (hab : a ≤ b)
    {F F' G G' : ℝ → ℝ}
    (hF : ∀ u ∈ Set.Icc a b, F u - F a = ∫ s in a..u, F' s)
    (hG : ∀ u ∈ Set.Icc a b, G u - G a = ∫ s in a..u, G' s)
    (hF' : IntervalIntegrable F' volume a b)
    (hG' : IntervalIntegrable G' volume a b) :
    F b * G b - F a * G a = ∫ u in a..b, (F' u * G u + F u * G' u) := by
  have hF_cont : ContinuousOn F (uIcc a b) := by
    rw [uIcc_of_le hab]; exact continuousOn_of_intervalIntegral_sub hab hF hF'
  have hG_cont : ContinuousOn G (uIcc a b) := by
    rw [uIcc_of_le hab]; exact continuousOn_of_intervalIntegral_sub hab hG hG'
  have hF'_on : IntegrableOn F' (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hF'
  have hG'_on : IntegrableOn G' (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hG'
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have : SigmaFinite μ := inferInstance
  have hprod_int : Integrable (Function.uncurry fun r u ↦ F' r * G' u) (μ.prod μ) :=
    hF'_on.mul_prod hG'_on
  have hset_le : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    measurableSet_le measurable_fst measurable_snd
  have hprod_le :
      Integrable (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then F' p.1 * G' p.2 else 0) (μ.prod μ) :=
    (hprod_int.indicator hset_le).congr
      (ae_of_all _ fun p ↦ by
        by_cases hp : p.1 ≤ p.2 <;> simp [Function.uncurry, Set.indicator, hp])
  have hprod_gt :
      Integrable (fun p : ℝ × ℝ ↦ if ¬p.1 ≤ p.2 then F' p.1 * G' p.2 else 0) (μ.prod μ) :=
    (hprod_int.indicator hset_le.compl).congr
      (ae_of_all _ fun p ↦ by
        by_cases hp : p.1 ≤ p.2 <;> simp [Function.uncurry, Set.indicator, hp])
  have hswap2 := MeasureTheory.integral_integral_swap
    (f := fun r u ↦ if ¬r ≤ u then F' r * G' u else 0) hprod_gt
  have hinner1 (r : ℝ) (hr : r ∈ Ioc a b) :
      (∫ u, (if r ≤ u then F' r * G' u else 0) ∂μ) = F' r * (G b - G r) := by
    have hsplit : (fun u ↦ if r ≤ u then F' r * G' u else 0) =ᵐ[μ]
        (Ioc r b).indicator (fun u ↦ F' r * G' u) := by
      dsimp only [μ]
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      have hne_r : ∀ᵐ u : ℝ ∂volume, u ≠ r := by rw [ae_iff]; simp
      filter_upwards [hne_r] with u hne hu
      by_cases hru : r ≤ u
      · have hmem : u ∈ Ioc r b := ⟨lt_of_le_of_ne hru hne.symm, hu.2⟩
        simp [hru, hmem]
      · have hnot : u ∉ Ioc r b := fun h ↦ hru h.1.le
        simp [hru, hnot]
    have hrb : IntervalIntegrable G' volume r b :=
      hG'.mono_set (uIcc_subset_uIcc (Set.mem_uIcc_of_le hr.1.le hr.2) Set.right_mem_uIcc)
    have hsub_ioc : Ioc r b ⊆ Ioc a b := Ioc_subset_Ioc_left hr.1.le
    dsimp only [μ]
    rw [integral_congr_ae hsplit, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub_ioc,
      integral_const_mul, ← intervalIntegral.integral_of_le hr.2]
    have hGb := hG b ⟨hab, le_rfl⟩
    have hGr := hG r ⟨hr.1.le, hr.2⟩
    have har : IntervalIntegrable G' volume a r :=
      hG'.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hr.1.le hr.2))
    have hadj := intervalIntegral.integral_add_adjacent_intervals har hrb
    have hdiff : ∫ x in r..b, G' x = G b - G r := by linarith
    rw [hdiff]
  have hinner2 (u : ℝ) (hu : u ∈ Ioc a b) :
      (∫ r, (if ¬r ≤ u then F' r * G' u else 0) ∂μ) = (F b - F u) * G' u := by
    have hsplit : EqOn (fun r ↦ if ¬r ≤ u then F' r * G' u else 0)
        ((Ioc u b).indicator (fun r ↦ F' r * G' u)) (Ioc a b) := by
      intro r hr; by_cases hru : r ≤ u
      · have hnot : r ∉ Ioc u b := fun h ↦ not_lt_of_ge hru h.1
        simp [hru, hnot]
      · have hmem : r ∈ Ioc u b := ⟨lt_of_not_ge hru, hr.2⟩
        simp [hru, hmem]
    have hub : IntervalIntegrable F' volume u b :=
      hF'.mono_set (uIcc_subset_uIcc (Set.mem_uIcc_of_le hu.1.le hu.2) Set.right_mem_uIcc)
    have hsub_ioc : Ioc u b ⊆ Ioc a b := Ioc_subset_Ioc_left hu.1.le
    dsimp only [μ]
    rw [setIntegral_congr_fun measurableSet_Ioc hsplit, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub_ioc,
      integral_mul_const, ← intervalIntegral.integral_of_le hu.2]
    have hFb := hF b ⟨hab, le_rfl⟩
    have hFu := hF u ⟨hu.1.le, hu.2⟩
    have hau : IntervalIntegrable F' volume a u :=
      hF'.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hu.1.le hu.2))
    have hadj := intervalIntegral.integral_add_adjacent_intervals hau hub
    have hdiff : ∫ x in u..b, F' x = F b - F u := by linarith
    rw [hdiff]
  have houter1 : (∫ r, (∫ u, (if r ≤ u then F' r * G' u else 0) ∂μ) ∂μ) =
      (F b - F a) * G b - ∫ r in a..b, F' r * G r := by
    have hae : (fun r ↦ ∫ u, (if r ≤ u then F' r * G' u else 0) ∂μ) =ᵐ[μ]
        fun r ↦ F' r * G b - F' r * G r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [hinner1 r hr]; ring
    rw [integral_congr_ae hae, integral_sub (hF'_on.mul_const _)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hF'.mul_continuousOn hG_cont)),
      integral_mul_const, ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_of_le hab, ← hF b ⟨hab, le_rfl⟩]
  have houter2 : (∫ r, (∫ u, (if ¬r ≤ u then F' r * G' u else 0) ∂μ) ∂μ) =
      F b * (G b - G a) - ∫ u in a..b, F u * G' u := by
    rw [hswap2]
    have hae : (fun u ↦ ∫ r, (if ¬r ≤ u then F' r * G' u else 0) ∂μ) =ᵐ[μ]
        fun u ↦ F b * G' u - F u * G' u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [hinner2 u hu]; ring
    rw [integral_congr_ae hae, integral_sub (hG'_on.const_mul _)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hG'.continuousOn_mul hF_cont)),
      integral_const_mul, ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_of_le hab, ← hG b ⟨hab, le_rfl⟩]
  have htot : (F b - F a) * (G b - G a) =
      (∫ r, (∫ u, (if r ≤ u then F' r * G' u else 0) ∂μ) ∂μ) +
        (∫ r, (∫ u, (if ¬r ≤ u then F' r * G' u else 0) ∂μ) ∂μ) := by
    rw [hF b ⟨hab, le_rfl⟩, hG b ⟨hab, le_rfl⟩,
      intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    have hprod_eq : (∫ r, (∫ u, F' r * G' u ∂μ) ∂μ) =
        (∫ x, F' x ∂μ) * ∫ x, G' x ∂μ := by
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      dsimp only
      rw [integral_const_mul]
    rw [← hprod_eq]
    have hint1 : Integrable (fun r ↦ ∫ u, (if r ≤ u then F' r * G' u else 0) ∂μ) μ :=
      hprod_le.integral_prod_left
    have hint2 : Integrable (fun r ↦ ∫ u, (if ¬r ≤ u then F' r * G' u else 0) ∂μ) μ :=
      hprod_gt.integral_prod_left
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
    have h1 : Integrable (fun u ↦ if r ≤ u then F' r * G' u else 0) μ :=
      (((hG'_on.const_mul (F' r)).indicator (measurableSet_Ici : MeasurableSet (Set.Ici r)))).congr
        (ae_of_all _ fun u ↦ by by_cases hru : r ≤ u <;> simp [Set.indicator, hru])
    have h2 : Integrable (fun u ↦ if ¬r ≤ u then F' r * G' u else 0) μ :=
      (((hG'_on.const_mul (F' r)).indicator
        (measurableSet_Ici : MeasurableSet (Set.Ici r)).compl)).congr
        (ae_of_all _ fun u ↦ by by_cases hru : r ≤ u <;> simp [Set.indicator, hru])
    rw [← integral_add h1 h2]
    congr 1; ext u; by_cases hru : r ≤ u <;> simp [hru]
  rw [houter1, houter2] at htot
  rw [intervalIntegral.integral_add (hF'.mul_continuousOn hG_cont) (hG'.continuousOn_mul hF_cont)]
  linarith

end IntegrationByPartsHelper

/-! ### Standard Brownian regime `H = 1 / 2` -/

section BrownianRegime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma tendsto_leftStep_Lp_of_continuous {t : ℝ≥0} (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 (t : ℝ))) {φLp : Lp ℝ 2 (timeMeasure t)}
    (hφLp : ⇑φLp =ᵐ[timeMeasure t] fun s : ℝ≥0 ↦ φ s) :
    Tendsto
      (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
        indicatorConstLp 2
          (s := Ioc ((k : ℝ≥0) * t / (m + 1)) (((k + 1 : ℕ) : ℝ≥0) * t / (m + 1)))
          measurableSet_Ioc (measure_ne_top _ _) (φ ((k : ℝ) * (t : ℝ) / (m + 1))))
      atTop (𝓝 φLp) := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  let τ : ℕ → ℕ → ℝ≥0 := fun m k ↦ (k : ℝ≥0) * t / (m + 1)
  let hstep_Lp : ℕ → Lp ℝ 2 (timeMeasure t) := fun m ↦
    ∑ k ∈ Finset.range (m + 1),
      indicatorConstLp 2 (s := Ioc (τ m k) (τ m (k + 1)))
        measurableSet_Ioc (measure_ne_top _ _) (φ (τ m k))
  have hstep_eq : (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
      indicatorConstLp 2
        (s := Ioc ((k : ℝ≥0) * t / (m + 1)) (((k + 1 : ℕ) : ℝ≥0) * t / (m + 1)))
        measurableSet_Ioc (measure_ne_top _ _) (φ ((k : ℝ) * (t : ℝ) / (m + 1)))) = hstep_Lp := by
    funext m
    dsimp only [hstep_Lp, τ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tau_equidistant_coe]
  rw [hstep_eq]
  have hφ_uc : UniformContinuousOn φ (Icc 0 (t : ℝ)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / (2 * Real.sqrt t)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  rw [Metric.uniformContinuousOn_iff] at hφ_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hφ_uc η hη_pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
  filter_upwards [eventually_ge_atTop N] with m hm
  let M : ℕ := m + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  have hmesh : (t : ℝ) / M < δ := by
    rw [div_lt_iff₀ hM_pos]
    have h1 : (t : ℝ) < N * δ := (div_lt_iff₀ hδ_pos).mp hN
    have h2 : (N : ℝ) ≤ M := by exact_mod_cast (hm.trans (Nat.le_succ m))
    exact h1.trans_le (by nlinarith)
  have hτ_mono : Monotone (τ m) := fun i j hij ↦ by dsimp only [τ]; gcongr
  have hτ0 : τ m 0 = 0 := by simp [τ]
  have hτM : τ m M = t := tau_equidistant_end t m
  have hcoe_step : ⇑(hstep_Lp m) =ᵐ[timeMeasure t]
      fun s ↦ ∑ k ∈ Finset.range M,
        (Ioc (τ m k) (τ m (k + 1))).indicator (fun _ ↦ φ (τ m k)) s := by
    have hcoe := Lp.coeFn_finsetSum (s := Finset.range M) (fun k ↦
      indicatorConstLp (μ := timeMeasure t) 2 (s := Ioc (τ m k) (τ m (k + 1)))
        measurableSet_Ioc (measure_ne_top _ _) (φ (τ m k)))
    have ht_ae : ∀ᶠ s in ae (timeMeasure t), ∀ k ∈ Finset.range M,
        indicatorConstLp (μ := timeMeasure t) 2 (s := Ioc (τ m k) (τ m (k + 1)))
          measurableSet_Ioc (measure_ne_top _ _) (φ (τ m k)) s =
          (Ioc (τ m k) (τ m (k + 1))).indicator (fun _ ↦ φ (τ m k)) s :=
      eventually_all_finset (Finset.range M) |>.mpr fun k _ ↦ indicatorConstLp_coeFn
    filter_upwards [hcoe, ht_ae] with s hs1 hs2
    rw [hs1, Finset.sum_apply, Finset.sum_congr rfl hs2]
  have hae_Ioc : ∀ᵐ s ∂timeMeasure t, s ∈ Ioc 0 t := by
    rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
  have hae_sq : ∀ᵐ s ∂timeMeasure t,
      ⟪(hstep_Lp m - φLp : Lp ℝ 2 (timeMeasure t)) s,
        (hstep_Lp m - φLp : Lp ℝ 2 (timeMeasure t)) s⟫_ℝ ≤ η ^ 2 := by
    filter_upwards [Lp.coeFn_sub (hstep_Lp m) φLp, hcoe_step, hφLp, hae_Ioc]
      with s hsub hs_step hs_φ hs_mem
    rw [RCLike.inner_apply, conj_trivial, ← sq, hsub, Pi.sub_apply, hs_step, hs_φ]
    have hs_mem' : s ∈ Ioc (τ m 0) (τ m M) := by rwa [hτ0, hτM]
    obtain ⟨k, hkM, hsk⟩ := TauCeti.exists_lt_mem_Ioc_of_mem_Ioc hs_mem'
    have hsh : (∑ j ∈ Finset.range M,
        (Ioc (τ m j) (τ m (j + 1))).indicator (fun _ ↦ φ (τ m j)) s) = φ (τ m k) := by
      simpa only [simpleHolding_def] using
        simpleHolding_of_mem_Ioc (Ω := Unit) (a := fun j _ ↦ φ (τ m j))
          (hτ_mono.monotoneOn _) hkM hsk ()
    rw [hsh]
    have hs_Icc : (s : ℝ) ∈ Icc 0 (t : ℝ) := ⟨s.coe_nonneg, by exact_mod_cast hs_mem.2⟩
    have hτk_Icc : (τ m k : ℝ) ∈ Icc 0 (t : ℝ) :=
      ⟨(τ m k).coe_nonneg, by
        rw [← hτM]; exact_mod_cast hτ_mono ((Nat.le_succ k).trans (Nat.succ_le_of_lt hkM))⟩
    have hdist_sk : dist (τ m k : ℝ) (s : ℝ) < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (by exact_mod_cast hsk.1))]
      have hstep_len : (τ m (k + 1) : ℝ) - (τ m k : ℝ) = (t : ℝ) / M := by
        dsimp only [τ, M]
        rw [tau_equidistant_coe, tau_equidistant_coe]
        push_cast
        ring
      have hle_k1 : (s : ℝ) ≤ τ m (k + 1) := by exact_mod_cast hsk.2
      linarith
    have hlt_η : |φ (τ m k) - φ s| < η := by
      simpa only [Real.dist_eq] using hδ _ hτk_Icc _ hs_Icc hdist_sk
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hlt_η.le 2
  rw [dist_eq_norm]
  have hsq_le : ‖hstep_Lp m - φLp‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc ∫ s, ⟪(hstep_Lp m - φLp) s, (hstep_Lp m - φLp) s⟫_ℝ ∂timeMeasure t
      _ ≤ ∫ _, η ^ 2 ∂timeMeasure t :=
        integral_mono_ae (L2.integrable_inner _ _) (integrable_const _) hae_sq
      _ = (t : ℝ) * η ^ 2 := by
        rw [integral_const, smul_eq_mul, measureReal_def, timeMeasure_univ, ENNReal.coe_toReal]
      _ = (ε / 2) ^ 2 := by
        dsimp only [η]
        rw [div_pow, mul_pow, Real.sq_sqrt t.coe_nonneg]
        field_simp
  have hnorm_le : ‖hstep_Lp m - φLp‖ ≤ ε / 2 := by
    have h1 := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  linarith

/-- At `H = 1 / 2`, `wienerIntegralFbm` agrees with the Paley–Wiener–Zygmund deterministic Wiener
integral `IsPreBrownianReal.wienerIntegralL2` of the associated standard Brownian motion. -/
theorem wienerIntegralFbm_eq_wienerIntegralL2
    (hX : IsFractionalBrownianMotion (1 / 2) X P) (t : ℝ≥0)
    {φ φ' : ℝ → ℝ}
    (hftc : ∀ u ∈ Set.Icc (0 : ℝ) (t : ℝ), φ u - φ 0 = ∫ s in (0 : ℝ)..u, φ' s)
    (hint : IntervalIntegrable φ' volume 0 (t : ℝ))
    {φLp : Lp ℝ 2 (timeMeasure t)}
    (hφLp : ⇑φLp =ᵐ[timeMeasure t] fun s : ℝ≥0 ↦ φ s) :
    wienerIntegralFbm hX (by norm_num) t φ φ' =
      (isBrownianReal_iff_isFractionalBrownianMotion_half.mpr
        hX).toIsPreBrownianReal.wienerIntegralL2 t φLp := by
  let hB := (isBrownianReal_iff_isFractionalBrownianMotion_half.mpr hX).toIsPreBrownianReal
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · rw [wienerIntegralFbm_zero, hB.wienerIntegralL2_zero]
  let τ : ℕ → ℕ → ℝ≥0 := fun m k ↦ (k : ℝ≥0) * t / (m + 1)
  let hstep_Lp : ℕ → Lp ℝ 2 (timeMeasure t) := fun m ↦
    ∑ k ∈ Finset.range (m + 1),
      indicatorConstLp 2 (s := Ioc (τ m k) (τ m (k + 1)))
        measurableSet_Ioc (measure_ne_top _ _) (φ ((k : ℝ) * (t : ℝ) / (m + 1)))
  have hcont : ContinuousOn φ (Icc 0 (t : ℝ)) :=
    continuousOn_of_intervalIntegral_sub t.coe_nonneg hftc hint
  have htend_rhs : Tendsto (fun m ↦ hB.wienerIntegralL2 t (hstep_Lp m)) atTop
      (𝓝 (hB.wienerIntegralL2 t φLp)) :=
    ((hB.wienerIntegralL2 t).continuous.tendsto φLp).comp
      (tendsto_leftStep_Lp_of_continuous ht hcont hφLp)
  have hstep_eq (m : ℕ) :
      hB.wienerIntegralL2 t (hstep_Lp m) =
        ∑ k ∈ Finset.range (m + 1),
          φ ((k : ℝ) * (t : ℝ) / (m + 1)) •
            (fbmToL2 hX (by norm_num) (τ m (k + 1)) - fbmToL2 hX (by norm_num) (τ m k)) := by
    let M : ℕ := m + 1
    have hτ_mono : Monotone (τ m) := fun i j hij ↦ by dsimp only [τ]; gcongr
    have hτM : τ m M = t := tau_equidistant_end t m
    dsimp only [hstep_Lp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkM : k < M := Finset.mem_range.mp hk
    have hk1_le : τ m (k + 1) ≤ t := by rw [← hτM]; exact hτ_mono hkM
    have hk_le : τ m k ≤ t := (hτ_mono (Nat.le_succ k)).trans hk1_le
    rw [hB.wienerIntegralL2_indicatorConstLp_Ioc_of_le t (hτ_mono (Nat.le_succ k)),
      min_eq_left hk1_le, min_eq_left hk_le]
    have htoL2 (s : ℝ≥0) : hB.toL2 s = fbmToL2 hX (by norm_num) s :=
      Lp.ext ((hB.coeFn_toL2 s).trans (coeFn_fbmToL2 hX (by norm_num) s).symm)
    rw [htoL2, htoL2]
  simp_rw [hstep_eq] at htend_rhs
  exact tendsto_nhds_unique
    (tendsto_stepSum_wienerIntegralFbm hX (by norm_num) t hftc hint) htend_rhs

/-- **Covariance formula for `H = 1 / 2` (Itô isometry)**: for `H = 1 / 2`,
`cov[wienerIntegralFbm hX _ t ψ ψ', wienerIntegralFbm hX _ t φ φ'; P] = ∫ s in 0..t, ψ s * φ s`. -/
theorem covariance_wienerIntegralFbm_half
    (hX : IsFractionalBrownianMotion (1 / 2) X P) (t : ℝ≥0)
    {ψ ψ' φ φ' : ℝ → ℝ}
    (hψ_ftc : ∀ u ∈ Set.Icc (0 : ℝ) (t : ℝ), ψ u - ψ 0 = ∫ s in (0 : ℝ)..u, ψ' s)
    (hψ_int : IntervalIntegrable ψ' volume 0 (t : ℝ))
    (hφ_ftc : ∀ u ∈ Set.Icc (0 : ℝ) (t : ℝ), φ u - φ 0 = ∫ s in (0 : ℝ)..u, φ' s)
    (hφ_int : IntervalIntegrable φ' volume 0 (t : ℝ)) :
    cov[wienerIntegralFbm hX (by norm_num) t ψ ψ',
      wienerIntegralFbm hX (by norm_num) t φ φ'; P] =
      ∫ s in (0 : ℝ)..(t : ℝ), ψ s * φ s := by
  have hφ_cont : ContinuousOn φ (Icc 0 (t : ℝ)) :=
    continuousOn_of_intervalIntegral_sub t.coe_nonneg hφ_ftc hφ_int
  have hφ_i : IntervalIntegrable φ volume 0 (t : ℝ) :=
    hφ_cont.intervalIntegrable_of_Icc t.coe_nonneg
  have h1 (r : ℝ) (hr0 : 0 ≤ r) (hrt : r ≤ (t : ℝ)) :
      φ (t : ℝ) * fbmCov (1 / 2) r.toNNReal t -
        ∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov (1 / 2) r.toNNReal u.toNNReal =
        ∫ u in (0 : ℝ)..r, φ u := by
    have hcov_rt : fbmCov (1 / 2) r.toNNReal t = r := by
      rw [fbmCov_half, Real.coe_toNNReal r hr0, min_eq_left hrt]
    have hsplit : (∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov (1 / 2) r.toNNReal u.toNNReal) =
        (∫ u in (0 : ℝ)..r, φ' u * u) + ∫ u in r..(t : ℝ), φ' u * r := by
      have hcov_u_cont : Continuous fun u : ℝ ↦ fbmCov (1 / 2) r.toNNReal u.toNNReal := by
        have h1' : (fun u : ℝ ↦ fbmCov (1 / 2) r.toNNReal u.toNNReal) =
            fun u : ℝ ↦ min (r.toNNReal : ℝ) (u.toNNReal : ℝ) := funext fun u ↦ fbmCov_half _ _
        rw [h1']
        exact continuous_const.min (NNReal.continuous_coe.comp continuous_real_toNNReal)
      have hall_int : IntervalIntegrable (fun u ↦ φ' u * fbmCov (1 / 2) r.toNNReal u.toNNReal)
          volume 0 (t : ℝ) :=
        hφ_int.mul_continuousOn hcov_u_cont.continuousOn
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hall_int.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hr0 hrt)))
        (hall_int.mono_set (uIcc_subset_uIcc (Set.mem_uIcc_of_le hr0 hrt) Set.right_mem_uIcc))]
      congr 1
      · refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le hr0] at hu
        rw [fbmCov_half, Real.coe_toNNReal r hr0, Real.coe_toNNReal u hu.1, min_eq_right hu.2]
      · refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le hrt] at hu
        rw [fbmCov_half, Real.coe_toNNReal r hr0,
          Real.coe_toNNReal u (hr0.trans hu.1), min_eq_left hu.1]
    have h0r_int := hφ_int.mono_set
      (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hr0 hrt))
    have hibp1 := intervalIntegral_mul_deriv_add_deriv_mul (G := fun u ↦ u) (G' := fun _ ↦ 1) hr0
      (fun u hu ↦ hφ_ftc u ⟨hu.1, hu.2.trans hrt⟩)
      (fun u _ ↦ by simp) h0r_int intervalIntegrable_const
    simp only [mul_zero, sub_zero, mul_one] at hibp1
    rw [intervalIntegral.integral_add
      (h0r_int.mul_continuousOn (g := fun u : ℝ ↦ u) continuousOn_id)
      (hφ_i.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hr0 hrt)))]
      at hibp1
    have hrt_int : ∫ u in r..(t : ℝ), φ' u * r = (φ (t : ℝ) - φ r) * r := by
      rw [intervalIntegral.integral_mul_const]
      congr 1
      have h0t := hφ_ftc (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
      have h0r := hφ_ftc r ⟨hr0, hrt⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals h0r_int
        (hφ_int.mono_set (uIcc_subset_uIcc (Set.mem_uIcc_of_le hr0 hrt) Set.right_mem_uIcc))
      linarith
    rw [hcov_rt, hsplit, hrt_int]
    linarith
  have h1_t : φ (t : ℝ) * fbmCov (1 / 2) t t -
      ∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov (1 / 2) t u.toNNReal =
      ∫ u in (0 : ℝ)..(t : ℝ), φ u := by
    have hnn : ((t : ℝ)).toNNReal = t := Real.toNNReal_coe
    simpa only [hnn] using h1 (t : ℝ) t.coe_nonneg le_rfl
  let Φ : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..r, φ u
  have hΦ_ftc : ∀ r ∈ Set.Icc (0 : ℝ) (t : ℝ), Φ r - Φ 0 = ∫ u in (0 : ℝ)..r, φ u := by
    intro r _; simp [Φ]
  have hΦ_cont : ContinuousOn Φ (uIcc 0 (t : ℝ)) := by
    rw [uIcc_of_le t.coe_nonneg]
    exact continuousOn_of_intervalIntegral_sub t.coe_nonneg hΦ_ftc hφ_i
  have hψ_cont : ContinuousOn ψ (uIcc 0 (t : ℝ)) := by
    rw [uIcc_of_le t.coe_nonneg]
    exact continuousOn_of_intervalIntegral_sub t.coe_nonneg hψ_ftc hψ_int
  have hcov_cont : ContinuousOn (fun r : ℝ ↦ φ (t : ℝ) * fbmCov (1 / 2) r.toNNReal t)
      (uIcc 0 (t : ℝ)) := by
    rw [uIcc_of_le t.coe_nonneg]
    refine (continuousOn_const (c := φ (t : ℝ))).mul
      ((continuous_id : Continuous fun r : ℝ ↦ r).continuousOn.congr fun r hr ↦ ?_)
    dsimp
    rw [fbmCov_half, Real.coe_toNNReal r hr.1, min_eq_left hr.2]
  have hibp2 := intervalIntegral_mul_deriv_add_deriv_mul t.coe_nonneg hψ_ftc hΦ_ftc hψ_int hφ_i
  simp only [Φ, intervalIntegral.integral_same, mul_zero, sub_zero] at hibp2
  rw [intervalIntegral.integral_add (hψ_int.mul_continuousOn hΦ_cont)
    (hφ_i.continuousOn_mul hψ_cont)]
    at hibp2
  rw [covariance_wienerIntegralFbm_eq_inner hX (by norm_num) t hψ_int hφ_int,
    inner_wienerIntegralFbm_eq_double_integral hX (by norm_num) t hψ_int hφ_int]
  have houter : (∫ r in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
      ψ' r * φ' u * fbmCov (1 / 2) r.toNNReal u.toNNReal) =
      (∫ r in (0 : ℝ)..(t : ℝ), ψ' r * (φ (t : ℝ) * fbmCov (1 / 2) r.toNNReal t)) -
        ∫ r in (0 : ℝ)..(t : ℝ), ψ' r * ∫ u in (0 : ℝ)..r, φ u := by
    rw [← intervalIntegral.integral_sub (hψ_int.mul_continuousOn hcov_cont)
      (hψ_int.mul_continuousOn hΦ_cont)]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le t.coe_nonneg] at hr
    have hmul : (∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u * fbmCov (1 / 2) r.toNNReal u.toNNReal) =
        ψ' r * ∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov (1 / 2) r.toNNReal u.toNNReal := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ by ring
    have hsub : φ (t : ℝ) * fbmCov (1 / 2) r.toNNReal t - Φ r =
        ∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov (1 / 2) r.toNNReal u.toNNReal := by
      linarith [h1 r hr.1 hr.2]
    rw [hmul, ← mul_sub, ← hsub]
  have hsymm_term :
      (∫ r in (0 : ℝ)..(t : ℝ), ψ' r * (φ (t : ℝ) * fbmCov (1 / 2) r.toNNReal t)) =
        φ (t : ℝ) * ∫ r in (0 : ℝ)..(t : ℝ), ψ' r * fbmCov (1 / 2) r.toNNReal t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ by ring
  rw [houter, hsymm_term]
  have h1_t' : ψ (t : ℝ) * φ (t : ℝ) * fbmCov (1 / 2) t t -
      ψ (t : ℝ) * ∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov (1 / 2) t u.toNNReal =
      ψ (t : ℝ) * ∫ u in (0 : ℝ)..(t : ℝ), φ u := by
    linear_combination ψ (t : ℝ) * h1_t
  simp only [Φ] at hibp2
  have h3_eq : (∫ r in (0 : ℝ)..(t : ℝ), ψ' r * ∫ u in (0 : ℝ)..r, φ u) =
      ∫ x in (0 : ℝ)..(t : ℝ), ψ' x * ∫ u in (0 : ℝ)..x, φ u := rfl
  rw [h3_eq]
  have hcancel :
      ψ (t : ℝ) * φ (t : ℝ) * fbmCov (1 / 2) t t -
        ψ (t : ℝ) * (∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov (1 / 2) t u.toNNReal) -
        φ (t : ℝ) * (∫ r in (0 : ℝ)..(t : ℝ), ψ' r * fbmCov (1 / 2) r.toNNReal t) +
        ((φ (t : ℝ) * ∫ r in (0 : ℝ)..(t : ℝ), ψ' r * fbmCov (1 / 2) r.toNNReal t) -
          ∫ x in (0 : ℝ)..(t : ℝ), ψ' x * ∫ u in (0 : ℝ)..x, φ u) =
        (ψ (t : ℝ) * φ (t : ℝ) * fbmCov (1 / 2) t t -
          ψ (t : ℝ) * ∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov (1 / 2) t u.toNNReal) -
          ∫ x in (0 : ℝ)..(t : ℝ), ψ' x * ∫ u in (0 : ℝ)..x, φ u := by ring
  rw [hcancel, h1_t', hibp2, add_sub_cancel_left]

end BrownianRegime

end Papers.arxiv_2206_02359
