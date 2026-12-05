module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchaloem Wunkaew, Yuqing Liu, Kirill V.
   Golubnichiy, "Using the Newton-Raphson Method with Automatic Differentiation to Numerically
   Solve Implied Volatility of Stock Option through Binomial Model", arXiv:2207.09033,
   https://arxiv.org/abs/2207.09033. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
public import TauCeti.Probability.Finance.BlackScholes.GeometricBrownianMotion
public import TauCeti.Probability.Finance.BlackScholes.Greeks
public import TauCeti.Probability.Finance.BlackScholes.Limits
public import TauCeti.Probability.Finance.BlackScholes.Smooth
public import TauCeti.Probability.Finance.BlackScholes.ValueProcess

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.BrownianMotion.QuadraticVariation

/-!
# Black--Scholes PDE, Geometric Brownian Motion Itô Drift, and Implied Volatility

This module formalizes Section 1 (*Introduction*) and the continuous-time Black--Scholes reference
model of Wunkaew, Liu, and Golubnichiy (`arXiv:2207.09033`) directly on the canonical carriers
`TauCeti.BlackScholes.{dPlus, dMinus, callPrice, putPrice, callValue}`,
`ProbabilityTheory.cdf (gaussianReal 0 1)`, `ProbabilityTheory.gaussianPDFReal 0 1`,
`TauCeti.Probability.geometricBrownianMotion`, and `ProbabilityTheory.IsItoProcess`:

1. **Asymptotic tails of `cdf (gaussianReal 0 1)` and Black--Scholes PDE**:
   limits of `cdf (gaussianReal 0 1)` at `±∞`, the genuine `deriv`-based Black--Scholes PDE for
   calendar-time and remaining-maturity call prices (both general rate `r` and zero rate `r = 0`)
   via `TauCeti.BlackScholes.callPrice_pde`, and terminal payoff convergence
   `tendsto_callPrice_maturity_nhdsWithin_zero` as `τ → 0⁺`.
2. **Geometric Brownian Motion SDE**:
   proof that `TauCeti.Probability.geometricBrownianMotion s μ σ W` satisfies the linear stochastic
   differential equation `dS_t = μ S_t dt + σ S_t dW_t` (`isItoProcess_geometricBrownianMotion` and
   `geometricBrownianMotion_ito_decomp`), including the zero-drift case `dS_t = σ S_t dW_t`.
3. **Spacetime Itô decomposition of the Black--Scholes call option & volatility-spread sign rule**:
   for `S_t = geometricBrownianMotion s 0 σ W t` (`0 < s`) and a call option priced at implied
   volatility `σHat > 0` with maturity `T` (`r = 0`), proves the almost-sure spacetime Itô
   decomposition on `[0, t₁]` (`(t₁ : ℝ) < T`) by combining Föllmer's spacetime Itô formula along
   vanishing-mesh quadratic-variation subsequences with `tendstoInMeasure_dyadic_riemannIto_local`
   and substituting the zero-rate Black--Scholes PDE, identifying the drift integrand
   `bsExpectedIncrementRate S_u K (T - u) σ σHat = ((σ^2 - σHat^2) / 2) S_u^2 ∂_{SS} C(S_u, T - u)`,
   taking expectations to prove the zero-martingale-mean expected increment identity
   `integral_callValue_zero_rate_sub_eq`, and proving the exact sign equivalences
   `0 < bsExpectedIncrementRate ... ↔ σHat < σ` and `< 0 ↔ σ < σHat`.
4. **Black--Scholes implied volatility existence and uniqueness**:
   strict monotonicity of `TauCeti.BlackScholes.callPrice s r · K τ` on `(0, ∞)`, volatility limits
   at `0⁺` and `+∞`, unique existence `existsUnique_callPrice_impliedVol` on no-arbitrage call
   prices `max (s - K * exp (-r * τ)) 0 < C < s`, and a concrete Wiener-space witness
   `exists_nontrivial_blackScholes_ito_and_impliedVol_witness`.

## Main declarations

* `Papers.«arxiv-2207.09033».tendsto_cdf_gaussianReal_atTop`,
  `Papers.«arxiv-2207.09033».tendsto_cdf_gaussianReal_atBot`,
  `Papers.«arxiv-2207.09033».callPrice_pde_maturity`,
  `Papers.«arxiv-2207.09033».callPrice_pde_maturity_zero_rate`,
  `Papers.«arxiv-2207.09033».callPrice_pde_calendar_zero_rate`,
  `Papers.«arxiv-2207.09033».tendsto_callPrice_maturity_nhdsWithin_zero`: Gaussian CDF tails,
  `deriv`-based Black--Scholes PDEs in remaining maturity and calendar time, and terminal payoff
  boundary limit.
* `Papers.«arxiv-2207.09033».geometricBrownianMotion_ito_decomp`,
  `Papers.«arxiv-2207.09033».isItoProcess_geometricBrownianMotion`,
  `Papers.«arxiv-2207.09033».isItoProcess_geometricBrownianMotion_zero_drift`: Itô SDE for
  `TauCeti.Probability.geometricBrownianMotion`.
* `Papers.«arxiv-2207.09033».bsExpectedIncrementRate`,
  `Papers.«arxiv-2207.09033».callValue_zero_rate_ito_decomp`,
  `Papers.«arxiv-2207.09033».integral_callValue_zero_rate_sub_eq`,
  `Papers.«arxiv-2207.09033».bsExpectedIncrementRate_pos_iff`,
  `Papers.«arxiv-2207.09033».bsExpectedIncrementRate_neg_iff`: spacetime Itô formula for the option
  price along zero-drift GBM, expected option increment, and `σ - σHat` sign criteria.
* `Papers.«arxiv-2207.09033».strictMonoOn_callPrice_vol`,
  `Papers.«arxiv-2207.09033».tendsto_callPrice_vol_atTop`,
  `Papers.«arxiv-2207.09033».tendsto_callPrice_vol_nhdsWithin_zero`,
  `Papers.«arxiv-2207.09033».existsUnique_callPrice_impliedVol`,
  `Papers.«arxiv-2207.09033».exists_nontrivial_blackScholes_ito_and_impliedVol_witness`: implied
  volatility monotonicity, boundary limits, unique existence, and concrete Wiener-space witness.

## Source correspondence

Anchored to `main.tex` (`arXiv:2207.09033`):
* `\section{Introduction}` (`main.tex:109–138`): Black--Scholes PDE (`r = 0` and general `r`),
  European call formula, zero-drift GBM SDE `dS_t = σ S_t dW_t`, Itô expected option increment
  `((σ^2 - σHat^2) / 2) S^2 ∂_{SS} u dt`, and `σ - σHat` sign criterion.
* `\subsection{Binomial Model}` (`main.tex:150–155`): general-drift GBM SDE
  `dS_t = μ S_t dt + σ S_t dW_t`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.BlackScholes
  TauCeti.Probability
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2207_09033

/-! ### 1. Standard normal CDF tails and `deriv`-based Black--Scholes PDE -/

section GaussianTailsAndPDE

/-- As `x → +∞`, the standard normal cumulative distribution function `cdf (gaussianReal 0 1) x`
converges to `1`. -/
theorem tendsto_cdf_gaussianReal_atTop :
    Tendsto (cdf (gaussianReal 0 1)) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun x : ℝ ↦ x / √2) atTop atTop :=
    Tendsto.atTop_div_const (by positivity) tendsto_id
  have herf : Tendsto (fun x : ℝ ↦ (1 + Real.erf (x / √2)) / 2) atTop (𝓝 ((1 + 1) / 2)) :=
    (tendsto_const_nhds.add (TauCeti.Real.tendsto_erf_atTop.comp hdiv)).div_const 2
  norm_num at herf
  exact herf.congr fun x ↦ (cdf_gaussianReal_zero_one x).symm

/-- As `x → -∞`, the standard normal cumulative distribution function `cdf (gaussianReal 0 1) x`
converges to `0`. -/
theorem tendsto_cdf_gaussianReal_atBot :
    Tendsto (cdf (gaussianReal 0 1)) atBot (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ ↦ 1 - cdf (gaussianReal 0 1) (-x)) atBot (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub (tendsto_cdf_gaussianReal_atTop.comp tendsto_neg_atBot_atTop)
  rw [sub_self] at hlim
  exact hlim.congr fun x ↦ by
    simpa only [neg_neg] using (cdf_gaussianReal_zero_one_neg (-x)).symm

/-- **Black--Scholes PDE in time-to-maturity `τ > 0`** (general risk-free rate `r`):
`∂_τ C(s, τ) = (σ^2 / 2) s^2 ∂_{ss} C(s, τ) + r (s ∂_s C(s, τ) - C(s, τ))` for `0 < s`, `0 < K`,
`σ ≠ 0`, and `0 < τ`. -/
theorem callPrice_pde_maturity {s K σ τ : ℝ} (r : ℝ)
    (hs : 0 < s) (hK : 0 < K) (hσ : σ ≠ 0) (hτ : 0 < τ) :
    deriv (callPrice s r σ K) τ =
      (σ ^ 2 / 2) * s ^ 2 * deriv (deriv fun x ↦ callPrice x r σ K τ) s +
        r * (s * deriv (fun x ↦ callPrice x r σ K τ) s - callPrice s r σ K τ) := by
  have hpde := callPrice_pde (r := r) (σ := σ) hs hK (T := τ) (t := 0) (by linarith)
  have hdt : deriv (fun u ↦ callPrice s r σ K (τ - u)) 0 = -deriv (callPrice s r σ K) τ := by
    have hd := hasDerivAt_callPrice_maturity (r := r) hs hK hσ hτ
    have hcomp := (show HasDerivAt (callPrice s r σ K) _ (τ - 0) by simpa [sub_zero] using hd
      ).comp_const_sub τ 0
    rw [hcomp.deriv, hd.deriv]
    ring_nf
  rw [sub_zero] at hpde
  linarith

/-- **Zero-rate Black--Scholes PDE in time-to-maturity `τ > 0`** (`main.tex:113–115`, `r = 0`):
`∂_τ u(S, τ) = (σHat^2 / 2) S^2 ∂_{SS} u(S, τ)` for `0 < S`, `0 < K`, `σHat ≠ 0`, and `0 < τ`. -/
theorem callPrice_pde_maturity_zero_rate {S K σHat τ : ℝ}
    (hS : 0 < S) (hK : 0 < K) (hσHat : σHat ≠ 0) (hτ : 0 < τ) :
    deriv (callPrice S 0 σHat K) τ =
      (σHat ^ 2 / 2) * S ^ 2 * deriv (deriv fun x ↦ callPrice x 0 σHat K τ) S := by
  simpa using callPrice_pde_maturity 0 hS hK hσHat hτ

/-- **Zero-rate Black--Scholes PDE in calendar time `t < T`** (`r = 0`):
`∂_t C(S, T - t) + (σHat^2 / 2) S^2 ∂_{SS} C(S, T - t) = 0` for `0 < S`, `0 < K`, `σHat ≠ 0`, and
`t < T`. -/
theorem callPrice_pde_calendar_zero_rate {S K σHat T t : ℝ}
    (hS : 0 < S) (hK : 0 < K) (hσHat : σHat ≠ 0) (ht : t < T) :
    deriv (fun u ↦ callPrice S 0 σHat K (T - u)) t +
      (σHat ^ 2 / 2) * S ^ 2 * deriv (deriv fun x ↦ callPrice x 0 σHat K (T - t)) S = 0 := by
  let _ := hσHat
  have hpde := callPrice_pde (r := 0) (σ := σHat) hS hK ht
  linarith

/-- **Black--Scholes PDE initial condition** (`main.tex:115, 119`): as `τ → 0⁺`, for `0 < S`,
`0 < K`, `0 < σ`, and all `r : ℝ`, `callPrice S r σ K τ` converges to `max (S - K) 0`. -/
theorem tendsto_callPrice_maturity_nhdsWithin_zero {S K : ℝ} (r : ℝ) {σ : ℝ}
    (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ) :
    Tendsto (callPrice S r σ K) (𝓝[>] 0) (𝓝 (max (S - K) 0)) := by
  simpa only [posPart_def] using tendsto_callPrice_maturity_zero (r := r) hS hσ hK

end GaussianTailsAndPDE

/-! ### 2. Geometric Brownian Motion stochastic differential equation -/

section GeometricBrownianMotionSDE

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_const_Ioc_nnvolume (c : ℝ) (T : ℝ≥0) :
    IntegrableOn (fun _ : ℝ≥0 ↦ c) (Ioc 0 T) nnvolume := by
  have hfin : nnvolume (Ioc 0 T) < ∞ := by simp [nnvolume_Ioc]
  exact integrableOn_const (hs := hfin.ne)

private lemma ae_continuous_geometricBrownianMotion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (s μ σ : ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ geometricBrownianMotion s μ σ W t ω) := by
  filter_upwards [hc] with ω hω
  simp_rw [geometricBrownianMotion_def]
  fun_prop

/-- **Itô integral equation for Geometric Brownian Motion** (`main.tex:152`,
`dS_t = μ S_t dt + σ S_t dW_t`) on any raw filtration `ℱ` with `P`-a.s. continuous Brownian
motion `W`. -/
theorem geometricBrownianMotion_ito_decomp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (s μ σ : ℝ) :
    let S := geometricBrownianMotion s μ σ W
    S ≡ᵐ[P] fun t ω ↦ s + (∫ u in Ioc 0 t, μ * S u ω ∂nnvolume) +
      hW.localItoIntegral (fun u ω' ↦ σ * predictableLeftSample S u ω') t ω := by
  intro S
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ (μ - σ ^ 2 / 2) * (t : ℝ) + σ * W t ω
  have hX_ad : Adapted ℱ X := fun t ↦
    ((hW.adapted t).const_mul σ).const_add ((μ - σ ^ 2 / 2) * (t : ℝ))
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
    filter_upwards [hc] with ω hω
    dsimp only [X]
    fun_prop
  have hσ_loc : LocallyBrownianIntegrable ℱ P (fun _ _ ↦ σ) :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  have hX_decomp : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = X 0 ω + hW.localItoIntegral (fun _ _ ↦ σ) t ω +
        ∫ u in Iic t, (μ - σ ^ 2 / 2) ∂nnvolume := by
    filter_upwards [hW.eval_zero_ae_eq_zero,
      hW.localItoIntegral_const_indist hc (ξ := fun _ ↦ σ) stronglyMeasurable_const]
      with ω hW0 hI t
    have hconst : ∫ u in Iic t, (μ - σ ^ 2 / 2) ∂nnvolume = (μ - σ ^ 2 / 2) * (t : ℝ) := by
      rw [integral_Iic_eq_Ioc, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
        tsub_zero, ENNReal.coe_toReal, mul_comm]
    dsimp only [X]
    rw [NNReal.coe_zero, mul_zero, zero_add, hW0, mul_zero, hI t, hW0, sub_zero, hconst]
    ring
  let f : ℝ → ℝ := fun x ↦ s * Real.exp x
  have hf_c2 : ContDiff ℝ 2 f := contDiff_const.mul Real.contDiff_exp
  have hdf : ∀ x, deriv f x = f x := fun x ↦ by
    dsimp only [f]
    simp [((Real.hasDerivAt_exp x).const_mul s).deriv]
  have hddf : ∀ x, deriv (deriv f) x = f x := fun x ↦ by
    rw [funext hdf, hdf]
  have hito := hW.ito_formula_contDiff_all_time hc hf_c2 hX_ad hX_cont hσ_loc
    (fun T ↦ .of_forall fun _ ↦ by
      rw [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]
      exact integrableOn_const_Ioc_nnvolume _ T)
    hX_decomp
  have hS_eq : ∀ t ω, f (X t ω) = S t ω := fun t ω ↦ by
    dsimp only [f, X, S]; rw [geometricBrownianMotion_def]
  have hloc_congr : hW.localItoIntegral
      (fun u ω' ↦ deriv f (predictableLeftSample X u ω') * σ) ≡ᵐ[P]
      hW.localItoIntegral (fun u ω' ↦ σ * predictableLeftSample S u ω') := by
    have hpred_S := isStronglyPredictable_predictableLeftSample
      (hW.adapted.stronglyAdapted_geometricBrownianMotion s μ σ)
    exact hW.localItoIntegral_congr_indist hc
      (locallyBrownianIntegrable_deriv_comp_mul hf_c2 hX_ad hX_cont hσ_loc)
      (hpred_S.const_mul σ) fun _ ↦ by
        filter_upwards [hX_cont, ae_continuous_geometricBrownianMotion hc s μ σ] with ω hcX hcS
        refine .of_forall fun u ↦ ?_
        rw [predictableLeftSample_eq_of_continuous hcX u,
          predictableLeftSample_eq_of_continuous hcS u, hdf, hS_eq, mul_comm]
  filter_upwards [hW.eval_zero_ae_eq_zero, hito, hloc_congr] with ω hW0 hitoω hlocω t
  have h0 : f (X 0 ω) = s := by
    dsimp only [f, X]
    rw [NNReal.coe_zero, mul_zero, hW0, mul_zero, add_zero, Real.exp_zero, mul_one]
  have heq := hitoω t
  rw [hS_eq t ω, h0, hlocω t, integral_Iic_eq_Ioc] at heq
  have hint : (∫ u in Ioc 0 t, (deriv f (X u ω) * (μ - σ ^ 2 / 2) +
      (1 / 2) * deriv (deriv f) (X u ω) * σ ^ 2) ∂nnvolume) =
      ∫ u in Ioc 0 t, μ * S u ω ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    rw [hdf, hddf, hS_eq]
    ring
  linarith

/-- When `W` is strongly predictable, `TauCeti.Probability.geometricBrownianMotion s μ σ W` is a
canonical `ProbabilityTheory.IsItoProcess` with drift `μ * S_t` and diffusion `σ * S_t`. -/
theorem isItoProcess_geometricBrownianMotion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (s μ σ : ℝ) :
    IsItoProcess ℱ W P (geometricBrownianMotion s μ σ W)
      (fun t ω ↦ μ * geometricBrownianMotion s μ σ W t ω)
      (fun t ω ↦ σ * geometricBrownianMotion s μ σ W t ω) := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ (μ - σ ^ 2 / 2) * (t : ℝ) + σ * W t ω
  have hlin_pred : IsStronglyPredictable ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ (μ - σ ^ 2 / 2) * (t : ℝ)) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ by fun_prop)
  have hlin_ito : IsItoProcess ℱ W P (fun t _ ↦ (μ - σ ^ 2 / 2) * (t : ℝ))
      (fun _ _ ↦ μ - σ ^ 2 / 2) 0 := by
    refine ⟨hW, hc, hlin_pred, .of_forall fun _ ↦ by fun_prop, stronglyMeasurable_const,
      .of_forall fun _ T ↦ integrableOn_const_Ioc_nnvolume _ T,
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
    filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
    rw [NNReal.coe_zero, mul_zero, zero_add, setIntegral_const, smul_eq_mul, Measure.real_def,
      nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, h0 t]
    simp [mul_comm]
  have hW_ito : IsItoProcess ℱ W P (fun t ω ↦ σ * W t ω) 0 (fun _ _ ↦ σ) := by
    refine ⟨hW, hc, hWp.const_mul σ, hc.mono fun _ h ↦ continuous_const.mul h,
      stronglyMeasurable_const, .of_forall fun _ _ ↦ integrableOn_zero,
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
    filter_upwards [hW.eval_zero_ae_eq_zero,
      hW.localItoIntegral_const_indist hc (ξ := fun _ ↦ σ) stronglyMeasurable_const]
      with ω hW0 hI t
    simp [hW0, hI t]
  have hX_ito : IsItoProcess ℱ W P X (fun _ _ ↦ μ - σ ^ 2 / 2) (fun _ _ ↦ σ) := by
    convert hlin_ito.add hW_ito using 1 <;> ext t ω <;> simp
  let f : ℝ → ℝ := fun x ↦ s * Real.exp x
  have hf_c2 : ContDiff ℝ 2 f := contDiff_const.mul Real.contDiff_exp
  have hdf : deriv f = f := funext fun x ↦ by
    dsimp only [f]; simp [((Real.hasDerivAt_exp x).const_mul s).deriv]
  have hcomp := hX_ito.comp_contDiff hf_c2
  have hfx (t : ℝ≥0) (ω : Ω) : f (X t ω) = geometricBrownianMotion s μ σ W t ω := by
    dsimp only [f, X]; rw [geometricBrownianMotion_def]
  have hS_eq : (fun t ω ↦ f (X t ω)) = geometricBrownianMotion s μ σ W := by
    ext t ω; exact hfx t ω
  have hμ_eq : (fun t ω ↦ deriv f (X t ω) * (μ - σ ^ 2 / 2) +
      (1 / 2) * deriv (deriv f) (X t ω) * σ ^ 2) =
      fun t ω ↦ μ * geometricBrownianMotion s μ σ W t ω := by
    ext t ω; rw [hdf, hdf, hfx t ω]; ring
  have hσ_eq : (fun t ω ↦ deriv f (X t ω) * σ) =
      fun t ω ↦ σ * geometricBrownianMotion s μ σ W t ω := by
    ext t ω; rw [hdf, hfx t ω, mul_comm]
  rwa [hS_eq, hμ_eq, hσ_eq] at hcomp

/-- Zero-drift specialization (`main.tex:129`, `dS_t = σ S_t dW_t`):
`geometricBrownianMotion s 0 σ W` is an Itô process with zero drift and diffusion `σ * S_t`. -/
theorem isItoProcess_geometricBrownianMotion_zero_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (s σ : ℝ) :
    IsItoProcess ℱ W P (geometricBrownianMotion s 0 σ W) 0
      (fun t ω ↦ σ * geometricBrownianMotion s 0 σ W t ω) := by
  convert isItoProcess_geometricBrownianMotion hW hc hWp s 0 σ using 1
  ext t ω; simp

end GeometricBrownianMotionSDE

/-! ### 3. Spacetime Itô formula for Black--Scholes option value and `σ - σHat` sign rule -/

section SpacetimeItoOptionIncrement

/-- Infinitesimal Itô expected option increment rate (`main.tex:134`)
`((σ^2 - σHat^2) / 2) * S^2 * ∂_{SS} C(S, τ; r = 0, σHat)`, expressed directly via the second
spatial `deriv` of `TauCeti.BlackScholes.callPrice`. -/
def bsExpectedIncrementRate (S K τ σ σHat : ℝ) : ℝ :=
  ((σ ^ 2 - σHat ^ 2) / 2) * S ^ 2 * deriv (deriv fun x ↦ callPrice x 0 σHat K τ) S

/-- Definitional identity for `bsExpectedIncrementRate`. -/
theorem bsExpectedIncrementRate_def :
    bsExpectedIncrementRate = fun S K τ σ σHat ↦
      ((σ ^ 2 - σHat ^ 2) / 2) * S ^ 2 * deriv (deriv fun x ↦ callPrice x 0 σHat K τ) S := rfl

/-- Evaluation formula for `bsExpectedIncrementRate`. -/
@[simp, grind =]
theorem bsExpectedIncrementRate_apply (S K τ σ σHat : ℝ) :
    bsExpectedIncrementRate S K τ σ σHat =
      ((σ ^ 2 - σHat ^ 2) / 2) * S ^ 2 * deriv (deriv fun x ↦ callPrice x 0 σHat K τ) S := rfl

/-- Predictable delta-hedged diffusion integrand for a Black--Scholes call option with implied
volatility `σHat` along `S = geometricBrownianMotion s 0 σ W` on `[0, t₁]` (`(t₁ : ℝ) < T`). -/
def bsOptionDiffusionIntegrand {Ω : Type*} (s K T σ σHat : ℝ) (t₁ : ℝ≥0)
    (W : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  let S := geometricBrownianMotion s 0 σ W
  if u ≤ t₁ then
    (if 0 < predictableLeftSample S u ω then
      cdf (gaussianReal 0 1) (dPlus (predictableLeftSample S u ω) 0 σHat K (T - (u : ℝ)))
    else 0) * (σ * predictableLeftSample S u ω)
  else 0

/-- Definitional identity for `bsOptionDiffusionIntegrand`. -/
theorem bsOptionDiffusionIntegrand_def {Ω : Type*} (s K T σ σHat : ℝ) (t₁ : ℝ≥0)
    (W : ℝ≥0 → Ω → ℝ) :
    bsOptionDiffusionIntegrand s K T σ σHat t₁ W = fun u ω ↦
      let S := geometricBrownianMotion s 0 σ W
      if u ≤ t₁ then
        (if 0 < predictableLeftSample S u ω then
          cdf (gaussianReal 0 1) (dPlus (predictableLeftSample S u ω) 0 σHat K (T - (u : ℝ)))
        else 0) * (σ * predictableLeftSample S u ω)
      else 0 := rfl

private lemma partial_derivs_eq_of_eqOn_open {W : Set (ℝ × ℝ)} {g G : ℝ × ℝ → ℝ}
    (hW : IsOpen W) (heq : ∀ p ∈ W, g p = G p) {t x : ℝ} (htx : (t, x) ∈ W) :
    deriv (fun u ↦ g (u, x)) t = deriv (fun u ↦ G (u, x)) t ∧
      deriv (deriv fun u ↦ g (u, x)) t = deriv (deriv fun u ↦ G (u, x)) t ∧
      deriv (fun y ↦ g (t, y)) x = deriv (fun y ↦ G (t, y)) x ∧
      deriv (deriv fun y ↦ g (t, y)) x = deriv (deriv fun y ↦ G (t, y)) x := by
  have h1 : (fun u ↦ g (u, x)) =ᶠ[𝓝 t] (fun u ↦ G (u, x)) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hW.mem_nhds htx)] with u hu
    exact heq (u, x) hu
  have h2 : (fun y ↦ g (t, y)) =ᶠ[𝓝 x] (fun y ↦ G (t, y)) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hW.mem_nhds htx)] with y hy
    exact heq (t, y) hy
  exact ⟨h1.deriv_eq, h1.deriv.deriv_eq, h2.deriv_eq, h2.deriv.deriv_eq⟩

/-- Square-integrable predictability (`BrownianIntegrable`) of `bsOptionDiffusionIntegrand` on
`(ℱ, P)`. -/
theorem brownianIntegrable_bsOptionDiffusionIntegrand {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (s K T σ σHat : ℝ) (t₁ : ℝ≥0) :
    BrownianIntegrable ℱ P (bsOptionDiffusionIntegrand s K T σ σHat t₁ W) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let S := geometricBrownianMotion s 0 σ W
  have hpred_S : IsStronglyPredictable ℱ (predictableLeftSample S) :=
    isStronglyPredictable_predictableLeftSample
      (hW.adapted.stronglyAdapted_geometricBrownianMotion s 0 σ)
  have hcdf_m : Measurable (cdf (gaussianReal 0 1)) :=
    (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone.measurable
  have hcore_m : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
      (if 0 < predictableLeftSample S p.1 p.2 then
        cdf (gaussianReal 0 1) (dPlus (predictableLeftSample S p.1 p.2) 0 σHat K (T - (p.1 : ℝ)))
      else 0) * (σ * predictableLeftSample S p.1 p.2)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have ht_m : Measurable (fun p : ℝ≥0 × Ω ↦ T - (p.1 : ℝ)) :=
      measurable_const.sub (NNReal.continuous_coe.measurable.comp (ℱ.measurable_fst_predictable))
    have hdP_m : Measurable (fun p : ℝ≥0 × Ω ↦
        dPlus (predictableLeftSample S p.1 p.2) 0 σHat K (T - (p.1 : ℝ))) :=
      (measurable_dPlus 0 σHat K).comp (hpred_S.measurable.prodMk ht_m)
    have hite_m : Measurable (fun p : ℝ≥0 × Ω ↦
        if 0 < predictableLeftSample S p.1 p.2 then
          cdf (gaussianReal 0 1) (dPlus (predictableLeftSample S p.1 p.2) 0 σHat K (T - (p.1 : ℝ)))
        else 0) :=
      Measurable.ite (measurableSet_lt measurable_const hpred_S.measurable)
        (hcdf_m.comp hdP_m) measurable_const
    exact hite_m.mul (measurable_const.mul hpred_S.measurable)
  have hH_pred : IsStronglyPredictable ℱ (bsOptionDiffusionIntegrand s K T σ σHat t₁ W) :=
    hcore_m.isStronglyPredictable_ite_zero (P := fun u ↦ u ≤ t₁) measurableSet_Iic
  refine ⟨hH_pred, fun U ↦ ?_⟩
  let μU := (volume.restrict (Ioc 0 (U : ℝ))).comap ((↑) : ℝ≥0 → ℝ)
  have hμU_eq : μU = nnvolume.restrict (Ioc 0 U) := by
    dsimp only [μU]
    rw [NNReal.comap_volume_restrict_Ioc, nnvolume_def]
  have : IsFiniteMeasure μU := by
    rw [hμU_eq]; exact ⟨by simp [nnvolume_Ioc]⟩
  let H := bsOptionDiffusionIntegrand s K T σ σHat t₁ W
  have hH_sm : AEStronglyMeasurable (Function.uncurry H) (μU.prod P) :=
    (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hH_sm]
  refine (integrable_prod_iff (hH_sm.norm.pow 2)).mpr ?_
  let C_u (u : ℝ≥0) : ℝ := σ ^ 2 * s ^ 2 * Real.exp (σ ^ 2 * (u : ℝ))
  let C_U : ℝ := C_u U
  have hpoint (u : ℝ≥0) : ∀ᵐ ω ∂P, ‖H u ω‖ ^ 2 ≤
      C_u u * exponentialMartingale (2 * σ) W u ω := by
    filter_upwards [ae_continuous_geometricBrownianMotion hc s 0 σ] with ω hcS
    have hpred_eq : predictableLeftSample S u ω = S u ω :=
      predictableLeftSample_eq_of_continuous hcS u
    have hbound : |H u ω| ≤ |σ| * |S u ω| := by
      dsimp only [H, bsOptionDiffusionIntegrand]
      split_ifs with hu hpos
      · rw [hpred_eq, abs_mul, abs_mul, abs_of_nonneg (cdf_nonneg _ _)]
        have h1 : cdf (gaussianReal 0 1) (dPlus (S u ω) 0 σHat K (T - (u : ℝ))) * |σ| ≤
            1 * |σ| := mul_le_mul_of_nonneg_right (cdf_le_one _ _) (abs_nonneg σ)
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right h1 (abs_nonneg (S u ω))
      · rw [hpred_eq, zero_mul, abs_zero]
        exact mul_nonneg (abs_nonneg σ) (abs_nonneg _)
      · rw [abs_zero]
        exact mul_nonneg (abs_nonneg σ) (abs_nonneg _)
    have hsq : ‖H u ω‖ ^ 2 ≤ σ ^ 2 * |S u ω| ^ 2 := by
      rw [Real.norm_eq_abs]
      calc |H u ω| ^ 2 ≤ (|σ| * |S u ω|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hbound 2
        _ = σ ^ 2 * |S u ω| ^ 2 := by rw [mul_pow, sq_abs]
    have habs2 := abs_rpow_geometricBrownianMotion s 0 σ 2 W u ω
    norm_num at habs2
    have hS2 : |S u ω| ^ 2 = s ^ 2 * Real.exp (σ ^ 2 * (u : ℝ)) *
        exponentialMartingale (2 * σ) W u ω := by
      simpa [S] using habs2
    rw [hS2] at hsq
    calc ‖H u ω‖ ^ 2
        ≤ σ ^ 2 * (s ^ 2 * Real.exp (σ ^ 2 * (u : ℝ)) * exponentialMartingale (2 * σ) W u ω) := hsq
      _ = C_u u * exponentialMartingale (2 * σ) W u ω := by dsimp only [C_u]; ring
  have hH_prod_m : Measurable (Function.uncurry H) :=
    (hH_pred.mono ℱ.predictable_le_prod).measurable
  have hint_fib (u : ℝ≥0) : Integrable (fun ω ↦ ‖H u ω‖ ^ 2) P := by
    have hHu_sm : AEStronglyMeasurable (fun ω ↦ ‖H u ω‖ ^ 2) P :=
      (hH_prod_m.comp
        ((measurable_const (a := u)).prodMk
          (measurable_id : Measurable (id : Ω → Ω)))).aestronglyMeasurable.norm.pow 2
    refine Integrable.mono' ((hW.integrable_exponentialMartingale (2 * σ) u).const_mul (C_u u))
      hHu_sm ?_
    filter_upwards [hpoint u] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hω
  refine ⟨.of_forall hint_fib, ?_⟩
  have hconst_int : Integrable (fun _ : ℝ≥0 ↦ C_U) μU := integrable_const _
  refine hconst_int.mono' (AEStronglyMeasurable.integral_prod_right' (hH_sm.norm.pow 2).norm) ?_
  rw [hμU_eq]
  refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
  have hnn : 0 ≤ ∫ y, ‖((fun x ↦ ‖Function.uncurry H x‖) ^ 2) (u, y)‖ ∂P :=
    integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.norm_of_nonneg hnn]
  have h_eq : (∫ y, ‖((fun x ↦ ‖Function.uncurry H x‖) ^ 2) (u, y)‖ ∂P) =
      ∫ ω, ‖H u ω‖ ^ 2 ∂P := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact Real.norm_of_nonneg (sq_nonneg _)
  rw [h_eq]
  have hCu_le : C_u u ≤ C_U := by
    dsimp only [C_U, C_u]
    gcongr
    exact NNReal.coe_le_coe.mpr hu.2
  calc ∫ ω, ‖H u ω‖ ^ 2 ∂P
      ≤ ∫ ω, C_u u * exponentialMartingale (2 * σ) W u ω ∂P :=
        integral_mono_ae (hint_fib u)
          ((hW.integrable_exponentialMartingale (2 * σ) u).const_mul _) (hpoint u)
    _ = C_u u * ∫ ω, exponentialMartingale (2 * σ) W u ω ∂P :=
        integral_const_mul _ _
    _ = C_u u := by rw [hW.integral_exponentialMartingale, mul_one]
    _ ≤ C_U := hCu_le

private lemma contDiffOn_callValue_gbm {s K T σ σHat : ℝ}
    (hs : 0 < s) (hK : 0 < K) (hσHat : σHat ≠ 0) :
    ContDiffOn ℝ 2
      (fun p : ℝ × ℝ ↦
        callValue (s * Real.exp (-(σ ^ 2 / 2) * p.2 + σ * p.1)) 0 σHat K (T - p.2))
      (univ ×ˢ Iio T) := by
  let _ := And.intro hK hσHat
  intro p hp
  have hspot_c : ContDiffAt ℝ 2
      (fun q : ℝ × ℝ ↦ s * Real.exp (-(σ ^ 2 / 2) * q.2 + σ * q.1)) p := by
    fun_prop
  have htau_c : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ T - q.2) p := by fun_prop
  have hspot_pos : 0 < s * Real.exp (-(σ ^ 2 / 2) * p.2 + σ * p.1) := by positivity
  have htau_pos : 0 < T - p.2 := sub_pos.mpr hp.2
  exact (hspot_c.callValue htau_c hspot_pos htau_pos).contDiffWithinAt

private lemma spacetime_pde_gbm_identity {s K T σ σHat u w : ℝ}
    (hs : 0 < s) (hK : 0 < K) (hσHat : σHat ≠ 0) (hu : u < T) :
    let F : ℝ × ℝ → ℝ := fun p ↦
      callValue (s * Real.exp (-(σ ^ 2 / 2) * p.2 + σ * p.1)) 0 σHat K (T - p.2)
    let S : ℝ := s * Real.exp (-(σ ^ 2 / 2) * u + σ * w)
    deriv (fun t ↦ F (w, t)) u + (1 / 2) * deriv (deriv fun x ↦ F (x, u)) w =
      bsExpectedIncrementRate S K (T - u) σ σHat ∧
    deriv (fun x ↦ F (x, u)) w =
      cdf (gaussianReal 0 1) (dPlus S 0 σHat K (T - u)) * (σ * S) := by
  intro F S
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hτ_pos : 0 < T - u := sub_pos.mpr hu
  have hFeq : ∀ p ∈ (univ ×ˢ Iio T : Set (ℝ × ℝ)),
      F p = callPrice (s * Real.exp (-(σ ^ 2 / 2) * p.2 + σ * p.1)) 0 σHat K (T - p.2) := by
    intro p hp
    dsimp only [F]
    exact callValue_of_pos (by positivity) (sub_pos.mpr hp.2)
  have hpde_eq := partial_derivs_eq_of_eqOn_open (isOpen_univ.prod isOpen_Iio) hFeq
    (show (w, u) ∈ univ ×ˢ Iio T from ⟨trivial, hu⟩)
  let x_t : ℝ → ℝ := fun t ↦ s * Real.exp (-(σ ^ 2 / 2) * t + σ * w)
  have hxt_deriv : HasDerivAt x_t (-(σ ^ 2 / 2) * S) u := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(σ ^ 2 / 2) * t + σ * w) (-(σ ^ 2 / 2) * 1) u :=
      ((hasDerivAt_id u).const_mul (-(σ ^ 2 / 2))).add_const (σ * w)
    convert (hlin.exp.const_mul s) using 1
    dsimp only [S]; ring
  have hc_t : HasDerivAt (fun t ↦ callPrice (x_t t) 0 σHat K (T - t))
      (cdf (gaussianReal 0 1) (dPlus S 0 σHat K (T - u)) * (-(σ ^ 2 / 2) * S) +
        deriv (fun t ↦ callPrice S 0 σHat K (T - t)) u) u := by
    have h_spot := hasDerivAt_callPrice_spot (r := 0) hS_pos hK hσHat hτ_pos
    have h_mat := (hasDerivAt_callPrice_maturity (r := 0) hS_pos hK hσHat hτ_pos).comp_const_sub T u
    have h_fderiv : HasFDerivAt (fun p : ℝ × ℝ ↦ callPrice p.1 0 σHat K p.2)
        ((cdf (gaussianReal 0 1) (dPlus S 0 σHat K (T - u))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (S * gaussianPDFReal 0 1 (dPlus S 0 σHat K (T - u)) * σHat / (2 * √(T - u)) +
            0 * K * Real.exp (-0 * (T - u)) *
              cdf (gaussianReal 0 1) (dMinus S 0 σHat K (T - u))) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) (S, T - u) := by
      have hc2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ callPrice p.1 0 σHat K p.2) (S, T - u) := by
        have hcv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ callValue p.1 0 σHat K p.2) (S, T - u) :=
          (contDiffAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := 2) (p := (S, T - u))).callValue
            (contDiffAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := 2) (p := (S, T - u)))
            hS_pos hτ_pos
        refine hcv.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hS_pos, hτ_pos⟩] with p hp
        exact (callValue_of_pos hp.1 hp.2).symm
      have hfd := (hc2.differentiableAt (by norm_num)).hasFDerivAt
      have h1 : fderiv ℝ (fun p : ℝ × ℝ ↦ callPrice p.1 0 σHat K p.2) (S, T - u) (1, 0) =
          cdf (gaussianReal 0 1) (dPlus S 0 σHat K (T - u)) := by
        have hc1 := (hfd.comp S
          ((hasDerivAt_id S).hasFDerivAt.prodMk
            (hasDerivAt_const S (T - u)).hasFDerivAt)).hasDerivAt
        simpa using hc1.deriv.symm.trans h_spot.deriv
      have h2 : fderiv ℝ (fun p : ℝ × ℝ ↦ callPrice p.1 0 σHat K p.2) (S, T - u) (0, 1) =
          S * gaussianPDFReal 0 1 (dPlus S 0 σHat K (T - u)) * σHat / (2 * √(T - u)) +
            0 * K * Real.exp (-0 * (T - u)) *
              cdf (gaussianReal 0 1) (dMinus S 0 σHat K (T - u)) := by
        have hc2' := (hfd.comp (T - u)
          ((hasDerivAt_const (T - u) S).hasFDerivAt.prodMk
            (hasDerivAt_id (T - u)).hasFDerivAt)).hasDerivAt
        simpa using hc2'.deriv.symm.trans
          (hasDerivAt_callPrice_maturity (r := 0) hS_pos hK hσHat hτ_pos).deriv
      convert hfd using 1
      refine ContinuousLinearMap.ext fun x ↦ ?_
      rcases x with ⟨a, b⟩
      have hab : (a, b) = a • (1, 0) + b • (0, 1) := by ext <;> simp
      conv_rhs => rw [hab]
      rw [map_add, map_smul, map_smul, h1, h2]
      simp [smul_eq_mul]; ring
    have hcomp := (h_fderiv.comp u
      (hxt_deriv.hasFDerivAt.prodMk ((hasDerivAt_id u).const_sub T).hasFDerivAt)).hasDerivAt
    refine hcomp.congr_deriv ?_
    rw [h_mat.deriv]
    simp [smul_eq_mul]
  let x_w : ℝ → ℝ := fun x ↦ s * Real.exp (-(σ ^ 2 / 2) * u + σ * x)
  have hxw_deriv (y : ℝ) : HasDerivAt x_w (σ * x_w y) y := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -(σ ^ 2 / 2) * u + σ * x) (0 + σ * 1) y :=
      (hasDerivAt_const y (-(σ ^ 2 / 2) * u)).add ((hasDerivAt_id y).const_mul σ)
    convert (hlin.exp.const_mul s) using 1
    dsimp only [x_w]; ring
  have hxw_pos (y : ℝ) : 0 < x_w y := by dsimp only [x_w]; positivity
  have hc_w (y : ℝ) : HasDerivAt (fun x ↦ callPrice (x_w x) 0 σHat K (T - u))
      (cdf (gaussianReal 0 1) (dPlus (x_w y) 0 σHat K (T - u)) * (σ * x_w y)) y := by
    exact (hasDerivAt_callPrice_spot (r := 0) (hxw_pos y) hK hσHat hτ_pos).comp y (hxw_deriv y)
  have hcw_eq : deriv (fun x ↦ F (x, u)) w =
      cdf (gaussianReal 0 1) (dPlus S 0 σHat K (T - u)) * (σ * S) := by
    rw [hpde_eq.1]
    exact (hc_w w).deriv
  have hc_ww : HasDerivAt (deriv fun x ↦ callPrice (x_w x) 0 σHat K (T - u))
      (deriv (deriv fun z ↦ callPrice z 0 σHat K (T - u)) S * (σ * S) * (σ * S) +
        cdf (gaussianReal 0 1) (dPlus S 0 σHat K (T - u)) * (σ * (σ * S))) w := by
    have hfun : deriv (fun x ↦ callPrice (x_w x) 0 σHat K (T - u)) =
        fun y ↦ cdf (gaussianReal 0 1) (dPlus (x_w y) 0 σHat K (T - u)) * (σ * x_w y) :=
      funext fun y ↦ (hc_w y).deriv
    rw [hfun]
    have hd_delta : HasDerivAt (fun y ↦ cdf (gaussianReal 0 1) (dPlus (x_w y) 0 σHat K (T - u)))
        (deriv (deriv fun z ↦ callPrice z 0 σHat K (T - u)) S * (σ * S)) w := by
      have h1 : (fun z ↦ cdf (gaussianReal 0 1) (dPlus z 0 σHat K (T - u))) =ᶠ[𝓝 S]
          deriv (fun z ↦ callPrice z 0 σHat K (T - u)) := by
        filter_upwards [Ioi_mem_nhds hS_pos] with z hz
        exact (deriv_callPrice_spot (r := 0) hz hK hσHat hτ_pos).symm
      have h2 := ((hasDerivAt_deriv_callPrice_spot (r := 0) hS_pos hK hσHat
        hτ_pos).congr_of_eventuallyEq h1).comp w (hxw_deriv w)
      rw [(hasDerivAt_deriv_callPrice_spot (r := 0) hS_pos hK hσHat hτ_pos).deriv]
      exact h2
    exact hd_delta.mul ((hxw_deriv w).const_mul σ)
  have hpde := callPrice_pde_calendar_zero_rate hS_pos hK hσHat hu
  refine ⟨?_, hcw_eq⟩
  rw [hpde_eq.2.2.1, hpde_eq.2.1, hc_t.deriv, hc_ww.deriv, bsExpectedIncrementRate_apply]
  linarith

/-- **Spacetime Itô decomposition for a Black--Scholes call option along zero-drift GBM**
(`main.tex:129–134`): for `S_t = geometricBrownianMotion s 0 σ W t` (`0 < s`) and a European call
option valued at volatility `σHat > 0` with maturity `T > 0` (`r = 0`), on `[0, t₁]`
(`(t₁ : ℝ) < T`),
`C(S_t, T - t) - C(s, T) = ∫_0^t ∂_S C(S_u, T - u) σ S_u dW_u +
  ∫_0^t ((σ^2 - σHat^2)/2) S_u^2 ∂_{SS} C(S_u, T - u) du`
almost surely. -/
theorem callValue_zero_rate_ito_decomp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (σ : ℝ) {s K T σHat : ℝ} (hs : 0 < s) (hK : 0 < K) (hσHat : 0 < σHat)
    {t₁ : ℝ≥0} (ht₁ : (t₁ : ℝ) < T) :
    let S := geometricBrownianMotion s 0 σ W
    ∀ᵐ ω ∂P, ∀ t ≤ t₁,
      callValue (S t ω) 0 σHat K (T - (t : ℝ)) - callValue s 0 σHat K T =
        hW.localItoIntegral (bsOptionDiffusionIntegrand s K T σ σHat t₁ W) t ω +
          ∫ u in Ioc 0 t, bsExpectedIncrementRate (S u ω) K (T - (u : ℝ)) σ σHat ∂nnvolume := by
  intro S
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let U : Set (ℝ × ℝ) := univ ×ˢ Iio T
  have hU : IsOpen U := isOpen_univ.prod isOpen_Iio
  let F : ℝ × ℝ → ℝ := fun p ↦
    callValue (s * Real.exp (-(σ ^ 2 / 2) * p.2 + σ * p.1)) 0 σHat K (T - p.2)
  have hF_c2 : ContDiffOn ℝ 2 F U := contDiffOn_callValue_gbm hs hK hσHat.ne'
  have hext (n : ℕ) := exists_contDiff_two_eq_on_open_nhds_of_isCompact hU
    (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ Icc (0 : ℝ) (t₁ : ℝ)))
    (fun p hp ↦ ⟨trivial, hp.2.2.trans_lt ht₁⟩) hF_c2
  choose W_n g_n hWn_open hKn_sub hWn_sub hgn_c2 hgn_eq using hext
  let H := bsOptionDiffusionIntegrand s K T σ σHat t₁ W
  have hH_bi := brownianIntegrable_bsOptionDiffusionIntegrand hW hc s K T σ σHat t₁
  have hfix (t : ℝ≥0) (ht : t ≤ t₁) : ∀ᵐ ω ∂P,
      callValue (S t ω) 0 σHat K (T - (t : ℝ)) - callValue s 0 σHat K T =
        hW.localItoIntegral H t ω +
          ∫ u in Ioc 0 t, bsExpectedIncrementRate (S u ω) K (T - (u : ℝ)) σ σHat ∂nnvolume := by
    have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
    have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
      simpa only [NNReal.coe_zero] using
        NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
    have hclip_prob (u : ℝ≥0) (_ : u ≤ t) : TendstoInMeasure P
        (fun m ω ↦ covariationSum (fun r ↦ W r ω) (fun r ↦ W r ω)
          (fun i ↦ min (uniformNNRealGrid t m i) u))
        atTop (fun _ ↦ ∫ r in Ioc 0 u, (1 : ℝ) ∂nnvolume) := by
      have hc0 (m : ℕ) : min (uniformNNRealGrid t m 0) u = 0 := by simp
      have hcl (m : ℕ) : min (uniformNNRealGrid t m (Fin.last (2 ^ m))) u = u := by
        rw [(hπ m).last_eq, min_eq_right ‹u ≤ t›]
      have hmesh_clip : Tendsto
          (fun m ↦ (partitionMesh (fun i ↦ min (uniformNNRealGrid t m i) u) : ℝ)) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmesh
          (fun _ ↦ NNReal.coe_nonneg _) fun m ↦ NNReal.coe_le_coe.mpr ?_
        rw [partitionMesh_def, partitionMesh_def]
        refine Finset.sup_mono_fun fun i _ ↦ ?_
        have hmono : uniformNNRealGrid t m i.castSucc ≤ uniformNNRealGrid t m i.succ :=
          (hπ m).monotone (Fin.castSucc_le_succ i)
        rw [← NNReal.coe_le_coe, NNReal.coe_sub (min_le_min_right u hmono),
          NNReal.coe_sub hmono, NNReal.coe_min, NNReal.coe_min]
        by_cases h1 : (uniformNNRealGrid t m i.succ : ℝ) ≤ (u : ℝ)
        · have h2 : (uniformNNRealGrid t m i.castSucc : ℝ) ≤ (u : ℝ) :=
            (NNReal.coe_le_coe.mpr hmono).trans h1
          rw [min_eq_left h1, min_eq_left h2]
        · push Not at h1
          rw [min_eq_right h1.le]
          rcases le_total (uniformNNRealGrid t m i.castSucc : ℝ) (u : ℝ) with h2 | h2
          · rw [min_eq_left h2]; linarith
          · rw [min_eq_right h2]; linarith [NNReal.coe_le_coe.mpr hmono]
      have htm := ProbabilityTheory.IsPreBrownianReal.tendstoInMeasure_quadraticSum
        hW.toIsPreBrownianReal
        (fun m _ _ hij ↦ min_le_min_right u ((hπ m).monotone hij)) hc0 hcl
        (fun m i ↦ coe_sub_coe_le_partitionMesh
          (fun _ _ hij ↦ min_le_min_right u ((hπ m).monotone hij)) i)
        hmesh_clip
      have hq_eq :
          (fun k ↦ quadraticSum W (fun i ↦ min (uniformNNRealGrid t k i) u)) =
            fun m ω ↦ covariationSum (fun r ↦ W r ω) (fun r ↦ W r ω)
              (fun i ↦ min (uniformNNRealGrid t m i) u) := by
        ext k ω
        rw [quadraticSum_def, covariationSum_def]
        simp [sq]
      rw [hq_eq] at htm
      simpa only [NNReal.coe_zero, sub_zero, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal] using htm
    obtain ⟨φ, hφ, hqv⟩ := exists_strictMono_ae_hasPathwiseQuadVarAlong_of_tendstoInMeasure
      (M := W) (g := fun _ _ ↦ (1 : ℝ)) hc (fun _ _ ↦ zero_le_one)
      (.of_forall fun _ S' ↦ integrableOn_const_Ioc_nnvolume 1 S') hπ hmesh hclip_prob
    let G_n (n : ℕ) (u : ℝ≥0) (ω : Ω) : ℝ := deriv (fun x ↦ g_n n (x, (u : ℝ))) (W u ω)
    have hgn_c1 (n : ℕ) : ContDiff ℝ ((0 : ℕ) + 1) (g_n n) := (hgn_c2 n).of_le (by norm_num)
    have hGn_ad (n : ℕ) : Adapted ℱ (G_n n) := fun u ↦
      ((contDiff_partial1 (n := 0) (hgn_c1 n)).continuous.measurable.comp
        ((hW.adapted u).prodMk measurable_const))
    have hGn_cont (n : ℕ) : ∀ᵐ ω ∂P, Continuous (fun u ↦ G_n n u ω) := by
      filter_upwards [hc] with ω hcω
      exact (contDiff_partial1 (n := 0) (hgn_c1 n)).continuous.comp
        (hcω.prodMk NNReal.continuous_coe)
    have hW_loc : LocallyBrownianIntegrable ℱ P (fun _ _ ↦ (1 : ℝ)) :=
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
    have hW_id : ∀ᵐ ω ∂P, ∀ u ≤ t,
        W u ω = W 0 ω + hW.localItoIntegral (fun _ _ ↦ (1 : ℝ)) u ω +
          ∫ r in Iic u, (0 : ℝ) ∂nnvolume := by
      filter_upwards [hW.eval_zero_ae_eq_zero,
        hW.localItoIntegral_const_indist hc (ξ := fun _ ↦ (1 : ℝ)) stronglyMeasurable_const]
        with ω hW0 hI u _
      simp [hW0, hI u]
    have hRiem (n : ℕ) : TendstoInMeasure P
        (fun k ω ↦ ∑ i ∈ Finset.range (2 ^ (φ k)),
          G_n n (((i : ℝ≥0) * t) / (2 ^ (φ k) : ℝ≥0)) ω *
            (W ((((i + 1 : ℕ) : ℝ≥0) * t) / (2 ^ (φ k) : ℝ≥0)) ω -
              W (((i : ℝ≥0) * t) / (2 ^ (φ k) : ℝ≥0)) ω))
        atTop
        (fun ω ↦ hW.localItoIntegral
          (fun u ω' ↦ predictableLeftSample (G_n n) u ω' * (1 : ℝ)) t ω +
            ∫ r in Iic t, G_n n r ω * (0 : ℝ) ∂nnvolume) :=
      (hW.tendstoInMeasure_dyadic_riemannIto_local hc (hGn_ad n) (hGn_cont n) hW.adapted
        hW_loc (.of_forall fun _ ↦ integrableOn_zero) hW_id).comp hφ.tendsto_atTop
    obtain ⟨ψ, hψ, hae_riem⟩ := exists_strictMono_ae_forall_countable hRiem
    have hH_loc_eq (n : ℕ) : ∀ᵐ ω ∂P, (∀ u ≤ t, (W u ω, (u : ℝ)) ∈ W_n n) →
        hW.localItoIntegral
          (fun u ω' ↦ predictableLeftSample (G_n n) u ω' * (1 : ℝ)) t ω =
        hW.localItoIntegral H t ω := by
      have hGn1_loc : LocallyBrownianIntegrable ℱ P
          (fun u ω' ↦ predictableLeftSample (G_n n) u ω' * (1 : ℝ)) :=
        hW_loc.mul_continuous_predictable
          (isStronglyPredictable_predictableLeftSample fun u ↦ (hGn_ad n u).stronglyMeasurable)
          (by
            filter_upwards [hGn_cont n] with ω' hcG
            exact hcG.congr fun u ↦ (predictableLeftSample_eq_of_continuous hcG u).symm)
      filter_upwards [hGn_cont n, ae_continuous_geometricBrownianMotion hc s 0 σ,
        (hW.localItoIntegral_sub_indist hc hGn1_loc hH_bi.locallyBrownianIntegrable).ae_eq_eval t,
        hW.localItoIntegral_eq_zero_on_event_ae hc
          (hGn1_loc.sub hH_bi.locallyBrownianIntegrable) t]
        with ω hcGn hcS hsub hzero hmemW
      have h0 : hW.localItoIntegral
          ((fun u ω' ↦ predictableLeftSample (G_n n) u ω' * (1 : ℝ)) - H) t ω = 0 := by
        refine hzero fun u hu ↦ ?_
        have hut1 : u ≤ t₁ := hu.2.trans ht
        dsimp only [Pi.sub_apply]
        rw [sub_eq_zero, predictableLeftSample_eq_of_continuous hcGn u, mul_one]
        have hFeq : ∀ p ∈ W_n n,
            g_n n p = F p := fun p hp ↦ hgn_eq n p hp
        have hder := (partial_derivs_eq_of_eqOn_open (hWn_open n) hFeq (hmemW u hu.2)).1
        have hpde_w := (spacetime_pde_gbm_identity (σ := σ) (u := (u : ℝ)) (w := W u ω) hs hK
          hσHat.ne' ((NNReal.coe_le_coe.mpr hut1).trans_lt ht₁)).2
        have hS_pos : 0 < S u ω := geometricBrownianMotion_pos hs 0 σ W u ω
        dsimp only [G_n, H, bsOptionDiffusionIntegrand]
        rw [hder, hpde_w, ite_eq_left_iff.mpr (fun h ↦ absurd hut1 h),
          predictableLeftSample_eq_of_continuous hcS u,
          ite_eq_left_iff.mpr (fun h ↦ absurd hS_pos h), geometricBrownianMotion_def, zero_sub]
      have hsub' := hsub
      simp only [Pi.sub_apply] at hsub'
      linarith
    filter_upwards [hW.eval_zero_ae_eq_zero, hc, hqv, hae_riem, ae_all_iff.mpr hH_loc_eq]
      with ω hW0 hcω ⟨_, hqvω⟩ hriemω hlocω
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcω.continuousOn : ContinuousOn (fun u : ℝ≥0 ↦ W u ω) (Icc 0 t))
    obtain ⟨n, hn⟩ := exists_nat_gt |M|
    have hmemW (u : ℝ≥0) (hu : u ≤ t) : (W u ω, (u : ℝ)) ∈ W_n n := by
      refine hKn_sub n ⟨abs_le.mp ?_, NNReal.coe_nonneg u, NNReal.coe_le_coe.mpr (hu.trans ht)⟩
      have h1 : |W u ω| ≤ M := by
        simpa [Real.norm_eq_abs] using hM u ⟨bot_le, hu⟩
      have h2 : M ≤ |M| := le_abs_self M
      linarith
    have hFeq : ∀ p ∈ W_n n, g_n n p = F p := fun p hp ↦ hgn_eq n p hp
    have hqv_sub : HasPathwiseQuadVarAlong (fun r ↦ W r.toNNReal ω)
        (densityStieltjes (fun _ ↦ zero_le_one)
          fun S' ↦ integrableOn_const_Ioc_nnvolume 1 S') 0 (t : ℝ) atTop
        (fun k i ↦ (uniformNNRealGrid t (φ (ψ k)) i : ℝ)) :=
      hasPathwiseQuadVarAlong_comp_nat hqvω hψ
    let G_st : ℝ → ℝ → ℝ := fun r x ↦ g_n n (x, r)
    have hGst_c2 : ContDiff ℝ 2 (Function.uncurry G_st) :=
      (hgn_c2 n).comp (contDiff_snd.prodMk contDiff_fst)
    have hpath := hqv_sub.tendsto_spacetime_ito t.coe_nonneg hGst_c2
    simp_rw [Real.toNNReal_coe, Real.toNNReal_zero] at hpath
    have hriem_n := hriemω n
    have hriem_eq : Tendsto
        (fun k ↦ ∑ i : Fin (2 ^ (φ (ψ k))),
          deriv (G_st (uniformNNRealGrid t (φ (ψ k)) i.castSucc : ℝ))
            (W (uniformNNRealGrid t (φ (ψ k)) i.castSucc) ω) *
            (W (uniformNNRealGrid t (φ (ψ k)) i.succ) ω -
              W (uniformNNRealGrid t (φ (ψ k)) i.castSucc) ω))
        atTop (𝓝 (hW.localItoIntegral H t ω)) := by
      rw [← hlocω n hmemW]
      have hzero_int : ∫ r in Iic t, G_n n r ω * (0 : ℝ) ∂nnvolume = 0 := by simp
      rw [← add_zero (hW.localItoIntegral _ t ω), ← hzero_int]
      refine hriem_n.congr fun k ↦ ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [G_st, G_n, uniformNNRealGrid_apply]
    have hlim_eq := tendsto_nhds_unique hriem_eq hpath
    have hg_t : g_n n (W t ω, (t : ℝ)) = callValue (S t ω) 0 σHat K (T - (t : ℝ)) := by
      rw [hgn_eq n _ (hmemW t le_rfl)]
      dsimp only [F, S]
      rw [geometricBrownianMotion_def]
      ring_nf
    have hg_0 : g_n n (W 0 ω, 0) = callValue s 0 σHat K T := by
      rw [show (0 : ℝ) = ((0 : ℝ≥0) : ℝ) from rfl, hgn_eq n _ (hmemW 0 bot_le)]
      dsimp only [F]
      simp [hW0]
    have hqv_int : (∫ r in Ioc (0 : ℝ) (t : ℝ), deriv (deriv (G_st r)) (W r.toNNReal ω)
        ∂(densityStieltjes (fun _ ↦ zero_le_one)
          fun S' ↦ integrableOn_const_Ioc_nnvolume 1 S').measure) =
        ∫ u in Ioc 0 t, deriv (deriv (G_st (u : ℝ))) (W u ω) ∂nnvolume := by
      rw [setIntegral_densityStieltjes_eq _ _ t]
      · refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
        simp
      · exact ((contDiff_partial1 (n := 0) (contDiff_partial1 (n := 1) (hgn_c2 n))).continuous.comp
          ((hcω.comp continuous_real_toNNReal).prodMk continuous_id)).continuousOn
    have hdt_int : (∫ r in (0 : ℝ)..(t : ℝ), deriv (fun u ↦ G_st u (W r.toNNReal ω)) r) =
        ∫ u in Ioc 0 t, deriv (fun r ↦ G_st r (W u ω)) (u : ℝ) ∂nnvolume := by
      rw [intervalIntegral.integral_of_le t.coe_nonneg, ← map_coe_timeMeasure t, timeMeasure_def,
        ← nnvolume_def]
      rw [integral_map (f := fun x : ℝ ↦ deriv (fun u ↦ G_st u (W x.toNNReal ω)) x)
        NNReal.isClosedEmbedding_coe.measurableEmbedding.measurable.aemeasurable
        (((contDiff_partial2 (n := 0) (hgn_c1 n)).continuous.comp
          ((hcω.comp continuous_real_toNNReal).prodMk continuous_id)).aestronglyMeasurable)]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      simp
    have hcont1 : ContinuousOn (fun u : ℝ≥0 ↦ deriv (fun r ↦ G_st r (W u ω)) (u : ℝ)) (Icc 0 t) :=
      ((contDiff_partial2 (n := 0) (hgn_c1 n)).continuous.comp
        (hcω.prodMk NNReal.continuous_coe)).continuousOn
    have hcont2 : ContinuousOn
        (fun u : ℝ≥0 ↦ (1 / 2) * deriv (deriv (G_st (u : ℝ))) (W u ω)) (Icc 0 t) :=
      (continuous_const.mul ((contDiff_partial1 (n := 0) (contDiff_partial1 (n := 1)
        (hgn_c2 n))).continuous.comp (hcω.prodMk NNReal.continuous_coe))).continuousOn
    have hint1 : IntegrableOn (fun u : ℝ≥0 ↦ deriv (fun r ↦ G_st r (W u ω)) (u : ℝ))
        (Ioc 0 t) nnvolume :=
      (hcont1.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hint2 : IntegrableOn
        (fun u : ℝ≥0 ↦ (1 / 2) * deriv (deriv (G_st (u : ℝ))) (W u ω)) (Ioc 0 t) nnvolume :=
      (hcont2.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hdrift_eq :
        (∫ u in Ioc 0 t, deriv (fun r ↦ G_st r (W u ω)) (u : ℝ) ∂nnvolume) +
          (1 / 2) * ∫ u in Ioc 0 t, deriv (deriv (G_st (u : ℝ))) (W u ω) ∂nnvolume =
        ∫ u in Ioc 0 t, bsExpectedIncrementRate (S u ω) K (T - (u : ℝ)) σ σHat ∂nnvolume := by
      rw [← integral_const_mul, ← integral_add hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hut : u ≤ t := hu.2
      have hut1 : u ≤ t₁ := hut.trans ht
      have hder := partial_derivs_eq_of_eqOn_open (hWn_open n) hFeq (hmemW u hut)
      have hpde_1 := (spacetime_pde_gbm_identity (σ := σ) (u := (u : ℝ)) (w := W u ω) hs hK
        hσHat.ne' ((NNReal.coe_le_coe.mpr hut1).trans_lt ht₁)).1
      dsimp only [G_st, S]
      rw [hder.2.1, hder.2.2.1, hpde_1, geometricBrownianMotion_def]
      ring_nf
    dsimp only [G_st] at hlim_eq hqv_int hdt_int hdrift_eq
    rw [hg_t, hg_0, hqv_int, hdt_int] at hlim_eq
    linarith
  have hcont_lhs : ∀ᵐ ω ∂P, ContinuousOn
      (fun t : ℝ≥0 ↦ callValue (S t ω) 0 σHat K (T - (t : ℝ)) - callValue s 0 σHat K T)
      (Icc 0 t₁) := by
    filter_upwards [ae_continuous_geometricBrownianMotion hc s 0 σ] with ω hcS
    exact ((continuous_callValue hσHat hK).comp (hcS.prodMk (continuous_const.sub
      NNReal.continuous_coe))).sub continuous_const |>.continuousOn
  have hcont_rhs : ∀ᵐ ω ∂P, ContinuousOn
      (fun t : ℝ≥0 ↦ hW.localItoIntegral H t ω +
        ∫ u in Ioc 0 t, bsExpectedIncrementRate (S u ω) K (T - (u : ℝ)) σ σHat ∂nnvolume)
      (Icc 0 t₁) := by
    have hrate_cont : ∀ᵐ ω ∂P, ContinuousOn
        (fun u : ℝ≥0 ↦ bsExpectedIncrementRate (S u ω) K (T - (u : ℝ)) σ σHat) (Icc 0 t₁) := by
      filter_upwards [ae_continuous_geometricBrownianMotion hc s 0 σ] with ω hcS
      have hgamma_eq : ∀ u ∈ Icc 0 t₁,
          bsExpectedIncrementRate (S u ω) K (T - (u : ℝ)) σ σHat =
            ((σ ^ 2 - σHat ^ 2) / 2) * (S u ω) ^ 2 *
              (gaussianPDFReal 0 1 (dPlus (S u ω) 0 σHat K (T - (u : ℝ))) /
                (S u ω * (σHat * √(T - (u : ℝ))))) := by
        intro u hu
        have hSu_pos : 0 < S u ω := geometricBrownianMotion_pos hs 0 σ W u ω
        have htau_pos : 0 < T - (u : ℝ) := sub_pos.mpr ((NNReal.coe_le_coe.mpr hu.2).trans_lt ht₁)
        rw [bsExpectedIncrementRate_apply,
          (hasDerivAt_deriv_callPrice_spot (r := 0) hSu_pos hK hσHat.ne' htau_pos).deriv]
      refine ContinuousOn.congr ?_ hgamma_eq
      have hpdf : Continuous (gaussianPDFReal 0 1) := by
        simp_rw [funext (gaussianPDFReal_zero_one)]
        fun_prop
      have hdplus : ContinuousOn
          (fun u : ℝ≥0 ↦ dPlus (S u ω) 0 σHat K (T - (u : ℝ))) (Icc 0 t₁) := by
        have hnum : ContinuousOn
            (fun u : ℝ≥0 ↦ Real.log (S u ω / K) + (0 + σHat ^ 2 / 2) * (T - (u : ℝ)))
            (Icc 0 t₁) :=
          ((hcS.continuousOn.div_const K).log fun u _ ↦
            div_ne_zero (geometricBrownianMotion_pos hs 0 σ W u ω).ne' hK.ne').add
            (continuousOn_const.mul (continuousOn_const.sub NNReal.continuous_coe.continuousOn))
        have hden : ContinuousOn
            (fun u : ℝ≥0 ↦ σHat * √(T - (u : ℝ))) (Icc 0 t₁) :=
          continuousOn_const.mul
            (Real.continuous_sqrt.comp_continuousOn
              (continuousOn_const.sub NNReal.continuous_coe.continuousOn))
        refine (hnum.div hden fun u hu ↦ ?_).congr fun u _ ↦
          dPlus_def (S u ω) 0 σHat K (T - (u : ℝ))
        have htau_pos : 0 < T - (u : ℝ) := sub_pos.mpr ((NNReal.coe_le_coe.mpr hu.2).trans_lt ht₁)
        exact mul_ne_zero hσHat.ne' (Real.sqrt_pos.mpr htau_pos).ne'
      refine (continuousOn_const.mul (hcS.continuousOn.pow 2)).mul
        ((hpdf.comp_continuousOn hdplus).div
          (hcS.continuousOn.mul (continuousOn_const.mul
            (Real.continuous_sqrt.comp_continuousOn
              (continuousOn_const.sub NNReal.continuous_coe.continuousOn)))) fun u hu ↦ ?_)
      have hSu_pos : 0 < S u ω := geometricBrownianMotion_pos hs 0 σ W u ω
      have htau_pos : 0 < T - (u : ℝ) := sub_pos.mpr ((NNReal.coe_le_coe.mpr hu.2).trans_lt ht₁)
      exact mul_ne_zero hSu_pos.ne'
        (mul_ne_zero hσHat.ne' (Real.sqrt_pos.mpr htau_pos).ne')
    filter_upwards [hW.ae_continuous_localItoIntegral hc hH_bi.locallyBrownianIntegrable,
      hrate_cont] with ω hcI hrc
    let g_ind : ℝ≥0 → ℝ := fun u ↦
      if u ≤ t₁ then bsExpectedIncrementRate (S u ω) K (T - (u : ℝ)) σ σHat else 0
    have hg_ind_eq : (fun u : ℝ≥0 ↦ g_ind u) =
        (Iic t₁).indicator
          (fun u : ℝ≥0 ↦ bsExpectedIncrementRate (S u ω) K (T - (u : ℝ)) σ σHat) := by
      ext u; simp [g_ind, indicator]
    have hint_t1 : IntegrableOn
        (fun u : ℝ≥0 ↦ bsExpectedIncrementRate (S u ω) K (T - (u : ℝ)) σ σHat)
        (Ioc 0 t₁) nnvolume :=
      (hrc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hint_all : ∀ T' : ℝ≥0, IntegrableOn g_ind (Ioc 0 T') nnvolume := by
      intro T'
      change IntegrableOn (fun u : ℝ≥0 ↦ g_ind u) (Ioc 0 T') nnvolume
      rw [hg_ind_eq, integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet]
      exact hint_t1.mono_set fun x hx ↦ ⟨hx.2.1, hx.1⟩
    have hint_cont : ContinuousOn
        (fun t : ℝ≥0 ↦ ∫ u in Ioc 0 t,
          bsExpectedIncrementRate (S u ω) K (T - (u : ℝ)) σ σHat ∂nnvolume)
        (Icc 0 t₁) := by
      refine (continuous_integral_Ioc_of_forall_integrable hint_all).continuousOn.congr
        fun t ht ↦ ?_
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      simp [g_ind, hu.2.trans ht.2]
    exact hcI.continuousOn.add hint_cont
  have hrat (q : ℚ) (hq : (q : ℝ) ∈ Icc (0 : ℝ) (t₁ : ℝ)) :
      ∀ᵐ ω ∂P, callValue (S ⟨q, hq.1⟩ ω) 0 σHat K (T - ((⟨q, hq.1⟩ : ℝ≥0) : ℝ)) -
        callValue s 0 σHat K T =
        hW.localItoIntegral H ⟨q, hq.1⟩ ω +
          ∫ u in Ioc 0 ⟨q, hq.1⟩,
            bsExpectedIncrementRate (S u ω) K (T - (u : ℝ)) σ σHat ∂nnvolume :=
    hfix ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)
  filter_upwards [hcont_lhs, hcont_rhs, hfix t₁ le_rfl, hfix 0 bot_le,
    ae_all_iff.mpr fun q : ℚ ↦ ae_all_iff.mpr fun hq : (q : ℝ) ∈ Icc (0 : ℝ) (t₁ : ℝ) ↦
      hrat q hq] with ω hcl hcr ht1 h0 hq
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact ht1
  · rcases eq_or_lt_of_le (bot_le : 0 ≤ t) with ht0_eq | ht0
    · subst ht0_eq; exact h0
    · by_contra hne
      have hdiff_cont : ContinuousOn
          (fun u : ℝ≥0 ↦
            (callValue (S u ω) 0 σHat K (T - (u : ℝ)) - callValue s 0 σHat K T) -
              (hW.localItoIntegral H u ω +
                ∫ r in Ioc 0 u, bsExpectedIncrementRate (S r ω) K (T - (r : ℝ)) σ σHat ∂nnvolume))
          (Icc 0 t₁) := hcl.sub hcr
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousOn_iff.mp hdiff_cont t ⟨bot_le, ht⟩
        (|(callValue (S t ω) 0 σHat K (T - (t : ℝ)) - callValue s 0 σHat K T) -
          (hW.localItoIntegral H t ω +
            ∫ r in Ioc 0 t, bsExpectedIncrementRate (S r ω) K (T - (r : ℝ)) σ σHat ∂nnvolume)|)
        (abs_pos.mpr (sub_ne_zero.mpr hne))
      have ha_lt_b : (t : ℝ) < min (t₁ : ℝ) ((t : ℝ) + δ / 2) := by
        refine lt_min (NNReal.coe_lt_coe.mpr hlt) (by linarith)
      obtain ⟨q, hqab⟩ := exists_rat_btwn ha_lt_b
      have hq0 : (0 : ℝ) ≤ q := le_trans t.coe_nonneg hqab.1.le
      have hqt1 : (q : ℝ) ≤ t₁ := hqab.2.le.trans (min_le_left _ _)
      have hq_mem : (q : ℝ) ∈ Icc (0 : ℝ) (t₁ : ℝ) := ⟨hq0, hqt1⟩
      let q_nn : ℝ≥0 := ⟨q, hq0⟩
      have hq_dist : dist q_nn t < δ := by
        change |(q : ℝ) - (t : ℝ)| < δ
        rw [abs_lt]
        have := hqab.2.trans_le (min_le_right _ _)
        constructor <;> linarith [hqab.1]
      have hq_val := hball q_nn ⟨bot_le, NNReal.coe_le_coe.mp hqt1⟩ hq_dist
      have hq_zero :
          (callValue (S q_nn ω) 0 σHat K (T - (q_nn : ℝ)) - callValue s 0 σHat K T) -
            (hW.localItoIntegral H q_nn ω +
              ∫ r in Ioc 0 q_nn, bsExpectedIncrementRate (S r ω) K (T - (r : ℝ)) σ σHat ∂nnvolume) =
            0 := sub_eq_zero.mpr (hq q hq_mem)
      rw [hq_zero, Real.dist_eq, zero_sub, abs_neg] at hq_val
      exact lt_irrefl _ hq_val

/-- **Expected Black--Scholes option increment under zero-drift GBM** (`main.tex:131–134`):
taking `P`-expectation of `callValue_zero_rate_ito_decomp` over `[0, t₁]` (`(t₁ : ℝ) < T`) cancels
the zero-mean Itô stochastic integral against `W`, yielding
`E[C(S_{t₁}, T - t₁) - C(s, T)] = E[∫_0^{t₁} ((σ^2 - σHat^2)/2) S_u^2 ∂_{SS} C(S_u, T - u) du]`. -/
theorem integral_callValue_zero_rate_sub_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (σ : ℝ) {s K T σHat : ℝ} (hs : 0 < s) (hK : 0 < K) (hσHat : 0 < σHat)
    {t₁ : ℝ≥0} (ht₁ : (t₁ : ℝ) < T) :
    let S := geometricBrownianMotion s 0 σ W
    ∫ ω, (callValue (S t₁ ω) 0 σHat K (T - (t₁ : ℝ)) - callValue s 0 σHat K T) ∂P =
      ∫ ω, (∫ u in Ioc 0 t₁,
        bsExpectedIncrementRate (S u ω) K (T - (u : ℝ)) σ σHat ∂nnvolume) ∂P := by
  intro S
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H := bsOptionDiffusionIntegrand s K T σ σHat t₁ W
  have hH_bi := brownianIntegrable_bsOptionDiffusionIntegrand hW hc s K T σ σHat t₁
  have hdecomp := callValue_zero_rate_ito_decomp hW hc σ hs hK hσHat ht₁
  have hloc_ito := (hW.localItoIntegral_eq_itoIntegral_indist hc hH_bi).ae_eq_eval t₁
  have hae : (fun ω ↦ callValue (S t₁ ω) 0 σHat K (T - (t₁ : ℝ)) - callValue s 0 σHat K T) =ᵐ[P]
      fun ω ↦ hW.itoIntegral H t₁ ω +
        ∫ u in Ioc 0 t₁, bsExpectedIncrementRate (S u ω) K (T - (u : ℝ)) σ σHat ∂nnvolume := by
    filter_upwards [hdecomp, hloc_ito] with ω hd hl
    rw [hd t₁ le_rfl, hl]
  have hint_I : Integrable (fun ω ↦ hW.itoIntegral H t₁ ω) P :=
    (hW.memLp_itoIntegral hc hH_bi t₁).integrable one_le_two
  have hint_lhs : Integrable
      (fun ω ↦ callValue (S t₁ ω) 0 σHat K (T - (t₁ : ℝ)) - callValue s 0 σHat K T) P := by
    refine Integrable.sub ?_ (integrable_const _)
    change Integrable (fun ω ↦ callValue (geometricBrownianMotion s 0 σ W t₁ ω) 0 σHat K
      (T - (t₁ : ℝ))) P
    refine Integrable.mono'
      ((hW.toIsPreBrownianReal.integrable_geometricBrownianMotion s 0 σ t₁).add
        (integrable_const (K * Real.exp (-0 * (T - (t₁ : ℝ))))))
      (((continuous_callValue hσHat hK).measurable.comp
        (((hW.adapted.stronglyAdapted_geometricBrownianMotion s 0 σ t₁).mono
          (ℱ.le t₁)).measurable.prodMk
          measurable_const)).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    have hS_nn : 0 ≤ geometricBrownianMotion s 0 σ W t₁ ω :=
      (geometricBrownianMotion_pos hs 0 σ W t₁ ω).le
    have hcv_nn : 0 ≤ callValue (geometricBrownianMotion s 0 σ W t₁ ω) 0 σHat K
        (T - (t₁ : ℝ)) :=
      callValue_nonneg hσHat _ _ _ _
    rw [Real.norm_of_nonneg hcv_nn]
    have hle := callValue_le (r := 0) (σ := σHat) (τ := T - (t₁ : ℝ)) hS_nn hK.le
    have hpos : 0 < K * Real.exp (-0 * (T - (t₁ : ℝ))) := by positivity
    dsimp only [Pi.add_apply]
    linarith
  have hint_drift : Integrable (fun ω ↦ ∫ u in Ioc 0 t₁,
      bsExpectedIncrementRate (S u ω) K (T - (u : ℝ)) σ σHat ∂nnvolume) P := by
    have hcongr := hint_lhs.congr hae
    exact (hcongr.sub hint_I).congr (.of_forall fun ω ↦ add_sub_cancel_left _ _)
  rw [integral_congr_ae hae, integral_add hint_I hint_drift,
    hW.integral_itoIntegral_eq_zero hc hH_bi t₁, zero_add]

/-- **Positive expected option drift criterion** (`main.tex:137`): for `0 < S`, `0 < K`, `0 < τ`,
`0 < σ`, and `0 < σHat`, `bsExpectedIncrementRate S K τ σ σHat > 0` if and only if `σHat < σ`. -/
theorem bsExpectedIncrementRate_pos_iff (S : ℝ) {K τ σ σHat : ℝ}
    (hS : 0 < S) (hK : 0 < K) (hτ : 0 < τ) (hσ : 0 < σ) (hσHat : 0 < σHat) :
    0 < bsExpectedIncrementRate S K τ σ σHat ↔ σHat < σ := by
  rw [bsExpectedIncrementRate_apply, mul_assoc]
  have hS2 : 0 < S ^ 2 := sq_pos_of_pos hS
  have hgam : 0 < deriv (deriv fun x ↦ callPrice x 0 σHat K τ) S :=
    deriv_deriv_callPrice_spot_pos (r := 0) hS hK hσHat hτ
  have hfac : 0 < S ^ 2 * deriv (deriv fun x ↦ callPrice x 0 σHat K τ) S := mul_pos hS2 hgam
  constructor
  · intro hpos
    have h1 : 0 < (σ ^ 2 - σHat ^ 2) / 2 := pos_of_mul_pos_left hpos hfac.le
    have h2 : σHat ^ 2 < σ ^ 2 := by linarith
    nlinarith
  · intro hlt
    have h1 : 0 < (σ ^ 2 - σHat ^ 2) / 2 := by nlinarith
    exact mul_pos h1 hfac

/-- **Negative expected option drift criterion** (`main.tex:137`): for `0 < S`, `0 < K`, `0 < τ`,
`0 < σ`, and `0 < σHat`, `bsExpectedIncrementRate S K τ σ σHat < 0` if and only if `σ < σHat`. -/
theorem bsExpectedIncrementRate_neg_iff (S : ℝ) {K τ σ σHat : ℝ}
    (hS : 0 < S) (hK : 0 < K) (hτ : 0 < τ) (hσ : 0 < σ) (hσHat : 0 < σHat) :
    bsExpectedIncrementRate S K τ σ σHat < 0 ↔ σ < σHat := by
  rw [bsExpectedIncrementRate_apply, mul_assoc]
  have hS2 : 0 < S ^ 2 := sq_pos_of_pos hS
  have hgam : 0 < deriv (deriv fun x ↦ callPrice x 0 σHat K τ) S :=
    deriv_deriv_callPrice_spot_pos (r := 0) hS hK hσHat hτ
  have hfac : 0 < S ^ 2 * deriv (deriv fun x ↦ callPrice x 0 σHat K τ) S := mul_pos hS2 hgam
  constructor
  · intro hneg
    have h1 : (σ ^ 2 - σHat ^ 2) / 2 < 0 := neg_of_mul_neg_left hneg hfac.le
    have h2 : σ ^ 2 < σHat ^ 2 := by linarith
    nlinarith
  · intro hlt
    have h1 : (σ ^ 2 - σHat ^ 2) / 2 < 0 := by nlinarith
    exact mul_neg_of_neg_of_pos h1 hfac

end SpacetimeItoOptionIncrement

/-! ### 4. Black--Scholes implied volatility existence and uniqueness -/

section ImpliedVolatility

/-- Strict monotonicity of `TauCeti.BlackScholes.callPrice s r · K τ` with respect to positive
volatility `σ ∈ Set.Ioi 0` when `0 < s`, `0 < K`, and `0 < τ`. -/
theorem strictMonoOn_callPrice_vol {s K : ℝ} (r : ℝ) {τ : ℝ}
    (hs : 0 < s) (hK : 0 < K) (hτ : 0 < τ) :
    StrictMonoOn (fun v ↦ callPrice s r v K τ) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun v hv ↦ (hasDerivAt_callPrice_volatility (r := r) (τ := τ) hs hK
      (by simpa [interior_Ioi] using hv : (0 : ℝ) < v).ne').continuousAt.continuousWithinAt)
    fun v hv ↦ ?_
  have hv_pos : 0 < v := by simpa [interior_Ioi] using hv
  exact deriv_callPrice_volatility_pos (r := r) hs hK hv_pos.ne' hτ

private lemma dPlus_vol_decomp (s r K : ℝ) {τ σ : ℝ} (hτ : 0 < τ) (hσ : σ ≠ 0) :
    dPlus s r σ K τ =
      (Real.log (s / K) + r * τ) / (σ * √τ) + (√τ / 2) * σ := by
  have hsq : 0 < √τ := Real.sqrt_pos.mpr hτ
  rw [dPlus_def]
  field_simp [hσ, hsq.ne']
  rw [Real.sq_sqrt hτ.le]
  ring

private lemma dMinus_vol_decomp (s r K : ℝ) {τ σ : ℝ} (hτ : 0 < τ) (hσ : σ ≠ 0) :
    dMinus s r σ K τ =
      (Real.log (s / K) + r * τ) / (σ * √τ) - (√τ / 2) * σ := by
  rw [dMinus_def, dPlus_vol_decomp s r K hτ hσ]
  ring

/-- As `σ → +∞`, `TauCeti.BlackScholes.callPrice s r σ K τ` converges to the spot price `s`
for `0 < s`, `0 < K`, and `0 < τ`. -/
theorem tendsto_callPrice_vol_atTop (s r K : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun v ↦ callPrice s r v K τ) atTop (𝓝 s) := by
  have hsq : 0 < √τ := Real.sqrt_pos.mpr hτ
  have hhalf : 0 < √τ / 2 := half_pos hsq
  have hinv : Tendsto (fun v : ℝ ↦ (v * √τ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_mul_const hsq)
  have hdiv : Tendsto (fun v : ℝ ↦ (Real.log (s / K) + r * τ) / (v * √τ)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun v : ℝ ↦ (Real.log (s / K) + r * τ) * (v * √τ)⁻¹) atTop
        (𝓝 ((Real.log (s / K) + r * τ) * 0)) := hinv.const_mul _
    rw [mul_zero] at hmul
    exact hmul.congr fun v ↦ (div_eq_mul_inv _ _).symm
  have hlin : Tendsto (fun v : ℝ ↦ (√τ / 2) * v) atTop atTop :=
    Tendsto.const_mul_atTop hhalf tendsto_id
  have hlin_neg : Tendsto (fun v : ℝ ↦ -((√τ / 2) * v)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hlin
  have hd1 : Tendsto (fun v : ℝ ↦ dPlus s r v K τ) atTop atTop :=
    (hdiv.add_atTop hlin).congr'
      (eventually_gt_atTop 0 |>.mono fun v hv ↦ (dPlus_vol_decomp s r K hτ hv.ne').symm)
  have hd2 : Tendsto (fun v : ℝ ↦ dMinus s r v K τ) atTop atBot :=
    (hdiv.add_atBot hlin_neg).congr'
      (eventually_gt_atTop 0 |>.mono fun v hv ↦ by
        change (Real.log (s / K) + r * τ) / (v * √τ) + -((√τ / 2) * v) = dMinus s r v K τ
        rw [dMinus_vol_decomp s r K hτ hv.ne']
        ring)
  have hcall : Tendsto (fun v : ℝ ↦
      s * cdf (gaussianReal 0 1) (dPlus s r v K τ) -
        K * Real.exp (-r * τ) * cdf (gaussianReal 0 1) (dMinus s r v K τ))
      atTop (𝓝 (s * 1 - K * Real.exp (-r * τ) * 0)) :=
    ((tendsto_cdf_gaussianReal_atTop.comp hd1).const_mul s).sub
      ((tendsto_cdf_gaussianReal_atBot.comp hd2).const_mul (K * Real.exp (-r * τ)))
  simpa only [mul_one, mul_zero, sub_zero] using
    hcall.congr fun v ↦ (callPrice_def s r v K τ).symm

/-- As `σ → 0⁺`, `TauCeti.BlackScholes.callPrice s r σ K τ` converges to the discounted intrinsic
value `max (s - K * exp (-r * τ)) 0` for `0 < s`, `0 < K`, and `0 < τ`. -/
theorem tendsto_callPrice_vol_nhdsWithin_zero (r : ℝ) {s K τ : ℝ}
    (hs : 0 < s) (hK : 0 < K) (hτ : 0 < τ) :
    Tendsto (fun v ↦ callPrice s r v K τ) (𝓝[>] 0) (𝓝 (max (s - K * Real.exp (-r * τ)) 0)) := by
  have hsq : 0 < √τ := Real.sqrt_pos.mpr hτ
  have hhalf : 0 < √τ / 2 := half_pos hsq
  have hlin : Tendsto (fun v : ℝ ↦ (√τ / 2) * v) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun v : ℝ ↦ (√τ / 2) * v) := continuous_const.mul continuous_id
    simpa only [mul_zero] using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  have hlin_neg : Tendsto (fun v : ℝ ↦ -((√τ / 2) * v)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using hlin.neg
  have hinv : Tendsto (fun v : ℝ ↦ (v * √τ)⁻¹) (𝓝[>] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun v (hv : 0 < v) ↦ mul_pos hv hsq⟩
    have hc : Continuous (fun v : ℝ ↦ v * √τ) := continuous_id.mul continuous_const
    simpa only [zero_mul] using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  set c : ℝ := Real.log (s / K) + r * τ with hc_def
  rcases lt_trichotomy c 0 with hc | hc | hc
  · have hlt : s < K * Real.exp (-r * τ) := by
      have hlog : Real.log (s / K) < -r * τ := by dsimp only [c] at hc; linarith
      have hdiv : s / K < Real.exp (-r * τ) := (Real.log_lt_iff_lt_exp (div_pos hs hK)).mp hlog
      rw [mul_comm]
      exact (div_lt_iff₀ hK).mp hdiv
    have hmax : max (s - K * Real.exp (-r * τ)) 0 = 0 := max_eq_right (sub_nonpos.mpr hlt.le)
    rw [hmax]
    have hdiv_top_neg : Tendsto (fun v : ℝ ↦ (-c) / (v * √τ)) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using hinv.const_mul_atTop (neg_pos.mpr hc)
    have hd1 : Tendsto (fun v : ℝ ↦ dPlus s r v K τ) (𝓝[>] 0) atBot := by
      have h1 := tendsto_neg_atTop_atBot.comp
        (tendsto_atTop_add_right_of_le' (𝓝[>] 0) (-1) hdiv_top_neg
          (hlin_neg.eventually (le_mem_nhds (by norm_num : (-1 : ℝ) < 0))))
      refine h1.congr' (eventually_nhdsWithin_of_forall fun v (hv : 0 < v) ↦ ?_)
      dsimp only [Function.comp_def]
      rw [dPlus_vol_decomp s r K hτ hv.ne']
      ring
    have hd2 : Tendsto (fun v : ℝ ↦ dMinus s r v K τ) (𝓝[>] 0) atBot := by
      have h1 := tendsto_neg_atTop_atBot.comp
        (tendsto_atTop_add_right_of_le' (𝓝[>] 0) (-1) hdiv_top_neg
          (hlin.eventually (le_mem_nhds (by norm_num : (-1 : ℝ) < 0))))
      refine h1.congr' (eventually_nhdsWithin_of_forall fun v (hv : 0 < v) ↦ ?_)
      dsimp only [Function.comp_def]
      rw [dMinus_vol_decomp s r K hτ hv.ne']
      ring
    have hcall : Tendsto (fun v : ℝ ↦
        s * cdf (gaussianReal 0 1) (dPlus s r v K τ) -
          K * Real.exp (-r * τ) * cdf (gaussianReal 0 1) (dMinus s r v K τ))
        (𝓝[>] 0) (𝓝 (s * 0 - K * Real.exp (-r * τ) * 0)) :=
      ((tendsto_cdf_gaussianReal_atBot.comp hd1).const_mul s).sub
        ((tendsto_cdf_gaussianReal_atBot.comp hd2).const_mul (K * Real.exp (-r * τ)))
    simpa only [mul_zero, sub_zero] using hcall.congr fun v ↦ (callPrice_def s r v K τ).symm
  · have heq : s = K * Real.exp (-r * τ) := by
      have hlog : Real.log (s / K) = -r * τ := by dsimp only [c] at hc; linarith
      have hdiv : s / K = Real.exp (-r * τ) := by
        rw [← hlog, Real.exp_log (div_pos hs hK)]
      rw [(div_eq_iff hK.ne').mp hdiv, mul_comm]
    have hmax : max (s - K * Real.exp (-r * τ)) 0 = 0 := by rw [heq, sub_self, max_self]
    rw [hmax]
    have hd1 : Tendsto (fun v : ℝ ↦ dPlus s r v K τ) (𝓝[>] 0) (𝓝 0) :=
      hlin.congr' (eventually_nhdsWithin_of_forall fun v (hv : 0 < v) ↦ by
        change (√τ / 2) * v = dPlus s r v K τ
        rw [dPlus_vol_decomp s r K hτ hv.ne', ← hc_def, hc, zero_div, zero_add])
    have hd2 : Tendsto (fun v : ℝ ↦ dMinus s r v K τ) (𝓝[>] 0) (𝓝 0) :=
      hlin_neg.congr' (eventually_nhdsWithin_of_forall fun v (hv : 0 < v) ↦ by
        change -((√τ / 2) * v) = dMinus s r v K τ
        rw [dMinus_vol_decomp s r K hτ hv.ne', ← hc_def, hc, zero_div, zero_sub])
    have hcdf0 := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero 0).continuousAt.tendsto
    have hcall : Tendsto (fun v : ℝ ↦
        s * cdf (gaussianReal 0 1) (dPlus s r v K τ) -
          K * Real.exp (-r * τ) * cdf (gaussianReal 0 1) (dMinus s r v K τ))
        (𝓝[>] 0)
        (𝓝 (s * cdf (gaussianReal 0 1) 0 - K * Real.exp (-r * τ) * cdf (gaussianReal 0 1) 0)) :=
      ((hcdf0.comp hd1).const_mul s).sub ((hcdf0.comp hd2).const_mul (K * Real.exp (-r * τ)))
    have hzero : s * cdf (gaussianReal 0 1) 0 -
        K * Real.exp (-r * τ) * cdf (gaussianReal 0 1) 0 = 0 := by
      rw [heq, sub_self]
    rw [hzero] at hcall
    exact hcall.congr fun v ↦ (callPrice_def s r v K τ).symm
  · have hgt : K * Real.exp (-r * τ) < s := by
      have hlog : -r * τ < Real.log (s / K) := by dsimp only [c] at hc; linarith
      have hdiv : Real.exp (-r * τ) < s / K := (Real.lt_log_iff_exp_lt (div_pos hs hK)).mp hlog
      rw [mul_comm]
      exact (lt_div_iff₀ hK).mp hdiv
    have hmax : max (s - K * Real.exp (-r * τ)) 0 = s - K * Real.exp (-r * τ) :=
      max_eq_left (sub_nonneg.mpr hgt.le)
    rw [hmax]
    have hdiv_top : Tendsto (fun v : ℝ ↦ c / (v * √τ)) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using hinv.const_mul_atTop hc
    have hd1 : Tendsto (fun v : ℝ ↦ dPlus s r v K τ) (𝓝[>] 0) atTop :=
      (tendsto_atTop_add_right_of_le' (𝓝[>] 0) (-1) hdiv_top
        (hlin.eventually (le_mem_nhds (by norm_num : (-1 : ℝ) < 0)))).congr'
        (eventually_nhdsWithin_of_forall fun v (hv : 0 < v) ↦
          (dPlus_vol_decomp s r K hτ hv.ne').symm)
    have hd2 : Tendsto (fun v : ℝ ↦ dMinus s r v K τ) (𝓝[>] 0) atTop :=
      (tendsto_atTop_add_right_of_le' (𝓝[>] 0) (-1) hdiv_top
        (hlin_neg.eventually (le_mem_nhds (by norm_num : (-1 : ℝ) < 0)))).congr'
        (eventually_nhdsWithin_of_forall fun v (hv : 0 < v) ↦ by
          change c / (v * √τ) + -(√τ / 2 * v) = dMinus s r v K τ
          rw [dMinus_vol_decomp s r K hτ hv.ne']; ring)
    have hcall : Tendsto (fun v : ℝ ↦
        s * cdf (gaussianReal 0 1) (dPlus s r v K τ) -
          K * Real.exp (-r * τ) * cdf (gaussianReal 0 1) (dMinus s r v K τ))
        (𝓝[>] 0) (𝓝 (s * 1 - K * Real.exp (-r * τ) * 1)) :=
      ((tendsto_cdf_gaussianReal_atTop.comp hd1).const_mul s).sub
        ((tendsto_cdf_gaussianReal_atTop.comp hd2).const_mul (K * Real.exp (-r * τ)))
    simpa only [mul_one] using hcall.congr fun v ↦ (callPrice_def s r v K τ).symm

/-- **Existence and uniqueness of Black--Scholes implied volatility**: for `0 < s`, `0 < K`,
`0 < τ`, and any market call price `C` strictly between the no-arbitrage bounds
`max (s - K * exp (-r * τ)) 0 < C < s`, there exists a unique volatility `σHat > 0` such that
`TauCeti.BlackScholes.callPrice s r σHat K τ = C`. -/
theorem existsUnique_callPrice_impliedVol (r : ℝ) {s K τ C : ℝ}
    (hs : 0 < s) (hK : 0 < K) (hτ : 0 < τ)
    (hlo : max (s - K * Real.exp (-r * τ)) 0 < C) (hhi : C < s) :
    ∃! σHat ∈ Set.Ioi 0, callPrice s r σHat K τ = C := by
  have ha_ev : ∀ᶠ v in 𝓝[>] 0, callPrice s r v K τ < C ∧ v ∈ Set.Ioi (0 : ℝ) :=
    ((tendsto_callPrice_vol_nhdsWithin_zero r hs hK hτ).eventually
      (gt_mem_nhds hlo)).and self_mem_nhdsWithin
  obtain ⟨a, ha_lt, ha_pos⟩ := ha_ev.exists
  have hb_ev : ∀ᶠ v in atTop, C < callPrice s r v K τ ∧ a ≤ v :=
    ((tendsto_callPrice_vol_atTop s r K hτ).eventually (lt_mem_nhds hhi)).and
      (eventually_ge_atTop a)
  obtain ⟨b, hb_gt, hab⟩ := hb_ev.exists
  have hcont : ContinuousOn (fun v ↦ callPrice s r v K τ) (Set.Icc a b) := by
    intro v hv
    have hv_pos : 0 < v := lt_of_lt_of_le ha_pos hv.1
    exact (hasDerivAt_callPrice_volatility (r := r) (τ := τ) hs hK
      hv_pos.ne').continuousAt.continuousWithinAt
  obtain ⟨σHat, hσHat_mem, hσHat_eq⟩ :=
    intermediate_value_Icc hab hcont ⟨ha_lt.le, hb_gt.le⟩
  have hσHat_pos : σHat ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le ha_pos hσHat_mem.1
  refine ⟨σHat, ⟨hσHat_pos, hσHat_eq⟩, ?_⟩
  rintro σ' ⟨hσ'_pos, hσ'_eq⟩
  exact (strictMonoOn_callPrice_vol r hs hK hτ).injOn hσ'_pos hσHat_pos
    (hσ'_eq.trans hσHat_eq.symm)

/-- Non-degenerate intended-domain witness on Wiener space combining the zero-drift GBM SDE,
Black--Scholes implied volatility existence/uniqueness, positive Gamma and Vega, and positive
expected option increment rate at `s = 100`, `K = 100`, `r = 0`, `τ = 1`, `σHat = 1 / 5`, and
`σ = 3 / 10`. -/
theorem exists_nontrivial_blackScholes_ito_and_impliedVol_witness :
    let C := callPrice 100 0 (1 / 5) 100 1
    max (100 - 100 * Real.exp (-0 * 1)) 0 < C ∧ C < 100 ∧
      (∃! σHat ∈ Set.Ioi (0 : ℝ), callPrice 100 0 σHat 100 1 = C) ∧
      0 < deriv (deriv fun x ↦ callPrice x 0 (1 / 5) 100 1) 100 ∧
      0 < deriv (fun v ↦ callPrice 100 0 v 100 1) (1 / 5) ∧
      0 < bsExpectedIncrementRate 100 100 1 (3 / 10) (1 / 5) ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
        (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
        (_ : IsFilteredPreBrownianReal ℱ W P),
        Nontrivial Ω ∧
        IsItoProcess ℱ W P (geometricBrownianMotion 100 0 (3 / 10) W) 0
          (fun t ω ↦ (3 / 10) * geometricBrownianMotion 100 0 (3 / 10) W t ω) := by
  intro C
  have hC_eq : C = 100 * (cdf (gaussianReal 0 1) (1 / 10) - cdf (gaussianReal 0 1) (-1 / 10)) := by
    dsimp only [C]
    rw [callPrice_def, dMinus_def, dPlus_def]
    have hd1 : (Real.log (100 / 100) + (0 + (1 / 5 : ℝ) ^ 2 / 2) * 1) / ((1 / 5 : ℝ) * √1) =
        1 / 10 := by norm_num
    rw [hd1]
    have hd2 : (1 / 10 : ℝ) - (1 / 5 : ℝ) * √1 = -1 / 10 := by norm_num
    rw [hd2]
    norm_num
    ring
  have hC_pos : 0 < C := by
    rw [hC_eq]
    have hlt : cdf (gaussianReal 0 1) (-1 / 10) < cdf (gaussianReal 0 1) (1 / 10) :=
      strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
    linarith
  have hlo : max (100 - 100 * Real.exp (-0 * 1)) 0 < C := by
    have hmax : max (100 - 100 * Real.exp (-0 * 1)) 0 = 0 := by norm_num
    rwa [hmax]
  have hhi : C < 100 := by
    rw [hC_eq]
    have h1 : cdf (gaussianReal 0 1) (1 / 10) < 1 := cdf_gaussianReal_lt_one 0 one_ne_zero (1 / 10)
    have h2 : 0 < cdf (gaussianReal 0 1) (-1 / 10) := cdf_gaussianReal_pos 0 one_ne_zero (-1 / 10)
    linarith
  have himp : ∃! σHat ∈ Set.Ioi (0 : ℝ), callPrice 100 0 σHat 100 1 = C :=
    existsUnique_callPrice_impliedVol 0 (by norm_num) (by norm_num) (by norm_num) hlo hhi
  have hgamma : 0 < deriv (deriv fun x ↦ callPrice x 0 (1 / 5) 100 1) 100 :=
    deriv_deriv_callPrice_spot_pos (r := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hvega : 0 < deriv (fun v ↦ callPrice 100 0 v 100 1) (1 / 5) :=
    deriv_callPrice_volatility_pos (r := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hito : 0 < bsExpectedIncrementRate 100 100 1 (3 / 10) (1 / 5) :=
    (bsExpectedIncrementRate_pos_iff 100 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr (by norm_num)
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hnt, hW, hc, _⟩ := exists_not_isItoProcess_wrong_drift
  have hWp : IsStronglyPredictable ℱ W :=
    StronglyAdapted.isStronglyPredictable_of_continuous hW.adapted.stronglyAdapted hc
  refine ⟨hlo, hhi, himp, hgamma, hvega, hito, Ω, mΩ, P, hP, ℱ, W, hW, hnt, ?_⟩
  exact isItoProcess_geometricBrownianMotion_zero_drift hW (.of_forall hc) hWp 100 (3 / 10)

end ImpliedVolatility

end Papers.arxiv_2207_09033
