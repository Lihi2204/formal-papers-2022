module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Lifshits, Arman Tadevosian, "On the
   maximum of random assignment process", arXiv:2201.11390, https://arxiv.org/abs/2201.11390.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2201_11390.TailQuantile
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic

import PaperLib.Analysis.Asymptotics.KaramataInverse
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gumbel.Moments
import TauCeti.Probability.Distributions.Laplace.Quantile
import TauCeti.Probability.Distributions.Poisson.Quantile
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# Tail Quantiles, Integrability, and Slow Variation for Standard Distributions

This module verifies the first-moment integrability, exact or asymptotic tail-quantile formulas,
divergence at $0^+$, and slow variation at $0^+$ for the five benchmark probability laws
considered in the examples section of the paper:

1. **Standard normal** $\mathcal{N}(0, 1)$ (`ProbabilityTheory.gaussianReal 0 1`): exact formula
   $g(p) = \sqrt{2}\,\mathrm{erf}^{-1}(1 - 2p)$ and asymptotic equivalence
   $g(p) \sim \sqrt{2 \log p^{-1}}$ as $p \to 0^+$ via Mills' ratio bounds.
2. **Unit-rate exponential** $\mathrm{Exp}(1)$ (`ProbabilityTheory.expMeasure 1`): exact formula
   $g(p) = -\log p$ on $(0, 1)$.
3. **Standard Gumbel** $\mathrm{Gumbel}(0, 1)$ (`TauCeti.Probability.gumbelMeasure 0 1`): exact
   formula $g(p) = -\log(-\log(1 - p))$ on $(0, 1)$ and $g(p) \sim -\log p$ as $p \to 0^+$.
4. **Standard Laplace** $\mathrm{Laplace}(0, 1)$ (`TauCeti.Probability.laplaceMeasure 0 1`): exact
   formula $g(p) = -\log(2p)$ on $(0, 1 / 2)$ and $g(p) \sim -\log p$ as $p \to 0^+$.
5. **Poisson** $\mathrm{Poisson}(\lambda)$ (`Po(ℝ, lam)` for `0 < lam`): divergence
   $g(p) \to +\infty$ and asymptotic equivalence $g(p) \sim -\log p / \log(\log p^{-1})$ as
   $p \to 0^+$ proved from elementary tail-series comparison and factorial bounds.

## Main declarations

- `Papers.arxiv_2201_11390.integrable_id_gaussianReal_zero_one`,
  `Papers.arxiv_2201_11390.tailQuantile_gaussianReal_zero_one`,
  `Papers.arxiv_2201_11390.tendsto_tailQuantile_gaussianReal_zero_one`,
  `Papers.arxiv_2201_11390.isEquivalent_tailQuantile_gaussianReal_zero_one`,
  `Papers.arxiv_2201_11390.isSlowlyVaryingAtZero_tailQuantile_gaussianReal_zero_one`.
- `Papers.arxiv_2201_11390.integrable_id_expMeasure_one`,
  `Papers.arxiv_2201_11390.tailQuantile_expMeasure_one`,
  `Papers.arxiv_2201_11390.tendsto_tailQuantile_expMeasure_one`,
  `Papers.arxiv_2201_11390.isSlowlyVaryingAtZero_tailQuantile_expMeasure_one`.
- `Papers.arxiv_2201_11390.integrable_id_gumbelMeasure_zero_one`,
  `Papers.arxiv_2201_11390.tailQuantile_gumbelMeasure_zero_one`,
  `Papers.arxiv_2201_11390.isEquivalent_tailQuantile_gumbelMeasure_zero_one`,
  `Papers.arxiv_2201_11390.tendsto_tailQuantile_gumbelMeasure_zero_one`,
  `Papers.arxiv_2201_11390.isSlowlyVaryingAtZero_tailQuantile_gumbelMeasure_zero_one`.
- `Papers.arxiv_2201_11390.integrable_id_laplaceMeasure_zero_one`,
  `Papers.arxiv_2201_11390.tailQuantile_laplaceMeasure_zero_one`,
  `Papers.arxiv_2201_11390.isEquivalent_tailQuantile_laplaceMeasure_zero_one`,
  `Papers.arxiv_2201_11390.tendsto_tailQuantile_laplaceMeasure_zero_one`,
  `Papers.arxiv_2201_11390.isSlowlyVaryingAtZero_tailQuantile_laplaceMeasure_zero_one`.
- `Papers.arxiv_2201_11390.integrable_id_map_cast_poissonMeasure`,
  `Papers.arxiv_2201_11390.tendsto_tailQuantile_poissonMeasure`,
  `Papers.arxiv_2201_11390.isEquivalent_tailQuantile_poissonMeasure`,
  `Papers.arxiv_2201_11390.isSlowlyVaryingAtZero_tailQuantile_poissonMeasure`.

## Source correspondence

Corresponds to the examples table and tail-quantile verifications in Section 4 of Mikhail Lifshits
and Arman Tadevosian, *"On the maximum of random assignment process"* (`arXiv:2201.11390`).
-/

@[expose] public section

namespace Papers.arxiv_2201_11390

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal Nat NNReal Topology

/-! ### Shared helpers for logarithmic scales -/

private lemma tendsto_neg_log_nhdsGT_zero :
    Tendsto (fun p : ℝ ↦ -Real.log p) (𝓝[>] (0 : ℝ)) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

private lemma isSlowlyVaryingAtZero_neg_log :
    Asymptotics.IsSlowlyVaryingAtZero (fun p : ℝ ↦ -Real.log p) := by
  have h := Asymptotics.isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp
    Asymptotics.isSlowlyVarying_log
  exact h.congr (Eventually.of_forall fun p ↦ Real.log_inv p)

private lemma isSlowlyVaryingAtZero_sqrt_two_log_inv :
    Asymptotics.IsSlowlyVaryingAtZero (fun p : ℝ ↦ Real.sqrt (2 * Real.log p⁻¹)) := by
  have hlog2 : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ 2 * Real.log x) :=
    Asymptotics.isSlowlyVarying_log.const_mul two_pos
  have hsqrt : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ Real.sqrt (2 * Real.log x)) :=
    (hlog2.rpow_const (1 / 2 : ℝ)).congr
      (Eventually.of_forall fun x ↦ (Real.sqrt_eq_rpow (2 * Real.log x)).symm)
  exact Asymptotics.isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp hsqrt

private lemma tendsto_log_div_id_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero

private lemma tendsto_log_div_sq_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x ^ 2) atTop (𝓝 0) := by
  have h := tendsto_log_div_id_atTop.mul tendsto_inv_atTop_zero
  rw [mul_zero] at h
  refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only
  field_simp [hx.ne']

private lemma tendsto_mul_log_atTop {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l atTop) : Tendsto (fun x ↦ f x * Real.log (f x)) l atTop := by
  refine tendsto_atTop_mono' l ?_ hf
  filter_upwards [hf.eventually_ge_atTop (Real.exp 1)] with x hx
  have h1 : 1 ≤ Real.log (f x) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hx
  exact le_mul_of_one_le_right ((Real.exp_pos 1).le.trans hx) h1

/-! ### 1. Standard Normal $\mathcal{N}(0, 1)$ -/

/-- The identity random variable is integrable under the standard normal law
$\mathcal{N}(0, 1)$. -/
theorem integrable_id_gaussianReal_zero_one :
    Integrable id (ProbabilityTheory.gaussianReal 0 1) :=
  (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl

/-- Exact tail quantile formula for the standard normal law $\mathcal{N}(0, 1)$ on $(0, 1)$:
`tailQuantile (gaussianReal 0 1) p = √2 * erfInv (1 - 2 * p)`. -/
theorem tailQuantile_gaussianReal_zero_one {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    tailQuantile (ProbabilityTheory.gaussianReal 0 1) p =
      Real.sqrt 2 * Real.erfInv (1 - 2 * p) := by
  have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  rw [tailQuantile_eq_quantile_one_sub_of_noAtoms _ hp.1 hp.2,
    TauCeti.Probability.quantile_gaussianReal_zero_one ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩]
  congr 2
  ring

/-- The standard normal tail quantile diverges to $+\infty$ as $p \to 0^+$. -/
theorem tendsto_tailQuantile_gaussianReal_zero_one :
    Filter.Tendsto (tailQuantile (ProbabilityTheory.gaussianReal 0 1))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have harg : Tendsto (fun p : ℝ ↦ 1 - 2 * p) (𝓝[>] (0 : ℝ)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun p : ℝ ↦ 1 - 2 * p) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
      exact mem_Iio.mpr (by linarith)
  have herf := Real.tendsto_erfInv_nhdsLT_one.comp harg
  have hmul := herf.const_mul_atTop (Real.sqrt_pos.mpr two_pos)
  refine hmul.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
  exact (tailQuantile_gaussianReal_zero_one hp).symm

/-- Asymptotic equivalence of the standard normal tail quantile as $p \to 0^+$:
`tailQuantile (gaussianReal 0 1) p ~ √(2 * log p⁻¹)`. -/
theorem isEquivalent_tailQuantile_gaussianReal_zero_one :
    tailQuantile (ProbabilityTheory.gaussianReal 0 1) ~[nhdsWithin 0 (Set.Ioi 0)]
      fun p ↦ Real.sqrt (2 * Real.log p⁻¹) := by
  have hsqrt_ne : ∀ᶠ p in 𝓝[>] (0 : ℝ), Real.sqrt (2 * Real.log p⁻¹) ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
    have hlog : 0 < Real.log p⁻¹ := Real.log_pos ((one_lt_inv₀ hp.1).mpr hp.2)
    exact (Real.sqrt_pos.mpr (mul_pos two_pos hlog)).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hsqrt_ne]
  let g := tailQuantile (ProbabilityTheory.gaussianReal 0 1)
  have hg_top := tendsto_tailQuantile_gaussianReal_zero_one
  have h_q : ∀ᶠ p in 𝓝[>] (0 : ℝ),
      p ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ 2 ≤ g p ∧ ProbabilityTheory.gaussianQ (g p) = p := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      hg_top.eventually_ge_atTop (2 : ℝ)] with p hp hgp
    refine ⟨hp, hgp, ?_⟩
    have hp01 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, hp.2.trans (by norm_num)⟩
    have h12p : 1 - 2 * p ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have hg_eq : g p = Real.sqrt 2 * Real.erfInv (1 - 2 * p) :=
      tailQuantile_gaussianReal_zero_one hp01
    rw [ProbabilityTheory.gaussianQ_eq_erfc_div_two, hg_eq,
      mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr two_pos),
      TauCeti.Real.erfc_def, Real.erf_erfInv h12p]
    ring
  let C1 : ℝ := Real.log (Real.sqrt (2 * Real.pi))
  let C2 : ℝ := Real.log (3 / 2 * Real.sqrt (2 * Real.pi))
  have hlog_bounds : ∀ᶠ p in 𝓝[>] (0 : ℝ),
      1 + 2 * (Real.log (g p) / (g p) ^ 2) + 2 * C1 / (g p) ^ 2 ≤
          2 * Real.log p⁻¹ / (g p) ^ 2 ∧
        2 * Real.log p⁻¹ / (g p) ^ 2 ≤
          1 + 2 * (Real.log (g p) / (g p) ^ 2) + 2 * C2 / (g p) ^ 2 := by
    filter_upwards [h_q] with p ⟨hp, hx2, hqp⟩
    set x := g p
    have hx0 : 0 < x := by linarith
    have hx_ne : x ≠ 0 := hx0.ne'
    have hs2p_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hpdf : ProbabilityTheory.gaussianPDFReal 0 1 x =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
      rw [ProbabilityTheory.gaussianPDFReal]
      simp only [sub_zero, NNReal.coe_one, mul_one, neg_div]
    have hup : p ≤ x⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) := by
      have hm := (ProbabilityTheory.mul_gaussianQ_lt_gaussianPDFReal x).le
      rw [hqp, hpdf] at hm
      calc
        p = x⁻¹ * (x * p) := (inv_mul_cancel_left₀ hx_ne p).symm
        _ ≤ x⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hx0.le)
    have hsqrt_le : Real.sqrt (x ^ 2 + 4) ≤ 2 * x := by
      have hsq : x ^ 2 + 4 ≤ (x + 2) ^ 2 := by nlinarith
      calc
        Real.sqrt (x ^ 2 + 4) ≤ Real.sqrt ((x + 2) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = x + 2 := Real.sqrt_sq (by linarith)
        _ ≤ 2 * x := by linarith
    have hden_pos : 0 < Real.sqrt (x ^ 2 + 4) + x := by positivity
    have hlow : (2 / 3 * x⁻¹) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) ≤ p := by
      have hb := (ProbabilityTheory.two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ x).le
      rw [hqp, hpdf] at hb
      have hrat : (2 / 3 * x⁻¹) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) ≤
          2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) /
            (Real.sqrt (x ^ 2 + 4) + x) := by
        rw [show (2 / 3 * x⁻¹) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) =
            2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) / (3 * x) by
          field_simp [hx_ne]]
        exact div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
      exact hrat.trans hb
    have hlog_up : Real.log p ≤ -Real.log x - C1 - x ^ 2 / 2 := by
      have hrhs_pos : 0 < x⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) := by
        positivity
      have hl := Real.log_le_log hp.1 hup
      rw [Real.log_mul (inv_ne_zero hx_ne) (by positivity),
        Real.log_mul (inv_ne_zero hs2p_pos.ne') (Real.exp_ne_zero _),
        Real.log_inv, Real.log_inv, Real.log_exp] at hl
      dsimp only [C1]
      linarith
    have hlog_low : -Real.log x - C2 - x ^ 2 / 2 ≤ Real.log p := by
      have hlhs_pos :
          0 < (2 / 3 * x⁻¹) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) := by
        positivity
      have hl := Real.log_le_log hlhs_pos hlow
      have hconst_prod :
          2 / 3 * x⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) =
            (x * (3 / 2 * Real.sqrt (2 * Real.pi)))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
        field_simp [hx_ne, hs2p_pos.ne']
      rw [hconst_prod, Real.log_mul (by positivity) (Real.exp_ne_zero _),
        Real.log_inv, Real.log_mul hx_ne (by positivity), Real.log_exp] at hl
      dsimp only [C2]
      linarith
    have hlog_inv : Real.log p⁻¹ = -Real.log p := Real.log_inv p
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
    have hle1 : x ^ 2 + 2 * Real.log x + 2 * C1 ≤ 2 * Real.log p⁻¹ := by linarith
    have hle2 : 2 * Real.log p⁻¹ ≤ x ^ 2 + 2 * Real.log x + 2 * C2 := by linarith
    have hd1 := div_le_div_of_nonneg_right hle1 hx2_pos.le
    have hd2 := div_le_div_of_nonneg_right hle2 hx2_pos.le
    have hrew1 : (x ^ 2 + 2 * Real.log x + 2 * C1) / x ^ 2 =
        1 + 2 * (Real.log x / x ^ 2) + 2 * C1 / x ^ 2 := by
      field_simp [hx_ne]
    have hrew2 : (x ^ 2 + 2 * Real.log x + 2 * C2) / x ^ 2 =
        1 + 2 * (Real.log x / x ^ 2) + 2 * C2 / x ^ 2 := by
      field_simp [hx_ne]
    exact ⟨hrew1 ▸ hd1, hrew2 ▸ hd2⟩
  have hx2_top : Tendsto (fun p : ℝ ↦ (g p) ^ 2) (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hg_top
  have hlog_x2 : Tendsto (fun p : ℝ ↦ Real.log (g p) / (g p) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_log_div_sq_atTop.comp hg_top
  have hC1 : Tendsto (fun p : ℝ ↦ 2 * C1 / (g p) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hx2_top
  have hC2 : Tendsto (fun p : ℝ ↦ 2 * C2 / (g p) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hx2_top
  have hlo : Tendsto (fun p : ℝ ↦ 1 + 2 * (Real.log (g p) / (g p) ^ 2) + 2 * C1 / (g p) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (tendsto_const_nhds.add (hlog_x2.const_mul 2)).add hC1
  have hhi : Tendsto (fun p : ℝ ↦ 1 + 2 * (Real.log (g p) / (g p) ^ 2) + 2 * C2 / (g p) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (tendsto_const_nhds.add (hlog_x2.const_mul 2)).add hC2
  have hsq_lim : Tendsto (fun p : ℝ ↦ 2 * Real.log p⁻¹ / (g p) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (hlog_bounds.mono fun _ h ↦ h.1) (hlog_bounds.mono fun _ h ↦ h.2)
  have hsqrt_lim :
      Tendsto (fun p : ℝ ↦ Real.sqrt (2 * Real.log p⁻¹ / (g p) ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp hsq_lim
    rw [Real.sqrt_one] at h
    exact h
  have hratio_inv :
      Tendsto (fun p : ℝ ↦ Real.sqrt (2 * Real.log p⁻¹) / g p) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine hsqrt_lim.congr' ?_
    filter_upwards [h_q] with p ⟨hp, hxg, _⟩
    have hx_pos : 0 < g p := by linarith
    have hlog_nn : 0 ≤ 2 * Real.log p⁻¹ :=
      mul_nonneg zero_le_two (Real.log_nonneg ((one_le_inv₀ hp.1).mpr (by linarith [hp.2])))
    rw [Real.sqrt_div hlog_nn, Real.sqrt_sq hx_pos.le]
  have hratio := hratio_inv.inv₀ one_ne_zero
  rw [inv_one] at hratio
  refine hratio.congr' ?_
  filter_upwards with p
  dsimp only [Pi.div_apply, g]
  rw [inv_div]

/-- The standard normal tail quantile is slowly varying at $0^+$. -/
theorem isSlowlyVaryingAtZero_tailQuantile_gaussianReal_zero_one :
    Asymptotics.IsSlowlyVaryingAtZero (tailQuantile (ProbabilityTheory.gaussianReal 0 1)) :=
  isSlowlyVaryingAtZero_sqrt_two_log_inv.of_isEquivalent
    isEquivalent_tailQuantile_gaussianReal_zero_one

/-! ### 2. Unit-Rate Exponential $\mathrm{Exp}(1)$ -/

/-- The identity random variable is integrable under the unit-rate exponential law
$\mathrm{Exp}(1)$. -/
theorem integrable_id_expMeasure_one :
    Integrable id (ProbabilityTheory.expMeasure 1) := by
  let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  exact (TauCeti.Probability.memLp_id_expMeasure one_pos).integrable one_le_two

/-- Exact tail quantile formula for the unit-rate exponential law $\mathrm{Exp}(1)$ on $(0, 1)$:
`tailQuantile (expMeasure 1) p = -log p`. -/
theorem tailQuantile_expMeasure_one {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    tailQuantile (ProbabilityTheory.expMeasure 1) p = -Real.log p := by
  let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  rw [tailQuantile_eq_quantile_one_sub _ hp.1 hp.2,
    TauCeti.Probability.quantile_expMeasure one_pos ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩,
    sub_sub_cancel, div_one]

/-- The unit-rate exponential tail quantile diverges to $+\infty$ as $p \to 0^+$. -/
theorem tendsto_tailQuantile_expMeasure_one :
    Filter.Tendsto (tailQuantile (ProbabilityTheory.expMeasure 1))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  refine tendsto_neg_log_nhdsGT_zero.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
  exact (tailQuantile_expMeasure_one hp).symm

/-- The unit-rate exponential tail quantile is slowly varying at $0^+$. -/
theorem isSlowlyVaryingAtZero_tailQuantile_expMeasure_one :
    Asymptotics.IsSlowlyVaryingAtZero (tailQuantile (ProbabilityTheory.expMeasure 1)) := by
  refine isSlowlyVaryingAtZero_neg_log.congr ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
  exact (tailQuantile_expMeasure_one hp).symm

/-! ### 3. Standard Gumbel $\mathrm{Gumbel}(0, 1)$ -/

/-- The identity random variable is integrable under the standard Gumbel law
$\mathrm{Gumbel}(0, 1)$. -/
theorem integrable_id_gumbelMeasure_zero_one :
    Integrable id (TauCeti.Probability.gumbelMeasure 0 1) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure zero_lt_one 0
  exact (TauCeti.Probability.memLp_id_gumbelMeasure 0 1 1).integrable le_rfl

/-- Exact tail quantile formula for the standard Gumbel law $\mathrm{Gumbel}(0, 1)$ on $(0, 1)$:
`tailQuantile (gumbelMeasure 0 1) p = -log (-log (1 - p))`. -/
theorem tailQuantile_gumbelMeasure_zero_one {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    tailQuantile (TauCeti.Probability.gumbelMeasure 0 1) p = -Real.log (-Real.log (1 - p)) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure zero_lt_one 0
  rw [tailQuantile_eq_quantile_one_sub _ hp.1 hp.2,
    TauCeti.Probability.quantile_gumbelMeasure zero_lt_one 0
      ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩, zero_sub, one_mul]

/-- Asymptotic equivalence of the standard Gumbel tail quantile as $p \to 0^+$:
`tailQuantile (gumbelMeasure 0 1) p ~ -log p`. -/
theorem isEquivalent_tailQuantile_gumbelMeasure_zero_one :
    tailQuantile (TauCeti.Probability.gumbelMeasure 0 1) ~[nhdsWithin 0 (Set.Ioi 0)]
      fun p ↦ -Real.log p := by
  have hlog_ne : ∀ᶠ p in 𝓝[>] (0 : ℝ), -Real.log p ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
    exact (neg_pos.mpr (Real.log_neg hp.1 hp.2)).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hlog_ne]
  have hd : HasDerivAt (fun p : ℝ ↦ -Real.log (1 - p)) 1 0 := by
    have h1 : HasDerivAt (fun p : ℝ ↦ 1 - p) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
    have h2 := (h1.log (by norm_num)).neg
    change HasDerivAt (fun p : ℝ ↦ -Real.log (1 - p)) (-(-1 / (1 - 0))) 0 at h2
    convert h2 using 1
    norm_num
  have hslope : Tendsto (fun p : ℝ ↦ (-Real.log (1 - p)) / p) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ (mem_Ioi.mp hx).ne')
    refine hs.congr fun p ↦ ?_
    simp [slope_def_field]
  have hlog_diff :
      Tendsto (fun p : ℝ ↦ Real.log (-Real.log (1 - p)) - Real.log p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 := (Real.continuousAt_log one_ne_zero).tendsto.comp hslope
    rw [Function.comp_def, Real.log_one] at h0
    refine h0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
    have hpos : 0 < -Real.log (1 - p) :=
      neg_pos.mpr (Real.log_neg (sub_pos.mpr hp.2) (sub_lt_self 1 hp.1))
    exact Real.log_div hpos.ne' hp.1.ne'
  have hq : Tendsto (fun p : ℝ ↦ (-Real.log (-Real.log (1 - p)) - (-Real.log p)) / (-Real.log p))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hneg_diff :
        Tendsto (fun p : ℝ ↦ -Real.log (-Real.log (1 - p)) - (-Real.log p))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 := hlog_diff.neg
      rw [neg_zero] at h0
      exact h0.congr fun p ↦ by ring
    exact hneg_diff.div_atTop tendsto_neg_log_nhdsGT_zero
  have hlim := hq.add_const (1 : ℝ)
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
  have hlog_p_ne : Real.log p ≠ 0 := (Real.log_neg hp.1 hp.2).ne
  have hne : -Real.log p ≠ 0 := neg_ne_zero.mpr hlog_p_ne
  dsimp only [Pi.div_apply]
  rw [tailQuantile_gumbelMeasure_zero_one hp]
  field_simp [hne, hlog_p_ne]
  ring

/-- The standard Gumbel tail quantile diverges to $+\infty$ as $p \to 0^+$. -/
theorem tendsto_tailQuantile_gumbelMeasure_zero_one :
    Filter.Tendsto (tailQuantile (TauCeti.Probability.gumbelMeasure 0 1))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
  isEquivalent_tailQuantile_gumbelMeasure_zero_one.symm.tendsto_atTop tendsto_neg_log_nhdsGT_zero

/-- The standard Gumbel tail quantile is slowly varying at $0^+$. -/
theorem isSlowlyVaryingAtZero_tailQuantile_gumbelMeasure_zero_one :
    Asymptotics.IsSlowlyVaryingAtZero (tailQuantile (TauCeti.Probability.gumbelMeasure 0 1)) :=
  isSlowlyVaryingAtZero_neg_log.of_isEquivalent isEquivalent_tailQuantile_gumbelMeasure_zero_one

/-! ### 4. Standard Laplace $\mathrm{Laplace}(0, 1)$ -/

/-- The identity random variable is integrable under the standard Laplace law
$\mathrm{Laplace}(0, 1)$. -/
theorem integrable_id_laplaceMeasure_zero_one :
    Integrable id (TauCeti.Probability.laplaceMeasure 0 1) :=
  TauCeti.Probability.integrable_id_laplaceMeasure 0

/-- Exact upper-tail quantile formula for the standard Laplace law $\mathrm{Laplace}(0, 1)$ on
$(0, 1 / 2)$: `tailQuantile (laplaceMeasure 0 1) p = -log (2 * p)`. -/
theorem tailQuantile_laplaceMeasure_zero_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    tailQuantile (TauCeti.Probability.laplaceMeasure 0 1) p = -Real.log (2 * p) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have hp_lt1 : p < 1 := hp1.trans (by norm_num)
  rw [tailQuantile_eq_quantile_one_sub _ hp0 hp_lt1,
    TauCeti.Probability.quantile_laplaceMeasure zero_lt_one ⟨sub_pos.mpr hp_lt1, sub_lt_self 1 hp0⟩,
    ite_eq_right (by linarith)]
  ring_nf

/-- Asymptotic equivalence of the standard Laplace tail quantile as $p \to 0^+$:
`tailQuantile (laplaceMeasure 0 1) p ~ -log p`. -/
theorem isEquivalent_tailQuantile_laplaceMeasure_zero_one :
    tailQuantile (TauCeti.Probability.laplaceMeasure 0 1) ~[nhdsWithin 0 (Set.Ioi 0)]
      fun p ↦ -Real.log p := by
  have hlog_ne : ∀ᶠ p in 𝓝[>] (0 : ℝ), -Real.log p ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
    exact (neg_pos.mpr (Real.log_neg hp.1 hp.2)).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hlog_ne]
  have hlim : Tendsto (fun p : ℝ ↦ 1 - Real.log 2 / (-Real.log p)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop tendsto_neg_log_nhdsGT_zero)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
  have hlog_p_ne : Real.log p ≠ 0 := (Real.log_neg hp.1 (hp.2.trans (by norm_num))).ne
  have hne : -Real.log p ≠ 0 := neg_ne_zero.mpr hlog_p_ne
  dsimp only [Pi.div_apply]
  rw [tailQuantile_laplaceMeasure_zero_one hp.1 hp.2, Real.log_mul two_ne_zero hp.1.ne']
  field_simp [hne, hlog_p_ne]
  ring

/-- The standard Laplace tail quantile diverges to $+\infty$ as $p \to 0^+$. -/
theorem tendsto_tailQuantile_laplaceMeasure_zero_one :
    Filter.Tendsto (tailQuantile (TauCeti.Probability.laplaceMeasure 0 1))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
  isEquivalent_tailQuantile_laplaceMeasure_zero_one.symm.tendsto_atTop tendsto_neg_log_nhdsGT_zero

/-- The standard Laplace tail quantile is slowly varying at $0^+$. -/
theorem isSlowlyVaryingAtZero_tailQuantile_laplaceMeasure_zero_one :
    Asymptotics.IsSlowlyVaryingAtZero (tailQuantile (TauCeti.Probability.laplaceMeasure 0 1)) :=
  isSlowlyVaryingAtZero_neg_log.of_isEquivalent isEquivalent_tailQuantile_laplaceMeasure_zero_one

/-! ### 5. Poisson $\mathrm{Poisson}(\lambda)$ -/

/-- The identity random variable is integrable under every real-cast Poisson law
`Po(ℝ, lam)`. -/
theorem integrable_id_map_cast_poissonMeasure (lam : NNReal) :
    Integrable id Po(ℝ, lam) :=
  (TauCeti.Probability.memLp_id_map_cast_poissonMeasure lam 1).integrable le_rfl

private lemma map_cast_poissonMeasure_real_Ici (lam : NNReal) (r : ℝ) :
    Po(ℝ, lam).real (Set.Ici r) = Po(lam).real {j : ℕ | r ≤ (j : ℝ)} := by
  rw [map_measureReal_apply .of_discrete measurableSet_Ici]
  rfl

private lemma map_cast_poissonMeasure_real_Ici_nat (lam : NNReal) (k : ℕ) :
    Po(ℝ, lam).real (Set.Ici (k : ℝ)) = Po(lam).real {j : ℕ | k ≤ j} := by
  rw [map_cast_poissonMeasure_real_Ici]
  congr 1
  ext j
  simp [Nat.cast_le]

private lemma map_cast_poissonMeasure_real_Ioi (lam : NNReal) (r : ℝ) :
    Po(ℝ, lam).real (Set.Ioi r) = Po(lam).real {j : ℕ | r < (j : ℝ)} := by
  rw [map_measureReal_apply .of_discrete measurableSet_Ioi]
  rfl

/-- For every positive rate $\lambda > 0$, the Poisson tail quantile diverges to $+\infty$ as
$p \to 0^+$. -/
theorem tendsto_tailQuantile_poissonMeasure {lam : NNReal} (hlam : 0 < lam) :
    Filter.Tendsto (tailQuantile Po(ℝ, lam)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  refine tendsto_atTop.mpr fun M ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_ge M
  have htail_pos : 0 < Po(ℝ, lam).real (Set.Ici (N : ℝ)) := by
    rw [map_cast_poissonMeasure_real_Ici_nat]
    refine (ProbabilityTheory.poissonMeasure_real_singleton_pos N hlam).trans_le
      (measureReal_mono ?_)
    intro j hj
    simp only [mem_singleton_iff] at hj
    simp [hj]
  filter_upwards [Ioo_mem_nhdsGT htail_pos] with p hp
  exact hN.trans (le_tailQuantile_of_lt_measureReal_Ici Po(ℝ, lam) hp.1 hp.2)

private lemma poissonMeasure_real_ge_le_singleton (lam : NNReal) (k : ℕ) :
    Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k ! : ℝ) ≤ Po(lam).real {j : ℕ | k ≤ j} := by
  rw [← ProbabilityTheory.poissonMeasure_real_singleton]
  exact measureReal_mono fun j hj ↦ by
    simp only [mem_singleton_iff] at hj
    simp [hj]

private lemma poissonMeasure_real_ge_eq_tsum (lam : NNReal) (k : ℕ) :
    Po(lam).real {j : ℕ | k ≤ j} =
      ∑' m : ℕ, Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ (k + m) / ((k + m)! : ℝ) := by
  have hsum := ProbabilityTheory.hasSum_one_poissonMeasure lam
  have hshift := (hasSum_nat_add_iff' k).mpr hsum
  have hcompl : {j : ℕ | k ≤ j} = (↑(Finset.range k) : Set ℕ)ᶜ := by
    ext j
    simp [mem_ofPred_eq]
  have hrange : Po(lam).real (↑(Finset.range k) : Set ℕ) =
      ∑ j ∈ Finset.range k, Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ j / (j ! : ℝ) := by
    rw [← sum_measureReal_singleton]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact ProbabilityTheory.poissonMeasure_real_singleton lam j
  rw [hcompl, probReal_compl_eq_one_sub .of_discrete, hrange]
  simpa only [add_comm] using hshift.tsum_eq.symm

private lemma poissonMeasure_real_ge_le_two_mul {lam : NNReal} {k : ℕ}
    (hk : 2 * (lam : ℝ) ≤ (k : ℝ) + 1) :
    Po(lam).real {j : ℕ | k ≤ j} ≤
      2 * (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k ! : ℝ)) := by
  rw [poissonMeasure_real_ge_eq_tsum]
  let c : ℝ := Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k ! : ℝ)
  have hterm : ∀ m : ℕ,
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ (k + m) / ((k + m)! : ℝ) ≤ c * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
      simp [c]
    | succ m ih =>
      have hratio : (lam : ℝ) / ((k + m : ℕ) + 1 : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]
        push_cast
        linarith
      have hfac : ((k + (m + 1))! : ℝ) = ((k + m)! : ℝ) * ((k + m : ℕ) + 1 : ℝ) := by
        rw [← add_assoc, Nat.factorial_succ]
        push_cast
        ring
      have hstep :
          Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ (k + (m + 1)) / ((k + (m + 1))! : ℝ) =
            (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ (k + m) / ((k + m)! : ℝ)) *
              ((lam : ℝ) / ((k + m : ℕ) + 1 : ℝ)) := by
        have hk1_ne : ((k + m : ℕ) + 1 : ℝ) ≠ 0 := by positivity
        have hfac_ne : ((k + m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hfac, ← add_assoc, pow_succ]
        field_simp [hk1_ne, hfac_ne]
      rw [hstep, pow_succ]
      calc
        (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ (k + m) / ((k + m)! : ℝ)) *
            ((lam : ℝ) / ((k + m : ℕ) + 1 : ℝ))
            ≤ (c * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) := by
          gcongr
        _ = c * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ)) := by ring
  have hsum_lhs : Summable (fun m : ℕ ↦
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ (k + m) / ((k + m)! : ℝ)) :=
    ((hasSum_nat_add_iff' k).mpr
      (ProbabilityTheory.hasSum_one_poissonMeasure lam)).summable.congr fun m ↦ by
      rw [add_comm]
  have hgeom : HasSum (fun m : ℕ ↦ c * (1 / 2 : ℝ) ^ m) (c * 2) := by
    convert (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left c
      using 1
    ring
  refine (hsum_lhs.tsum_le_tsum hterm hgeom.summable).trans_eq ?_
  rw [hgeom.tsum_eq, mul_comm]

private lemma nat_factorial_le_pow (k : ℕ) : (k ! : ℝ) ≤ (k : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have hpow : (k : ℝ) ^ k ≤ ((k + 1 : ℕ) : ℝ) ^ k := by
      gcongr
      omega
    exact mul_le_mul_of_nonneg_left (ih.trans hpow) (Nat.cast_nonneg (k + 1))

private lemma div_exp_one_pow_le_factorial (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k ! : ℝ) := by
  have hk_bound : (k : ℝ) ^ k / (k ! : ℝ) ≤ Real.exp (k : ℝ) :=
    (Finset.single_le_sum (f := fun j ↦ (k : ℝ) ^ j / (j ! : ℝ)) (fun _ _ ↦ by positivity)
      (Finset.self_mem_range_succ k)).trans (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1))
  have hexp_k : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  have hfac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) k)]
  calc
    (k : ℝ) ^ k = ((k : ℝ) ^ k / (k ! : ℝ)) * (k ! : ℝ) := (div_mul_cancel₀ _ hfac_pos.ne').symm
    _ ≤ Real.exp (k : ℝ) * (k ! : ℝ) := mul_le_mul_of_nonneg_right hk_bound hfac_pos.le
    _ = (k ! : ℝ) * (Real.exp 1) ^ k := by rw [hexp_k, mul_comm]

private lemma tendsto_neg_log_poissonMeasure_tail_div {lam : NNReal} (hlam : 0 < lam) :
    Tendsto (fun k : ℕ ↦ -Real.log (Po(lam).real {j : ℕ | k ≤ j}) / ((k : ℝ) * Real.log k))
      atTop (𝓝 1) := by
  have hk_log : Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.log k) atTop atTop :=
    tendsto_mul_log_atTop tendsto_natCast_atTop_atTop
  have hlogk : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlam_pos : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
  have hbounds : ∀ᶠ k : ℕ in atTop,
      1 - (Real.log lam + 1) / Real.log k + ((lam : ℝ) - Real.log 2) / ((k : ℝ) * Real.log k) ≤
          -Real.log (Po(lam).real {j : ℕ | k ≤ j}) / ((k : ℝ) * Real.log k) ∧
        -Real.log (Po(lam).real {j : ℕ | k ≤ j}) / ((k : ℝ) * Real.log k) ≤
          1 - Real.log lam / Real.log k + (lam : ℝ) / ((k : ℝ) * Real.log k) := by
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (⌈2 * (lam : ℝ)⌉₊)] with k hk2 hklam
    have hk_pos : (0 : ℝ) < k := by positivity
    have hlogk_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hden_pos : 0 < (k : ℝ) * Real.log k := mul_pos hk_pos hlogk_pos
    have hlam_k : 2 * (lam : ℝ) ≤ (k : ℝ) + 1 :=
      (Nat.le_ceil _).trans (by exact_mod_cast hklam.trans (Nat.le_succ k))
    have ht_pos : 0 < Po(lam).real {j : ℕ | k ≤ j} :=
      (ProbabilityTheory.poissonMeasure_real_singleton_pos k hlam).trans_le
        (by rw [ProbabilityTheory.poissonMeasure_real_singleton]
            exact poissonMeasure_real_ge_le_singleton lam k)
    have hlow_num :
        Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k : ℝ) ^ k ≤ Po(lam).real {j : ℕ | k ≤ j} := by
      refine le_trans ?_ (poissonMeasure_real_ge_le_singleton lam k)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (nat_factorial_le_pow k)
    have hup_num : Po(lam).real {j : ℕ | k ≤ j} ≤
        2 * (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / ((k : ℝ) / Real.exp 1) ^ k) := by
      refine (poissonMeasure_real_ge_le_two_mul hlam_k).trans ?_
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (div_exp_one_pow_le_factorial k))
        zero_le_two
    have hlog_low :
        -Real.log (Po(lam).real {j : ℕ | k ≤ j}) ≤
          (k : ℝ) * Real.log k - (k : ℝ) * Real.log lam + (lam : ℝ) := by
      have hpos : 0 < Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k : ℝ) ^ k := by positivity
      have hl := Real.log_le_log hpos hlow_num
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ hlam_pos.ne'),
        Real.log_exp, Real.log_pow, Real.log_pow] at hl
      linarith
    have hlog_up :
        (k : ℝ) * Real.log k - (k : ℝ) * (Real.log lam + 1) + ((lam : ℝ) - Real.log 2) ≤
          -Real.log (Po(lam).real {j : ℕ | k ≤ j}) := by
      have hl := Real.log_le_log ht_pos hup_num
      rw [Real.log_mul two_ne_zero (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ hlam_pos.ne'),
        Real.log_exp, Real.log_pow, Real.log_pow,
        Real.log_div hk_pos.ne' (Real.exp_ne_zero 1), Real.log_exp] at hl
      linarith
    have hd_low := div_le_div_of_nonneg_right hlog_up hden_pos.le
    have hd_up := div_le_div_of_nonneg_right hlog_low hden_pos.le
    have hrew_low :
        ((k : ℝ) * Real.log k - (k : ℝ) * (Real.log lam + 1) + ((lam : ℝ) - Real.log 2)) /
            ((k : ℝ) * Real.log k) =
          1 - (Real.log lam + 1) / Real.log k +
            ((lam : ℝ) - Real.log 2) / ((k : ℝ) * Real.log k) := by
      field_simp [hk_pos.ne', hlogk_pos.ne']
    have hrew_up :
        ((k : ℝ) * Real.log k - (k : ℝ) * Real.log lam + (lam : ℝ)) / ((k : ℝ) * Real.log k) =
          1 - Real.log lam / Real.log k + (lam : ℝ) / ((k : ℝ) * Real.log k) := by
      field_simp [hk_pos.ne', hlogk_pos.ne']
    exact ⟨hrew_low ▸ hd_low, hrew_up ▸ hd_up⟩
  have hlo : Tendsto (fun k : ℕ ↦
      1 - (Real.log lam + 1) / Real.log k + ((lam : ℝ) - Real.log 2) / ((k : ℝ) * Real.log k))
      atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop hlogk)).add (tendsto_const_nhds.div_atTop hk_log)
  have hhi : Tendsto (fun k : ℕ ↦
      1 - Real.log lam / Real.log k + (lam : ℝ) / ((k : ℝ) * Real.log k)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop hlogk)).add (tendsto_const_nhds.div_atTop hk_log)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

private lemma tendsto_nat_mul_log_succ_div :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * Real.log (k + 1 : ℕ) / ((k : ℝ) * Real.log k))
      atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) :=
    ((TauCeti.tendsto_add_div_add_atTop (1 : ℝ) 0).comp tendsto_natCast_atTop_atTop).congr
      fun k ↦ by dsimp only [Function.comp_apply]; push_cast; rw [add_zero]
  have h2 : Tendsto (fun k : ℕ ↦ Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ)) atTop (𝓝 1) := by
    have hdiff : Tendsto (fun k : ℕ ↦ (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) / Real.log k)
        atTop (𝓝 0) := by
      simpa using Real.tendsto_log_nat_add_one_sub_log.div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hadd := hdiff.const_add (1 : ℝ)
    rw [add_zero] at hadd
    refine hadd.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ ?_)
    have hlogk : Real.log k ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
    push_cast
    field_simp [hlogk]
    ring
  simpa [mul_div_mul_comm] using h1.mul h2

/-- Asymptotic equivalence of the Poisson tail quantile as $p \to 0^+$:
`tailQuantile Po(ℝ, lam) p ~ -log p / log (log p⁻¹)`. -/
theorem isEquivalent_tailQuantile_poissonMeasure {lam : NNReal} (hlam : 0 < lam) :
    tailQuantile Po(ℝ, lam) ~[nhdsWithin 0 (Set.Ioi 0)]
      fun p ↦ -Real.log p / Real.log (Real.log p⁻¹) := by
  have hden_ne : ∀ᶠ p in 𝓝[>] (0 : ℝ), -Real.log p / Real.log (Real.log p⁻¹) ≠ 0 := by
    have hlim_log : Tendsto (fun p : ℝ ↦ Real.log p⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hlim_log.eventually_gt_atTop 1] with p hp hlog1
    have h1 : 0 < -Real.log p := neg_pos.mpr (Real.log_neg hp.1 hp.2)
    have h2 : 0 < Real.log (Real.log p⁻¹) := Real.log_pos hlog1
    exact (div_pos h1 h2).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hden_ne]
  let g := tailQuantile Po(ℝ, lam)
  let K : ℝ → ℝ := fun p ↦ (⌊g p⌋₊ : ℝ)
  have hg_top : Tendsto g (𝓝[>] (0 : ℝ)) atTop := tendsto_tailQuantile_poissonMeasure hlam
  have hfloor_top : Tendsto (fun p ↦ ⌊g p⌋₊) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_nat_floor_atTop.comp hg_top
  have hK_top : Tendsto K (𝓝[>] (0 : ℝ)) atTop := tendsto_natCast_atTop_atTop.comp hfloor_top
  have hlogK_top : Tendsto (fun p ↦ Real.log (K p)) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp hK_top
  have hK_logK_top : Tendsto (fun p ↦ K p * Real.log (K p)) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_mul_log_atTop hK_top
  let a : ℕ → ℝ := fun k ↦ -Real.log (Po(lam).real {j : ℕ | k ≤ j}) / ((k : ℝ) * Real.log k)
  have ha_lim : Tendsto a atTop (𝓝 1) := tendsto_neg_log_poissonMeasure_tail_div hlam
  have htail_sandwich : ∀ᶠ p in 𝓝[>] (0 : ℝ),
      a ⌊g p⌋₊ ≤ Real.log p⁻¹ / (K p * Real.log (K p)) ∧
        Real.log p⁻¹ / (K p * Real.log (K p)) ≤
          a (⌊g p⌋₊ + 1) *
            ((((⌊g p⌋₊ + 1 : ℕ) : ℝ) * Real.log (⌊g p⌋₊ + 1 : ℕ)) / (K p * Real.log (K p))) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hfloor_top.eventually_ge_atTop 2,
      hg_top.eventually_ge_atTop 2] with p hp hk2 hgp2
    set k : ℕ := ⌊g p⌋₊
    have hg0 : 0 ≤ g p := by linarith
    have hk_le : (k : ℝ) ≤ g p := Nat.floor_le hg0
    have hlt_k1 : g p < (k + 1 : ℕ) := by simpa using Nat.lt_floor_add_one (g p)
    have hp_le_tail : p ≤ Po(lam).real {j : ℕ | k ≤ j} := by
      calc
        p ≤ Po(ℝ, lam).real (Set.Ici (g p)) := le_measureReal_Ici_tailQuantile Po(ℝ, lam) hp.1 hp.2
        _ = Po(lam).real {j : ℕ | g p ≤ (j : ℝ)} := map_cast_poissonMeasure_real_Ici lam (g p)
        _ ≤ Po(lam).real {j : ℕ | k ≤ j} := by
          refine measureReal_mono fun j hj ↦ ?_
          exact Nat.cast_le.mp (hk_le.trans hj)
    have htail1_le_p : Po(lam).real {j : ℕ | k + 1 ≤ j} ≤ p := by
      calc
        Po(lam).real {j : ℕ | k + 1 ≤ j} ≤ Po(lam).real {j : ℕ | g p < (j : ℝ)} := by
          refine measureReal_mono fun j hj ↦ ?_
          have hj_le : (k + 1 : ℕ) ≤ j := hj
          exact hlt_k1.trans_le (Nat.cast_le.mpr hj_le)
        _ = Po(ℝ, lam).real (Set.Ioi (g p)) := (map_cast_poissonMeasure_real_Ioi lam (g p)).symm
        _ ≤ p := measureReal_Ioi_tailQuantile_le Po(ℝ, lam) hp.1 hp.2
    have htail1_pos : 0 < Po(lam).real {j : ℕ | k + 1 ≤ j} :=
      (ProbabilityTheory.poissonMeasure_real_singleton_pos (k + 1) hlam).trans_le
        (by rw [ProbabilityTheory.poissonMeasure_real_singleton]
            exact poissonMeasure_real_ge_le_singleton lam (k + 1))
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hden_pos : 0 < (k : ℝ) * Real.log k := mul_pos hk_pos hlogk_pos
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
    have hden1_pos : 0 < ((k + 1 : ℕ) : ℝ) * Real.log (k + 1 : ℕ) :=
      mul_pos hk1_pos hlogk1_pos
    have hlog_left : -Real.log (Po(lam).real {j : ℕ | k ≤ j}) ≤ Real.log p⁻¹ := by
      rw [Real.log_inv]
      exact neg_le_neg (Real.log_le_log hp.1 hp_le_tail)
    have hlog_right : Real.log p⁻¹ ≤ -Real.log (Po(lam).real {j : ℕ | k + 1 ≤ j}) := by
      rw [Real.log_inv]
      exact neg_le_neg (Real.log_le_log htail1_pos htail1_le_p)
    refine ⟨div_le_div_of_nonneg_right hlog_left hden_pos.le, ?_⟩
    have hright_eq :
        -Real.log (Po(lam).real {j : ℕ | k + 1 ≤ j}) / ((k : ℝ) * Real.log k) =
          a (k + 1) * ((((k + 1 : ℕ) : ℝ) * Real.log (k + 1 : ℕ)) / ((k : ℝ) * Real.log k)) := by
      dsimp only [a]
      field_simp [hden1_pos.ne', hden_pos.ne']
    exact (div_le_div_of_nonneg_right hlog_right hden_pos.le).trans_eq hright_eq
  have ha_k : Tendsto (fun p ↦ a ⌊g p⌋₊) (𝓝[>] (0 : ℝ)) (𝓝 1) := ha_lim.comp hfloor_top
  have ha_k1 : Tendsto (fun p ↦ a (⌊g p⌋₊ + 1)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    ha_lim.comp (tendsto_add_atTop_nat 1 |>.comp hfloor_top)
  have hsucc_k : Tendsto
      (fun p ↦ (((⌊g p⌋₊ + 1 : ℕ) : ℝ) * Real.log (⌊g p⌋₊ + 1 : ℕ)) / (K p * Real.log (K p)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_nat_mul_log_succ_div.comp hfloor_top
  have hL_div :
      Tendsto (fun p : ℝ ↦ Real.log p⁻¹ / (K p * Real.log (K p))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha_k ?_
      (htail_sandwich.mono fun _ h ↦ h.1) (htail_sandwich.mono fun _ h ↦ h.2)
    simpa using ha_k1.mul hsucc_k
  have hL_top : Tendsto (fun p : ℝ ↦ Real.log p⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hlogL_div_logK :
      Tendsto (fun p : ℝ ↦ Real.log (Real.log p⁻¹) / Real.log (K p)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hlog_ratio :
        Tendsto (fun p : ℝ ↦ Real.log (Real.log p⁻¹ / (K p * Real.log (K p))))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 := (Real.continuousAt_log one_ne_zero).tendsto.comp hL_div
      rw [Real.log_one] at h0
      exact h0
    have hdiv_logK :
        Tendsto (fun p : ℝ ↦ Real.log (Real.log p⁻¹ / (K p * Real.log (K p))) / Real.log (K p))
          (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      hlog_ratio.div_atTop hlogK_top
    have hloglogK :
        Tendsto (fun p : ℝ ↦ Real.log (Real.log (K p)) / Real.log (K p)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_log_div_id_atTop.comp hlogK_top
    have hsum := (hdiv_logK.add hloglogK).const_add (1 : ℝ)
    rw [add_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hL_top.eventually_gt_atTop 1, hK_top.eventually_gt_atTop 1,
      hlogK_top.eventually_gt_atTop 0] with p hLp hKp hlogKp
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (zero_lt_one.trans hKp).ne' hlogKp.ne']
    field_simp [hlogKp.ne']
    ring
  have hg_div_K : Tendsto (fun p : ℝ ↦ g p / K p) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hhi : Tendsto (fun p : ℝ ↦ 1 + (K p)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp hK_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [hK_top.eventually_gt_atTop 0, hg_top.eventually_ge_atTop 0] with p hKp hg0
      exact (one_le_div hKp).mpr (Nat.floor_le hg0)
    · filter_upwards [hK_top.eventually_gt_atTop 0] with p hKp
      have hlt : g p < K p + 1 := Nat.lt_floor_add_one (g p)
      have hd := div_le_div_of_nonneg_right hlt.le hKp.le
      have hrew : (K p + 1) / K p = 1 + (K p)⁻¹ := by
        field_simp [hKp.ne']
      exact hd.trans_eq hrew
  have hprod := (hg_div_K.mul hlogL_div_logK).div hL_div one_ne_zero
  rw [one_mul, div_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hK_top.eventually_gt_atTop 1,
    hlogK_top.eventually_gt_atTop 0, hL_top.eventually_gt_atTop 1] with p hp hKp hlogKp hLp
  have hlog_inv : Real.log p⁻¹ = -Real.log p := Real.log_inv p
  have hlog_ne : -Real.log p ≠ 0 := (neg_pos.mpr (Real.log_neg hp.1 hp.2)).ne'
  have hloglog_ne : Real.log (Real.log p⁻¹) ≠ 0 := (Real.log_pos hLp).ne'
  dsimp only [Pi.div_apply, g]
  rw [hlog_inv]
  field_simp [(zero_lt_one.trans hKp).ne', hlogKp.ne', hlog_ne, hloglog_ne]

private lemma isSlowlyVarying_log_div_log_log :
    Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ Real.log x / Real.log (Real.log x)) := by
  have hloglog : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ Real.log (Real.log x)) := by
    refine ⟨?_, fun c hc ↦ ?_⟩
    · filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1] with x hx
      exact Real.log_pos hx
    · have hlog_logx : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
        Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
      have hratio_c : Tendsto (fun x : ℝ ↦ 1 + Real.log c / Real.log x) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
      have hlog_ratio :
          Tendsto (fun x : ℝ ↦ Real.log (1 + Real.log c / Real.log x)) atTop (𝓝 0) := by
        have h0 := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_c
        rw [Real.log_one] at h0
        exact h0
      have hlim := (hlog_ratio.div_atTop hlog_logx).const_add (1 : ℝ)
      rw [add_zero] at hlim
      refine hlim.congr' ?_
      have hcx_log : Tendsto (fun x : ℝ ↦ Real.log (c * x)) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hc)
      filter_upwards [eventually_gt_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually_gt_atTop 1,
        hcx_log.eventually_gt_atTop 0] with x hx hlogx hcx
      have hloglog_ne : Real.log (Real.log x) ≠ 0 := (Real.log_pos hlogx).ne'
      have hprod_pos : 0 < 1 + Real.log c / Real.log x := by
        have hmul : Real.log x * (1 + Real.log c / Real.log x) = Real.log (c * x) := by
          rw [Real.log_mul hc.ne' hx.ne']
          field_simp [hlogx.ne']
          ring
        exact pos_of_mul_pos_right (hmul.symm ▸ hcx) (by linarith)
      rw [Real.log_mul hc.ne' hx.ne',
        show Real.log c + Real.log x = Real.log x * (1 + Real.log c / Real.log x) by
          field_simp [hlogx.ne']; ring,
        Real.log_mul (by linarith) hprod_pos.ne']
      field_simp [hloglog_ne]
  exact Asymptotics.isSlowlyVarying_log.div hloglog

/-- For every positive rate $\lambda > 0$, the Poisson tail quantile is slowly varying at $0^+$. -/
theorem isSlowlyVaryingAtZero_tailQuantile_poissonMeasure {lam : NNReal} (hlam : 0 < lam) :
    Asymptotics.IsSlowlyVaryingAtZero (tailQuantile Po(ℝ, lam)) := by
  have hsv : Asymptotics.IsSlowlyVaryingAtZero
      (fun p : ℝ ↦ -Real.log p / Real.log (Real.log p⁻¹)) := by
    refine (Asymptotics.isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp
      isSlowlyVarying_log_div_log_log).congr ?_
    exact Eventually.of_forall fun p ↦ by dsimp only; rw [Real.log_inv]
  exact hsv.of_isEquivalent (isEquivalent_tailQuantile_poissonMeasure hlam)

end Papers.arxiv_2201_11390
