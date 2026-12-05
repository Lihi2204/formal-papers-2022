module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Guanghua Yang, Kam
   Weng Tam, Ming-Hua Xia, "A General Analytical Approach for Outage Analysis of HARQ-IR over
   Correlated Fading Channels", arXiv:2209.12975 (v1), https://arxiv.org/abs/2209.12975.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12975.ExactOutage
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Asymptotic Outage Analysis for HARQ-IR over Correlated Rayleigh Fading Channels

This module formalizes Section IV of the source paper: the high-SNR asymptotic expansion of the
shifted-Gamma product cumulative distribution functions `F_{A_l}(x)`, the asymptotic dominance of
the `l = 0` mixture component, the closed-form evaluation of the rate factor `𝒢_K(x)`, and the
decoupled asymptotic outage probability `p_{out_asy, K}` of HARQ-IR over time-correlated Rayleigh
fading channels.

Under linear transmit power scaling `(P_1, …, P_K) = γ θ` as `γ → ∞`, each conditional scale
parameter scales as `Ω_k = γ ζ_k` with `ζ_k = θ_k σ_k² (1 - ρ^{2(k + δ)})`. Bounding the exponential
factor in the product Gamma density on the compact sublevel set `{r > 0 | ∏ k, (1 + r_k) ≤ x}`
yields explicit non-asymptotic upper and lower bounds for `F_{A_l}(x)` of order
`γ^{-(K + ∑ k, l_k)}`. For `l = 0`, iterated Fubini reduction evaluates the positive-orthant
sublevel volume to the closed-form rate polynomial `𝒢_K(x)`. Summing the uniform tail bound over
all `l ≠ 0` against the negative-multinomial weights `W_l` establishes that the `l = 0` component
dominates the mixture CDF `F_G(x)` and proves the decoupled asymptotic outage formula
`p_{out_asy, K} = 𝒢_K(2 ^ R) * (ℓ(ρ, K))⁻¹ * (P_Π * ∏ k, σ_k²)⁻¹`.

## Main declarations

* `Papers.arxiv_2209_12975.harqAsymptoticIntegral`: positive-orthant polynomial integral
  `∫_{r > 0, ∏ k, (1 + r_k) ≤ x} ∏ k, (r_k^{l_k} / l_k!) dr` governing the leading high-SNR
  coefficient of `F_{A_l}(x)`.
* `Papers.arxiv_2209_12975.harqAsymptoticIntegral_le_pow_mul_zero`: polynomial dominance bound
  `harqAsymptoticIntegral l x ≤ x ^ (∑ k, l k) * harqAsymptoticIntegral 0 x`.
* `Papers.arxiv_2209_12975.hasDerivAt_harqRatePolynomial`,
  `Papers.arxiv_2209_12975.harqRatePolynomial_eq_integral_log_pow`,
  `Papers.arxiv_2209_12975.harqRatePolynomial_nonneg`,
  `Papers.arxiv_2209_12975.harqRatePolynomial_pos`: differential and integral representations and
  strict positivity of the rate factor `𝒢_K(x)`.
* `Papers.arxiv_2209_12975.harqAsymptoticIntegral_zero_eq_harqRatePolynomial`: exact evaluation of
  the `l = 0` sublevel volume `harqAsymptoticIntegral 0 x = harqRatePolynomial K x` for `1 ≤ x`.
* `Papers.arxiv_2209_12975.harqShiftedGammaProdCDF_scaled_le`,
  `Papers.arxiv_2209_12975.harqShiftedGammaProdCDF_scaled_ge`,
  `Papers.arxiv_2209_12975.tendsto_mul_pow_harqShiftedGammaProdCDF`,
  `Papers.arxiv_2209_12975.isLittleO_harqShiftedGammaProdCDF_sub_leading`: non-asymptotic
  sandwich bounds and `γ → ∞` asymptotic expansion of `F_{A_l}(x)`.
* `Papers.arxiv_2209_12975.tendsto_harqShiftedGammaProdCDF_div_zero`,
  `Papers.arxiv_2209_12975.isLittleO_harqShiftedGammaProdCDF_of_ne_zero`: `F_{A_l}(x) / F_{A_0}(x)
  = o(1)` as `γ → ∞` for every `l ≠ 0` and `1 < x`.
* `Papers.arxiv_2209_12975.isLittleO_harqProductGainCDF_sub_weight_zero_mul`,
  `Papers.arxiv_2209_12975.tendsto_harqProductGainCDF_div_weight_zero_mul`,
  `Papers.arxiv_2209_12975.isLittleO_harqProductGainCDF_sub_asymptotic`: high-SNR asymptotic
  reduction of the mixture CDF `F_G(x)` to its `l = 0` term and closed-form leading term.
* `Papers.arxiv_2209_12975.harqAsymptoticOutageProb_scaled_eq`,
  `Papers.arxiv_2209_12975.isLittleO_harqOutageProb_sub_harqAsymptoticOutageProb`,
  `Papers.arxiv_2209_12975.tendsto_harqOutageProb_div_harqAsymptoticOutageProb`: decoupled
  high-SNR asymptotic outage probability `p_{out_asy, K}`.
* `Papers.arxiv_2209_12975.hasDerivAt_harqRatePolynomial_two_rpow`: rate derivative of
  `R ↦ 𝒢_K(2 ^ R)`.

## Source correspondence

* `\label{sec:asy}`: Section IV asymptotic outage analysis.
* `\label{eqn:F_A_0_asym_F_hy_exp}`, `\label{eqn:F_A_0_asym_F_hy_exp1}`:
  `Papers.arxiv_2209_12975.harqAsymptoticIntegral`,
  `Papers.arxiv_2209_12975.harqShiftedGammaProdCDF_scaled_le`,
  `Papers.arxiv_2209_12975.harqShiftedGammaProdCDF_scaled_ge`,
  `Papers.arxiv_2209_12975.tendsto_mul_pow_harqShiftedGammaProdCDF`,
  `Papers.arxiv_2209_12975.isLittleO_harqShiftedGammaProdCDF_sub_leading`.
* `\label{the:cdf_pdf_relatoin_hat}`, `\label{eqn:F_AI_F_A0_rel_hat}`:
  `Papers.arxiv_2209_12975.tendsto_harqShiftedGammaProdCDF_div_zero`,
  `Papers.arxiv_2209_12975.isLittleO_harqShiftedGammaProdCDF_of_ne_zero`.
* `\label{eqn:cdf_F_shif_gam_pro_asy}`:
  `Papers.arxiv_2209_12975.isLittleO_harqProductGainCDF_sub_weight_zero_mul`,
  `Papers.arxiv_2209_12975.tendsto_harqProductGainCDF_div_weight_zero_mul`.
* `\label{eqn:der_hat_G_CDF_asy_fur}`, `\label{eqn:def_calG}`:
  `Papers.arxiv_2209_12975.harqAsymptoticIntegral_zero_eq_harqRatePolynomial`,
  `Papers.arxiv_2209_12975.harqWeight_zero_mul_prod_inv_harqNormScale`,
  `Papers.arxiv_2209_12975.isLittleO_harqProductGainCDF_sub_asymptotic`.
* `\label{the:pout_asy_sim}`, `\label{eqn:out_pro_hat_G_asy_def}`:
  `Papers.arxiv_2209_12975.harqAsymptoticOutageProb_scaled_eq`,
  `Papers.arxiv_2209_12975.isLittleO_harqOutageProb_sub_harqAsymptoticOutageProb`,
  `Papers.arxiv_2209_12975.tendsto_harqOutageProb_div_harqAsymptoticOutageProb`.
* `\label{eqn:g_K_fir_der}`:
  `Papers.arxiv_2209_12975.hasDerivAt_harqRatePolynomial_two_rpow`,
  `Papers.arxiv_2209_12975.deriv_harqRatePolynomial_two_rpow_nonneg`.

## Formalization notes

* In Equation (25) (`\label{eqn:F_A_0_asym_F_hy_exp1}` of `arXiv:2209.12975v1`), substituting
  `ζ_k = θ_k σ_k² (1 - ρ^{2(k + δ - 1)})` into Equation (24)
  was transcribed with the denominator factor `1 - (1 - ρ^{2(k + δ - 1)})²` in place of
  `1 - ρ^{2(k + δ - 1)}`. The subsequent derivations in Equations (28)–(31) and Theorem 2 use the
  intended factor `1 - ρ^{2(k + δ - 1)}` from Equation (24); see
  `Papers.arxiv_2209_12975.harqEquation25TypoDenom_ne_one_sub_harqCorrSq` and
  `Papers.arxiv_2209_12975.not_tendsto_harqShiftedGammaProdCDF_equation25Typo`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2209_12975

/-! ### Section IV-A.1: Positive-Orthant Sublevel Set and Asymptotic Moment Integral -/

/-- For nonnegative per-round SNRs `∀ j, 0 ≤ r j`, each single-round factor `1 + r k` is bounded
above by the full product gain `harqProductGain r = ∏ j, (1 + r j)`. -/
theorem one_add_le_harqProductGain {K : ℕ} {r : Fin K → ℝ} (hr : ∀ j, 0 ≤ r j) (k : Fin K) :
    1 + r k ≤ harqProductGain r := by
  classical
  rw [harqProductGain_def,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ 1 + r j) (Finset.mem_univ k)]
  have h1 : 0 ≤ 1 + r k := by linarith [hr k]
  have h2 : 1 ≤ ∏ j ∈ Finset.univ.erase k, (1 + r j) :=
    Finset.prod_induction _ (fun x ↦ 1 ≤ x)
      (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      (fun j _ ↦ by linarith [hr j])
  exact le_mul_of_one_le_right h1 h2

/-- On `{r | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x}`, every coordinate satisfies `r k ≤ x - 1`. -/
theorem apply_le_sub_one_of_harqProductGain_le {K : ℕ} {r : Fin K → ℝ} {x : ℝ}
    (hr : ∀ j, 0 ≤ r j) (hG : harqProductGain r ≤ x) (k : Fin K) :
    r k ≤ x - 1 := by
  have h1 : 1 + r k ≤ x := (one_add_le_harqProductGain hr k).trans hG
  linarith

/-- Measurability of the positive-orthant product-gain sublevel set
`{r : Fin K → ℝ | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x}`. -/
theorem measurableSet_harqSublevelPos {K : ℕ} (x : ℝ) :
    MeasurableSet {r : Fin K → ℝ | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x} := by
  have hpos : MeasurableSet {r : Fin K → ℝ | ∀ k, 0 < r k} := by
    have : {r : Fin K → ℝ | ∀ k, 0 < r k} = ⋂ k : Fin K, (fun r : Fin K → ℝ ↦ r k) ⁻¹' Ioi 0 := by
      ext r
      simp
    rw [this]
    exact MeasurableSet.iInter fun k ↦ measurableSet_Ioi.preimage (measurable_pi_apply k)
  have hG : MeasurableSet {r : Fin K → ℝ | harqProductGain r ≤ x} :=
    measurableSet_le measurable_harqProductGain measurable_const
  exact hpos.inter hG

/-- The positive-orthant product-gain sublevel set is contained in the compact cube
`[0, max 0 x] ^ K`. -/
theorem harqSublevelPos_subset_pi_Icc {K : ℕ} (x : ℝ) :
    {r : Fin K → ℝ | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x} ⊆
      Set.pi Set.univ (fun _ : Fin K ↦ Icc 0 (max 0 x)) := by
  intro r hr k _
  have hr_nn : ∀ j, 0 ≤ r j := fun j ↦ (hr.1 j).le
  have hk : r k ≤ x - 1 := apply_le_sub_one_of_harqProductGain_le hr_nn hr.2 k
  exact ⟨hr_nn k, by linarith [le_max_right 0 x]⟩

/-- The positive-orthant product-gain sublevel set has finite Lebesgue volume. -/
theorem volume_harqSublevelPos_lt_top {K : ℕ} (x : ℝ) :
    volume {r : Fin K → ℝ | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x} < ⊤ := by
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin K ↦ Icc (0 : ℝ) (max 0 x))) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact (measure_mono (harqSublevelPos_subset_pi_Icc x)).trans_lt hcomp.measure_lt_top

/-- Any continuous function on `Fin K → ℝ` is integrable on the positive-orthant product-gain
sublevel set `{r | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x}`. -/
theorem Continuous.integrableOn_harqSublevelPos {K : ℕ} {f : (Fin K → ℝ) → ℝ}
    (hf : Continuous f) (x : ℝ) :
    IntegrableOn f {r : Fin K → ℝ | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x} volume := by
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin K ↦ Icc (0 : ℝ) (max 0 x))) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hcomp).mono_set (harqSublevelPos_subset_pi_Icc x)

/-- The positive-orthant polynomial integral
`∫_{r > 0, ∏ k, (1 + r_k) ≤ x} ∏ k, (r_k^{l_k} / l_k!) dr`
appearing as the high-SNR leading coefficient of the shifted-Gamma product CDF `F_{A_l}(x)`. -/
def harqAsymptoticIntegral {K : ℕ} (l : Fin K → ℕ) (x : ℝ) : ℝ :=
  ∫ r in {r : Fin K → ℝ | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x},
    ∏ k : Fin K, ((r k) ^ l k / ((l k).factorial : ℝ))

/-- Unfolds `harqAsymptoticIntegral`. -/
theorem harqAsymptoticIntegral_def {K : ℕ} (l : Fin K → ℕ) (x : ℝ) :
    harqAsymptoticIntegral l x =
      ∫ r in {r : Fin K → ℝ | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x},
        ∏ k : Fin K, ((r k) ^ l k / ((l k).factorial : ℝ)) := by
  rfl

/-- Integrability of the polynomial integrand of `harqAsymptoticIntegral` on the positive-orthant
sublevel set. -/
theorem integrableOn_harqAsymptoticIntegrand {K : ℕ} (l : Fin K → ℕ) (x : ℝ) :
    IntegrableOn (fun r : Fin K → ℝ ↦ ∏ k : Fin K, ((r k) ^ l k / ((l k).factorial : ℝ)))
      {r : Fin K → ℝ | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x} volume := by
  refine Continuous.integrableOn_harqSublevelPos ?_ x
  fun_prop

/-- `harqAsymptoticIntegral l x` is nonnegative for all `l` and `x`. -/
theorem harqAsymptoticIntegral_nonneg {K : ℕ} (l : Fin K → ℕ) (x : ℝ) :
    0 ≤ harqAsymptoticIntegral l x := by
  rw [harqAsymptoticIntegral_def]
  refine setIntegral_nonneg (measurableSet_harqSublevelPos x) fun r hr ↦ ?_
  refine Finset.prod_nonneg fun k _ ↦ ?_
  exact div_nonneg (pow_nonneg (hr.1 k).le _) (Nat.cast_nonneg _)

/-- For `x < 1`, the positive-orthant sublevel set `{r | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x}`
is empty, so `harqAsymptoticIntegral l x = 0`. -/
theorem harqAsymptoticIntegral_of_lt_one {K : ℕ} (l : Fin K → ℕ) {x : ℝ} (hx : x < 1) :
    harqAsymptoticIntegral l x = 0 := by
  rw [harqAsymptoticIntegral_def]
  have hemp : {r : Fin K → ℝ | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro hr
    exact hx.trans_le (one_le_harqProductGain fun k ↦ (hr k).le)
  rw [hemp, setIntegral_empty]

/-- At the zero multi-index `l = 0`, `harqAsymptoticIntegral 0 x` is the Lebesgue volume of the
positive-orthant sublevel set `{r | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x}`. -/
theorem harqAsymptoticIntegral_zero_eq_volume {K : ℕ} (x : ℝ) :
    harqAsymptoticIntegral (0 : Fin K → ℕ) x =
      volume.real {r : Fin K → ℝ | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x} := by
  rw [harqAsymptoticIntegral_def]
  simp

/-- Dominance bound comparing `harqAsymptoticIntegral l x` to the `l = 0` sublevel volume:
`harqAsymptoticIntegral l x ≤ x ^ (∑ k, l k) * harqAsymptoticIntegral 0 x`. -/
theorem harqAsymptoticIntegral_le_pow_mul_zero {K : ℕ} (l : Fin K → ℕ) (x : ℝ) :
    harqAsymptoticIntegral l x ≤
      x ^ (∑ k : Fin K, l k) * harqAsymptoticIntegral (0 : Fin K → ℕ) x := by
  rw [harqAsymptoticIntegral_def, harqAsymptoticIntegral_def, ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_harqAsymptoticIntegrand l x)
    ((integrableOn_harqAsymptoticIntegrand (0 : Fin K → ℕ) x).const_mul _)
    (measurableSet_harqSublevelPos x) fun r hr ↦ ?_
  simp only [Pi.zero_apply, pow_zero, Nat.factorial_zero, Nat.cast_one, div_self one_ne_zero,
    Finset.prod_const_one, mul_one, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
  · exact div_nonneg (pow_nonneg (hr.1 k).le _) (Nat.cast_nonneg _)
  · have hrk : r k ≤ x := by
      have := apply_le_sub_one_of_harqProductGain_le (fun j ↦ (hr.1 j).le) hr.2 k
      linarith
    have hfac : (1 : ℝ) ≤ ((l k).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (l k)
    calc (r k) ^ l k / ((l k).factorial : ℝ)
        ≤ (r k) ^ l k / 1 :=
          div_le_div_of_nonneg_left (pow_nonneg (hr.1 k).le _) zero_lt_one hfac
      _ = (r k) ^ l k := div_one _
      _ ≤ x ^ l k := pow_le_pow_left₀ (hr.1 k).le hrk (l k)

/-! ### Section IV-A.2: Closed-Form Properties of `harqRatePolynomial` and Fubini Evaluation -/

/-- Re-indexed representation of `harqRatePolynomial K x` summing over ascending powers `(ln x)^j`.
-/
theorem harqRatePolynomial_eq_sum_range (K : ℕ) (x : ℝ) :
    harqRatePolynomial K x =
      (-1 : ℝ) ^ K +
        x * ∑ j ∈ Finset.range K,
          (-1 : ℝ) ^ (K - 1 - j) * (Real.log x) ^ j / (j.factorial : ℝ) := by
  rw [harqRatePolynomial_def]
  congr 2
  rw [← Finset.sum_range_reflect
    (fun j ↦ (-1 : ℝ) ^ (K - 1 - j) * (Real.log x) ^ j / (j.factorial : ℝ)) K]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < K := Finset.mem_range.mp hk
  have hsub : K - 1 - (K - 1 - k) = k := by omega
  rw [hsub]

/-- At `K = 0` rounds, `harqRatePolynomial 0 x = 1`. -/
@[simp]
theorem harqRatePolynomial_zero (x : ℝ) :
    harqRatePolynomial 0 x = 1 := by
  simp [harqRatePolynomial_def]

/-- For a single round `K = 1`, `harqRatePolynomial 1 x = x - 1`. -/
theorem harqRatePolynomial_one_round (x : ℝ) :
    harqRatePolynomial 1 x = x - 1 := by
  simp [harqRatePolynomial_def]
  ring

/-- Two-step algebraic recurrence for `harqRatePolynomial`:
`𝒢_{m + 2}(x) = x (ln x)^{m + 1} / (m + 1)! - 𝒢_{m + 1}(x)`. -/
theorem harqRatePolynomial_succ_succ (m : ℕ) (x : ℝ) :
    harqRatePolynomial (m + 2) x =
      x * (Real.log x) ^ (m + 1) / ((m + 1).factorial : ℝ) - harqRatePolynomial (m + 1) x := by
  rw [harqRatePolynomial_eq_sum_range (m + 2) x, harqRatePolynomial_eq_sum_range (m + 1) x]
  have hsub2 : m + 2 - 1 = m + 1 := rfl
  have hsub1 : m + 1 - 1 = m := rfl
  rw [hsub2, hsub1, Finset.sum_range_succ]
  have hsum :
      (∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m + 1 - j) * (Real.log x) ^ j / (j.factorial : ℝ)) =
      -(∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - j) * (Real.log x) ^ j / (j.factorial : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : m + 1 - j = (m - j) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  have hpow : (-1 : ℝ) ^ (m + 2) = -((-1 : ℝ) ^ (m + 1)) := by
    rw [pow_succ]
    ring
  rw [hsum, hpow, Nat.sub_self, pow_zero, one_mul]
  ring

/-- For `K = m + 1 ≥ 1`, `harqRatePolynomial (m + 1) 1 = 0`. -/
@[simp]
theorem harqRatePolynomial_at_one (m : ℕ) :
    harqRatePolynomial (m + 1) 1 = 0 := by
  induction m with
  | zero =>
    rw [harqRatePolynomial_one_round, sub_self]
  | succ m ih =>
    rw [harqRatePolynomial_succ_succ, ih, Real.log_one, zero_pow (by omega), mul_zero, zero_div,
      sub_zero]

/-- For `x > 0`, the derivative of `harqRatePolynomial (m + 1)` at `x` is `(ln x)^m / m!`. -/
theorem hasDerivAt_harqRatePolynomial (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (harqRatePolynomial (m + 1)) ((Real.log x) ^ m / (m.factorial : ℝ)) x := by
  induction m with
  | zero =>
    have hcongr : harqRatePolynomial 1 = fun y : ℝ ↦ y - 1 :=
      funext harqRatePolynomial_one_round
    rw [hcongr]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    simpa using (hasDerivAt_id x).sub_const (1 : ℝ)
  | succ m ih =>
    have hcongr : harqRatePolynomial (m + 2) =
        fun y : ℝ ↦
          y * (Real.log y) ^ (m + 1) / ((m + 1).factorial : ℝ) - harqRatePolynomial (m + 1) y :=
      funext (harqRatePolynomial_succ_succ m)
    rw [hcongr]
    have hlog := (Real.hasDerivAt_log hx.ne').pow (m + 1)
    have hmul := (hasDerivAt_id x).mul hlog
    have hdiv := hmul.div_const (((m + 1).factorial : ℝ))
    have hsub := hdiv.sub ih
    refine hsub.congr_deriv ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply, id_eq, pow_succ]
    have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [hfac]
    field_simp [hx.ne', hm1, hmfac]
    ring

/-- Integral representation of `harqRatePolynomial (m + 1) x` for `x > 0`:
`𝒢_{m + 1}(x) = ∫ t in 1..x, (ln t)^m / m!`. -/
theorem harqRatePolynomial_eq_integral_log_pow (m : ℕ) {x : ℝ} (hx : 0 < x) :
    harqRatePolynomial (m + 1) x =
      ∫ t in (1 : ℝ)..x, (Real.log t) ^ m / (m.factorial : ℝ) := by
  have hpos : ∀ t ∈ Set.uIcc (1 : ℝ) x, 0 < t := by
    intro t ht
    have hmin : 0 < min (1 : ℝ) x := lt_min zero_lt_one hx
    exact hmin.trans_le ht.1
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) x,
      HasDerivAt (harqRatePolynomial (m + 1)) ((Real.log t) ^ m / (m.factorial : ℝ)) t :=
    fun t ht ↦ hasDerivAt_harqRatePolynomial m (hpos t ht)
  have hcont : ContinuousOn (fun t : ℝ ↦ (Real.log t) ^ m / (m.factorial : ℝ))
      (Set.uIcc (1 : ℝ) x) := by
    refine ContinuousOn.div_const (ContinuousOn.pow ?_ m) _
    exact Real.continuousOn_log.mono fun t ht ↦ (hpos t ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    harqRatePolynomial_at_one, sub_zero]

/-- For `K ≥ 1`, `harqRatePolynomial K` is strictly increasing on `[1, ∞)`. -/
theorem strictMonoOn_harqRatePolynomial (m : ℕ) :
    StrictMonoOn (harqRatePolynomial (m + 1)) (Ici 1) := by
  have hcont : ContinuousOn (harqRatePolynomial (m + 1)) (Ici 1) := by
    intro x hx
    have hxpos : 0 < x := zero_lt_one.trans_le hx
    exact (hasDerivAt_harqRatePolynomial m hxpos).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) hcont ?_
  intro x hx
  rw [interior_Ici] at hx
  have hxpos : 0 < x := zero_lt_one.trans hx
  rw [(hasDerivAt_harqRatePolynomial m hxpos).deriv]
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hfac : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  positivity

/-- For `1 ≤ x`, `harqRatePolynomial K x` is nonnegative. -/
theorem harqRatePolynomial_nonneg (K : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ harqRatePolynomial K x := by
  cases K with
  | zero =>
    rw [harqRatePolynomial_zero]
    exact zero_le_one
  | succ m =>
    rw [← harqRatePolynomial_at_one m]
    exact (strictMonoOn_harqRatePolynomial m).monotoneOn (le_rfl : (1 : ℝ) ∈ Ici 1) hx hx

/-- For `1 < x`, `harqRatePolynomial K x` is strictly positive. -/
theorem harqRatePolynomial_pos (K : ℕ) {x : ℝ} (hx : 1 < x) :
    0 < harqRatePolynomial K x := by
  cases K with
  | zero =>
    rw [harqRatePolynomial_zero]
    exact zero_lt_one
  | succ m =>
    rw [← harqRatePolynomial_at_one m]
    exact strictMonoOn_harqRatePolynomial m (le_rfl : (1 : ℝ) ∈ Ici 1) (le_of_lt hx) hx

/-- `harqRatePolynomial K` is continuous on `(0, ∞)`. -/
theorem continuousOn_harqRatePolynomial (K : ℕ) :
    ContinuousOn (harqRatePolynomial K) (Ioi 0) := by
  cases K with
  | zero =>
    have hcongr : harqRatePolynomial 0 = fun _ : ℝ ↦ (1 : ℝ) :=
      funext harqRatePolynomial_zero
    rw [hcongr]
    exact continuousOn_const
  | succ m =>
    intro x hx
    exact (hasDerivAt_harqRatePolynomial m hx).continuousAt.continuousWithinAt

private def harqRateConvAntideriv (m : ℕ) (x t : ℝ) : ℝ :=
  (-1 : ℝ) ^ m * (1 + t) -
    x * ∑ j ∈ Finset.range m,
      (-1 : ℝ) ^ (m - 1 - j) * (Real.log x - Real.log (1 + t)) ^ (j + 1) /
        (((j + 1).factorial : ℝ))

private theorem hasDerivAt_harqRateConvAntideriv (m : ℕ) {x t : ℝ} (hx : 0 < x)
    (ht : 0 < 1 + t) :
    HasDerivAt (harqRateConvAntideriv m x) (harqRatePolynomial m (x / (1 + t))) t := by
  unfold harqRateConvAntideriv
  have h1 : HasDerivAt (fun u : ℝ ↦ (-1 : ℝ) ^ m * (1 + u)) ((-1 : ℝ) ^ m) t := by
    simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).const_mul ((-1 : ℝ) ^ m)
  have hlog : HasDerivAt (fun u : ℝ ↦ Real.log x - Real.log (1 + u)) (-(1 + t)⁻¹) t := by
    have h2 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    simpa using (h2.log ht.ne').const_sub (Real.log x)
  have hsum : HasDerivAt
      (fun u : ℝ ↦ ∑ j ∈ Finset.range m,
        (-1 : ℝ) ^ (m - 1 - j) * (Real.log x - Real.log (1 + u)) ^ (j + 1) /
          (((j + 1).factorial : ℝ)))
      (∑ j ∈ Finset.range m,
        (-1 : ℝ) ^ (m - 1 - j) *
          ((((j + 1 : ℕ) : ℝ) * (Real.log x - Real.log (1 + t)) ^ (j + 1 - 1) * (-(1 + t)⁻¹))) /
          (((j + 1).factorial : ℝ))) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hpow := hlog.pow (j + 1)
    exact (hpow.const_mul ((-1 : ℝ) ^ (m - 1 - j))).div_const _
  have htot := h1.sub (hsum.const_mul x)
  refine htot.congr_deriv ?_
  simp only [Nat.add_sub_cancel]
  rw [harqRatePolynomial_eq_sum_range m (x / (1 + t)), Real.log_div hx.ne' ht.ne']
  have hsum_eq :
      x * (∑ j ∈ Finset.range m,
        (-1 : ℝ) ^ (m - 1 - j) *
          ((((j + 1 : ℕ) : ℝ) * (Real.log x - Real.log (1 + t)) ^ j * (-(1 + t)⁻¹))) /
          (((j + 1).factorial : ℝ))) =
      -(x / (1 + t) * ∑ j ∈ Finset.range m,
        (-1 : ℝ) ^ (m - 1 - j) * (Real.log x - Real.log (1 + t)) ^ j /
          (j.factorial : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hjfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [hfac]
    field_simp [ht.ne', hj1, hjfac]
  rw [hsum_eq]
  ring

/-- Convolution integral recurrence for `harqRatePolynomial`:
for `1 ≤ x`, `∫ t in 0..(x - 1), 𝒢_m(x / (1 + t)) = 𝒢_{m + 1}(x)`. -/
theorem integral_harqRatePolynomial_div_one_add (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (0 : ℝ)..(x - 1), harqRatePolynomial m (x / (1 + t)) =
      harqRatePolynomial (m + 1) x := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have htpos : ∀ t ∈ Set.uIcc (0 : ℝ) (x - 1), 0 < 1 + t := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    linarith [ht.1]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (x - 1),
      HasDerivAt (harqRateConvAntideriv m x) (harqRatePolynomial m (x / (1 + t))) t :=
    fun t ht ↦ hasDerivAt_harqRateConvAntideriv m hxpos (htpos t ht)
  have hcont : ContinuousOn (fun t : ℝ ↦ harqRatePolynomial m (x / (1 + t)))
      (Set.uIcc (0 : ℝ) (x - 1)) := by
    refine (continuousOn_harqRatePolynomial m).comp
      (continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun t ht ↦ (htpos t ht).ne') ?_
    intro t ht
    exact div_pos hxpos (htpos t ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  unfold harqRateConvAntideriv
  have h1 : 1 + (x - 1) = x := by ring
  rw [h1, sub_self]
  have hzero_sum :
      (∑ j ∈ Finset.range m,
        (-1 : ℝ) ^ (m - 1 - j) * (0 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ))) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [zero_pow (by omega), mul_zero, zero_div]
  rw [hzero_sum, mul_zero, sub_zero, add_zero, Real.log_one, sub_zero,
    harqRatePolynomial_eq_sum_range (m + 1) x, Nat.add_sub_cancel, Finset.sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
  have hpow : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by
    rw [pow_succ]
    ring
  have hsum_congr :
      (∑ k ∈ Finset.range m,
        (-1 : ℝ) ^ (m - (k + 1)) * (Real.log x) ^ (k + 1) / (((k + 1).factorial : ℝ))) =
      (∑ j ∈ Finset.range m,
        (-1 : ℝ) ^ (m - 1 - j) * (Real.log x) ^ (j + 1) / (((j + 1).factorial : ℝ))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have : m - (j + 1) = m - 1 - j := by omega
    rw [this]
  rw [hpow, hsum_congr]
  ring

/-- Exact evaluation of the `l = 0` positive-orthant sublevel volume: for `1 ≤ x`,
`harqAsymptoticIntegral (0 : Fin K → ℕ) x = harqRatePolynomial K x`. -/
theorem harqAsymptoticIntegral_zero_eq_harqRatePolynomial (K : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    harqAsymptoticIntegral (0 : Fin K → ℕ) x = harqRatePolynomial K x := by
  induction K generalizing x with
  | zero =>
    have huniv : {r : Fin 0 → ℝ | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x} = Set.univ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨fun k ↦ Fin.elim0 k, ?_⟩
      have hr : r = 0 := Subsingleton.elim r 0
      rw [hr, harqProductGain_zero]
      exact hx
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]
      simp
    rw [harqAsymptoticIntegral_zero_eq_volume, harqRatePolynomial_zero, huniv,
      measureReal_def, hvol, ENNReal.toReal_one]
  | succ m ih =>
    set S : ∀ (n : ℕ) (y : ℝ), Set (Fin n → ℝ) :=
      fun n y ↦ {r : Fin n → ℝ | (∀ k, 0 < r k) ∧ harqProductGain r ≤ y}
    set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have hlhs : harqAsymptoticIntegral (0 : Fin (m + 1) → ℕ) x =
        ∫ r : Fin (m + 1) → ℝ, (S (m + 1) x).indicator (fun _ ↦ (1 : ℝ)) r := by
      rw [harqAsymptoticIntegral_def, ← integral_indicator (measurableSet_harqSublevelPos x)]
      congr 1
      ext r
      dsimp [S]
      simp
    rw [hlhs, ← hmp.integral_comp' (g := (S (m + 1) x).indicator (fun _ ↦ (1 : ℝ)))]
    have hint_S : Integrable ((S (m + 1) x).indicator (fun _ ↦ (1 : ℝ))) volume := by
      rw [integrable_indicator_iff (measurableSet_harqSublevelPos x)]
      exact Continuous.integrableOn_harqSublevelPos continuous_const x
    have hint_prod : Integrable
        (fun p : ℝ × (Fin m → ℝ) ↦ (S (m + 1) x).indicator (fun _ ↦ (1 : ℝ)) (e p))
        (volume.prod volume) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint_S
    rw [MeasureTheory.integral_prod _ hint_prod]
    have hmem : ∀ (t : ℝ) (r' : Fin m → ℝ),
        e (t, r') ∈ S (m + 1) x ↔ t ∈ Ioc 0 (x - 1) ∧ r' ∈ S m (x / (1 + t)) := by
      intro t r'
      have he0 : e (t, r') 0 = t := by
        simp [e, MeasurableEquiv.piFinSuccAbove]
      have hesucc : ∀ j : Fin m, e (t, r') j.succ = r' j := by
        intro j
        simp [e, MeasurableEquiv.piFinSuccAbove]
      have hpos_iff : (∀ k : Fin (m + 1), 0 < e (t, r') k) ↔ 0 < t ∧ ∀ j : Fin m, 0 < r' j := by
        rw [Fin.forall_fin_succ, he0]
        simp [hesucc]
      have hG_eq : harqProductGain (e (t, r')) = (1 + t) * harqProductGain r' := by
        rw [harqProductGain_def, Fin.prod_univ_succ, he0]
        simp [hesucc, harqProductGain_def]
      dsimp [S]
      rw [hpos_iff, hG_eq]
      constructor
      · rintro ⟨⟨ht0, hr'⟩, hle⟩
        have h1t : 0 < 1 + t := by linarith
        have hG1 : 1 ≤ harqProductGain r' := one_le_harqProductGain fun j ↦ (hr' j).le
        have htle : t ≤ x - 1 := by
          have : 1 + t ≤ (1 + t) * harqProductGain r' := le_mul_of_one_le_right h1t.le hG1
          linarith
        exact ⟨⟨ht0, htle⟩, hr', (le_div_iff₀' h1t).mpr hle⟩
      · rintro ⟨⟨ht0, _⟩, hr', hle⟩
        have h1t : 0 < 1 + t := by linarith
        exact ⟨⟨ht0, hr'⟩, (le_div_iff₀' h1t).mp hle⟩
    have Dinner : ∀ t : ℝ,
        (∫ r' : Fin m → ℝ, (S (m + 1) x).indicator (fun _ ↦ (1 : ℝ)) (e (t, r'))) =
          (Ioc 0 (x - 1)).indicator (fun u ↦ harqRatePolynomial m (x / (1 + u))) t := by
      intro t
      by_cases ht : t ∈ Ioc 0 (x - 1)
      · rw [indicator_of_mem ht]
        have hcongr : (fun r' : Fin m → ℝ ↦
            (S (m + 1) x).indicator (fun _ ↦ (1 : ℝ)) (e (t, r'))) =
            (S m (x / (1 + t))).indicator (fun _ ↦ (1 : ℝ)) := by
          ext r'
          by_cases hr' : r' ∈ S m (x / (1 + t))
          · rw [indicator_of_mem hr', indicator_of_mem ((hmem t r').mpr ⟨ht, hr'⟩)]
          · rw [indicator_of_notMem hr',
              indicator_of_notMem (fun h ↦ hr' ((hmem t r').mp h).2)]
        have h1le : 1 ≤ x / (1 + t) := by
          rw [mem_Ioc] at ht
          rw [le_div_iff₀ (by linarith)]
          linarith
        rw [hcongr, integral_indicator (measurableSet_harqSublevelPos (x / (1 + t))),
          ← ih h1le, harqAsymptoticIntegral_def]
        simp
      · rw [indicator_of_notMem ht]
        have hcongr : (fun r' : Fin m → ℝ ↦
            (S (m + 1) x).indicator (fun _ ↦ (1 : ℝ)) (e (t, r'))) = fun _ ↦ (0 : ℝ) := by
          ext r'
          exact indicator_of_notMem (fun h ↦ ht ((hmem t r').mp h).1) _
        rw [hcongr, integral_zero]
    simp_rw [Dinner]
    rw [integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      integral_harqRatePolynomial_div_one_add m hx]

/-! ### Section IV-A.3: High-SNR Sandwich Bounds and Asymptotic Expansion of `F_{A_l}(x)` -/

private theorem prod_gammaPDFReal_scaled_eq {K : ℕ} (γ : ℝ) (ζ : Fin K → ℝ)
    (l : Fin K → ℕ) {r : Fin K → ℝ} (hr : ∀ k, 0 ≤ r k) :
    (∏ k : Fin K, gammaPDFReal (1 + (l k : ℝ)) (γ * ζ k)⁻¹ (r k)) =
      (∏ k : Fin K, (ζ k)⁻¹ ^ (1 + l k)) * (γ ^ harqComponentOrder l)⁻¹ *
        (∏ k : Fin K, ((r k) ^ l k / ((l k).factorial : ℝ))) *
        Real.exp (-(∑ k : Fin K, (γ * ζ k)⁻¹ * r k)) := by
  have hterm : ∀ k : Fin K,
      gammaPDFReal (1 + (l k : ℝ)) (γ * ζ k)⁻¹ (r k) =
        ((ζ k)⁻¹ ^ (1 + l k) * (γ⁻¹ ^ (1 + l k))) *
          ((r k) ^ l k / ((l k).factorial : ℝ)) *
          Real.exp (-((γ * ζ k)⁻¹ * r k)) := by
    intro k
    have hshape : (1 : ℝ) + (l k : ℝ) = ((l k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hshape, TauCeti.Probability.gammaPDFReal_nat_eq (k := l k + 1) (by omega) (hr k)]
    simp only [Nat.add_sub_cancel]
    rw [add_comm (l k) 1, mul_inv, mul_pow]
    ring
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← Real.exp_sum, ← Finset.sum_neg_distrib, Finset.prod_pow_eq_pow_sum, inv_pow]
  have hsum : (∑ k : Fin K, (1 + l k)) = harqComponentOrder l := by
    rw [harqComponentOrder_def, Finset.sum_add_distrib]
    simp
  rw [hsum]

/-- Non-asymptotic high-SNR upper bound on the shifted-Gamma product CDF: for `0 < γ` and
`∀ k, 0 < ζ k`,
`F_{A_l}(x) ≤ (∏ k, ζ_k^{-(1 + l_k)}) * harqAsymptoticIntegral l x * γ^{-d_{A_l}}`. -/
theorem harqShiftedGammaProdCDF_scaled_le {K : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {ζ : Fin K → ℝ} (hζ : ∀ k, 0 < ζ k) (l : Fin K → ℕ) (x : ℝ) :
    harqShiftedGammaProdCDF (fun k ↦ γ * ζ k) l x ≤
      (∏ k : Fin K, (ζ k)⁻¹ ^ (1 + l k)) * harqAsymptoticIntegral l x *
        (γ ^ harqComponentOrder l)⁻¹ := by
  have hΩ : ∀ k, 0 < γ * ζ k := fun k ↦ mul_pos hγ (hζ k)
  rw [harqShiftedGammaProdCDF_eq_setIntegral hΩ l x, harqAsymptoticIntegral_def]
  have hpull :
      (∏ k : Fin K, (ζ k)⁻¹ ^ (1 + l k)) *
        (∫ r in {r : Fin K → ℝ | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x},
          ∏ k : Fin K, ((r k) ^ l k / ((l k).factorial : ℝ))) *
        (γ ^ harqComponentOrder l)⁻¹ =
      ∫ r in {r : Fin K → ℝ | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x},
        ((∏ k : Fin K, (ζ k)⁻¹ ^ (1 + l k)) * (γ ^ harqComponentOrder l)⁻¹) *
          ∏ k : Fin K, ((r k) ^ l k / ((l k).factorial : ℝ)) := by
    rw [integral_const_mul]
    ring
  rw [hpull]
  have hint_lhs : IntegrableOn
      (fun r : Fin K → ℝ ↦ ∏ k : Fin K, gammaPDFReal (1 + (l k : ℝ)) (γ * ζ k)⁻¹ (r k))
      {r : Fin K → ℝ | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x} volume := by
    have hdens : harqGammaProdMeasure (fun k ↦ γ * ζ k) l =
        (volume : Measure (Fin K → ℝ)).withDensity
          (fun r ↦ ENNReal.ofReal
            (∏ k : Fin K, gammaPDFReal (1 + (l k : ℝ)) (γ * ζ k)⁻¹ (r k))) := by
      rw [harqGammaProdMeasure_def, TauCeti.Probability.pi_gammaMeasure_eq_withDensity]
      congr 1
      ext r
      exact (ENNReal.ofReal_prod_of_nonneg fun k _ ↦
        gammaPDFReal_nonneg (by positivity) (inv_pos.mpr (hΩ k)) (r k)).symm
    have := isProbabilityMeasure_harqGammaProdMeasure hΩ l
    have hmeas : AEMeasurable
        (fun r : Fin K → ℝ ↦ ∏ k : Fin K, gammaPDFReal (1 + (l k : ℝ)) (γ * ζ k)⁻¹ (r k))
        volume := by
      refine (Finset.measurable_prod Finset.univ fun k _ ↦ ?_).aemeasurable
      exact (measurable_gammaPDFReal (1 + (l k : ℝ)) (γ * ζ k)⁻¹).comp (measurable_pi_apply k)
    have hnn : ∀ r : Fin K → ℝ,
        0 ≤ ∏ k : Fin K, gammaPDFReal (1 + (l k : ℝ)) (γ * ζ k)⁻¹ (r k) := fun r ↦
      Finset.prod_nonneg fun k _ ↦ gammaPDFReal_nonneg (by positivity) (inv_pos.mpr (hΩ k)) (r k)
    exact (TauCeti.Probability.integrable_of_eq_withDensity hdens hmeas
      (ae_of_all _ hnn)).integrableOn
  refine setIntegral_mono_on hint_lhs
    ((integrableOn_harqAsymptoticIntegrand l x).const_mul _)
    (measurableSet_harqSublevelPos x) fun r hr ↦ ?_
  rw [prod_gammaPDFReal_scaled_eq γ ζ l (fun k ↦ (hr.1 k).le)]
  have hexp_le : Real.exp (-(∑ k : Fin K, (γ * ζ k)⁻¹ * r k)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    exact mul_nonneg (inv_nonneg.mpr (hΩ k).le) (hr.1 k).le
  have hpref_nn : 0 ≤ ((∏ k : Fin K, (ζ k)⁻¹ ^ (1 + l k)) * (γ ^ harqComponentOrder l)⁻¹) *
      ∏ k : Fin K, ((r k) ^ l k / ((l k).factorial : ℝ)) := by
    refine mul_nonneg (mul_nonneg ?_ (inv_nonneg.mpr (pow_nonneg hγ.le _))) ?_
    · exact Finset.prod_nonneg fun k _ ↦ pow_nonneg (inv_nonneg.mpr (hζ k).le) _
    · exact Finset.prod_nonneg fun k _ ↦ div_nonneg (pow_nonneg (hr.1 k).le _) (Nat.cast_nonneg _)
  exact mul_le_of_le_one_right hpref_nn hexp_le

/-- Non-asymptotic high-SNR lower bound on the shifted-Gamma product CDF: for `0 < γ` and
`∀ k, 0 < ζ k`,
`(∏ k, ζ_k^{-(1 + l_k)}) * harqAsymptoticIntegral l x * (1 - x (∑ k, ζ_k⁻¹) γ⁻¹) * γ^{-d_{A_l}}
≤ F_{A_l}(x)`. -/
theorem harqShiftedGammaProdCDF_scaled_ge {K : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {ζ : Fin K → ℝ} (hζ : ∀ k, 0 < ζ k) (l : Fin K → ℕ) (x : ℝ) :
    (∏ k : Fin K, (ζ k)⁻¹ ^ (1 + l k)) * harqAsymptoticIntegral l x *
        (1 - x * (∑ k : Fin K, (ζ k)⁻¹) * γ⁻¹) * (γ ^ harqComponentOrder l)⁻¹ ≤
      harqShiftedGammaProdCDF (fun k ↦ γ * ζ k) l x := by
  have hΩ : ∀ k, 0 < γ * ζ k := fun k ↦ mul_pos hγ (hζ k)
  rw [harqShiftedGammaProdCDF_eq_setIntegral hΩ l x, harqAsymptoticIntegral_def]
  have hpull :
      (∏ k : Fin K, (ζ k)⁻¹ ^ (1 + l k)) *
        (∫ r in {r : Fin K → ℝ | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x},
          ∏ k : Fin K, ((r k) ^ l k / ((l k).factorial : ℝ))) *
        (1 - x * (∑ k : Fin K, (ζ k)⁻¹) * γ⁻¹) * (γ ^ harqComponentOrder l)⁻¹ =
      ∫ r in {r : Fin K → ℝ | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x},
        ((∏ k : Fin K, (ζ k)⁻¹ ^ (1 + l k)) *
          (1 - x * (∑ k : Fin K, (ζ k)⁻¹) * γ⁻¹) *
          (γ ^ harqComponentOrder l)⁻¹) *
          (∏ k : Fin K, ((r k) ^ l k / ((l k).factorial : ℝ))) := by
    rw [integral_const_mul]
    ring
  rw [hpull]
  have hint_rhs : IntegrableOn
      (fun r : Fin K → ℝ ↦ ∏ k : Fin K, gammaPDFReal (1 + (l k : ℝ)) (γ * ζ k)⁻¹ (r k))
      {r : Fin K → ℝ | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x} volume := by
    have hdens : harqGammaProdMeasure (fun k ↦ γ * ζ k) l =
        (volume : Measure (Fin K → ℝ)).withDensity
          (fun r ↦ ENNReal.ofReal
            (∏ k : Fin K, gammaPDFReal (1 + (l k : ℝ)) (γ * ζ k)⁻¹ (r k))) := by
      rw [harqGammaProdMeasure_def, TauCeti.Probability.pi_gammaMeasure_eq_withDensity]
      congr 1
      ext r
      exact (ENNReal.ofReal_prod_of_nonneg fun k _ ↦
        gammaPDFReal_nonneg (by positivity) (inv_pos.mpr (hΩ k)) (r k)).symm
    have := isProbabilityMeasure_harqGammaProdMeasure hΩ l
    have hmeas : AEMeasurable
        (fun r : Fin K → ℝ ↦ ∏ k : Fin K, gammaPDFReal (1 + (l k : ℝ)) (γ * ζ k)⁻¹ (r k))
        volume := by
      refine (Finset.measurable_prod Finset.univ fun k _ ↦ ?_).aemeasurable
      exact (measurable_gammaPDFReal (1 + (l k : ℝ)) (γ * ζ k)⁻¹).comp (measurable_pi_apply k)
    have hnn : ∀ r : Fin K → ℝ,
        0 ≤ ∏ k : Fin K, gammaPDFReal (1 + (l k : ℝ)) (γ * ζ k)⁻¹ (r k) := fun r ↦
      Finset.prod_nonneg fun k _ ↦ gammaPDFReal_nonneg (by positivity) (inv_pos.mpr (hΩ k)) (r k)
    exact (TauCeti.Probability.integrable_of_eq_withDensity hdens hmeas
      (ae_of_all _ hnn)).integrableOn
  refine setIntegral_mono_on
    ((integrableOn_harqAsymptoticIntegrand l x).const_mul _)
    hint_rhs (measurableSet_harqSublevelPos x) fun r hr ↦ ?_
  rw [prod_gammaPDFReal_scaled_eq γ ζ l (fun k ↦ (hr.1 k).le)]
  have hpref_nn : 0 ≤ (∏ k : Fin K, (ζ k)⁻¹ ^ (1 + l k)) * (γ ^ harqComponentOrder l)⁻¹ *
      ∏ k : Fin K, ((r k) ^ l k / ((l k).factorial : ℝ)) := by
    refine mul_nonneg (mul_nonneg ?_ (inv_nonneg.mpr (pow_nonneg hγ.le _))) ?_
    · exact Finset.prod_nonneg fun k _ ↦ pow_nonneg (inv_nonneg.mpr (hζ k).le) _
    · exact Finset.prod_nonneg fun k _ ↦ div_nonneg (pow_nonneg (hr.1 k).le _) (Nat.cast_nonneg _)
  have hrew_lhs :
      ((∏ k : Fin K, (ζ k)⁻¹ ^ (1 + l k)) *
        (1 - x * (∑ k : Fin K, (ζ k)⁻¹) * γ⁻¹) *
        (γ ^ harqComponentOrder l)⁻¹) *
        (∏ k : Fin K, ((r k) ^ l k / ((l k).factorial : ℝ))) =
      ((∏ k : Fin K, (ζ k)⁻¹ ^ (1 + l k)) * (γ ^ harqComponentOrder l)⁻¹ *
        (∏ k : Fin K, ((r k) ^ l k / ((l k).factorial : ℝ)))) *
        (1 - x * (∑ k : Fin K, (ζ k)⁻¹) * γ⁻¹) := by
    ring
  rw [hrew_lhs]
  refine mul_le_mul_of_nonneg_left ?_ hpref_nn
  have hsum_le : (∑ k : Fin K, (γ * ζ k)⁻¹ * r k) ≤ x * (∑ k : Fin K, (ζ k)⁻¹) * γ⁻¹ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hrk : r k ≤ x := by
      have := apply_le_sub_one_of_harqProductGain_le (fun j ↦ (hr.1 j).le) hr.2 k
      linarith
    have hrew : x * (ζ k)⁻¹ * γ⁻¹ = (γ * ζ k)⁻¹ * x := by
      rw [mul_inv]
      ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hrk (inv_nonneg.mpr (hΩ k).le)
  calc 1 - x * (∑ k : Fin K, (ζ k)⁻¹) * γ⁻¹
      ≤ 1 - ∑ k : Fin K, (γ * ζ k)⁻¹ * r k := sub_le_sub_left hsum_le 1
    _ ≤ Real.exp (-(∑ k : Fin K, (γ * ζ k)⁻¹ * r k)) := Real.one_sub_le_exp_neg _

/-- Rescaled high-SNR limit of `F_{A_l}(x)`: as `γ → ∞`,
`γ ^ d_{A_l} * F_{A_l}(x) → (∏ k, ζ_k^{-(1 + l_k)}) * harqAsymptoticIntegral l x`. -/
theorem tendsto_mul_pow_harqShiftedGammaProdCDF {K : ℕ} {θ σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ)
    (l : Fin K → ℕ) (x : ℝ) :
    Tendsto
      (fun γ : ℝ ↦
        γ ^ harqComponentOrder l *
          harqShiftedGammaProdCDF (harqScale (harqScaledPower γ θ) σ ρ δ) l x)
      atTop
      (𝓝 ((∏ k : Fin K, (harqNormScale θ σ ρ δ k)⁻¹ ^ (1 + l k)) *
        harqAsymptoticIntegral l x)) := by
  set ζ := harqNormScale θ σ ρ δ
  have hζ : ∀ k, 0 < ζ k := fun k ↦ harqNormScale_pos (hθ k) (hσ k) hρ hδ
  have hscale : ∀ γ : ℝ, harqScale (harqScaledPower γ θ) σ ρ δ = fun k ↦ γ * ζ k :=
    fun γ ↦ funext (harqScale_harqScaledPower γ θ σ ρ δ)
  rcases lt_or_ge x 1 with hx | hx
  · have hzero : (fun γ : ℝ ↦
        γ ^ harqComponentOrder l *
          harqShiftedGammaProdCDF (harqScale (harqScaledPower γ θ) σ ρ δ) l x) =
        fun _ ↦ 0 := by
      ext γ
      rw [harqShiftedGammaProdCDF_of_lt_one _ l hx, mul_zero]
    rw [hzero, harqAsymptoticIntegral_of_lt_one l hx, mul_zero]
    exact tendsto_const_nhds
  · set C := (∏ k : Fin K, (ζ k)⁻¹ ^ (1 + l k)) * harqAsymptoticIntegral l x
    set M := x * ∑ k : Fin K, (ζ k)⁻¹
    have hlow_lim : Tendsto (fun γ : ℝ ↦ C * (1 - M * γ⁻¹)) atTop (𝓝 C) := by
      have h1 : Tendsto (fun γ : ℝ ↦ 1 - M * γ⁻¹) atTop (𝓝 (1 - M * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
      simpa using tendsto_const_nhds.mul h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
      rw [hscale γ]
      have hpow : 0 < γ ^ harqComponentOrder l := pow_pos hγ _
      have hge := harqShiftedGammaProdCDF_scaled_ge hγ hζ l x
      calc C * (1 - M * γ⁻¹)
          = γ ^ harqComponentOrder l *
              (C * (1 - M * γ⁻¹) * (γ ^ harqComponentOrder l)⁻¹) := by
            field_simp [hpow.ne']
        _ ≤ γ ^ harqComponentOrder l * harqShiftedGammaProdCDF (fun k ↦ γ * ζ k) l x :=
            mul_le_mul_of_nonneg_left hge hpow.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
      rw [hscale γ]
      have hpow : 0 < γ ^ harqComponentOrder l := pow_pos hγ _
      have hle := harqShiftedGammaProdCDF_scaled_le hγ hζ l x
      calc γ ^ harqComponentOrder l * harqShiftedGammaProdCDF (fun k ↦ γ * ζ k) l x
          ≤ γ ^ harqComponentOrder l * (C * (γ ^ harqComponentOrder l)⁻¹) :=
            mul_le_mul_of_nonneg_left hle hpow.le
        _ = C := by
            field_simp [hpow.ne']

/-- High-SNR little-o expansion of `F_{A_l}(x)`:
`F_{A_l}(x) - (∏ k, ζ_k^{-(1 + l_k)}) * harqAsymptoticIntegral l x * γ^{-d_{A_l}} = o(γ^{-d_{A_l}})`
as `γ → ∞`. -/
theorem isLittleO_harqShiftedGammaProdCDF_sub_leading {K : ℕ} {θ σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ)
    (l : Fin K → ℕ) (x : ℝ) :
    (fun γ : ℝ ↦
      harqShiftedGammaProdCDF (harqScale (harqScaledPower γ θ) σ ρ δ) l x -
        (∏ k : Fin K, (harqNormScale θ σ ρ δ k)⁻¹ ^ (1 + l k)) *
          harqAsymptoticIntegral l x * (γ ^ harqComponentOrder l)⁻¹) =o[atTop]
      (fun γ : ℝ ↦ (γ ^ harqComponentOrder l)⁻¹) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · set C := (∏ k : Fin K, (harqNormScale θ σ ρ δ k)⁻¹ ^ (1 + l k)) * harqAsymptoticIntegral l x
    have hlim := (tendsto_mul_pow_harqShiftedGammaProdCDF hθ hσ hρ hδ l x).sub_const C
    rw [sub_self] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    have hpow : γ ^ harqComponentOrder l ≠ 0 := (pow_pos hγ _).ne'
    field_simp [hpow]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ hinv
    exact absurd (inv_eq_zero.mp hinv) (pow_pos hγ _).ne'

/-- At `l = 0` and `1 ≤ x`, `γ ^ K * F_{A_0}(x) → (∏ k, ζ_k⁻¹) * 𝒢_K(x)` as `γ → ∞`. -/
theorem tendsto_mul_pow_harqShiftedGammaProdCDF_zero {K : ℕ} {θ σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ)
    {x : ℝ} (hx : 1 ≤ x) :
    Tendsto
      (fun γ : ℝ ↦
        γ ^ K * harqShiftedGammaProdCDF (harqScale (harqScaledPower γ θ) σ ρ δ) 0 x)
      atTop
      (𝓝 ((∏ k : Fin K, (harqNormScale θ σ ρ δ k)⁻¹) * harqRatePolynomial K x)) := by
  have h := tendsto_mul_pow_harqShiftedGammaProdCDF hθ hσ hρ hδ (0 : Fin K → ℕ) x
  simpa [harqComponentOrder_zero, harqAsymptoticIntegral_zero_eq_harqRatePolynomial K hx] using h

/-- High-SNR little-o expansion of the `l = 0` shifted-Gamma product CDF for `1 ≤ x`:
`F_{A_0}(x) - (∏ k, ζ_k⁻¹) * 𝒢_K(x) * γ^{-K} = o(γ^{-K})`. -/
theorem isLittleO_harqShiftedGammaProdCDF_zero_sub_harqRatePolynomial {K : ℕ} {θ σ : Fin K → ℝ}
    {ρ : ℝ} {δ : ℕ} (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ)
    {x : ℝ} (hx : 1 ≤ x) :
    (fun γ : ℝ ↦
      harqShiftedGammaProdCDF (harqScale (harqScaledPower γ θ) σ ρ δ) 0 x -
        (∏ k : Fin K, (harqNormScale θ σ ρ δ k)⁻¹) *
          harqRatePolynomial K x * (γ ^ K)⁻¹) =o[atTop]
      (fun γ : ℝ ↦ (γ ^ K)⁻¹) := by
  have h := isLittleO_harqShiftedGammaProdCDF_sub_leading hθ hσ hρ hδ (0 : Fin K → ℕ) x
  simpa [harqComponentOrder_zero, harqAsymptoticIntegral_zero_eq_harqRatePolynomial K hx] using h

/-- The typographically nested denominator factor `1 - (1 - harqCorrSq ρ δ k) ^ 2` contrasting with
the innovation variance factor `1 - harqCorrSq ρ δ k`. -/
def harqEquation25TypoDenom (ρ : ℝ) (δ k : ℕ) : ℝ :=
  1 - (1 - harqCorrSq ρ δ k) ^ 2

/-- Unfolds `harqEquation25TypoDenom`. -/
theorem harqEquation25TypoDenom_def (ρ : ℝ) (δ k : ℕ) :
    harqEquation25TypoDenom ρ δ k = 1 - (1 - harqCorrSq ρ δ k) ^ 2 := by
  rfl

/-- Concrete witness under valid paper parameters (`ρ = 1 / 2 ∈ (-1, 1)`, `δ = 1 ≥ 1`, round
`k = 0`) showing that `harqEquation25TypoDenom (1 / 2) 1 0 = 7 / 16` differs from the true
innovation variance factor `1 - harqCorrSq (1 / 2) 1 0 = 3 / 4`. -/
theorem harqEquation25TypoDenom_ne_one_sub_harqCorrSq :
    harqEquation25TypoDenom (1 / 2) 1 0 = 7 / 16 ∧
      1 - harqCorrSq (1 / 2) 1 0 = 3 / 4 ∧
      harqEquation25TypoDenom (1 / 2) 1 0 ≠ 1 - harqCorrSq (1 / 2) 1 0 := by
  rw [harqEquation25TypoDenom_def, harqCorrSq_def]
  norm_num

/-- On the genuine shifted-Gamma product CDF carrier `harqShiftedGammaProdCDF` with `K = 1`,
unit power allocation `θ = 1`, unit fading variance `σ = 1`, correlation `ρ = 1 / 2 ∈ (-1, 1)`,
delay `δ = 1`, and threshold `x = 2`, the scaled CDF `γ * F_{A_0}(2)` converges to the true
coefficient `4 / 3` and does not converge to the value `16 / 7` produced by the nested
denominator `harqEquation25TypoDenom`. -/
theorem not_tendsto_harqShiftedGammaProdCDF_equation25Typo :
    Tendsto
        (fun γ : ℝ ↦
          γ ^ 1 *
            harqShiftedGammaProdCDF
              (harqScale (harqScaledPower γ (fun _ : Fin 1 ↦ (1 : ℝ)))
                (fun _ : Fin 1 ↦ (1 : ℝ)) (1 / 2) 1) 0 2)
        atTop (𝓝 (4 / 3)) ∧
      ¬ Tendsto
        (fun γ : ℝ ↦
          γ ^ 1 *
            harqShiftedGammaProdCDF
              (harqScale (harqScaledPower γ (fun _ : Fin 1 ↦ (1 : ℝ)))
                (fun _ : Fin 1 ↦ (1 : ℝ)) (1 / 2) 1) 0 2)
        atTop
        (𝓝 ((∏ k : Fin 1, (harqEquation25TypoDenom (1 / 2) 1 k)⁻¹) *
          harqRatePolynomial 1 2)) := by
  have hθ : ∀ k : Fin 1, 0 < (1 : ℝ) := fun _ ↦ zero_lt_one
  have hσ : ∀ k : Fin 1, (1 : ℝ) ≠ 0 := fun _ ↦ one_ne_zero
  have hρ : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hδ : 1 ≤ 1 := le_rfl
  have hx : (1 : ℝ) ≤ 2 := by norm_num
  have hlim := tendsto_mul_pow_harqShiftedGammaProdCDF_zero (K := 1)
    (θ := fun _ ↦ 1) (σ := fun _ ↦ 1) hθ hσ hρ hδ hx
  have htrue :
      (∏ k : Fin 1, (harqNormScale (fun _ : Fin 1 ↦ (1 : ℝ))
        (fun _ : Fin 1 ↦ (1 : ℝ)) (1 / 2) 1 k)⁻¹) * harqRatePolynomial 1 2 = 4 / 3 := by
    rw [Fin.prod_univ_one, harqNormScale_def, harqCorrSq_def, harqRatePolynomial_one_round]
    norm_num
  have htypo :
      (∏ k : Fin 1, (harqEquation25TypoDenom (1 / 2) 1 k)⁻¹) *
        harqRatePolynomial 1 2 = 16 / 7 := by
    rw [Fin.prod_univ_one, harqEquation25TypoDenom_def, harqCorrSq_def,
      harqRatePolynomial_one_round]
    norm_num
  rw [htrue] at hlim
  refine ⟨hlim, fun hbad ↦ ?_⟩
  rw [htypo] at hbad
  have heq : (4 / 3 : ℝ) = 16 / 7 := tendsto_nhds_unique hlim hbad
  norm_num at heq

/-! ### Section IV-A.4: Asymptotic Negligibility of Non-Zero Mixture Components (`l ≠ 0`) -/

private theorem sum_pos_of_ne_zero {K : ℕ} {l : Fin K → ℕ} (hl : l ≠ 0) :
    1 ≤ ∑ k : Fin K, l k := by
  obtain ⟨k, hk⟩ : ∃ k : Fin K, l k ≠ 0 := by
    by_contra h
    push Not at h
    exact hl (funext h)
  have hle : l k ≤ ∑ j : Fin K, l j :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (l j)) (Finset.mem_univ k)
  omega

/-- For any non-zero multi-index `l ≠ 0` and threshold `1 < x`, the ratio `F_{A_l}(x) / F_{A_0}(x)`
tends to `0` as `γ → ∞`. -/
theorem tendsto_harqShiftedGammaProdCDF_div_zero {K : ℕ} {θ σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ)
    {l : Fin K → ℕ} (hl : l ≠ 0) {x : ℝ} (hx : 1 < x) :
    Tendsto
      (fun γ : ℝ ↦
        harqShiftedGammaProdCDF (harqScale (harqScaledPower γ θ) σ ρ δ) l x /
          harqShiftedGammaProdCDF (harqScale (harqScaledPower γ θ) σ ρ δ) 0 x)
      atTop (𝓝 0) := by
  set ζ := harqNormScale θ σ ρ δ
  have hζ : ∀ k, 0 < ζ k := fun k ↦ harqNormScale_pos (hθ k) (hσ k) hρ hδ
  set C_l := (∏ k : Fin K, (ζ k)⁻¹ ^ (1 + l k)) * harqAsymptoticIntegral l x
  set C_0 := (∏ k : Fin K, (ζ k)⁻¹) * harqRatePolynomial K x
  have hC0_pos : 0 < C_0 := by
    refine mul_pos (Finset.prod_pos fun k _ ↦ inv_pos.mpr (hζ k)) (harqRatePolynomial_pos K hx)
  have hnum := tendsto_mul_pow_harqShiftedGammaProdCDF hθ hσ hρ hδ l x
  have hden := tendsto_mul_pow_harqShiftedGammaProdCDF_zero hθ hσ hρ hδ hx.le
  have hdiv : Tendsto
      (fun γ : ℝ ↦
        (γ ^ harqComponentOrder l *
          harqShiftedGammaProdCDF (harqScale (harqScaledPower γ θ) σ ρ δ) l x) /
        (γ ^ K *
          harqShiftedGammaProdCDF (harqScale (harqScaledPower γ θ) σ ρ δ) 0 x))
      atTop (𝓝 (C_l / C_0)) :=
    hnum.div hden hC0_pos.ne'
  have hsum_pos : 1 ≤ ∑ k : Fin K, l k := sum_pos_of_ne_zero hl
  have hinv : Tendsto (fun γ : ℝ ↦ (γ ^ (∑ k : Fin K, l k))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega))
  have hmul := hdiv.mul hinv
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  rw [harqComponentOrder_def, pow_add]
  have hγK : γ ^ K ≠ 0 := (pow_pos hγ K).ne'
  have hγL : γ ^ (∑ k : Fin K, l k) ≠ 0 := (pow_pos hγ _).ne'
  field_simp [hγK, hγL]

private theorem harqShiftedGammaProdCDF_zero_pos_of_gt {K : ℕ} {θ σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ)
    {x : ℝ} (hx : 1 < x) {γ : ℝ}
    (hγ : max 0 (x * ∑ k : Fin K, (harqNormScale θ σ ρ δ k)⁻¹) < γ) :
    0 < harqShiftedGammaProdCDF (harqScale (harqScaledPower γ θ) σ ρ δ) 0 x := by
  set ζ := harqNormScale θ σ ρ δ
  have hζ : ∀ k, 0 < ζ k := fun k ↦ harqNormScale_pos (hθ k) (hσ k) hρ hδ
  set M := x * ∑ k : Fin K, (ζ k)⁻¹
  have hγ0 : 0 < γ := (le_max_left 0 M).trans_lt hγ
  have hγM : M < γ := (le_max_right 0 M).trans_lt hγ
  have hscale : harqScale (harqScaledPower γ θ) σ ρ δ = fun k ↦ γ * ζ k :=
    funext (harqScale_harqScaledPower γ θ σ ρ δ)
  rw [hscale]
  have hge := harqShiftedGammaProdCDF_scaled_ge hγ0 hζ (0 : Fin K → ℕ) x
  rw [harqComponentOrder_zero,
    harqAsymptoticIntegral_zero_eq_harqRatePolynomial K hx.le] at hge
  have h1 : 0 < ∏ k : Fin K, (ζ k)⁻¹ ^ (1 + (0 : Fin K → ℕ) k) :=
    Finset.prod_pos fun k _ ↦ pow_pos (inv_pos.mpr (hζ k)) _
  have h2 : 0 < harqRatePolynomial K x := harqRatePolynomial_pos K hx
  have h3 : 0 < 1 - M * γ⁻¹ := by
    rw [sub_pos, mul_inv_lt_iff₀ hγ0, one_mul]
    exact hγM
  have h4 : 0 < (γ ^ K)⁻¹ := inv_pos.mpr (pow_pos hγ0 K)
  exact (mul_pos (mul_pos (mul_pos h1 h2) h3) h4).trans_le hge

/-- Little-o asymptotic negligibility of non-zero mixture components: for `l ≠ 0` and `1 < x`,
`F_{A_l}(x) = o(F_{A_0}(x))` as `γ → ∞`. -/
theorem isLittleO_harqShiftedGammaProdCDF_of_ne_zero {K : ℕ} {θ σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ)
    {l : Fin K → ℕ} (hl : l ≠ 0) {x : ℝ} (hx : 1 < x) :
    (fun γ : ℝ ↦ harqShiftedGammaProdCDF (harqScale (harqScaledPower γ θ) σ ρ δ) l x) =o[atTop]
      (fun γ : ℝ ↦ harqShiftedGammaProdCDF (harqScale (harqScaledPower γ θ) σ ρ δ) 0 x) :=
  Asymptotics.isLittleO_of_tendsto'
    (by
      filter_upwards [eventually_gt_atTop
        (max 0 (x * ∑ k : Fin K, (harqNormScale θ σ ρ δ k)⁻¹))] with γ hγ hzero
      exact absurd hzero (harqShiftedGammaProdCDF_zero_pos_of_gt hθ hσ hρ hδ hx hγ).ne')
    (tendsto_harqShiftedGammaProdCDF_div_zero hθ hσ hρ hδ hl hx)

/-! ### Section IV-A.5: Uniform Tail Bound, Mixture CDF Asymptotics, and Decoupled Outage -/

/-- Uniform high-SNR tail bound across all non-zero multi-indices `l ≠ 0`: for `1 ≤ x` and
`γ ≥ max 1 (x * ∑ k, ζ_k⁻¹)`, every non-zero component `F_{A_l}(x)` is bounded by the
`l`-independent quantity `(∏ k, ζ_k⁻¹) * 𝒢_K(x) * (x * ∑ k, ζ_k⁻¹) * γ⁻¹ * γ^{-K}`. -/
theorem harqShiftedGammaProdCDF_le_uniform_of_ne_zero {K : ℕ} {θ σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ)
    {l : Fin K → ℕ} (hl : l ≠ 0) {x : ℝ} (hx : 1 ≤ x) {γ : ℝ}
    (hγ : max 1 (x * ∑ k : Fin K, (harqNormScale θ σ ρ δ k)⁻¹) ≤ γ) :
    harqShiftedGammaProdCDF (harqScale (harqScaledPower γ θ) σ ρ δ) l x ≤
      (∏ k : Fin K, (harqNormScale θ σ ρ δ k)⁻¹) * harqRatePolynomial K x *
        (x * ∑ k : Fin K, (harqNormScale θ σ ρ δ k)⁻¹) * γ⁻¹ * (γ ^ K)⁻¹ := by
  set ζ := harqNormScale θ σ ρ δ
  have hζ : ∀ k, 0 < ζ k := fun k ↦ harqNormScale_pos (hθ k) (hσ k) hρ hδ
  set M := x * ∑ k : Fin K, (ζ k)⁻¹
  have hγ1 : 1 ≤ γ := (le_max_left 1 M).trans hγ
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ1
  have hγM : M ≤ γ := (le_max_right 1 M).trans hγ
  have hscale : harqScale (harqScaledPower γ θ) σ ρ δ = fun k ↦ γ * ζ k :=
    funext (harqScale_harqScaledPower γ θ σ ρ δ)
  rw [hscale]
  have h1 := harqShiftedGammaProdCDF_scaled_le hγ0 hζ l x
  have h2 := harqAsymptoticIntegral_le_pow_mul_zero l x
  rw [harqAsymptoticIntegral_zero_eq_harqRatePolynomial K hx] at h2
  have hpref_nn : 0 ≤ ∏ k : Fin K, (ζ k)⁻¹ ^ (1 + l k) :=
    Finset.prod_nonneg fun k _ ↦ pow_nonneg (inv_nonneg.mpr (hζ k).le) _
  have hpow_nn : 0 ≤ (γ ^ harqComponentOrder l)⁻¹ :=
    inv_nonneg.mpr (pow_nonneg hγ0.le _)
  have h3 : harqShiftedGammaProdCDF (fun k ↦ γ * ζ k) l x ≤
      (∏ k : Fin K, (ζ k)⁻¹ ^ (1 + l k)) *
        (x ^ (∑ k : Fin K, l k) * harqRatePolynomial K x) *
        (γ ^ harqComponentOrder l)⁻¹ :=
    h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hpref_nn) hpow_nn)
  have hfactor :
      (∏ k : Fin K, (ζ k)⁻¹ ^ (1 + l k)) *
        (x ^ (∑ k : Fin K, l k) * harqRatePolynomial K x) *
        (γ ^ harqComponentOrder l)⁻¹ =
      ((∏ k : Fin K, (ζ k)⁻¹) * harqRatePolynomial K x * (γ ^ K)⁻¹) *
        ∏ k : Fin K, (x * (ζ k)⁻¹ * γ⁻¹) ^ l k := by
    have hprod_ζ : (∏ k : Fin K, (ζ k)⁻¹ ^ (1 + l k)) =
        (∏ k : Fin K, (ζ k)⁻¹) * ∏ k : Fin K, (ζ k)⁻¹ ^ l k := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [pow_add, pow_one]
    have hprod_rhs : (∏ k : Fin K, (x * (ζ k)⁻¹ * γ⁻¹) ^ l k) =
        x ^ (∑ k : Fin K, l k) * (∏ k : Fin K, (ζ k)⁻¹ ^ l k) *
          (γ ^ (∑ k : Fin K, l k))⁻¹ := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Finset.prod_pow_eq_pow_sum, inv_pow]
    rw [hprod_ζ, hprod_rhs, harqComponentOrder_def, pow_add, mul_inv]
    ring
  rw [hfactor] at h3
  have hprod_le : (∏ k : Fin K, (x * (ζ k)⁻¹ * γ⁻¹) ^ l k) ≤ M * γ⁻¹ := by
    have hle_M : (∏ k : Fin K, (x * (ζ k)⁻¹ * γ⁻¹) ^ l k) ≤ (M * γ⁻¹) ^ (∑ k : Fin K, l k) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀
        (fun k _ ↦ pow_nonneg (by have := hζ k; positivity) _)
        (fun k _ ↦ pow_le_pow_left₀ (by have := hζ k; positivity) ?_ _)
      dsimp [M]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hx))
        (inv_nonneg.mpr hγ0.le)
      exact Finset.single_le_sum (fun j _ ↦ inv_nonneg.mpr (hζ j).le) (Finset.mem_univ k)
    have hM_nn : 0 ≤ M * γ⁻¹ := by
      dsimp [M]
      refine mul_nonneg (mul_nonneg (zero_le_one.trans hx) ?_) (inv_nonneg.mpr hγ0.le)
      exact Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (hζ k).le
    have hM_le_one : M * γ⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hγ0, one_mul]
      exact hγM
    have hsum_ne : (∑ k : Fin K, l k) ≠ 0 := by
      have := sum_pos_of_ne_zero hl
      omega
    exact hle_M.trans (pow_le_of_le_one hM_nn hM_le_one hsum_ne)
  have hbase_nn : 0 ≤ (∏ k : Fin K, (ζ k)⁻¹) * harqRatePolynomial K x * (γ ^ K)⁻¹ := by
    refine mul_nonneg (mul_nonneg ?_ (harqRatePolynomial_nonneg K hx))
      (inv_nonneg.mpr (pow_nonneg hγ0.le K))
    exact Finset.prod_nonneg fun k _ ↦ inv_nonneg.mpr (hζ k).le
  calc harqShiftedGammaProdCDF (fun k ↦ γ * ζ k) l x
      ≤ ((∏ k : Fin K, (ζ k)⁻¹) * harqRatePolynomial K x * (γ ^ K)⁻¹) * (M * γ⁻¹) :=
        h3.trans (mul_le_mul_of_nonneg_left hprod_le hbase_nn)
    _ = (∏ k : Fin K, (ζ k)⁻¹) * harqRatePolynomial K x * M * γ⁻¹ * (γ ^ K)⁻¹ := by
        ring

/-- High-SNR bound on the difference between the full mixture CDF `F_G(x)` and its leading `l = 0`
component `W_0 * F_{A_0}(x)`:
`F_G(x) - W_0 * F_{A_0}(x) = o(γ^{-K})` as `γ → ∞` for `1 ≤ K` and `1 ≤ x`. -/
theorem isLittleO_harqProductGainCDF_sub_weight_zero_pow {K : ℕ} {θ σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    (hK : 1 ≤ K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ)
    {x : ℝ} (hx : 1 ≤ x) :
    (fun γ : ℝ ↦
      harqProductGainCDF (harqScaledPower γ θ) σ ρ δ x -
        harqWeight ρ δ (0 : Fin K → ℕ) *
          harqShiftedGammaProdCDF (harqScale (harqScaledPower γ θ) σ ρ δ) 0 x) =o[atTop]
      (fun γ : ℝ ↦ (γ ^ K)⁻¹) := by
  classical
  set ζ := harqNormScale θ σ ρ δ
  have hζ : ∀ k, 0 < ζ k := fun k ↦ harqNormScale_pos (hθ k) (hσ k) hρ hδ
  set M := x * ∑ k : Fin K, (ζ k)⁻¹
  set A := (∏ k : Fin K, (ζ k)⁻¹) * harqRatePolynomial K x * M
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hupper : Tendsto (fun γ : ℝ ↦ A * γ⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := A)).mul tendsto_inv_atTop_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
      have hP : ∀ k, 0 < harqScaledPower γ θ k := fun k ↦ by
        rw [harqScaledPower_apply]
        exact mul_pos hγ (hθ k)
      have hsum := summable_harqWeight_mul_harqShiftedGammaProdCDF hP hσ hρ hδ x
      have hle : harqWeight ρ δ (0 : Fin K → ℕ) *
          harqShiftedGammaProdCDF (harqScale (harqScaledPower γ θ) σ ρ δ) 0 x ≤
          harqProductGainCDF (harqScaledPower γ θ) σ ρ δ x := by
        rw [harqProductGainCDF_eq_tsum hK hP hσ hρ hδ x]
        exact hsum.le_tsum (0 : Fin K → ℕ) fun l _ ↦
          mul_nonneg (harqWeight_nonneg hρ hδ l) (harqShiftedGammaProdCDF_nonneg _ l x)
      exact div_nonneg (sub_nonneg.mpr hle) (inv_nonneg.mpr (pow_nonneg hγ.le K))
    · filter_upwards [eventually_ge_atTop (max 1 M)] with γ hγ
      have hγ1 : 1 ≤ γ := (le_max_left 1 M).trans hγ
      have hγ0 : 0 < γ := zero_lt_one.trans_le hγ1
      have hP : ∀ k, 0 < harqScaledPower γ θ k := fun k ↦ by
        rw [harqScaledPower_apply]
        exact mul_pos hγ0 (hθ k)
      have hsum := summable_harqWeight_mul_harqShiftedGammaProdCDF hP hσ hρ hδ x
      set f : (Fin K → ℕ) → ℝ := fun l ↦
        harqWeight ρ δ l *
          harqShiftedGammaProdCDF (harqScale (harqScaledPower γ θ) σ ρ δ) l x
      have hdiff :
          harqProductGainCDF (harqScaledPower γ θ) σ ρ δ x - f 0 =
            ∑' l : Fin K → ℕ, ({0}ᶜ : Set (Fin K → ℕ)).indicator f l := by
        rw [harqProductGainCDF_eq_tsum hK hP hσ hρ hδ x,
          ← hsum.sum_add_tsum_compl (s := {0}), Finset.sum_singleton,
          add_sub_cancel_left, Finset.coe_singleton]
        exact tsum_subtype ({0}ᶜ : Set (Fin K → ℕ)) f
      have hA_nn : 0 ≤ A * γ⁻¹ * (γ ^ K)⁻¹ := by
        dsimp [A, M]
        refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ (harqRatePolynomial_nonneg K hx))
          ?_) (inv_nonneg.mpr hγ0.le)) (inv_nonneg.mpr (pow_nonneg hγ0.le K))
        · exact Finset.prod_nonneg fun k _ ↦ inv_nonneg.mpr (hζ k).le
        · refine mul_nonneg (zero_le_one.trans hx) ?_
          exact Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (hζ k).le
      have htsum_le :
          (∑' l : Fin K → ℕ, ({0}ᶜ : Set (Fin K → ℕ)).indicator f l) ≤
            A * γ⁻¹ * (γ ^ K)⁻¹ := by
        calc (∑' l : Fin K → ℕ, ({0}ᶜ : Set (Fin K → ℕ)).indicator f l)
            ≤ ∑' l : Fin K → ℕ, harqWeight ρ δ l * (A * γ⁻¹ * (γ ^ K)⁻¹) := by
              refine Summable.tsum_le_tsum (fun l ↦ ?_) (hsum.indicator ({0}ᶜ))
                ((summable_harqWeight hρ hδ).mul_right _)
              by_cases hl : l = 0
              · rw [indicator_of_notMem (by simp [hl]) f]
                exact mul_nonneg (harqWeight_nonneg hρ hδ l) hA_nn
              · rw [indicator_of_mem (by simp [hl]) f]
                exact mul_le_mul_of_nonneg_left
                  (harqShiftedGammaProdCDF_le_uniform_of_ne_zero hθ hσ hρ hδ hl hx hγ)
                  (harqWeight_nonneg hρ hδ l)
          _ = (∑' l : Fin K → ℕ, harqWeight ρ δ l) * (A * γ⁻¹ * (γ ^ K)⁻¹) := tsum_mul_right
          _ = A * γ⁻¹ * (γ ^ K)⁻¹ := by rw [tsum_harqWeight hρ hδ, one_mul]
      rw [hdiff]
      have hγK : (γ ^ K)⁻¹ ≠ 0 := inv_ne_zero (pow_pos hγ0 K).ne'
      calc (∑' l : Fin K → ℕ, ({0}ᶜ : Set (Fin K → ℕ)).indicator f l) / (γ ^ K)⁻¹
          ≤ (A * γ⁻¹ * (γ ^ K)⁻¹) / (γ ^ K)⁻¹ :=
            div_le_div_of_nonneg_right htsum_le (inv_nonneg.mpr (pow_nonneg hγ0.le K))
        _ = A * γ⁻¹ := mul_div_cancel_right₀ (A * γ⁻¹) hγK
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ hinv
    exact absurd (inv_eq_zero.mp hinv) (pow_pos hγ K).ne'

/-- High-SNR asymptotic equivalence of the mixture CDF `F_G(x)` and its `l = 0` term: for `1 ≤ K`
and `1 < x`, `F_G(x) - W_0 * F_{A_0}(x) = o(W_0 * F_{A_0}(x))` as `γ → ∞`. -/
theorem isLittleO_harqProductGainCDF_sub_weight_zero_mul {K : ℕ} {θ σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    (hK : 1 ≤ K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ)
    {x : ℝ} (hx : 1 < x) :
    (fun γ : ℝ ↦
      harqProductGainCDF (harqScaledPower γ θ) σ ρ δ x -
        harqWeight ρ δ (0 : Fin K → ℕ) *
          harqShiftedGammaProdCDF (harqScale (harqScaledPower γ θ) σ ρ δ) 0 x) =o[atTop]
      (fun γ : ℝ ↦
        harqWeight ρ δ (0 : Fin K → ℕ) *
          harqShiftedGammaProdCDF (harqScale (harqScaledPower γ θ) σ ρ δ) 0 x) := by
  have hnum := (isLittleO_harqProductGainCDF_sub_weight_zero_pow hK hθ hσ hρ hδ
    hx.le).tendsto_div_nhds_zero
  set C_0 := harqWeight ρ δ (0 : Fin K → ℕ) *
    ((∏ k : Fin K, (harqNormScale θ σ ρ δ k)⁻¹) * harqRatePolynomial K x)
  have hC0_pos : 0 < C_0 := by
    refine mul_pos (harqWeight_zero_pos hρ hδ) (mul_pos ?_ (harqRatePolynomial_pos K hx))
    exact Finset.prod_pos fun k _ ↦ inv_pos.mpr (harqNormScale_pos (hθ k) (hσ k) hρ hδ)
  have hden : Tendsto
      (fun γ : ℝ ↦
        harqWeight ρ δ (0 : Fin K → ℕ) *
          (γ ^ K *
            harqShiftedGammaProdCDF (harqScale (harqScaledPower γ θ) σ ρ δ) 0 x))
      atTop (𝓝 C_0) :=
    tendsto_const_nhds.mul (tendsto_mul_pow_harqShiftedGammaProdCDF_zero hθ hσ hρ hδ hx.le)
  have hdiv := hnum.div hden hC0_pos.ne'
  rw [zero_div] at hdiv
  refine Asymptotics.isLittleO_of_tendsto' ?_ (hdiv.congr' ?_)
  · filter_upwards [eventually_gt_atTop
      (max 0 (x * ∑ k : Fin K, (harqNormScale θ σ ρ δ k)⁻¹))] with γ hγ hzero
    have hpos := mul_pos (harqWeight_zero_pos (K := K) hρ hδ)
      (harqShiftedGammaProdCDF_zero_pos_of_gt hθ hσ hρ hδ hx hγ)
    exact absurd hzero hpos.ne'
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    dsimp only [Pi.div_apply]
    have hpow : γ ^ K ≠ 0 := (pow_pos hγ K).ne'
    field_simp [hpow]

/-- Ratio form of the high-SNR mixture CDF reduction: for `1 ≤ K` and `1 < x`,
`F_G(x) / (W_0 * F_{A_0}(x)) → 1` as `γ → ∞`. -/
theorem tendsto_harqProductGainCDF_div_weight_zero_mul {K : ℕ} {θ σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    (hK : 1 ≤ K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ)
    {x : ℝ} (hx : 1 < x) :
    Tendsto
      (fun γ : ℝ ↦
        harqProductGainCDF (harqScaledPower γ θ) σ ρ δ x /
          (harqWeight ρ δ (0 : Fin K → ℕ) *
            harqShiftedGammaProdCDF (harqScale (harqScaledPower γ θ) σ ρ δ) 0 x))
      atTop (𝓝 1) := by
  have h0 := (isLittleO_harqProductGainCDF_sub_weight_zero_mul hK hθ hσ hρ hδ
    hx).tendsto_div_nhds_zero
  have h1 := h0.add_const (1 : ℝ)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop
    (max 0 (x * ∑ k : Fin K, (harqNormScale θ σ ρ δ k)⁻¹))] with γ hγ
  have hden_ne :
      harqWeight ρ δ (0 : Fin K → ℕ) *
        harqShiftedGammaProdCDF (harqScale (harqScaledPower γ θ) σ ρ δ) 0 x ≠ 0 :=
    (mul_pos (harqWeight_zero_pos hρ hδ)
      (harqShiftedGammaProdCDF_zero_pos_of_gt hθ hσ hρ hδ hx hγ)).ne'
  rw [sub_div, div_self hden_ne, sub_add_cancel]

/-- Algebraic factorization bridging the `l = 0` leading coefficient `W_0 * ∏ k, ζ_k⁻¹` to the
time-correlation loss factor `ℓ(ρ, K)` and the per-round mean SNR product `∏ k, (θ_k σ_k²)`. -/
theorem harqWeight_zero_mul_prod_inv_harqNormScale {K : ℕ} (θ σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) :
    harqWeight ρ δ (0 : Fin K → ℕ) * ∏ k : Fin K, (harqNormScale θ σ ρ δ k)⁻¹ =
      (harqCorrLossFactor K ρ δ * ∏ k : Fin K, (θ k * (σ k) ^ 2))⁻¹ := by
  rw [harqWeight_zero, harqSuccessWeight_def, harqCorrLossFactor_def, Finset.prod_inv_distrib,
    ← mul_inv, mul_assoc, ← Finset.prod_mul_distrib]
  congr 2
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [harqNormScale_def]
  ring

/-- Closed-form high-SNR asymptotic expansion of the mixture CDF `F_G(x)`: for `1 ≤ K` and `1 ≤ x`,
`F_G(x) - (ℓ(ρ, K) * ∏ k, (θ_k σ_k²))⁻¹ * 𝒢_K(x) * γ^{-K} = o(γ^{-K})` as `γ → ∞`. -/
theorem isLittleO_harqProductGainCDF_sub_asymptotic {K : ℕ} {θ σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    (hK : 1 ≤ K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ)
    {x : ℝ} (hx : 1 ≤ x) :
    (fun γ : ℝ ↦
      harqProductGainCDF (harqScaledPower γ θ) σ ρ δ x -
        (harqCorrLossFactor K ρ δ * ∏ k : Fin K, (θ k * (σ k) ^ 2))⁻¹ *
          harqRatePolynomial K x * (γ ^ K)⁻¹) =o[atTop]
      (fun γ : ℝ ↦ (γ ^ K)⁻¹) := by
  have h1 := isLittleO_harqProductGainCDF_sub_weight_zero_pow hK hθ hσ hρ hδ hx
  have h2 := (isLittleO_harqShiftedGammaProdCDF_zero_sub_harqRatePolynomial hθ hσ hρ hδ
    hx).const_mul_left (harqWeight ρ δ (0 : Fin K → ℕ))
  have hsum := h1.add h2
  refine hsum.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  refine Eventually.of_forall fun γ ↦ ?_
  rw [← harqWeight_zero_mul_prod_inv_harqNormScale θ σ ρ δ]
  ring

/-- Under linear transmit power scaling `P = harqScaledPower γ θ`, the decoupled asymptotic outage
probability `harqAsymptoticOutageProb` equals the leading `γ^{-K}` coefficient multiplied by
`𝒢_K(2 ^ R) * γ^{-K}`. -/
theorem harqAsymptoticOutageProb_scaled_eq {K : ℕ} (γ : ℝ)
    (θ σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (R : ℝ) :
    harqAsymptoticOutageProb (harqScaledPower γ θ) σ ρ δ R =
      (harqCorrLossFactor K ρ δ * ∏ k : Fin K, (θ k * (σ k) ^ 2))⁻¹ *
        harqRatePolynomial K ((2 : ℝ) ^ R) * (γ ^ K)⁻¹ := by
  rw [harqAsymptoticOutageProb_def, harqPowerProduct_harqScaledPower, harqPowerProduct_def,
    mul_assoc (γ ^ K), ← Finset.prod_mul_distrib, mul_inv, mul_inv]
  ring

/-- High-SNR asymptotic accuracy of `harqAsymptoticOutageProb`: for `1 ≤ K` and `0 ≤ R`,
`p_{out, K} - p_{out_asy, K} = o(γ^{-K})` as `γ → ∞`. -/
theorem isLittleO_harqOutageProb_sub_harqAsymptoticOutageProb {K : ℕ} {θ σ : Fin K → ℝ}
    {ρ : ℝ} {δ : ℕ} (hK : 1 ≤ K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1)
    (hδ : 1 ≤ δ) {R : ℝ} (hR : 0 ≤ R) :
    (fun γ : ℝ ↦
      harqOutageProb (harqScaledPower γ θ) σ ρ δ R -
        harqAsymptoticOutageProb (harqScaledPower γ θ) σ ρ δ R) =o[atTop]
      (fun γ : ℝ ↦ (γ ^ K)⁻¹) := by
  have hx : 1 ≤ (2 : ℝ) ^ R := Real.one_le_rpow (by norm_num) hR
  have h := isLittleO_harqProductGainCDF_sub_asymptotic hK hθ hσ hρ hδ hx
  refine h.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  have hP : ∀ k, 0 < harqScaledPower γ θ k := fun k ↦ by
    rw [harqScaledPower_apply]
    exact mul_pos hγ (hθ k)
  rw [harqOutageProb_eq_productGainCDF hK hP hσ hρ hδ R,
    harqAsymptoticOutageProb_scaled_eq γ θ σ ρ δ R]

/-- Ratio form of the high-SNR asymptotic outage theorem: for `1 ≤ K` and positive target rate
`0 < R`, `p_{out, K} / p_{out_asy, K} → 1` as `γ → ∞`. -/
theorem tendsto_harqOutageProb_div_harqAsymptoticOutageProb {K : ℕ} {θ σ : Fin K → ℝ}
    {ρ : ℝ} {δ : ℕ} (hK : 1 ≤ K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1)
    (hδ : 1 ≤ δ) {R : ℝ} (hR : 0 < R) :
    Tendsto
      (fun γ : ℝ ↦
        harqOutageProb (harqScaledPower γ θ) σ ρ δ R /
          harqAsymptoticOutageProb (harqScaledPower γ θ) σ ρ δ R)
      atTop (𝓝 1) := by
  have hx : 1 < (2 : ℝ) ^ R := Real.one_lt_rpow (by norm_num) hR
  set C := (harqCorrLossFactor K ρ δ * ∏ k : Fin K, (θ k * (σ k) ^ 2))⁻¹ *
    harqRatePolynomial K ((2 : ℝ) ^ R)
  have hC_pos : 0 < C := by
    refine mul_pos (inv_pos.mpr (mul_pos (harqCorrLossFactor_pos K hρ hδ) ?_))
      (harqRatePolynomial_pos K hx)
    exact Finset.prod_pos fun k _ ↦ mul_pos (hθ k) (sq_pos_of_ne_zero (hσ k))
  have ho := (isLittleO_harqOutageProb_sub_harqAsymptoticOutageProb hK hθ hσ hρ hδ
    hR.le).tendsto_div_nhds_zero
  have hmul := (ho.mul_const C⁻¹).add_const (1 : ℝ)
  rw [zero_mul, zero_add] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  have hasy : harqAsymptoticOutageProb (harqScaledPower γ θ) σ ρ δ R = C * (γ ^ K)⁻¹ :=
    harqAsymptoticOutageProb_scaled_eq γ θ σ ρ δ R
  have hγK : (γ ^ K)⁻¹ ≠ 0 := inv_ne_zero (pow_pos hγ K).ne'
  have hasy_ne : harqAsymptoticOutageProb (harqScaledPower γ θ) σ ρ δ R ≠ 0 := by
    rw [hasy]
    exact mul_ne_zero hC_pos.ne' hγK
  have hdiv :
      (harqOutageProb (harqScaledPower γ θ) σ ρ δ R -
        harqAsymptoticOutageProb (harqScaledPower γ θ) σ ρ δ R) / (γ ^ K)⁻¹ * C⁻¹ =
      (harqOutageProb (harqScaledPower γ θ) σ ρ δ R -
        harqAsymptoticOutageProb (harqScaledPower γ θ) σ ρ δ R) /
        harqAsymptoticOutageProb (harqScaledPower γ θ) σ ρ δ R := by
    rw [hasy, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [hdiv, sub_div, div_self hasy_ne, sub_add_cancel]

/-! ### Section IV-B: Effect of Transmission Rate -/

/-- The derivative of `R ↦ 𝒢_{m + 1}(2 ^ R)` with respect to the target transmission rate `R` is
`ln 2 * (R * ln 2) ^ m / m! * 2 ^ R`. -/
theorem hasDerivAt_harqRatePolynomial_two_rpow (m : ℕ) (R : ℝ) :
    HasDerivAt (fun r : ℝ ↦ harqRatePolynomial (m + 1) ((2 : ℝ) ^ r))
      (Real.log 2 * (R * Real.log 2) ^ m / (m.factorial : ℝ) * (2 : ℝ) ^ R) R := by
  have h2R : 0 < (2 : ℝ) ^ R := Real.rpow_pos_of_pos (by norm_num) R
  have h1 := hasDerivAt_harqRatePolynomial m h2R
  have h2 := (hasDerivAt_id R).const_rpow (by norm_num : (0 : ℝ) < 2)
  have hcomp := h1.comp R h2
  refine hcomp.congr_deriv ?_
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), id_eq, mul_pow]
  ring

/-- For `0 ≤ R`, the rate derivative `d/dR 𝒢_{m + 1}(2 ^ R)` is nonnegative. -/
theorem deriv_harqRatePolynomial_two_rpow_nonneg (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ Real.log 2 * (R * Real.log 2) ^ m / (m.factorial : ℝ) * (2 : ℝ) ^ R := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h2R : 0 ≤ (2 : ℝ) ^ R := Real.rpow_nonneg (by norm_num) R
  have hfac : 0 ≤ (m.factorial : ℝ) := Nat.cast_nonneg _
  positivity

end Papers.arxiv_2209_12975
