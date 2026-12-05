module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cardone, Alex Dytso, Cynthia Rush,
   "Entropic CLT for Order Statistics", arXiv:2205.04621 (v1), https://arxiv.org/abs/2205.04621.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04621.Defs
public import TauCeti.Probability.Distributions.OrderStatistic.Basic

import PaperLib.Probability.Distributions.BetaMarchalArbel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection

/-!
# Beta Concentration, Order-Statistic Moments, and Local Quantile Calculus

This module establishes the Beta moment identities, uniform order-statistic concentration bounds,
and local C^2 quantile calculus needed for the analysis of the quantile-error and log-density
terms in `arXiv:2205.04621v1` (*Entropic CLT for Order Statistics* by Martina Cardone,
Alex Dytso, and Cynthia Rush). All proofs use only standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2205.04621».integral_id_betaMeasure_orderStat`,
  `Papers.«arxiv-2205.04621».variance_id_betaMeasure_orderStat`,
  `Papers.«arxiv-2205.04621».not_eq_Mean_and_variance_Uk_paper`,
  `Papers.«arxiv-2205.04621».integral_orderStatistic_uniformMeasure`,
  `Papers.«arxiv-2205.04621».variance_orderStatistic_uniformMeasure`: mean and variance of uniform
  order statistics and disproof of the literal variance denominator in `eq:Mean_and_variance_Uk`.
- `Papers.«arxiv-2205.04621».betaMeasure_compl_Icc_le`,
  `Papers.«arxiv-2205.04621».betaMeasure_orderStat_compl_Icc_le`,
  `Papers.«arxiv-2205.04621».hasLaw_orderStatistic_uniformMeasure_compl_Icc_le`: two-sided tail
  concentration bounds via Marchal--Arbel sub-Gaussianity (`lem:UBPAC`).
- `Papers.«arxiv-2205.04621».nullSingletonClass_of_withDensity`,
  `Papers.«arxiv-2205.04621».cdf_hasDerivAt_of_regular`,
  `Papers.«arxiv-2205.04621».exists_regular_quantile_interval`,
  `Papers.«arxiv-2205.04621».quantile_taylor_second_order_bound`,
  `Papers.«arxiv-2205.04621».log_density_quantile_mvt_bound`: local regularity of `cdf μ` and
  `μ.quantile` under `HasRegularQuantileDensity μ f p`, together with Taylor and MVT bounds.

## Source correspondence

Corresponds to `ISIT_2021_Extended_v4.tex` (`arXiv:2205.04621v1`):
- `eq:Mean_and_variance_Uk` (line 163): `integral_id_betaMeasure_orderStat`,
  `variance_id_betaMeasure_orderStat`, `not_eq_Mean_and_variance_Uk_paper`,
  `integral_orderStatistic_uniformMeasure`, `variance_orderStatistic_uniformMeasure`.
- `lem:UBPAC`, `eq:Adef`, and Appendix `app:UBPAC` (lines 825--830, 1104--1156):
  `betaMeasure_compl_Icc_le`, `betaMeasure_orderStat_compl_Icc_le`,
  `hasLaw_orderStatistic_uniformMeasure_compl_Icc_le`.
- Local `C^2` quantile calculus (`lem:term_T2`, `lem:Log_Term_bound`, lines 902--931):
  `nullSingletonClass_of_withDensity`, `cdf_hasDerivAt_of_regular`,
  `exists_regular_quantile_interval`, `quantile_taylor_second_order_bound`,
  `log_density_quantile_mvt_bound`.

## Source formalization notes

In `eq:Mean_and_variance_Uk` (`ISIT_2021_Extended_v4.tex:163`), the stated variance denominator
`(n + 1)(n + 2)^2` swaps the exponents of `(n + 1)` and `(n + 2)` relative to the true Beta
variance `k (n + 1 - k) / ((n + 1)^2 (n + 2))`; `not_eq_Mean_and_variance_Uk_paper` exhibits the
discrepancy at `n = 1`, `k = 1` (`1 / 12 ≠ 1 / 18`), and `variance_id_betaMeasure_orderStat`
formalizes the sharp identity.
-/

public section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Interval NNReal ProbabilityTheory

namespace Papers.arxiv_2205_04621

/-! ### Uniform order-statistic Beta mean, variance, and source formalization note -/

/-- Exact mean `k / (n + 1)` of `Beta(k, n + 1 - k)` for `1 ≤ k ≤ n`. -/
theorem integral_id_betaMeasure_orderStat {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∫ u : ℝ, u ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) = (k : ℝ) / ((n : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := by
    have : 0 < n + 1 - k := by omega
    positivity
  rw [integral_id_betaMeasure hk_pos hnk_pos, Nat.cast_sub (by omega : k ≤ n + 1)]
  push_cast
  ring

/-- Exact variance `k (n + 1 - k) / ((n + 1)^2 (n + 2))` of `Beta(k, n + 1 - k)` for
`1 ≤ k ≤ n`. -/
theorem variance_id_betaMeasure_orderStat {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Var[id; betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)] =
      (k : ℝ) * ((n : ℝ) + 1 - (k : ℝ)) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := by
    have : 0 < n + 1 - k := by omega
    positivity
  rw [variance_id_betaMeasure hk_pos hnk_pos, Nat.cast_sub (by omega : k ≤ n + 1)]
  push_cast
  ring

/-- Disproof of the literal variance formula in `eq:Mean_and_variance_Uk` at `n = 1, k = 1`:
the true variance is `1 / 12`, whereas the paper's formula evaluates to `1 / 18`. -/
theorem not_eq_Mean_and_variance_Uk_paper :
    Var[id; betaMeasure (1 : ℝ) ((1 + 1 - 1 : ℕ) : ℝ)] ≠
      (1 : ℝ) * ((1 : ℝ) + 1 - 1) / (((1 : ℝ) + 1) * ((1 : ℝ) + 2) ^ 2) := by
  have hv := variance_id_betaMeasure_orderStat (n := 1) (k := 1) le_rfl le_rfl
  rw [show (1 + 1 - 1 : ℕ) = 1 from rfl, Nat.cast_one] at hv ⊢
  rw [hv]
  norm_num

/-- Mean of the `k`-th order statistic (0-indexed) of `n` i.i.d. `Uniform(0, 1)` variables. -/
theorem integral_orderStatistic_uniformMeasure {n : ℕ} (k : Fin n) :
    ∫ x, orderStatistic k x ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) =
      ((k : ℝ) + 1) / ((n : ℝ) + 1) := by
  have hm : AEMeasurable (orderStatistic k : (Fin n → ℝ) → ℝ)
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) :=
    (measurable_orderStatistic k).aemeasurable
  have him : ∫ u : ℝ, u ∂((Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).map
      (orderStatistic k)) =
      ∫ x, orderStatistic k x ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) :=
    integral_map hm aestronglyMeasurable_id
  rw [← him, map_orderStatistic_pi_uniformMeasure]
  have hk1 : 1 ≤ (k : ℕ) + 1 := Nat.succ_pos _
  have hkn : (k : ℕ) + 1 ≤ n := k.isLt
  have h := integral_id_betaMeasure_orderStat hk1 hkn
  have hc1 : (((k : ℕ) + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hc2 : ((n + 1 - ((k : ℕ) + 1) : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
    rw [Nat.cast_sub (by omega : (k : ℕ) + 1 ≤ n + 1)]
    push_cast
    ring
  rw [hc1, hc2] at h
  exact h

/-- Variance of the `k`-th order statistic (0-indexed) of `n` i.i.d. `Uniform(0, 1)` variables. -/
theorem variance_orderStatistic_uniformMeasure {n : ℕ} (k : Fin n) :
    Var[orderStatistic k; Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1] =
      ((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ)) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) := by
  have hlaw : HasLaw (orderStatistic k : (Fin n → ℝ) → ℝ)
      (betaMeasure ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ)))
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) :=
    ⟨(measurable_orderStatistic k).aemeasurable, map_orderStatistic_pi_uniformMeasure k⟩
  rw [hlaw.variance_eq]
  have hk1 : 1 ≤ (k : ℕ) + 1 := Nat.succ_pos _
  have hkn : (k : ℕ) + 1 ≤ n := k.isLt
  have h := variance_id_betaMeasure_orderStat hk1 hkn
  have hc1 : (((k : ℕ) + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hc2 : ((n + 1 - ((k : ℕ) + 1) : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
    rw [Nat.cast_sub (by omega : (k : ℕ) + 1 ≤ n + 1)]
    push_cast
    ring
  rw [hc1, hc2] at h
  rw [h]
  ring

/-! ### Two-sided Beta concentration bounds (`lem:UBPAC`) -/

/-- General two-sided sub-Gaussian concentration bound around an arbitrary center `p` for
`betaMeasure α β` (`α, β > 0`). -/
theorem betaMeasure_compl_Icc_le {α β p ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (_hε : 0 ≤ ε)
    (hpε : |p - α / (α + β)| ≤ ε) :
    (betaMeasure α β).real (Icc (p - ε) (p + ε))ᶜ ≤
      2 * Real.exp (-2 * (α + β + 1) * (ε - |p - α / (α + β)|) ^ 2) := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  set μ := α / (α + β)
  set δ := ε - |p - μ|
  have hδ : 0 ≤ δ := sub_nonneg.mpr hpε
  have hsub : (Icc (p - ε) (p + ε))ᶜ ⊆ {x : ℝ | δ ≤ |x - μ|} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_ofPred_eq] at hx ⊢
    rcases hx with hx | hx
    · exact (by dsimp [δ]; linarith [le_abs_self (p - μ)] : δ ≤ μ - x).trans
        (abs_sub_comm x μ ▸ le_abs_self (μ - x))
    · exact (by dsimp [δ]; linarith [neg_le_abs (p - μ)] : δ ≤ x - μ).trans (le_abs_self (x - μ))
  exact (measureReal_mono hsub).trans (measureReal_abs_sub_mean_ge_le_of_betaMeasure hα hβ hδ)

/-- Moment generating function bound for centered `Beta(α, β)` random variables:
`∫ x, exp (t * (x - α / (α + β))) ∂(betaMeasure α β) ≤ exp (t ^ 2 / (8 * (α + β + 1)))`. -/
theorem mgf_sub_mean_betaMeasure_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    ∫ x : ℝ, Real.exp (t * (x - α / (α + β))) ∂betaMeasure α β ≤
      Real.exp (t ^ 2 / (8 * (α + β + 1))) := by
  have h1 := (hasSubgaussianMGF_betaMeasure hα hβ).mgf_le t
  rw [coe_betaSubgaussianProxy (by positivity)] at h1
  refine h1.trans_eq (Real.exp_eq_exp.mpr ?_)
  field_simp
  ring

/-- Exact Beta concentration bound corresponding to `lem:UBPAC` for `Beta(k, n + 1 - k)` when
`1 ≤ k ≤ n`, `p ∈ (0, 1)`, `k ≤ (n + 1) * p`, and `p - k / (n + 1) < ε`. -/
theorem betaMeasure_orderStat_compl_Icc_le {n k : ℕ} {p ε : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (_hp0 : 0 < p) (_hp1 : p < 1)
    (hkp : (k : ℝ) ≤ (n + 1 : ℝ) * p) (hε : p - (k : ℝ) / ((n : ℝ) + 1) < ε) :
    (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).real (Icc (p - ε) (p + ε))ᶜ ≤
      2 * Real.exp (-2 * ((n : ℝ) + 2) * (ε - (p - (k : ℝ) / ((n : ℝ) + 1))) ^ 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := by
    have : 0 < n + 1 - k := by omega
    positivity
  have hsum : (k : ℝ) + ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : k ≤ n + 1)]
    push_cast
    ring
  have hmean : (k : ℝ) / ((k : ℝ) + ((n + 1 - k : ℕ) : ℝ)) = (k : ℝ) / ((n : ℝ) + 1) := by
    rw [hsum]
  have hkp' : (k : ℝ) / ((n : ℝ) + 1) ≤ p :=
    (div_le_iff₀ (by positivity)).mpr (by linarith [hkp])
  have hdiff_nn : 0 ≤ p - (k : ℝ) / ((n : ℝ) + 1) := sub_nonneg.mpr hkp'
  have habs : |p - (k : ℝ) / ((k : ℝ) + ((n + 1 - k : ℕ) : ℝ))| =
      p - (k : ℝ) / ((n : ℝ) + 1) := by
    rw [hmean, abs_of_nonneg hdiff_nn]
  have hε_nn : 0 ≤ ε := le_trans hdiff_nn hε.le
  have hpε : |p - (k : ℝ) / ((k : ℝ) + ((n + 1 - k : ℕ) : ℝ))| ≤ ε := by
    rw [habs]
    exact hε.le
  have hmain := betaMeasure_compl_Icc_le hk_pos hnk_pos hε_nn hpε
  rw [habs, hsum] at hmain
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 from by ring] at hmain
  exact hmain

/-- `HasLaw` / `iIndepFun` order-statistic form of `lem:UBPAC` for `n` i.i.d. `Uniform(0, 1)`
random variables. -/
theorem hasLaw_orderStatistic_uniformMeasure_compl_Icc_le {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P)
    (k : Fin n) {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hkp : (k : ℝ) + 1 ≤ (n + 1 : ℝ) * p)
    (hε : p - ((k : ℝ) + 1) / ((n : ℝ) + 1) < ε) :
    P.real {ω | orderStatistic k (fun i ↦ X i ω) ∉ Icc (p - ε) (p + ε)} ≤
      2 * Real.exp (-2 * ((n : ℝ) + 2) * (ε - (p - ((k : ℝ) + 1) / ((n : ℝ) + 1))) ^ 2) := by
  have hos := hasLaw_orderStatistic_iid_uniformMeasure hindep hlaw k
  have hset : {ω | orderStatistic k (fun i ↦ X i ω) ∉ Icc (p - ε) (p + ε)} =
      {ω | (fun ω ↦ orderStatistic k fun i ↦ X i ω) ω ∈ (Icc (p - ε) (p + ε))ᶜ} := rfl
  rw [hset, hos.measureReal_eq (p := fun x ↦ x ∈ (Icc (p - ε) (p + ε))ᶜ)
    measurableSet_Icc.compl]
  have hk1 : 1 ≤ (k : ℕ) + 1 := Nat.succ_pos _
  have hkn : (k : ℕ) + 1 ≤ n := k.isLt
  have hc1 : (((k : ℕ) + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hc2 : ((n + 1 - ((k : ℕ) + 1) : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
    rw [Nat.cast_sub (by omega : (k : ℕ) + 1 ≤ n + 1)]
    push_cast
    ring
  have hbeta := betaMeasure_orderStat_compl_Icc_le hk1 hkn hp0 hp1
    (by rw [hc1]; exact hkp) (by rw [hc1]; exact hε)
  rw [hc1, hc2] at hbeta
  exact hbeta

/-! ### Local `C^2` quantile calculus under `HasRegularQuantileDensity` -/

/-- Any measure on `ℝ` presented as Lebesgue measure with a real-valued density has no atoms. -/
theorem nullSingletonClass_of_withDensity {f : ℝ → ℝ} (_hf_nn : ∀ x, 0 ≤ f x) (μ : Measure ℝ)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) : NullSingletonClass μ := by
  subst hμ
  infer_instance

/-- On an open interval around `μ.quantile p`, a regular density is strictly positive and
differentiable, and `cdf μ` has derivative `f` and is strictly increasing. -/
theorem cdf_hasDerivAt_of_regular {μ : Measure ℝ} {f : ℝ → ℝ} {p : ℝ}
    (hreg : HasRegularQuantileDensity μ f p) :
    ∃ a b : ℝ, a < μ.quantile p ∧ μ.quantile p < b ∧
      (∀ x ∈ Ioo a b, 0 < f x ∧ DifferentiableAt ℝ f x ∧ HasDerivAt (cdf μ) (f x) x) ∧
      StrictMonoOn (cdf μ) (Ioo a b) := by
  let _ : IsProbabilityMeasure μ := hreg.isProb
  set q := μ.quantile p
  have hfq_pos : 0 < f q :=
    lt_of_le_of_ne (hreg.density_nonneg q) hreg.density_quantile_ne_zero.symm
  obtain ⟨s, hs_nhds, hs_diff⟩ := hreg.differentiable_near_quantile
  have hfq_cont : ContinuousAt f q := (hs_diff q (mem_of_mem_nhds hs_nhds)).continuousAt
  have hpos_nhds : {x : ℝ | 0 < f x} ∈ nhds q := hfq_cont.preimage_mem_nhds (Ioi_mem_nhds hfq_pos)
  obtain ⟨a, b, hq_mem, hab_sub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (Filter.inter_mem hs_nhds hpos_nhds)
  have hpos_on : ∀ x ∈ Ioo a b, 0 < f x := fun x hx ↦ (hab_sub hx).2
  have hdiff_on : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x := fun x hx ↦ hs_diff x (hab_sub hx).1
  have hcont_on : ContinuousOn f (Ioo a b) :=
    continuousOn_of_forall_continuousAt fun x hx ↦ (hdiff_on x hx).continuousAt
  have hcdf_eq : ∀ x ∈ Ioo a b, cdf μ x = cdf μ q + ∫ t in q..x, f t := by
    intro x hx
    rcases le_or_gt q x with hqx | hxq
    · have huIcc : uIcc q x ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hq_mem hx
      have hIcc : Icc q x ⊆ Ioo a b := by simpa [uIcc_of_le hqx] using huIcc
      have hint_Icc : IntegrableOn f (Icc q x) volume :=
        (hcont_on.mono hIcc).integrableOn_Icc
      have hint_Ioc : IntegrableOn f (Ioc q x) volume :=
        hint_Icc.mono_set Ioc_subset_Icc_self
      have hnn : 0 ≤ᵐ[volume.restrict (Ioc q x)] f :=
        ae_of_all _ hreg.density_nonneg
      have hreal : μ.real (Ioc q x) = ∫ t in Ioc q x, f t := by
        rw [hreg.withDensity_eq, Measure.real, withDensity_apply _ measurableSet_Ioc,
          ← ofReal_integral_eq_lintegral_ofReal hint_Ioc hnn,
          ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
      rw [intervalIntegral.integral_of_le hqx, ← hreal, Measure.measureReal_Ioc_eq_cdf_sub μ hqx]
      ring
    · have huIcc : uIcc x q ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hx hq_mem
      have hIcc : Icc x q ⊆ Ioo a b := by simpa [uIcc_of_le hxq.le] using huIcc
      have hint_Icc : IntegrableOn f (Icc x q) volume :=
        (hcont_on.mono hIcc).integrableOn_Icc
      have hint_Ioc : IntegrableOn f (Ioc x q) volume :=
        hint_Icc.mono_set Ioc_subset_Icc_self
      have hnn : 0 ≤ᵐ[volume.restrict (Ioc x q)] f :=
        ae_of_all _ hreg.density_nonneg
      have hreal : μ.real (Ioc x q) = ∫ t in Ioc x q, f t := by
        rw [hreg.withDensity_eq, Measure.real, withDensity_apply _ measurableSet_Ioc,
          ← ofReal_integral_eq_lintegral_ofReal hint_Ioc hnn,
          ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
      rw [intervalIntegral.integral_symm x q, intervalIntegral.integral_of_le hxq.le,
        ← hreal, Measure.measureReal_Ioc_eq_cdf_sub μ hxq.le]
      ring
  have hhasDeriv : ∀ x ∈ Ioo a b, HasDerivAt (cdf μ) (f x) x := by
    intro x hx
    have hint : IntervalIntegrable f volume q x :=
      (hcont_on.mono (ordConnected_Ioo.uIcc_subset hq_mem hx)).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter f (nhds x) volume :=
      hcont_on.stronglyMeasurableAtFilter isOpen_Ioo x hx
    have hd_int : HasDerivAt (fun u ↦ cdf μ q + ∫ t in q..u, f t) (f x) x := by
      simpa using (intervalIntegral.integral_hasDerivAt_right hint hsm
        (hdiff_on x hx).continuousAt).const_add (cdf μ q)
    exact hd_int.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hcdf_eq)
  have hstrict : StrictMonoOn (cdf μ) (Ioo a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo a b)
      (continuousOn_of_forall_continuousAt fun x hx ↦ (hhasDeriv x hx).continuousAt) ?_
    intro x hx
    rw [interior_Ioo] at hx
    rw [(hhasDeriv x hx).deriv]
    exact hpos_on x hx
  exact ⟨a, b, hq_mem.1, hq_mem.2,
    fun x hx ↦ ⟨hpos_on x hx, hdiff_on x hx, hhasDeriv x hx⟩, hstrict⟩

/-- Under `HasRegularQuantileDensity μ f p` (`0 < p < 1`), there is a symmetric closed interval
`[p - δ, p + δ] ⊆ (0, 1)` on which `f (μ.quantile t) > 0`, `μ.quantile` is twice differentiable
with first derivative `1 / f (μ.quantile t)`, `(log ∘ f ∘ μ.quantile)'` is
`f'(μ.quantile t) / (f(μ.quantile t))^2`, and both derivative quotients are bounded above. -/
theorem exists_regular_quantile_interval {μ : Measure ℝ} {f : ℝ → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hreg : HasRegularQuantileDensity μ f p) :
    ∃ δ > 0, Icc (p - δ) (p + δ) ⊆ Ioo 0 1 ∧
      (∀ t ∈ Icc (p - δ) (p + δ), 0 < f (μ.quantile t) ∧ cdf μ (μ.quantile t) = t ∧
        HasDerivAt μ.quantile (1 / f (μ.quantile t)) t ∧
        HasDerivAt (fun u ↦ 1 / f (μ.quantile u))
          (-deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 3) t ∧
        HasDerivAt (fun u ↦ Real.log (f (μ.quantile u)))
          (deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 2) t) ∧
      BddAbove ((fun t ↦ |deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 3|) ''
        Icc (p - δ) (p + δ)) ∧
      BddAbove ((fun u ↦ |deriv f (μ.quantile u) / (f (μ.quantile u)) ^ 2|) ''
        Icc (p - δ) (p + δ)) := by
  let _ : IsProbabilityMeasure μ := hreg.isProb
  let _ : NullSingletonClass μ := nullSingletonClass_of_withDensity hreg.density_nonneg μ
    hreg.withDensity_eq
  obtain ⟨a, b, haq, hqb, hloc, hstrict⟩ := cdf_hasDerivAt_of_regular hreg
  set q := μ.quantile p
  set a' := (a + q) / 2
  set b' := (q + b) / 2
  have ha'_mem : a' ∈ Ioo a b := ⟨by dsimp [a']; linarith, by dsimp [a']; linarith⟩
  have hb'_mem : b' ∈ Ioo a b := ⟨by dsimp [b']; linarith, by dsimp [b']; linarith⟩
  have hq_mem : q ∈ Ioo a b := ⟨haq, hqb⟩
  have hcdf_q : cdf μ q = p := Measure.cdf_quantile_of_noAtoms μ hp0 hp1
  have ha'p : cdf μ a' < p := hcdf_q ▸ hstrict ha'_mem hq_mem (by dsimp [a']; linarith)
  have hpb' : p < cdf μ b' := hcdf_q ▸ hstrict hq_mem hb'_mem (by dsimp [b']; linarith)
  have hIoo_sub : Ioo (cdf μ a') (cdf μ b') ⊆ Ioo 0 1 := fun t ht ↦
    ⟨(cdf_nonneg μ a').trans_lt ht.1, ht.2.trans_le (cdf_le_one μ b')⟩
  have hq_in : ∀ t ∈ Ioo (cdf μ a') (cdf μ b'), μ.quantile t ∈ Ioo a b := by
    intro t ht
    have ht01 := hIoo_sub ht
    have h1 : a' < μ.quantile t := (Measure.lt_quantile_iff μ ht01.1 ht01.2).2 ht.1
    have h2 : μ.quantile t < b' := by
      by_contra hle
      have hcdf_t : cdf μ (μ.quantile t) = t :=
        Measure.cdf_quantile_of_noAtoms μ ht01.1 ht01.2
      have hmono := monotone_cdf μ (not_lt.mp hle)
      rw [hcdf_t] at hmono
      exact absurd (hmono.trans_lt ht.2) (lt_irrefl _)
    exact ⟨ha'_mem.1.trans h1, h2.trans hb'_mem.2⟩
  have hq_cont : ∀ t ∈ Ioo (cdf μ a') (cdf μ b'), ContinuousAt μ.quantile t := by
    intro t ht
    have ht01 := hIoo_sub ht
    have hqt_mem : μ.quantile t ∈ Ioo a b := hq_in t ht
    have hcdf_qt : cdf μ (μ.quantile t) = t :=
      Measure.cdf_quantile_of_noAtoms μ ht01.1 ht01.2
    refine tendsto_order.2 ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · have huc : cdf μ u < t := (Measure.lt_quantile_iff μ ht01.1 ht01.2).1 hu
      have hmem : Ioo (max 0 (cdf μ u)) 1 ∈ nhds t :=
        isOpen_Ioo.mem_nhds ⟨max_lt ht01.1 huc, ht01.2⟩
      filter_upwards [hmem] with s hs
      exact (Measure.lt_quantile_iff μ ((le_max_left _ _).trans_lt hs.1) hs.2).2
        ((le_max_right _ _).trans_lt hs.1)
    · set v' := (μ.quantile t + min v b) / 2
      have hq_lt_v' : μ.quantile t < v' := by
        dsimp [v']
        linarith [lt_min hv hqt_mem.2]
      have hv'_lt_v : v' < v := by
        dsimp [v']
        linarith [lt_min hv hqt_mem.2, min_le_left v b]
      have hv'_mem : v' ∈ Ioo a b :=
        ⟨hqt_mem.1.trans hq_lt_v',
          by dsimp [v']; linarith [min_le_right v b, hqt_mem.2]⟩
      have htv' : t < cdf μ v' := hcdf_qt ▸ hstrict hqt_mem hv'_mem hq_lt_v'
      have hmem : Ioo 0 (cdf μ v') ∈ nhds t := isOpen_Ioo.mem_nhds ⟨ht01.1, htv'⟩
      filter_upwards [hmem] with s hs
      have hs1 : s < 1 := hs.2.trans_le (cdf_le_one μ v')
      have hqs_lt_v' : μ.quantile s < v' := by
        by_contra hle
        have hmono := monotone_cdf μ (not_lt.mp hle)
        rw [Measure.cdf_quantile_of_noAtoms μ hs.1 hs1] at hmono
        exact absurd (hmono.trans_lt hs.2) (lt_irrefl _)
      exact hqs_lt_v'.trans hv'_lt_v
  have hderiv_on : ∀ t ∈ Ioo (cdf μ a') (cdf μ b'),
      0 < f (μ.quantile t) ∧ cdf μ (μ.quantile t) = t ∧
        HasDerivAt μ.quantile (1 / f (μ.quantile t)) t ∧
        HasDerivAt (fun u ↦ 1 / f (μ.quantile u))
          (-deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 3) t ∧
        HasDerivAt (fun u ↦ Real.log (f (μ.quantile u)))
          (deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 2) t := by
    intro t ht
    have ht01 := hIoo_sub ht
    have hqt_mem := hq_in t ht
    obtain ⟨hf_pos, hf_diff, hcdf_deriv⟩ := hloc (μ.quantile t) hqt_mem
    have hcdf_qt : cdf μ (μ.quantile t) = t :=
      Measure.cdf_quantile_of_noAtoms μ ht01.1 ht01.2
    have hcdf_eq_nhds : ∀ᶠ y in nhds t, cdf μ (μ.quantile y) = y := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
      have hy01 := hIoo_sub hy
      exact Measure.cdf_quantile_of_noAtoms μ hy01.1 hy01.2
    have hq_deriv : HasDerivAt μ.quantile (1 / f (μ.quantile t)) t := by
      simpa only [one_div] using
        hcdf_deriv.of_local_left_inverse (hq_cont t ht) hf_pos.ne' hcdf_eq_nhds
    have hfq_deriv : HasDerivAt (fun u ↦ f (μ.quantile u))
        (deriv f (μ.quantile t) * (1 / f (μ.quantile t))) t :=
      (hf_diff.hasDerivAt).comp t hq_deriv
    have hinv_deriv : HasDerivAt (fun u ↦ 1 / f (μ.quantile u))
        (-deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 3) t := by
      have h1 : HasDerivAt (fun u ↦ (f (μ.quantile u))⁻¹)
          (-deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 3) t := by
        refine (hfq_deriv.inv hf_pos.ne').congr_deriv ?_
        field_simp [hf_pos.ne']
      simpa only [one_div] using h1
    have hlog_deriv : HasDerivAt (fun u ↦ Real.log (f (μ.quantile u)))
        (deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 2) t := by
      refine (hfq_deriv.log hf_pos.ne').congr_deriv ?_
      field_simp [hf_pos.ne']
    exact ⟨hf_pos, hcdf_qt, hq_deriv, hinv_deriv, hlog_deriv⟩
  have hp_mem : p ∈ Ioo (cdf μ a') (cdf μ b') := ⟨ha'p, hpb'⟩
  have hfq_pos : 0 < f q := (hloc q hq_mem).1
  have hcont_f_p : ContinuousAt (fun u ↦ f (μ.quantile u)) p :=
    (hloc q hq_mem).2.1.continuousAt.comp (hq_cont p hp_mem)
  have hlow_nhds : ∀ᶠ u in nhds p, f q / 2 < f (μ.quantile u) :=
    hcont_f_p.eventually (eventually_gt_nhds (by linarith))
  have hder_nhds : ∀ᶠ u in nhds p, deriv f (μ.quantile u) ∈ Metric.ball (deriv f q) 1 :=
    hreg.continuousAt_deriv_quantile.eventually (Metric.ball_mem_nhds _ zero_lt_one)
  have hopen_nhds : Ioo (cdf μ a') (cdf μ b') ∈ nhds p := isOpen_Ioo.mem_nhds hp_mem
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hopen_nhds (Filter.inter_mem hlow_nhds hder_nhds))
  refine ⟨r / 2, by positivity, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hball : t ∈ Metric.ball p r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    exact hIoo_sub (hr_sub hball).1
  · intro t ht
    have hball : t ∈ Metric.ball p r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    exact hderiv_on t (hr_sub hball).1
  · refine ⟨(|deriv f q| + 1) / (f q / 2) ^ 3, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    have hball : t ∈ Metric.ball p r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    obtain ⟨_, hft_low, hft_der⟩ := hr_sub hball
    simp only [Set.mem_ofPred_eq] at hft_low
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, Real.dist_eq] at hft_der
    have hnum : |deriv f (μ.quantile t)| ≤ |deriv f q| + 1 := by
      have htri : |deriv f (μ.quantile t)| ≤
          |deriv f (μ.quantile t) - deriv f q| + |deriv f q| := by
        simpa [sub_add_cancel] using abs_add_le (deriv f (μ.quantile t) - deriv f q) (deriv f q)
      linarith
    have hden_pos : 0 < (f q / 2) ^ 3 := by positivity
    have hden_le : (f q / 2) ^ 3 ≤ (f (μ.quantile t)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hft_low.le 3
    dsimp only
    rw [abs_div, abs_of_pos (pow_pos (by linarith : 0 < f (μ.quantile t)) 3)]
    exact div_le_div₀ (by positivity) hnum hden_pos hden_le
  · refine ⟨(|deriv f q| + 1) / (f q / 2) ^ 2, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    have hball : t ∈ Metric.ball p r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    obtain ⟨_, hft_low, hft_der⟩ := hr_sub hball
    simp only [Set.mem_ofPred_eq] at hft_low
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, Real.dist_eq] at hft_der
    have hnum : |deriv f (μ.quantile t)| ≤ |deriv f q| + 1 := by
      have htri : |deriv f (μ.quantile t)| ≤
          |deriv f (μ.quantile t) - deriv f q| + |deriv f q| := by
        simpa [sub_add_cancel] using abs_add_le (deriv f (μ.quantile t) - deriv f q) (deriv f q)
      linarith
    have hden_pos : 0 < (f q / 2) ^ 2 := by positivity
    have hden_le : (f q / 2) ^ 2 ≤ (f (μ.quantile t)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hft_low.le 2
    dsimp only
    rw [abs_div, abs_of_pos (pow_pos (by linarith : 0 < f (μ.quantile t)) 2)]
    exact div_le_div₀ (by positivity) hnum hden_pos hden_le

/-- Second-order Taylor remainder bound on `[p - ε, p + ε]` from a uniform bound `M` on `g''`. -/
theorem quantile_taylor_second_order_bound {g g' g'' : ℝ → ℝ} {p ε M t : ℝ}
    (hg : ∀ s ∈ Icc (p - ε) (p + ε), HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Icc (p - ε) (p + ε), HasDerivAt g' (g'' s) s)
    (hM : ∀ s ∈ Icc (p - ε) (p + ε), |g'' s| ≤ M)
    (ht : t ∈ Icc (p - ε) (p + ε)) :
    |g t - g p - g' p * (t - p)| ≤ M / 2 * (t - p) ^ 2 := by
  have hε : 0 ≤ ε := by linarith [ht.1, ht.2]
  have hp : p ∈ Icc (p - ε) (p + ε) := ⟨by linarith, by linarith⟩
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM p hp)
  have hmvt : ∀ s ∈ Icc (p - ε) (p + ε), |g' s - g' p| ≤ M * |s - p| := by
    intro s hs
    have h := (convex_Icc (p - ε) (p + ε)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hg' u hu).hasDerivWithinAt)
      (fun u hu ↦ by simpa [Real.norm_eq_abs] using hM u hu) hp hs
    simpa [Real.norm_eq_abs] using h
  have hcont_g' : ContinuousOn (fun s ↦ g' s - g' p) (Icc (p - ε) (p + ε)) :=
    (continuousOn_of_forall_continuousAt fun s hs ↦ (hg' s hs).continuousAt).sub
      continuousOn_const
  have hint : IntervalIntegrable (fun s ↦ g' s - g' p) volume p t :=
    (hcont_g'.mono (ordConnected_Icc.uIcc_subset hp ht)).intervalIntegrable
  have hftc : ∫ s in p..t, (g' s - g' p) = g t - g p - g' p * (t - p) := by
    have hderiv : ∀ s ∈ uIcc p t,
        HasDerivAt (fun x ↦ g x - g' p * x) (g' s - g' p) s := fun s hs ↦ by
      have hs' := ordConnected_Icc.uIcc_subset hp ht hs
      have h1 := (hg s hs').fun_sub ((hasDerivAt_id s).const_mul (g' p))
      simpa using h1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    linarith
  rw [← hftc]
  have hbound_ae : ∀ᵐ s ∂volume.restrict (Ι p t),
      ‖g' s - g' p‖ ≤ M * |s - p| := by
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ ?_
    have hs_Icc : s ∈ Icc (p - ε) (p + ε) :=
      ordConnected_Icc.uIcc_subset hp ht (uIoc_subset_uIcc hs)
    simpa [Real.norm_eq_abs] using hmvt s hs_Icc
  have hcont_rhs : Continuous (fun s ↦ M * |s - p|) :=
    continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))
  have hint_rhs : IntervalIntegrable (fun s ↦ M * |s - p|) volume p t :=
    hcont_rhs.intervalIntegrable p t
  have hnorm_le : |∫ s in p..t, (g' s - g' p)| ≤ |∫ s in p..t, M * (|s - p|)| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_abs_of_norm_le hbound_ae hint_rhs
  refine hnorm_le.trans_eq ?_
  rcases le_or_gt p t with hpt | htp
  · have hcongr : ∫ s in p..t, M * |s - p| = ∫ s in p..t, M * (s - p) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hpt] at hs
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
    have hd : ∀ s ∈ uIcc p t, HasDerivAt (fun x ↦ M / 2 * (x - p) ^ 2) (M * (s - p)) s := by
      intro s _
      have h1 : HasDerivAt (fun x ↦ x - p) 1 s := (hasDerivAt_id s).sub_const p
      have h2 : HasDerivAt (fun x ↦ M / 2 * (x - p) ^ 2) (M * (s - p)) s := by
        refine ((h1.pow 2).const_mul (M / 2)).congr_deriv ?_
        norm_num
        ring
      exact h2
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable p t)
    rw [hcongr, hval]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero]
    exact abs_of_nonneg (by positivity)
  · have hcongr : ∫ s in t..p, M * |s - p| = ∫ s in t..p, M * (p - s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le htp.le] at hs
      rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
      ring
    have hd : ∀ s ∈ uIcc t p,
        HasDerivAt (fun x ↦ -(M / 2 * (p - x) ^ 2)) (M * (p - s)) s := by
      intro s _
      have h1 : HasDerivAt (fun x ↦ p - x) (-1) s := (hasDerivAt_id s).const_sub p
      have h2 : HasDerivAt (fun x ↦ -(M / 2 * (p - x) ^ 2)) (M * (p - s)) s := by
        refine (((h1.pow 2).const_mul (M / 2)).neg).congr_deriv ?_
        norm_num
        ring
      exact h2
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable t p)
    rw [intervalIntegral.integral_symm t p, abs_neg, hcongr, hval]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      neg_zero, zero_sub, neg_neg]
    have hsq : (p - t) ^ 2 = (t - p) ^ 2 := by ring
    rw [hsq]
    exact abs_of_nonneg (by positivity)

/-- First-order mean value bound on `[p - ε, p + ε]` from a uniform bound `M` on `h'`. -/
theorem log_density_quantile_mvt_bound {h h' : ℝ → ℝ} {p ε M u : ℝ}
    (hh : ∀ x ∈ Icc (p - ε) (p + ε), HasDerivAt h (h' x) x)
    (hM : ∀ x ∈ Icc (p - ε) (p + ε), |h' x| ≤ M)
    (hu : u ∈ Icc (p - ε) (p + ε)) :
    |h u - h p| ≤ M * |u - p| := by
  have hε : 0 ≤ ε := by linarith [hu.1, hu.2]
  have hp : p ∈ Icc (p - ε) (p + ε) := ⟨by linarith, by linarith⟩
  have hbound := (convex_Icc (p - ε) (p + ε)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hh x hx).hasDerivWithinAt)
    (fun x hx ↦ by simpa [Real.norm_eq_abs] using hM x hx) hp hu
  simpa [Real.norm_eq_abs] using hbound

end Papers.arxiv_2205_04621
