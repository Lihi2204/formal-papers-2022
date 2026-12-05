module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustin G. Nogales, "Consistency of the
   Bayes Estimator of a Regression Curve", arXiv:2207.09573, https://arxiv.org/abs/2207.09573.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.DoobConsistency
public import Papers.arxiv_2207_09573.Appendix
public import Papers.arxiv_2207_09573.Consistency

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Kernel.CondDistrib
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Source Discrepancy 4: Closed-Form Beta Posterior Predictive Formula in Example 2

Formalization of the genuine-carrier counterexample and sharp repaired closed-form Beta
posterior predictive formula for Section 4, Example 2
(`main.tex`, lines 345–364) of Agustin G. Nogales,
*Consistency of the Bayes Estimator of a Regression Curve* (`arXiv:2207.09573`).

## Main results

* `Papers.arxiv_2207_09573.repairedEx2Est_eq_condDistrib`: exact Beta-conjugate posterior
  predictive conditional probability $P(X_2 = \mathrm{true} \mid X_1 = k_1)$ for all $n \ge 0$,
  all $k' \in (\mathrm{Bool} \times \mathrm{Bool})^n$, and both
  $k_1 \in \{\mathrm{false}, \mathrm{true}\}$.
* `Papers.arxiv_2207_09573.discrepancy4_counterexample`: at $n = 0$, the exact posterior
  predictive probability equals $2 / 3$ for both $k_1 = \mathrm{false}$ and $k_1 = \mathrm{true}$,
  whereas the source formula gives $1 / 3$ and $1 / 4$.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2207_09573

section Discrepancy4

/-- Likelihood weight `f_θ(k₁, k₂)` of Example 2 on `Bool × Bool`. -/
def ex2CoinWeight (θ : ℝ) (k₁ k₂ : Bool) : ℝ :=
  match k₁, k₂ with
  | _, false => θ * (1 - θ)
  | false, true => (1 - θ) ^ 2
  | true, true => θ ^ 2

private lemma ex2CoinWeight_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (k₁ k₂ : Bool) :
    0 < ex2CoinWeight θ k₁ k₂ := by
  cases k₁ <;> cases k₂ <;> simp only [ex2CoinWeight] <;> nlinarith

private lemma ex2CoinWeight_sum_eq_one (θ : ℝ) :
    ∑ p : Bool × Bool, ex2CoinWeight θ p.1 p.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp [ex2CoinWeight]
  ring

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (t : Finset ι) (μ : ι → Measure α) (s : Set α) :
    (∑ i ∈ t, μ i) s = ∑ i ∈ t, μ i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

/-- Sampling Markov kernel of Example 2 parameterized by `θ : Set.Ioo (0 : ℝ) 1`. -/
noncomputable def ex2CoinKernel : Kernel (Set.Ioo (0 : ℝ) 1) (Bool × Bool) where
  toFun θ := ∑ p : Bool × Bool, ENNReal.ofReal (ex2CoinWeight θ.1 p.1 p.2) • Measure.dirac p
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    simp only [measure_finset_sum_apply, smul_apply, smul_eq_mul]
    refine Finset.measurable_sum Finset.univ fun p _ ↦ Measurable.mul ?_ measurable_const
    refine Measurable.ennreal_ofReal ?_
    rcases p with ⟨k₁, k₂⟩
    cases k₁ <;> cases k₂ <;> simp only [ex2CoinWeight] <;> fun_prop

instance instIsMarkovKernelEx2CoinKernel : IsMarkovKernel ex2CoinKernel := by
  refine ⟨fun θ ↦ ⟨?_⟩⟩
  simp only [ex2CoinKernel, Kernel.coe_mk, measure_finset_sum_apply, smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ (ex2CoinWeight_pos θ.2.1 θ.2.2 p.1 p.2).le),
    ex2CoinWeight_sum_eq_one, ENNReal.ofReal_one]

instance instNonemptyUnitIoo : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num⟩⟩

instance instStandardBorelSpaceUnitIoo : StandardBorelSpace (Set.Ioo (0 : ℝ) 1) :=
  (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)).standardBorel

/-- Count `n_{+0}(k')` of observations with `k'ᵢ.2 = false`. -/
def countPlusZero {n : ℕ} (k' : Fin n → Bool × Bool) : ℕ :=
  #{i : Fin n | (k' i).2 = false}

/-- Count `n_{01}(k')` of observations with `k'ᵢ = (false, true)`. -/
def countZeroOne {n : ℕ} (k' : Fin n → Bool × Bool) : ℕ :=
  #{i : Fin n | k' i = (false, true)}

/-- Count `n_{11}(k')` of observations with `k'ᵢ = (true, true)`. -/
def countOneOne {n : ℕ} (k' : Fin n → Bool × Bool) : ℕ :=
  #{i : Fin n | k' i = (true, true)}

private lemma count_ex2Coin_sum {n : ℕ} (k' : Fin n → Bool × Bool) :
    countPlusZero k' + countZeroOne k' + countOneOne k' = n := by
  let s0 := Finset.univ.filter (fun i : Fin n ↦ (k' i).2 = false)
  let s01 := Finset.univ.filter (fun i : Fin n ↦ k' i = (false, true))
  let s11 := Finset.univ.filter (fun i : Fin n ↦ k' i = (true, true))
  have h1 : Disjoint s0 s01 := Finset.disjoint_filter.2 fun i _ ha hb ↦ by
    rw [hb] at ha; exact absurd ha (by decide)
  have h2 : Disjoint (s0 ∪ s01) s11 := Finset.disjoint_left.2 fun i hi hc ↦ by
    have hc' := (Finset.mem_filter.1 hc).2
    rcases Finset.mem_union.1 hi with ha | hb
    · have ha' := (Finset.mem_filter.1 ha).2
      rw [hc'] at ha'; exact absurd ha' (by decide)
    · have hb' := (Finset.mem_filter.1 hb).2
      rw [hc'] at hb'; exact absurd hb' (by decide)
  have hu : s0 ∪ s01 ∪ s11 = Finset.univ := by
    ext i
    simp only [s0, s01, s11, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases hki : k' i with ⟨a, b⟩
    cases a <;> cases b <;> simp
  calc countPlusZero k' + countZeroOne k' + countOneOne k'
      = (s0 ∪ s01 ∪ s11).card := by rw [Finset.card_union_of_disjoint h2,
          Finset.card_union_of_disjoint h1]; rfl
    _ = n := by rw [hu, Finset.card_univ, Fintype.card_fin]

private lemma prod_ex2CoinWeight {n : ℕ} (k' : Fin n → Bool × Bool) (θ : ℝ) :
    (∏ i : Fin n, ex2CoinWeight θ (k' i).1 (k' i).2) =
      θ ^ (countPlusZero k' + 2 * countOneOne k') *
        (1 - θ) ^ (countPlusZero k' + 2 * countZeroOne k') := by
  let s0 := Finset.univ.filter (fun i : Fin n ↦ (k' i).2 = false)
  let s01 := Finset.univ.filter (fun i : Fin n ↦ k' i = (false, true))
  let s11 := Finset.univ.filter (fun i : Fin n ↦ k' i = (true, true))
  have h1 : Disjoint s0 s01 := Finset.disjoint_filter.2 fun i _ ha hb ↦ by
    rw [hb] at ha; exact absurd ha (by decide)
  have h2 : Disjoint (s0 ∪ s01) s11 := Finset.disjoint_left.2 fun i hi hc ↦ by
    have hc' := (Finset.mem_filter.1 hc).2
    rcases Finset.mem_union.1 hi with ha | hb
    · have ha' := (Finset.mem_filter.1 ha).2
      rw [hc'] at ha'; exact absurd ha' (by decide)
    · have hb' := (Finset.mem_filter.1 hb).2
      rw [hc'] at hb'; exact absurd hb' (by decide)
  have hu : s0 ∪ s01 ∪ s11 = Finset.univ := by
    ext i
    simp only [s0, s01, s11, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases hki : k' i with ⟨a, b⟩
    cases a <;> cases b <;> simp
  rw [← hu, Finset.prod_union h2, Finset.prod_union h1]
  have hp0 : ∏ i ∈ s0, ex2CoinWeight θ (k' i).1 (k' i).2 = (θ * (1 - θ)) ^ s0.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rcases hki : k' i with ⟨a, b⟩
    have hb : b = false := by simpa [s0, hki] using (Finset.mem_filter.1 hi).2
    subst hb; cases a <;> rfl
  have hp01 : ∏ i ∈ s01, ex2CoinWeight θ (k' i).1 (k' i).2 = ((1 - θ) ^ 2) ^ s01.card := by
    rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun i hi ↦ by
      rw [(Finset.mem_filter.1 hi).2]; rfl
  have hp11 : ∏ i ∈ s11, ex2CoinWeight θ (k' i).1 (k' i).2 = (θ ^ 2) ^ s11.card := by
    rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun i hi ↦ by
      rw [(Finset.mem_filter.1 hi).2]; rfl
  rw [hp0, hp01, hp11]
  change (θ * (1 - θ)) ^ countPlusZero k' * ((1 - θ) ^ 2) ^ countZeroOne k' *
    (θ ^ 2) ^ countOneOne k' = _
  rw [mul_pow, ← pow_mul, ← pow_mul]
  ring

private lemma integral_unitIoo_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ θ : Set.Ioo (0 : ℝ) 1, (θ.1 : ℝ) ^ a * (1 - θ.1 : ℝ) ^ b ∂uniformUnitIooMeasure =
      ProbabilityTheory.beta ((a : ℝ) + 1) ((b : ℝ) + 1) := by
  have hmap : uniformUnitIooMeasure.map Subtype.val = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    have hrange : Set.range (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) = Set.Ioo 0 1 := Subtype.range_val
    rw [uniformUnitIooMeasure_def,
      (MeasurableEmbedding.subtype_coe
        (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))).map_comap,
      hrange, Measure.restrict_restrict measurableSet_Ioo, Set.inter_self]
  have h1 : ∫ θ : Set.Ioo (0 : ℝ) 1, (θ.1 : ℝ) ^ a * (1 - θ.1 : ℝ) ^ b ∂uniformUnitIooMeasure =
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ a * (1 - t) ^ b ∂volume := by
    rw [← hmap, integral_map measurable_subtype_coe.aemeasurable (by fun_prop)]
  rw [h1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have h_congr : ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      ∫ t in (0 : ℝ)..1, t ^ (((a : ℝ) + 1) - 1) * (1 - t) ^ (((b : ℝ) + 1) - 1) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t _ ↦ ?_)
    simp
  rw [h_congr, TauCeti.integral_rpow_mul_one_sub_rpow (a := (a : ℝ) + 1) (b := (b : ℝ) + 1)
    (by positivity) (by positivity)]

/-- Source formula for Example 2. -/
noncomputable def paperEx2Est {n : ℕ} (k' : Fin n → Bool × Bool) (k₁ : Bool) : ℝ :=
  let num : ℝ := (countPlusZero k' : ℝ) + 2 * (countZeroOne k' : ℝ) + 1
  if k₁ = false then num / (2 * (n : ℝ) + num + 2)
  else num / (2 * (n : ℝ) + num + 3)

/-- Sharp repaired closed-form posterior predictive conditional probability formula for
Example 2. -/
noncomputable def repairedEx2Est {n : ℕ} (k' : Fin n → Bool × Bool) (k₁ : Bool) : ℝ :=
  if k₁ = false then ((countPlusZero k' : ℝ) + 2 * (countZeroOne k' : ℝ) + 2) / (2 * (n : ℝ) + 3)
  else ((countPlusZero k' : ℝ) + 2 * (countOneOne k' : ℝ) + 2) / (2 * (n : ℝ) + 3)

/-- Posterior predictive distribution `(R_{n, k'}^*)^R` for Example 2. -/
noncomputable def ex2CoinPostPred {n : ℕ} (k' : Fin n → Bool × Bool) : Measure (Bool × Bool) :=
  ex2CoinKernel ∘ₘ (((Kernel.finSample ex2CoinKernel n)†uniformUnitIooMeasure) k')

instance instIsProbabilityMeasureEx2CoinPostPred {n : ℕ} (k' : Fin n → Bool × Bool) :
    IsProbabilityMeasure (ex2CoinPostPred k') := by
  rw [ex2CoinPostPred]; infer_instance

private lemma ex2CoinPostPred_singleton {n : ℕ} (k' : Fin n → Bool × Bool) (p : Bool × Bool) :
    let a : ℕ := countPlusZero k' + 2 * countOneOne k'
    let b : ℕ := countPlusZero k' + 2 * countZeroOne k'
    ex2CoinPostPred k' {p} =
      ENNReal.ofReal
        ((match p.1, p.2 with
          | _, false => ((a : ℝ) + 1) * ((b : ℝ) + 1)
          | false, true => ((b : ℝ) + 1) * ((b : ℝ) + 2)
          | true, true => ((a : ℝ) + 1) * ((a : ℝ) + 2)) /
          (((a : ℝ) + (b : ℝ) + 2) * ((a : ℝ) + (b : ℝ) + 3))) := by
  intro a b
  let P_n := Kernel.finSample ex2CoinKernel n
  let Q := uniformUnitIooMeasure
  let f_lik : Set.Ioo (0 : ℝ) 1 → (Fin n → Bool × Bool) → ℝ :=
    fun θ w ↦ θ.1 ^ (countPlusZero w + 2 * countOneOne w) *
      (1 - θ.1) ^ (countPlusZero w + 2 * countZeroOne w)
  have hf_meas : Measurable (fun q : Set.Ioo (0 : ℝ) 1 × (Fin n → Bool × Bool) ↦
      ENNReal.ofReal (f_lik q.1 q.2)) := by
    refine Measurable.ennreal_ofReal ?_
    have hc1 : Measurable (fun w : Fin n → Bool × Bool ↦ countPlusZero w + 2 * countOneOne w) :=
      Measurable.of_discrete
    have hc2 : Measurable (fun w : Fin n → Bool × Bool ↦ countPlusZero w + 2 * countZeroOne w) :=
      Measurable.of_discrete
    exact ((measurable_subtype_coe.comp measurable_fst).pow (hc1.comp measurable_snd)).mul
      ((measurable_const.sub (measurable_subtype_coe.comp measurable_fst)).pow
        (hc2.comp measurable_snd))
  have hP_dens : ∀ θ : Set.Ioo (0 : ℝ) 1,
      P_n θ = (Measure.pi fun _ : Fin n ↦ (Measure.count : Measure (Bool × Bool))).withDensity
        (fun w ↦ ENNReal.ofReal (f_lik θ w)) := by
    classical
    intro θ
    dsimp only [P_n]
    rw [Kernel.finSample_apply]
    have h_mu_cnt : (Measure.pi fun _ : Fin n ↦ (Measure.count : Measure (Bool × Bool))) =
        Measure.count := by
      refine Measure.pi_eq fun s _ ↦ ?_
      rw [Measure.count_apply (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete),
        Set.encard_eq_coe_toFinset_card]
      have h_toFinset : (Set.univ.pi s).toFinset = Fintype.piFinset fun i ↦ (s i).toFinset := by
        ext w; simp [Fintype.mem_piFinset]
      simp only [h_toFinset, Fintype.card_piFinset, Measure.count_apply MeasurableSet.of_discrete,
        Set.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
      exact Nat.cast_prod _ _
    rw [h_mu_cnt]
    refine Measure.pi_eq fun s _ ↦ ?_
    have hms : MeasurableSet (Set.univ.pi s) :=
      MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete
    rw [withDensity_apply _ hms, ← lintegral_indicator hms, lintegral_fintype]
    have h_single : ∀ i : Fin n, ex2CoinKernel θ (s i) =
        ∑ x ∈ (s i).toFinset, ENNReal.ofReal (ex2CoinWeight θ.1 x.1 x.2) := by
      intro i
      simp only [ex2CoinKernel, Kernel.coe_mk, measure_finset_sum_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply, Pi.one_apply,
        mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext x; simp
    simp only [h_single, Set.indicator_apply, ite_mul, zero_mul, ← Finset.sum_filter]
    have h_pi_filter : (Finset.univ.filter fun w : Fin n → Bool × Bool ↦ w ∈ Set.univ.pi s) =
        Fintype.piFinset fun i ↦ (s i).toFinset := by
      ext w; simp [Fintype.mem_piFinset]
    rw [h_pi_filter, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [Measure.count_singleton, mul_one, f_lik,
      ← ENNReal.ofReal_prod_of_nonneg
        (fun i _ ↦ (ex2CoinWeight_pos θ.2.1 θ.2.2 (w i).1 (w i).2).le), prod_ex2CoinWeight]
  have hpost_ae := posterior_withDensity_eq Q P_n (Measure.pi fun _ : Fin n ↦ Measure.count)
    (fun θ w ↦ ENNReal.ofReal (f_lik θ w)) hf_meas hP_dens
  have ha_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hZ_eq : ∫⁻ θ' : Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f_lik θ' k') ∂Q =
      ENNReal.ofReal (ProbabilityTheory.beta ((a : ℝ) + 1) ((b : ℝ) + 1)) := by
    have hnn : ∀ θ' : Set.Ioo (0 : ℝ) 1, 0 ≤ f_lik θ' k' :=
      fun θ' ↦ mul_nonneg (pow_nonneg θ'.2.1.le _) (pow_nonneg (sub_nonneg.2 θ'.2.2.le) _)
    have hle1 : ∀ θ' : Set.Ioo (0 : ℝ) 1, f_lik θ' k' ≤ 1 := fun θ' ↦ by
      have h1 : (θ'.1 : ℝ) ^ (countPlusZero k' + 2 * countOneOne k') ≤ 1 :=
        pow_le_one₀ θ'.2.1.le θ'.2.2.le
      have h2 : (1 - θ'.1 : ℝ) ^ (countPlusZero k' + 2 * countZeroOne k') ≤ 1 :=
        pow_le_one₀ (sub_nonneg.2 θ'.2.2.le) (sub_le_self _ θ'.2.1.le)
      nlinarith [pow_nonneg θ'.2.1.le (countPlusZero k' + 2 * countOneOne k'),
        pow_nonneg (sub_nonneg.2 θ'.2.2.le) (countPlusZero k' + 2 * countZeroOne k')]
    have hm_lik : Measurable (fun θ' : Set.Ioo (0 : ℝ) 1 ↦ f_lik θ' k') := by fun_prop
    have hint : Integrable (fun θ' : Set.Ioo (0 : ℝ) 1 ↦ f_lik θ' k') Q :=
      Integrable.of_bound hm_lik.aestronglyMeasurable
        1 (ae_of_all _ fun θ' ↦ by rw [Real.norm_of_nonneg (hnn θ')]; exact hle1 θ')
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
    exact congrArg ENNReal.ofReal (integral_unitIoo_pow_mul_one_sub_pow a b)
  have hmarg_pos : priorPredictive Q P_n {k'} ≠ 0 := by
    rw [priorPredictive_apply _ _ (measurableSet_singleton k')]
    have h_eq : (fun θ : Set.Ioo (0 : ℝ) 1 ↦ P_n θ {k'}) =
        fun θ ↦ ENNReal.ofReal (f_lik θ k') := by
      ext θ
      rw [hP_dens θ, withDensity_apply _ (measurableSet_singleton k'),
        lintegral_singleton, Measure.pi_singleton]
      simp
    rw [h_eq, hZ_eq]
    exact (ENNReal.ofReal_pos.2 (ProbabilityTheory.beta_pos ha_pos hb_pos)).ne'
  have hpost_eq : (P_n†Q) k' =
      Q.withDensity (fun θ ↦
        (ENNReal.ofReal (ProbabilityTheory.beta ((a : ℝ) + 1) ((b : ℝ) + 1)))⁻¹ *
        ENNReal.ofReal (f_lik θ k')) := by
    have hpt : (P_n†Q) k' = Q.withDensity (fun θ ↦
        (∫⁻ θ', ENNReal.ofReal (f_lik θ' k') ∂Q)⁻¹ * ENNReal.ofReal (f_lik θ k')) := by
      by_contra hne
      exact hmarg_pos (measure_mono_null (fun w hw ↦ by subst hw; exact hne) (ae_iff.1 hpost_ae))
    rwa [hZ_eq] at hpt
  have hf_post_meas : Measurable (fun θ : Set.Ioo (0 : ℝ) 1 ↦
      (ENNReal.ofReal (ProbabilityTheory.beta ((a : ℝ) + 1) ((b : ℝ) + 1)))⁻¹ *
        ENNReal.ofReal (f_lik θ k')) :=
    measurable_const.mul (by fun_prop : Measurable fun θ : Set.Ioo (0 : ℝ) 1 ↦
      ENNReal.ofReal (f_lik θ k'))
  rw [ex2CoinPostPred, Measure.bind_apply (measurableSet_singleton p) (Kernel.aemeasurable _),
    hpost_eq, lintegral_withDensity_eq_lintegral_mul Q hf_post_meas
      (Kernel.measurable_coe ex2CoinKernel (measurableSet_singleton p))]
  have hker_p : ∀ θ : Set.Ioo (0 : ℝ) 1, ex2CoinKernel θ {p} =
      ENNReal.ofReal (ex2CoinWeight θ.1 p.1 p.2) := by
    intro θ
    simp only [ex2CoinKernel, Kernel.coe_mk, Fintype.sum_prod_type, Fintype.sum_bool,
      add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff]
    rcases p with ⟨k₁, k₂⟩
    cases k₁ <;> cases k₂ <;> simp
  dsimp only [Pi.mul_apply]
  simp_rw [hker_p]
  have hbeta_pos := ProbabilityTheory.beta_pos ha_pos hb_pos
  have h_prod_eq : (fun θ : Set.Ioo (0 : ℝ) 1 ↦
      (ENNReal.ofReal (ProbabilityTheory.beta ((a : ℝ) + 1) ((b : ℝ) + 1)))⁻¹ *
        ENNReal.ofReal (f_lik θ k') * ENNReal.ofReal (ex2CoinWeight θ.1 p.1 p.2)) =
      fun θ ↦ ENNReal.ofReal ((ProbabilityTheory.beta ((a : ℝ) + 1) ((b : ℝ) + 1))⁻¹ *
        (f_lik θ k' * ex2CoinWeight θ.1 p.1 p.2)) := by
    ext θ
    have h1 : 0 ≤ f_lik θ k' :=
      mul_nonneg (pow_nonneg θ.2.1.le _) (pow_nonneg (sub_nonneg.2 θ.2.2.le) _)
    have h2 : 0 ≤ ex2CoinWeight θ.1 p.1 p.2 := (ex2CoinWeight_pos θ.2.1 θ.2.2 p.1 p.2).le
    rw [← ENNReal.ofReal_inv_of_pos hbeta_pos, ← ENNReal.ofReal_mul (inv_nonneg.2 hbeta_pos.le),
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 hbeta_pos.le) h1), mul_assoc]
  rw [h_prod_eq]
  have h_int_p : ∫⁻ θ : Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((ProbabilityTheory.beta ((a : ℝ) + 1) ((b : ℝ) + 1))⁻¹ *
        (f_lik θ k' * ex2CoinWeight θ.1 p.1 p.2)) ∂Q =
      ENNReal.ofReal ((ProbabilityTheory.beta ((a : ℝ) + 1) ((b : ℝ) + 1))⁻¹ *
        ∫ θ : Set.Ioo (0 : ℝ) 1, f_lik θ k' * ex2CoinWeight θ.1 p.1 p.2 ∂Q) := by
    have hnn : ∀ θ : Set.Ioo (0 : ℝ) 1, 0 ≤ f_lik θ k' * ex2CoinWeight θ.1 p.1 p.2 := fun θ ↦
      mul_nonneg (mul_nonneg (pow_nonneg θ.2.1.le _) (pow_nonneg (sub_nonneg.2 θ.2.2.le) _))
        (ex2CoinWeight_pos θ.2.1 θ.2.2 p.1 p.2).le
    have hle1 : ∀ θ : Set.Ioo (0 : ℝ) 1, f_lik θ k' * ex2CoinWeight θ.1 p.1 p.2 ≤ 1 := fun θ ↦ by
      have hf1 : f_lik θ k' ≤ 1 := by
        have h1 : (θ.1 : ℝ) ^ (countPlusZero k' + 2 * countOneOne k') ≤ 1 :=
          pow_le_one₀ θ.2.1.le θ.2.2.le
        have h2 : (1 - θ.1 : ℝ) ^ (countPlusZero k' + 2 * countZeroOne k') ≤ 1 :=
          pow_le_one₀ (sub_nonneg.2 θ.2.2.le) (sub_le_self _ θ.2.1.le)
        nlinarith [pow_nonneg θ.2.1.le (countPlusZero k' + 2 * countOneOne k'),
          pow_nonneg (sub_nonneg.2 θ.2.2.le) (countPlusZero k' + 2 * countZeroOne k')]
      have hw1 : ex2CoinWeight θ.1 p.1 p.2 ≤ 1 := by
        rcases p with ⟨k₁, k₂⟩
        cases k₁ <;> cases k₂ <;> simp only [ex2CoinWeight] <;> nlinarith [θ.2.1, θ.2.2]
      nlinarith [mul_nonneg (pow_nonneg θ.2.1.le (countPlusZero k' + 2 * countOneOne k'))
        (pow_nonneg (sub_nonneg.2 θ.2.2.le) (countPlusZero k' + 2 * countZeroOne k')),
        (ex2CoinWeight_pos θ.2.1 θ.2.2 p.1 p.2).le]
    have hm_w : Measurable (fun θ : Set.Ioo (0 : ℝ) 1 ↦ ex2CoinWeight θ.1 p.1 p.2) := by
      rcases p with ⟨k₁, k₂⟩
      cases k₁ <;> cases k₂ <;> simp only [ex2CoinWeight] <;> fun_prop
    have hint : Integrable (fun θ : Set.Ioo (0 : ℝ) 1 ↦ f_lik θ k' * ex2CoinWeight θ.1 p.1 p.2) Q :=
      Integrable.of_bound ((by fun_prop : Measurable fun θ : Set.Ioo (0 : ℝ) 1 ↦
          f_lik θ k').mul hm_w).aestronglyMeasurable
        1 (ae_of_all _ fun θ ↦ by rw [Real.norm_of_nonneg (hnn θ)]; exact hle1 θ)
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (ae_of_all _ fun θ ↦ mul_nonneg (inv_nonneg.2 hbeta_pos.le) (hnn θ)),
      integral_const_mul]
  rw [h_int_p]
  congr 1
  rcases p with ⟨k₁, k₂⟩
  cases k₁ <;> cases k₂
  · have hpow : (fun θ : Set.Ioo (0 : ℝ) 1 ↦ f_lik θ k' * ex2CoinWeight θ.1 false false) =
        fun θ ↦ (θ.1 : ℝ) ^ (a + 1) * (1 - θ.1 : ℝ) ^ (b + 1) := by
      ext θ; simp only [f_lik, ex2CoinWeight]; ring
    have h1 : ProbabilityTheory.beta (((a : ℝ) + 1) + 1) (((b : ℝ) + 1) + 1) =
        ((a : ℝ) + 1) / (((a : ℝ) + 1) + (((b : ℝ) + 1) + 1)) *
          ProbabilityTheory.beta ((a : ℝ) + 1) (((b : ℝ) + 1) + 1) :=
      ProbabilityTheory.beta_add_one_left (by positivity) (by positivity)
    have h2 : ProbabilityTheory.beta (((b : ℝ) + 1) + 1) ((a : ℝ) + 1) =
        ((b : ℝ) + 1) / (((b : ℝ) + 1) + ((a : ℝ) + 1)) *
          ProbabilityTheory.beta ((b : ℝ) + 1) ((a : ℝ) + 1) :=
      ProbabilityTheory.beta_add_one_left (by positivity) (by positivity)
    rw [hpow, integral_unitIoo_pow_mul_one_sub_pow (a + 1) (b + 1)]; push_cast
    rw [show (a : ℝ) + 1 + 1 = ((a : ℝ) + 1) + 1 by ring,
      show (b : ℝ) + 1 + 1 = ((b : ℝ) + 1) + 1 by ring, h1,
      ProbabilityTheory.beta_comm ((a : ℝ) + 1) (((b : ℝ) + 1) + 1), h2,
      ProbabilityTheory.beta_comm ((b : ℝ) + 1) ((a : ℝ) + 1)]
    field_simp [hbeta_pos.ne']; ring
  · have hpow : (fun θ : Set.Ioo (0 : ℝ) 1 ↦ f_lik θ k' * ex2CoinWeight θ.1 false true) =
        fun θ ↦ (θ.1 : ℝ) ^ a * (1 - θ.1 : ℝ) ^ (b + 2) := by
      ext θ; simp only [f_lik, ex2CoinWeight]; ring
    have h1 : ProbabilityTheory.beta (((b : ℝ) + 1 + 1) + 1) ((a : ℝ) + 1) =
        ((b : ℝ) + 1 + 1) / (((b : ℝ) + 1 + 1) + ((a : ℝ) + 1)) *
          ProbabilityTheory.beta (((b : ℝ) + 1) + 1) ((a : ℝ) + 1) :=
      ProbabilityTheory.beta_add_one_left (by positivity) (by positivity)
    have h2 : ProbabilityTheory.beta (((b : ℝ) + 1) + 1) ((a : ℝ) + 1) =
        ((b : ℝ) + 1) / (((b : ℝ) + 1) + ((a : ℝ) + 1)) *
          ProbabilityTheory.beta ((b : ℝ) + 1) ((a : ℝ) + 1) :=
      ProbabilityTheory.beta_add_one_left (by positivity) (by positivity)
    rw [hpow, integral_unitIoo_pow_mul_one_sub_pow a (b + 2)]; push_cast
    rw [ProbabilityTheory.beta_comm ((a : ℝ) + 1) ((b : ℝ) + 2 + 1),
      show (b : ℝ) + 2 + 1 = ((b : ℝ) + 1 + 1) + 1 by ring, h1, h2,
      ProbabilityTheory.beta_comm ((b : ℝ) + 1) ((a : ℝ) + 1)]
    field_simp [hbeta_pos.ne']; ring
  · have hpow : (fun θ : Set.Ioo (0 : ℝ) 1 ↦ f_lik θ k' * ex2CoinWeight θ.1 true false) =
        fun θ ↦ (θ.1 : ℝ) ^ (a + 1) * (1 - θ.1 : ℝ) ^ (b + 1) := by
      ext θ; simp only [f_lik, ex2CoinWeight]; ring
    have h1 : ProbabilityTheory.beta (((a : ℝ) + 1) + 1) (((b : ℝ) + 1) + 1) =
        ((a : ℝ) + 1) / (((a : ℝ) + 1) + (((b : ℝ) + 1) + 1)) *
          ProbabilityTheory.beta ((a : ℝ) + 1) (((b : ℝ) + 1) + 1) :=
      ProbabilityTheory.beta_add_one_left (by positivity) (by positivity)
    have h2 : ProbabilityTheory.beta (((b : ℝ) + 1) + 1) ((a : ℝ) + 1) =
        ((b : ℝ) + 1) / (((b : ℝ) + 1) + ((a : ℝ) + 1)) *
          ProbabilityTheory.beta ((b : ℝ) + 1) ((a : ℝ) + 1) :=
      ProbabilityTheory.beta_add_one_left (by positivity) (by positivity)
    rw [hpow, integral_unitIoo_pow_mul_one_sub_pow (a + 1) (b + 1)]; push_cast
    rw [show (a : ℝ) + 1 + 1 = ((a : ℝ) + 1) + 1 by ring,
      show (b : ℝ) + 1 + 1 = ((b : ℝ) + 1) + 1 by ring, h1,
      ProbabilityTheory.beta_comm ((a : ℝ) + 1) (((b : ℝ) + 1) + 1), h2,
      ProbabilityTheory.beta_comm ((b : ℝ) + 1) ((a : ℝ) + 1)]
    field_simp [hbeta_pos.ne']; ring
  · have hpow : (fun θ : Set.Ioo (0 : ℝ) 1 ↦ f_lik θ k' * ex2CoinWeight θ.1 true true) =
        fun θ ↦ (θ.1 : ℝ) ^ (a + 2) * (1 - θ.1 : ℝ) ^ b := by
      ext θ; simp only [f_lik, ex2CoinWeight]; ring
    have h1 : ProbabilityTheory.beta (((a : ℝ) + 1 + 1) + 1) ((b : ℝ) + 1) =
        ((a : ℝ) + 1 + 1) / (((a : ℝ) + 1 + 1) + ((b : ℝ) + 1)) *
          ProbabilityTheory.beta (((a : ℝ) + 1) + 1) ((b : ℝ) + 1) :=
      ProbabilityTheory.beta_add_one_left (by positivity) (by positivity)
    have h2 : ProbabilityTheory.beta (((a : ℝ) + 1) + 1) ((b : ℝ) + 1) =
        ((a : ℝ) + 1) / (((a : ℝ) + 1) + ((b : ℝ) + 1)) *
          ProbabilityTheory.beta ((a : ℝ) + 1) ((b : ℝ) + 1) :=
      ProbabilityTheory.beta_add_one_left (by positivity) (by positivity)
    rw [hpow, integral_unitIoo_pow_mul_one_sub_pow (a + 2) b]; push_cast
    rw [show (a : ℝ) + 2 + 1 = ((a : ℝ) + 1 + 1) + 1 by ring, h1, h2]
    field_simp [hbeta_pos.ne']; ring

/-- Sharp repaired closed-form conditional probability for Example 2: for every sample size `n`,
every observation tuple `k' : Fin n → Bool × Bool`, and every `k₁ : Bool`, the posterior
predictive conditional probability `P(X₂ = true | X₁ = k₁)` equals `repairedEx2Est k' k₁`. -/
theorem repairedEx2Est_eq_condDistrib {n : ℕ} (k' : Fin n → Bool × Bool) (k₁ : Bool) :
    (condDistrib Prod.snd Prod.fst (ex2CoinPostPred k') k₁).real {true} =
      repairedEx2Est k' k₁ := by
  classical
  let μ := ex2CoinPostPred k'
  have hsum : (countPlusZero k' : ℝ) + (countZeroOne k' : ℝ) + (countOneOne k' : ℝ) = n := by
    exact_mod_cast count_ex2Coin_sum k'
  have hrep_bound : ∀ x₁ : Bool, 0 ≤ repairedEx2Est k' x₁ ∧ repairedEx2Est k' x₁ ≤ 1 := by
    intro x₁; cases x₁ <;> simp only [repairedEx2Est]
    · exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
    · exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  let p_est : Bool → unitInterval := fun x₁ ↦
    ⟨repairedEx2Est k' x₁, (hrep_bound x₁).1, (hrep_bound x₁).2⟩
  let κ : Kernel Bool Bool :=
    ⟨fun x₁ ↦ bernoulliMeasure true false (p_est x₁), Measurable.of_discrete⟩
  have _ : IsMarkovKernel κ := ⟨fun x₁ ↦ ⟨by simp [κ]⟩⟩
  have hcoe : ∀ p : unitInterval, (↑(unitInterval.toNNReal p) : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) :=
    fun p ↦ by
      rw [ENNReal.ofReal_eq_coe_nnreal p.2.1]
      exact congrArg (fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) (Subtype.ext rfl)
  have hterm_nn : ∀ (u v : ℕ) (r1 r2 : ℝ), 0 ≤ r1 → 0 ≤ r2 →
      0 ≤ r1 * r2 / (((u : ℝ) + (v : ℝ) + 2) * ((u : ℝ) + (v : ℝ) + 3)) :=
    fun u v r1 r2 h1 h2 ↦ by positivity
  have hcomp : (μ.map Prod.fst) ⊗ₘ κ = μ := by
    refine Measure.ext_prod fun {A₁} {A₂} hA₁ hA₂ ↦ ?_
    rw [Measure.compProd_apply_prod hA₁ hA₂, lintegral_fintype, Fintype.sum_bool]
    have hμ_sum : μ (A₁ ×ˢ A₂) = ∑ x₁ : Bool, ∑ x₂ : Bool,
        if x₁ ∈ A₁ ∧ x₂ ∈ A₂ then μ {(x₁, x₂)} else 0 := by
      rw [← Measure.sum_smul_dirac μ, Measure.sum_apply _ (hA₁.prod hA₂),
        tsum_fintype, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hA₁.prod hA₂),
        Set.indicator_apply, Set.mem_prod]
      split_ifs with h <;> simp [Pi.single_apply]
    rw [hμ_sum, Fintype.sum_bool]
    have h_fst : ∀ x₁ : Bool, (μ.map Prod.fst) {x₁} = μ {(x₁, false)} + μ {(x₁, true)} := by
      intro x₁
      rw [Measure.map_apply measurable_fst (measurableSet_singleton x₁)]
      have hpre : Prod.fst ⁻¹' ({x₁} : Set Bool) = {(x₁, false)} ∪ {(x₁, true)} := by
        ext ⟨u, v⟩; cases v <;> simp
      rw [hpre, measure_union (by simp) (measurableSet_singleton _)]
    have h_match : ∀ x₁ : Bool,
        κ x₁ A₂ * ((μ.map Prod.fst).restrict A₁) {x₁} =
          ∑ x₂ : Bool, if x₁ ∈ A₁ ∧ x₂ ∈ A₂ then μ {(x₁, x₂)} else 0 := fun x₁ ↦ by
      rw [Fintype.sum_bool, Measure.restrict_apply (measurableSet_singleton x₁)]
      by_cases hx₁ : x₁ ∈ A₁
      · rw [Set.singleton_inter_of_mem hx₁, h_fst x₁]
        simp only [hx₁, true_and, κ, Kernel.coe_mk]
        have hf_val : μ {(x₁, false)} = ENNReal.ofReal (1 - repairedEx2Est k' x₁) *
            (μ {(x₁, false)} + μ {(x₁, true)}) := by
          cases x₁ <;>
            · rw [ex2CoinPostPred_singleton, ex2CoinPostPred_singleton]
              dsimp only
              rw [← ENNReal.ofReal_add (hterm_nn _ _ _ _ (by positivity) (by positivity))
                  (hterm_nn _ _ _ _ (by positivity) (by positivity)),
                ← ENNReal.ofReal_mul (sub_nonneg.2 (hrep_bound _).2)]
              congr 1
              simp only [repairedEx2Est, ↓reduceIte, reduceCtorEq]
              push_cast; rw [← hsum]; field_simp; ring
        have ht_val : μ {(x₁, true)} = ENNReal.ofReal (repairedEx2Est k' x₁) *
            (μ {(x₁, false)} + μ {(x₁, true)}) := by
          cases x₁ <;>
            · rw [ex2CoinPostPred_singleton, ex2CoinPostPred_singleton]
              dsimp only
              rw [← ENNReal.ofReal_add (hterm_nn _ _ _ _ (by positivity) (by positivity))
                  (hterm_nn _ _ _ _ (by positivity) (by positivity)),
                ← ENNReal.ofReal_mul (hrep_bound _).1]
              congr 1
              simp only [repairedEx2Est, ↓reduceIte, reduceCtorEq]
              push_cast; rw [← hsum]; field_simp; ring
        by_cases hf : false ∈ A₂ <;> by_cases ht : true ∈ A₂
        · have hA2_univ : A₂ = Set.univ := by ext b; cases b <;> simp [hf, ht]
          rw [hA2_univ]
          simp only [measure_univ, one_mul, Set.mem_univ, ↓reduceIte]
          exact add_comm _ _
        · have hA2_eq : A₂ = {false} := by ext b; cases b <;> simp [hf, ht]
          rw [hA2_eq, bernoulliMeasure_apply_of_notMem_of_mem (p_est x₁)
            (measurableSet_singleton false) (by decide) (Set.mem_singleton false)]
          simp only [Set.mem_singleton_iff, Bool.true_eq_false, ↓reduceIte, zero_add]
          rw [hcoe, unitInterval.coe_symm_eq]
          exact hf_val.symm
        · have hA2_eq : A₂ = {true} := by ext b; cases b <;> simp [hf, ht]
          rw [hA2_eq, bernoulliMeasure_apply_of_mem_of_notMem (p_est x₁)
            (measurableSet_singleton true) (Set.mem_singleton true) (by decide)]
          simp only [Set.mem_singleton_iff, Bool.false_eq_true, ↓reduceIte, add_zero]
          rw [hcoe]
          exact ht_val.symm
        · have hA2_eq : A₂ = ∅ := by ext b; cases b <;> simp [hf, ht]
          rw [hA2_eq]; simp
      · rw [Set.singleton_inter_of_notMem hx₁]; simp [hx₁]
    rw [h_match true, h_match false]
  have hcomp' : μ.map (fun x : Bool × Bool ↦ (x.1, x.2)) = (μ.map Prod.fst) ⊗ₘ κ := by
    have hid : (fun x : Bool × Bool ↦ (x.1, x.2)) = id := by ext x <;> rfl
    rw [hid, Measure.map_id, hcomp]
  have hae := condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable
    measurable_snd.aemeasurable hcomp'
  have hfst_pos : (μ.map Prod.fst) {k₁} ≠ 0 := by
    rw [Measure.map_apply measurable_fst (measurableSet_singleton k₁)]
    have hsub : {(k₁, false)} ⊆ Prod.fst ⁻¹' ({k₁} : Set Bool) := by simp
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono hsub))
    rw [ex2CoinPostPred_singleton]
    exact ENNReal.ofReal_pos.2 (by positivity)
  have hcd_k1 : condDistrib Prod.snd Prod.fst μ k₁ = κ k₁ := by
    by_contra hne
    exact hfst_pos (measure_mono_null (fun x hx ↦ by subst hx; exact hne) (ae_iff.1 hae))
  rw [hcd_k1]
  simp only [κ, Kernel.coe_mk, measureReal_def,
    bernoulliMeasure_apply_of_mem_of_notMem (x := true) (y := false) (p_est k₁)
      (measurableSet_singleton true) (Set.mem_singleton true) (by decide)]
  rw [hcoe]
  exact ENNReal.toReal_ofReal (hrep_bound k₁).1

/-- Counterexample showing that for `n = 0`, the exact posterior predictive conditional probability
`P(X₂ = true | X₁ = k₁)` equals `2 / 3` for both `k₁ = false` and `k₁ = true`, whereas
`paperEx2Est` gives `1 / 3 ≠ 2 / 3` and `1 / 4 ≠ 2 / 3`. -/
theorem discrepancy4_counterexample :
    (condDistrib Prod.snd Prod.fst (ex2CoinPostPred (Fin.elim0 : Fin 0 → Bool × Bool))
      false).real {true} = 2 / 3 ∧
    paperEx2Est (Fin.elim0 : Fin 0 → Bool × Bool) false = 1 / 3 ∧
    paperEx2Est (Fin.elim0 : Fin 0 → Bool × Bool) false ≠
      (condDistrib Prod.snd Prod.fst (ex2CoinPostPred (Fin.elim0 : Fin 0 → Bool × Bool))
        false).real {true} ∧
    (condDistrib Prod.snd Prod.fst (ex2CoinPostPred (Fin.elim0 : Fin 0 → Bool × Bool))
      true).real {true} = 2 / 3 ∧
    paperEx2Est (Fin.elim0 : Fin 0 → Bool × Bool) true = 1 / 4 ∧
    paperEx2Est (Fin.elim0 : Fin 0 → Bool × Bool) true ≠
      (condDistrib Prod.snd Prod.fst (ex2CoinPostPred (Fin.elim0 : Fin 0 → Bool × Bool))
        true).real {true} := by
  let k' : Fin 0 → Bool × Bool := Fin.elim0
  change (condDistrib Prod.snd Prod.fst (ex2CoinPostPred k') false).real {true} = 2 / 3 ∧
    paperEx2Est k' false = 1 / 3 ∧
    paperEx2Est k' false ≠ (condDistrib Prod.snd Prod.fst (ex2CoinPostPred k') false).real {true} ∧
    (condDistrib Prod.snd Prod.fst (ex2CoinPostPred k') true).real {true} = 2 / 3 ∧
    paperEx2Est k' true = 1 / 4 ∧
    paperEx2Est k' true ≠
      (condDistrib Prod.snd Prod.fst (ex2CoinPostPred k') true).real {true}
  have hf := repairedEx2Est_eq_condDistrib k' false
  have ht := repairedEx2Est_eq_condDistrib k' true
  have hrf : repairedEx2Est k' false = 2 / 3 := by
    simp [repairedEx2Est, countPlusZero, countZeroOne]
  have hrt : repairedEx2Est k' true = 2 / 3 := by
    simp [repairedEx2Est, countPlusZero, countOneOne]
  have hpf : paperEx2Est k' false = 1 / 3 := by
    simp [paperEx2Est, countPlusZero, countZeroOne]; norm_num
  have hpt : paperEx2Est k' true = 1 / 4 := by
    simp [paperEx2Est, countPlusZero, countZeroOne]; norm_num
  rw [hrf] at hf
  rw [hrt] at ht
  refine ⟨hf, hpf, by rw [hf, hpf]; norm_num, ht, hpt, by rw [ht, hpt]; norm_num⟩

/-- Real-valued response sampling kernel for Example 2 on `Bool × ℝ` encoding `true ↦ 1` and
`false ↦ 0`. -/
noncomputable def ex2CoinRealKernel : Kernel (Set.Ioo (0 : ℝ) 1) (Bool × ℝ) :=
  ex2CoinKernel.map (Prod.map (id : Bool → Bool) fun b : Bool ↦ if b then (1 : ℝ) else 0)

instance instIsMarkovKernelEx2CoinRealKernel : IsMarkovKernel ex2CoinRealKernel := by
  rw [ex2CoinRealKernel]
  exact Kernel.IsMarkovKernel.map ex2CoinKernel
    (measurable_id.prodMap (Measurable.of_discrete : Measurable _))

/-- The sampling kernel `ex2CoinRealKernel` is injective on `Set.Ioo (0 : ℝ) 1`. -/
theorem ex2CoinRealKernel_injective : Function.Injective ex2CoinRealKernel := by
  intro θ₁ θ₂ h
  have hm : Measurable (Prod.map (id : Bool → Bool) fun b : Bool ↦ if b then (1 : ℝ) else 0) :=
    measurable_id.prodMap Measurable.of_discrete
  have h1 := congrArg (fun ν : Measure (Bool × ℝ) ↦ ν {(true, (1 : ℝ))}) h
  rw [ex2CoinRealKernel, Kernel.map_apply' _ hm _ (measurableSet_singleton _),
    Kernel.map_apply' _ hm _ (measurableSet_singleton _)] at h1
  have hpre : (Prod.map (id : Bool → Bool) (fun b : Bool ↦ if b then (1 : ℝ) else 0)) ⁻¹'
      ({(true, (1 : ℝ))} : Set (Bool × ℝ)) = {(true, true)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  rw [hpre] at h1
  simp only [ex2CoinKernel, Kernel.coe_mk, Fintype.sum_prod_type, Fintype.sum_bool,
    add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
    Set.mem_singleton_iff, Prod.mk.injEq, ex2CoinWeight, Bool.false_eq_true, false_and,
    ↓reduceIte, mul_zero, and_false, add_zero, Pi.one_apply, mul_one] at h1
  have hsq : θ₁.1 ^ 2 = θ₂.1 ^ 2 :=
    (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).1 h1
  exact Subtype.ext ((sq_eq_sq₀ θ₁.2.1.le θ₂.2.1.le).1 hsq)

/-- Strong consistency of the Bayes regression estimator for Example 2 via Theorem 1
(`bayesRegEstFin_strong_consistency`). -/
theorem ex2Coin_strong_consistency :
    (∀ᵐ θ ∂uniformUnitIooMeasure,
      ∀ᵐ x₁ ∂((ex2CoinRealKernel θ).map Prod.fst),
        ∀ᵐ x' ∂(Kernel.iidSample ex2CoinRealKernel θ),
          Tendsto (fun n ↦ bayesRegEstFin uniformUnitIooMeasure ex2CoinRealKernel n
              (fun i : Fin n ↦ x' i) x₁)
            atTop (𝓝 (regCurve ex2CoinRealKernel θ x₁))) ∧
    (∀ᵐ z ∂(regExpInf uniformUnitIooMeasure ex2CoinRealKernel),
      Tendsto (fun n ↦ bayesRegEstFin uniformUnitIooMeasure ex2CoinRealKernel n
          (fun i : Fin n ↦ z.1.1 i) z.1.2.1)
        atTop (𝓝 (jointParamRegCurve uniformUnitIooMeasure ex2CoinRealKernel z.2 z.1.2.1))) := by
  have hm : Measurable (Prod.map (id : Bool → Bool) fun b : Bool ↦ if b then (1 : ℝ) else 0) :=
    measurable_id.prodMap Measurable.of_discrete
  have hmem : MemLp (fun p : Set.Ioo (0 : ℝ) 1 × (Bool × ℝ) ↦ p.2.2) 2
      (uniformUnitIooMeasure ⊗ₘ ex2CoinRealKernel) := by
    refine MemLp.of_bound (measurable_snd.comp measurable_snd).aestronglyMeasurable 1 ?_
    have hset : MeasurableSet {p : Set.Ioo (0 : ℝ) 1 × (Bool × ℝ) | ‖p.2.2‖ ≤ (1 : ℝ)} :=
      measurableSet_le (measurable_snd.comp measurable_snd).norm measurable_const
    rw [Measure.ae_compProd_iff hset]
    refine ae_of_all _ fun θ ↦ ?_
    rw [ex2CoinRealKernel, Kernel.map_apply _ hm,
      ae_map_iff hm.aemeasurable
        (measurableSet_le measurable_snd.norm measurable_const)]
    refine ae_of_all _ fun ⟨_, b⟩ ↦ ?_
    cases b <;> simp
  have h := bayesRegEstFin_strong_consistency uniformUnitIooMeasure ex2CoinRealKernel
    ex2CoinRealKernel_injective hmem
  exact ⟨h.1, h.2.2.1⟩

end Discrepancy4

end Papers.arxiv_2207_09573
