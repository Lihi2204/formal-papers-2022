module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Nir Weinberger, "Mean
   Estimation in High-Dimensional Binary Markov Gaussian Mixture Models", arXiv:2206.02455,
   https://arxiv.org/abs/2206.02455. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Papers.arxiv_2206_02455.Model

import PaperLib.Geometry.Sphere.CapMeasure
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Statistics.HighDimensional.MetricFano
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Known-Flip Lower Bound Preliminaries (Lemmas 10–13)

Preliminary lemmas for the minimax impossibility lower bound in the high-dimensional binary
Markov Gaussian mixture model (`arXiv:2206.02455`), covering:

1. **Path probability ratio between Markov signs and uniform signs**: `markovTailProb`, uniform
   evaluation `markovTailProb_half`, general sandwich `markovTailProb_div_half_bounds`, and
   mixing-horizon ratio bounds `lem10_markovTailProb_ratio_bounds`,
   `lem10_markovTailProb_ratio_exact`, and `lem10_markovTailProb_ratio_bounds_nat`.
2. **Change-of-measure KL bound against product-of-marginals distributions**:
   `lem11_klDiv_le_pi_marginals_add_log` and `lem11_change_of_measure_klDiv`, together with
   `klDiv_pi_fin_eq_sum`, `klDiv_pi_eq_sum`, and `isProbMap`.
3. **Balanced Gaussian mixture chi-square divergence bound**: `balancedGaussianMixture`, its
   single-sample specialization `gaussianMarkovMeasure_map_eval` and
   `gaussianMarkovMeasure_one_half_map_zero`, and the quadratic-norm `χ²` upper bound
   `lem12_chiSqDiv_balancedGaussianMixture_le` (plus helpers
   `chiSqDiv_map_measurableEquiv`, `balancedGaussianMixture_map_inv_smul`,
   `probabilityMeasure_eq_of_subsingleton`).
4. **Projective spherical codes under sign-ambiguous loss**: `lem13_projective_spherical_code`
   establishing the greedy spherical-cap packing cardinality bound on the unit sphere in all
   dimensions `d ≥ 2`.

## Source correspondence

- `markov-estimation-arxiv.tex`:
  - Lemma `\ref{lem: ratio between Markov with flip close to half and GM}`:
    `markovTailProb`, `markovTailProb_half`, `markovTailProb_div_half_bounds`,
    `lem10_markovTailProb_ratio_bounds`, `lem10_markovTailProb_ratio_exact`,
    `lem10_markovTailProb_ratio_bounds_nat`.
  - Lemma `\ref{lem: change of measure bound for KL }`:
    `lem11_klDiv_le_pi_marginals_add_log`, `lem11_change_of_measure_klDiv`.
  - Lemma `\ref{lem: chi-square for d dimensional Gaussian mixture}`:
    `balancedGaussianMixture`, `lem12_chiSqDiv_balancedGaussianMixture_le`.
  - Lemma `\ref{lem:projective-spherical-code}`:
    `lem13_projective_spherical_code`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Real Set
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace Papers.arxiv_2206_02455

/-! ### 1. Markov Tail Path Probability Ratios (Lemma 10) -/

section Lemma10

/-- Tail path probability `P_δ(S₁^ℓ = s)` of a length-`ℓ` sign sequence `s : Fin ℓ → Bool` under
the stationary homogeneous binary symmetric Markov chain with flip probability `δ`. -/
noncomputable def markovTailProb (ℓ : ℕ) (δ : ℝ) (s : Fin ℓ → Bool) : ℝ :=
  ((markovSignMeasure ℓ δ).map tailPath).real {s}

/-- Definitional unfolding of `markovTailProb`. -/
lemma markovTailProb_def (ℓ : ℕ) (δ : ℝ) (s : Fin ℓ → Bool) :
    markovTailProb ℓ δ s = ((markovSignMeasure ℓ δ).map tailPath).real {s} := rfl

private lemma markovTailProb_zero (δ : ℝ) (s : Fin 0 → Bool) :
    markovTailProb 0 δ s = 1 := by
  have huniv : ({s} : Set (Fin 0 → Bool)) = Set.univ := by
    ext r; simp only [Set.mem_singleton_iff, Set.mem_univ, iff_true]; ext i; exact i.elim0
  rw [markovTailProb_def, huniv, probReal_univ]

/-- At flip probability `δ = 1 / 2`, every length-`ℓ` sign sequence has uniform probability
`2 ^ (-ℓ)`. -/
theorem markovTailProb_half (ℓ : ℕ) (s : Fin ℓ → Bool) :
    markovTailProb ℓ (1 / 2) s = (2 : ℝ)⁻¹ ^ ℓ := by
  cases ℓ with
  | zero => rw [markovTailProb_zero, pow_zero]
  | succ m =>
    rw [markovTailProb_def, markovSignMeasure_map_tailPath_real_singleton (by norm_num)
      (by norm_num) s]
    have hconst : ∀ j : Fin m,
        (if s j.succ = s j.castSucc then (1 : ℝ) - 1 / 2 else 1 / 2) = (2 : ℝ)⁻¹ := by
      intro j; split_ifs <;> norm_num
    simp_rw [hconst]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ]; ring

/-- General ratio sandwich between `markovTailProb ℓ δ s` and `markovTailProb ℓ (1 / 2) s` for
`0 ≤ δ ≤ 1 / 2`. -/
theorem markovTailProb_div_half_bounds {ℓ : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2)
    (s : Fin ℓ → Bool) :
    (2 * δ) ^ ℓ ≤ markovTailProb ℓ δ s / markovTailProb ℓ (1 / 2) s ∧
      markovTailProb ℓ δ s / markovTailProb ℓ (1 / 2) s ≤ (2 - 2 * δ) ^ ℓ := by
  cases ℓ with
  | zero => rw [markovTailProb_zero, markovTailProb_zero]; norm_num
  | succ m =>
    rw [markovTailProb_def, markovSignMeasure_map_tailPath_real_singleton h0 (by linarith) s,
      markovTailProb_half (m + 1) s]
    set P := ∏ j : Fin m, (if s j.succ = s j.castSucc then 1 - δ else δ)
    have hmul : (2 : ℝ) ^ m * P =
        ∏ j : Fin m, (if s j.succ = s j.castSucc then 2 - 2 * δ else 2 * δ) := by
      rw [show (2 : ℝ) ^ m = ∏ _j : Fin m, (2 : ℝ) by simp [Finset.prod_const],
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> ring
    have hratio : (1 / 2 * P) / (2⁻¹ ^ (m + 1) : ℝ) =
        ∏ j : Fin m, (if s j.succ = s j.castSucc then 2 - 2 * δ else 2 * δ) := by
      have h2ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
      rw [pow_succ]
      exact (by field_simp [h2ne]; rw [mul_assoc, ← mul_pow]; norm_num :
        (1 / 2 * P) / ((2 : ℝ)⁻¹ ^ m * 2⁻¹) = (2 : ℝ) ^ m * P).trans hmul
    rw [hratio]
    have hprod : ∀ t : Finset (Fin m),
        (2 * δ) ^ t.card ≤ ∏ j ∈ t, (if s j.succ = s j.castSucc then 2 - 2 * δ else 2 * δ) ∧
          (∏ j ∈ t, (if s j.succ = s j.castSucc then 2 - 2 * δ else 2 * δ)) ≤
            (2 - 2 * δ) ^ t.card := by
      intro t; classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ', pow_succ']
        have ht0 : 2 * δ ≤ if s a.succ = s a.castSucc then 2 - 2 * δ else 2 * δ := by
          split_ifs <;> linarith
        have ht1 : (if s a.succ = s a.castSucc then 2 - 2 * δ else 2 * δ) ≤ 2 - 2 * δ := by
          split_ifs <;> linarith
        exact ⟨mul_le_mul ht0 ih.1 (pow_nonneg (by linarith) _) (by linarith [ht0]),
          mul_le_mul ht1 ih.2 ((pow_nonneg (by linarith) _).trans ih.1) (by linarith)⟩
    obtain ⟨hlow_m, hhigh_m⟩ := hprod Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at hlow_m hhigh_m
    exact ⟨by rw [pow_succ]; exact (mul_le_of_le_one_right (pow_nonneg (by linarith) _)
        (by linarith)).trans hlow_m,
      hhigh_m.trans (by
        rw [pow_succ]
        have hge1 : (1 : ℝ) ≤ 2 - 2 * δ := by linarith
        exact le_mul_of_one_le_right (pow_nonneg (by linarith) _) hge1)⟩

lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h1 : (5 : ℝ) / 6 ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 6) h1
    rwa [← Real.exp_neg, neg_neg, inv_div] at hinv
  have hpow : Real.exp 1 = Real.exp (1 / 6 : ℝ) ^ (6 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
  exact hpow ▸ (pow_le_pow_left₀ (Real.exp_pos _).le h2 6).trans (by norm_num)

private lemma exp_inv_nat_le {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (1 / (n : ℝ)) ≤ 1 + 2 / (n : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa using exp_one_le_three.trans (by norm_num)
  · have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    set x : ℝ := 1 / (n : ℝ)
    have hx_nn : 0 ≤ x := by dsimp [x]; positivity
    have hx_le : x ≤ 1 / 2 := by
      dsimp [x]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h1x_pos : 0 < 1 - x := by linarith
    have h := inv_anti₀ h1x_pos (by linarith [Real.add_one_le_exp (-x)] : 1 - x ≤ Real.exp (-x))
    rw [← Real.exp_neg, neg_neg] at h
    have hinv_le : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_le_iff_one_le_mul₀ h1x_pos]
      have hmul : (1 + 2 * x) * (1 - x) = 1 + x * (1 - 2 * x) := by ring
      rw [hmul]; linarith [mul_nonneg hx_nn (by linarith : 0 ≤ 1 - 2 * x)]
    simpa [x, div_eq_mul_inv, mul_comm] using h.trans hinv_le

lemma markovCorr_rpow_le_inv_sq {n : ℕ} (hn : 1 ≤ n) {δ r : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hr : Real.log n / δ ≤ r) :
    markovCorr δ ^ r ≤ 1 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hr_nn : 0 ≤ r := le_trans (div_nonneg hlog_nn hδ0.le) hr
  rcases hr_nn.eq_or_lt with rfl | hr_pos
  · have hlog_eq : Real.log n = 0 := le_antisymm (by linarith [(div_le_iff₀ hδ0).mp hr]) hlog_nn
    have hn_eq : (n : ℝ) = 1 := by
      have := congrArg Real.exp hlog_eq; rwa [Real.exp_log hn_pos, Real.exp_zero] at this
    rw [Real.rpow_zero, hn_eq]; norm_num
  · have hρ_exp : markovCorr δ ≤ Real.exp (-2 * δ) := by
      rw [markovCorr_def]; linarith [Real.add_one_le_exp (-2 * δ)]
    have hdr : Real.log n ≤ δ * r := by linarith [(div_le_iff₀ hδ0).mp hr, mul_comm r δ]
    calc markovCorr δ ^ r
        ≤ Real.exp (-2 * δ) ^ r := Real.rpow_le_rpow (markovCorr_nonneg hδ1) hρ_exp hr_pos.le
      _ = Real.exp (-2 * δ * r) := by rw [← Real.exp_mul]
      _ ≤ Real.exp (-2 * Real.log n) := Real.exp_le_exp.mpr (by nlinarith)
      _ = 1 / (n : ℝ) ^ 2 := by
          rw [show -2 * Real.log n = -(Real.log ((n : ℝ) ^ 2)) by rw [Real.log_pow]; ring,
            Real.exp_neg, Real.exp_log (pow_pos hn_pos 2), one_div]

/-- Uniform ratio bounds between the Markov sign distribution with effective flip probability
`δbar = (1 - (1 - 2δ)^r) / 2` and the uniform sign distribution whenever `Real.log n / δ ≤ r` and
`ℓ ≤ n`. -/
theorem lem10_markovTailProb_ratio_bounds {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : ℓ ≤ n) {δ r : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hr : Real.log n / δ ≤ r) (s : Fin ℓ → Bool) :
    let δbar := (1 - markovCorr δ ^ r) / 2
    1 - 1 / (n : ℝ) ≤ markovTailProb ℓ δbar s / markovTailProb ℓ (1 / 2) s ∧
      markovTailProb ℓ δbar s / markovTailProb ℓ (1 / 2) s ≤ 1 + 2 / (n : ℝ) := by
  intro δbar
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set u : ℝ := markovCorr δ ^ r
  have hu_nn : 0 ≤ u := Real.rpow_nonneg (markovCorr_nonneg hδ1) r
  have hu_le_inv : u ≤ 1 / (n : ℝ) ^ 2 := markovCorr_rpow_le_inv_sq hn hδ0 hδ1 hr
  have hinv_le_one : 1 / (n : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (sq_nonneg _)
  obtain ⟨hlow, hhigh⟩ := markovTailProb_div_half_bounds (δ := δbar)
    (by dsimp [δbar, u]; linarith) (by dsimp [δbar, u]; linarith) s
  rw [show 2 * δbar = 1 - u by dsimp [δbar, u]; ring] at hlow
  rw [show 2 - 2 * δbar = 1 + u by dsimp [δbar, u]; ring] at hhigh
  constructor
  · have hbern : 1 + (n : ℝ) * (-(1 / (n : ℝ) ^ 2)) ≤ (1 + (-(1 / (n : ℝ) ^ 2))) ^ n :=
      one_add_mul_le_pow (by linarith) n
    have hpow_mono : (1 - 1 / (n : ℝ) ^ 2) ^ n ≤ (1 - u) ^ ℓ :=
      (pow_le_pow_of_le_one (by linarith) (by linarith) hℓ).trans
        (pow_le_pow_left₀ (by linarith) (by linarith) ℓ)
    have halg : 1 + (n : ℝ) * (-(1 / (n : ℝ) ^ 2)) = 1 - 1 / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    have hpow_sub : (1 - 1 / (n : ℝ) ^ 2) ^ n = (1 + (-(1 / (n : ℝ) ^ 2))) ^ n := by ring_nf
    linarith [hbern.trans (hpow_sub ▸ hpow_mono.trans hlow)]
  · have hpow_u : (1 + u) ^ ℓ ≤ (1 + 1 / (n : ℝ) ^ 2) ^ n :=
      (pow_le_pow_left₀ (by positivity) (by linarith) ℓ).trans
        (pow_le_pow_right₀ (by linarith) hℓ)
    have hexp1 : 1 + 1 / (n : ℝ) ^ 2 ≤ Real.exp (1 / (n : ℝ) ^ 2) := by
      linarith [Real.add_one_le_exp (1 / (n : ℝ) ^ 2)]
    have hpow_exp : (1 + 1 / (n : ℝ) ^ 2) ^ n ≤ Real.exp (1 / (n : ℝ)) := by
      calc (1 + 1 / (n : ℝ) ^ 2) ^ n
          ≤ Real.exp (1 / (n : ℝ) ^ 2) ^ n := pow_le_pow_left₀ (by positivity) hexp1 n
        _ = Real.exp ((n : ℝ) * (1 / (n : ℝ) ^ 2)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (1 / (n : ℝ)) := by congr 1; field_simp [hn_pos.ne']
    exact hhigh.trans (hpow_u.trans (hpow_exp.trans (exp_inv_nat_le hn)))

/-- Exact specialization of `lem10_markovTailProb_ratio_bounds` at `k = Real.log n / δ`. -/
theorem lem10_markovTailProb_ratio_exact {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : ℓ ≤ n) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (s : Fin ℓ → Bool) :
    let δbar := (1 - markovCorr δ ^ (Real.log n / δ)) / 2
    1 - 1 / (n : ℝ) ≤ markovTailProb ℓ δbar s / markovTailProb ℓ (1 / 2) s ∧
      markovTailProb ℓ δbar s / markovTailProb ℓ (1 / 2) s ≤ 1 + 2 / (n : ℝ) :=
  lem10_markovTailProb_ratio_bounds hn hℓ hδ0 hδ1 le_rfl s

/-- Natural-number block-length specialization of `lem10_markovTailProb_ratio_bounds` for `k : ℕ`
with `Real.log n / δ ≤ k`. -/
theorem lem10_markovTailProb_ratio_bounds_nat {n ℓ k : ℕ} (hn : 1 ≤ n) (hℓ : ℓ ≤ n) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hk : Real.log n / δ ≤ k) (s : Fin ℓ → Bool) :
    let δbar := (1 - markovCorr δ ^ k) / 2
    1 - 1 / (n : ℝ) ≤ markovTailProb ℓ δbar s / markovTailProb ℓ (1 / 2) s ∧
      markovTailProb ℓ δbar s / markovTailProb ℓ (1 / 2) s ≤ 1 + 2 / (n : ℝ) := by
  simpa only [Real.rpow_natCast] using lem10_markovTailProb_ratio_bounds hn hℓ hδ0 hδ1 hk s

end Lemma10

/-! ### 2. Change-of-Measure KL Bound against Product of Marginals (Lemma 11) -/

section Lemma11

lemma isProbMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf .univ, Set.preimage_univ, measure_univ]⟩

lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  have : IsProbabilityMeasure (μ.map e) := isProbMap μ e.measurable
  have : IsProbabilityMeasure (ν.map e) := isProbMap ν e.measurable
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have hμ : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  have hν : (ν.map e).map e.symm = ν := by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  simpa only [hμ, hν] using klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

lemma probabilityMeasure_eq_of_subsingleton {α : Type*} [MeasurableSpace α]
    [Subsingleton α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ = ν := by
  ext s _
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · simp
  · rw [show s = Set.univ by ext y; simp [Subsingleton.elim y x, hx], measure_univ, measure_univ]

lemma klDiv_pi_fin_eq_sum :
    ∀ (ℓ : ℕ) {α : Fin ℓ → Type*} [∀ i, MeasurableSpace (α i)]
      (μ ν : (i : Fin ℓ) → Measure (α i))
      [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)],
      klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i : Fin ℓ, klDiv (μ i) (ν i)
  | 0, _, _, μ, ν, _, _ => by
      rw [probabilityMeasure_eq_of_subsingleton (Measure.pi μ) (Measure.pi ν), klDiv_self]; simp
  | ℓ + 1, α, _, μ, ν, _, _ => by
      let e := MeasurableEquiv.piFinSuccAbove α 0
      rw [← klDiv_map_measurableEquiv (Measure.pi μ) (Measure.pi ν) e,
        (measurePreserving_piFinSuccAbove (n := ℓ) μ 0).map_eq,
        (measurePreserving_piFinSuccAbove (n := ℓ) ν 0).map_eq,
        TauCeti.klDiv_prod_prod,
        klDiv_pi_fin_eq_sum ℓ (fun j ↦ μ (Fin.succAbove 0 j)) (fun j ↦ ν (Fin.succAbove 0 j)),
        Fin.sum_univ_succAbove _ 0]

lemma klDiv_pi_eq_sum {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : (i : ι) → Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i : ι, klDiv (μ i) (ν i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft μ e).map_eq, ← (measurePreserving_piCongrLeft ν e).map_eq,
    klDiv_map_measurableEquiv,
    klDiv_pi_fin_eq_sum (Fintype.card ι) (fun k ↦ μ (e k)) (fun k ↦ ν (e k))]
  exact Equiv.sum_comp e fun i ↦ klDiv (μ i) (ν i)

private lemma lintegral_pi_fin_prod :
    ∀ (ℓ : ℕ) {α : Fin ℓ → Type*} [∀ i, MeasurableSpace (α i)]
      (ν : (i : Fin ℓ) → Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
      (f : (i : Fin ℓ) → α i → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ u, (∏ i : Fin ℓ, f i (u i)) ∂(Measure.pi ν) = ∏ i : Fin ℓ, ∫⁻ x, f i x ∂(ν i)
  | 0, _, _, _, _, _, _ => by simp
  | ℓ + 1, α, _, ν, _, f, hf => by
      let e := MeasurableEquiv.piFinSuccAbove α 0
      let G : α 0 × ((j : Fin ℓ) → α (Fin.succAbove 0 j)) → ℝ≥0∞ :=
        fun p ↦ f 0 p.1 * ∏ j : Fin ℓ, f (Fin.succAbove 0 j) (p.2 j)
      have hG : Measurable G :=
        ((hf 0).comp measurable_fst).mul (Finset.measurable_prod Finset.univ fun j _ ↦
          (hf (Fin.succAbove 0 j)).comp ((measurable_pi_apply j).comp measurable_snd))
      simp_rw [show ∀ u : (i : Fin (ℓ + 1)) → α i, (∏ i, f i (u i)) = G (e u) from
        fun u ↦ by rw [Fin.prod_univ_succAbove _ 0]; rfl]
      rw [← lintegral_map hG e.measurable,
        (measurePreserving_piFinSuccAbove (n := ℓ) ν 0).map_eq]
      dsimp only [G]
      rw [lintegral_prod_mul (hf 0).aemeasurable
          (g := fun q : ((j : Fin ℓ) → α (Fin.succAbove 0 j)) ↦
            ∏ j : Fin ℓ, f (Fin.succAbove 0 j) (q j))
          (Finset.measurable_prod Finset.univ fun j _ ↦
            (hf (Fin.succAbove 0 j)).comp (measurable_pi_apply j)).aemeasurable,
        lintegral_pi_fin_prod ℓ (fun j ↦ ν (Fin.succAbove 0 j))
          (fun j ↦ f (Fin.succAbove 0 j)) (fun j ↦ hf (Fin.succAbove 0 j)),
        Fin.prod_univ_succAbove _ 0]

private lemma rnDeriv_pi_of_ac {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : (i : ι) → Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hac : ∀ i, μ i ≪ ν i) :
    (Measure.pi μ).rnDeriv (Measure.pi ν) =ᵐ[Measure.pi ν]
      fun u ↦ ∏ i : ι, (μ i).rnDeriv (ν i) (u i) := by
  let f : (i : ι) → α i → ℝ≥0∞ := fun i ↦ (μ i).rnDeriv (ν i)
  have hf : ∀ i, Measurable (f i) := fun i ↦ Measure.measurable_rnDeriv (μ i) (ν i)
  have hwd_i : ∀ i, (ν i).withDensity (f i) = μ i :=
    fun i ↦ Measure.withDensity_rnDeriv_eq (μ i) (ν i) (hac i)
  have hpi : Measure.pi μ = (Measure.pi ν).withDensity (fun u ↦ ∏ i : ι, f i (u i)) := by
    refine Measure.pi_eq (μ := μ)
      (μ' := (Measure.pi ν).withDensity (fun u ↦ ∏ i : ι, f i (u i))) fun s hs ↦ ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hind : (fun u : (i : ι) → α i ↦
        (Set.univ.pi s).indicator (fun v ↦ ∏ i : ι, f i (v i)) u) =
        fun u ↦ ∏ i : ι, (s i).indicator (f i) (u i) := by
      ext u; by_cases hu : u ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hu]
        exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hu i trivial) (f i)).symm
      · rw [Set.indicator_of_notMem hu]; simp only [Set.mem_univ_pi, not_forall] at hu
        obtain ⟨i₀, hi₀⟩ := hu
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let eMeas : ((k : Fin (Fintype.card ι)) → α (e k)) ≃ᵐ ((i : ι) → α i) :=
      MeasurableEquiv.piCongrLeft α e
    have hg : ∀ i, Measurable ((s i).indicator (f i)) := fun i ↦ (hf i).indicator (hs i)
    have hF : Measurable (fun u : (i : ι) → α i ↦ ∏ i : ι, (s i).indicator (f i) (u i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ (hg i).comp (measurable_pi_apply i)
    rw [hind, ← (measurePreserving_piCongrLeft ν e).map_eq, lintegral_map hF eMeas.measurable]
    have hprod_eq : ∀ v : (k : Fin (Fintype.card ι)) → α (e k),
        (∏ i : ι, (s i).indicator (f i) (eMeas v i)) =
          ∏ k, (s (e k)).indicator (f (e k)) (v k) := fun v ↦ by
      rw [← Equiv.prod_comp e fun i ↦ (s i).indicator (f i) (eMeas v i)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      dsimp only [eMeas]; rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    simp_rw [hprod_eq]
    rw [lintegral_pi_fin_prod (Fintype.card ι) (fun k ↦ ν (e k)) _ (fun k ↦ hg (e k)),
      Equiv.prod_comp e fun i ↦ ∫⁻ x, (s i).indicator (f i) x ∂(ν i)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i), hwd_i i]
  rw [hpi]
  exact Measure.rnDeriv_withDensity (Measure.pi ν)
    (Finset.measurable_prod Finset.univ fun i _ ↦ (hf i).comp (measurable_pi_apply i))

private lemma rnDeriv_le_const_of_le_smul {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure ν] {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hle : μ ≤ c • ν) : μ.rnDeriv ν ≤ᵐ[ν] fun _ ↦ c := by
  rw [Filter.EventuallyLE, ae_iff]
  set A := {x : α | ¬ μ.rnDeriv ν x ≤ c}
  have hA : MeasurableSet A := (measurableSet_le (μ.measurable_rnDeriv ν) measurable_const).compl
  have h1 : c * ν A + ∫⁻ x in A, (μ.rnDeriv ν x - c) ∂ν ≤ c * ν A := by
    rw [← setLIntegral_const A c, ← lintegral_add_left measurable_const]
    exact (setLIntegral_mono' hA fun x hx ↦
      (add_tsub_cancel_of_le (not_le.mp hx).le).le).trans
      ((Measure.setLIntegral_rnDeriv_le A).trans ((hle A).trans_eq (by simp)))
  have h0 : ∫⁻ x in A, (μ.rnDeriv ν x - c) ∂ν = 0 := nonpos_iff_eq_zero.mp <|
    (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top hc (measure_ne_top ν A))).mp
      (by simpa only [add_zero] using h1)
  have hae := (lintegral_eq_zero_iff ((μ.measurable_rnDeriv ν).sub measurable_const)).mp h0
  by_contra hne
  have : NeZero (ν.restrict A) := ⟨by simp [Measure.restrict_eq_zero, hne]⟩
  obtain ⟨x, hxA, hx0⟩ := ((ae_restrict_mem hA).and hae).exists
  exact (tsub_pos_iff_lt.mpr (not_le.mp hxA)).ne' hx0

/-- Change-of-measure relative-entropy bound against product-of-marginals distributions: if
probability measures `P` and `Q` on `(i : ι) → α i` satisfy `P ≤ βP • Ptilde` and
`Qtilde ≤ βQ • Q` for their marginal products `Ptilde` and `Qtilde`, then
`klDiv P Q ≤ klDiv Ptilde Qtilde + ENNReal.ofReal (Real.log (βP * βQ))`. -/
theorem lem11_klDiv_le_pi_marginals_add_log {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (P Q : Measure ((i : ι) → α i))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {βP βQ : ℝ}
    (hβP : 0 < βP) (hβQ : 0 < βQ)
    (hP : P ≤ ENNReal.ofReal βP • Measure.pi (fun i ↦ P.map (Function.eval i)))
    (hQ : Measure.pi (fun i ↦ Q.map (Function.eval i)) ≤ ENNReal.ofReal βQ • Q) :
    let Ptilde := Measure.pi (fun i ↦ P.map (Function.eval i))
    let Qtilde := Measure.pi (fun i ↦ Q.map (Function.eval i))
    klDiv P Q ≤ klDiv Ptilde Qtilde + ENNReal.ofReal (Real.log (βP * βQ)) := by
  intro Ptilde Qtilde
  have : ∀ i, IsProbabilityMeasure (P.map (Function.eval i)) :=
    fun i ↦ isProbMap P (measurable_pi_apply i)
  have : ∀ i, IsProbabilityMeasure (Q.map (Function.eval i)) :=
    fun i ↦ isProbMap Q (measurable_pi_apply i)
  have : IsProbabilityMeasure Ptilde := by dsimp [Ptilde]; infer_instance
  have : IsProbabilityMeasure Qtilde := by dsimp [Qtilde]; infer_instance
  have hβP_ge_one : 1 ≤ βP := by
    have h1 := hP Set.univ; simp only [measure_univ, smul_apply, smul_eq_mul, mul_one] at h1
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hβP.le] at h1
  have hβQ_ge_one : 1 ≤ βQ := by
    have h1 := hQ Set.univ; simp only [measure_univ, smul_apply, smul_eq_mul, mul_one] at h1
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hβQ.le] at h1
  have hlog_nn : 0 ≤ Real.log (βP * βQ) := Real.log_nonneg (by nlinarith)
  rcases eq_or_ne (klDiv Ptilde Qtilde) ⊤ with htop | hfin
  · rw [htop, top_add]; exact le_top
  · have hsum_kl := klDiv_pi_eq_sum (fun i ↦ P.map (Function.eval i))
      (fun i ↦ Q.map (Function.eval i))
    have hfin_i : ∀ i : ι, klDiv (P.map (Function.eval i)) (Q.map (Function.eval i)) ≠ ⊤ :=
      fun i htop_i ↦ hfin (hsum_kl ▸ ENNReal.sum_eq_top.mpr ⟨i, Finset.mem_univ i, htop_i⟩)
    have hac_i : ∀ i : ι, P.map (Function.eval i) ≪ Q.map (Function.eval i) :=
      fun i ↦ (klDiv_ne_top_iff.mp (hfin_i i)).1
    have hint_i : ∀ i : ι,
        Integrable (llr (P.map (Function.eval i)) (Q.map (Function.eval i)))
          (P.map (Function.eval i)) :=
      fun i ↦ (klDiv_ne_top_iff.mp (hfin_i i)).2
    obtain ⟨hac_tilde, _⟩ := klDiv_ne_top_iff.mp hfin
    have hac_P_Ptilde : P ≪ Ptilde := Measure.AbsolutelyContinuous.mk fun s _ hs ↦
      nonpos_iff_eq_zero.mp <| (hP s).trans_eq (by rw [smul_apply, hs, smul_zero])
    have hac_Qtilde_Q : Qtilde ≪ Q := Measure.AbsolutelyContinuous.mk fun s _ hs ↦
      nonpos_iff_eq_zero.mp <| (hQ s).trans_eq (by rw [smul_apply, hs, smul_zero])
    have hac_P_Qtilde : P ≪ Qtilde := hac_P_Ptilde.trans hac_tilde
    have hac_P_Q : P ≪ Q := hac_P_Qtilde.trans hac_Qtilde_Q
    have hrn_pi := hac_tilde.ae_le
      (rnDeriv_pi_of_ac (fun i ↦ P.map (Function.eval i)) (fun i ↦ Q.map (Function.eval i)) hac_i)
    have hlt_i_ae : ∀ᵐ u ∂Ptilde, ∀ i : ι,
        (P.map (Function.eval i)).rnDeriv (Q.map (Function.eval i)) (u i) < ⊤ := by
      rw [ae_all_iff]; intro i
      have hmp := measurePreserving_eval (fun j ↦ P.map (Function.eval j)) i
      have hae_map : ∀ᵐ x ∂(Ptilde.map (Function.eval i)),
          (P.map (Function.eval i)).rnDeriv (Q.map (Function.eval i)) x < ⊤ := by
        dsimp only [Ptilde]; rw [hmp.map_eq]
        exact (hac_i i).ae_le ((P.map (Function.eval i)).rnDeriv_lt_top _)
      exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hae_map
    have hllr_tilde_ae : llr Ptilde Qtilde =ᵐ[Ptilde]
        fun u ↦ ∑ i : ι, llr (P.map (Function.eval i)) (Q.map (Function.eval i)) (u i) := by
      filter_upwards [hrn_pi, Measure.rnDeriv_pos hac_tilde,
        hac_tilde.ae_le (Ptilde.rnDeriv_lt_top Qtilde), hlt_i_ae] with u hprod hpos hlt _
      have hprod_toReal : (Ptilde.rnDeriv Qtilde u).toReal =
          ∏ i : ι, ((P.map (Function.eval i)).rnDeriv (Q.map (Function.eval i)) (u i)).toReal := by
        rw [hprod, ENNReal.toReal_prod]
      have hpos_toReal : 0 < (Ptilde.rnDeriv Qtilde u).toReal :=
        ENNReal.toReal_pos hpos.ne' hlt.ne
      rw [hprod_toReal] at hpos_toReal
      have hfac_ne : ∀ i ∈ (Finset.univ : Finset ι),
          ((P.map (Function.eval i)).rnDeriv (Q.map (Function.eval i)) (u i)).toReal ≠ 0 := by
        intro i _ h0
        have hp0 := Finset.prod_eq_zero
          (f := fun j ↦ ((P.map (Function.eval j)).rnDeriv (Q.map (Function.eval j)) (u j)).toReal)
          (Finset.mem_univ i) h0
        exact (lt_irrefl 0 (hp0 ▸ hpos_toReal)).elim
      change Real.log (Ptilde.rnDeriv Qtilde u).toReal = _
      rw [hprod_toReal, Real.log_prod hfac_ne]; rfl
    have hllr_tilde_P_ae := hac_P_Ptilde.ae_le hllr_tilde_ae
    have hint_coord_P : ∀ i : ι, Integrable (fun u : (j : ι) → α j ↦
        llr (P.map (Function.eval i)) (Q.map (Function.eval i)) (u i)) P :=
      fun i ↦ (integrable_map_measure (measurable_llr _ _).aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp (hint_i i)
    have hint_coord_Ptilde : ∀ i : ι, Integrable (fun u : (j : ι) → α j ↦
        llr (P.map (Function.eval i)) (Q.map (Function.eval i)) (u i)) Ptilde := fun i ↦ by
      have hmp := measurePreserving_eval (fun j ↦ P.map (Function.eval j)) i
      exact (integrable_map_measure (measurable_llr _ _).aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp (hmp.map_eq.symm ▸ hint_i i)
    have hint_finset : ∀ {μ : Measure ((j : ι) → α j)}
        {g : ι → ((j : ι) → α j) → ℝ} (_ : ∀ i, Integrable (g i) μ) (s : Finset ι),
        Integrable (fun u ↦ ∑ i ∈ s, g i u) μ ∧
          (∫ u, (∑ i ∈ s, g i u) ∂μ) = ∑ i ∈ s, ∫ u, g i u ∂μ := by
      intro μ g hg s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ⟨(hg a).add ih.1, by rw [integral_add (hg a) ih.1, ih.2]⟩
    have hint_tilde_P : Integrable (llr Ptilde Qtilde) P :=
      (integrable_congr hllr_tilde_P_ae).mpr (hint_finset hint_coord_P Finset.univ).1
    have hint_eq : ∫ u, llr Ptilde Qtilde u ∂P = (klDiv Ptilde Qtilde).toReal := by
      rw [toReal_klDiv_of_measure_eq hac_tilde (by simp),
        integral_congr_ae hllr_tilde_P_ae, integral_congr_ae hllr_tilde_ae,
        (hint_finset hint_coord_P Finset.univ).2, (hint_finset hint_coord_Ptilde Finset.univ).2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmp := measurePreserving_eval (fun j ↦ P.map (Function.eval j)) i
      have h1 := integral_map (measurable_pi_apply i).aemeasurable
        (measurable_llr (P.map (Function.eval i)) (Q.map (Function.eval i))).aestronglyMeasurable
        (μ := P)
      have h2 := integral_map (measurable_pi_apply i).aemeasurable
        (measurable_llr (P.map (Function.eval i)) (Q.map (Function.eval i))).aestronglyMeasurable
        (μ := Ptilde)
      rw [hmp.map_eq] at h2; exact h1.symm.trans h2
    have hllr_upper_ae : ∀ᵐ u ∂P, llr P Q u ≤ llr Ptilde Qtilde u + Real.log (βP * βQ) := by
      filter_upwards [TauCeti.llr_add_llr hac_P_Qtilde hac_P_Q,
        TauCeti.llr_add_llr hac_P_Ptilde hac_P_Qtilde,
        hac_P_Ptilde.ae_le (rnDeriv_le_const_of_le_smul ENNReal.ofReal_ne_top hP),
        hac_P_Q.ae_le (rnDeriv_le_const_of_le_smul ENNReal.ofReal_ne_top hQ),
        Measure.rnDeriv_pos hac_P_Ptilde, hac_P_Ptilde.ae_le (P.rnDeriv_lt_top Ptilde),
        hac_P_Qtilde.ae_le (Measure.rnDeriv_pos hac_Qtilde_Q),
        hac_P_Q.ae_le (Qtilde.rnDeriv_lt_top Q)] with
        u hc1 hc2 hPle hQle hPpos hPlt hQpos hQlt
      have hl1 : llr P Ptilde u ≤ Real.log βP :=
        Real.log_le_log (ENNReal.toReal_pos hPpos.ne' hPlt.ne) <| by
          simpa only [ENNReal.toReal_ofReal hβP.le] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hPle
      have hl2 : llr Qtilde Q u ≤ Real.log βQ :=
        Real.log_le_log (ENNReal.toReal_pos hQpos.ne' hQlt.ne) <| by
          simpa only [ENNReal.toReal_ofReal hβQ.le] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hQle
      simp only [Pi.add_apply] at hc1 hc2
      rw [show llr P Q u = llr P Ptilde u + llr Ptilde Qtilde u + llr Qtilde Q u by linarith,
        Real.log_mul hβP.ne' hβQ.ne']; linarith
    have hint_inv : Integrable (fun u ↦ ((P.rnDeriv Q u).toReal)⁻¹) P := by
      refine (integrable_toReal_rnDeriv_mul_iff hac_P_Q).mp <|
        (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
          (.of_forall fun u ↦ ?_)
      rcases eq_or_ne ((P.rnDeriv Q u).toReal) 0 with h0 | h0 <;> simp [h0]
    have hllr_lower_ae : ∀ᵐ u ∂P, -((P.rnDeriv Q u).toReal)⁻¹ ≤ llr P Q u := by
      filter_upwards [Measure.rnDeriv_pos hac_P_Q, hac_P_Q.ae_le (P.rnDeriv_lt_top Q)]
        with u hpos hlt
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (ENNReal.toReal_pos hpos.ne' hlt.ne))
      rw [Real.log_inv] at hlog; rw [llr_def]; linarith
    have hint_tilde_add : Integrable (fun u ↦ llr Ptilde Qtilde u + Real.log (βP * βQ)) P :=
      hint_tilde_P.add (integrable_const (Real.log (βP * βQ)))
    have hint_PQ : Integrable (llr P Q) P := by
      refine (hint_inv.add hint_tilde_add.norm).mono'
        (measurable_llr P Q).aestronglyMeasurable ?_
      filter_upwards [hllr_upper_ae, hllr_lower_ae] with u hup hlow
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
      have hinv_nn : 0 ≤ ((P.rnDeriv Q u).toReal)⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
      have hge := le_abs_self (llr Ptilde Qtilde u + Real.log (βP * βQ))
      have hnn := abs_nonneg (llr Ptilde Qtilde u + Real.log (βP * βQ))
      exact ⟨by linarith, by linarith⟩
    have hint_le : ∫ u, llr P Q u ∂P ≤ (klDiv Ptilde Qtilde).toReal + Real.log (βP * βQ) :=
      (integral_mono_ae hint_PQ hint_tilde_add hllr_upper_ae).trans_eq <| by
        rw [integral_add hint_tilde_P (integrable_const (Real.log (βP * βQ))),
          integral_const, probReal_univ, one_smul, hint_eq]
    rw [klDiv_of_ac_of_integrable hac_P_Q hint_PQ, probReal_univ, probReal_univ,
      add_sub_cancel_right]
    exact (ENNReal.ofReal_le_ofReal hint_le).trans_eq <| by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hlog_nn, ENNReal.ofReal_toReal hfin]

/-- Euclidean-sequence specialization of `lem11_klDiv_le_pi_marginals_add_log` on
`Fin ℓ → EuclideanSpace ℝ (Fin d)`. -/
theorem lem11_change_of_measure_klDiv {ℓ d : ℕ}
    (P Q : Measure (Fin ℓ → EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {βP βQ : ℝ}
    (hβP : 0 < βP) (hβQ : 0 < βQ)
    (hP : P ≤ ENNReal.ofReal βP • Measure.pi (fun i ↦ P.map (Function.eval i)))
    (hQ : Measure.pi (fun i ↦ Q.map (Function.eval i)) ≤ ENNReal.ofReal βQ • Q) :
    let Ptilde := Measure.pi (fun i ↦ P.map (Function.eval i))
    let Qtilde := Measure.pi (fun i ↦ Q.map (Function.eval i))
    klDiv P Q ≤ klDiv Ptilde Qtilde + ENNReal.ofReal (Real.log (βP * βQ)) :=
  lem11_klDiv_le_pi_marginals_add_log P Q hβP hβQ hP hQ

end Lemma11

/-! ### 3. Chi-Square Divergence of Balanced Gaussian Mixtures (Lemma 12) -/

section Lemma12

/-- Balanced two-component isotropic Gaussian mixture `(1/2) N(θ, σ² I_d) + (1/2) N(-θ, σ² I_d)`
on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def balancedGaussianMixture (d : ℕ) (σ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (1 / 2 : ℝ≥0∞) • multivariateGaussian θ ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) +
    (1 / 2 : ℝ≥0∞) • multivariateGaussian (-θ) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional unfolding of `balancedGaussianMixture`. -/
lemma balancedGaussianMixture_def (d : ℕ) (σ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    balancedGaussianMixture d σ θ =
      (1 / 2 : ℝ≥0∞) • multivariateGaussian θ ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        (1 / 2 : ℝ≥0∞) • multivariateGaussian (-θ)
          ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

instance isProbabilityMeasure_balancedGaussianMixture (d : ℕ) (σ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (balancedGaussianMixture d σ θ) where
  measure_univ := by
    simp only [balancedGaussianMixture_def, add_apply, smul_apply, measure_univ, smul_eq_mul,
      mul_one]
    exact ENNReal.add_halves 1

/-- Single-coordinate marginal `(gaussianMarkovMeasure ℓ d δ θ).map (Function.eval i)` of the
stationary Gaussian-Markov model equals `balancedGaussianMixture d 1 θ` for all `δ ∈ [0, 1]`. -/
theorem gaussianMarkovMeasure_map_eval {ℓ d : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin ℓ) :
    (gaussianMarkovMeasure ℓ d δ θ).map (Function.eval i) = balancedGaussianMixture d 1 θ := by
  rw [gaussianMarkovMeasure_def,
    Measure.map_map (measurable_pi_apply i) (measurable_gaussianMarkovSample θ)]
  let f : (Fin (ℓ + 1) → Bool) × (Fin ℓ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun sz ↦ signVal (sz.1 i.succ) • θ + sz.2 i
  change (gaussianMarkovJointMeasure ℓ d δ).map f = _
  rw [gaussianMarkovJointMeasure_def]
  have hpi : ∀ b : Bool, markovSignMeasure ℓ δ {s : Fin (ℓ + 1) → Bool | s i.succ = b} = 1 / 2 := by
    intro b
    rw [← ofReal_measureReal (measure_ne_top _ _),
      markovSignMeasure_site_bool (n := ℓ) hδ0 hδ1 i.succ b, ENNReal.ofReal_div_of_pos two_pos]
    norm_num
  have hzi : (stdGaussianNoiseMeasure ℓ d).map (fun z : Fin ℓ → EuclideanSpace ℝ (Fin d) ↦ z i) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    (measurePreserving_eval (fun _ : Fin ℓ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) i).map_eq
  have hshift : ∀ v : EuclideanSpace ℝ (Fin d),
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun w ↦ v + w) =
        multivariateGaussian v ((1 : ℝ) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := fun v ↦ by
    simpa [multivariateGaussian_zero_one] using
      TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one v 1
  ext A hA
  have hf_meas : Measurable f :=
    ((measurable_signVal.comp ((measurable_pi_apply i.succ).comp measurable_fst)).smul_const θ).add
      ((measurable_pi_apply i).comp measurable_snd)
  rw [Measure.map_apply hf_meas hA, Measure.prod_apply (hA.preimage hf_meas)]
  have hsplit_s : ∀ s : Fin (ℓ + 1) → Bool,
      stdGaussianNoiseMeasure ℓ d (Prod.mk s ⁻¹' (f ⁻¹' A)) =
        if s i.succ then multivariateGaussian θ ((1 : ℝ) ^ 2 • 1) A
        else multivariateGaussian (-θ) ((1 : ℝ) ^ 2 • 1) A := fun s ↦ by
    cases hs : s i.succ <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · rw [← hshift (-θ), ← hzi, Measure.map_apply (measurable_const_add (-θ)) hA,
        Measure.map_apply (measurable_pi_apply i) (hA.preimage (measurable_const_add (-θ)))]
      congr 1; ext z; simp [f, hs]
    · rw [← hshift θ, ← hzi, Measure.map_apply (measurable_const_add θ) hA,
        Measure.map_apply (measurable_pi_apply i) (hA.preimage (measurable_const_add θ))]
      congr 1; ext z; simp [f, hs]
  simp_rw [hsplit_s]
  let S_t : Set (Fin (ℓ + 1) → Bool) := {s | s i.succ = true}
  let S_f : Set (Fin (ℓ + 1) → Bool) := {s | s i.succ = false}
  have huniv : (Set.univ : Set (Fin (ℓ + 1) → Bool)) = S_t ∪ S_f := by
    ext s; cases hs : s i.succ <;> simp [S_t, S_f, hs]
  have hdisj : Disjoint S_t S_f := by rw [Set.disjoint_left]; intro s h1 h2; simp_all [S_t, S_f]
  rw [← setLIntegral_univ, huniv, lintegral_union (.of_discrete) hdisj]
  have hl_branch : ∀ b : Bool,
      (∫⁻ s in {s : Fin (ℓ + 1) → Bool | s i.succ = b},
        (if s i.succ = true then multivariateGaussian θ ((1 : ℝ) ^ 2 • 1) A
         else multivariateGaussian (-θ) ((1 : ℝ) ^ 2 • 1) A) ∂(markovSignMeasure ℓ δ)) =
      (1 / 2 : ℝ≥0∞) *
        (if b then multivariateGaussian θ ((1 : ℝ) ^ 2 • 1) A
         else multivariateGaussian (-θ) ((1 : ℝ) ^ 2 • 1) A) := fun b ↦ by
    have hcongr : ∫⁻ s in {s : Fin (ℓ + 1) → Bool | s i.succ = b},
        (if s i.succ = true then multivariateGaussian θ ((1 : ℝ) ^ 2 • 1) A
         else multivariateGaussian (-θ) ((1 : ℝ) ^ 2 • 1) A) ∂(markovSignMeasure ℓ δ) =
        ∫⁻ _ in {s : Fin (ℓ + 1) → Bool | s i.succ = b},
          (if b then multivariateGaussian θ ((1 : ℝ) ^ 2 • 1) A
           else multivariateGaussian (-θ) ((1 : ℝ) ^ 2 • 1) A) ∂(markovSignMeasure ℓ δ) :=
      setLIntegral_congr_fun (.of_discrete) fun s hs ↦ by
        have hsb : s i.succ = b := Set.mem_ofPred_eq.mp hs
        simp [hsb]
    rw [hcongr, setLIntegral_const, hpi b, mul_comm]
  rw [hl_branch true, hl_branch false]
  simp only [balancedGaussianMixture_def, add_apply, smul_apply, smul_eq_mul, ite_true,
    Bool.false_eq_true, ite_false]

/-- At unit noise scale `σ = 1`, `balancedGaussianMixture d 1 θ` coincides with the single-sample
observation marginal `(gaussianMarkovMeasure 1 d (1 / 2) θ).map (fun x ↦ x 0)`. -/
theorem gaussianMarkovMeasure_one_half_map_zero (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    (gaussianMarkovMeasure 1 d (1 / 2) θ).map (fun x ↦ x 0) = balancedGaussianMixture d 1 θ :=
  gaussianMarkovMeasure_map_eval (by norm_num) (by norm_num) θ 0

lemma chiSqDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] (e : α ≃ᵐ β) :
    chiSqDiv (μ.map e) (ν.map e) = chiSqDiv μ ν := by
  have : SigmaFinite (μ.map e) := e.sigmaFinite_map
  have : SigmaFinite (ν.map e) := e.sigmaFinite_map
  have hac_iff : μ.map e ≪ ν.map e ↔ μ ≪ ν := ⟨fun h ↦ by
    have hμ : (μ.map e).map e.symm = μ := by
      rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
    have hν : (ν.map e).map e.symm = ν := by
      rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
    simpa only [hμ, hν] using h.map e.symm.measurable, fun h ↦ h.map e.measurable⟩
  by_cases hac : μ ≪ ν
  · rw [chiSqDiv_of_ac (hac_iff.mpr hac), chiSqDiv_of_ac hac]
    have hwd : μ.map e = (ν.map e).withDensity (μ.rnDeriv ν ∘ e.symm) := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν hac]
      exact e.map_withDensity ν (μ.rnDeriv ν)
    have hrn : (μ.map e).rnDeriv (ν.map e) =ᵐ[ν.map e] (μ.rnDeriv ν ∘ e.symm) :=
      hwd ▸ Measure.rnDeriv_withDensity (ν.map e) ((μ.measurable_rnDeriv ν).comp e.symm.measurable)
    have hcongr : ∫⁻ y, ENNReal.ofReal ((((μ.map e).rnDeriv (ν.map e) y).toReal - 1) ^ 2)
        ∂(ν.map e) =
        ∫⁻ y, ENNReal.ofReal (((μ.rnDeriv ν (e.symm y)).toReal - 1) ^ 2) ∂(ν.map e) :=
      lintegral_congr_ae (hrn.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy]; rfl)
    rw [hcongr, lintegral_map (by fun_prop) e.measurable]
    simp only [MeasurableEquiv.symm_apply_apply]
  · rw [chiSqDiv_of_not_ac (mt hac_iff.mp hac), chiSqDiv_of_not_ac hac]

lemma balancedGaussianMixture_map_inv_smul (d : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
      (Homeomorph.smulOfNeZero σ⁻¹ (inv_ne_zero hσ.ne')).toMeasurableEquiv
    (balancedGaussianMixture d σ θ).map e = balancedGaussianMixture d 1 (σ⁻¹ • θ) := by
  intro e
  have he_apply : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      fun z ↦ (0 : EuclideanSpace ℝ (Fin d)) + σ⁻¹ • z := by ext z i; simp [e]
  have hpsd : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hcov : (σ⁻¹) ^ 2 • ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (1 ^ 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hσ.ne'), one_pow]
  have hcomp (v : EuclideanSpace ℝ (Fin d)) :
      (multivariateGaussian v ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).map e =
        multivariateGaussian (σ⁻¹ • v) ((1 ^ 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [he_apply, TauCeti.Probability.map_add_smul_multivariateGaussian v hpsd 0 σ⁻¹, zero_add,
      hcov]
  ext A hA
  simp only [balancedGaussianMixture_def, Measure.map_apply e.measurable hA, add_apply, smul_apply]
  rw [← Measure.map_apply e.measurable hA, ← Measure.map_apply e.measurable hA,
    hcomp θ, hcomp (-θ), smul_neg]

private lemma multivariateGaussian_one_eq_stdGaussian_withDensity (d : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussian θ ((1 ^ 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (⟪θ, y⟫ - ‖θ‖ ^ 2 / 2))) := by
  rw [one_pow, one_smul, ← multivariateGaussian_zero_one,
    TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one θ,
    TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0,
    ← withDensity_mul volume (TauCeti.Probability.measurable_multivariateGaussianPDF 0 1)
      (by fun_prop)]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Pi.mul_apply, TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def, Matrix.det_one, Real.one_rpow, mul_one,
    inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm y θ]; ring

private lemma balancedGaussianMixture_one_eq_withDensity (d : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    balancedGaussianMixture d 1 θ =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2) * Real.cosh ⟪θ, y⟫)) := by
  ext A hA
  rw [balancedGaussianMixture_def, multivariateGaussian_one_eq_stdGaussian_withDensity d θ,
    multivariateGaussian_one_eq_stdGaussian_withDensity d (-θ),
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    withDensity_apply _ hA, withDensity_apply _ hA, withDensity_apply _ hA,
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun y ↦ ?_
  simp only [inner_neg_left, norm_neg]
  rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos]; norm_num,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [Real.cosh_eq, sub_eq_add_neg ⟪θ, y⟫ (‖θ‖ ^ 2 / 2), sub_eq_add_neg (-⟪θ, y⟫) (‖θ‖ ^ 2 / 2),
    Real.exp_add, Real.exp_add]
  ring_nf

private lemma integrable_exp_inner_stdGaussian {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ Real.exp ⟪w, y⟫) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rw [← multivariateGaussian_zero_one]
  have h1 : (1 : ℝ) ∈ integrableExpSet (fun y ↦ ⟪w, y⟫) (multivariateGaussian 0 1) := by
    rw [TauCeti.Probability.integrableExpSet_inner_multivariateGaussian]; trivial
  simpa [integrableExpSet] using h1

private lemma integral_exp_inner_stdGaussian {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    ∫ y, Real.exp ⟪w, y⟫ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = Real.exp (‖w‖ ^ 2 / 2) := by
  rw [← multivariateGaussian_zero_one]
  have h := TauCeti.Probability.mgf_inner_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) w Matrix.PosSemidef.one 1
  simp only [ProbabilityTheory.mgf, one_mul, inner_zero_right, zero_add,
    Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq] at h
  rw [h]; congr 1; ring

private lemma cosh_mul_cosh_inner_eq {d : ℕ} (u v y : EuclideanSpace ℝ (Fin d)) :
    Real.cosh ⟪u, y⟫ * Real.cosh ⟪v, y⟫ =
      (1 / 4 : ℝ) * ((Real.exp ⟪u + v, y⟫ + Real.exp ⟪-(u + v), y⟫) +
        (Real.exp ⟪u - v, y⟫ + Real.exp ⟪-(u - v), y⟫)) := by
  rw [Real.cosh_eq, Real.cosh_eq, inner_neg_left, inner_neg_left, inner_add_left, inner_sub_left,
    show -(⟪u, y⟫ + ⟪v, y⟫) = -⟪u, y⟫ + -⟪v, y⟫ by ring,
    show -(⟪u, y⟫ - ⟪v, y⟫) = -⟪u, y⟫ + ⟪v, y⟫ by ring,
    show ⟪u, y⟫ - ⟪v, y⟫ = ⟪u, y⟫ + -⟪v, y⟫ by ring,
    Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
  ring

private lemma integrable_cosh_mul_cosh_stdGaussian {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ Real.cosh ⟪u, y⟫ * Real.cosh ⟪v, y⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  simp_rw [cosh_mul_cosh_inner_eq u v]
  exact (((integrable_exp_inner_stdGaussian (u + v)).add
    (integrable_exp_inner_stdGaussian (-(u + v)))).add
    ((integrable_exp_inner_stdGaussian (u - v)).add
    (integrable_exp_inner_stdGaussian (-(u - v))))).const_mul _

private lemma integral_cosh_mul_cosh_stdGaussian {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ∫ y, Real.cosh ⟪u, y⟫ * Real.cosh ⟪v, y⟫ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      Real.exp ((‖u‖ ^ 2 + ‖v‖ ^ 2) / 2) * Real.cosh ⟪u, v⟫ := by
  simp_rw [cosh_mul_cosh_inner_eq u v]
  rw [integral_const_mul,
    integral_add (f := fun y ↦ Real.exp ⟪u + v, y⟫ + Real.exp ⟪-(u + v), y⟫)
      (g := fun y ↦ Real.exp ⟪u - v, y⟫ + Real.exp ⟪-(u - v), y⟫)
      ((integrable_exp_inner_stdGaussian (u + v)).add
        (integrable_exp_inner_stdGaussian (-(u + v))))
      ((integrable_exp_inner_stdGaussian (u - v)).add
        (integrable_exp_inner_stdGaussian (-(u - v)))),
    integral_add (f := fun y ↦ Real.exp ⟪u + v, y⟫) (g := fun y ↦ Real.exp ⟪-(u + v), y⟫)
      (integrable_exp_inner_stdGaussian (u + v)) (integrable_exp_inner_stdGaussian (-(u + v))),
    integral_add (f := fun y ↦ Real.exp ⟪u - v, y⟫) (g := fun y ↦ Real.exp ⟪-(u - v), y⟫)
      (integrable_exp_inner_stdGaussian (u - v)) (integrable_exp_inner_stdGaussian (-(u - v))),
    integral_exp_inner_stdGaussian, integral_exp_inner_stdGaussian,
    integral_exp_inner_stdGaussian, integral_exp_inner_stdGaussian,
    norm_neg, norm_neg, norm_add_sq_real, norm_sub_sq_real, Real.cosh_eq]
  rw [show (‖u‖ ^ 2 + 2 * ⟪u, v⟫ + ‖v‖ ^ 2) / 2 = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 + ⟪u, v⟫ by ring,
    show (‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2) / 2 = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 + (-⟪u, v⟫) by ring,
    Real.exp_add, Real.exp_add]
  ring

private lemma one_le_cosh_real (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]; linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

private lemma sinh_le_two_mul_of_mem_Icc {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.sinh z ≤ 2 * z := by
  have h1 : 1 - z / 2 ≤ Real.exp (-(z / 2)) := by linarith [Real.add_one_le_exp (-(z / 2))]
  have hpos : 0 < 1 - z / 2 := by linarith
  have h2 : Real.exp (z / 2) ≤ (1 - z / 2)⁻¹ := by
    have hinv := inv_anti₀ hpos h1; rwa [← Real.exp_neg, neg_neg] at hinv
  have h3 : Real.exp z ≤ ((1 - z / 2)⁻¹) ^ 2 := by
    rw [show Real.exp z = Real.exp (z / 2) ^ 2 by rw [sq, ← Real.exp_add]; ring_nf]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h2 2
  have h4 : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
  have h5 : (1 - (1 - z) * (1 - z / 2) ^ 2) ≤ 4 * z * (1 - z / 2) ^ 2 := by
    have hid : 4 * z * (1 - z / 2) ^ 2 - (1 - (1 - z) * (1 - z / 2) ^ 2) =
        (z / 4) * ((1 - z) * (8 - 3 * z)) := by ring
    linarith [mul_nonneg (by linarith : 0 ≤ z / 4)
      (mul_nonneg (by linarith : 0 ≤ 1 - z) (by linarith : 0 ≤ 8 - 3 * z))]
  have h6 : (((1 - z / 2)⁻¹) ^ 2 - (1 - z)) / 2 ≤ 2 * z := by
    have hsq_pos : 0 < (1 - z / 2) ^ 2 := sq_pos_of_pos hpos
    rw [div_le_iff₀ two_pos]
    have hlhs : ((1 - z / 2)⁻¹ ^ 2 - (1 - z)) * (1 - z / 2) ^ 2 =
        1 - (1 - z) * (1 - z / 2) ^ 2 := by
      calc ((1 - z / 2)⁻¹ ^ 2 - (1 - z)) * (1 - z / 2) ^ 2
          = ((1 - z / 2)⁻¹ * (1 - z / 2)) ^ 2 - (1 - z) * (1 - z / 2) ^ 2 := by ring
        _ = 1 - (1 - z) * (1 - z / 2) ^ 2 := by rw [inv_mul_cancel₀ hpos.ne', one_pow]
    nlinarith
  rw [Real.sinh_eq]; linarith

private lemma hasDerivAt_cosh_real (z : ℝ) : HasDerivAt Real.cosh (Real.sinh z) z := by
  have heq : Real.cosh = fun w : ℝ ↦ (Real.exp w + Real.exp (-w)) / 2 := funext Real.cosh_eq
  rw [heq, Real.sinh_eq]
  have hd_neg : HasDerivAt (fun w : ℝ ↦ Real.exp (-w)) (-Real.exp (-z)) z :=
    (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_id' z).neg |>.congr_deriv (by ring)
  exact ((Real.hasDerivAt_exp z).add hd_neg).div_const 2

private lemma cosh_sub_cosh_le_sq_sub_sq {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    Real.cosh y - Real.cosh x ≤ y ^ 2 - x ^ 2 := by
  let f : ℝ → ℝ := fun z ↦ z ^ 2 - Real.cosh z
  have hf_deriv : ∀ z : ℝ, HasDerivAt f (2 * z - Real.sinh z) z := fun z ↦ by
    dsimp [f]; convert ((hasDerivAt_id' z).pow 2).sub (hasDerivAt_cosh_real z) using 1; ring
  have hmono : MonotoneOn f (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop)
      (fun z _ ↦ (hf_deriv z).differentiableAt.differentiableWithinAt) fun z hz ↦ ?_
    have hz_mem : z ∈ Icc (0 : ℝ) 1 := interior_subset hz
    rw [(hf_deriv z).deriv]; linarith [sinh_le_two_mul_of_mem_Icc hz_mem.1 hz_mem.2]
  have hle : f x ≤ f y := hmono ⟨hx0, hxy.trans hy1⟩ ⟨hx0.trans hxy, hy1⟩ hxy
  dsimp [f] at hle; linarith

/-- Chi-square divergence upper bound between two balanced `d`-dimensional isotropic Gaussian
mixtures on the sphere of radius `t ≤ σ`:
`chiSqDiv (balancedGaussianMixture d σ θ₁) (balancedGaussianMixture d σ θ₀) ≤
  ENNReal.ofReal (8 * t ^ 2 / σ ^ 4 * ‖θ₀ - θ₁‖ ^ 2)`. -/
theorem lem12_chiSqDiv_balancedGaussianMixture_le {d : ℕ} {σ t : ℝ} (hσ : 0 < σ)
    (ht0 : 0 ≤ t) (htσ : t ≤ σ) {θ₀ θ₁ : EuclideanSpace ℝ (Fin d)}
    (hθ₀ : ‖θ₀‖ = t) (hθ₁ : ‖θ₁‖ = t) :
    chiSqDiv (balancedGaussianMixture d σ θ₁) (balancedGaussianMixture d σ θ₀) ≤
      ENNReal.ofReal (8 * t ^ 2 / σ ^ 4 * ‖θ₀ - θ₁‖ ^ 2) := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.smulOfNeZero σ⁻¹ (inv_ne_zero hσ.ne')).toMeasurableEquiv
  rw [← chiSqDiv_map_measurableEquiv _ _ e,
    balancedGaussianMixture_map_inv_smul d hσ θ₁, balancedGaussianMixture_map_inv_smul d hσ θ₀]
  set u₀ : EuclideanSpace ℝ (Fin d) := σ⁻¹ • θ₀
  set u₁ : EuclideanSpace ℝ (Fin d) := σ⁻¹ • θ₁
  set s : ℝ := t / σ
  have hs0 : 0 ≤ s := div_nonneg ht0 hσ.le
  have hs1 : s ≤ 1 := (div_le_one hσ).mpr htσ
  have hu₀ : ‖u₀‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le), hθ₀]; dsimp [s]; rw [div_eq_inv_mul]
  have hu₁ : ‖u₁‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le), hθ₁]; dsimp [s]; rw [div_eq_inv_mul]
  have hrhs_scale : 8 * t ^ 2 / σ ^ 4 * ‖θ₀ - θ₁‖ ^ 2 = 8 * s ^ 2 * ‖u₀ - u₁‖ ^ 2 := by
    rw [show ‖u₀ - u₁‖ = σ⁻¹ * ‖θ₀ - θ₁‖ by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]]
    dsimp [s]; field_simp [hσ.ne']
  rw [hrhs_scale]
  let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u y ↦ Real.exp (-‖u‖ ^ 2 / 2) * Real.cosh ⟪u, y⟫
  have hg_pos : ∀ u y, 0 < g u y := fun u y ↦
    mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one (one_le_cosh_real _))
  have hg_meas : ∀ u, Measurable (g u) := fun u ↦ by dsimp [g]; fun_prop
  let P₁ := balancedGaussianMixture d 1 u₁
  let P₀ := balancedGaussianMixture d 1 u₀
  have hP₁ : P₁ = γ.withDensity (fun y ↦ ENNReal.ofReal (g u₁ y)) :=
    balancedGaussianMixture_one_eq_withDensity d u₁
  have hP₀ : P₀ = γ.withDensity (fun y ↦ ENNReal.ofReal (g u₀ y)) :=
    balancedGaussianMixture_one_eq_withDensity d u₀
  have hP₁₀ : P₁ = P₀.withDensity (fun y ↦ ENNReal.ofReal (g u₁ y / g u₀ y)) := by
    rw [hP₀, hP₁]; ext A hA
    rw [withDensity_apply _ hA, withDensity_apply _ hA,
      setLIntegral_withDensity_eq_lintegral_mul₀ ((hg_meas u₀).ennreal_ofReal).aemeasurable
        (g := fun y ↦ ENNReal.ofReal (g u₁ y / g u₀ y))
        ((Measurable.ennreal_ofReal ((hg_meas u₁).div (hg_meas u₀))).aemeasurable) hA]
    refine setLIntegral_congr_fun hA fun y _ ↦ ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hg_pos u₀ y).le, mul_div_cancel₀ _ (hg_pos u₀ y).ne']
  have hac₁₀ : P₁ ≪ P₀ := hP₁₀ ▸ withDensity_absolutelyContinuous P₀ _
  have hrn₁₀ : P₁.rnDeriv P₀ =ᵐ[P₀] fun y ↦ ENNReal.ofReal (g u₁ y / g u₀ y) :=
    hP₁₀ ▸ Measure.rnDeriv_withDensity P₀ (((hg_meas u₁).div (hg_meas u₀)).ennreal_ofReal)
  change chiSqDiv P₁ P₀ ≤ ENNReal.ofReal (8 * s ^ 2 * ‖u₀ - u₁‖ ^ 2)
  rw [chiSqDiv_of_ac hac₁₀]
  have hl_eq : ∫⁻ y, ENNReal.ofReal (((P₁.rnDeriv P₀ y).toReal - 1) ^ 2) ∂P₀ =
      ∫⁻ y, ENNReal.ofReal ((g u₁ y - g u₀ y) ^ 2 / g u₀ y) ∂γ := by
    have hc1 : ∫⁻ y, ENNReal.ofReal (((P₁.rnDeriv P₀ y).toReal - 1) ^ 2) ∂P₀ =
        ∫⁻ y, ENNReal.ofReal ((g u₁ y / g u₀ y - 1) ^ 2) ∂P₀ :=
      lintegral_congr_ae (hrn₁₀.mono fun y hy ↦ by
        dsimp only at hy ⊢
        rw [hy, ENNReal.toReal_ofReal (div_nonneg (hg_pos u₁ y).le (hg_pos u₀ y).le)])
    rw [hc1, hP₀, lintegral_withDensity_eq_lintegral_mul γ ((hg_meas u₀).ennreal_ofReal)
      (by fun_prop)]
    refine lintegral_congr fun y ↦ ?_
    simp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (hg_pos u₀ y).le]
    congr 1; have h0ne := (hg_pos u₀ y).ne'; field_simp [h0ne]
  rw [hl_eq]
  have hpt_le : ∀ y : EuclideanSpace ℝ (Fin d),
      (g u₁ y - g u₀ y) ^ 2 / g u₀ y ≤ Real.exp (‖u₀‖ ^ 2 / 2) * (g u₁ y - g u₀ y) ^ 2 := fun y ↦
    (div_le_div_of_nonneg_left (sq_nonneg _) (Real.exp_pos _)
      (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_cosh_real _))).trans_eq <| by
        rw [div_eq_mul_inv, ← Real.exp_neg, show -(-‖u₀‖ ^ 2 / 2) = ‖u₀‖ ^ 2 / 2 by ring, mul_comm]
  have hsq_expand : (fun y ↦ (g u₁ y - g u₀ y) ^ 2) =
      fun y ↦ Real.exp (-‖u₁‖ ^ 2) * (Real.cosh ⟪u₁, y⟫ * Real.cosh ⟪u₁, y⟫) -
        2 * Real.exp (-(‖u₁‖ ^ 2 + ‖u₀‖ ^ 2) / 2) * (Real.cosh ⟪u₁, y⟫ * Real.cosh ⟪u₀, y⟫) +
        Real.exp (-‖u₀‖ ^ 2) * (Real.cosh ⟪u₀, y⟫ * Real.cosh ⟪u₀, y⟫) := by
    ext y; dsimp [g]
    have e1 : Real.exp (-‖u₁‖ ^ 2 / 2) ^ 2 = Real.exp (-‖u₁‖ ^ 2) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have e0 : Real.exp (-‖u₀‖ ^ 2 / 2) ^ 2 = Real.exp (-‖u₀‖ ^ 2) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have e10 : Real.exp (-‖u₁‖ ^ 2 / 2) * Real.exp (-‖u₀‖ ^ 2 / 2) =
        Real.exp (-(‖u₁‖ ^ 2 + ‖u₀‖ ^ 2) / 2) := by rw [← Real.exp_add]; ring_nf
    linear_combination
      (Real.cosh ⟪u₁, y⟫) ^ 2 * e1 - 2 * Real.cosh ⟪u₁, y⟫ * Real.cosh ⟪u₀, y⟫ * e10 +
        (Real.cosh ⟪u₀, y⟫) ^ 2 * e0
  have hint_sq : Integrable (fun y ↦ (g u₁ y - g u₀ y) ^ 2) γ := by
    rw [hsq_expand]
    exact (((integrable_cosh_mul_cosh_stdGaussian u₁ u₁).const_mul _).sub
      ((integrable_cosh_mul_cosh_stdGaussian u₁ u₀).const_mul _)).add
      ((integrable_cosh_mul_cosh_stdGaussian u₀ u₀).const_mul _)
  have hint_val : ∫ y, (g u₁ y - g u₀ y) ^ 2 ∂γ =
      Real.cosh (‖u₁‖ ^ 2) - 2 * Real.cosh ⟪u₁, u₀⟫ + Real.cosh (‖u₀‖ ^ 2) := by
    rw [hsq_expand,
      integral_add (f := fun y ↦ Real.exp (-‖u₁‖ ^ 2) * (Real.cosh ⟪u₁, y⟫ * Real.cosh ⟪u₁, y⟫) -
          2 * Real.exp (-(‖u₁‖ ^ 2 + ‖u₀‖ ^ 2) / 2) * (Real.cosh ⟪u₁, y⟫ * Real.cosh ⟪u₀, y⟫))
        (g := fun y ↦ Real.exp (-‖u₀‖ ^ 2) * (Real.cosh ⟪u₀, y⟫ * Real.cosh ⟪u₀, y⟫))
        (((integrable_cosh_mul_cosh_stdGaussian u₁ u₁).const_mul _).sub
          ((integrable_cosh_mul_cosh_stdGaussian u₁ u₀).const_mul _))
        ((integrable_cosh_mul_cosh_stdGaussian u₀ u₀).const_mul _),
      integral_sub (f := fun y ↦ Real.exp (-‖u₁‖ ^ 2) * (Real.cosh ⟪u₁, y⟫ * Real.cosh ⟪u₁, y⟫))
        (g := fun y ↦ 2 * Real.exp (-(‖u₁‖ ^ 2 + ‖u₀‖ ^ 2) / 2) *
          (Real.cosh ⟪u₁, y⟫ * Real.cosh ⟪u₀, y⟫))
        ((integrable_cosh_mul_cosh_stdGaussian u₁ u₁).const_mul _)
        ((integrable_cosh_mul_cosh_stdGaussian u₁ u₀).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_cosh_mul_cosh_stdGaussian, integral_cosh_mul_cosh_stdGaussian,
      integral_cosh_mul_cosh_stdGaussian, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have c1 : Real.exp (-‖u₁‖ ^ 2) * Real.exp ((‖u₁‖ ^ 2 + ‖u₁‖ ^ 2) / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have c10 : Real.exp (-(‖u₁‖ ^ 2 + ‖u₀‖ ^ 2) / 2) *
        Real.exp ((‖u₁‖ ^ 2 + ‖u₀‖ ^ 2) / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have c0 : Real.exp (-‖u₀‖ ^ 2) * Real.exp ((‖u₀‖ ^ 2 + ‖u₀‖ ^ 2) / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    linear_combination
      Real.cosh (‖u₁‖ ^ 2) * c1 - 2 * Real.cosh ⟪u₁, u₀⟫ * c10 + Real.cosh (‖u₀‖ ^ 2) * c0
  have hexp_le_two : Real.exp (s ^ 2 / 2) ≤ 2 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2)
      (by nlinarith [Real.add_one_le_exp (-(s ^ 2 / 2))] : 1 / 2 ≤ Real.exp (-(s ^ 2 / 2)))
    rwa [← Real.exp_neg, neg_neg, inv_div, div_one] at hinv
  have hcs : |⟪u₁, u₀⟫| ≤ s ^ 2 := by
    simpa only [hu₁, hu₀, sq] using abs_real_inner_le_norm u₁ u₀
  have hcosh_diff : Real.cosh (s ^ 2) - 2 * Real.cosh ⟪u₁, u₀⟫ + Real.cosh (s ^ 2) ≤
      2 * s ^ 2 * ‖u₀ - u₁‖ ^ 2 := by
    have hquad := cosh_sub_cosh_le_sq_sub_sq (abs_nonneg ⟪u₁, u₀⟫) hcs (by nlinarith)
    rw [Real.cosh_abs, sq_abs] at hquad
    have hnorm_diff : ‖u₀ - u₁‖ ^ 2 = 2 * (s ^ 2 - ⟪u₁, u₀⟫) := by
      rw [norm_sub_sq_real, hu₀, hu₁, real_inner_comm u₀ u₁]; ring
    have hinner_le : ⟪u₁, u₀⟫ ≤ s ^ 2 := (le_abs_self _).trans hcs
    have hfac : (s ^ 2) ^ 2 - ⟪u₁, u₀⟫ ^ 2 = (s ^ 2 + ⟪u₁, u₀⟫) * ((1 / 2) * ‖u₀ - u₁‖ ^ 2) := by
      rw [hnorm_diff]; ring
    nlinarith [sq_nonneg ‖u₀ - u₁‖]
  have hreal_bound : Real.exp (‖u₀‖ ^ 2 / 2) * (∫ y, (g u₁ y - g u₀ y) ^ 2 ∂γ) ≤
      8 * s ^ 2 * ‖u₀ - u₁‖ ^ 2 := by
    have hint_nn : 0 ≤ ∫ y, (g u₁ y - g u₀ y) ^ 2 ∂γ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [hu₀] at hint_val ⊢; rw [hu₁] at hint_val
    calc Real.exp (s ^ 2 / 2) * (∫ y, (g u₁ y - g u₀ y) ^ 2 ∂γ)
        ≤ 2 * (∫ y, (g u₁ y - g u₀ y) ^ 2 ∂γ) := mul_le_mul_of_nonneg_right hexp_le_two hint_nn
      _ = 2 * (Real.cosh (s ^ 2) - 2 * Real.cosh ⟪u₁, u₀⟫ + Real.cosh (s ^ 2)) := by rw [hint_val]
      _ ≤ 2 * (2 * s ^ 2 * ‖u₀ - u₁‖ ^ 2) := mul_le_mul_of_nonneg_left hcosh_diff zero_le_two
      _ ≤ 8 * s ^ 2 * ‖u₀ - u₁‖ ^ 2 := by nlinarith [sq_nonneg s, sq_nonneg ‖u₀ - u₁‖]
  calc ∫⁻ y, ENNReal.ofReal ((g u₁ y - g u₀ y) ^ 2 / g u₀ y) ∂γ
      ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (‖u₀‖ ^ 2 / 2) * (g u₁ y - g u₀ y) ^ 2) ∂γ :=
        lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hpt_le y)
    _ = ENNReal.ofReal (Real.exp (‖u₀‖ ^ 2 / 2) * ∫ y, (g u₁ y - g u₀ y) ^ 2 ∂γ) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint_sq.const_mul _)
          (.of_forall fun _ ↦ by positivity), integral_const_mul]
    _ ≤ ENNReal.ofReal (8 * s ^ 2 * ‖u₀ - u₁‖ ^ 2) := ENNReal.ofReal_le_ofReal hreal_bound

end Lemma12

/-! ### 4. Projective Spherical Codes under Sign-Ambiguous Loss (Lemma 13) -/

section Lemma13

private lemma integral_mul_one_sub_sq_rpow_Ioo {a r : ℝ} (ha : 0 < a) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IntegrableOn (fun z : ℝ ↦ z * (1 - z ^ 2) ^ (a - 1)) (Ioo r 1) volume ∧
      ∫ z in Ioo r 1, z * (1 - z ^ 2) ^ (a - 1) = (1 - r ^ 2) ^ a / (2 * a) := by
  have : IsProbabilityMeasure (betaMeasure a a) := isProbabilityMeasureBeta ha ha
  let ν := (betaMeasure a a).map (fun x ↦ -1 + 2 * x)
  have : IsProbabilityMeasure ν := isProbMap (betaMeasure a a) (by fun_prop)
  have hB_pos : 0 < ProbabilityTheory.beta (1 / 2) a := ProbabilityTheory.beta_pos (by norm_num) ha
  have hl_fin : ∫⁻ z in Ioo r 1,
      ENNReal.ofReal ((1 - z ^ 2) ^ (a - 1) / ProbabilityTheory.beta (1 / 2) a) < ⊤ := by
    have heq : ∫⁻ z in Ioo r 1,
        ENNReal.ofReal ((1 - z ^ 2) ^ (a - 1) / ProbabilityTheory.beta (1 / 2) a) =
        ν (Ioo r 1) := by
      change _ = ((betaMeasure a a).map (fun x ↦ -1 + 2 * x)) (Ioo r 1)
      rw [TauCeti.Probability.betaMeasure_map_centered_eq_withDensity a,
        withDensity_apply _ measurableSet_Ioo]
      exact setLIntegral_congr_fun measurableSet_Ioo fun z hz ↦
        (Set.indicator_of_mem (⟨by linarith [hz.1], hz.2⟩ : z ∈ Ioo (-1 : ℝ) 1)
          (fun w ↦ ENNReal.ofReal ((1 - w ^ 2) ^ (a - 1) / ProbabilityTheory.beta (1 / 2) a))).symm
    exact heq ▸ measure_lt_top ν (Ioo r 1)
  have hint_base : IntegrableOn
      (fun z : ℝ ↦ (1 - z ^ 2) ^ (a - 1) / ProbabilityTheory.beta (1 / 2) a) (Ioo r 1) volume := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_).mp hl_fin.ne
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact div_nonneg (Real.rpow_nonneg (by nlinarith [hz.1, hz.2]) _) hB_pos.le
  have hint : IntegrableOn (fun z : ℝ ↦ z * (1 - z ^ 2) ^ (a - 1)) (Ioo r 1) volume := by
    refine (hint_base.const_mul (ProbabilityTheory.beta (1 / 2) a)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hz_nn : 0 ≤ z := hr0.trans hz.1.le
    have hrpow_nn : 0 ≤ (1 - z ^ 2) ^ (a - 1) := Real.rpow_nonneg (by nlinarith [hz.1, hz.2]) _
    rw [Real.norm_of_nonneg (mul_nonneg hz_nn hrpow_nn), mul_div_cancel₀ _ hB_pos.ne']
    exact mul_le_of_le_one_left hrpow_nn hz.2.le
  refine ⟨hint, ?_⟩
  let F : ℝ → ℝ := fun z ↦ -(1 - z ^ 2) ^ a / (2 * a)
  have hF_cont : ContinuousOn F (Icc r 1) :=
    ((((continuous_const.sub (continuous_pow 2)).rpow_const
      fun _ ↦ Or.inr ha.le).neg).div_const (2 * a)).continuousOn
  have hF_deriv : ∀ z ∈ Ioo r 1, HasDerivAt F (z * (1 - z ^ 2) ^ (a - 1)) z := by
    intro z hz
    have hsub_pos : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have hd1 : HasDerivAt (fun w : ℝ ↦ 1 - w ^ 2) (-(2 * z)) z := by
      convert (hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id' z).pow 2) using 1; ring
    convert ((hd1.rpow_const (Or.inl hsub_pos.ne')).neg).div_const (2 * a) using 1
    field_simp [ha.ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr1.le hF_cont hF_deriv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr1.le).mpr hint)
  rw [intervalIntegral.integral_of_le hr1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hftc
  rw [hftc]; dsimp [F]; rw [one_pow, sub_self, Real.zero_rpow ha.ne']; ring

private lemma uniformSphereMeasure_double_cap_le {d : ℕ} (hd : 2 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < Real.pi / 2) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    let E := EuclideanSpace ℝ (Fin d)
    (TauCeti.Probability.uniformSphereMeasure E).real
        {u : Metric.sphere (0 : E) 1 | Real.cos α ≤ |⟪v, (u : E)⟫|} ≤
      (Real.sin α) ^ (d - 1) / Real.cos α := by
  intro E
  have hd_fin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have hd_E : 2 ≤ Module.finrank ℝ E := hd_fin.symm ▸ hd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  set c : ℝ := Real.cos α
  set s : ℝ := Real.sin α
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα1⟩
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hcs_sq : 1 - c ^ 2 = s ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
  have hc_lt_one : c < 1 := by nlinarith [sq_pos_of_pos hs_pos]
  set a : ℝ := ((d : ℝ) - 1) / 2
  have ha_pos : 0 < a := by
    dsimp [a]; have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set B : ℝ := ProbabilityTheory.beta (1 / 2) a
  have hB_pos : 0 < B := ProbabilityTheory.beta_pos (by norm_num) ha_pos
  have hsingle : ∀ w : E, ‖w‖ = 1 →
      μ.real {u : Metric.sphere (0 : E) 1 | c ≤ ⟪w, (u : E)⟫} ≤ (1 / 2) * s ^ (d - 1) / c := by
    intro w hw
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (hw ▸ one_ne_zero)
    have hmeas_in : Measurable (fun u : Metric.sphere (0 : E) 1 ↦ ⟪w, (u : E)⟫) := by fun_prop
    have hlaw : μ.map (fun u : Metric.sphere (0 : E) 1 ↦ ⟪w, (u : E)⟫) =
        volume.withDensity ((Ioo (-1 : ℝ) 1).indicator fun z ↦
          ENNReal.ofReal ((1 - z ^ 2) ^ (a - 1) / B)) := by
      rw [TauCeti.Probability.map_inner_uniformSphereMeasure hd_E w, hw, hd_fin]
      simp only [one_mul]; exact TauCeti.Probability.betaMeasure_map_centered_eq_withDensity a
    have hhemi : μ {u : Metric.sphere (0 : E) 1 | 0 ≤ ⟪w, (u : E)⟫} = 1 / 2 := by
      rw [show {u : Metric.sphere (0 : E) 1 | 0 ≤ ⟪w, (u : E)⟫} = Metric.closedHemisphere w by
        ext u; simp [Metric.mem_closedHemisphere, real_inner_comm]]
      exact TauCeti.Probability.uniformSphereMeasure_closedHemisphere hd_E hw_ne
    obtain ⟨hint0, hval0⟩ := integral_mul_one_sub_sq_rpow_Ioo ha_pos le_rfl zero_lt_one
    have hhemi_ge : ENNReal.ofReal ((1 / B) * (1 / (2 * a))) ≤ 1 / 2 := by
      rw [← hhemi, show {u : Metric.sphere (0 : E) 1 | 0 ≤ ⟪w, (u : E)⟫} =
        (fun u : Metric.sphere (0 : E) 1 ↦ ⟪w, (u : E)⟫) ⁻¹' Ici 0 from rfl,
        ← Measure.map_apply hmeas_in measurableSet_Ici, hlaw, withDensity_apply _ measurableSet_Ici]
      calc ENNReal.ofReal ((1 / B) * (1 / (2 * a)))
          = ENNReal.ofReal ((1 / B) * ∫ z in Ioo (0 : ℝ) 1, z * (1 - z ^ 2) ^ (a - 1)) := by
              rw [hval0]; simp
        _ = ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 / B) * (z * (1 - z ^ 2) ^ (a - 1))) := by
              rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint0.const_mul _) ?_]
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
              exact mul_nonneg (by positivity)
                (mul_nonneg hz.1.le (Real.rpow_nonneg (by nlinarith [hz.1, hz.2]) _))
        _ ≤ ∫⁻ z in Ioo (0 : ℝ) 1, (Ioo (-1 : ℝ) 1).indicator
              (fun z ↦ ENNReal.ofReal ((1 - z ^ 2) ^ (a - 1) / B)) z := by
              refine setLIntegral_mono' measurableSet_Ioo fun z hz ↦ ?_
              rw [Set.indicator_of_mem (⟨by linarith [hz.1], hz.2⟩ : z ∈ Ioo (-1 : ℝ) 1)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [one_div_mul_eq_div]
              exact div_le_div_of_nonneg_right
                (mul_le_of_le_one_left (Real.rpow_nonneg (by nlinarith [hz.1, hz.2]) _) hz.2.le)
                hB_pos.le
        _ ≤ ∫⁻ z in Ici (0 : ℝ), (Ioo (-1 : ℝ) 1).indicator
              (fun z ↦ ENNReal.ofReal ((1 - z ^ 2) ^ (a - 1) / B)) z :=
              lintegral_mono_set fun _ hz ↦ hz.1.le
    have hBA_le : 1 / (B * (2 * a)) ≤ 1 / 2 := by
      have hreal := ENNReal.toReal_mono (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤) hhemi_ge
      rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_div, ENNReal.toReal_one,
        ENNReal.toReal_ofNat, one_div_mul_one_div] at hreal
    obtain ⟨hintc, hvalc⟩ := integral_mul_one_sub_sq_rpow_Ioo ha_pos hc_pos.le hc_lt_one
    have hcap_le : μ {u : Metric.sphere (0 : E) 1 | c ≤ ⟪w, (u : E)⟫} ≤
        ENNReal.ofReal ((1 / (c * B)) * ((1 - c ^ 2) ^ a / (2 * a))) := by
      rw [show {u : Metric.sphere (0 : E) 1 | c ≤ ⟪w, (u : E)⟫} =
        (fun u : Metric.sphere (0 : E) 1 ↦ ⟪w, (u : E)⟫) ⁻¹' Ici c from rfl,
        ← Measure.map_apply hmeas_in measurableSet_Ici, hlaw, withDensity_apply _ measurableSet_Ici]
      have hind_eq : ∫⁻ z in Ici c, (Ioo (-1 : ℝ) 1).indicator
            (fun z ↦ ENNReal.ofReal ((1 - z ^ 2) ^ (a - 1) / B)) z =
          ∫⁻ z in Ico c 1, ENNReal.ofReal ((1 - z ^ 2) ^ (a - 1) / B) := by
        rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ico]
        refine lintegral_congr fun z ↦ ?_
        by_cases hz : z ∈ Ico c 1
        · rw [Set.indicator_of_mem (hz.1 : z ∈ Ici c),
            Set.indicator_of_mem (⟨by linarith [hz.1], hz.2⟩ : z ∈ Ioo (-1 : ℝ) 1),
            Set.indicator_of_mem hz]
        · rw [Set.indicator_of_notMem hz]
          by_cases hzc : z ∈ Ici c
          · rw [Set.indicator_of_mem hzc,
              Set.indicator_of_notMem (fun (h : z ∈ Ioo (-1 : ℝ) 1) ↦ hz ⟨hzc, h.2⟩)]
          · rw [Set.indicator_of_notMem hzc]
      rw [hind_eq, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
      calc ∫⁻ z in Ioo c 1, ENNReal.ofReal ((1 - z ^ 2) ^ (a - 1) / B)
          ≤ ∫⁻ z in Ioo c 1, ENNReal.ofReal ((1 / (c * B)) * (z * (1 - z ^ 2) ^ (a - 1))) := by
              refine setLIntegral_mono' measurableSet_Ioo fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
              exact (le_mul_of_one_le_left
                (div_nonneg (Real.rpow_nonneg (by nlinarith [hz.1, hz.2]) _) hB_pos.le)
                ((one_le_div hc_pos).mpr hz.1.le)).trans_eq (by ring)
        _ = ENNReal.ofReal ((1 / (c * B)) * ∫ z in Ioo c 1, z * (1 - z ^ 2) ^ (a - 1)) := by
              rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hintc.const_mul _) ?_]
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
              exact mul_nonneg (by positivity) (mul_nonneg (hc_pos.le.trans hz.1.le)
                (Real.rpow_nonneg (by nlinarith [hz.1, hz.2]) _))
        _ = ENNReal.ofReal ((1 / (c * B)) * ((1 - c ^ 2) ^ a / (2 * a))) := by rw [hvalc]
    have hpow_eq : (1 - c ^ 2) ^ a = s ^ (d - 1) := by
      have hd1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [hcs_sq, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]; dsimp [a]
      rw [show (2 : ℝ) * (((d : ℝ) - 1) / 2) = ((d - 1 : ℕ) : ℝ) by rw [hd1_cast]; ring,
        Real.rpow_natCast]
    have hreal_cap := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcap_le
    have hcap_nn : 0 ≤ (1 / (c * B)) * ((1 - c ^ 2) ^ a / (2 * a)) :=
      mul_nonneg (by positivity) (div_nonneg (hpow_eq ▸ pow_nonneg hs_pos.le _) (by positivity))
    rw [ENNReal.toReal_ofReal hcap_nn, hpow_eq] at hreal_cap
    calc μ.real {u : Metric.sphere (0 : E) 1 | c ≤ ⟪w, (u : E)⟫}
        ≤ (1 / (c * B)) * (s ^ (d - 1) / (2 * a)) := hreal_cap
      _ = (s ^ (d - 1) / c) * (1 / (B * (2 * a))) := by
          field_simp [hc_pos.ne', hB_pos.ne', ha_pos.ne']
      _ ≤ (s ^ (d - 1) / c) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hBA_le (div_nonneg (pow_nonneg hs_pos.le _) hc_pos.le)
      _ = (1 / 2) * s ^ (d - 1) / c := by ring
  have hunion : {u : Metric.sphere (0 : E) 1 | c ≤ |⟪v, (u : E)⟫|} =
      {u : Metric.sphere (0 : E) 1 | c ≤ ⟪v, (u : E)⟫} ∪
        {u : Metric.sphere (0 : E) 1 | c ≤ ⟪-v, (u : E)⟫} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_union, inner_neg_left, le_abs]
  rw [hunion]
  exact (measureReal_union_le _ _).trans
    ((add_le_add (hsingle v hv) (hsingle (-v) (by rw [norm_neg, hv]))).trans_eq (by ring))

/-- Projective spherical code lower bound on the unit sphere in dimension `d ≥ 2`: for every angle
`α ∈ (0, π / 2]`, there exists a finite subset `S` of unit vectors in `EuclideanSpace ℝ (Fin d)`
whose distinct elements are strictly `(2 * sin (α / 2))`-separated under `signLoss` and satisfy
`cos α / (sin α) ^ (d - 1) ≤ S.card`. -/
theorem lem13_projective_spherical_code {d : ℕ} (hd : 2 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ Real.pi / 2) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      (∀ u ∈ S, ‖u‖ = 1) ∧
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 * Real.sin (α / 2) < signLoss u v) ∧
      Real.cos α / (Real.sin α) ^ (d - 1) ≤ (S.card : ℝ) := by
  classical
  rcases hα1.eq_or_lt with rfl | hα_lt
  · let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
    refine ⟨{e₀}, fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; simp [e₀],
      fun u hu v hv hne ↦
        (hne ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)).elim, ?_⟩
    rw [Real.cos_pi_div_two, zero_div, Finset.card_singleton, Nat.cast_one]; exact zero_le_one
  · let E := EuclideanSpace ℝ (Fin d)
    have : Nontrivial E :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    let μ := TauCeti.Probability.uniformSphereMeasure E
    set c : ℝ := Real.cos α
    set s : ℝ := Real.sin α
    have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt⟩
    have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
    have hsin_half_pos : 0 < Real.sin (α / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    set M : ℕ := Nat.ceil (c / s ^ (d - 1))
    let K : E → Set (Metric.sphere (0 : E) 1) := fun v ↦ {u | c ≤ |⟪v, (u : E)⟫|}
    have hsep_of_notMem : ∀ (v : E) (u : Metric.sphere (0 : E) 1),
        ‖v‖ = 1 → u ∉ K v → 2 * Real.sin (α / 2) < signLoss (u : E) v := by
      intro v u hv hu_not
      have hu_norm : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
      obtain ⟨hneg_lt, hpos_lt⟩ := abs_lt.mp (not_le.mp (show ¬ c ≤ |⟪v, (u : E)⟫| from hu_not))
      have hc_half : c = 1 - 2 * Real.sin (α / 2) ^ 2 := by
        dsimp [c]; conv_lhs => rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (α / 2)]
      have hsub_sq : (2 * Real.sin (α / 2)) ^ 2 < ‖(u : E) - v‖ ^ 2 := by
        rw [norm_sub_sq_real, hu_norm, hv, real_inner_comm v (u : E)]; linarith [hc_half, hpos_lt]
      have hadd_sq : (2 * Real.sin (α / 2)) ^ 2 < ‖(u : E) + v‖ ^ 2 := by
        rw [norm_add_sq_real, hu_norm, hv, real_inner_comm v (u : E)]; linarith [hc_half, hneg_lt]
      exact lt_min (by nlinarith [norm_nonneg ((u : E) - v)])
        (by nlinarith [norm_nonneg ((u : E) + v)])
    have hgreedy : ∀ m : ℕ, m ≤ M → ∃ S : Finset E,
        S.card = m ∧ (∀ u ∈ S, ‖u‖ = 1) ∧
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 * Real.sin (α / 2) < signLoss u v) := by
      intro m; induction m with
      | zero => exact fun _ ↦ ⟨∅, Finset.card_empty, by simp, by simp⟩
      | succ m ih =>
        intro hmM
        obtain ⟨S, hScard, hSnorm, hSsep⟩ := ih (Nat.le_of_succ_le hmM)
        have hm_lt : (m : ℝ) < c / s ^ (d - 1) := by
          by_contra hge; push Not at hge; exact absurd (Nat.ceil_le.mpr hge) (by omega)
        have hunion_lt : μ.real (⋃ v ∈ S, K v) < 1 :=
          calc μ.real (⋃ v ∈ S, K v)
              ≤ ∑ v ∈ S, μ.real (K v) := measureReal_biUnion_finset_le S K
            _ ≤ ∑ _v ∈ S, (s ^ (d - 1) / c) := Finset.sum_le_sum fun v hv ↦
                uniformSphereMeasure_double_cap_le hd hα0 hα_lt (hSnorm v hv)
            _ = (m : ℝ) * (s ^ (d - 1) / c) := by rw [Finset.sum_const, hScard, nsmul_eq_mul]
            _ < (c / s ^ (d - 1)) * (s ^ (d - 1) / c) :=
                mul_lt_mul_of_pos_right hm_lt (div_pos (pow_pos hs_pos _) hc_pos)
            _ = 1 := by field_simp [hc_pos.ne', (pow_pos hs_pos (d - 1)).ne']
        obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Metric.sphere (0 : E) 1, u₀ ∉ ⋃ v ∈ S, K v := by
          by_contra hall; push Not at hall
          rw [Set.eq_univ_of_forall hall, probReal_univ] at hunion_lt
          exact lt_irrefl 1 hunion_lt
        simp only [Set.mem_iUnion, not_exists] at hu₀
        let u : E := (u₀ : E)
        have hu_norm : ‖u‖ = 1 := norm_eq_of_mem_sphere u₀
        have hu_sep : ∀ v ∈ S, 2 * Real.sin (α / 2) < signLoss u v :=
          fun v hv ↦ hsep_of_notMem v u₀ (hSnorm v hv) (hu₀ v hv)
        have hu_notMem : u ∉ S :=
          fun hin ↦ by have := hu_sep u hin; rw [signLoss_self] at this; linarith
        refine ⟨insert u S, Finset.card_insert_of_notMem hu_notMem ▸ congrArg Nat.succ hScard,
          fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hu_norm) (hSnorm x), ?_⟩
        intro x hx y hy hne
        rcases Finset.mem_insert.mp hx with rfl | hxS <;>
          rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact absurd rfl hne
        · exact hu_sep y hyS
        · rw [signLoss_comm]; exact hu_sep x hxS
        · exact hSsep x hxS y hyS hne
    obtain ⟨S, hScard, hSnorm, hSsep⟩ := hgreedy M le_rfl
    exact ⟨S, hSnorm, hSsep, hScard ▸ Nat.le_ceil _⟩

end Lemma13

end Papers.arxiv_2206_02455
