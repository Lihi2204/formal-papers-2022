module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Asher Roberts, "The Multivariate Rate of Convergence for Selberg's Central Limit Theorem",
arXiv:2212.01411 (Ann. Appl. Probab., 2024), https://arxiv.org/abs/2212.01411
(DOI: https://doi.org/10.1214/23-aap2042). Original paper copyright (c) 2024 Asher Roberts,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2212_01411.Defs
public import Papers.arxiv_2212_01411.PrimeMoments

import PaperLib.NumberTheory.Analytic.DirichletMoment
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2212_01411.MollifierPointwise
import Papers.arxiv_2212_01411.PrimeCovarianceSums

/-!
# Prime-Sum Moment Packaging, Large-Value Tail Bounds, and Propositions 3 & 5

This module packages Lemma 5, derives uniform `2q`-th moment bounds for
complex prime Dirichlet polynomials and for `SelbergCLT.primeSum2` via
`AnalyticNumberTheory.intervalIntegral_norm_sum_prime_cpow_pow_two_mul_le`, proves Lemma 7
together with the complex `9.5`-threshold large-value tail bounds
via Stirling's formula, and proves Proposition 3 and
Proposition 5 of Asher Roberts (`arXiv:2212.01411`). All proofs
use standard Lean axioms.

## Main declarations

- **Lemma 5**: `SelbergCLT.primeComboSum_odd_moment_isBigO`,
  `SelbergCLT.primeComboSum_even_moment_eq_diagMoment_add_error`,
  `SelbergCLT.primeComboSum_even_moment_le_gaussian_add_error`.
- **Complex prime-sum & `P₂` moments**:
  `SelbergCLT.integral_uniformMeasure_norm_complexPrimeSum_pow_two_mul_le`,
  `SelbergCLT.integral_uniformMeasure_primeSum2_pow_two_mul_le`,
  `SelbergCLT.eventually_integral_uniformMeasure_primeSum1_sq_le`,
  `SelbergCLT.eventually_integral_uniformMeasure_primeSum2_sq_le`.
- **Lemma 7 & complex `9.5` tails**:
  `SelbergCLT.large_values_primeSum1_isBigO`, `SelbergCLT.large_values_primeSum2_isBigO`,
  `SelbergCLT.large_values_complexPrimeSum1_isBigO`,
  `SelbergCLT.large_values_complexPrimeSum2_isBigO`.
- **Proposition 3**:
  `SelbergCLT.dudleyDistRV_vecX_vecY_isBigO`.
- **Proposition 5**:
  `SelbergCLT.dudleyDistRV_vecP_vecP1_isBigO`.

## Source correspondence

- Lemma : `SelbergCLT.primeComboSum_odd_moment_isBigO`,
  `SelbergCLT.primeComboSum_even_moment_eq_diagMoment_add_error`,
  `SelbergCLT.primeComboSum_even_moment_le_gaussian_add_error`.
- Lemma : `SelbergCLT.large_values_primeSum1_isBigO`,
  `SelbergCLT.large_values_primeSum2_isBigO`.
- Proposition :
  `SelbergCLT.dudleyDistRV_vecX_vecY_isBigO`.
- Proposition : `SelbergCLT.dudleyDistRV_vecP_vecP1_isBigO`.

## Formalization Notes

None.
-/

public section

open Asymptotics Complex Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Nat Topology

namespace Papers.arxiv_2212_01411

namespace SelbergCLT

open Papers.arxiv_2212_01411.ProbabilityTheory

noncomputable section

/-! ### Part 1: Lemma 5 Packaging -/

private lemma coeff_combo_norm_sq_eq {σ h h' u u' : ℝ} {p : ℕ} (hp : p.Prime) :
    ‖(p : ℂ) ^ (-(σ : ℂ)) * ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) +
      (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))‖ ^ 2 =
      (p : ℝ) ^ (-(2 * σ)) *
        (u ^ 2 + u' ^ 2 + 2 * u * u' * Real.cos (|h - h'| * Real.log p)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hnorm_σ : ‖(p : ℂ) ^ (-(σ : ℂ))‖ ^ 2 = (p : ℝ) ^ (-(2 * σ)) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, Complex.ofReal_re,
      ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  have hcos_abs : Real.cos ((h' - h) * Real.log p) = Real.cos (|h - h'| * Real.log p) := by
    rcases le_or_gt 0 (h - h') with hle | hlt
    · rw [abs_of_nonneg hle, ← Real.cos_neg ((h - h') * Real.log p)]; congr 1; ring
    · rw [abs_of_neg hlt]; congr 1; ring
  let z1 : ℂ := (u : ℂ) * (p : ℂ) ^ (-(Complex.I * h))
  let z2 : ℂ := (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h'))
  have hz1 : ‖z1‖ ^ 2 = u ^ 2 := by
    dsimp only [z1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hp.pos]
    simp [sq_abs]
  have hz2 : ‖z2‖ ^ 2 = u' ^ 2 := by
    dsimp only [z2]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hp.pos]
    simp [sq_abs]
  have hz12 : (z1 * starRingEnd ℂ z2).re = u * u' * Real.cos (|h - h'| * Real.log p) := by
    dsimp only [z1, z2]
    rw [map_mul, Complex.conj_ofReal, Complex.cpow_def_of_ne_zero hp_ne,
      Complex.cpow_def_of_ne_zero hp_ne, ← Complex.exp_conj, ← Complex.natCast_log]
    have hconj : starRingEnd ℂ ((Real.log (p : ℝ) : ℂ) * -(Complex.I * (h' : ℂ))) =
        (Real.log (p : ℝ) : ℂ) * (Complex.I * (h' : ℂ)) := by
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj, show ((u : ℂ) * Complex.exp ((Real.log (p : ℝ) : ℂ) * -(Complex.I * (h : ℂ)))) *
        ((u' : ℂ) * Complex.exp ((Real.log (p : ℝ) : ℂ) * (Complex.I * (h' : ℂ)))) =
        ((u * u' : ℝ) : ℂ) * Complex.exp (((h' - h) * Real.log (p : ℝ) : ℝ) * Complex.I) by
      rw [mul_mul_mul_comm, ← Complex.exp_add]; push_cast; congr 2; ring]
    rw [Complex.exp_ofReal_mul_I, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hcos_abs]
    ring
  have hsum_norm : ‖z1 + z2‖ ^ 2 =
      u ^ 2 + u' ^ 2 + 2 * u * u' * Real.cos (|h - h'| * Real.log p) := by
    have hc : ((‖z1 + z2‖ ^ 2 : ℝ) : ℂ) = (z1 + z2) * starRingEnd ℂ (z1 + z2) := by
      rw [Complex.mul_conj']; push_cast; rfl
    have hre := congrArg Complex.re hc
    simp only [Complex.ofReal_re, map_add, add_mul, mul_add, Complex.add_re] at hre
    have h1 : (z1 * starRingEnd ℂ z1).re = u ^ 2 := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, hz1]
    have h2 : (z2 * starRingEnd ℂ z2).re = u' ^ 2 := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, hz2]
    have h21 : (z2 * starRingEnd ℂ z1).re = (z1 * starRingEnd ℂ z2).re := by
      rw [← Complex.conj_re (z2 * starRingEnd ℂ z1), map_mul, RingHomCompTriple.comp_apply]
      simp [RingHom.id_apply, mul_comm]
    rw [h1, h2, h21, hz12] at hre
    linarith
  rw [norm_mul, mul_pow, hnorm_σ, hsum_norm]

private lemma half_sum_norm_sq_combo_eq (K K' T h h' u u' : ℝ) :
    (1 / 2) * ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
        ‖(p : ℂ) ^ (-(sigmaZero K T : ℂ)) * ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) +
          (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))‖ ^ 2 =
      primeSumVar1 K K' T h h' u u' := by
  rw [primeSumVar1_def, primeSumVar_def, filter_Iic_prime_pos_eq]
  congr 1
  exact Finset.sum_congr rfl fun p hp ↦ coeff_combo_norm_sq_eq (Finset.mem_filter.1 hp).2

private lemma sum_coeff_combo_norm_pow_four_le {σ h h' u u' : ℝ} (hσ : 1 / 2 ≤ σ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, ‖(p : ℂ) ^ (-(σ : ℂ)) * ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) +
        (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))‖ ^ 4 ≤
      (|u| + |u'|) ^ 4 * ∑' p : ℕ, if p.Prime then (1 : ℝ) / (p : ℝ) ^ 2 else 0 := by
  have hterm : ∀ p ∈ S,
      ‖(p : ℂ) ^ (-(σ : ℂ)) * ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) +
        (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))‖ ^ 4 ≤
      (|u| + |u'|) ^ 4 * (if p.Prime then (1 : ℝ) / (p : ℝ) ^ 2 else 0) := by
    intro p hp
    have hpr : p.Prime := hS p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_le
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hpr h]
    have hsq : ‖(p : ℂ) ^ (-(σ : ℂ)) * ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) +
        (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))‖ ^ 2 ≤ (|u| + |u'|) ^ 2 * ((1 : ℝ) / p) := by
      rw [coeff_combo_norm_sq_eq hpr]
      have hpow : (p : ℝ) ^ (-(2 * σ)) ≤ (1 : ℝ) / p := by
        calc (p : ℝ) ^ (-(2 * σ)) ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
          _ = (1 : ℝ) / p := by rw [Real.rpow_neg_one, one_div]
      have hquad : u ^ 2 + u' ^ 2 + 2 * u * u' * Real.cos (|h - h'| * Real.log p) ≤
          (|u| + |u'|) ^ 2 := by
        have hcos : 2 * u * u' * Real.cos (|h - h'| * Real.log p) ≤ 2 * |u| * |u'| := by
          have habs : |2 * u * u' * Real.cos (|h - h'| * Real.log p)| ≤ 2 * |u| * |u'| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
            calc 2 * |u| * |u'| * |Real.cos (|h - h'| * Real.log p)|
                ≤ 2 * |u| * |u'| * 1 :=
                  mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
              _ = 2 * |u| * |u'| := mul_one _
          exact (le_abs_self _).trans habs
        have hsq_u : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
        have hsq_u' : u' ^ 2 = |u'| ^ 2 := (sq_abs u').symm
        nlinarith [hsq_u, hsq_u']
      have hqnn : 0 ≤ u ^ 2 + u' ^ 2 + 2 * u * u' * Real.cos (|h - h'| * Real.log p) := by
        have hId : u ^ 2 + u' ^ 2 + 2 * u * u' * Real.cos (|h - h'| * Real.log p) =
            (u + u' * Real.cos (|h - h'| * Real.log p)) ^ 2 +
              u' ^ 2 * (Real.sin (|h - h'| * Real.log p)) ^ 2 := by
          have := Real.cos_sq_add_sin_sq (|h - h'| * Real.log p); nlinarith
        rw [hId]; positivity
      calc (p : ℝ) ^ (-(2 * σ)) *
              (u ^ 2 + u' ^ 2 + 2 * u * u' * Real.cos (|h - h'| * Real.log p))
          ≤ ((1 : ℝ) / p) * (|u| + |u'|) ^ 2 :=
            mul_le_mul hpow hquad hqnn (by positivity)
        _ = (|u| + |u'|) ^ 2 * ((1 : ℝ) / p) := mul_comm _ _
    have h4 : ‖(p : ℂ) ^ (-(σ : ℂ)) * ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) +
        (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))‖ ^ 4 =
        (‖(p : ℂ) ^ (-(σ : ℂ)) * ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) +
          (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))‖ ^ 2) ^ 2 := by ring
    rw [h4]
    calc (‖_‖ ^ 2) ^ 2 ≤ ((|u| + |u'|) ^ 2 * ((1 : ℝ) / p)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hsq 2
      _ = (|u| + |u'|) ^ 4 * ((1 : ℝ) / (p : ℝ) ^ 2) := by ring
  calc ∑ p ∈ S, _ ≤ ∑ p ∈ S, (|u| + |u'|) ^ 4 * (if p.Prime then (1 : ℝ) / (p : ℝ) ^ 2 else 0) :=
        Finset.sum_le_sum hterm
    _ = (|u| + |u'|) ^ 4 * ∑ p ∈ S, (if p.Prime then (1 : ℝ) / (p : ℝ) ^ 2 else 0) := by
        rw [← Finset.mul_sum]
    _ ≤ (|u| + |u'|) ^ 4 * ∑' p : ℕ, if p.Prime then (1 : ℝ) / (p : ℝ) ^ 2 else 0 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact EulerProduct.summable_prime_one_div_sq.sum_le_tsum S fun p _ ↦ by
          split_ifs <;> positivity

/-- **Lemma 5, odd moments**: for any `K, K' > 0`, odd `m : ℕ`, real
weights `u, u'`, and arbitrary shift functions `h, h' : ℝ → ℝ`, the `m`-th moment of
`primeComboSum` is `O(Y ^ (2 * m) / T)` as `T → ∞`. -/
theorem primeComboSum_odd_moment_isBigO {K K' : ℝ} (hK : 0 < K) (hK' : 0 < K')
    {m : ℕ} (hm : Odd m) (u u' : ℝ) (h h' : ℝ → ℝ) :
    (fun T ↦ ∫ t, (primeComboSum K K' T (h T) (h' T) u u' t) ^ m
        ∂(TauCeti.Probability.uniformMeasure T (2 * T))) =O[atTop]
      (fun T ↦ (paramY K' T) ^ (2 * m) / T) := by
  refine IsBigO.of_bound (2 * (|u| + |u'|) ^ m) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_sigmaZero_mem hK,
    eventually_two_le_paramY_le_paramX hK'] with T hT ⟨hσ, _⟩ ⟨h2Y, _⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact abs_integral_uniformMeasure_primeComboSum_pow_odd_le_of_pos
    hT (by linarith) (by linarith) hm u u' (h T) (h' T)

/-- **Lemma 5, even-moment Gaussian expansion**: deterministic error bound
comparing the `2k`-th moment of `primeComboSum` to the Gaussian moment
`2^{-k} ((2k)! / k!) V(u, u')^k`, with explicit `O_k(V^{k-2}) + O(Y^{4k} / T)` remainder. -/
theorem primeComboSum_even_moment_eq_diagMoment_add_error
    {K K' T : ℝ} (hT : 0 < T) (hσ : 1 / 2 ≤ sigmaZero K T) (hY : 0 ≤ paramY K' T)
    (k : ℕ) (u u' h h' : ℝ) :
    |(∫ t, (primeComboSum K K' T h h' u u' t) ^ (2 * k)
          ∂(TauCeti.Probability.uniformMeasure T (2 * T))) -
        (2 : ℝ) ^ (-(k : ℤ)) * (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) *
          (primeSumVar1 K K' T h h' u u') ^ k| ≤
      (if k < 2 then 0 else
        (2 : ℝ) ^ (-(k : ℤ)) * (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) *
          ((k * (k - 1) : ℝ) *
            ((|u| + |u'|) ^ 4 * ∑' p : ℕ, if p.Prime then (1 : ℝ) / (p : ℝ) ^ 2 else 0)) *
          (primeSumVar1 K K' T h h' u u') ^ (k - 2)) +
      2 * (|u| + |u'|) ^ (2 * k) * ((paramY K' T) ^ (4 * k) / T) := by
  set S₁ := (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime
  set c : ℕ → ℂ := fun p ↦ (p : ℂ) ^ (-(sigmaZero K T : ℂ)) *
    ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) + (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))
  have h1 := abs_integral_uniformMeasure_primeComboSum_pow_two_mul_sub_diagMoment_le_of_pos
    hT (by linarith) hY k u u' h h'
  have h2 := abs_diagMoment_sub_gaussian_moment_le S₁ c k
  have hV : (1 / 2) * ∑ p ∈ S₁, ‖c p‖ ^ 2 = primeSumVar1 K K' T h h' u u' :=
    half_sum_norm_sq_combo_eq K K' T h h' u u'
  rw [hV] at h2
  have htri := abs_sub_le
    (∫ t, (primeComboSum K K' T h h' u u' t) ^ (2 * k)
      ∂(TauCeti.Probability.uniformMeasure T (2 * T)))
    (diagMoment S₁ c k)
    ((2 : ℝ) ^ (-(k : ℤ)) * (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) *
      (primeSumVar1 K K' T h h' u u') ^ k)
  have h2' : |diagMoment S₁ c k -
        (2 : ℝ) ^ (-(k : ℤ)) * (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) *
          (primeSumVar1 K K' T h h' u u') ^ k| ≤
      if k < 2 then 0 else
        (2 : ℝ) ^ (-(k : ℤ)) * (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) *
          ((k * (k - 1) : ℝ) *
            ((|u| + |u'|) ^ 4 * ∑' p : ℕ, if p.Prime then (1 : ℝ) / (p : ℝ) ^ 2 else 0)) *
          (primeSumVar1 K K' T h h' u u') ^ (k - 2) := by
    refine h2.trans ?_
    split_ifs with hk
    · exact le_rfl
    · have hk2 : 2 ≤ k := le_of_not_gt hk
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        nlinarith
      have h4 := sum_coeff_combo_norm_pow_four_le (h := h) (h' := h') (u := u) (u' := u')
        hσ S₁ fun p hp ↦ (Finset.mem_filter.1 hp).2
      have hVnn : 0 ≤ primeSumVar1 K K' T h h' u u' := primeSumVar1_nonneg _ _ _ _ _ _ _
      gcongr
  linarith

/-- **Lemma 5, even-moment upper bound**: for `0 < T`,
`1 / 2 ≤ sigmaZero K T`, and `0 ≤ paramY K' T`, the `2k`-th moment of `primeComboSum` is bounded by
the `1 / p`-weighted Gaussian `2k`-th moment plus `2 * (|u| + |u'|) ^ (2 * k) * (Y ^ (4 * k) / T)`.
-/
theorem primeComboSum_even_moment_le_gaussian_add_error
    {K K' T : ℝ} (hT : 0 < T) (hσ : 1 / 2 ≤ sigmaZero K T) (hY : 0 ≤ paramY K' T)
    (k : ℕ) (u u' h h' : ℝ) :
    ∫ t, (primeComboSum K K' T h h' u u' t) ^ (2 * k)
        ∂(TauCeti.Probability.uniformMeasure T (2 * T)) ≤
      (2 : ℝ) ^ (-(k : ℤ)) * (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) *
        (primeSumVar 0 (paramY K' T) (1 / 2) h h' u u') ^ k +
      2 * (|u| + |u'|) ^ (2 * k) * ((paramY K' T) ^ (4 * k) / T) := by
  set S₁ := (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime
  set c : ℕ → ℂ := fun p ↦ (p : ℂ) ^ (-(sigmaZero K T : ℂ)) *
    ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) + (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))
  have h1 := abs_integral_uniformMeasure_primeComboSum_pow_two_mul_sub_diagMoment_le_of_pos
    hT (by linarith) hY k u u' h h'
  have h2 := diagMoment_le_factorial_mul_pow S₁ c k
  rw [half_sum_norm_sq_combo_eq K K' T h h' u u'] at h2
  have h3 : (primeSumVar1 K K' T h h' u u') ^ k ≤
      (primeSumVar 0 (paramY K' T) (1 / 2) h h' u u') ^ k :=
    pow_le_pow_left₀ (primeSumVar1_nonneg _ _ _ _ _ _ _)
      (primeSumVar1_le_primeSumVar_half hσ) k
  have h4 : diagMoment S₁ c k ≤
      (2 : ℝ) ^ (-(k : ℤ)) * (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) *
        (primeSumVar 0 (paramY K' T) (1 / 2) h h' u u') ^ k :=
    h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  linarith [(abs_le.1 h1).2]

/-! ### Part 2: Uniform `2q`-th Moments of Complex Prime Sums and `P₂` -/

/-- Uniform `2q`-th moment bound for any complex prime Dirichlet polynomial
`complexPrimeSum A B (σ + i(t + a))` under `uniformMeasure T (2 * T)`, derived from the
Montgomery–Vaughan / Hilbert inequality mean-value bound in `DirichletMoment`. -/
theorem integral_uniformMeasure_norm_complexPrimeSum_pow_two_mul_le
    {A B σ T : ℝ} (hT : 0 < T) (hB : 1 ≤ B) (a : ℝ) (q : ℕ) :
    ∫ t, ‖complexPrimeSum A B ((σ : ℂ) + Complex.I * (t + a))‖ ^ (2 * q)
        ∂(TauCeti.Probability.uniformMeasure T (2 * T)) ≤
      (1 + 2 * Real.pi * B ^ q / T) * (q.factorial : ℝ) *
        (∑ p ∈ ((Finset.Iic ⌊B⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ A < (p : ℝ)),
          (p : ℝ) ^ (-(2 * σ))) ^ q := by
  set S := ((Finset.Iic ⌊B⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ A < (p : ℝ))
  set M := ⌊B⌋₊
  have hM_pos : 0 < M := Nat.floor_pos.2 hB
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
  have hS_le : ∀ p ∈ S, p ≤ M := fun p hp ↦
    Finset.mem_Iic.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1
  let c : ℕ → ℂ := fun p ↦ (p : ℂ) ^ (-((σ : ℂ) + Complex.I * (a : ℂ)))
  have hcongr : ∀ t : ℝ,
      complexPrimeSum A B ((σ : ℂ) + Complex.I * (t + a)) =
        ∑ p ∈ S, c p * (p : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
    intro t
    rw [complexPrimeSum_def]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hS_prime p hp).ne_zero
    have hexp : -((σ : ℂ) + Complex.I * ((t : ℂ) + (a : ℂ))) =
        -((σ : ℂ) + Complex.I * (a : ℂ)) + -(Complex.I * (t : ℂ)) := by ring
    rw [hexp, Complex.cpow_add _ _ hp_ne]
  have hnorm_c : ∀ p ∈ S, ‖c p‖ ^ 2 = (p : ℝ) ^ (-(2 * σ)) := by
    intro p hp
    have hpr : p.Prime := hS_prime p hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hpr.pos
    dsimp only [c]
    rw [Complex.norm_natCast_cpow_of_pos hpr.pos]
    have hre : (-((σ : ℂ) + Complex.I * (a : ℂ))).re = -σ := by simp
    rw [hre, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  rw [TauCeti.Probability.integral_uniformMeasure (by linarith : T ≤ 2 * T), smul_eq_mul]
  have h2TT : 2 * T - T = T := by ring
  rw [h2TT]
  have hdm := AnalyticNumberTheory.intervalIntegral_norm_sum_prime_cpow_pow_two_mul_le
    (q := q) hS_prime hS_le hM_pos c (by linarith : T ≤ 2 * T)
  rw [h2TT] at hdm
  have hint_eq : (∫ t in T..(2 * T),
        ‖complexPrimeSum A B ((σ : ℂ) + Complex.I * (t + a))‖ ^ (2 * q)) =
      ∫ t in T..(2 * T), ‖∑ p ∈ S, c p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ (2 * q) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [hcongr t]
  have hsum_eq : ∑ p ∈ S, ‖c p‖ ^ 2 = ∑ p ∈ S, (p : ℝ) ^ (-(2 * σ)) :=
    Finset.sum_congr rfl hnorm_c
  rw [hint_eq]
  have hM_le : (M : ℝ) ≤ B := Nat.floor_le (by linarith)
  have hMpow : (M : ℝ) ^ q ≤ B ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le q
  have hcoeff : T⁻¹ * (T + 2 * Real.pi * (M : ℝ) ^ q) ≤ 1 + 2 * Real.pi * B ^ q / T := by
    have h1 : T⁻¹ * (T + 2 * Real.pi * (M : ℝ) ^ q) = 1 + 2 * Real.pi * (M : ℝ) ^ q / T := by
      field_simp [hT.ne']
    rw [h1]
    gcongr
  calc T⁻¹ * ∫ t in T..(2 * T), ‖∑ p ∈ S, c p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ (2 * q)
      ≤ T⁻¹ * ((T + 2 * Real.pi * (M : ℝ) ^ q) * (q.factorial : ℝ) *
          (∑ p ∈ S, ‖c p‖ ^ 2) ^ q) :=
        mul_le_mul_of_nonneg_left hdm (inv_nonneg.2 hT.le)
    _ = (T⁻¹ * (T + 2 * Real.pi * (M : ℝ) ^ q)) * (q.factorial : ℝ) *
          (∑ p ∈ S, (p : ℝ) ^ (-(2 * σ))) ^ q := by rw [hsum_eq]; ring
    _ ≤ (1 + 2 * Real.pi * B ^ q / T) * (q.factorial : ℝ) *
          (∑ p ∈ S, (p : ℝ) ^ (-(2 * σ))) ^ q := by
        have hSnn : 0 ≤ (∑ p ∈ S, (p : ℝ) ^ (-(2 * σ))) ^ q :=
          pow_nonneg (Finset.sum_nonneg fun p _ ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _) q
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)) hSnn

/-- Uniform `2q`-th moment bound for `primeSum2` at abscissa `sigmaZero K T`. -/
theorem integral_uniformMeasure_primeSum2_pow_two_mul_le
    {K K' T : ℝ} (hT : 0 < T) (hX : 1 ≤ paramX K' T) (a : ℝ) (q : ℕ) :
    ∫ t, (primeSum2 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + a))) ^ (2 * q)
        ∂(TauCeti.Probability.uniformMeasure T (2 * T)) ≤
      (1 + 2 * Real.pi * (paramX K' T) ^ q / T) * (q.factorial : ℝ) *
        (∑ p ∈ ((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
            (fun p : ℕ ↦ paramY K' T < (p : ℝ)), (p : ℝ) ^ (-(2 * sigmaZero K T))) ^ q := by
  set μ := TauCeti.Probability.uniformMeasure T (2 * T)
  have hcont_c : Continuous fun t : ℝ ↦
      complexPrimeSum (paramY K' T) (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a)) :=
    continuous_complexPrimeSum_line (paramY K' T) (paramX K' T) (sigmaZero K T) a
  have hint_re : Integrable (fun t : ℝ ↦
      (primeSum2 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + a))) ^ (2 * q)) μ := by
    have hcont : Continuous fun t : ℝ ↦
        (primeSum2 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + a))) ^ (2 * q) := by
      simp_rw [primeSum2_def]; exact (Complex.continuous_re.comp hcont_c).pow (2 * q)
    exact TauCeti.Probability.integrable_uniformMeasure
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : T ≤ 2 * T)).1
        (hcont.intervalIntegrable T (2 * T)))
  have hint_norm : Integrable (fun t : ℝ ↦
      ‖complexPrimeSum (paramY K' T) (paramX K' T)
        ((sigmaZero K T : ℂ) + Complex.I * (t + a))‖ ^ (2 * q)) μ :=
    TauCeti.Probability.integrable_uniformMeasure
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : T ≤ 2 * T)).1
        ((hcont_c.norm.pow (2 * q)).intervalIntegrable T (2 * T)))
  have hmono : ∫ t, (primeSum2 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + a))) ^ (2 * q) ∂μ ≤
      ∫ t, ‖complexPrimeSum (paramY K' T) (paramX K' T)
        ((sigmaZero K T : ℂ) + Complex.I * (t + a))‖ ^ (2 * q) ∂μ := by
    refine integral_mono hint_re hint_norm fun t ↦ ?_
    rw [primeSum2_def, pow_mul, pow_mul]
    have hsq : ((complexPrimeSum (paramY K' T) (paramX K' T)
        ((sigmaZero K T : ℂ) + Complex.I * (t + a))).re) ^ 2 ≤
        ‖complexPrimeSum (paramY K' T) (paramX K' T)
          ((sigmaZero K T : ℂ) + Complex.I * (t + a))‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    exact pow_le_pow_left₀ (sq_nonneg _) hsq q
  exact hmono.trans (integral_uniformMeasure_norm_complexPrimeSum_pow_two_mul_le hT hX a q)

private lemma sum_rpow_neg_two_sigma_le_sum_inv {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    ∑ p ∈ S, (p : ℝ) ^ (-(2 * σ)) ≤ ∑ p ∈ S, (1 : ℝ) / p := by
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_le
  calc (p : ℝ) ^ (-(2 * σ)) ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    _ = (1 : ℝ) / p := by rw [Real.rpow_neg_one, one_div]

private lemma eventually_paramX_div_le {K' : ℝ} (hK' : 0 < K') :
    ∀ᶠ T : ℝ in atTop, 2 * Real.pi * paramX K' T / T ≤ 1 := by
  have hlll : Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log T))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have hpow : Tendsto (fun T : ℝ ↦ 2 * Real.pi * T ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (2 * Real.pi)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlll.eventually_ge_atTop (2 / K'),
    hpow.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with T hT1 hbig hsmall
  have hT0 : 0 < T := zero_lt_one.trans hT1
  have hexp_le : 1 / (K' * Real.log (Real.log (Real.log T))) ≤ 1 / 2 := by
    have hmul : 2 ≤ K' * Real.log (Real.log (Real.log T)) := by
      have := mul_le_mul_of_nonneg_left hbig hK'.le
      rwa [mul_div_cancel₀ _ hK'.ne'] at this
    exact one_div_le_one_div_of_le two_pos hmul
  have hXle : paramX K' T ≤ T ^ (1 / 2 : ℝ) := by
    rw [paramX_def]
    exact Real.rpow_le_rpow_of_exponent_le hT1.le hexp_le
  have hdiv : paramX K' T / T ≤ T ^ (-(1 / 2 : ℝ)) := by
    calc paramX K' T / T ≤ T ^ (1 / 2 : ℝ) / T := div_le_div_of_nonneg_right hXle hT0.le
      _ = T ^ (-(1 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hT0]; norm_num
  calc 2 * Real.pi * paramX K' T / T = 2 * Real.pi * (paramX K' T / T) := by ring
    _ ≤ 2 * Real.pi * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ ≤ 1 := hsmall.le

/-- Uniform second-moment bound for `primeSum2` at `sigmaZero K T`: eventually in `T`, for every
shift `a : ℝ`, `E[P₂(σ₀ + i(τ + a))²] ≤ 2 log log log T`. -/
theorem eventually_integral_uniformMeasure_primeSum2_sq_le {K K' : ℝ}
    (hK : 0 < K) (hK' : 0 < K') :
    ∀ᶠ T : ℝ in atTop, ∀ a : ℝ,
      ∫ t, (primeSum2 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + a))) ^ 2
          ∂(TauCeti.Probability.uniformMeasure T (2 * T)) ≤
        2 * Real.log (Real.log (Real.log T)) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_sigmaZero_mem hK,
    eventually_two_le_paramY_le_paramX hK', eventually_paramX_div_le hK',
    eventually_sum_primes_inv_paramY_paramX_le hK'] with T hT ⟨hσ, _⟩ ⟨h2Y, hYX⟩ hXdiv hrec a
  have hbd := integral_uniformMeasure_primeSum2_pow_two_mul_le (K := K) (K' := K') hT
    (by linarith) a 1
  simp only [mul_one, pow_one, Nat.factorial_one, Nat.cast_one] at hbd
  have hsum_le : ∑ p ∈ ((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
      (fun p : ℕ ↦ paramY K' T < (p : ℝ)), (p : ℝ) ^ (-(2 * sigmaZero K T)) ≤
      Real.log (Real.log (Real.log T)) :=
    (sum_rpow_neg_two_sigma_le_sum_inv
      (fun _ hp ↦ (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2) hσ.le).trans hrec
  have hsum_nn : 0 ≤ ∑ p ∈ ((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
      (fun p : ℕ ↦ paramY K' T < (p : ℝ)), (p : ℝ) ^ (-(2 * sigmaZero K T)) :=
    Finset.sum_nonneg fun p _ ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _
  calc ∫ t, (primeSum2 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + a))) ^ 2
          ∂(TauCeti.Probability.uniformMeasure T (2 * T))
      ≤ (1 + 2 * Real.pi * paramX K' T / T) *
          ∑ p ∈ ((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
            (fun p : ℕ ↦ paramY K' T < (p : ℝ)), (p : ℝ) ^ (-(2 * sigmaZero K T)) := hbd
    _ ≤ 2 * Real.log (Real.log (Real.log T)) :=
        mul_le_mul (by linarith) hsum_le hsum_nn (by norm_num)

/-- Uniform second-moment bound for `primeSum1` at `sigmaZero K T`: eventually in `T`, for every
shift `a : ℝ`, `E[P₁(σ₀ + i(τ + a))²] ≤ 2 log log T`. -/
theorem eventually_integral_uniformMeasure_primeSum1_sq_le {K K' : ℝ}
    (hK : 0 < K) (hK' : 0 < K') :
    ∀ᶠ T : ℝ in atTop, ∀ a : ℝ,
      ∫ t, (primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + a))) ^ 2
          ∂(TauCeti.Probability.uniformMeasure T (2 * T)) ≤
        2 * Real.log (Real.log T) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_sigmaZero_mem hK,
    eventually_two_le_paramY_le_paramX hK', eventually_paramX_div_le hK',
    eventually_sum_primes_inv_paramY_le hK'] with T hT ⟨hσ, _⟩ ⟨h2Y, hYX⟩ hXdiv hrec a
  set μ := TauCeti.Probability.uniformMeasure T (2 * T)
  have hcont_c := continuous_complexPrimeSum_line 0 (paramY K' T) (sigmaZero K T) a
  have hint_re : Integrable (fun t : ℝ ↦
      (primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + a))) ^ 2) μ := by
    have hcont : Continuous fun t : ℝ ↦
        (primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + a))) ^ 2 := by
      simp_rw [primeSum1_def]; exact (Complex.continuous_re.comp hcont_c).pow 2
    exact TauCeti.Probability.integrable_uniformMeasure
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : T ≤ 2 * T)).1
        (hcont.intervalIntegrable T (2 * T)))
  have hint_norm : Integrable (fun t : ℝ ↦
      ‖complexPrimeSum 0 (paramY K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a))‖ ^ 2) μ :=
    TauCeti.Probability.integrable_uniformMeasure
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : T ≤ 2 * T)).1
        ((hcont_c.norm.pow 2).intervalIntegrable T (2 * T)))
  have hmono : ∫ t, (primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + a))) ^ 2 ∂μ ≤
      ∫ t, ‖complexPrimeSum 0 (paramY K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a))‖ ^ 2
        ∂μ := by
    refine integral_mono hint_re hint_norm fun t ↦ ?_
    rw [primeSum1_def, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hbd := integral_uniformMeasure_norm_complexPrimeSum_pow_two_mul_le
    (A := 0) (B := paramY K' T) (σ := sigmaZero K T) hT (by linarith) a 1
  simp only [mul_one, pow_one, Nat.factorial_one, Nat.cast_one] at hbd
  rw [filter_Iic_prime_pos_eq] at hbd
  have hYdiv : 2 * Real.pi * paramY K' T / T ≤ 1 := by
    calc 2 * Real.pi * paramY K' T / T ≤ 2 * Real.pi * paramX K' T / T := by gcongr
      _ ≤ 1 := hXdiv
  have hsum_le : ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
      (p : ℝ) ^ (-(2 * sigmaZero K T)) ≤ Real.log (Real.log T) :=
    (sum_rpow_neg_two_sigma_le_sum_inv (fun _ hp ↦ (Finset.mem_filter.1 hp).2) hσ.le).trans hrec
  have hsum_nn : 0 ≤ ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
      (p : ℝ) ^ (-(2 * sigmaZero K T)) :=
    Finset.sum_nonneg fun p _ ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _
  exact (hmono.trans hbd).trans (mul_le_mul (by linarith) hsum_le hsum_nn (by norm_num))

/-! ### Part 3: Stirling Upper Bound, Lemma 7, and Complex `9.5` Tail Bounds -/

private lemma factorial_le_exp_mul_sqrt_mul_div_pow {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hanti : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one] at hanti
  have hden_pos : 0 < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) *
      (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by positivity
  have hmul := (div_le_iff₀ hden_pos).1 hanti
  have hsqrt : Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
    Real.sqrt_mul zero_le_two _
  rw [hsqrt] at hmul
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  refine hmul.trans_eq ?_
  field_simp [hsq2]

private lemma markov_uniformMeasure_complexPrimeSum {A B σ T a L : ℝ}
    (hT : 0 < T) (hB : 1 ≤ B) (hL : 0 < L) (q : ℕ) :
    (TauCeti.Probability.uniformMeasure T (2 * T)).real
        {t : ℝ | L < ‖complexPrimeSum A B ((σ : ℂ) + Complex.I * (t + a))‖} ≤
      ((1 + 2 * Real.pi * B ^ q / T) * (q.factorial : ℝ) *
        (∑ p ∈ ((Finset.Iic ⌊B⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ A < (p : ℝ)),
          (p : ℝ) ^ (-(2 * σ))) ^ q) / L ^ (2 * q) := by
  set μ := TauCeti.Probability.uniformMeasure T (2 * T)
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  set g : ℝ → ℝ := fun t ↦ ‖complexPrimeSum A B ((σ : ℂ) + Complex.I * (t + a))‖
  have hg_cont : Continuous g := (continuous_complexPrimeSum_line A B σ a).norm
  set E : Set ℝ := {t : ℝ | L < g t}
  have hE_meas : MeasurableSet E := (isOpen_lt continuous_const hg_cont).measurableSet
  have hint : Integrable (fun t : ℝ ↦ (g t) ^ (2 * q)) μ :=
    TauCeti.Probability.integrable_uniformMeasure
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : T ≤ 2 * T)).1
        ((hg_cont.pow (2 * q)).intervalIntegrable T (2 * T)))
  have hmarkov : L ^ (2 * q) * μ.real E ≤ ∫ t, (g t) ^ (2 * q) ∂μ := by
    calc L ^ (2 * q) * μ.real E
        = ∫ _ in E, L ^ (2 * q) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ t in E, (g t) ^ (2 * q) ∂μ :=
          setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn hE_meas
            fun t ht ↦ pow_le_pow_left₀ hL.le (le_of_lt ht) (2 * q)
      _ ≤ ∫ t, (g t) ^ (2 * q) ∂μ :=
          setIntegral_le_integral hint (ae_of_all _ fun t ↦ pow_nonneg (norm_nonneg _) _)
  have hmom := integral_uniformMeasure_norm_complexPrimeSum_pow_two_mul_le
    (A := A) (B := B) (σ := σ) hT hB a q
  exact (le_div_iff₀' (pow_pos hL (2 * q))).2 (hmarkov.trans hmom)

private lemma tail_bound_sub_three_quarters_log {A B σ T a L : ℝ}
    (hT : 0 < T) (hB : 1 ≤ B) (hσ : 1 / 2 ≤ σ) (hL : 3 ≤ L)
    (hS : ∑ p ∈ ((Finset.Iic ⌊B⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ A < (p : ℝ)),
        (1 : ℝ) / p ≤ L - (3 / 4) * Real.log L)
    (hBdiv : 2 * Real.pi * B ^ ⌊L⌋₊ / T ≤ 1) :
    (TauCeti.Probability.uniformMeasure T (2 * T)).real
        {t : ℝ | L < ‖complexPrimeSum A B ((σ : ℂ) + Complex.I * (t + a))‖} ≤
      2 * Real.exp 2 * Real.exp (-L) := by
  set q : ℕ := ⌊L⌋₊
  have hL_pos : 0 < L := by linarith
  have hq_ge3 : 3 ≤ q := Nat.le_floor hL
  have hq_ge1 : 1 ≤ q := by omega
  have hq_le : (q : ℝ) ≤ L := Nat.floor_le hL_pos.le
  have hq_gt : L - 1 < (q : ℝ) := by linarith [Nat.lt_floor_add_one L]
  have hS_pow : ∑ p ∈ ((Finset.Iic ⌊B⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ A < (p : ℝ)),
      (p : ℝ) ^ (-(2 * σ)) ≤ L - (3 / 4) * Real.log L :=
    (sum_rpow_neg_two_sigma_le_sum_inv
      (fun _ hp ↦ (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2) hσ).trans hS
  set S_val : ℝ := ∑ p ∈ ((Finset.Iic ⌊B⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ A < (p : ℝ)),
    (p : ℝ) ^ (-(2 * σ))
  have hS_nn : 0 ≤ S_val :=
    Finset.sum_nonneg fun p _ ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hmk := markov_uniformMeasure_complexPrimeSum (A := A) (B := B) (σ := σ) (a := a) hT hB
    hL_pos q
  have hst := factorial_le_exp_mul_sqrt_mul_div_pow hq_ge1
  have hSdiv : S_val / L ≤ Real.exp (-(3 / 4) * Real.log L / L) := by
    calc S_val / L ≤ (L - (3 / 4) * Real.log L) / L := div_le_div_of_nonneg_right hS_pow hL_pos.le
      _ = -(3 / 4) * Real.log L / L + 1 := by field_simp [hL_pos.ne']; ring
      _ ≤ Real.exp (-(3 / 4) * Real.log L / L) := Real.add_one_le_exp _
  have hSdiv_pow : (S_val / L) ^ q ≤ (Real.sqrt L)⁻¹ := by
    have hq_ratio : (2 / 3 : ℝ) ≤ (q : ℝ) / L := by
      rw [le_div_iff₀ hL_pos]; linarith
    have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    have hexp_le : (q : ℝ) * (-(3 / 4) * Real.log L / L) ≤ -(1 / 2) * Real.log L := by
      have hmul : (q : ℝ) * (-(3 / 4) * Real.log L / L) =
          -((3 / 4) * ((q : ℝ) / L) * Real.log L) := by ring
      rw [hmul]
      nlinarith
    calc (S_val / L) ^ q ≤ (Real.exp (-(3 / 4) * Real.log L / L)) ^ q :=
          pow_le_pow_left₀ (div_nonneg hS_nn hL_pos.le) hSdiv q
      _ = Real.exp ((q : ℝ) * (-(3 / 4) * Real.log L / L)) := (Real.exp_nat_mul _ q).symm
      _ ≤ Real.exp (-(1 / 2) * Real.log L) := Real.exp_le_exp.2 hexp_le
      _ = (Real.sqrt L)⁻¹ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hL_pos.le, Real.rpow_def_of_pos hL_pos]
          congr 1; ring
  have hq_div_le : ((q : ℝ) / L) ^ q ≤ 1 :=
    pow_le_one₀ (div_nonneg (Nat.cast_nonneg q) hL_pos.le) ((div_le_one hL_pos).2 hq_le)
  have hexp_q : (Real.exp 1)⁻¹ ^ q ≤ Real.exp 1 * Real.exp (-L) := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hsqrt_q : Real.sqrt (q : ℝ) ≤ Real.sqrt L := Real.sqrt_le_sqrt hq_le
  have hsqrt_cancel : Real.sqrt L * (Real.sqrt L)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.2 hL_pos).ne'
  have hmain : (q.factorial : ℝ) * S_val ^ q / L ^ (2 * q) ≤ Real.exp 2 * Real.exp (-L) := by
    have hL2q : L ^ (2 * q) = L ^ q * L ^ q := by rw [two_mul, pow_add]
    calc (q.factorial : ℝ) * S_val ^ q / L ^ (2 * q)
        ≤ (Real.exp 1 * Real.sqrt (q : ℝ) * ((q : ℝ) / Real.exp 1) ^ q) * S_val ^ q /
            L ^ (2 * q) := by
          gcongr
      _ = Real.exp 1 * Real.sqrt (q : ℝ) * ((Real.exp 1)⁻¹ ^ q) * ((q : ℝ) / L) ^ q *
            (S_val / L) ^ q := by
          rw [hL2q, div_pow, div_pow, div_pow, inv_pow]; ring
      _ ≤ Real.exp 1 * Real.sqrt L * (Real.exp 1 * Real.exp (-L)) * 1 * (Real.sqrt L)⁻¹ := by
          have h1 : Real.exp 1 * Real.sqrt (q : ℝ) ≤ Real.exp 1 * Real.sqrt L := by gcongr
          have h2 : Real.exp 1 * Real.sqrt (q : ℝ) * ((Real.exp 1)⁻¹ ^ q) ≤
              Real.exp 1 * Real.sqrt L * (Real.exp 1 * Real.exp (-L)) :=
            mul_le_mul h1 hexp_q (by positivity) (by positivity)
          have h3 : Real.exp 1 * Real.sqrt (q : ℝ) * ((Real.exp 1)⁻¹ ^ q) * ((q : ℝ) / L) ^ q ≤
              Real.exp 1 * Real.sqrt L * (Real.exp 1 * Real.exp (-L)) * 1 :=
            mul_le_mul h2 hq_div_le (by positivity) (by positivity)
          exact mul_le_mul h3 hSdiv_pow (by positivity) (by positivity)
      _ = Real.exp 2 * Real.exp (-L) := by
          have he2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
            rw [← Real.exp_add]; norm_num
          calc Real.exp 1 * Real.sqrt L * (Real.exp 1 * Real.exp (-L)) * 1 * (Real.sqrt L)⁻¹
              = (Real.exp 1 * Real.exp 1) * (Real.sqrt L * (Real.sqrt L)⁻¹) * Real.exp (-L) := by
                ring
            _ = Real.exp 2 * Real.exp (-L) := by rw [he2, hsqrt_cancel, mul_one]
  calc (TauCeti.Probability.uniformMeasure T (2 * T)).real
          {t : ℝ | L < ‖complexPrimeSum A B ((σ : ℂ) + Complex.I * (t + a))‖}
      ≤ ((1 + 2 * Real.pi * B ^ q / T) * (q.factorial : ℝ) * S_val ^ q) / L ^ (2 * q) := hmk
    _ = (1 + 2 * Real.pi * B ^ q / T) * ((q.factorial : ℝ) * S_val ^ q / L ^ (2 * q)) := by ring
    _ ≤ 2 * (Real.exp 2 * Real.exp (-L)) :=
        mul_le_mul (by linarith) hmain (by positivity) (by norm_num)
    _ = 2 * Real.exp 2 * Real.exp (-L) := by ring

private lemma tail_bound_nine_half {A B σ T a L c : ℝ}
    (hT : 0 < T) (hB : 1 ≤ B) (hσ : 1 / 2 ≤ σ) (hL : 0 < L)
    (hc0 : 0 < c) (hc_le : c ≤ 90.25) (hcL : 1 ≤ c * L)
    (hS : ∑ p ∈ ((Finset.Iic ⌊B⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ A < (p : ℝ)),
        (1 : ℝ) / p ≤ L)
    (hBdiv : 2 * Real.pi * B ^ ⌊c * L⌋₊ / T ≤ 1) :
    (TauCeti.Probability.uniformMeasure T (2 * T)).real
        {t : ℝ | 9.5 * L < ‖complexPrimeSum A B ((σ : ℂ) + Complex.I * (t + a))‖} ≤
      2 * Real.exp 2 * Real.sqrt (c * L) * Real.exp (-(c * L)) := by
  set q : ℕ := ⌊c * L⌋₊
  have hq_ge1 : 1 ≤ q := Nat.le_floor (by simpa using hcL)
  have hq_le : (q : ℝ) ≤ c * L := Nat.floor_le (by positivity)
  have hq_gt : c * L - 1 < (q : ℝ) := by linarith [Nat.lt_floor_add_one (c * L)]
  set S_val : ℝ := ∑ p ∈ ((Finset.Iic ⌊B⌋₊).filter Nat.Prime).filter (fun p : ℕ ↦ A < (p : ℝ)),
    (p : ℝ) ^ (-(2 * σ))
  have hS_nn : 0 ≤ S_val :=
    Finset.sum_nonneg fun p _ ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hS_le : S_val ≤ L :=
    (sum_rpow_neg_two_sigma_le_sum_inv
      (fun _ hp ↦ (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2) hσ).trans hS
  have hmk := markov_uniformMeasure_complexPrimeSum (A := A) (B := B) (σ := σ) (a := a) hT hB
    (by positivity : 0 < 9.5 * L) q
  have hst := factorial_le_exp_mul_sqrt_mul_div_pow hq_ge1
  have hbase : (q : ℝ) / (90.25 * Real.exp 1 * L) ≤ (Real.exp 1)⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (Real.exp 1)⁻¹ * (90.25 * Real.exp 1 * L) = 90.25 * L := by
      field_simp [(Real.exp_pos 1).ne']
    rw [h1]
    nlinarith
  have hpow_le : ((q : ℝ) / (90.25 * Real.exp 1 * L)) ^ q ≤ Real.exp 1 * Real.exp (-(c * L)) := by
    calc ((q : ℝ) / (90.25 * Real.exp 1 * L)) ^ q
        ≤ ((Real.exp 1)⁻¹) ^ q := pow_le_pow_left₀ (by positivity) hbase q
      _ = Real.exp (-(q : ℝ)) := by rw [← Real.exp_neg, ← Real.exp_nat_mul]; simp
      _ ≤ Real.exp (1 + -(c * L)) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp 1 * Real.exp (-(c * L)) := Real.exp_add 1 _
  have h95 : (9.5 * L) ^ (2 * q) = (90.25 * L) ^ q * L ^ q := by
    rw [pow_mul, mul_pow, show (9.5 : ℝ) ^ 2 = 90.25 by norm_num,
      show 90.25 * L ^ 2 = (90.25 * L) * L by ring, mul_pow]
  have hmain : (q.factorial : ℝ) * S_val ^ q / (9.5 * L) ^ (2 * q) ≤
      Real.exp 2 * Real.sqrt (c * L) * Real.exp (-(c * L)) := by
    have hSL : (S_val / L) ^ q ≤ 1 := pow_le_one₀ (div_nonneg hS_nn hL.le) ((div_le_one hL).2 hS_le)
    calc (q.factorial : ℝ) * S_val ^ q / (9.5 * L) ^ (2 * q)
        ≤ (Real.exp 1 * Real.sqrt (q : ℝ) * ((q : ℝ) / Real.exp 1) ^ q) * S_val ^ q /
            (9.5 * L) ^ (2 * q) := by gcongr
      _ = Real.exp 1 * Real.sqrt (q : ℝ) * ((q : ℝ) / (90.25 * Real.exp 1 * L)) ^ q *
            (S_val / L) ^ q := by
          rw [h95, div_pow, div_pow, div_pow, mul_pow, mul_pow]
          have hLne : L ^ q ≠ 0 := pow_ne_zero q hL.ne'
          have hene : Real.exp 1 ^ q ≠ 0 := pow_ne_zero q (Real.exp_pos 1).ne'
          have h9ne : (90.25 : ℝ) ^ q ≠ 0 := pow_ne_zero q (by norm_num)
          field_simp [hLne, hene, h9ne]
          rw [mul_pow]; ring
      _ ≤ Real.exp 1 * Real.sqrt (c * L) * (Real.exp 1 * Real.exp (-(c * L))) * 1 := by
          have h1 : Real.exp 1 * Real.sqrt (q : ℝ) ≤ Real.exp 1 * Real.sqrt (c * L) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq_le) (Real.exp_pos 1).le
          have h2 := mul_le_mul h1 hpow_le (by positivity) (by positivity)
          exact mul_le_mul h2 hSL (by positivity) (by positivity)
      _ = Real.exp 2 * Real.sqrt (c * L) * Real.exp (-(c * L)) := by
          have he2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
            rw [← Real.exp_add]; norm_num
          calc Real.exp 1 * Real.sqrt (c * L) * (Real.exp 1 * Real.exp (-(c * L))) * 1
              = (Real.exp 1 * Real.exp 1) * Real.sqrt (c * L) * Real.exp (-(c * L)) := by ring
            _ = Real.exp 2 * Real.sqrt (c * L) * Real.exp (-(c * L)) := by rw [he2]
  calc (TauCeti.Probability.uniformMeasure T (2 * T)).real
          {t : ℝ | 9.5 * L < ‖complexPrimeSum A B ((σ : ℂ) + Complex.I * (t + a))‖}
      ≤ ((1 + 2 * Real.pi * B ^ q / T) * (q.factorial : ℝ) * S_val ^ q) /
          (9.5 * L) ^ (2 * q) := hmk
    _ = (1 + 2 * Real.pi * B ^ q / T) *
          ((q.factorial : ℝ) * S_val ^ q / (9.5 * L) ^ (2 * q)) := by ring
    _ ≤ 2 * (Real.exp 2 * Real.sqrt (c * L) * Real.exp (-(c * L))) :=
        mul_le_mul (by linarith) hmain (by positivity) (by norm_num)
    _ = 2 * Real.exp 2 * Real.sqrt (c * L) * Real.exp (-(c * L)) := by ring

private lemma eventually_sum_primes_inv_paramY_sub_log_le {K' : ℝ} (hK' : 0 < K') :
    ∀ᶠ T : ℝ in atTop,
      ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p ≤
        Real.log (Real.log T) - (3 / 4) * Real.log (Real.log (Real.log T)) := by
  obtain ⟨C, hC⟩ := (sum_primes_inv_paramY_asymptotic hK').bound
  have hlll : Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log T))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [hC, hlll.eventually_ge_atTop (4 * C)] with T hT hbig
  rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one] at hT
  linarith [(abs_le.1 hT).2]

private lemma eventually_sum_primes_inv_paramY_paramX_sub_log_le {K' : ℝ} (hK' : 0 < K') :
    ∀ᶠ T : ℝ in atTop,
      ∑ p ∈ ((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
          (fun p : ℕ ↦ paramY K' T < (p : ℝ)), (1 : ℝ) / p ≤
        Real.log (Real.log (Real.log T)) -
          (3 / 4) * Real.log (Real.log (Real.log (Real.log T))) := by
  have hll : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hllll : Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log (Real.log T)))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hll)
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_log_log_log_pos,
    hll.eventually_gt_atTop 1, eventually_two_le_paramY_le_paramX hK',
    hllll.eventually_ge_atTop (120 / Real.log 2)] with T hT1 hlll hll1 ⟨h2Y, hYX⟩ hbig
  have hT0 : 0 < T := zero_lt_one.trans hT1
  have hlogT : 0 < Real.log T := Real.log_pos hT1
  have hll0 : 0 < Real.log (Real.log T) := zero_lt_one.trans hll1
  have h0Y : 0 ≤ paramY K' T := by linarith
  have hsplit : (Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime =
      ((Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime) ∪
        (((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
          (fun p : ℕ ↦ paramY K' T < (p : ℝ))) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_union]
    constructor
    · rintro ⟨hpX, hp⟩
      by_cases hle : (p : ℝ) ≤ paramY K' T
      · exact Or.inl ⟨(Nat.le_floor_iff h0Y).2 hle, hp⟩
      · exact Or.inr ⟨⟨hpX, hp⟩, not_le.1 hle⟩
    · rintro (⟨hpY, hp⟩ | ⟨⟨hpX, hp⟩, _⟩)
      · exact ⟨hpY.trans (Nat.floor_mono hYX), hp⟩
      · exact ⟨hpX, hp⟩
  have hdisj : Disjoint ((Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime)
      (((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
        (fun p : ℕ ↦ paramY K' T < (p : ℝ))) :=
    Finset.disjoint_left.2 fun _ h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_Iic] at h1 h2
      linarith [(Nat.le_floor_iff h0Y).1 h1.1, h2.2]
  have hsub : ∑ p ∈ ((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
        (fun p : ℕ ↦ paramY K' T < (p : ℝ)), (1 : ℝ) / p =
      EulerProduct.mertensSecondSum (paramX K' T) -
        EulerProduct.mertensSecondSum (paramY K' T) := by
    have hun := Finset.sum_union hdisj (f := fun p : ℕ ↦ (1 : ℝ) / p)
    rw [← hsplit] at hun
    rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq,
      ← filter_Iic_prime_eq_primesLE, ← filter_Iic_prime_eq_primesLE]
    linarith
  have hmX := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
    (h2Y.trans hYX)
  have hmY := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le h2Y
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdivX : 15 / Real.log (paramX K' T) ≤ 15 / Real.log 2 :=
    div_le_div_of_nonneg_left (by norm_num) hlog2 (Real.log_le_log two_pos (h2Y.trans hYX))
  have hdivY : 15 / Real.log (paramY K' T) ≤ 15 / Real.log 2 :=
    div_le_div_of_nonneg_left (by norm_num) hlog2 (Real.log_le_log two_pos h2Y)
  have hll_diff : Real.log (Real.log (paramX K' T)) - Real.log (Real.log (paramY K' T)) =
      Real.log (Real.log (Real.log T)) - Real.log (Real.log (Real.log (Real.log T))) := by
    rw [log_paramX hT0, log_paramY hT0,
      Real.log_div hlogT.ne' (mul_pos hK' hlll).ne',
      Real.log_div hlogT.ne' (mul_pos hK' hll0).ne',
      Real.log_mul hK'.ne' hlll.ne', Real.log_mul hK'.ne' hll0.ne']
    ring
  have h30 : 15 / Real.log 2 + 15 / Real.log 2 = (1 / 4) * (120 / Real.log 2) := by ring
  rw [hsub]
  linarith [(abs_le.1 hmX).2, (abs_le.1 hmY).1]

private lemma eventually_paramY_pow_floor_div_le {K' c : ℝ} (hc0 : 0 < c) (hcK' : c < K') :
    ∀ᶠ T : ℝ in atTop, 2 * Real.pi * (paramY K' T) ^ ⌊c * Real.log (Real.log T)⌋₊ / T ≤ 1 := by
  have hK' : 0 < K' := hc0.trans hcK'
  have hll : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hneg : 0 < 1 - c / K' := sub_pos.2 ((div_lt_one hK').2 hcK')
  have hpow : Tendsto (fun T : ℝ ↦ 2 * Real.pi * T ^ (-(1 - c / K'))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hneg).const_mul (2 * Real.pi)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hll.eventually_gt_atTop 0,
    hpow.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with T hT1 hllpos hsmall
  have hT0 : 0 < T := zero_lt_one.trans hT1
  set q : ℕ := ⌊c * Real.log (Real.log T)⌋₊
  have hq_le : (q : ℝ) ≤ c * Real.log (Real.log T) := Nat.floor_le (by positivity)
  have hYpow : (paramY K' T) ^ q ≤ T ^ (c / K') := by
    rw [paramY_def, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    refine Real.rpow_le_rpow_of_exponent_le hT1.le ?_
    rw [one_div_mul_eq_div, div_le_div_iff₀ (mul_pos hK' hllpos) hK']
    nlinarith
  have hdiv : (paramY K' T) ^ q / T ≤ T ^ (-(1 - c / K')) := by
    calc (paramY K' T) ^ q / T ≤ T ^ (c / K') / T := div_le_div_of_nonneg_right hYpow hT0.le
      _ = T ^ (-(1 - c / K')) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hT0]; congr 1; ring
  calc 2 * Real.pi * (paramY K' T) ^ q / T = 2 * Real.pi * ((paramY K' T) ^ q / T) := by ring
    _ ≤ 2 * Real.pi * T ^ (-(1 - c / K')) := mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ ≤ 1 := hsmall.le

private lemma eventually_paramX_pow_floor_div_le {K' c : ℝ} (hc0 : 0 < c) (hcK' : c < K') :
    ∀ᶠ T : ℝ in atTop,
      2 * Real.pi * (paramX K' T) ^ ⌊c * Real.log (Real.log (Real.log T))⌋₊ / T ≤ 1 := by
  have hK' : 0 < K' := hc0.trans hcK'
  have hneg : 0 < 1 - c / K' := sub_pos.2 ((div_lt_one hK').2 hcK')
  have hpow : Tendsto (fun T : ℝ ↦ 2 * Real.pi * T ^ (-(1 - c / K'))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hneg).const_mul (2 * Real.pi)
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_log_log_log_pos,
    hpow.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with T hT1 hlll hsmall
  have hT0 : 0 < T := zero_lt_one.trans hT1
  set q : ℕ := ⌊c * Real.log (Real.log (Real.log T))⌋₊
  have hq_le : (q : ℝ) ≤ c * Real.log (Real.log (Real.log T)) := Nat.floor_le (by positivity)
  have hXpow : (paramX K' T) ^ q ≤ T ^ (c / K') := by
    rw [paramX_def, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    refine Real.rpow_le_rpow_of_exponent_le hT1.le ?_
    rw [one_div_mul_eq_div, div_le_div_iff₀ (mul_pos hK' hlll) hK']
    nlinarith
  have hdiv : (paramX K' T) ^ q / T ≤ T ^ (-(1 - c / K')) := by
    calc (paramX K' T) ^ q / T ≤ T ^ (c / K') / T := div_le_div_of_nonneg_right hXpow hT0.le
      _ = T ^ (-(1 - c / K')) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hT0]; congr 1; ring
  calc 2 * Real.pi * (paramX K' T) ^ q / T = 2 * Real.pi * ((paramX K' T) ^ q / T) := by ring
    _ ≤ 2 * Real.pi * T ^ (-(1 - c / K')) := mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ ≤ 1 := hsmall.le

/-- **Lemma 7, Part 1**: for `K > 0`, `K' > 1`, and any shift
function `h : ℝ → ℝ`, `P(|P₁(σ₀ + i(τ + h(T)))| > log log T) = O(1 / log T)`. -/
theorem large_values_primeSum1_isBigO {K K' : ℝ} (hK : 0 < K) (hK' : 1 < K') (h : ℝ → ℝ) :
    (fun T ↦ (TauCeti.Probability.uniformMeasure T (2 * T)).real
        {t : ℝ | Real.log (Real.log T) <
          |primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h T))|}) =O[atTop]
      (fun T ↦ 1 / Real.log T) := by
  have hK'0 : 0 < K' := by linarith
  have hll : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  refine IsBigO.of_bound (2 * Real.exp 2) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_sigmaZero_mem hK,
    eventually_two_le_paramY_le_paramX hK'0, hll.eventually_ge_atTop 3,
    eventually_sum_primes_inv_paramY_sub_log_le hK'0,
    eventually_paramY_pow_floor_div_le zero_lt_one hK'] with
    T hT1 ⟨hσ, _⟩ ⟨h2Y, _⟩ hll3 hS hYdiv
  have hT0 : 0 < T := zero_lt_one.trans hT1
  have hlogT : 0 < Real.log T := Real.log_pos hT1
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure T (2 * T)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (by positivity)]
  have hsub : {t : ℝ | Real.log (Real.log T) <
        |primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h T))|} ⊆
      {t : ℝ | Real.log (Real.log T) <
        ‖complexPrimeSum 0 (paramY K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + h T))‖} :=
    fun t ht ↦ lt_of_lt_of_le (by simpa [primeSum1_def] using ht) (Complex.abs_re_le_norm _)
  have hmono : (TauCeti.Probability.uniformMeasure T (2 * T)).real
        {t : ℝ | Real.log (Real.log T) <
          |primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h T))|} ≤
      (TauCeti.Probability.uniformMeasure T (2 * T)).real
        {t : ℝ | Real.log (Real.log T) <
          ‖complexPrimeSum 0 (paramY K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + h T))‖} :=
    measureReal_mono hsub
  have hbd := tail_bound_sub_three_quarters_log (A := 0) (B := paramY K' T) (σ := sigmaZero K T)
    (a := h T) hT0 (by linarith) hσ.le hll3 (by rwa [filter_Iic_prime_pos_eq])
    (by simpa [one_mul] using hYdiv)
  have hexp : Real.exp (-Real.log (Real.log T)) = 1 / Real.log T := by
    rw [Real.exp_neg, Real.exp_log hlogT, one_div]
  rw [hexp] at hbd
  exact hmono.trans hbd

/-- **Lemma 7, Part 2**: for `K > 0`, `K' > 1`, and any shift
function `h : ℝ → ℝ`, `P(|P₂(σ₀ + i(τ + h(T)))| > log log log T) = O(1 / log log T)`. -/
theorem large_values_primeSum2_isBigO {K K' : ℝ} (hK : 0 < K) (hK' : 1 < K') (h : ℝ → ℝ) :
    (fun T ↦ (TauCeti.Probability.uniformMeasure T (2 * T)).real
        {t : ℝ | Real.log (Real.log (Real.log T)) <
          |primeSum2 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h T))|}) =O[atTop]
      (fun T ↦ 1 / Real.log (Real.log T)) := by
  have hK'0 : 0 < K' := by linarith
  have hll : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlll : Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log T))) atTop atTop :=
    Real.tendsto_log_atTop.comp hll
  refine IsBigO.of_bound (2 * Real.exp 2) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_sigmaZero_mem hK,
    eventually_two_le_paramY_le_paramX hK'0, hll.eventually_gt_atTop 0, hlll.eventually_ge_atTop 3,
    eventually_sum_primes_inv_paramY_paramX_sub_log_le hK'0,
    eventually_paramX_pow_floor_div_le zero_lt_one hK'] with
    T hT1 ⟨hσ, _⟩ ⟨h2Y, hYX⟩ hllpos hlll3 hS hXdiv
  have hT0 : 0 < T := zero_lt_one.trans hT1
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure T (2 * T)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (by positivity)]
  have hsub : {t : ℝ | Real.log (Real.log (Real.log T)) <
        |primeSum2 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h T))|} ⊆
      {t : ℝ | Real.log (Real.log (Real.log T)) <
        ‖complexPrimeSum (paramY K' T) (paramX K' T)
          ((sigmaZero K T : ℂ) + Complex.I * (t + h T))‖} :=
    fun t ht ↦ lt_of_lt_of_le (by simpa [primeSum2_def] using ht) (Complex.abs_re_le_norm _)
  have hmono : (TauCeti.Probability.uniformMeasure T (2 * T)).real
        {t : ℝ | Real.log (Real.log (Real.log T)) <
          |primeSum2 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h T))|} ≤
      (TauCeti.Probability.uniformMeasure T (2 * T)).real
        {t : ℝ | Real.log (Real.log (Real.log T)) <
          ‖complexPrimeSum (paramY K' T) (paramX K' T)
            ((sigmaZero K T : ℂ) + Complex.I * (t + h T))‖} :=
    measureReal_mono hsub
  have hbd := tail_bound_sub_three_quarters_log (A := paramY K' T) (B := paramX K' T)
    (σ := sigmaZero K T) (a := h T) hT0 (by linarith) hσ.le hlll3 hS
    (by simpa [one_mul] using hXdiv)
  have hexp : Real.exp (-Real.log (Real.log (Real.log T))) = 1 / Real.log (Real.log T) := by
    rw [Real.exp_neg, Real.exp_log hllpos, one_div]
  rw [hexp] at hbd
  exact hmono.trans hbd

private lemma eventually_complexPrimeSum1_tail_le {K K' : ℝ} (hK : 0 < K) (hK' : 1 < K') :
    ∀ᶠ T : ℝ in atTop, ∀ a : ℝ,
      (TauCeti.Probability.uniformMeasure T (2 * T)).real
          {t : ℝ | 9.5 * Real.log (Real.log T) <
            ‖complexPrimeSum 0 (paramY K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a))‖} ≤
        2 * Real.exp 2 * (Real.log (Real.log T)) ^ (-80 : ℝ) := by
  have hK'0 : 0 < K' := by linarith
  have hll : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hdecay : Tendsto (fun u : ℝ ↦ u ^ 81 * Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 81
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_sigmaZero_mem hK,
    eventually_two_le_paramY_le_paramX hK'0, hll.eventually_ge_atTop 1,
    eventually_sum_primes_inv_paramY_le hK'0,
    eventually_paramY_pow_floor_div_le zero_lt_one hK',
    (hdecay.comp hll).eventually (gt_mem_nhds zero_lt_one)] with
    T hT1 ⟨hσ, _⟩ ⟨h2Y, _⟩ hll1 hrec hYdiv hsmall a
  have hT0 : 0 < T := zero_lt_one.trans hT1
  have hll_pos : 0 < Real.log (Real.log T) := lt_of_lt_of_le zero_lt_one hll1
  have hbd := tail_bound_nine_half (A := 0) (B := paramY K' T) (σ := sigmaZero K T) (a := a)
    (c := 1) hT0 (by linarith) hσ.le hll_pos zero_lt_one (by norm_num) (by linarith)
    (by rwa [filter_Iic_prime_pos_eq]) hYdiv
  simp only [one_mul] at hbd
  have hsqrt_le : Real.sqrt (Real.log (Real.log T)) ≤ Real.log (Real.log T) := by
    rw [Real.sqrt_le_iff]
    exact ⟨hll_pos.le, by nlinarith⟩
  have hexp_le : Real.sqrt (Real.log (Real.log T)) * Real.exp (-Real.log (Real.log T)) ≤
      (Real.log (Real.log T)) ^ (-80 : ℝ) := by
    have hpow80 : (Real.log (Real.log T)) ^ (-80 : ℝ) = 1 / (Real.log (Real.log T)) ^ 80 := by
      rw [show (-80 : ℝ) = -((80 : ℕ) : ℝ) by norm_num, Real.rpow_neg hll_pos.le,
        Real.rpow_natCast, one_div]
    rw [hpow80, le_div_iff₀' (pow_pos hll_pos 80)]
    calc (Real.log (Real.log T)) ^ 80 *
          (Real.sqrt (Real.log (Real.log T)) * Real.exp (-Real.log (Real.log T)))
        ≤ (Real.log (Real.log T)) ^ 80 *
            (Real.log (Real.log T) * Real.exp (-Real.log (Real.log T))) := by gcongr
      _ = (Real.log (Real.log T)) ^ 81 * Real.exp (-Real.log (Real.log T)) := by
            rw [pow_succ]; ring
      _ ≤ 1 := hsmall.le
  calc (TauCeti.Probability.uniformMeasure T (2 * T)).real
          {t : ℝ | 9.5 * Real.log (Real.log T) <
            ‖complexPrimeSum 0 (paramY K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a))‖}
      ≤ 2 * Real.exp 2 * Real.sqrt (Real.log (Real.log T)) *
          Real.exp (-Real.log (Real.log T)) := hbd
    _ = 2 * Real.exp 2 * (Real.sqrt (Real.log (Real.log T)) *
          Real.exp (-Real.log (Real.log T))) := by ring
    _ ≤ 2 * Real.exp 2 * (Real.log (Real.log T)) ^ (-80 : ℝ) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)

private lemma eventually_complexPrimeSum2_tail_le {K K' : ℝ} (hK : 0 < K) (hK' : 85 < K') :
    ∀ᶠ T : ℝ in atTop, ∀ a : ℝ,
      (TauCeti.Probability.uniformMeasure T (2 * T)).real
          {t : ℝ | 9.5 * Real.log (Real.log (Real.log T)) <
            ‖complexPrimeSum (paramY K' T) (paramX K' T)
              ((sigmaZero K T : ℂ) + Complex.I * (t + a))‖} ≤
        2 * Real.exp 2 * (Real.log (Real.log T)) ^ (-80 : ℝ) := by
  have hK'0 : 0 < K' := by linarith
  have hll : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlll : Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log T))) atTop atTop :=
    Real.tendsto_log_atTop.comp hll
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_sigmaZero_mem hK,
    eventually_two_le_paramY_le_paramX hK'0, hll.eventually_gt_atTop 0, hlll.eventually_ge_atTop 4,
    eventually_sum_primes_inv_paramY_paramX_le hK'0,
    eventually_paramX_pow_floor_div_le (by norm_num : (0 : ℝ) < 85) hK'] with
    T hT1 ⟨hσ, _⟩ ⟨h2Y, hYX⟩ hllpos hlll4 hrec hXdiv a
  have hT0 : 0 < T := zero_lt_one.trans hT1
  have hlll_pos : 0 < Real.log (Real.log (Real.log T)) := by linarith
  have hbd := tail_bound_nine_half (A := paramY K' T) (B := paramX K' T) (σ := sigmaZero K T)
    (a := a) (c := 85) hT0 (by linarith) hσ.le hlll_pos (by norm_num) (by norm_num)
    (by linarith) hrec hXdiv
  set L : ℝ := Real.log (Real.log (Real.log T))
  have hsqrt_le : Real.sqrt (85 * L) ≤ Real.exp (5 * L) := by
    have h1 : Real.sqrt (85 * L) ≤ 5 * L := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    exact h1.trans (by linarith [Real.add_one_le_exp (5 * L)])
  have hexp_eq : Real.exp (5 * L) * Real.exp (-(85 * L)) =
      (Real.log (Real.log T)) ^ (-80 : ℝ) := by
    rw [← Real.exp_add, Real.rpow_def_of_pos hllpos]
    congr 1; ring
  calc (TauCeti.Probability.uniformMeasure T (2 * T)).real
          {t : ℝ | 9.5 * L <
            ‖complexPrimeSum (paramY K' T) (paramX K' T)
              ((sigmaZero K T : ℂ) + Complex.I * (t + a))‖}
      ≤ 2 * Real.exp 2 * Real.sqrt (85 * L) * Real.exp (-(85 * L)) := hbd
    _ ≤ 2 * Real.exp 2 * (Real.exp (5 * L) * Real.exp (-(85 * L))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos _).le) (by positivity)
    _ = 2 * Real.exp 2 * (Real.log (Real.log T)) ^ (-80 : ℝ) := by rw [hexp_eq]

/-- Complex `9.5`-threshold tail bound for the first-stage prime sum: for `K > 0`, `K' > 1`, and
any `h : ℝ → ℝ`, `P(‖∑_{p ≤ Y} p^{-(σ₀ + i(τ + h(T)))}‖ > 9.5 log log T) = O((log log T)^{-80})`.
-/
theorem large_values_complexPrimeSum1_isBigO {K K' : ℝ} (hK : 0 < K) (hK' : 1 < K') (h : ℝ → ℝ) :
    (fun T ↦ (TauCeti.Probability.uniformMeasure T (2 * T)).real
        {t : ℝ | 9.5 * Real.log (Real.log T) <
          ‖complexPrimeSum 0 (paramY K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + h T))‖})
      =O[atTop] (fun T ↦ (Real.log (Real.log T)) ^ (-80 : ℝ)) := by
  have hll : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  refine IsBigO.of_bound (2 * Real.exp 2) ?_
  filter_upwards [hll.eventually_gt_atTop 0, eventually_complexPrimeSum1_tail_le hK hK'] with
    T hllpos htail
  rw [Real.norm_of_nonneg measureReal_nonneg,
    Real.norm_of_nonneg (Real.rpow_nonneg hllpos.le _)]
  exact htail (h T)

/-- Complex `9.5`-threshold tail bound for the second-stage prime sum: for `K > 0`, `K' > 85`, and
any `h : ℝ → ℝ`,
`P(‖∑_{Y < p ≤ X} p^{-(σ₀ + i(τ + h(T)))}‖ > 9.5 log log log T) = O((log log T)^{-80})`. -/
theorem large_values_complexPrimeSum2_isBigO {K K' : ℝ} (hK : 0 < K) (hK' : 85 < K') (h : ℝ → ℝ) :
    (fun T ↦ (TauCeti.Probability.uniformMeasure T (2 * T)).real
        {t : ℝ | 9.5 * Real.log (Real.log (Real.log T)) <
          ‖complexPrimeSum (paramY K' T) (paramX K' T)
            ((sigmaZero K T : ℂ) + Complex.I * (t + h T))‖}) =O[atTop]
      (fun T ↦ (Real.log (Real.log T)) ^ (-80 : ℝ)) := by
  have hll : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  refine IsBigO.of_bound (2 * Real.exp 2) ?_
  filter_upwards [hll.eventually_gt_atTop 0, eventually_complexPrimeSum2_tail_le hK hK'] with
    T hllpos htail
  rw [Real.norm_of_nonneg measureReal_nonneg,
    Real.norm_of_nonneg (Real.rpow_nonneg hllpos.le _)]
  exact htail (h T)

/-! ### Part 4: Proposition 3 -/

/-- **Proposition 3**: for `800 < K'`, `85 * K' ≤ K`,
and arbitrary shift functions `h, h' : ℝ → ℝ`, the Dudley distance between the mollifier vector
`vecX` and the prime-power sum vector `vecY` is `O((log log T)^{-80})` as `T → ∞`. -/
theorem dudleyDistRV_vecX_vecY_isBigO {K K' : ℝ} (hK' : 800 < K') (hK : 85 * K' ≤ K)
    (h h' : ℝ → ℝ) :
    (fun T ↦ dudleyDistRV (TauCeti.Probability.uniformMeasure T (2 * T))
        (vecX K K' T (h T) (h' T)) (vecY K K' T (h T) (h' T))) =O[atTop]
      (fun T ↦ (Real.log (Real.log T)) ^ (-80 : ℝ)) := by
  have hK'0 : 0 < K' := by linarith
  have hK0 : 0 < K := by linarith
  obtain ⟨C, hC, happrox⟩ := eventually_mollifier_approx_sigmaZero hK'0 hK
  have hll : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  refine IsBigO.of_bound (2 * C + 16 * Real.exp 2) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hll.eventually_ge_atTop 2, happrox,
    eventually_complexPrimeSum1_tail_le hK0 (by linarith : 1 < K'),
    eventually_complexPrimeSum2_tail_le hK0 (by linarith : 85 < K')] with
    T hT hll2 hpt htail1 htail2
  have hll_pos : 0 < Real.log (Real.log T) := by linarith
  set μ := TauCeti.Probability.uniformMeasure T (2 * T)
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  rw [Real.norm_of_nonneg (dudleyDistRV_nonneg _ _ _),
    Real.norm_of_nonneg (Real.rpow_nonneg hll_pos.le _)]
  have hs_ge1 : 1 ≤ stdDev T := by
    rw [stdDev_def, Real.le_sqrt zero_le_one (by positivity)]; linarith
  have hs_pos : 0 < stdDev T := lt_of_lt_of_le zero_lt_one hs_ge1
  let goodSet : ℝ → Set ℝ := fun a ↦
    {t : ℝ | ‖complexPrimeSum 0 (paramY K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a))‖ ≤
        9.5 * Real.log (Real.log T)} ∩
    {t : ℝ | ‖complexPrimeSum (paramY K' T) (paramX K' T)
        ((sigmaZero K T : ℂ) + Complex.I * (t + a))‖ ≤ 9.5 * Real.log (Real.log (Real.log T))}
  have hgood_meas : ∀ a : ℝ, MeasurableSet (goodSet a) := fun a ↦
    (isClosed_le (continuous_complexPrimeSum_line 0 (paramY K' T) (sigmaZero K T) a).norm
      continuous_const).measurableSet.inter
    (isClosed_le (continuous_complexPrimeSum_line (paramY K' T) (paramX K' T)
      (sigmaZero K T) a).norm continuous_const).measurableSet
  have hcompl_le : ∀ a : ℝ,
      (μ (goodSet a)ᶜ).toReal ≤ 4 * Real.exp 2 * (Real.log (Real.log T)) ^ (-80 : ℝ) := by
    intro a
    set E₁ : Set ℝ := {t : ℝ | ‖complexPrimeSum 0 (paramY K' T)
        ((sigmaZero K T : ℂ) + Complex.I * (t + a))‖ ≤ 9.5 * Real.log (Real.log T)}
    set E₂ : Set ℝ := {t : ℝ | ‖complexPrimeSum (paramY K' T) (paramX K' T)
        ((sigmaZero K T : ℂ) + Complex.I * (t + a))‖ ≤ 9.5 * Real.log (Real.log (Real.log T))}
    have hE₁c : E₁ᶜ = {t : ℝ | 9.5 * Real.log (Real.log T) <
        ‖complexPrimeSum 0 (paramY K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a))‖} := by
      ext t; simp [E₁, not_le]
    have hE₂c : E₂ᶜ = {t : ℝ | 9.5 * Real.log (Real.log (Real.log T)) <
        ‖complexPrimeSum (paramY K' T) (paramX K' T)
          ((sigmaZero K T : ℂ) + Complex.I * (t + a))‖} := by
      ext t; simp [E₂, not_le]
    have hunion : (μ (goodSet a)ᶜ).toReal ≤ μ.real E₁ᶜ + μ.real E₂ᶜ := by
      change (μ (E₁ ∩ E₂)ᶜ).toReal ≤ (μ E₁ᶜ).toReal + (μ E₂ᶜ).toReal
      rw [Set.compl_inter]
      have hto := ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨measure_ne_top μ E₁ᶜ, measure_ne_top μ E₂ᶜ⟩)
        (measure_union_le E₁ᶜ E₂ᶜ)
      rwa [ENNReal.toReal_add (measure_ne_top μ E₁ᶜ) (measure_ne_top μ E₂ᶜ)] at hto
    rw [hE₁c, hE₂c] at hunion
    linarith [htail1 a, htail2 a]
  have hpt_coord : ∀ (a : ℝ) (t : ℝ), t ∈ goodSet a →
      |Real.log ‖(mollifier K' T ((sigmaZero K T : ℂ) + Complex.I * (t + a)))⁻¹‖ / stdDev T -
        (primePowerSum (paramX K' T) ((sigmaZero K T : ℂ) + Complex.I * (t + a))).re / stdDev T| ≤
        C * (Real.log (Real.log T)) ^ (-80 : ℝ) := by
    intro a t ⟨ht1, ht2⟩
    have hre : ((sigmaZero K T : ℂ) + Complex.I * ((t : ℂ) + (a : ℂ))).re = sigmaZero K T := by
      simp
    have hbd := (hpt _ hre ht1 ht2).2
    rw [← sub_div, abs_div, abs_of_pos hs_pos]
    exact (div_le_self (abs_nonneg _) hs_ge1).trans hbd
  have hcoord : ∀ (i : Fin 2) (a : ℝ),
      (∀ t ∈ goodSet a, |vecX K K' T (h T) (h' T) t i - vecY K K' T (h T) (h' T) t i| ≤
        C * (Real.log (Real.log T)) ^ (-80 : ℝ)) →
      IntegrableOn (fun t : ℝ ↦ |vecX K K' T (h T) (h' T) t i - vecY K K' T (h T) (h' T) t i|)
          (goodSet a) μ ∧
        ∫ t in goodSet a, |vecX K K' T (h T) (h' T) t i - vecY K K' T (h T) (h' T) t i| ∂μ ≤
          C * (Real.log (Real.log T)) ^ (-80 : ℝ) := by
    intro i a hbd_i
    have hmeas_i : Measurable fun t : ℝ ↦
        |vecX K K' T (h T) (h' T) t i - vecY K K' T (h T) (h' T) t i| :=
      continuous_abs.measurable.comp
        (((EuclideanSpace.proj i).continuous.measurable.comp
            (measurable_vecX K K' T (h T) (h' T))).sub
          ((EuclideanSpace.proj i).continuous.measurable.comp
            (measurable_vecY K K' T (h T) (h' T))))
    have hint_i : IntegrableOn (fun t : ℝ ↦
        |vecX K K' T (h T) (h' T) t i - vecY K K' T (h T) (h' T) t i|) (goodSet a) μ := by
      refine Integrable.of_bound hmeas_i.aestronglyMeasurable
        (C * (Real.log (Real.log T)) ^ (-80 : ℝ)) ?_
      filter_upwards [ae_restrict_mem (hgood_meas a)] with t ht
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hbd_i t ht
    refine ⟨hint_i, ?_⟩
    calc ∫ t in goodSet a, |vecX K K' T (h T) (h' T) t i - vecY K K' T (h T) (h' T) t i| ∂μ
        ≤ ∫ _ in goodSet a, C * (Real.log (Real.log T)) ^ (-80 : ℝ) ∂μ :=
          setIntegral_mono_on hint_i (integrable_const _).integrableOn (hgood_meas a) hbd_i
      _ = μ.real (goodSet a) * (C * (Real.log (Real.log T)) ^ (-80 : ℝ)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (C * (Real.log (Real.log T)) ^ (-80 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            ((ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one)
            (by positivity)
      _ = C * (Real.log (Real.log T)) ^ (-80 : ℝ) := one_mul _
  obtain ⟨hint0, hI0⟩ := hcoord 0 (h T) fun t ht ↦ by
    rw [vecX_def, vecY_def, euclideanPair_apply_zero, euclideanPair_apply_zero]
    exact hpt_coord (h T) t ht
  obtain ⟨hint1, hI1⟩ := hcoord 1 (h' T) fun t ht ↦ by
    rw [vecX_def, vecY_def, euclideanPair_apply_one, euclideanPair_apply_one]
    exact hpt_coord (h' T) t ht
  have hsplit := dudleyDistRV_fin2_le_split_event μ
    (measurable_vecX K K' T (h T) (h' T)).aemeasurable
    (measurable_vecY K K' T (h T) (h' T)).aemeasurable
    (hgood_meas (h T)) (hgood_meas (h' T)) hint0 hint1
  have hc0 := hcompl_le (h T)
  have hc1 := hcompl_le (h' T)
  linarith

/-! ### Part 5: Proposition 5 -/

private lemma eventually_abs_inv_stdDev_sub_inv_tildeStdDev_le {K' : ℝ} (hK' : 0 < K') :
    ∀ᶠ T : ℝ in atTop,
      |1 / stdDev T - 1 / tildeStdDev K' T| ≤
        4 * Real.sqrt 2 *
          (Real.log (Real.log (Real.log T)) / (Real.log (Real.log T)) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀⟩ := (sum_primes_inv_paramY_asymptotic hK').bound
  have hll : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlll : Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log T))) atTop atTop :=
    Real.tendsto_log_atTop.comp hll
  have hratio : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  filter_upwards [hC₀, hll.eventually_gt_atTop 0, hlll.eventually_ge_atTop (max C₀ 1),
    (hratio.comp hll).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    eventually_stdDev_pos, eventually_tildeStdDev_pos hK'] with
    T hT hllpos hlll_big hrat hs_pos hst_pos
  rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one] at hT
  have hC₀_le : C₀ ≤ Real.log (Real.log (Real.log T)) := (le_max_left C₀ 1).trans hlll_big
  have hlll_pos : 0 < Real.log (Real.log (Real.log T)) :=
    lt_of_lt_of_le zero_lt_one ((le_max_right C₀ 1).trans hlll_big)
  have hsum_nn : 0 ≤ ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hs_sq : (stdDev T) ^ 2 = (1 / 2) * Real.log (Real.log T) := by
    rw [stdDev_def, Real.sq_sqrt (by positivity)]
  have hst_sq : (tildeStdDev K' T) ^ 2 =
      (1 / 2) * ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
    rw [tildeStdDev_def, Real.sq_sqrt (by positivity)]
  have hdiff_sq : |(tildeStdDev K' T) ^ 2 - (stdDev T) ^ 2| ≤
      Real.log (Real.log (Real.log T)) := by
    rw [hst_sq, hs_sq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have habs : |(∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
        Real.log (Real.log T)| ≤ Real.log (Real.log (Real.log T)) + C₀ := by
      have htri := abs_sub_le
        (∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p)
        (Real.log (Real.log T) - Real.log (Real.log (Real.log T)))
        (Real.log (Real.log T))
      have hsub2 : |(Real.log (Real.log T) - Real.log (Real.log (Real.log T))) -
          Real.log (Real.log T)| = Real.log (Real.log (Real.log T)) := by
        rw [show Real.log (Real.log T) - Real.log (Real.log (Real.log T)) -
            Real.log (Real.log T) = -Real.log (Real.log (Real.log T)) by ring,
          abs_neg, abs_of_pos hlll_pos]
      linarith
    linarith
  have hlll_le_quarter : Real.log (Real.log (Real.log T)) ≤ (1 / 4) * Real.log (Real.log T) := by
    have h1 : Real.log (Real.log (Real.log T)) / Real.log (Real.log T) ≤ 1 / 4 := hrat.le
    rwa [div_le_iff₀ hllpos] at h1
  have hst_ge : (1 / 2) * stdDev T ≤ tildeStdDev K' T := by
    have hsq_le : ((1 / 2) * stdDev T) ^ 2 ≤ (tildeStdDev K' T) ^ 2 := by
      rw [mul_pow, hs_sq]
      linarith [(abs_le.1 hdiff_sq).1]
    nlinarith [sq_nonneg (tildeStdDev K' T - (1 / 2) * stdDev T)]
  have hden_ge : (1 / 2) * (stdDev T) ^ 3 ≤
      stdDev T * tildeStdDev K' T * (stdDev T + tildeStdDev K' T) := by
    have hsum_ge : stdDev T ≤ stdDev T + tildeStdDev K' T := by linarith
    have h1 : (1 / 2) * (stdDev T) ^ 2 ≤ stdDev T * tildeStdDev K' T := by nlinarith
    nlinarith
  have halg : |1 / stdDev T - 1 / tildeStdDev K' T| =
      |(tildeStdDev K' T) ^ 2 - (stdDev T) ^ 2| /
        (stdDev T * tildeStdDev K' T * (stdDev T + tildeStdDev K' T)) := by
    have hpos : 0 < stdDev T * tildeStdDev K' T * (stdDev T + tildeStdDev K' T) := by positivity
    rw [← abs_of_pos hpos, ← abs_div]
    congr 1
    field_simp [hs_pos.ne', hst_pos.ne', (add_pos hs_pos hst_pos).ne']
    ring
  have hs3 : (stdDev T) ^ 3 = (Real.log (Real.log T)) ^ (3 / 2 : ℝ) / (2 * Real.sqrt 2) := by
    have hpow : (Real.log (Real.log T)) ^ (3 / 2 : ℝ) =
        Real.log (Real.log T) * Real.sqrt (Real.log (Real.log T)) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hllpos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hstd_eq : stdDev T = Real.sqrt (Real.log (Real.log T)) / Real.sqrt 2 := by
      rw [stdDev_def, one_div_mul_eq_div, Real.sqrt_div hllpos.le]
    rw [pow_succ, hs_sq, hstd_eq, hpow]
    field_simp [(Real.sqrt_pos.2 two_pos).ne']
  rw [halg]
  calc |(tildeStdDev K' T) ^ 2 - (stdDev T) ^ 2| /
          (stdDev T * tildeStdDev K' T * (stdDev T + tildeStdDev K' T))
      ≤ Real.log (Real.log (Real.log T)) / ((1 / 2) * (stdDev T) ^ 3) :=
        div_le_div₀ hlll_pos.le hdiff_sq (by positivity) hden_ge
    _ = 4 * Real.sqrt 2 *
          (Real.log (Real.log (Real.log T)) / (Real.log (Real.log T)) ^ (3 / 2 : ℝ)) := by
        rw [hs3]
        have hne1 : (Real.log (Real.log T)) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hllpos _).ne'
        have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
        field_simp [hne1, hne2]
        ring

/-- **Proposition 5**: for `K > 0`, `K' > 0`, and arbitrary
shift functions `h, h' : ℝ → ℝ`, the Dudley distance between `vecP` and `vecP1` is
`O(√(log log log T) / √(log log T))` as `T → ∞`. -/
theorem dudleyDistRV_vecP_vecP1_isBigO {K K' : ℝ} (hK : 0 < K) (hK' : 0 < K') (h h' : ℝ → ℝ) :
    (fun T ↦ dudleyDistRV (TauCeti.Probability.uniformMeasure T (2 * T))
        (vecP K K' T (h T) (h' T)) (vecP1 K K' T (h T) (h' T))) =O[atTop]
      (fun T ↦ Real.sqrt (Real.log (Real.log (Real.log T))) /
        Real.sqrt (Real.log (Real.log T))) := by
  have hll : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  refine IsBigO.of_bound (Real.sqrt 8 + 8 * Real.sqrt 2) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hll.eventually_gt_atTop 0,
    eventually_log_log_log_pos, eventually_two_le_paramY_le_paramX hK',
    eventually_stdDev_pos, eventually_tildeStdDev_pos hK',
    eventually_integral_uniformMeasure_primeSum2_sq_le hK hK',
    eventually_integral_uniformMeasure_primeSum1_sq_le hK hK',
    eventually_abs_inv_stdDev_sub_inv_tildeStdDev_le hK'] with
    T hT hllpos hlllpos ⟨h2Y, hYX⟩ hs_pos hst_pos hP2_sq hP1_sq hinv_diff
  set μ := TauCeti.Probability.uniformMeasure T (2 * T)
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  rw [Real.norm_of_nonneg (dudleyDistRV_nonneg _ _ _), Real.norm_of_nonneg (by positivity)]
  let vecMid : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    euclideanPair
      (primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h T)) / stdDev T)
      (primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h' T)) / stdDev T)
  have hcont_P1 : ∀ a : ℝ, Continuous fun t : ℝ ↦
      primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + a)) := fun a ↦ by
    simp_rw [primeSum1_def]
    exact Complex.continuous_re.comp (continuous_complexPrimeSum_line 0 (paramY K' T)
      (sigmaZero K T) a)
  have hcont_P2 : ∀ a : ℝ, Continuous fun t : ℝ ↦
      primeSum2 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + a)) := fun a ↦ by
    simp_rw [primeSum2_def]
    exact Complex.continuous_re.comp (continuous_complexPrimeSum_line (paramY K' T) (paramX K' T)
      (sigmaZero K T) a)
  have hmeas_mid : Measurable vecMid :=
    measurable_euclideanPair ((hcont_P1 (h T)).measurable.div_const _)
      ((hcont_P1 (h' T)).measurable.div_const _)
  have hint_cont : ∀ f : ℝ → ℝ, Continuous f → Integrable f μ := fun f hf ↦
    TauCeti.Probability.integrable_uniformMeasure
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : T ≤ 2 * T)).1
        (hf.intervalIntegrable T (2 * T)))
  have h0Y : 0 ≤ paramY K' T := by linarith
  have hleg1 : dudleyDistRV μ (vecP K K' T (h T) (h' T)) vecMid ≤
      Real.sqrt 8 * (Real.sqrt (Real.log (Real.log (Real.log T))) /
        Real.sqrt (Real.log (Real.log T))) := by
    have hdiff_eq : (fun t : ℝ ↦
        (vecP K K' T (h T) (h' T) t 0 - vecMid t 0) ^ 2 +
          (vecP K K' T (h T) (h' T) t 1 - vecMid t 1) ^ 2) =
        fun t : ℝ ↦ ((stdDev T) ^ 2)⁻¹ *
          ((primeSum2 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h T))) ^ 2 +
            (primeSum2 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h' T))) ^ 2) := by
      funext t
      simp only [vecP_def, vecMid, euclideanPair_apply_zero, euclideanPair_apply_one]
      rw [primeSum_eq_add h0Y hYX, primeSum_eq_add h0Y hYX]
      ring
    have hint_P2_0 : Integrable (fun t : ℝ ↦
        (primeSum2 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h T))) ^ 2) μ :=
      hint_cont _ ((hcont_P2 (h T)).pow 2)
    have hint_P2_1 : Integrable (fun t : ℝ ↦
        (primeSum2 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h' T))) ^ 2) μ :=
      hint_cont _ ((hcont_P2 (h' T)).pow 2)
    have hsq_int : Integrable (fun t : ℝ ↦
        (vecP K K' T (h T) (h' T) t 0 - vecMid t 0) ^ 2 +
          (vecP K K' T (h T) (h' T) t 1 - vecMid t 1) ^ 2) μ := by
      rw [hdiff_eq]; exact (hint_P2_0.add hint_P2_1).const_mul _
    have hL2 := dudleyDistRV_fin2_le_L2 μ
      (measurable_vecP K K' T (h T) (h' T)).aemeasurable hmeas_mid.aemeasurable hsq_int
    rw [hdiff_eq, integral_const_mul, integral_add hint_P2_0 hint_P2_1] at hL2
    have hstd_sq : (stdDev T) ^ 2 = (1 / 2) * Real.log (Real.log T) := by
      rw [stdDev_def, Real.sq_sqrt (by positivity)]
    have hinner : ((stdDev T) ^ 2)⁻¹ *
        ((∫ t, (primeSum2 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h T))) ^ 2 ∂μ) +
          ∫ t, (primeSum2 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h' T))) ^ 2 ∂μ) ≤
        8 * (Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) := by
      have hsum_le : (∫ t, (primeSum2 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h T))) ^ 2 ∂μ) +
          ∫ t, (primeSum2 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h' T))) ^ 2 ∂μ ≤
          4 * Real.log (Real.log (Real.log T)) := by linarith [hP2_sq (h T), hP2_sq (h' T)]
      calc ((stdDev T) ^ 2)⁻¹ * _ ≤ ((stdDev T) ^ 2)⁻¹ * (4 * Real.log (Real.log (Real.log T))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 8 * (Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) := by
            rw [hstd_sq]; field_simp [hllpos.ne']; ring
    calc dudleyDistRV μ (vecP K K' T (h T) (h' T)) vecMid
        ≤ Real.sqrt (8 * (Real.log (Real.log (Real.log T)) / Real.log (Real.log T))) :=
          hL2.trans (Real.sqrt_le_sqrt hinner)
      _ = Real.sqrt 8 * (Real.sqrt (Real.log (Real.log (Real.log T))) /
            Real.sqrt (Real.log (Real.log T))) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_div hlllpos.le]
  have hleg2 : dudleyDistRV μ vecMid (vecP1 K K' T (h T) (h' T)) ≤
      8 * Real.sqrt 2 * (Real.sqrt (Real.log (Real.log (Real.log T))) /
        Real.sqrt (Real.log (Real.log T))) := by
    have hdiff_eq : (fun t : ℝ ↦
        (vecMid t 0 - vecP1 K K' T (h T) (h' T) t 0) ^ 2 +
          (vecMid t 1 - vecP1 K K' T (h T) (h' T) t 1) ^ 2) =
        fun t : ℝ ↦ (1 / stdDev T - 1 / tildeStdDev K' T) ^ 2 *
          ((primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h T))) ^ 2 +
            (primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h' T))) ^ 2) := by
      funext t
      simp only [vecMid, vecP1_def, euclideanPair_apply_zero, euclideanPair_apply_one]
      ring
    have hint_P1_0 : Integrable (fun t : ℝ ↦
        (primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h T))) ^ 2) μ :=
      hint_cont _ ((hcont_P1 (h T)).pow 2)
    have hint_P1_1 : Integrable (fun t : ℝ ↦
        (primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h' T))) ^ 2) μ :=
      hint_cont _ ((hcont_P1 (h' T)).pow 2)
    have hsq_int : Integrable (fun t : ℝ ↦
        (vecMid t 0 - vecP1 K K' T (h T) (h' T) t 0) ^ 2 +
          (vecMid t 1 - vecP1 K K' T (h T) (h' T) t 1) ^ 2) μ := by
      rw [hdiff_eq]; exact (hint_P1_0.add hint_P1_1).const_mul _
    have hL2 := dudleyDistRV_fin2_le_L2 μ hmeas_mid.aemeasurable
      (measurable_vecP1 K K' T (h T) (h' T)).aemeasurable hsq_int
    rw [hdiff_eq, integral_const_mul, integral_add hint_P1_0 hint_P1_1,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] at hL2
    have hP1_sum : Real.sqrt ((∫ t, (primeSum1 K' T ((sigmaZero K T : ℂ) +
            Complex.I * (t + h T))) ^ 2 ∂μ) +
          ∫ t, (primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h' T))) ^ 2 ∂μ) ≤
        2 * Real.sqrt (Real.log (Real.log T)) := by
      have hsum_le : (∫ t, (primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h T))) ^ 2 ∂μ) +
          ∫ t, (primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h' T))) ^ 2 ∂μ ≤
          4 * Real.log (Real.log T) := by linarith [hP1_sq (h T), hP1_sq (h' T)]
      calc Real.sqrt _ ≤ Real.sqrt (4 * Real.log (Real.log T)) := Real.sqrt_le_sqrt hsum_le
        _ = 2 * Real.sqrt (Real.log (Real.log T)) := by
            have hsq4 : Real.sqrt 4 = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
            rw [Real.sqrt_mul (by norm_num), hsq4]
    have hprod_eq : (4 * Real.sqrt 2 *
          (Real.log (Real.log (Real.log T)) / (Real.log (Real.log T)) ^ (3 / 2 : ℝ))) *
          (2 * Real.sqrt (Real.log (Real.log T))) =
        8 * Real.sqrt 2 * (Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) := by
      have hpow : (Real.log (Real.log T)) ^ (3 / 2 : ℝ) =
          Real.log (Real.log T) * Real.sqrt (Real.log (Real.log T)) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hllpos, Real.rpow_one,
          Real.sqrt_eq_rpow]
      rw [hpow]
      field_simp [hllpos.ne', (Real.sqrt_pos.2 hllpos).ne']
      ring
    have hrat_le : Real.log (Real.log (Real.log T)) / Real.log (Real.log T) ≤
        Real.sqrt (Real.log (Real.log (Real.log T))) / Real.sqrt (Real.log (Real.log T)) := by
      have hle1 : Real.log (Real.log (Real.log T)) / Real.log (Real.log T) ≤ 1 :=
        (div_le_one hllpos).2 (by linarith [Real.log_le_sub_one_of_pos hllpos])
      have hsq_le : (Real.sqrt (Real.log (Real.log (Real.log T))) /
          Real.sqrt (Real.log (Real.log T))) ^ 2 =
          Real.log (Real.log (Real.log T)) / Real.log (Real.log T) := by
        rw [div_pow, Real.sq_sqrt hlllpos.le, Real.sq_sqrt hllpos.le]
      have hrt_le1 : Real.sqrt (Real.log (Real.log (Real.log T))) /
          Real.sqrt (Real.log (Real.log T)) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.2 hllpos)]
        exact Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos hllpos])
      nlinarith [div_nonneg (Real.sqrt_nonneg (Real.log (Real.log (Real.log T))))
        (Real.sqrt_nonneg (Real.log (Real.log T)))]
    calc dudleyDistRV μ vecMid (vecP1 K K' T (h T) (h' T))
        ≤ |1 / stdDev T - 1 / tildeStdDev K' T| *
            Real.sqrt ((∫ t, (primeSum1 K' T ((sigmaZero K T : ℂ) +
              Complex.I * (t + h T))) ^ 2 ∂μ) +
            ∫ t, (primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + h' T))) ^ 2 ∂μ) := hL2
      _ ≤ (4 * Real.sqrt 2 *
            (Real.log (Real.log (Real.log T)) / (Real.log (Real.log T)) ^ (3 / 2 : ℝ))) *
            (2 * Real.sqrt (Real.log (Real.log T))) :=
          mul_le_mul hinv_diff hP1_sum (Real.sqrt_nonneg _) (by positivity)
      _ = 8 * Real.sqrt 2 * (Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) :=
          hprod_eq
      _ ≤ 8 * Real.sqrt 2 * (Real.sqrt (Real.log (Real.log (Real.log T))) /
            Real.sqrt (Real.log (Real.log T))) :=
          mul_le_mul_of_nonneg_left hrat_le (by positivity)
  have htri := dudleyDistRV_triangle μ (vecP K K' T (h T) (h' T)) vecMid
    (vecP1 K K' T (h T) (h' T))
  linarith

end

end SelbergCLT

end Papers.arxiv_2212_01411
