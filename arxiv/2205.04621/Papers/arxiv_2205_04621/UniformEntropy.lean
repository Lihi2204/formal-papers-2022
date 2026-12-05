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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2205_04621.Defs
public import TauCeti.Probability.Distributions.OrderStatistic.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import PaperLib.Analysis.SpecialFunctions.StirlingExpansion
import PaperLib.NumberTheory.Harmonic.BernoulliAsymptotics
import PaperLib.Probability.Distributions.LogBeta
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Differential Entropy of Uniform Order Statistics and `K₁` Asymptotics

This module formalizes the exact differential entropy formula and asymptotic expansions for
uniform order statistics $U_{(k)}$ (`betaMeasure k (n + 1 - k)`), disproves the missing-shift
error in `eq:approximation_of_h(u)` and its `p = 1 / 2` specialization, establishes the repaired
third-order expansion, and proves `K₁ = O(1 / n)` for both bounded-offset sequences (including
`⌊n * p⌋₊`) and rational quantiles `k = m * a`, `n = m * b`.

## Main declarations

- `Papers.«arxiv-2205.04621».diffEntropy_betaMeasure`: differential entropy of `betaMeasure α β`
  equals `betaDiffEntropy α β`.
- `Papers.«arxiv-2205.04621».diffEntropy_orderStatistic_uniformMeasure`: differential entropy of
  the `k`-th uniform order statistic equals `betaDiffEntropy k (n + 1 - k)`.
- `Papers.«arxiv-2205.04621».digamma_nat_succ`,
  `Papers.«arxiv-2205.04621».betaDiffEntropy_eq_entropyAuxT`: exact harmonic-auxiliary identity
  `h(U_{(k)}) = T_{k-1} + T_{n-k} - T_n - H_n`.
- `Papers.«arxiv-2205.04621».entropyAuxT_asymptotic`: `O(k⁻³)` asymptotic expansion of
  `entropyAuxT k`.
- `Papers.«arxiv-2205.04621».betaDiffEntropy_shifted_asymptotic`: intermediate shifted expansion
  with `p - 1 / n`.
- `Papers.«arxiv-2205.04621».betaDiffEntropy_asymptotic_repaired`: repaired third-order expansion
  around `p * (1 - p) / n`.
- `Papers.«arxiv-2205.04621».not_betaDiffEntropy_paper_approx_rational`,
  `Papers.«arxiv-2205.04621».not_betaDiffEntropy_paper_approx_half`,
  `Papers.«arxiv-2205.04621».not_betaDiffEntropy_sub_gaussian_isBigO_sq_half`: disproofs of the
  unshifted `eq:approximation_of_h(u)` formula and its `O(1 / n^2)` claim at `p = 1 / 2`.
- `Papers.«arxiv-2205.04621».klGapK1_isBigO_of_bounded_offset`,
  `Papers.«arxiv-2205.04621».klGapK1_isBigO_floor`,
  `Papers.«arxiv-2205.04621».klGapK1_isBigO_rational`: `K₁ = O(1 / n)`.

## Source correspondence

Corresponds to `ISIT_2021_Extended_v4.tex` (`arXiv:2205.04621v1`),
Section 3.1 (`lem:uniform_entropy`, `eq:entrUk`, `eq:approximation_of_h(u)`) and Section 6
(`sec:Limit1`, `eq:U_pdf`–L788).

## Source formalization notes

Repair of `eq:approximation_of_h(u)` (`ISIT_2021_Extended_v4.tex:361-365`) and L368: the
unshifted approximation omitted the `1 / n` and `1 / n^2` contributions from
`(1 / 2) * log (1 - 1 / (p * n))` and `1 / (6 * n * (p - 1 / n))`. Both literal claims are
disproved at `p = 1 / 2` (and for general rational `p`) and replaced by
`betaDiffEntropy_asymptotic_repaired`.
-/

public section

open Asymptotics Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped Nat

namespace Papers.arxiv_2205_04621

/-! ### 1. Differential Entropy of Beta Laws and Uniform Order Statistics -/

/-- Differential entropy of the beta distribution `betaMeasure α β` for positive shape parameters
equals `betaDiffEntropy α β`. -/
theorem diffEntropy_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    diffEntropy (betaMeasure α β) = (betaDiffEntropy α β : EReal) := by
  have hac : betaMeasure α β ≪ volume := by
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]
    exact withDensity_absolutelyContinuous _ _
  have hrn : (betaMeasure α β).rnDeriv volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (betaPDFReal α β x) := by
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]
    exact Measure.rnDeriv_withDensity volume (measurable_betaPDFReal α β).ennreal_ofReal
  have hae : (fun x ↦ ((betaMeasure α β).rnDeriv volume x).toReal *
        Real.log ((betaMeasure α β).rnDeriv volume x).toReal) =ᵐ[volume]
      fun x ↦ betaPDFReal α β x * Real.log (betaPDFReal α β x) := by
    filter_upwards [hrn] with x hx
    rw [hx, ENNReal.toReal_ofReal (TauCeti.Probability.betaPDFReal_nonneg hα hβ x)]
  have hint : Integrable (fun x ↦ ((betaMeasure α β).rnDeriv volume x).toReal *
      Real.log ((betaMeasure α β).rnDeriv volume x).toReal) volume :=
    (integrable_betaPDFReal_mul_log hα hβ).congr hae.symm
  rw [diffEntropy_def, relDiffEntropy_of_integrable hac hint, integral_congr_ae hae,
    neg_integral_betaPDFReal_mul_log hα hβ]

/-- Differential entropy of the `k`-th order statistic (`1 ≤ k ≤ n`) of `n` i.i.d.
`Uniform(0, 1)` random variables equals `betaDiffEntropy k (n + 1 - k)`. -/
theorem diffEntropy_orderStatistic_uniformMeasure {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    diffEntropy
        ((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).map
          (TauCeti.orderStatistic
            ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk one_pos) hkn⟩)) =
      (betaDiffEntropy (k : ℝ) ((n + 1 - k : ℕ) : ℝ) : EReal) := by
  rw [TauCeti.Probability.map_orderStatistic_pi_uniformMeasure]
  have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    have : (k - 1 : ℕ) + 1 = k := Nat.sub_add_cancel hk
    exact_mod_cast this
  have hnk : (n : ℝ) - ((k - 1 : ℕ) : ℝ) = ((n + 1 - k : ℕ) : ℝ) := by
    have : n - (k - 1) = n + 1 - k := by omega
    rw [← this, Nat.cast_sub (le_trans (Nat.sub_le k 1) hkn)]
  rw [hk1, hnk]
  exact diffEntropy_betaMeasure (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr (by omega))

/-! ### 2. Exact Formula via `entropyAuxT` -/

/-- Value of the real digamma function at positive integers `m + 1`:
`digamma (m + 1) = H_m - γ`. -/
theorem digamma_nat_succ (m : ℕ) :
    Real.digamma ((m : ℝ) + 1) = (harmonic m : ℝ) - Real.eulerMascheroniConstant := by
  induction m with
  | zero => simp [Real.digamma_one]
  | succ m ih =>
    have hreg : ∀ k : ℕ, ((m : ℝ) + 1) ≠ -(k : ℝ) := fun k ↦ by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    rw [Nat.cast_succ, Real.digamma_apply_add_one hreg, ih, harmonic_succ]
    push_cast
    rw [one_div]
    ring

/-- Exact formula for the differential entropy of the `k`-th uniform order statistic (`1 ≤ k ≤ n`)
in terms of `entropyAuxT` and `harmonic`. -/
theorem betaDiffEntropy_eq_entropyAuxT {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    betaDiffEntropy (k : ℝ) ((n + 1 - k : ℕ) : ℝ) =
      entropyAuxT (k - 1) + entropyAuxT (n - k) - entropyAuxT n - (harmonic n : ℝ) := by
  have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hk).symm
  have hnk_cast : ((n + 1 - k : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : n + 1 - k = (n - k) + 1)
  have hsum_cast : (k : ℝ) + ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 := by
    exact_mod_cast (by omega : k + (n + 1 - k) = n + 1)
  have hsum_nat : (n : ℝ) = ((k - 1 : ℕ) : ℝ) + ((n - k : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : n = (k - 1) + (n - k) + 1)
  have hkm1_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hnk_pos : (0 : ℝ) < ((n - k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hn_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hbeta : Real.log (beta (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) =
      Real.log ((k - 1).factorial : ℝ) + Real.log ((n - k).factorial : ℝ) -
        Real.log (n.factorial : ℝ) := by
    rw [beta, hsum_cast, hk_cast, hnk_cast, Real.Gamma_nat_eq_factorial,
      Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
      Real.log_div (mul_pos hkm1_pos hnk_pos).ne' hn_pos.ne',
      Real.log_mul hkm1_pos.ne' hnk_pos.ne']
  rw [betaDiffEntropy_def, hbeta, hsum_cast, hk_cast, hnk_cast,
    digamma_nat_succ (k - 1), digamma_nat_succ (n - k), digamma_nat_succ n]
  simp only [entropyAuxT_def]
  rw [hsum_nat]
  ring

/-- Exact formula for `diffEntropy` of the `k`-th uniform order statistic (`1 ≤ k ≤ n`). -/
theorem diffEntropy_orderStatistic_uniformMeasure_eq_entropyAuxT {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    diffEntropy
        ((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).map
          (TauCeti.orderStatistic
            ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk one_pos) hkn⟩)) =
      ((entropyAuxT (k - 1) + entropyAuxT (n - k) - entropyAuxT n - (harmonic n : ℝ) : ℝ) :
        EReal) := by
  rw [diffEntropy_orderStatistic_uniformMeasure hk hkn, betaDiffEntropy_eq_entropyAuxT hk hkn]

/-! ### 3. Asymptotics of `entropyAuxT` and Shifted `betaDiffEntropy` -/

/-- Third-order asymptotic expansion of `entropyAuxT k` as `k → ∞`. -/
theorem entropyAuxT_asymptotic :
    (fun k : ℕ ↦ entropyAuxT k -
      ((1 / 2 : ℝ) * Real.log (2 * Real.pi * (k : ℝ) / Real.exp 1) -
        (1 + Real.eulerMascheroniConstant) * (k : ℝ) + 1 / (6 * (k : ℝ)))) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ 3) := by
  have hrobbins : (fun k : ℕ ↦ Real.robbinsRem k - 1 / (12 * (k : ℝ))) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ 3) := by
    refine IsBigO.of_bound (1 / 360) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hb := Real.abs_binetMu_sub_sum_le hk_pos 1
    have hb4 : bernoulli 4 = -1 / 30 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
    simp only [Finset.sum_range_one, mul_zero, zero_add, mul_one, pow_one,
      bernoulli_two, hb4] at hb
    norm_num at hb
    rw [← Real.robbinsRem_eq_binetMu hk] at hb
    have hnorm : ‖1 / (k : ℝ) ^ 3‖ = 1 / (k : ℝ) ^ 3 :=
      Real.norm_of_nonneg (by positivity)
    rw [Real.norm_eq_abs, hnorm]
    have h12 : (1 / 6 : ℝ) / (2 * (k : ℝ)) = 1 / (12 * (k : ℝ)) := by ring
    have h360 : (1 / 30 : ℝ) / (12 * (k : ℝ) ^ 3) = 1 / 360 * (1 / (k : ℝ) ^ 3) := by ring
    rw [h12, h360] at hb
    exact hb
  have hharm : (fun k : ℕ ↦ (k : ℝ) *
      ((harmonic k : ℝ) - Real.log k - Real.eulerMascheroniConstant -
        1 / (2 * (k : ℝ)) + 1 / (12 * (k : ℝ) ^ 2))) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ 3) := by
    refine ((isBigO_refl (fun k : ℕ ↦ (k : ℝ)) atTop).mul
      Real.isBigO_harmonic_sub_log_order_two).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
    field_simp [hk_ne]
  refine (hrobbins.sub hharm).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlog : Real.log (2 * Real.pi * (k : ℝ) / Real.exp 1) =
      Real.log (2 * Real.pi * (k : ℝ)) - 1 := by
    rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  rw [entropyAuxT_def, Real.robbinsRem_def, hlog]
  field_simp [hk_pos.ne']
  ring

private theorem isBigO_const_mul_div {α : Type*} {l : Filter α} (c : ℝ) (g : α → ℝ) :
    (fun x ↦ c * g x) =O[l] g :=
  (isBigO_refl g l).const_mul_left c

private theorem isBigO_one_div_pow_of_le {α : Type*} {l : Filter α} {f g : α → ℝ} {c : ℝ}
    (hc : 0 < c) (hfg : ∀ᶠ x in l, c * g x ≤ f x) (hg : ∀ᶠ x in l, 0 < g x) (d : ℕ) :
    (fun x ↦ 1 / (f x) ^ d) =O[l] (fun x ↦ 1 / (g x) ^ d) := by
  refine IsBigO.of_bound ((1 / c) ^ d) ?_
  filter_upwards [hfg, hg] with x hle hpos
  have hfpos : 0 < f x := lt_of_lt_of_le (mul_pos hc hpos) hle
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  have hpow : (c * g x) ^ d ≤ (f x) ^ d := pow_le_pow_left₀ (mul_pos hc hpos).le hle d
  calc 1 / (f x) ^ d ≤ 1 / (c * g x) ^ d := one_div_le_one_div_of_le (by positivity) hpow
    _ = (1 / c) ^ d * (1 / (g x) ^ d) := by rw [mul_pow]; ring

private theorem isBigO_one_div_pow_ge {α : Type*} {l : Filter α} {g : α → ℝ} {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (hg : ∀ᶠ x in l, 1 ≤ g x) :
    (fun x ↦ 1 / (g x) ^ d₂) =O[l] (fun x ↦ 1 / (g x) ^ d₁) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hg] with x hx
  have hgpos : 0 < g x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity),
    one_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hx hd)

private theorem isBigO_one_div_nat_mul_right (b d : ℕ) (hb : 0 < b) :
    (fun m : ℕ ↦ 1 / ((m : ℝ) ^ d)) =O[atTop] (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ d) := by
  refine IsBigO.of_bound ((b : ℝ) ^ d) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  push_cast
  rw [mul_pow]
  have hbne : (b : ℝ) ^ d ≠ 0 := pow_ne_zero _ hbpos.ne'
  have hmne : (m : ℝ) ^ d ≠ 0 := pow_ne_zero _ hmpos.ne'
  exact le_of_eq (by field_simp [hbne, hmne])

private lemma log_beta_approx_comb {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (1 / 2 : ℝ) * Real.log (2 * Real.pi * a / Real.exp 1) +
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * b / Real.exp 1) -
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * c / Real.exp 1) -
        Real.log c + 1 =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * a * b / c ^ 3) := by
  have hlog (t : ℝ) (ht : 0 < t) :
      Real.log (2 * Real.pi * t / Real.exp 1) = Real.log (2 * Real.pi) + Real.log t - 1 := by
    rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_mul (by positivity) ht.ne',
      Real.log_exp]
  have hlog_rhs : Real.log (2 * Real.pi * Real.exp 1 * a * b / c ^ 3) =
      Real.log (2 * Real.pi) + 1 + Real.log a + Real.log b - 3 * Real.log c := by
    rw [Real.log_div (by positivity) (pow_pos hc 3).ne',
      Real.log_mul (by positivity) hb.ne', Real.log_mul (by positivity) ha.ne',
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp, Real.log_pow]
    push_cast
    ring
  rw [hlog a ha, hlog b hb, hlog c hc, hlog_rhs]
  ring

private lemma tendsto_of_mul_le {δ : ℝ} (hδ : 0 < δ) {r : ℕ → ℕ}
    (hr : ∀ᶠ n : ℕ in atTop, δ * (n : ℝ) ≤ (r n : ℝ)) : Tendsto r atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro (M : ℕ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hr
  refine ⟨max N (Nat.ceil ((M : ℝ) / δ)), fun n hn ↦ ?_⟩
  have hn_ge := hN n (le_trans (le_max_left _ _) hn)
  have h1 : (M : ℝ) / δ ≤ (Nat.ceil ((M : ℝ) / δ) : ℝ) := Nat.le_ceil _
  have h2 : (Nat.ceil ((M : ℝ) / δ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_trans (le_max_right _ _) hn)
  have hM_le : (M : ℝ) ≤ δ * (n : ℝ) := by linarith [(div_le_iff₀ hδ).mp (h1.trans h2)]
  exact_mod_cast hM_le.trans hn_ge

/-- Intermediate third-order expansion of `h(U_{(m * a)})` in terms of `p - 1 / n`
(`p = a / b`, `n = m * b`). -/
theorem betaDiffEntropy_shifted_asymptotic {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    let p : ℝ := (a : ℝ) / (b : ℝ)
    (fun m : ℕ ↦
      let n : ℕ := m * b
      let k : ℕ := m * a
      betaDiffEntropy (k : ℝ) ((n + 1 - k : ℕ) : ℝ) -
        ((1 / 2 : ℝ) *
            Real.log (2 * Real.pi * Real.exp 1 * (p - 1 / (n : ℝ)) * (1 - p) / (n : ℝ)) +
          (1 / (6 * (n : ℝ))) * (1 / (p - 1 / (n : ℝ)) + 1 / (1 - p) - 4) +
          1 / (12 * (n : ℝ) ^ 2))) =O[atTop]
      (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ 3) := by
  have hb : 0 < b := lt_trans ha hab
  have hkm1_le : ∀ᶠ m : ℕ in atTop, (1 / 2 : ℝ) * (m : ℝ) ≤ ((m * a - 1 : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hma : 2 ≤ m * a := by nlinarith
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one]
    have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
    have hm2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
    nlinarith
  have hnmk_le : ∀ᶠ m : ℕ in atTop, (1 : ℝ) * (m : ℝ) ≤ ((m * b - m * a : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with m _
    rw [← Nat.mul_sub_left_distrib m b a, Nat.cast_mul, one_mul]
    exact le_mul_of_one_le_right (Nat.cast_nonneg m) (Nat.one_le_cast.mpr (Nat.sub_pos_of_lt hab))
  have hpos_m : ∀ᶠ m : ℕ in atTop, (0 : ℝ) < m :=
    eventually_ge_atTop 1 |>.mono fun m hm ↦ Nat.cast_pos.mpr hm
  have ht_km1 := tendsto_of_mul_le (by norm_num : (0 : ℝ) < 1 / 2) hkm1_le
  have ht_nmk := tendsto_of_mul_le one_pos hnmk_le
  have ht_n : Tendsto (fun m : ℕ ↦ m * b) atTop atTop :=
    tendsto_of_mul_le (Nat.cast_pos.mpr hb)
      (Eventually.of_forall fun m ↦ by rw [Nat.cast_mul, mul_comm])
  have hkm1_scale := (isBigO_one_div_pow_of_le (by norm_num : (0 : ℝ) < 1 / 2) hkm1_le hpos_m
    3).trans (isBigO_one_div_nat_mul_right b 3 hb)
  have hnmk_scale := (isBigO_one_div_pow_of_le one_pos hnmk_le hpos_m 3).trans
    (isBigO_one_div_nat_mul_right b 3 hb)
  have h1 := (entropyAuxT_asymptotic.comp_tendsto ht_km1).trans hkm1_scale
  have h2 := (entropyAuxT_asymptotic.comp_tendsto ht_nmk).trans hnmk_scale
  have h3 := entropyAuxT_asymptotic.comp_tendsto ht_n
  have h4 := (Real.isBigO_harmonic_sub_log_order_two.trans
    (isBigO_one_div_pow_ge (by decide : 3 ≤ 4)
      (eventually_ge_atTop 1 |>.mono fun k hk ↦ Nat.one_le_cast.mpr hk))).comp_tendsto ht_n
  refine (((h1.add h2).sub h3).sub h4).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm_pos : 0 < m := by omega
  have hma_ge : 2 ≤ m * a := by nlinarith
  have hk_ge1 : 1 ≤ m * a := by omega
  have hkn_le : m * a ≤ m * b := Nat.mul_le_mul_left m hab.le
  have hn_pos : (0 : ℝ) < ((m * b : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hm_pos hb)
  have hkm1_pos : (0 : ℝ) < ((m * a - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnmk_pos : (0 : ℝ) < ((m * b - m * a : ℕ) : ℝ) := Nat.cast_pos.mpr
    (by rw [← Nat.mul_sub_left_distrib]; exact Nat.mul_pos hm_pos (Nat.sub_pos_of_lt hab))
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm_pos).ne'
  have hkm1_cast : ((m * a - 1 : ℕ) : ℝ) = ((m * a : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub hk_ge1, Nat.cast_one]
  have hnmk_cast : ((m * b - m * a : ℕ) : ℝ) = ((m * b : ℕ) : ℝ) - ((m * a : ℕ) : ℝ) :=
    Nat.cast_sub hkn_le
  have hp_sub : (a : ℝ) / (b : ℝ) - 1 / ((m * b : ℕ) : ℝ) =
      ((m * a - 1 : ℕ) : ℝ) / ((m * b : ℕ) : ℝ) := by
    rw [hkm1_cast]; push_cast; field_simp [hb_pos.ne', hm_ne]
  have h1p : 1 - (a : ℝ) / (b : ℝ) = ((m * b - m * a : ℕ) : ℝ) / ((m * b : ℕ) : ℝ) := by
    rw [hnmk_cast]; push_cast; field_simp [hb_pos.ne', hm_ne]
  have hlog_eq := log_beta_approx_comb hkm1_pos hnmk_pos hn_pos
  rw [show 2 * Real.pi * Real.exp 1 * ((m * a - 1 : ℕ) : ℝ) * ((m * b - m * a : ℕ) : ℝ) /
      ((m * b : ℕ) : ℝ) ^ 3 =
    2 * Real.pi * Real.exp 1 * ((a : ℝ) / (b : ℝ) - 1 / ((m * b : ℕ) : ℝ)) *
      (1 - (a : ℝ) / (b : ℝ)) / ((m * b : ℕ) : ℝ) by rw [hp_sub, h1p]; ring] at hlog_eq
  have hinv_eq :
      1 / (6 * ((m * a - 1 : ℕ) : ℝ)) + 1 / (6 * ((m * b - m * a : ℕ) : ℝ)) -
        1 / (6 * ((m * b : ℕ) : ℝ)) - 1 / (2 * ((m * b : ℕ) : ℝ)) =
      1 / (6 * ((m * b : ℕ) : ℝ)) *
        (1 / ((a : ℝ) / (b : ℝ) - 1 / ((m * b : ℕ) : ℝ)) + 1 / (1 - (a : ℝ) / (b : ℝ)) - 4) := by
    rw [hp_sub, h1p]; field_simp [hn_pos.ne', hkm1_pos.ne', hnmk_pos.ne']; ring
  have hlin : -((1 + Real.eulerMascheroniConstant) * ((m * a - 1 : ℕ) : ℝ)) -
      (1 + Real.eulerMascheroniConstant) * ((m * b - m * a : ℕ) : ℝ) +
      (1 + Real.eulerMascheroniConstant) * ((m * b : ℕ) : ℝ) -
      Real.eulerMascheroniConstant = 1 := by
    rw [hkm1_cast, hnmk_cast]; ring
  dsimp only [Function.comp_apply]
  rw [betaDiffEntropy_eq_entropyAuxT hk_ge1 hkn_le]
  linarith [hlog_eq, hinv_eq, hlin]

/-! ### 4. Repaired Third-Order Expansion and Literal Disproofs -/

private lemma abs_log_one_sub_add_add_sq_div_two_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    |Real.log (1 - x) + x + x ^ 2 / 2| ≤ x ^ 3 := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2 / 2
  let g : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2 / 2 + t ^ 3
  have hlog_deriv : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1 / (1 - t)) t := fun t ht ↦ by
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    exact ((Real.hasDerivAt_log h1t).comp t
      ((hasDerivAt_id t).const_sub (1 : ℝ))).congr_deriv (by ring)
  have hf_deriv : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivAt f (-1 / (1 - t) + 1 + t) t := fun t ht ↦ by
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) (2 * t / 2) t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    exact (((hlog_deriv t ht).add (hasDerivAt_id t)).add hsq).congr_deriv (by ring)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (-1 / (1 - t) + 1 + t + 3 * t ^ 2) t := fun t ht ↦ by
    have hcu : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    exact ((hf_deriv t ht).add hcu).congr_deriv (by ring)
  have hf_anti : AntitoneOn f (Icc 0 (1 / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (1 / 2))
      (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf_deriv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have h1t : 0 < 1 - t := by linarith [(interior_subset ht).2]
    rw [show -1 / (1 - t) + 1 + t = -(t ^ 2) / (1 - t) by field_simp [h1t.ne']; ring]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) h1t.le
  have hg_mono : MonotoneOn g (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have hmem := interior_subset ht
    have h1t : 0 < 1 - t := by linarith [hmem.2]
    rw [show -1 / (1 - t) + 1 + t + 3 * t ^ 2 = t ^ 2 * (2 - 3 * t) / (1 - t) by
      field_simp [h1t.ne']; ring]
    have h23 : 0 ≤ 2 - 3 * t := by linarith [hmem.2]
    positivity
  have h0 : (0 : ℝ) ∈ Icc 0 (1 / 2) := ⟨le_rfl, by norm_num⟩
  have h1 : Real.log (1 - x) + x + x ^ 2 / 2 ≤ 0 := by
    simpa [f] using hf_anti h0 ⟨hx0, hx1⟩ hx0
  have h2 : 0 ≤ Real.log (1 - x) + x + x ^ 2 / 2 + x ^ 3 := by
    simpa [g] using hg_mono h0 ⟨hx0, hx1⟩ hx0
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- Repaired third-order asymptotic expansion of `h(U_{(m * a)})` around the limiting Gaussian
entropy `1 / 2 * log (2 * π * e * p * (1 - p) / n)` (`p = a / b`, `n = m * b`). -/
theorem betaDiffEntropy_asymptotic_repaired {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    let p : ℝ := (a : ℝ) / (b : ℝ)
    (fun m : ℕ ↦
      let n : ℕ := m * b
      let k : ℕ := m * a
      betaDiffEntropy (k : ℝ) ((n + 1 - k : ℕ) : ℝ) -
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * p * (1 - p) / (n : ℝ)) -
        ((-1 / (3 * p) + 1 / (6 * (1 - p)) - 2 / 3) / (n : ℝ) +
          (1 - 1 / p ^ 2) / (12 * (n : ℝ) ^ 2))) =O[atTop]
      (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ 3) := by
  have hb : 0 < b := lt_trans ha hab
  have hp0 : (0 : ℝ) < (a : ℝ) / (b : ℝ) := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
  have hp1 : (a : ℝ) / (b : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr hb)).2 (Nat.cast_lt.mpr hab)
  have hshift := betaDiffEntropy_shifted_asymptotic ha hab
  have hcorr : (fun m : ℕ ↦
      let p : ℝ := (a : ℝ) / (b : ℝ)
      let n : ℕ := m * b
      ((1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (p - 1 / (n : ℝ)) * (1 - p) / (n : ℝ)) +
        (1 / (6 * (n : ℝ))) * (1 / (p - 1 / (n : ℝ)) + 1 / (1 - p) - 4) +
        1 / (12 * (n : ℝ) ^ 2)) -
      ((1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * p * (1 - p) / (n : ℝ)) +
        ((-1 / (3 * p) + 1 / (6 * (1 - p)) - 2 / 3) / (n : ℝ) +
          (1 - 1 / p ^ 2) / (12 * (n : ℝ) ^ 2)))) =O[atTop]
      (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ 3) := by
    refine IsBigO.of_bound
      (1 / (2 * ((a : ℝ) / (b : ℝ)) ^ 3) + 1 / (3 * ((a : ℝ) / (b : ℝ)) ^ 3)) ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    set p : ℝ := (a : ℝ) / (b : ℝ)
    set n : ℝ := ((m * b : ℕ) : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hb)
    have hpn_ge : 2 ≤ p * n := by
      have hma : (2 : ℝ) ≤ m * a := by
        have h1 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
        have h2 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
        nlinarith
      dsimp [p, n]; push_cast
      have hbne : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
      calc (2 : ℝ) ≤ (m : ℝ) * (a : ℝ) := hma
        _ = (a : ℝ) / (b : ℝ) * ((m : ℝ) * (b : ℝ)) := by field_simp [hbne]
    set x : ℝ := 1 / (p * n)
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpn_ge
    have hp_sub : p - 1 / n = p * (1 - x) := by dsimp [x]; field_simp [hp0.ne', hn_pos.ne']
    have h1x_pos : 0 < 1 - x := by linarith
    have hp_sub_pos : 0 < p - 1 / n := by rw [hp_sub]; positivity
    have hhp2 : p / 2 ≤ p - 1 / n := by rw [hp_sub]; nlinarith
    have hpn_ne : p * n - 1 ≠ 0 := by linarith
    have hlog_diff :
        Real.log (2 * Real.pi * Real.exp 1 * (p - 1 / n) * (1 - p) / n) -
          Real.log (2 * Real.pi * Real.exp 1 * p * (1 - p) / n) = Real.log (1 - x) := by
      have hbase_pos : 0 < 2 * Real.pi * Real.exp 1 * p * (1 - p) / n := by
        have h1mp : 0 < 1 - p := sub_pos.mpr hp1; positivity
      rw [show 2 * Real.pi * Real.exp 1 * (p - 1 / n) * (1 - p) / n =
          (2 * Real.pi * Real.exp 1 * p * (1 - p) / n) * (1 - x) by rw [hp_sub]; ring,
        Real.log_mul hbase_pos.ne' h1x_pos.ne', add_sub_cancel_left]
    have hinv_diff :
        1 / (p - 1 / n) - 1 / p - 1 / (p ^ 2 * n) = 1 / (p ^ 2 * n ^ 2 * (p - 1 / n)) := by
      rw [show p - 1 / n = (p * n - 1) / n by field_simp [hn_pos.ne']]
      field_simp [hp0.ne', hn_pos.ne', hpn_ne]; ring
    have hmul_sub :
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (p - 1 / n) * (1 - p) / n) -
          (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * p * (1 - p) / n) =
        (1 / 2 : ℝ) * Real.log (1 - x) := by rw [← mul_sub, hlog_diff]
    have hrest :
        (1 / (6 * n)) * (1 / (p - 1 / n) + 1 / (1 - p) - 4) + 1 / (12 * n ^ 2) -
          ((-1 / (3 * p) + 1 / (6 * (1 - p)) - 2 / 3) / n + (1 - 1 / p ^ 2) / (12 * n ^ 2)) =
        (1 / 2 : ℝ) * (x + x ^ 2 / 2) +
          1 / (6 * n) * (1 / (p - 1 / n) - 1 / p - 1 / (p ^ 2 * n)) := by
      have h1mp : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
      dsimp [x]
      rw [show p - 1 / n = (p * n - 1) / n by field_simp [hn_pos.ne']]
      field_simp [hp0.ne', hn_pos.ne', hpn_ne, h1mp]; ring
    have hb1 : |(1 / 2 : ℝ) * (Real.log (1 - x) + x + x ^ 2 / 2)| ≤
        (1 / (2 * p ^ 3)) * (1 / n ^ 3) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * |Real.log (1 - x) + x + x ^ 2 / 2|
          ≤ (1 / 2 : ℝ) * x ^ 3 := by gcongr; exact abs_log_one_sub_add_add_sq_div_two_le hx0 hx1
        _ = (1 / (2 * p ^ 3)) * (1 / n ^ 3) := by dsimp [x]; ring
    have hb2 : |1 / (6 * n) * (1 / (p - 1 / n) - 1 / p - 1 / (p ^ 2 * n))| ≤
        (1 / (3 * p ^ 3)) * (1 / n ^ 3) := by
      rw [hinv_diff, abs_of_pos (by positivity)]
      calc 1 / (6 * n) * (1 / (p ^ 2 * n ^ 2 * (p - 1 / n)))
          ≤ 1 / (6 * n) * (1 / (p ^ 2 * n ^ 2 * (p / 2))) := by gcongr
        _ = (1 / (3 * p ^ 3)) * (1 / n ^ 3) := by ring
    dsimp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show |1 / n ^ 3| = 1 / n ^ 3 from abs_of_pos (by positivity),
      show ((1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (p - 1 / n) * (1 - p) / n) +
          (1 / (6 * n)) * (1 / (p - 1 / n) + 1 / (1 - p) - 4) + 1 / (12 * n ^ 2)) -
        ((1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * p * (1 - p) / n) +
          ((-1 / (3 * p) + 1 / (6 * (1 - p)) - 2 / 3) / n + (1 - 1 / p ^ 2) / (12 * n ^ 2))) =
        (1 / 2 : ℝ) * (Real.log (1 - x) + x + x ^ 2 / 2) +
          1 / (6 * n) * (1 / (p - 1 / n) - 1 / p - 1 / (p ^ 2 * n)) by linarith [hmul_sub, hrest]]
    calc |(1 / 2 : ℝ) * (Real.log (1 - x) + x + x ^ 2 / 2) +
          1 / (6 * n) * (1 / (p - 1 / n) - 1 / p - 1 / (p ^ 2 * n))|
        ≤ |(1 / 2 : ℝ) * (Real.log (1 - x) + x + x ^ 2 / 2)| +
            |1 / (6 * n) * (1 / (p - 1 / n) - 1 / p - 1 / (p ^ 2 * n))| := abs_add_le _ _
      _ ≤ (1 / (2 * p ^ 3) + 1 / (3 * p ^ 3)) * (1 / n ^ 3) := by linarith [hb1, hb2]
  refine (hshift.add hcorr).congr' ?_ EventuallyEq.rfl
  filter_upwards with m
  ring

private theorem not_inv_isBigO_inv_sq {b : ℕ} (hb : 0 < b) {c : ℝ} (hc : c ≠ 0) :
    ¬ (fun m : ℕ ↦ c / ((m * b : ℕ) : ℝ)) =O[atTop] (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ 2) := by
  intro hbig
  obtain ⟨C, hC⟩ := hbig.bound
  rw [eventually_atTop] at hC
  obtain ⟨M, hM⟩ := hC
  let m : ℕ := max M (⌈|C| / |c|⌉₊ + 1)
  have hm_ge : M ≤ m := le_max_left _ _
  have hm_pos : 0 < m := by omega
  have hbound := hM m hm_ge
  set n : ℝ := ((m * b : ℕ) : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr (Nat.mul_pos hm_pos hb)
  have hb_ge1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
  have hm_gt : |C| / |c| < (m : ℝ) := by
    have h1 : |C| / |c| ≤ (⌈|C| / |c|⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈|C| / |c|⌉₊ : ℝ) < (m : ℝ) := by
      exact_mod_cast (by omega : ⌈|C| / |c|⌉₊ < m)
    linarith
  have hn_gt : |C| / |c| < n := by
    have hmn : (m : ℝ) ≤ n := by
      dsimp [n]
      push_cast
      exact le_mul_of_one_le_right (Nat.cast_nonneg m) hb_ge1
    linarith
  have h1 : |c| / n ≤ C * (1 / n ^ 2) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hn_pos,
      abs_of_pos (by positivity : 0 < 1 / n ^ 2)] at hbound
    exact hbound
  have h2 : |c| * n ≤ C := by
    have hmul := mul_le_mul_of_nonneg_right h1 (sq_pos_of_pos hn_pos).le
    have hl : |c| / n * n ^ 2 = |c| * n := by field_simp [hn_pos.ne']
    have hr : C * (1 / n ^ 2) * n ^ 2 = C := by field_simp [hn_pos.ne']
    rwa [hl, hr] at hmul
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have h3 : |C| < n * |c| := (div_lt_iff₀ hc_pos).mp hn_gt
  linarith [le_abs_self C]

/-- Disproof of the literal `eq:approximation_of_h(u)` formula for every rational `p = a / b` in
`(0, 1)`: the omitted `-1 / (2 * p * n)` shift makes the residual fail to be `O(1 / n ^ 3)` (in
fact even `O(1 / n ^ 2)` fails). -/
theorem not_betaDiffEntropy_paper_approx_rational {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    let p : ℝ := (a : ℝ) / (b : ℝ)
    ¬ ((fun m : ℕ ↦
        let n : ℕ := m * b
        let k : ℕ := m * a
        betaDiffEntropy (k : ℝ) ((n + 1 - k : ℕ) : ℝ) -
          (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * p * (1 - p) / (n : ℝ)) -
          ((1 / p + 1 / (1 - p) - 4) / (6 * (n : ℝ)) + 1 / (12 * (n : ℝ) ^ 2))) =O[atTop]
        (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ 3)) := by
  dsimp only
  intro hpaper
  have hb : 0 < b := lt_trans ha hab
  have hp_pos : (0 : ℝ) < (a : ℝ) / (b : ℝ) := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
  have hrep := betaDiffEntropy_asymptotic_repaired ha hab
  have hdiff := (hrep.sub hpaper).trans (isBigO_one_div_pow_ge (by decide : 2 ≤ 3) (by
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact Nat.one_le_cast.mpr (Nat.mul_pos hm hb)))
  have hquad :
      (fun m : ℕ ↦ (1 / ((a : ℝ) / (b : ℝ)) ^ 2) / (12 * ((m * b : ℕ) : ℝ) ^ 2)) =O[atTop]
      (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ 2) :=
    (isBigO_const_mul_div ((1 / ((a : ℝ) / (b : ℝ)) ^ 2) / 12)
      (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ 2)).congr_left fun m ↦ by ring
  have hlin : (fun m : ℕ ↦ (1 / (2 * ((a : ℝ) / (b : ℝ)))) / ((m * b : ℕ) : ℝ)) =O[atTop]
      (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ 2) := by
    refine (hdiff.sub hquad).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hn_ne : ((m * b : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.mul_pos hm hb)).ne'
    have h1mp : (1 : ℝ) - (a : ℝ) / (b : ℝ) ≠ 0 :=
      (sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr hb)).2 (Nat.cast_lt.mpr hab))).ne'
    field_simp [hp_pos.ne', hn_ne, h1mp]
    ring
  exact not_inv_isBigO_inv_sq hb (by positivity) hlin

/-- Disproof of the literal `eq:approximation_of_h(u)` formula at `p = 1 / 2`
(`a = 1, b = 2`, `n = 2 * m`, `k = m`). -/
theorem not_betaDiffEntropy_paper_approx_half :
    ¬ ((fun m : ℕ ↦
        betaDiffEntropy (m : ℝ) ((2 * m + 1 - m : ℕ) : ℝ) -
          (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (1 / 2 : ℝ) * (1 - 1 / 2) /
            ((2 * m : ℕ) : ℝ)) -
          ((1 / (1 / 2 : ℝ) + 1 / (1 - (1 / 2 : ℝ)) - 4) / (6 * ((2 * m : ℕ) : ℝ)) +
            1 / (12 * ((2 * m : ℕ) : ℝ) ^ 2))) =O[atTop]
        (fun m : ℕ ↦ 1 / ((2 * m : ℕ) : ℝ) ^ 3)) := by
  have h := not_betaDiffEntropy_paper_approx_rational (a := 1) (b := 2) zero_lt_one (by decide)
  refine fun hhalf ↦ h ?_
  refine hhalf.congr' ?_ ?_
  · filter_upwards with m
    dsimp only
    rw [mul_one, mul_comm m 2]
    norm_num
  · filter_upwards with m
    rw [mul_comm m 2]

/-- Disproof of the claimed `O(1 / n ^ 2)` convergence rate at `p = 1 / 2`: the leading
discrepancy `h(U_{(m)}) - (1 / 2) * log (2 * π * e * (1 / 4) / (2 * m))` is `-1 / (2 * m) +
O(1 / m ^ 2)`, so it is not `O(1 / (2 * m) ^ 2)`. -/
theorem not_betaDiffEntropy_sub_gaussian_isBigO_sq_half :
    ¬ ((fun m : ℕ ↦
        betaDiffEntropy (m : ℝ) ((2 * m + 1 - m : ℕ) : ℝ) -
          (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (1 / 2 : ℝ) * (1 - 1 / 2) /
            ((2 * m : ℕ) : ℝ))) =O[atTop]
        (fun m : ℕ ↦ 1 / ((2 * m : ℕ) : ℝ) ^ 2)) := by
  intro hsq
  have hrep := betaDiffEntropy_asymptotic_repaired (a := 1) (b := 2) zero_lt_one (by decide)
  have hrep2 := hrep.trans (isBigO_one_div_pow_ge (by decide : 2 ≤ 3) (by
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact Nat.one_le_cast.mpr (by omega)))
  have hrep_rew : (fun m : ℕ ↦
      betaDiffEntropy (m : ℝ) ((2 * m + 1 - m : ℕ) : ℝ) -
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (1 / 2 : ℝ) * (1 - 1 / 2) /
          ((2 * m : ℕ) : ℝ)) +
        1 / ((2 * m : ℕ) : ℝ) + 1 / (4 * ((2 * m : ℕ) : ℝ) ^ 2)) =O[atTop]
      (fun m : ℕ ↦ 1 / ((2 * m : ℕ) : ℝ) ^ 2) := by
    refine hrep2.congr' ?_ ?_
    · filter_upwards with m
      dsimp only
      rw [mul_one, mul_comm m 2]
      norm_num
      ring
    · filter_upwards with m
      rw [mul_comm m 2]
  have hquad : (fun m : ℕ ↦ 1 / (4 * ((2 * m : ℕ) : ℝ) ^ 2)) =O[atTop]
      (fun m : ℕ ↦ 1 / ((2 * m : ℕ) : ℝ) ^ 2) :=
    (isBigO_const_mul_div (1 / 4) (fun m : ℕ ↦ 1 / ((2 * m : ℕ) : ℝ) ^ 2)).congr_left
      fun m ↦ by ring
  have hinv : (fun m : ℕ ↦ (1 : ℝ) / ((2 * m : ℕ) : ℝ)) =O[atTop]
      (fun m : ℕ ↦ 1 / ((2 * m : ℕ) : ℝ) ^ 2) := by
    refine ((hrep_rew.sub hsq).sub hquad).congr' ?_ EventuallyEq.rfl
    filter_upwards with m
    ring
  have hnot := not_inv_isBigO_inv_sq (b := 2) (by decide) one_ne_zero
  refine hnot (hinv.congr' ?_ ?_) <;> filter_upwards with m <;> rw [mul_comm m 2]

/-! ### 5. Convergence Rate `K₁ = O(1 / n)` -/

private theorem entropyAuxT_asymptotic_inv :
    (fun k : ℕ ↦ entropyAuxT k -
      ((1 / 2 : ℝ) * Real.log (2 * Real.pi * (k : ℝ) / Real.exp 1) -
        (1 + Real.eulerMascheroniConstant) * (k : ℝ))) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  have hcube : (fun k : ℕ ↦ 1 / (k : ℝ) ^ 3) =O[atTop] (fun k : ℕ ↦ 1 / (k : ℝ)) := by
    simpa only [pow_one] using isBigO_one_div_pow_ge (by decide : 1 ≤ 3) (by
      filter_upwards [eventually_ge_atTop 1] with k hk
      exact Nat.one_le_cast.mpr hk)
  have hinv6 : (fun k : ℕ ↦ 1 / (6 * (k : ℝ))) =O[atTop] (fun k : ℕ ↦ 1 / (k : ℝ)) :=
    (isBigO_const_mul_div (1 / 6) (fun k : ℕ ↦ 1 / (k : ℝ))).congr_left fun k ↦ by ring
  refine ((entropyAuxT_asymptotic.trans hcube).add hinv6).congr' ?_ EventuallyEq.rfl
  filter_upwards with k
  ring

private lemma abs_log_one_add_le_two_mul {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x)| ≤ 2 * |x| := by
  have hx_bounds := abs_le.mp hx
  have h1x : 0 < 1 + x := by linarith
  have hup : Real.log (1 + x) ≤ 2 * |x| := by
    have h1 := Real.log_le_sub_one_of_pos h1x
    have h2 : x ≤ |x| := le_abs_self x
    have h3 : 0 ≤ |x| := abs_nonneg x
    linarith
  have hlo : -(2 * |x|) ≤ Real.log (1 + x) := by
    have h1 := Real.one_sub_inv_le_log_of_pos h1x
    have hid : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [h1x.ne']; ring
    rw [hid] at h1
    have hfrac : -(2 * |x|) ≤ x / (1 + x) := by
      rw [le_div_iff₀ h1x]
      rcases le_or_gt 0 x with hxp | hxn
      · rw [abs_of_nonneg hxp]; nlinarith
      · rw [abs_of_neg hxn]; nlinarith
    linarith
  exact abs_le.mpr ⟨hlo, hup⟩

/-- General `K₁ = O(1 / n)` bound for any index sequence `k n` staying within a bounded additive
offset of `n * p` (`0 < p < 1`). -/
theorem klGapK1_isBigO_of_bounded_offset {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {k : ℕ → ℕ} {C : ℝ} (hk : ∀ᶠ n in atTop, |(k n : ℝ) - (n : ℝ) * p| ≤ C) :
    (fun n : ℕ ↦ klGapK1 n (k n) p) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  set δ : ℝ := min p (1 - p) / 2
  have hδ : 0 < δ := by have h1p : 0 < 1 - p := sub_pos.mpr hp1; positivity
  have hδ_le_p : 2 * δ ≤ p := by dsimp [δ]; linarith [min_le_left p (1 - p)]
  have hδ_le_1p : 2 * δ ≤ 1 - p := by dsimp [δ]; linarith [min_le_right p (1 - p)]
  have hev : ∀ᶠ n : ℕ in atTop,
      2 ≤ k n ∧ k n + 1 ≤ n ∧
      δ * (n : ℝ) ≤ ((k n - 1 : ℕ) : ℝ) ∧ δ * (n : ℝ) ≤ ((n - k n : ℕ) : ℝ) ∧
      |(k n : ℝ) - (n : ℝ) * p| ≤ C ∧
      |((k n - 1 : ℕ) : ℝ) / ((n : ℝ) * p) - 1| ≤ 1 / 2 ∧
      |((n - k n : ℕ) : ℝ) / ((n : ℝ) * (1 - p)) - 1| ≤ 1 / 2 := by
    set B : ℝ := max (2 / δ) (max (2 * (C + 1) / δ) (max (2 * (C + 1) / p) (2 * C / (1 - p))))
    filter_upwards [hk, eventually_ge_atTop (Nat.ceil B + 2)] with n hkn hn
    have hn_ge : B ≤ (n : ℝ) :=
      (Nat.le_ceil B).trans (by exact_mod_cast (by omega : Nat.ceil B ≤ n))
    have hn1 : 2 / δ ≤ (n : ℝ) := le_trans (le_max_left _ _) hn_ge
    have hn2 : 2 * (C + 1) / δ ≤ (n : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge
    have hn3 : 2 * (C + 1) / p ≤ (n : ℝ) := le_trans (le_trans
      (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hn_ge
    have hn4 : 2 * C / (1 - p) ≤ (n : ℝ) := le_trans (le_trans
      (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hn_ge
    have hnd2 : 2 ≤ δ * (n : ℝ) := by linarith [(div_le_iff₀ hδ).mp hn1]
    have hC1_nd : C + 1 ≤ δ * (n : ℝ) / 2 := by linarith [(div_le_iff₀ hδ).mp hn2]
    have habs := abs_le.mp hkn
    have hk_low : 1 + δ * (n : ℝ) ≤ (k n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hδ_le_p (Nat.cast_nonneg n); linarith
    have hk_ge2 : 2 ≤ k n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (k n : ℝ))
    have hnk_low : 1 + δ * (n : ℝ) ≤ (n : ℝ) - (k n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hδ_le_1p (Nat.cast_nonneg n); linarith
    have hk_add1 : k n + 1 ≤ n := by exact_mod_cast (by linarith : (k n : ℝ) + 1 ≤ (n : ℝ))
    have hkm1_cast : ((k n - 1 : ℕ) : ℝ) = (k n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k n), Nat.cast_one]
    have hnk_cast : ((n - k n : ℕ) : ℝ) = (n : ℝ) - (k n : ℝ) := Nat.cast_sub (by omega)
    have hn_pos : (0 : ℝ) < n := by linarith
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hratio1 : |((k n - 1 : ℕ) : ℝ) / ((n : ℝ) * p) - 1| ≤ 1 / 2 := by
      rw [hkm1_cast, show ((k n : ℝ) - 1) / ((n : ℝ) * p) - 1 =
        ((k n : ℝ) - (n : ℝ) * p - 1) / ((n : ℝ) * p) by field_simp [hn_pos.ne', hp0.ne']; ring,
        abs_div, abs_of_pos (mul_pos hn_pos hp0), div_le_iff₀ (mul_pos hn_pos hp0)]
      have hnum : |(k n : ℝ) - (n : ℝ) * p - 1| ≤ C + 1 :=
        (abs_sub _ _).trans (by norm_num; exact hkn)
      have hden : 2 * (C + 1) ≤ (n : ℝ) * p := (div_le_iff₀ hp0).mp hn3
      linarith
    have hratio2 : |((n - k n : ℕ) : ℝ) / ((n : ℝ) * (1 - p)) - 1| ≤ 1 / 2 := by
      rw [hnk_cast, show ((n : ℝ) - (k n : ℝ)) / ((n : ℝ) * (1 - p)) - 1 =
        ((n : ℝ) * p - (k n : ℝ)) / ((n : ℝ) * (1 - p)) by field_simp [hn_pos.ne', h1p.ne']; ring,
        abs_div, abs_of_pos (mul_pos hn_pos h1p), div_le_iff₀ (mul_pos hn_pos h1p), abs_sub_comm]
      have hden : 2 * C ≤ (n : ℝ) * (1 - p) := (div_le_iff₀ h1p).mp hn4
      linarith
    refine ⟨hk_ge2, hk_add1, ?_, ?_, hkn, hratio1, hratio2⟩
    · rw [hkm1_cast]; linarith
    · rw [hnk_cast]; linarith
  have ht_km1 := tendsto_of_mul_le hδ (hev.mono fun n hn ↦ hn.2.2.1)
  have ht_nmk := tendsto_of_mul_le hδ (hev.mono fun n hn ↦ hn.2.2.2.1)
  have hpos_n : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n :=
    eventually_ge_atTop 1 |>.mono fun n hn ↦ Nat.cast_pos.mpr hn
  have hkm1_scale :
      (fun n : ℕ ↦ 1 / ((k n - 1 : ℕ) : ℝ)) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    simpa only [pow_one] using isBigO_one_div_pow_of_le hδ (hev.mono fun _ h ↦ h.2.2.1) hpos_n 1
  have hnmk_scale :
      (fun n : ℕ ↦ 1 / ((n - k n : ℕ) : ℝ)) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    simpa only [pow_one] using isBigO_one_div_pow_of_le hδ (hev.mono fun _ h ↦ h.2.2.2.1) hpos_n 1
  have h1 := (entropyAuxT_asymptotic_inv.comp_tendsto ht_km1).trans hkm1_scale
  have h2 := (entropyAuxT_asymptotic_inv.comp_tendsto ht_nmk).trans hnmk_scale
  have h4 : (fun n : ℕ ↦ (harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    have hbase := Real.isBigO_harmonic_sub_log_sub_eulerMascheroni_sub_half_div.trans
      (isBigO_one_div_pow_ge (by decide : 1 ≤ 2) (eventually_ge_atTop 1 |>.mono fun n hn ↦
        Nat.one_le_cast.mpr hn) |>.congr_right fun n ↦ by rw [pow_one])
    have hhalf : (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) :=
      (isBigO_const_mul_div (1 / 2) (fun n : ℕ ↦ 1 / (n : ℝ))).congr_left fun n ↦ by ring
    exact (hbase.add hhalf).congr' (Eventually.of_forall fun n ↦ by ring) EventuallyEq.rfl
  have hbeta_asymp : (fun n : ℕ ↦ betaDiffEntropy (k n : ℝ) ((n + 1 - k n : ℕ) : ℝ) -
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * ((k n - 1 : ℕ) : ℝ) *
        ((n - k n : ℕ) : ℝ) / (n : ℝ) ^ 3)) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    refine (((h1.add h2).sub entropyAuxT_asymptotic_inv).sub h4).congr' ?_ EventuallyEq.rfl
    filter_upwards [hev, eventually_ge_atTop 1] with n ⟨hk2, hkn1, hkm1d, hnmkd, _⟩ hn1
    have hk1 : 1 ≤ k n := by omega
    have hkn : k n ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hkm1_pos : (0 : ℝ) < ((k n - 1 : ℕ) : ℝ) := lt_of_lt_of_le (mul_pos hδ hn_pos) hkm1d
    have hnmk_pos : (0 : ℝ) < ((n - k n : ℕ) : ℝ) := lt_of_lt_of_le (mul_pos hδ hn_pos) hnmkd
    have hkm1_cast : ((k n - 1 : ℕ) : ℝ) = (k n : ℝ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    have hnk_cast : ((n - k n : ℕ) : ℝ) = (n : ℝ) - (k n : ℝ) := Nat.cast_sub hkn
    have hlog_eq := log_beta_approx_comb hkm1_pos hnmk_pos hn_pos
    have hlin : -((1 + Real.eulerMascheroniConstant) * ((k n - 1 : ℕ) : ℝ)) -
        (1 + Real.eulerMascheroniConstant) * ((n - k n : ℕ) : ℝ) +
        (1 + Real.eulerMascheroniConstant) * (n : ℝ) - Real.eulerMascheroniConstant = 1 := by
      rw [hkm1_cast, hnk_cast]; ring
    dsimp only [Function.comp_apply]
    rw [betaDiffEntropy_eq_entropyAuxT hk1 hkn]
    linarith [hlog_eq, hlin]
  have hlog_err : (fun n : ℕ ↦
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * p * (1 - p) / (n : ℝ)) -
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * ((k n - 1 : ℕ) : ℝ) *
        ((n - k n : ℕ) : ℝ) / (n : ℝ) ^ 3)) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    refine IsBigO.of_bound ((C + 1) / p + C / (1 - p)) ?_
    filter_upwards [hev, eventually_ge_atTop 1] with
      n ⟨hk2, hkn1, hkm1d, hnmkd, hknb, hr1, hr2⟩ hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hkm1_pos : (0 : ℝ) < ((k n - 1 : ℕ) : ℝ) := lt_of_lt_of_le (mul_pos hδ hn_pos) hkm1d
    have hnmk_pos : (0 : ℝ) < ((n - k n : ℕ) : ℝ) := lt_of_lt_of_le (mul_pos hδ hn_pos) hnmkd
    have hprod :
        2 * Real.pi * Real.exp 1 * ((k n - 1 : ℕ) : ℝ) * ((n - k n : ℕ) : ℝ) / (n : ℝ) ^ 3 =
        (2 * Real.pi * Real.exp 1 * p * (1 - p) / (n : ℝ)) *
          ((((k n - 1 : ℕ) : ℝ) / ((n : ℝ) * p)) *
            (((n - k n : ℕ) : ℝ) / ((n : ℝ) * (1 - p)))) := by
      field_simp [hn_pos.ne', hp0.ne', h1p.ne']
    have hdiff :
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * p * (1 - p) / (n : ℝ)) -
          (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * ((k n - 1 : ℕ) : ℝ) *
            ((n - k n : ℕ) : ℝ) / (n : ℝ) ^ 3) =
        -(1 / 2 : ℝ) * (Real.log (1 + (((k n - 1 : ℕ) : ℝ) / ((n : ℝ) * p) - 1)) +
          Real.log (1 + (((n - k n : ℕ) : ℝ) / ((n : ℝ) * (1 - p)) - 1))) := by
      have ha1 : 0 < 2 * Real.pi * Real.exp 1 * p * (1 - p) / (n : ℝ) := by positivity
      have ha2 : 0 < ((k n - 1 : ℕ) : ℝ) / ((n : ℝ) * p) := by positivity
      have ha3 : 0 < ((n - k n : ℕ) : ℝ) / ((n : ℝ) * (1 - p)) := by positivity
      rw [hprod, Real.log_mul ha1.ne' (mul_pos ha2 ha3).ne', Real.log_mul ha2.ne' ha3.ne']
      simp only [add_sub_cancel]; ring
    have hkm1_cast : ((k n - 1 : ℕ) : ℝ) = (k n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k n), Nat.cast_one]
    have hnk_cast : ((n - k n : ℕ) : ℝ) = (n : ℝ) - (k n : ℝ) := Nat.cast_sub (by omega)
    have hb1 : |Real.log (1 + (((k n - 1 : ℕ) : ℝ) / ((n : ℝ) * p) - 1))| ≤
        2 * ((C + 1) / p) * (1 / (n : ℝ)) := by
      refine (abs_log_one_add_le_two_mul hr1).trans ?_
      rw [hkm1_cast, show ((k n : ℝ) - 1) / ((n : ℝ) * p) - 1 =
        ((k n : ℝ) - (n : ℝ) * p - 1) / ((n : ℝ) * p) by field_simp [hn_pos.ne', hp0.ne']; ring,
        abs_div, abs_of_pos (mul_pos hn_pos hp0)]
      have hnum : |(k n : ℝ) - (n : ℝ) * p - 1| ≤ C + 1 :=
        (abs_sub _ _).trans (by norm_num; exact hknb)
      calc 2 * (|(k n : ℝ) - (n : ℝ) * p - 1| / ((n : ℝ) * p))
          ≤ 2 * ((C + 1) / ((n : ℝ) * p)) := by gcongr
        _ = 2 * ((C + 1) / p) * (1 / (n : ℝ)) := by ring
    have hb2 : |Real.log (1 + (((n - k n : ℕ) : ℝ) / ((n : ℝ) * (1 - p)) - 1))| ≤
        2 * (C / (1 - p)) * (1 / (n : ℝ)) := by
      refine (abs_log_one_add_le_two_mul hr2).trans ?_
      rw [hnk_cast, show ((n : ℝ) - (k n : ℝ)) / ((n : ℝ) * (1 - p)) - 1 =
        ((n : ℝ) * p - (k n : ℝ)) / ((n : ℝ) * (1 - p)) by field_simp [hn_pos.ne', h1p.ne']; ring,
        abs_div, abs_of_pos (mul_pos hn_pos h1p), abs_sub_comm]
      calc 2 * (|(k n : ℝ) - (n : ℝ) * p| / ((n : ℝ) * (1 - p)))
          ≤ 2 * (C / ((n : ℝ) * (1 - p))) := by gcongr
        _ = 2 * (C / (1 - p)) * (1 / (n : ℝ)) := by field_simp [hn_pos.ne', h1p.ne']
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show |1 / (n : ℝ)| = 1 / (n : ℝ) from abs_of_pos (by positivity), hdiff, abs_mul,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |Real.log (1 + (((k n - 1 : ℕ) : ℝ) / ((n : ℝ) * p) - 1)) +
          Real.log (1 + (((n - k n : ℕ) : ℝ) / ((n : ℝ) * (1 - p)) - 1))|
        ≤ (1 / 2 : ℝ) * (|Real.log (1 + (((k n - 1 : ℕ) : ℝ) / ((n : ℝ) * p) - 1))| +
            |Real.log (1 + (((n - k n : ℕ) : ℝ) / ((n : ℝ) * (1 - p)) - 1))|) := by
          gcongr; exact abs_add_le _ _
      _ ≤ (1 / 2 : ℝ) * (2 * ((C + 1) / p) * (1 / (n : ℝ)) +
            2 * (C / (1 - p)) * (1 / (n : ℝ))) := by gcongr
      _ = ((C + 1) / p + C / (1 - p)) * (1 / (n : ℝ)) := by ring
  refine (hlog_err.sub hbeta_asymp).congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  rw [klGapK1_def]
  ring

/-- `K₁ = O(1 / n)` for the floor quantile index `k n = ⌊n * p⌋₊` (`0 < p < 1`). -/
theorem klGapK1_isBigO_floor {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (fun n : ℕ ↦ klGapK1 n ⌊(n : ℝ) * p⌋₊ p) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  refine klGapK1_isBigO_of_bounded_offset hp0 hp1 (C := 1) ?_
  filter_upwards with n
  have hnonneg : 0 ≤ (n : ℝ) * p := mul_nonneg (Nat.cast_nonneg n) hp0.le
  have hle : (⌊(n : ℝ) * p⌋₊ : ℝ) ≤ (n : ℝ) * p := Nat.floor_le hnonneg
  have hlt : (n : ℝ) * p < (⌊(n : ℝ) * p⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- `K₁ = O(1 / n)` along exact rational subsequences `n = m * b`, `k = m * a` (`0 < a < b`). -/
theorem klGapK1_isBigO_rational {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    (fun m : ℕ ↦ klGapK1 (m * b) (m * a) ((a : ℝ) / (b : ℝ))) =O[atTop]
      (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ)) := by
  have hb : 0 < b := lt_trans ha hab
  have hp0 : (0 : ℝ) < (a : ℝ) / (b : ℝ) := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
  have hp1 : (a : ℝ) / (b : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr hb)).2 (Nat.cast_lt.mpr hab)
  have ht : Tendsto (fun m : ℕ ↦ m * b) atTop atTop :=
    tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun m hm ↦ le_trans hm (Nat.le_mul_of_pos_right m hb)⟩
  have hfl := (klGapK1_isBigO_floor hp0 hp1).comp_tendsto ht
  refine hfl.congr' ?_ EventuallyEq.rfl
  filter_upwards with m
  have heq : ((m * b : ℕ) : ℝ) * ((a : ℝ) / (b : ℝ)) = ((m * a : ℕ) : ℝ) := by
    push_cast
    have hbne : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
    field_simp [hbne]
  dsimp only [Function.comp_apply]
  rw [heq, Nat.floor_natCast]

end Papers.arxiv_2205_04621
