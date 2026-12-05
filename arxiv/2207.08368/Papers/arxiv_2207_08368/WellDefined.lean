/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Xu, Shanli Ye, Zhihui Zhou, "A
   Derivative-Hilbert operator Acting on Dirichlet spaces", arXiv:2207.08368,
   https://arxiv.org/abs/2207.08368. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08368.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Well-Definedness of the Derivative-Hilbert Operator

This module proves Theorem 2.1 (well-definedness of $\mathcal{DH}_\mu$ on $\mathcal{D}_\alpha$
under the moment-decay condition $\mu_n = O(n^{-(\alpha/2 + \varepsilon)})$), establishes the
power-series representation and the identity $\mathcal{DH}_\mu(f)(z) = (z\mathcal{H}_\mu(f)(z))'$
on the unit disc $\mathbb{D}$, and proves shifted $O(\cdot)$ / $o(\cdot)$ moment equivalences.
Carleson-to-moment bounds live in `Papers.arxiv_2207_08368.CarlesonMoments`.

## Main declarations

* `Papers.arxiv_2207_08368.moment_isBigO_iff_forall_le_add_one`,
  `Papers.arxiv_2207_08368.moment_isBigO_iff_forall_le_add_two`,
  `Papers.arxiv_2207_08368.moment_isLittleO_iff_add_two`,
  `Papers.arxiv_2207_08368.satisfiesMomentDecay_of_moment_isBigO`: shifted asymptotic
  characterizations of moment decay.
* `Papers.arxiv_2207_08368.hankelCoeff_bound_of_satisfiesMomentDecay`,
  `Papers.arxiv_2207_08368.hasFPowerSeriesOnBall_derivHilbertOpFun`,
  `Papers.arxiv_2207_08368.derivHilbert_wellDefined`,
  `Papers.arxiv_2207_08368.coeff_eq_derivHilbertCoeff_of_eqOn_ball`,
  `Papers.arxiv_2207_08368.derivHilbertOpFun_eq_deriv_mul_hankelOpFun`: Theorem 2.1, power-series
  uniqueness, and the derivative-Hilbert relation on $\mathbb{D}$.

## Source correspondence

In `main.tex` (`arXiv:2207.08368`):
- Section 1 (`main.tex:72`): derivative relation
  $\mathcal{DH}_\mu(f)(z) = (z\mathcal{H}_\mu(f)(z))'$.
- Section 2 (`main.tex:107-121`): Theorem 2.1.

## References

* Y. Xu, S. Ye, and Z. Zhou, *A Derivative-Hilbert operator Acting on Dirichlet spaces*,
  arXiv:2207.08368.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2207_08368

/-! ### Section 1: Shifted Moment Asymptotics -/

private lemma rpow_add_const_isEquivalent {c s : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ ((n : ℝ) + c) ^ (-s)) ~[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-s)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + c / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hdiv
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (-s)) 1 :=
      Real.continuousAt_rpow_const 1 (-s) (Or.inl one_ne_zero)
    have hpow : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + c / (n : ℝ)) ^ (-s)) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.one_rpow] using (hcont.tendsto.comp hdiv)
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    dsimp only [Pi.div_apply]
    rw [← Real.div_rpow (by positivity) hn0.le, add_div, div_self hn0.ne']
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact (Real.rpow_pos_of_pos hn0 (-s)).ne'

private lemma moment_isBigO_iff_forall_le_add_const {μ : Measure ℝ} [IsFiniteMeasure μ]
    {s c : ℝ} (hc : 0 < c) :
    ((fun n : ℕ ↦ moment μ n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-s)) ↔
      ∃ C > 0, ∀ n : ℕ,
        ∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (t ^ n) ∂μ ≤
          ENNReal.ofReal (C * ((n : ℝ) + c) ^ (-s)) := by
  have heq := rpow_add_const_isEquivalent (c := c) (s := s) hc
  constructor
  · intro hO
    have hO' : (fun n : ℕ ↦ moment μ n) =O[atTop] fun n : ℕ ↦ ((n : ℝ) + c) ^ (-s) :=
      hO.trans heq.symm.isBigO
    rw [Asymptotics.isBigO_iff] at hO'
    obtain ⟨C₀, hC₀⟩ := hO'
    rw [Filter.eventually_atTop] at hC₀
    obtain ⟨N, hN⟩ := hC₀
    let S : ℝ := ∑ k ∈ Finset.range N, moment μ k / ((k : ℝ) + c) ^ (-s)
    let C : ℝ := max 1 (max C₀ S)
    have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨C, hCpos, fun n ↦ ?_⟩
    have hpos : 0 < ((n : ℝ) + c) ^ (-s) := Real.rpow_pos_of_pos (by positivity) (-s)
    have hmom : moment μ n ≤ C * ((n : ℝ) + c) ^ (-s) := by
      by_cases hn : N ≤ n
      · have hle := hN n hn
        rw [Real.norm_of_nonneg (moment_nonneg μ n), Real.norm_of_nonneg hpos.le] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right
          ((le_max_left C₀ S).trans (le_max_right 1 _)) hpos.le)
      · push Not at hn
        have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hn
        have hterm : moment μ n / ((n : ℝ) + c) ^ (-s) ≤ S :=
          Finset.single_le_sum (f := fun k ↦ moment μ k / ((k : ℝ) + c) ^ (-s))
            (fun k _ ↦ div_nonneg (moment_nonneg μ k)
              (Real.rpow_nonneg (add_nonneg (Nat.cast_nonneg k) hc.le) (-s))) hmem
        have hleC : moment μ n / ((n : ℝ) + c) ^ (-s) ≤ C :=
          hterm.trans ((le_max_right C₀ S).trans (le_max_right 1 _))
        exact (div_le_iff₀ hpos).mp hleC
    rw [lintegral_pow_Ico_eq_ofReal_moment μ n]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCpos.le hpos.le)).mpr hmom
  · rintro ⟨C, hC, hle⟩
    have hO' : (fun n : ℕ ↦ moment μ n) =O[atTop] fun n : ℕ ↦ ((n : ℝ) + c) ^ (-s) := by
      refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun n ↦ ?_)
      have hpos : 0 ≤ ((n : ℝ) + c) ^ (-s) := Real.rpow_nonneg (by positivity) (-s)
      have hle' := hle n
      rw [lintegral_pow_Ico_eq_ofReal_moment μ n,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le hpos)] at hle'
      rw [Real.norm_of_nonneg (moment_nonneg μ n), Real.norm_of_nonneg hpos]
      exact hle'
    exact hO'.trans heq.isBigO

/-- Moment decay $\mu_n = O(n^{-s})$ is equivalent to the uniform `ℝ≥0∞` integral bound
$\int_{[0, 1)} t^n\,d\mu(t) \le C (n + 1)^{-s}$ for all $n \ge 0$. -/
theorem moment_isBigO_iff_forall_le_add_one {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ} :
    ((fun n : ℕ ↦ moment μ n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-s)) ↔
      ∃ C > 0, ∀ n : ℕ,
        ∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (t ^ n) ∂μ ≤
          ENNReal.ofReal (C * ((n : ℝ) + 1) ^ (-s)) :=
  moment_isBigO_iff_forall_le_add_const zero_lt_one

/-- Moment decay $\mu_n = O(n^{-s})$ is equivalent to the uniform `ℝ≥0∞` integral bound
$\int_{[0, 1)} t^n\,d\mu(t) \le C (n + 2)^{-s}$ for all $n \ge 0$. -/
theorem moment_isBigO_iff_forall_le_add_two {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ} :
    ((fun n : ℕ ↦ moment μ n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-s)) ↔
      ∃ C > 0, ∀ n : ℕ,
        ∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (t ^ n) ∂μ ≤
          ENNReal.ofReal (C * ((n : ℝ) + 2) ^ (-s)) :=
  moment_isBigO_iff_forall_le_add_const zero_lt_two

/-- Vanishing moment decay $\mu_n = o(n^{-s})$ is equivalent to the shifted `ℝ≥0∞` integral bound
$\int_{[0, 1)} t^n\,d\mu(t) \le \varepsilon (n + 2)^{-s}$ eventually for every $\varepsilon > 0$. -/
theorem moment_isLittleO_iff_add_two {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ} :
    ((fun n : ℕ ↦ moment μ n) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-s)) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (t ^ n) ∂μ ≤
          ENNReal.ofReal (ε * ((n : ℝ) + 2) ^ (-s)) := by
  have heq := rpow_add_const_isEquivalent (c := 2) (s := s) zero_lt_two
  have hiff : ((fun n : ℕ ↦ moment μ n) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-s)) ↔
      ((fun n : ℕ ↦ moment μ n) =o[atTop] fun n : ℕ ↦ ((n : ℝ) + 2) ^ (-s)) :=
    ⟨fun h ↦ h.trans_isBigO heq.symm.isBigO, fun h ↦ h.trans_isBigO heq.isBigO⟩
  rw [hiff, Asymptotics.isLittleO_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle := hN n hn
    have hpos : 0 ≤ ((n : ℝ) + 2) ^ (-s) := Real.rpow_nonneg (by positivity) (-s)
    rw [Real.norm_of_nonneg (moment_nonneg μ n), Real.norm_of_nonneg hpos] at hle
    rw [lintegral_pow_Ico_eq_ofReal_moment μ n]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hε.le hpos)).mpr hle
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hpos : 0 ≤ ((n : ℝ) + 2) ^ (-s) := Real.rpow_nonneg (by positivity) (-s)
    have hle := hN n hn
    rw [lintegral_pow_Ico_eq_ofReal_moment μ n,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hε.le hpos)] at hle
    rw [Real.norm_of_nonneg (moment_nonneg μ n), Real.norm_of_nonneg hpos]
    exact hle

/-- For $\beta < 4$, the moment decay $\mu_n = O(n^{-(2 - (\beta - \alpha)/2)})$ implies the
standing well-definedness condition `SatisfiesMomentDecay μ α` with $\varepsilon = 2 - \beta / 2$.
-/
theorem satisfiesMomentDecay_of_moment_isBigO {μ : Measure ℝ} [IsFiniteMeasure μ]
    {α β : ℝ} (hβ : β < 4)
    (hμ : (fun n : ℕ ↦ moment μ n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(2 - (β - α) / 2))) :
    SatisfiesMomentDecay μ α := by
  rw [satisfiesMomentDecay_iff]
  refine ⟨2 - β / 2, by linarith, ?_⟩
  have hexp : -(α / 2 + (2 - β / 2)) = -(2 - (β - α) / 2) := by ring
  simpa only [hexp] using hμ

/-! ### Section 2: Theorem 2.1 — Well-Definedness and Power-Series Representation -/

private lemma summable_add_one_rpow {p : ℝ} (hp : p < -1) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ p) := by
  have h0 : Summable (fun k : ℕ ↦ (k : ℝ) ^ p) := Real.summable_nat_rpow.mpr hp
  have h1 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ p) := (summable_nat_add_iff 1).mpr h0
  exact h1.congr fun k ↦ by push_cast; rfl

private lemma summable_mul_and_tsum_le_sqrt {a b : ℕ → ℝ}
    (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k)
    (ha : Summable (fun k ↦ a k ^ 2)) (hb : Summable (fun k ↦ b k ^ 2)) :
    Summable (fun k ↦ a k * b k) ∧
      ∑' k, a k * b k ≤ Real.sqrt (∑' k, a k ^ 2) * Real.sqrt (∑' k, b k ^ 2) := by
  have hsum : Summable (fun k ↦ a k * b k) := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (ha0 k) (hb0 k)) (fun k ↦ ?_)
      ((ha.add hb).div_const 2)
    nlinarith [sq_nonneg (a k - b k)]
  refine ⟨hsum, ?_⟩
  refine hsum.tsum_le_of_sum_le fun s ↦ ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hsumA : ∑ k ∈ s, a k ^ 2 ≤ ∑' k, a k ^ 2 :=
    ha.sum_le_tsum s (fun k _ ↦ sq_nonneg (a k))
  have hsumB : ∑ k ∈ s, b k ^ 2 ≤ ∑' k, b k ^ 2 :=
    hb.sum_le_tsum s (fun k _ ↦ sq_nonneg (b k))
  have hA0 : 0 ≤ ∑ k ∈ s, a k ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg (a k)
  have hB0 : 0 ≤ ∑' k, b k ^ 2 := tsum_nonneg fun k ↦ sq_nonneg (b k)
  have hsq : (∑ k ∈ s, a k * b k) ^ 2 ≤ (∑' k, a k ^ 2) * (∑' k, b k ^ 2) :=
    hcs.trans (mul_le_mul hsumA hsumB (Finset.sum_nonneg fun k _ ↦ sq_nonneg (b k))
      (tsum_nonneg fun k ↦ sq_nonneg (a k)))
  have hsqrt := Real.le_sqrt_of_sq_le hsq
  rwa [Real.sqrt_mul (tsum_nonneg fun k ↦ sq_nonneg (a k))] at hsqrt

private lemma rpow_half_sq_wd (x : ℝ) (hx : 0 ≤ x) (r : ℝ) : (x ^ (r / 2)) ^ 2 = x ^ r := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx]
  congr 1
  ring

/-- Uniform $\ell^1$ Hankel-series bound under the moment-decay condition `SatisfiesMomentDecay`:
there exists $M > 0$ such that for every $f \in \mathcal{D}_\alpha$ and every $n \in \mathbb{N}$,
the series $\sum_{k=0}^\infty |\mu_{n,k} a_k|$ converges with sum at most
$M \|f\|_{\mathcal{D}_\alpha}$. -/
theorem hankelCoeff_bound_of_satisfiesMomentDecay {μ : Measure ℝ} [IsFiniteMeasure μ]
    {α : ℝ} (hμ : SatisfiesMomentDecay μ α) :
    ∃ M > 0, ∀ f : DirichletSpace α, ∀ n : ℕ,
      Summable (fun k : ℕ ↦ ‖(hankelEntry μ n k : ℂ) * f.coeff k‖) ∧
      ∑' k : ℕ, ‖(hankelEntry μ n k : ℂ) * f.coeff k‖ ≤ M * ‖f‖ := by
  have hexists : ∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧ Summable c ∧
      ∀ n k : ℕ, (moment μ (n + k)) ^ 2 * ((k : ℝ) + 1) ^ (α - 1) ≤ c k := by
    by_cases hα : α < 0
    · refine ⟨fun k ↦ (μ.real (Set.Ico (0 : ℝ) 1)) ^ 2 * ((k : ℝ) + 1) ^ (α - 1),
        fun k ↦ by positivity,
        (summable_add_one_rpow (by linarith)).mul_left _, fun n k ↦ ?_⟩
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
      exact pow_le_pow_left₀ (moment_nonneg μ (n + k)) (moment_le_measure_real μ (n + k)) 2
    · push Not at hα
      rw [satisfiesMomentDecay_iff] at hμ
      obtain ⟨ε, hε, hO⟩ := hμ
      obtain ⟨C, hC, hle⟩ := moment_isBigO_iff_forall_le_add_one.mp hO
      refine ⟨fun k ↦ C ^ 2 * ((k : ℝ) + 1) ^ (-(1 + 2 * ε)),
        fun k ↦ by positivity,
        (summable_add_one_rpow (by linarith)).mul_left _, fun n k ↦ ?_⟩
      have hmom : moment μ (n + k) ≤ C * ((k : ℝ) + 1) ^ (-(α / 2 + ε)) := by
        have h1' := hle (n + k)
        have h1 : moment μ (n + k) ≤ C * (((n + k : ℕ) : ℝ) + 1) ^ (-(α / 2 + ε)) := by
          rw [lintegral_pow_Ico_eq_ofReal_moment μ (n + k), ENNReal.ofReal_le_ofReal_iff
            (mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _))] at h1'
          exact h1'
        have hbase : (k : ℝ) + 1 ≤ ((n + k : ℕ) : ℝ) + 1 := by
          push_cast; linarith
        have hpow : (((n + k : ℕ) : ℝ) + 1) ^ (-(α / 2 + ε)) ≤
            ((k : ℝ) + 1) ^ (-(α / 2 + ε)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity)
            (Real.rpow_le_rpow (by positivity) hbase (by linarith))
        exact h1.trans (mul_le_mul_of_nonneg_left hpow hC.le)
      have hsq : (moment μ (n + k)) ^ 2 ≤ C ^ 2 * ((k : ℝ) + 1) ^ (-(α + 2 * ε)) := by
        calc (moment μ (n + k)) ^ 2
            ≤ (C * ((k : ℝ) + 1) ^ (-(α / 2 + ε))) ^ 2 :=
              pow_le_pow_left₀ (moment_nonneg μ (n + k)) hmom 2
          _ = C ^ 2 * (((k : ℝ) + 1) ^ (-(α / 2 + ε))) ^ 2 := mul_pow _ _ 2
          _ = C ^ 2 * ((k : ℝ) + 1) ^ (-(α + 2 * ε)) := by
              congr 1
              rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
              congr 1; ring
      calc (moment μ (n + k)) ^ 2 * ((k : ℝ) + 1) ^ (α - 1)
          ≤ (C ^ 2 * ((k : ℝ) + 1) ^ (-(α + 2 * ε))) * ((k : ℝ) + 1) ^ (α - 1) :=
            mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg (by positivity) _)
        _ = C ^ 2 * (((k : ℝ) + 1) ^ (-(α + 2 * ε)) * ((k : ℝ) + 1) ^ (α - 1)) := mul_assoc _ _ _
        _ = C ^ 2 * ((k : ℝ) + 1) ^ (-(1 + 2 * ε)) := by
            congr 1
            rw [← Real.rpow_add (by positivity)]
            congr 1; ring
  obtain ⟨c, hc0, hcsum, hcle⟩ := hexists
  let M : ℝ := max 1 (Real.sqrt (∑' k, c k))
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun f n ↦ ?_⟩
  let a : ℕ → ℝ := fun k ↦ moment μ (n + k) * ((k : ℝ) + 1) ^ ((α - 1) / 2)
  let b : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ ((1 - α) / 2) * ‖f.coeff k‖
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦
    mul_nonneg (moment_nonneg μ (n + k)) (Real.rpow_nonneg (by positivity) _)
  have hb0 : ∀ k, 0 ≤ b k := fun k ↦
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)
  have ha_sq : ∀ k, a k ^ 2 ≤ c k := fun k ↦ by
    dsimp only [a]
    rw [mul_pow, rpow_half_sq_wd _ (by positivity)]
    exact hcle n k
  have ha_sum : Summable (fun k ↦ a k ^ 2) :=
    Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) ha_sq hcsum
  have hb_sq : (fun k ↦ b k ^ 2) = fun k ↦ ‖f.coeff k‖ ^ 2 * dirichletWeight α k := by
    ext k
    dsimp only [b]
    rw [dirichletWeight_apply, mul_pow, rpow_half_sq_wd _ (by positivity), mul_comm]
  have hb_sum : Summable (fun k ↦ b k ^ 2) := by
    rw [hb_sq]; exact f.summable_norm_sq_mul
  have hab_eq : (fun k : ℕ ↦ ‖(hankelEntry μ n k : ℂ) * f.coeff k‖) = fun k ↦ a k * b k := by
    ext k
    rw [hankelEntry_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (moment_nonneg μ _)]
    dsimp only [a, b]
    calc moment μ (n + k) * ‖f.coeff k‖
        = moment μ (n + k) * (1 * ‖f.coeff k‖) := by rw [one_mul]
      _ = moment μ (n + k) *
            ((((k : ℝ) + 1) ^ ((α - 1) / 2) * ((k : ℝ) + 1) ^ ((1 - α) / 2)) * ‖f.coeff k‖) := by
          rw [← Real.rpow_add (by positivity), show (α - 1) / 2 + (1 - α) / 2 = 0 by ring,
            Real.rpow_zero]
      _ = (moment μ (n + k) * ((k : ℝ) + 1) ^ ((α - 1) / 2)) *
            (((k : ℝ) + 1) ^ ((1 - α) / 2) * ‖f.coeff k‖) := by ring
  obtain ⟨hsum, htsum⟩ := summable_mul_and_tsum_le_sqrt ha0 hb0 ha_sum hb_sum
  rw [hab_eq]
  refine ⟨hsum, ?_⟩
  have hnormf : Real.sqrt (∑' k, b k ^ 2) = ‖f‖ := by
    rw [hb_sq, Complex.WeightedHardySpace.norm_eq_sqrt_tsum]
  rw [hnormf] at htsum
  have htsumA : ∑' k, a k ^ 2 ≤ ∑' k, c k := ha_sum.tsum_le_tsum ha_sq hcsum
  have hsqrtA : Real.sqrt (∑' k, a k ^ 2) ≤ M :=
    (Real.sqrt_le_sqrt htsumA).trans (le_max_right 1 _)
  exact htsum.trans (mul_le_mul_of_nonneg_right hsqrtA (norm_nonneg f))

private lemma norm_hankelCoeff_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    {α : ℝ} (hμ : SatisfiesMomentDecay μ α) :
    ∃ M > 0, ∀ f : DirichletSpace α, ∀ n : ℕ, ‖hankelCoeff μ f.coeff n‖ ≤ M * ‖f‖ := by
  obtain ⟨M, hM, hbound⟩ := hankelCoeff_bound_of_satisfiesMomentDecay hμ
  refine ⟨M, hM, fun f n ↦ ?_⟩
  rw [hankelCoeff_apply]
  exact (norm_tsum_le_tsum_norm (hbound f n).1).trans (hbound f n).2

private lemma summable_nat_add_one_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n) := by
  have h0 : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * r ^ n) := by
    simpa only [pow_one] using
      summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) (by rwa [Real.norm_of_nonneg hr0])
  exact (h1.add h0).congr fun n ↦ by ring

private lemma summable_norm_derivHilbertCoeff_mul_pow {μ : Measure ℝ} [IsFiniteMeasure μ]
    {α : ℝ} (hμ : SatisfiesMomentDecay μ α) (f : DirichletSpace α) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖derivHilbertCoeff μ f.coeff n‖ * r ^ n) := by
  obtain ⟨M, hM, hnorm⟩ := norm_hankelCoeff_le hμ
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n))
    (fun n ↦ ?_) ((summable_nat_add_one_mul_pow hr0 hr1).mul_left (M * ‖f‖))
  rw [derivHilbertCoeff_apply, norm_mul]
  have hn1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hn1]
  have h1 := hnorm f n
  have hmul : ((n : ℝ) + 1) * ‖hankelCoeff μ f.coeff n‖ * r ^ n ≤
      ((n : ℝ) + 1) * (M * ‖f‖) * r ^ n :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by positivity)) (pow_nonneg hr0 n)
  linarith

/-- Under `SatisfiesMomentDecay μ α`, the formal Derivative-Hilbert series
$\mathcal{DH}_\mu(f)(z) = \sum_{n=0}^\infty (n + 1)(\sum_{k=0}^\infty \mu_{n,k} a_k) z^n$
represents $\mathcal{DH}_\mu(f)$ as a power series on the open unit disc $\mathbb{D}$. -/
theorem hasFPowerSeriesOnBall_derivHilbertOpFun {μ : Measure ℝ} [IsFiniteMeasure μ]
    {α : ℝ} (hμ : SatisfiesMomentDecay μ α) (f : DirichletSpace α) :
    HasFPowerSeriesOnBall (derivHilbertOpFun μ f.coeff)
      (FormalMultilinearSeries.ofScalars ℂ (derivHilbertCoeff μ f.coeff)) 0 1 := by
  have hrad : (1 : ℝ≥0∞) ≤
      (FormalMultilinearSeries.ofScalars ℂ (derivHilbertCoeff μ f.coeff)).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    refine (summable_norm_derivHilbertCoeff_mul_pow hμ f r.coe_nonneg hr1).congr fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
  refine (((FormalMultilinearSeries.ofScalars ℂ (derivHilbertCoeff μ f.coeff)).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad).congr fun z _ ↦ ?_
  rw [derivHilbertOpFun_def, FormalMultilinearSeries.sum]
  exact tsum_congr fun n ↦ by simp; ring

/-- **Theorem 2.1**: If $\mu$ is a finite positive Borel measure on $[0, 1)$ satisfying
$\mu_n = O(n^{-(\alpha/2 + \varepsilon)})$ for some $\varepsilon > 0$, then the
Derivative-Hilbert operator $\mathcal{DH}_\mu$ is well defined on $\mathcal{D}_\alpha$. -/
theorem derivHilbert_wellDefined {μ : Measure ℝ} [IsFiniteMeasure μ] {α : ℝ}
    (hμ : SatisfiesMomentDecay μ α) : IsWellDefinedDerivHilbert μ α := by
  rw [isWellDefinedDerivHilbert_iff]
  obtain ⟨_, _, hbound⟩ := hankelCoeff_bound_of_satisfiesMomentDecay hμ
  intro f
  refine ⟨fun n ↦ (hbound f n).1, fun z hz ↦ ?_, ?_⟩
  · have hnormz : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    refine Summable.of_norm ?_
    refine (summable_norm_derivHilbertCoeff_mul_pow hμ f (norm_nonneg z) hnormz).congr fun n ↦ ?_
    rw [norm_mul, norm_pow]
  · have hps := hasFPowerSeriesOnBall_derivHilbertOpFun hμ f
    have hdiff := hps.differentiableOn
    have heball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
      simp [← ENNReal.coe_one]
    rwa [heball] at hdiff

/-- If $g \in \mathcal{D}_\beta$ agrees with $\mathcal{DH}_\mu(f)$ on the open unit disc
$\mathbb{D}$, then the Taylor coefficients of $g$ equal `derivHilbertCoeff μ f.coeff`. -/
theorem coeff_eq_derivHilbertCoeff_of_eqOn_ball {μ : Measure ℝ} [IsFiniteMeasure μ]
    {α β : ℝ} (hμ : SatisfiesMomentDecay μ α) (f : DirichletSpace α) (g : DirichletSpace β)
    (hfg : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = derivHilbertOpFun μ f.coeff z) (n : ℕ) :
    g.coeff n = derivHilbertCoeff μ f.coeff n := by
  have h1 : HasFPowerSeriesOnBall (fun z ↦ g z)
      (FormalMultilinearSeries.ofScalars ℂ g.coeff) 0 1 := g.hasFPowerSeriesOnBall
  have h2 : HasFPowerSeriesOnBall (fun z ↦ g z)
      (FormalMultilinearSeries.ofScalars ℂ (derivHilbertCoeff μ f.coeff)) 0 1 := by
    refine (hasFPowerSeriesOnBall_derivHilbertOpFun hμ f).congr fun z hz ↦ ?_
    have hzb : z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [← ENNReal.coe_one, Metric.eball_coe] using hz
    exact (hfg z hzb).symm
  have hfact1 := h1.factorial_smul (1 : ℂ) n
  have hfact2 := h2.factorial_smul (1 : ℂ) n
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    nsmul_eq_mul] at hfact1 hfact2
  have heq : (n.factorial : ℂ) * g.coeff n =
      (n.factorial : ℂ) * derivHilbertCoeff μ f.coeff n := hfact1.trans hfact2.symm
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) heq

/-- On the open unit disc $\mathbb{D}$, the Derivative-Hilbert operator satisfies
$\mathcal{DH}_\mu(f)(z) = (z \mathcal{H}_\mu(f)(z))'$. -/
theorem derivHilbertOpFun_eq_deriv_mul_hankelOpFun {μ : Measure ℝ} [IsFiniteMeasure μ]
    {α : ℝ} (hμ : SatisfiesMomentDecay μ α) (f : DirichletSpace α) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    derivHilbertOpFun μ f.coeff z = deriv (fun w ↦ w * hankelOpFun μ f.coeff w) z := by
  obtain ⟨M, hM, hnorm⟩ := norm_hankelCoeff_le hμ
  have hnormz : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  set r : ℝ := (‖z‖ + 1) / 2 with hr_def
  have hr0 : 0 < r := by rw [hr_def]; linarith [norm_nonneg z]
  have hzr : ‖z‖ < r := by rw [hr_def]; linarith
  have hr1 : r < 1 := by rw [hr_def]; linarith
  have hzball : z ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right] using hzr
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr0
  have hu : Summable (fun n : ℕ ↦ ‖derivHilbertCoeff μ f.coeff n‖ * r ^ n) :=
    summable_norm_derivHilbertCoeff_mul_pow hμ f hr0.le hr1
  have hderiv : HasDerivAt (fun w : ℂ ↦ ∑' n : ℕ, hankelCoeff μ f.coeff n * w ^ (n + 1))
      (∑' n : ℕ, derivHilbertCoeff μ f.coeff n * z ^ n) z := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n w ↦ hankelCoeff μ f.coeff n * w ^ (n + 1))
      (g' := fun n w ↦ derivHilbertCoeff μ f.coeff n * w ^ n)
      (t := Metric.ball (0 : ℂ) r) (y₀ := (0 : ℂ))
      hu isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
      (fun n w _ ↦ ?_) (fun n w hw ↦ ?_) h0ball ?_ hzball
    · have hd := (hasDerivAt_pow (n + 1) w).const_mul (hankelCoeff μ f.coeff n)
      convert hd using 1
      rw [derivHilbertCoeff_apply]
      push_cast
      ring
    · have hwr : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwr.le n) (norm_nonneg _)
    · simp only [zero_pow (Nat.succ_ne_zero _), mul_zero]
      exact summable_zero
  have hev : (fun w : ℂ ↦ ∑' n : ℕ, hankelCoeff μ f.coeff n * w ^ (n + 1)) =ᶠ[𝓝 z]
      (fun w : ℂ ↦ w * hankelOpFun μ f.coeff w) := by
    filter_upwards [isOpen_ball.mem_nhds hzball] with w hw
    have hwr : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hw1 : ‖w‖ < 1 := hwr.trans hr1
    have hsum_w : Summable (fun n : ℕ ↦ hankelCoeff μ f.coeff n * w ^ n) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg w) hw1).mul_left (M * ‖f‖))
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (hnorm f n) (pow_nonneg (norm_nonneg w) n)
    rw [hankelOpFun_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ]
    ring
  rw [derivHilbertOpFun_def]
  exact (hderiv.congr_of_eventuallyEq hev.symm).deriv.symm

end Papers.arxiv_2207_08368
