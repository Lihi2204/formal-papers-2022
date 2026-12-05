module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark B. Villarino, "A Quadratic Harmonic
   Approximation", arXiv:2204.09226, https://arxiv.org/abs/2204.09226. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SumIntegralComparisons

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Alternating Series and Integral Remainder Bounds

This module formalizes the analytic series expansions, Leibniz alternating-series error bounds,
integral-test remainder enclosures, and binomial tail estimates underlying the quadratic harmonic
approximation in Mark B. Villarino, *A Quadratic Harmonic Approximation* (`arXiv:2204.09226v1`).

## Main declarations

* `Papers.arxiv_2204_09226.sliverKernel`: the analytic kernel
  `t / 2 + t / (2 * (1 + t)) - Real.log (1 + t)` giving the area `σ_n = sliverKernel (1 / n)` of
  the trapezoidal sliver over `[n, n + 1]`.
* `Papers.arxiv_2204_09226.hasDerivAt_sliverKernel` and
  `Papers.arxiv_2204_09226.sliverKernel_eq_integral`: exact derivative `t ^ 2 / (2 * (1 + t) ^ 2)`
  and definite-integral representation on `(-1, ∞)`.
* `Papers.arxiv_2204_09226.sliverKernel_gt_cubic_sub_quartic`,
  `Papers.arxiv_2204_09226.sliverKernel_lt_cubic`,
  `Papers.arxiv_2204_09226.sliverKernel_lt_quadratic_diff`, and
  `Papers.arxiv_2204_09226.sliverKernel_one_div_lt_telescoping`: unconditional strict algebraic
  enclosures for `sliverKernel t` for all `t > 0` and `1 ≤ n`.
* `Papers.arxiv_2204_09226.leibniz_alternating_series`,
  `Papers.arxiv_2204_09226.leibniz_alternating_remainder_le`,
  `Papers.arxiv_2204_09226.leibniz_alternating_remainder_sign`,
  `Papers.arxiv_2204_09226.leibniz_strict_bounds_of_strictAnti`, and
  `Papers.arxiv_2204_09226.leibniz_strict_bounds_of_hasSum`: Leibniz's alternating series
  convergence theorem, truncation error bound, remainder sign rule, and strict two-term enclosures.
* `Papers.arxiv_2204_09226.sliverSeriesTerm` and
  `Papers.arxiv_2204_09226.hasSum_alternating_sliverSeriesTerm`: the alternating power-series
  expansion of `sliverKernel (1 / n)` for `2 ≤ n` (with leading terms `sliverSeriesTerm_zero`,
  `sliverSeriesTerm_one`, `sliverSeriesTerm_two`, `sliverSeriesTerm_three`).
* `Papers.arxiv_2204_09226.integral_Ioi_add_one_lt_tsum_lt_integral_Ioi`,
  `Papers.arxiv_2204_09226.tsum_one_div_six_cube_add_one_bounds`, and
  `Papers.arxiv_2204_09226.tsum_one_div_four_fourth_add_one_bounds`: strict integral-test
  remainder bounds and their specializations to `1 / (6 * x ^ 3)` and `1 / (4 * x ^ 4)`.
* `Papers.arxiv_2204_09226.one_div_twelve_sq_sub_one_div_four_cube_lt`,
  `Papers.arxiv_2204_09226.binomialTailTerm`, and
  `Papers.arxiv_2204_09226.hasSum_alternating_binomialTailTerm`: unconditional rational lower
  bound for `1 ≤ n` and alternating binomial tail expansion for `2 ≤ n`.

## Source correspondence

* Section 2, sliver formula and power series (`main.tex`, lines 236–248): `sliverKernel`,
  `sliverKernel_def`, `sliverKernel_zero`, `sliverKernel_one_div`, `sliverSeriesTerm`,
  `sliverSeriesTerm_def`, `sliverSeriesTerm_zero`, `sliverSeriesTerm_one`, `sliverSeriesTerm_two`,
  `sliverSeriesTerm_three`, `strictAnti_sliverSeriesTerm`, `tendsto_sliverSeriesTerm_zero`,
  `hasSum_alternating_sliverSeriesTerm`.
* Section 2, Leibniz alternating series theorem and Equation (7) (`main.tex`, lines 250–267):
  `leibniz_alternating_series`, `leibniz_alternating_remainder_le`,
  `leibniz_alternating_remainder_sign`, `leibniz_strict_bounds_of_strictAnti`,
  `leibniz_strict_bounds_of_hasSum`, `sliverKernel_gt_cubic_sub_quartic`, `sliverKernel_lt_cubic`.
* Section 2, integral-test remainder estimate and Equation (8) (`main.tex`, lines 268–285):
  `integral_Ioi_add_one_lt_tsum_lt_integral_Ioi`, `tsum_one_div_six_cube_add_one_bounds`,
  `tsum_one_div_four_fourth_add_one_bounds`, `sliverKernel_lt_quadratic_diff`,
  `sliverKernel_one_div_lt_telescoping`.
* Section 2, binomial series lower bound (`main.tex`, lines 286–299):
  `one_div_twelve_sq_sub_one_div_four_cube_lt`, `binomialTailTerm`, `binomialTailTerm_def`,
  `binomialTailTerm_zero`, `binomialTailTerm_one`, `strictAnti_binomialTailTerm`,
  `tendsto_binomialTailTerm_zero`, `hasSum_alternating_binomialTailTerm`.

## Formalization Notes

* At `n = 1`, the power series `sliverSeriesTerm 1` and binomial series `binomialTailTerm 1` lie on
  the boundary of convergence `1 / n = 1` and diverge both unconditionally and in ordered partial
  sums (`strictMono_sliverSeriesTerm_one`, `tendsto_sliverSeriesTerm_one`,
  `not_summable_alternating_sliverSeriesTerm_one`,
  `not_exists_tendsto_sum_alternating_sliverSeriesTerm_one`,
  `not_summable_alternating_binomialTailTerm_one`,
  `not_exists_tendsto_sum_alternating_binomialTailTerm_one`); the unconditional derivative
  enclosures `sliverKernel_gt_cubic_sub_quartic`, `sliverKernel_lt_cubic`, and
  `one_div_twelve_sq_sub_one_div_four_cube_lt` hold for all `1 ≤ n` under standard Lean axioms.
* In `main.tex` lines 243–244, the intermediate bracket written for `ln(1 + 1/n)` has flipped signs
  starting at `+ 1 / (2 * n ^ 2)` (`literalLogBracketTerm`, `literalLogBracketTerm_def`,
  `literalLogBracketTerm_zero`, `literalLogBracketTerm_succ`), summing to `2 / n - ln(1 + 1/n)`
  rather than `ln(1 + 1/n)` (`hasSum_literalLogBracketTerm`, `tsum_literalLogBracketTerm_ne_log`).
* Applying the integral test to the unshifted tail starting at `k = 0` (`p = n`) rather than `k = 1`
  reverses the upper bound: `1 / (12 * n ^ 2) < ∑' k, 1 / (6 * (n + k) ^ 3)`
  (`one_div_twelve_sq_lt_tsum_one_div_six_cube_add`), whereas `sliverKernel_one_div_lt_telescoping`
  provides the telescoping upper bound
  `sliverKernel (1 / n) < 1 / (12 * n ^ 2) - 1 / (12 * (n + 1) ^ 2)` valid for all `1 ≤ n`.
-/

public section

namespace Papers.arxiv_2204_09226

/-! ### 1. Sliver Kernel, Integral Identity, and Unconditional Enclosures -/

/-- Analytic kernel `t / 2 + t / (2 * (1 + t)) - log (1 + t)` representing the area of the sliver
between the secant line and hyperbolic arc when evaluated at `t = 1 / n`. -/
noncomputable def sliverKernel (t : ℝ) : ℝ :=
  t / 2 + t / (2 * (1 + t)) - Real.log (1 + t)

/-- Definitional unfolding of `sliverKernel`. -/
theorem sliverKernel_def (t : ℝ) :
    sliverKernel t = t / 2 + t / (2 * (1 + t)) - Real.log (1 + t) := by
  rfl

/-- At `t = 0`, the sliver kernel vanishes. -/
@[simp]
theorem sliverKernel_zero : sliverKernel 0 = 0 := by
  simp [sliverKernel]

/-- Evaluation of `sliverKernel` at `1 / n` for `1 ≤ n`. -/
theorem sliverKernel_one_div {n : ℕ} (hn : 1 ≤ n) :
    sliverKernel (1 / (n : ℝ)) =
      1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ) * (1 + 1 / (n : ℝ))) -
        Real.log (1 + 1 / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sliverKernel]
  congr 1
  congr 1
  · ring
  · field_simp

/-- On `(-1, ∞)`, the derivative of `sliverKernel t` is `t ^ 2 / (2 * (1 + t) ^ 2)`. -/
theorem hasDerivAt_sliverKernel {t : ℝ} (ht : -1 < t) :
    HasDerivAt sliverKernel (t ^ 2 / (2 * (1 + t) ^ 2)) t := by
  have h1t : 1 + t ≠ 0 := by linarith
  have h2t : 2 * (1 + t) ≠ 0 := mul_ne_zero two_ne_zero h1t
  have hd1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) t := by
    simpa using (hasDerivAt_id t).div_const (2 : ℝ)
  have hd2 : HasDerivAt (fun x : ℝ ↦ x / (2 * (1 + x)))
      ((1 * (2 * (1 + t)) - t * (2 * 1)) / (2 * (1 + t)) ^ 2) t := by
    refine (hasDerivAt_id t).div ?_ h2t
    simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).const_mul (2 : ℝ)
  have hd3 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
    simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log h1t
  have hd : HasDerivAt (fun x : ℝ ↦ x / 2 + x / (2 * (1 + x)) - Real.log (1 + x))
      (1 / 2 + (1 * (2 * (1 + t)) - t * (2 * 1)) / (2 * (1 + t)) ^ 2 - 1 / (1 + t)) t :=
    (hd1.add hd2).sub hd3
  change HasDerivAt (fun x : ℝ ↦ x / 2 + x / (2 * (1 + x)) - Real.log (1 + x)) _ t
  refine hd.congr_deriv ?_
  field_simp
  ring

/-- Integral representation `sliverKernel t = ∫ u in 0..t, u ^ 2 / (2 * (1 + u) ^ 2)` for
`-1 < t`. -/
theorem sliverKernel_eq_integral {t : ℝ} (ht : -1 < t) :
    sliverKernel t = ∫ u in (0 : ℝ)..t, u ^ 2 / (2 * (1 + u) ^ 2) := by
  have hsub : ∀ u ∈ Set.uIcc (0 : ℝ) t, -1 < u := by
    intro u hu
    rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt sliverKernel (u ^ 2 / (2 * (1 + u) ^ 2)) u :=
    fun u hu ↦ hasDerivAt_sliverKernel (hsub u hu)
  have hint : IntervalIntegrable (fun u : ℝ ↦ u ^ 2 / (2 * (1 + u) ^ 2))
      MeasureTheory.volume (0 : ℝ) t := by
    refine ContinuousOn.intervalIntegrable (fun u hu ↦ ContinuousAt.continuousWithinAt ?_)
    have h1u : 1 + u ≠ 0 := by linarith [hsub u hu]
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sliverKernel_zero, sub_zero]

/-- Helper for proving `g 0 < g t` for `0 < t` from a positive derivative on `(0, ∞)`. -/
private theorem zero_lt_of_hasDerivAt_pos {g g' : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hg0 : g 0 = 0) (hd : ∀ x, 0 ≤ x → HasDerivAt g (g' x) x)
    (hpos : ∀ x, 0 < x → 0 < g' x) : 0 < g t := by
  have hcont : ContinuousOn g (Set.Icc 0 t) := fun x hx ↦
    (hd x hx.1).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn g (Set.Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcont ?_
    rw [interior_Icc]
    intro x hx
    rw [(hd x hx.1.le).deriv]
    exact hpos x hx.1
  simpa [hg0] using hmono (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht

/-- For every `t > 0`, `t ^ 3 / 6 - t ^ 4 / 4 < sliverKernel t`. -/
theorem sliverKernel_gt_cubic_sub_quartic {t : ℝ} (ht : 0 < t) :
    t ^ 3 / 6 - t ^ 4 / 4 < sliverKernel t := by
  rw [← sub_pos]
  refine zero_lt_of_hasDerivAt_pos (g := fun y ↦ sliverKernel y - (y ^ 3 / 6 - y ^ 4 / 4))
    (g' := fun x ↦ x ^ 4 * (2 * x + 3) / (2 * (1 + x) ^ 2)) ht (by simp) ?_ ?_
  · intro x hx
    have h1x : 1 + x ≠ 0 := by linarith
    have hs := hasDerivAt_sliverKernel (by linarith : -1 < x)
    have hp1 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (3 * x ^ 2 / 6) x := by
      simpa using ((hasDerivAt_pow 3 x).div_const (6 : ℝ))
    have hp2 : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 4) (4 * x ^ 3 / 4) x := by
      simpa using ((hasDerivAt_pow 4 x).div_const (4 : ℝ))
    refine (hs.sub (hp1.sub hp2)).congr_deriv ?_
    field_simp
    ring
  · intro x hx
    positivity

/-- For every `t > 0`, `sliverKernel t < t ^ 3 / 6`. -/
theorem sliverKernel_lt_cubic {t : ℝ} (ht : 0 < t) :
    sliverKernel t < t ^ 3 / 6 := by
  rw [← sub_pos]
  refine zero_lt_of_hasDerivAt_pos (g := fun y ↦ y ^ 3 / 6 - sliverKernel y)
    (g' := fun x ↦ x ^ 3 * (2 + x) / (2 * (1 + x) ^ 2)) ht (by simp) ?_ ?_
  · intro x hx
    have h1x : 1 + x ≠ 0 := by linarith
    have hs := hasDerivAt_sliverKernel (by linarith : -1 < x)
    have hp1 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (3 * x ^ 2 / 6) x := by
      simpa using ((hasDerivAt_pow 3 x).div_const (6 : ℝ))
    refine (hp1.sub hs).congr_deriv ?_
    field_simp
    ring
  · intro x hx
    positivity

/-- For every `t > 0`, `sliverKernel t < t ^ 2 / 12 - t ^ 2 / (12 * (1 + t) ^ 2)`. -/
theorem sliverKernel_lt_quadratic_diff {t : ℝ} (ht : 0 < t) :
    sliverKernel t < t ^ 2 / 12 - t ^ 2 / (12 * (1 + t) ^ 2) := by
  rw [← sub_pos]
  refine zero_lt_of_hasDerivAt_pos
    (g := fun y ↦ (y ^ 2 / 12 - y ^ 2 / (12 * (1 + y) ^ 2)) - sliverKernel y)
    (g' := fun x ↦ x ^ 4 / (6 * (1 + x) ^ 3)) ht (by simp) ?_ ?_
  · intro x hx
    have h1x : 1 + x ≠ 0 := by linarith
    have hs := hasDerivAt_sliverKernel (by linarith : -1 < x)
    have hq1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 12) (2 * x / 12) x := by
      simpa using ((hasDerivAt_pow 2 x).div_const (12 : ℝ))
    have hden : HasDerivAt (fun y : ℝ ↦ 12 * (1 + y) ^ 2) (12 * (2 * (1 + x))) x := by
      have hd_inner : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ 2) (2 * (1 + x) ^ 1 * 1) x :=
        ((hasDerivAt_id x).const_add (1 : ℝ)).pow 2
      simpa [pow_one, mul_one] using hd_inner.const_mul (12 : ℝ)
    have hden_ne : 12 * (1 + x) ^ 2 ≠ 0 := by positivity
    have hq2 := HasDerivAt.div (hasDerivAt_pow 2 x) hden hden_ne
    change HasDerivAt
      (fun y : ℝ ↦ (y ^ 2 / 12 - y ^ 2 / (12 * (1 + y) ^ 2)) - sliverKernel y) _ x
    refine ((hq1.sub hq2).sub hs).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    ring
  · intro x hx
    positivity

/-- Telescoping upper bound `sliverKernel (1 / n) < 1 / (12 * n ^ 2) - 1 / (12 * (n + 1) ^ 2)`
for `1 ≤ n`. -/
theorem sliverKernel_one_div_lt_telescoping {n : ℕ} (hn : 1 ≤ n) :
    sliverKernel (1 / (n : ℝ)) <
      1 / (12 * (n : ℝ) ^ 2) - 1 / (12 * ((n : ℝ) + 1) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine (sliverKernel_lt_quadratic_diff (one_div_pos.mpr hn_pos)).trans_eq ?_
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have h1n_ne : 1 + 1 / (n : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### 2. Leibniz Alternating Series Theorem and Error Estimate -/

/-- Leibniz's alternating series test: if `a : ℕ → ℝ` is antitone and tends to `0`, then its
alternating partial sums `∑ k ∈ range m, (-1) ^ k * a k` converge to a real limit `S`. -/
theorem leibniz_alternating_series {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha_zero : Filter.Tendsto a Filter.atTop (nhds 0)) :
    ∃ S : ℝ, Filter.Tendsto (fun m ↦ ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * a k)
      Filter.atTop (nhds S) :=
  ha_anti.tendsto_alternating_series_of_tendsto_zero ha_zero

/-- Leibniz's remainder sign rule: if `a` is antitone and its alternating partial sums converge to
`S`, then for every `m`, the remainder `S - S_m` has sign `(-1) ^ m`. -/
theorem leibniz_alternating_remainder_sign {a : ℕ → ℝ} {S : ℝ} (ha_anti : Antitone a)
    (hS : Filter.Tendsto (fun m ↦ ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * a k)
      Filter.atTop (nhds S)) (m : ℕ) :
    0 ≤ (-1 : ℝ) ^ m * (S - ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * a k) := by
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hpow : (-1 : ℝ) ^ (j + j) = 1 := by
      rw [← two_mul]
      simp
    rw [hpow, one_mul, sub_nonneg, ← two_mul]
    exact ha_anti.alternating_series_le_tendsto hS j
  · have hpow : (-1 : ℝ) ^ (2 * j + 1) = -1 := by
      rw [pow_add, pow_one]
      simp
    rw [hpow, neg_one_mul, neg_sub, sub_nonneg]
    exact ha_anti.tendsto_le_alternating_series hS j

/-- Leibniz's alternating series remainder bound: if `a` is antitone and its alternating partial
sums converge to `S`, then the truncation error after `m` terms satisfies `|S - S_m| ≤ a m`. -/
theorem leibniz_alternating_remainder_le {a : ℕ → ℝ} {S : ℝ} (ha_anti : Antitone a)
    (hS : Filter.Tendsto (fun m ↦ ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * a k)
      Filter.atTop (nhds S)) (m : ℕ) :
    |S - ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * a k| ≤ a m := by
  have hsign0 := leibniz_alternating_remainder_sign ha_anti hS m
  have hsign1 := leibniz_alternating_remainder_sign ha_anti hS (m + 1)
  rw [Finset.sum_range_succ, ← sub_sub] at hsign1
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hp0 : (-1 : ℝ) ^ (j + j) = 1 := by rw [← two_mul]; simp
    have hp1 : (-1 : ℝ) ^ (j + j + 1) = -1 := by rw [pow_add, hp0]; norm_num
    rw [hp0, one_mul, sub_nonneg] at hsign0
    rw [hp1, hp0] at hsign1
    rw [abs_of_nonneg (sub_nonneg.mpr hsign0)]
    linarith
  · have hp0 : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_add, pow_one]; simp
    have hp1 : (-1 : ℝ) ^ (2 * j + 1 + 1) = 1 := by rw [pow_add, hp0]; norm_num
    rw [hp0, neg_one_mul, neg_sub, sub_nonneg] at hsign0
    rw [hp1, hp0] at hsign1
    rw [abs_of_nonpos (sub_nonpos.mpr hsign0)]
    linarith

/-- Strict two-sided Leibniz truncation enclosure for a strictly antitone sequence: if the
alternating partial sums converge to `S`, then `a 0 - a 1 < S < a 0`. -/
theorem leibniz_strict_bounds_of_strictAnti {a : ℕ → ℝ} {S : ℝ} (ha_anti : StrictAnti a)
    (hS : Filter.Tendsto (fun m ↦ ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * a k)
      Filter.atTop (nhds S)) :
    a 0 - a 1 < S ∧ S < a 0 := by
  have h3 := leibniz_alternating_remainder_sign ha_anti.antitone hS 3
  have h4 := leibniz_alternating_remainder_sign ha_anti.antitone hS 4
  have hs3 : ∑ k ∈ Finset.range 3, (-1 : ℝ) ^ k * a k = a 0 - a 1 + a 2 := by
    simp [Finset.sum_range_succ]
    ring
  have hs4 : ∑ k ∈ Finset.range 4, (-1 : ℝ) ^ k * a k = a 0 - a 1 + a 2 - a 3 := by
    simp [Finset.sum_range_succ]
    ring
  rw [hs3] at h3
  rw [hs4] at h4
  have hpow3 : (-1 : ℝ) ^ 3 = -1 := by norm_num
  have hpow4 : (-1 : ℝ) ^ 4 = 1 := by norm_num
  rw [hpow3, neg_one_mul] at h3
  rw [hpow4, one_mul] at h4
  have ha12 : a 2 < a 1 := ha_anti (by omega : 1 < 2)
  have ha23 : a 3 < a 2 := ha_anti (by omega : 2 < 3)
  constructor <;> linarith

/-- Specialization of `leibniz_strict_bounds_of_strictAnti` to unconditionally summable alternating
series given via `HasSum`. -/
theorem leibniz_strict_bounds_of_hasSum {a : ℕ → ℝ} {S : ℝ} (ha_anti : StrictAnti a)
    (hS : HasSum (fun k ↦ (-1 : ℝ) ^ k * a k) S) :
    a 0 - a 1 < S ∧ S < a 0 :=
  leibniz_strict_bounds_of_strictAnti ha_anti hS.tendsto_sum_nat

/-! ### 3. Alternating Power Series for `sliverKernel (1 / n)` and Source Counterexamples -/

/-- General unsigned `k`-th coefficient `(1 / 2 - 1 / (k + 3)) / n ^ (k + 3)` of the alternating
Maclaurin expansion of `sliverKernel (1 / n)`. -/
noncomputable def sliverSeriesTerm (n k : ℕ) : ℝ :=
  (1 / 2 - 1 / ((k : ℝ) + 3)) / (n : ℝ) ^ (k + 3)

/-- Definitional unfolding of `sliverSeriesTerm`. -/
theorem sliverSeriesTerm_def (n k : ℕ) :
    sliverSeriesTerm n k = (1 / 2 - 1 / ((k : ℝ) + 3)) / (n : ℝ) ^ (k + 3) := by
  rfl

/-- Leading term `k = 0` of `sliverSeriesTerm`: `1 / (6 * n ^ 3)`. -/
@[simp]
theorem sliverSeriesTerm_zero (n : ℕ) :
    sliverSeriesTerm n 0 = 1 / (6 * (n : ℝ) ^ 3) := by
  rw [sliverSeriesTerm]
  norm_num
  ring

/-- Second term `k = 1` of `sliverSeriesTerm`: `1 / (4 * n ^ 4)`. -/
@[simp]
theorem sliverSeriesTerm_one (n : ℕ) :
    sliverSeriesTerm n 1 = 1 / (4 * (n : ℝ) ^ 4) := by
  rw [sliverSeriesTerm]
  norm_num
  ring

/-- Third term `k = 2` of `sliverSeriesTerm`: `3 / (10 * n ^ 5)`. -/
theorem sliverSeriesTerm_two (n : ℕ) :
    sliverSeriesTerm n 2 = 3 / (10 * (n : ℝ) ^ 5) := by
  rw [sliverSeriesTerm]
  norm_num
  ring

/-- Fourth term `k = 3` of `sliverSeriesTerm`: `1 / (3 * n ^ 6)`. -/
theorem sliverSeriesTerm_three (n : ℕ) :
    sliverSeriesTerm n 3 = 1 / (3 * (n : ℝ) ^ 6) := by
  rw [sliverSeriesTerm]
  norm_num
  ring

/-- Closed rational form `(k + 1) / (2 * (k + 3) * n ^ (k + 3))` for `sliverSeriesTerm n k`. -/
private theorem sliverSeriesTerm_eq_rat (n k : ℕ) :
    sliverSeriesTerm n k = ((k : ℝ) + 1) / (2 * ((k : ℝ) + 3) * (n : ℝ) ^ (k + 3)) := by
  rw [sliverSeriesTerm]
  have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

/-- For `2 ≤ n`, the unsigned terms `sliverSeriesTerm n k` strictly decrease in `k`. -/
theorem strictAnti_sliverSeriesTerm {n : ℕ} (hn : 2 ≤ n) :
    StrictAnti (sliverSeriesTerm n) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [sliverSeriesTerm_eq_rat, sliverSeriesTerm_eq_rat]
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hlin : ((k : ℝ) + 1 + 1) * (2 * ((k : ℝ) + 3)) <
      ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1 + 3)) * 2 := by
    nlinarith
  have hmul : ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1 + 3)) * 2 ≤
      ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1 + 3)) * (n : ℝ) := by
    gcongr
  calc
    ((k : ℝ) + 1 + 1) * (2 * ((k : ℝ) + 3) * (n : ℝ) ^ (k + 3))
      = (((k : ℝ) + 1 + 1) * (2 * ((k : ℝ) + 3))) * (n : ℝ) ^ (k + 3) := by ring
    _ < (((k : ℝ) + 1) * (2 * ((k : ℝ) + 1 + 3)) * (n : ℝ)) * (n : ℝ) ^ (k + 3) := by
      exact mul_lt_mul_of_pos_right (hlin.trans_le hmul) (by positivity)
    _ = ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1 + 3) * (n : ℝ) ^ (k + 1 + 3)) := by
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]
      ring

/-- For `2 ≤ n`, `sliverSeriesTerm n k → 0` as `k → ∞`. -/
theorem tendsto_sliverSeriesTerm_zero {n : ℕ} (hn : 2 ≤ n) :
    Filter.Tendsto (sliverSeriesTerm n) Filter.atTop (nhds 0) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hinv_lt : (1 / (n : ℝ)) < 1 := (div_lt_one hn_pos).mpr hn1
  have hinv_nonneg : 0 ≤ (1 / (n : ℝ)) := by positivity
  refine squeeze_zero (fun k ↦ ?_) (g := fun k ↦ (1 / (n : ℝ)) ^ k) (fun k ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt)
  · rw [sliverSeriesTerm_eq_rat]
    positivity
  · rw [sliverSeriesTerm_eq_rat, one_div_pow]
    have hnum : (k : ℝ) + 1 ≤ 2 * ((k : ℝ) + 3) * (n : ℝ) ^ 3 := by
      have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1.le
      nlinarith
    calc
      ((k : ℝ) + 1) / (2 * ((k : ℝ) + 3) * (n : ℝ) ^ (k + 3))
        = (((k : ℝ) + 1) / (2 * ((k : ℝ) + 3) * (n : ℝ) ^ 3)) / (n : ℝ) ^ k := by
          rw [pow_add, div_div]
          congr 1
          ring
      _ ≤ 1 / (n : ℝ) ^ k := by
          gcongr
          exact (div_le_one (by positivity)).mpr hnum

/-- Maclaurin expansion `HasSum (fun k ↦ (-1) ^ k * x ^ (k + 1) / (k + 1)) (Real.log (1 + x))`
for `|x| < 1`. -/
private theorem hasSum_alternating_log_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * x ^ (k + 1) / ((k : ℝ) + 1)) (Real.log (1 + x)) := by
  have hneg : |-x| < 1 := by simpa using hx
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one hneg).neg
  rw [sub_neg_eq_add, neg_neg] at h
  refine h.congr_fun fun k ↦ ?_
  rw [neg_eq_neg_one_mul x, mul_pow, pow_succ (-1 : ℝ) k]
  ring

/-- Alternating power-series expansion of `sliverKernel (1 / n)` for `2 ≤ n`. -/
theorem hasSum_alternating_sliverSeriesTerm {n : ℕ} (hn : 2 ≤ n) :
    HasSum (fun k ↦ (-1 : ℝ) ^ k * sliverSeriesTerm n k) (sliverKernel (1 / (n : ℝ))) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hx_pos : 0 < 1 / (n : ℝ) := by positivity
  have hx_lt : 1 / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hn1
  have hx_abs : |1 / (n : ℝ)| < 1 := by rwa [abs_of_pos hx_pos]
  have hneg_abs : |-(1 / (n : ℝ))| < 1 := by simpa using hx_abs
  have hgeom0 : HasSum (fun k : ℕ ↦ (-(1 / (n : ℝ))) ^ k) ((1 - -(1 / (n : ℝ)))⁻¹) :=
    hasSum_geometric_of_abs_lt_one hneg_abs
  have hgeom_shift : HasSum (fun k : ℕ ↦ (-(1 / (n : ℝ))) ^ (k + 2))
      ((1 + 1 / (n : ℝ))⁻¹ - (1 - 1 / (n : ℝ))) := by
    have hs := (hasSum_nat_add_iff' 2).mpr hgeom0
    convert hs using 1
    simp [Finset.sum_range_succ, sub_neg_eq_add]
    ring
  have hgeom_scaled : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (1 / 2) / (n : ℝ) ^ (k + 3))
      (1 / (2 * (n : ℝ) * (1 + 1 / (n : ℝ))) - (1 / (2 * (n : ℝ)) - 1 / (2 * (n : ℝ) ^ 2))) := by
    have hm := hgeom_shift.mul_left ((1 / (n : ℝ)) / 2)
    convert hm using 1
    · ext k
      rw [neg_eq_neg_one_mul (1 / (n : ℝ)), mul_pow, one_div_pow]
      have hp : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by rw [pow_add]; norm_num
      rw [hp, pow_add (n : ℝ) k 3]
      have hnk : (n : ℝ) ^ k ≠ 0 := pow_ne_zero k hn0
      have hnk2 : (n : ℝ) ^ (k + 2) ≠ 0 := pow_ne_zero (k + 2) hn0
      field_simp
      rw [pow_add (n : ℝ) k 2]
    · have h1x : 1 + 1 / (n : ℝ) ≠ 0 := by positivity
      field_simp
  have hlog0 := hasSum_alternating_log_of_abs_lt_one hx_abs
  have hlog_shift : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / (((k : ℝ) + 3) * (n : ℝ) ^ (k + 3)))
      (Real.log (1 + 1 / (n : ℝ)) - (1 / (n : ℝ) - 1 / (2 * (n : ℝ) ^ 2))) := by
    have hs := (hasSum_nat_add_iff' 2).mpr hlog0
    convert hs using 1
    · ext k
      rw [one_div_pow]
      have hp : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by rw [pow_add]; norm_num
      have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
      have hnk3 : (n : ℝ) ^ (k + 3) ≠ 0 := pow_ne_zero (k + 3) hn0
      rw [hp, show k + 2 + 1 = k + 3 by omega]
      push_cast
      rw [show (k : ℝ) + 2 + 1 = (k : ℝ) + 3 by ring]
      field_simp
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
      ring
  have hdiff := hgeom_scaled.sub hlog_shift
  convert hdiff using 1
  · ext k
    rw [sliverSeriesTerm]
    have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
    have hnk3 : (n : ℝ) ^ (k + 3) ≠ 0 := pow_ne_zero (k + 3) hn0
    field_simp
  · rw [sliverKernel_one_div (by omega : 1 ≤ n)]
    ring

/-- Helper extracting `f m → 0` whenever partial sums `∑ k ∈ range m, f k` converge. -/
private theorem tendsto_term_zero_of_tendsto_sum_range {f : ℕ → ℝ} {S : ℝ}
    (hS : Filter.Tendsto (fun m ↦ ∑ k ∈ Finset.range m, f k) Filter.atTop (nhds S)) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun m ↦ ∑ k ∈ Finset.range (m + 1), f k) Filter.atTop (nhds S) :=
    hS.comp (Filter.tendsto_add_atTop_nat 1)
  have hdiff := h1.sub hS
  rw [sub_self] at hdiff
  refine hdiff.congr fun m ↦ ?_
  rw [Finset.sum_range_succ, add_sub_cancel_left]

/-- At `n = 1`, the unsigned terms `sliverSeriesTerm 1 k = 1 / 2 - 1 / (k + 3)` strictly increase
with `k` rather than decreasing. -/
theorem strictMono_sliverSeriesTerm_one : StrictMono (sliverSeriesTerm 1) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  simp only [sliverSeriesTerm, Nat.cast_one, one_pow, div_one]
  push_cast
  have hlt : 1 / ((k : ℝ) + 1 + 3) < 1 / ((k : ℝ) + 3) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

/-- At `n = 1`, `sliverSeriesTerm 1 k` converges to `1 / 2` rather than `0`. -/
theorem tendsto_sliverSeriesTerm_one :
    Filter.Tendsto (sliverSeriesTerm 1) Filter.atTop (nhds (1 / 2)) := by
  have heq : sliverSeriesTerm 1 = fun k : ℕ ↦ (1 / 2 : ℝ) - 1 / ((k : ℝ) + 3) := by
    ext k
    simp [sliverSeriesTerm]
  rw [heq]
  have h1 : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 3)) Filter.atTop (nhds (0 : ℝ)) := by
    have hinv := Filter.Tendsto.inv_tendsto_atTop
      (Filter.tendsto_atTop_add_const_right Filter.atTop (3 : ℝ) tendsto_natCast_atTop_atTop)
    refine hinv.congr fun k ↦ ?_
    simp [one_div]
  simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h1

/-- At `n = 1`, the ordered partial sums `∑ k ∈ range m, (-1) ^ k * sliverSeriesTerm 1 k` do not
converge to any real limit. -/
theorem not_exists_tendsto_sum_alternating_sliverSeriesTerm_one :
    ¬ ∃ S : ℝ, Filter.Tendsto
      (fun m ↦ ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * sliverSeriesTerm 1 k)
      Filter.atTop (nhds S) := by
  rintro ⟨S, hS⟩
  have hzero := tendsto_term_zero_of_tendsto_sum_range hS
  have hnorm : Filter.Tendsto (fun k ↦ ‖(-1 : ℝ) ^ k * sliverSeriesTerm 1 k‖)
      Filter.atTop (nhds 0) := by
    simpa using hzero.norm
  have heq : (fun k ↦ ‖(-1 : ℝ) ^ k * sliverSeriesTerm 1 k‖) = sliverSeriesTerm 1 := by
    ext k
    have hpos : 0 ≤ sliverSeriesTerm 1 k := by
      rw [sliverSeriesTerm_eq_rat]
      positivity
    simp [abs_of_nonneg hpos]
  rw [heq] at hnorm
  have hlim := tendsto_nhds_unique hnorm tendsto_sliverSeriesTerm_one
  norm_num at hlim

/-- At `n = 1`, the alternating series `∑ (-1) ^ k * sliverSeriesTerm 1 k` is not summable. -/
theorem not_summable_alternating_sliverSeriesTerm_one :
    ¬ Summable (fun k ↦ (-1 : ℝ) ^ k * sliverSeriesTerm 1 k) :=
  fun hs ↦ not_exists_tendsto_sum_alternating_sliverSeriesTerm_one ⟨_, hs.hasSum.tendsto_sum_nat⟩

/-- Term `k` of the series `1 / n + 1 / (2 * n ^ 2) - 1 / (3 * n ^ 3) + ...` obtained when the
alternating signs of the Maclaurin expansion of `Real.log (1 + 1 / n)` are flipped from `k = 1`
onward. -/
noncomputable def literalLogBracketTerm (n k : ℕ) : ℝ :=
  if k = 0 then 1 / (n : ℝ) else (-1 : ℝ) ^ (k + 1) / (((k : ℝ) + 1) * (n : ℝ) ^ (k + 1))

/-- Definitional unfolding of `literalLogBracketTerm`. -/
theorem literalLogBracketTerm_def (n k : ℕ) :
    literalLogBracketTerm n k =
      if k = 0 then 1 / (n : ℝ) else (-1 : ℝ) ^ (k + 1) / (((k : ℝ) + 1) * (n : ℝ) ^ (k + 1)) := by
  rfl

/-- Initial `k = 0` term of `literalLogBracketTerm`. -/
@[simp]
theorem literalLogBracketTerm_zero (n : ℕ) :
    literalLogBracketTerm n 0 = 1 / (n : ℝ) := by
  simp [literalLogBracketTerm]

/-- Subsequent `k + 1` terms of `literalLogBracketTerm`. -/
@[simp]
theorem literalLogBracketTerm_succ (n k : ℕ) :
    literalLogBracketTerm n (k + 1) =
      (-1 : ℝ) ^ k / (((k : ℝ) + 2) * (n : ℝ) ^ (k + 2)) := by
  rw [literalLogBracketTerm, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]
  have hp : (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ k := by rw [pow_add (-1 : ℝ) k 2]; norm_num
  rw [hp]
  push_cast
  ring

/-- For `2 ≤ n`, the sign-flipped series `literalLogBracketTerm n` sums to
`2 / n - Real.log (1 + 1 / n)`. -/
theorem hasSum_literalLogBracketTerm {n : ℕ} (hn : 2 ≤ n) :
    HasSum (literalLogBracketTerm n) (2 / (n : ℝ) - Real.log (1 + 1 / (n : ℝ))) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hx_pos : 0 < 1 / (n : ℝ) := by positivity
  have hx_abs : |1 / (n : ℝ)| < 1 := by
    rw [abs_of_pos hx_pos]
    exact (div_lt_one hn_pos).mpr hn1
  have hlog := (hasSum_alternating_log_of_abs_lt_one hx_abs).neg
  let d : ℕ → ℝ := fun k ↦
    literalLogBracketTerm n k - (-((-1 : ℝ) ^ k * (1 / (n : ℝ)) ^ (k + 1) / ((k : ℝ) + 1)))
  have hd0 : d 0 = 2 / (n : ℝ) := by
    simp only [d, literalLogBracketTerm_zero]
    norm_num
    ring
  have hdiff : HasSum d (2 / (n : ℝ)) := by
    rw [← hd0]
    refine hasSum_single 0 fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp only [d, literalLogBracketTerm_succ, one_div_pow]
    have hp : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by rw [pow_succ]; ring
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have hnm2 : (n : ℝ) ^ (m + 2) ≠ 0 := pow_ne_zero (m + 2) hn0
    rw [hp, show m + 1 + 1 = m + 2 by omega]
    push_cast
    rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
    field_simp
    ring
  have htot := hdiff.add hlog
  convert htot using 1
  ext k
  simp only [d]
  ring

/-- For `2 ≤ n`, the sum of `literalLogBracketTerm n` is strictly unequal to
`Real.log (1 + 1 / n)`. -/
theorem tsum_literalLogBracketTerm_ne_log {n : ℕ} (hn : 2 ≤ n) :
    (∑' k, literalLogBracketTerm n k) ≠ Real.log (1 + 1 / (n : ℝ)) := by
  rw [(hasSum_literalLogBracketTerm hn).tsum_eq]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hx_pos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
  have hlog_lt : Real.log (1 + 1 / (n : ℝ)) < 1 / (n : ℝ) := by
    have h1 := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + 1 / (n : ℝ))
      (by linarith : 1 + 1 / (n : ℝ) ≠ 1)
    linarith
  have h2 : 2 / (n : ℝ) = 2 * (1 / (n : ℝ)) := by ring
  linarith

/-! ### 4. Integral Test Remainder Bounds -/

/-- Strict integral-test enclosure for the infinite series remainder `R_n = ∑_{k=1}^∞ f(n + k)` of
a continuous, nonnegative, strictly decreasing, integrable function `f` on `[n, ∞)`:
`∫ x in (n + 1, ∞), f x < ∑' k, f (n + k + 1) < ∫ x in (n, ∞), f x`. -/
theorem integral_Ioi_add_one_lt_tsum_lt_integral_Ioi {f : ℝ → ℝ} {n : ℕ}
    (hf_cont : ContinuousOn f (Set.Ici (n : ℝ)))
    (hf_anti : StrictAntiOn f (Set.Ici (n : ℝ)))
    (hf_nonneg : ∀ x ∈ Set.Ici (n : ℝ), 0 ≤ f x)
    (hf_int : MeasureTheory.IntegrableOn f (Set.Ioi (n : ℝ))) :
    (∫ x in Set.Ioi ((n : ℝ) + 1), f x) < (∑' k : ℕ, f ((n : ℝ) + (k + 1 : ℕ))) ∧
      (∑' k : ℕ, f ((n : ℝ) + (k + 1 : ℕ))) < ∫ x in Set.Ioi (n : ℝ), f x := by
  have h_nonneg_Ioi : ∀ x ∈ Set.Ioi (n : ℝ), 0 ≤ f x :=
    fun x hx ↦ hf_nonneg x (Set.Ioi_subset_Ici_self hx)
  have h_summable_all : Summable (fun m : ℕ ↦ f m) :=
    hf_anti.antitoneOn.summable_of_integrableOn_Ioi hf_int h_nonneg_Ioi
  have h_summable : Summable (fun k : ℕ ↦ f ((n : ℝ) + (k + 1 : ℕ))) := by
    have hs := (summable_nat_add_iff (n + 1)).mpr h_summable_all
    refine hs.congr fun k ↦ ?_
    push_cast
    ring_nf
  have h_tsum_split : (∑' k : ℕ, f ((n : ℝ) + (k + 1 : ℕ))) =
      f ((n : ℝ) + 1) + ∑' k : ℕ, f ((n : ℝ) + (k + 2 : ℕ)) := by
    rw [h_summable.tsum_eq_zero_add]
    simp only [zero_add, Nat.cast_one]
  have h_anti_n1 : AntitoneOn f (Set.Ici ((n + 1 : ℕ) : ℝ)) :=
    hf_anti.antitoneOn.mono fun x hx ↦ by
      simp only [Set.mem_Ici, Nat.cast_add, Nat.cast_one] at hx ⊢
      linarith
  have h_int_n1 : MeasureTheory.IntegrableOn f (Set.Ioi ((n + 1 : ℕ) : ℝ)) :=
    hf_int.mono_set fun x hx ↦ by
      simp only [Set.mem_Ioi, Nat.cast_add, Nat.cast_one] at hx ⊢
      linarith
  have h_nonneg_n1 : ∀ x ∈ Set.Ioi ((n + 1 : ℕ) : ℝ), 0 ≤ f x :=
    fun x hx ↦ hf_nonneg x (by
      simp only [Set.mem_Ioi, Set.mem_Ici, Nat.cast_add, Nat.cast_one] at hx ⊢
      linarith)
  have h_tail_upper : (∑' k : ℕ, f ((n : ℝ) + (k + 2 : ℕ))) ≤
      ∫ x in Set.Ioi ((n : ℝ) + 1), f x := by
    have hu := h_anti_n1.tsum_comp_add_le_integral (n + 1) h_int_n1 h_nonneg_n1
    convert hu using 1
    · refine tsum_congr fun k ↦ ?_
      push_cast
      ring_nf
    · push_cast
      rfl
  have h_tail_lower : (∫ x in Set.Ioi ((n : ℝ) + 2), f x) ≤
      ∑' k : ℕ, f ((n : ℝ) + (k + 2 : ℕ)) := by
    have hl := (hf_anti.antitoneOn.mono fun x hx ↦ by
        simp only [Set.mem_Ici, Nat.cast_add, Nat.cast_ofNat] at hx ⊢; linarith
      ).integral_le_tsum_comp_add (n + 2) h_summable_all (fun x hx ↦ hf_nonneg x (by
        simp only [Set.mem_Ioi, Set.mem_Ici, Nat.cast_add, Nat.cast_ofNat] at hx ⊢; linarith))
    convert hl using 1
    · push_cast; rfl
    · refine tsum_congr fun k ↦ ?_
      push_cast
      ring_nf
  have h_strict_first : f ((n : ℝ) + 1) < ∫ x in (n : ℝ)..((n : ℝ) + 1), f x := by
    have hc : ContinuousOn f (Set.Icc (n : ℝ) ((n : ℝ) + 1)) :=
      hf_cont.mono fun x hx ↦ hx.1
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by linarith : (n : ℝ) < (n : ℝ) + 1) continuousOn_const hc
      (fun x hx ↦ hf_anti.antitoneOn (by simp; linarith [hx.1]) (by simp) hx.2)
      ⟨(n : ℝ), Set.left_mem_Icc.mpr (by linarith),
        hf_anti Set.self_mem_Ici (by simp) (by linarith)⟩
    simpa using hlt
  have h_strict_second : (∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), f x) < f ((n : ℝ) + 1) := by
    have hc : ContinuousOn f (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 2)) :=
      hf_cont.mono fun x hx ↦ by simp only [Set.mem_Icc, Set.mem_Ici] at hx ⊢; linarith
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by linarith : (n : ℝ) + 1 < (n : ℝ) + 2) hc continuousOn_const
      (fun x hx ↦ hf_anti.antitoneOn (by simp) (by simp; linarith [hx.1]) hx.1.le)
      ⟨(n : ℝ) + 2, Set.right_mem_Icc.mpr (by linarith),
        hf_anti (by simp) (by simp) (by linarith)⟩
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hlt
    linarith
  have h_int_n1' : MeasureTheory.IntegrableOn f (Set.Ioi ((n : ℝ) + 1)) := by
    simpa [Nat.cast_add, Nat.cast_one] using h_int_n1
  have h_int_n2' : MeasureTheory.IntegrableOn f (Set.Ioi ((n : ℝ) + 2)) :=
    hf_int.mono_set fun x hx ↦ by simp only [Set.mem_Ioi] at hx ⊢; linarith
  have h_decomp0 := intervalIntegral.integral_interval_add_Ioi hf_int h_int_n1'
  have h_decomp1 := intervalIntegral.integral_interval_add_Ioi h_int_n1' h_int_n2'
  constructor <;> linarith

/-- Helper improper integral evaluation `∫ x in Ioi c, C / x ^ p = C / ((p - 1) * c ^ (p - 1))`
for `c > 0` and integer exponent `2 ≤ p`. -/
private theorem integral_Ioi_const_div_pow {C c : ℝ} (hc : 0 < c) {p : ℕ} (hp : 2 ≤ p) :
    (∫ x in Set.Ioi c, C / x ^ p) = C / (((p : ℝ) - 1) * c ^ (p - 1)) := by
  have hp_lt : -(p : ℝ) < -1 := by
    have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp
    linarith
  have heq : Set.EqOn (fun x : ℝ ↦ C / x ^ p) (fun x : ℝ ↦ C * x ^ (-(p : ℝ))) (Set.Ioi c) := by
    intro x hx
    have hx_pos : 0 < x := hc.trans hx
    change C / x ^ p = C * x ^ (-(p : ℝ))
    rw [div_eq_mul_inv, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq,
    MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt hp_lt hc]
  have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hexp : -(p : ℝ) + 1 = -((p - 1 : ℕ) : ℝ) := by linarith
  rw [hexp, Real.rpow_neg hc.le, Real.rpow_natCast]
  have hp1' : ((p - 1 : ℕ) : ℝ) ≠ 0 := by linarith
  have hpow_ne : c ^ (p - 1) ≠ 0 := pow_ne_zero _ hc.ne'
  rw [← hp_sub]
  field_simp

/-- Helper integrability on `Ioi c` (`c > 0`) for `x ↦ C / x ^ p` with `2 ≤ p`. -/
private theorem integrableOn_Ioi_const_div_pow (C : ℝ) {c : ℝ} (hc : 0 < c) {p : ℕ}
    (hp : 2 ≤ p) : MeasureTheory.IntegrableOn (fun x : ℝ ↦ C / x ^ p) (Set.Ioi c) := by
  have hp_lt : -(p : ℝ) < -1 := by
    have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp
    linarith
  have heq : Set.EqOn (fun x : ℝ ↦ C * x ^ (-(p : ℝ))) (fun x : ℝ ↦ C / x ^ p) (Set.Ioi c) := by
    intro x hx
    have hx_pos : 0 < x := hc.trans hx
    change C * x ^ (-(p : ℝ)) = C / x ^ p
    rw [div_eq_mul_inv, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
  exact MeasureTheory.IntegrableOn.congr_fun
    ((integrableOn_Ioi_rpow_of_lt hp_lt hc).const_mul C) heq measurableSet_Ioi

/-- Integral-test bounds for the cubic remainder `∑_{k=1}^∞ 1 / (6 * (n + k) ^ 3)` (`1 ≤ n`):
`1 / (12 * (n + 1) ^ 2) < ∑' k, 1 / (6 * (n + k + 1) ^ 3) < 1 / (12 * n ^ 2)`. -/
theorem tsum_one_div_six_cube_add_one_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * ((n : ℝ) + 1) ^ 2) < (∑' k : ℕ, 1 / (6 * ((n : ℝ) + (k + 1 : ℕ)) ^ 3)) ∧
      (∑' k : ℕ, 1 / (6 * ((n : ℝ) + (k + 1 : ℕ)) ^ 3)) < 1 / (12 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hf_eq : (fun x : ℝ ↦ (1 / 6 : ℝ) / x ^ 3) = (fun x : ℝ ↦ 1 / (6 * x ^ 3)) := by
    ext x; ring
  have hbounds := integral_Ioi_add_one_lt_tsum_lt_integral_Ioi
    (f := fun x : ℝ ↦ 1 / (6 * x ^ 3)) (n := n)
    (by
      intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      have hx0 : 6 * x ^ 3 ≠ 0 := by
        have hxp : 0 < x := hn_pos.trans_le hx
        positivity
      fun_prop (disch := assumption))
    (by
      intro x hx y hy hxy
      have hxp : 0 < x := hn_pos.trans_le hx
      have hyp : 0 < y := hn_pos.trans_le hy
      exact one_div_lt_one_div_of_lt (by positivity) (by gcongr))
    (fun x hx ↦ by
      have hxp : 0 < x := hn_pos.trans_le hx
      positivity)
    (hf_eq ▸ integrableOn_Ioi_const_div_pow (1 / 6) hn_pos (by omega : 2 ≤ 3))
  have hi1 : (∫ x in Set.Ioi ((n : ℝ) + 1), 1 / (6 * x ^ 3)) =
      1 / (12 * ((n : ℝ) + 1) ^ 2) := by
    rw [← hf_eq, integral_Ioi_const_div_pow (by positivity : 0 < (n : ℝ) + 1) (by omega : 2 ≤ 3)]
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    norm_num
    field_simp
    ring
  have hi0 : (∫ x in Set.Ioi (n : ℝ), 1 / (6 * x ^ 3)) = 1 / (12 * (n : ℝ) ^ 2) := by
    rw [← hf_eq, integral_Ioi_const_div_pow hn_pos (by omega : 2 ≤ 3)]
    have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
    norm_num
    field_simp
    ring
  rwa [hi1, hi0] at hbounds

/-- Unshifted cubic tail starting at `k = 0` (`p = n`) strictly exceeds `1 / (12 * n ^ 2)` for
every `1 ≤ n`. -/
theorem one_div_twelve_sq_lt_tsum_one_div_six_cube_add {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * (n : ℝ) ^ 2) < ∑' k : ℕ, 1 / (6 * ((n : ℝ) + (k : ℝ)) ^ 3) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hf_eq : (fun x : ℝ ↦ (1 / 6 : ℝ) / x ^ 3) = (fun x : ℝ ↦ 1 / (6 * x ^ 3)) := by
    ext x; ring
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ ↦ 1 / (6 * x ^ 3)) (Set.Ioi (n : ℝ)) :=
    hf_eq ▸ integrableOn_Ioi_const_div_pow (1 / 6) hn_pos (by omega : 2 ≤ 3)
  have hanti : AntitoneOn (fun x : ℝ ↦ 1 / (6 * x ^ 3)) (Set.Ici (n : ℝ)) := by
    intro x hx y hy hxy
    have hxp : 0 < x := hn_pos.trans_le hx
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hnonneg : ∀ t ∈ Set.Ioi (n : ℝ), 0 ≤ 1 / (6 * t ^ 3) := fun t ht ↦ by
    have htp : 0 < t := hn_pos.trans ht
    positivity
  have hsum_all := hanti.summable_of_integrableOn_Ioi hint hnonneg
  have hsum : Summable (fun k : ℕ ↦ 1 / (6 * ((n : ℝ) + (k : ℝ)) ^ 3)) := by
    refine ((summable_nat_add_iff n).mpr hsum_all).congr fun k ↦ ?_
    push_cast
    ring_nf
  rw [hsum.tsum_eq_zero_add]
  have htail := (tsum_one_div_six_cube_add_one_bounds hn).1
  have htail_eq : (∑' b : ℕ, 1 / (6 * ((n : ℝ) + ((b + 1 : ℕ) : ℝ)) ^ 3)) =
      ∑' k : ℕ, 1 / (6 * ((n : ℝ) + (k + 1 : ℕ)) ^ 3) := rfl
  rw [Nat.cast_zero, add_zero, htail_eq]
  have halg : 1 / (12 * (n : ℝ) ^ 2) <
      1 / (6 * (n : ℝ) ^ 3) + 1 / (12 * ((n : ℝ) + 1) ^ 2) := by
    rw [← sub_pos]
    have hrewrite : 1 / (6 * (n : ℝ) ^ 3) + 1 / (12 * ((n : ℝ) + 1) ^ 2) -
        1 / (12 * (n : ℝ) ^ 2) =
        (2 + 3 * (n : ℝ)) / (12 * (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 2) := by
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [hrewrite]
    positivity
  linarith

/-- Integral-test bounds for the quartic remainder `∑_{k=1}^∞ 1 / (4 * (n + k) ^ 4)` (`1 ≤ n`):
`1 / (12 * (n + 1) ^ 3) < ∑' k, 1 / (4 * (n + k + 1) ^ 4) < 1 / (12 * n ^ 3)`. -/
theorem tsum_one_div_four_fourth_add_one_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * ((n : ℝ) + 1) ^ 3) < (∑' k : ℕ, 1 / (4 * ((n : ℝ) + (k + 1 : ℕ)) ^ 4)) ∧
      (∑' k : ℕ, 1 / (4 * ((n : ℝ) + (k + 1 : ℕ)) ^ 4)) < 1 / (12 * (n : ℝ) ^ 3) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hf_eq : (fun x : ℝ ↦ (1 / 4 : ℝ) / x ^ 4) = (fun x : ℝ ↦ 1 / (4 * x ^ 4)) := by
    ext x; ring
  have hbounds := integral_Ioi_add_one_lt_tsum_lt_integral_Ioi
    (f := fun x : ℝ ↦ 1 / (4 * x ^ 4)) (n := n)
    (by
      intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      have hx0 : 4 * x ^ 4 ≠ 0 := by
        have hxp : 0 < x := hn_pos.trans_le hx
        positivity
      fun_prop (disch := assumption))
    (by
      intro x hx y hy hxy
      have hxp : 0 < x := hn_pos.trans_le hx
      have hyp : 0 < y := hn_pos.trans_le hy
      exact one_div_lt_one_div_of_lt (by positivity) (by gcongr))
    (fun x hx ↦ by
      have hxp : 0 < x := hn_pos.trans_le hx
      positivity)
    (hf_eq ▸ integrableOn_Ioi_const_div_pow (1 / 4) hn_pos (by omega : 2 ≤ 4))
  have hi1 : (∫ x in Set.Ioi ((n : ℝ) + 1), 1 / (4 * x ^ 4)) =
      1 / (12 * ((n : ℝ) + 1) ^ 3) := by
    rw [← hf_eq, integral_Ioi_const_div_pow (by positivity : 0 < (n : ℝ) + 1) (by omega : 2 ≤ 4)]
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    norm_num
    field_simp
    ring
  have hi0 : (∫ x in Set.Ioi (n : ℝ), 1 / (4 * x ^ 4)) = 1 / (12 * (n : ℝ) ^ 3) := by
    rw [← hf_eq, integral_Ioi_const_div_pow hn_pos (by omega : 2 ≤ 4)]
    have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
    norm_num
    field_simp
    ring
  rwa [hi1, hi0] at hbounds

/-! ### 5. Binomial Series and Rational Lower Bound -/

/-- Unconditional rational inequality
`1 / (12 * n ^ 2) - 1 / (4 * n ^ 3) < 1 / (12 * (n + 1) ^ 2) - 1 / (12 * n ^ 3)` for all `1 ≤ n`. -/
theorem one_div_twelve_sq_sub_one_div_four_cube_lt {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * (n : ℝ) ^ 2) - 1 / (4 * (n : ℝ) ^ 3) <
      1 / (12 * ((n : ℝ) + 1) ^ 2) - 1 / (12 * (n : ℝ) ^ 3) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [← sub_pos]
  have hrewrite : (1 / (12 * ((n : ℝ) + 1) ^ 2) - 1 / (12 * (n : ℝ) ^ 3)) -
      (1 / (12 * (n : ℝ) ^ 2) - 1 / (4 * (n : ℝ) ^ 3)) =
      (3 * (n : ℝ) + 2) / (12 * (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 2) := by
    have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [hrewrite]
  positivity

/-- Unsigned `k`-th term `(k + 3) / (12 * n ^ (k + 4))` of the alternating binomial tail series for
`(1 / (12 * (n + 1) ^ 2) - 1 / (12 * n ^ 3)) - (1 / (12 * n ^ 2) - 1 / (4 * n ^ 3))`. -/
noncomputable def binomialTailTerm (n k : ℕ) : ℝ :=
  ((k : ℝ) + 3) / (12 * (n : ℝ) ^ (k + 4))

/-- Definitional unfolding of `binomialTailTerm`. -/
theorem binomialTailTerm_def (n k : ℕ) :
    binomialTailTerm n k = ((k : ℝ) + 3) / (12 * (n : ℝ) ^ (k + 4)) := by
  rfl

/-- Leading `k = 0` term of `binomialTailTerm`: `1 / (4 * n ^ 4)`. -/
@[simp]
theorem binomialTailTerm_zero (n : ℕ) :
    binomialTailTerm n 0 = 1 / (4 * (n : ℝ) ^ 4) := by
  rw [binomialTailTerm]
  norm_num
  ring

/-- Second `k = 1` term of `binomialTailTerm`: `1 / (3 * n ^ 5)`. -/
@[simp]
theorem binomialTailTerm_one (n : ℕ) :
    binomialTailTerm n 1 = 1 / (3 * (n : ℝ) ^ 5) := by
  rw [binomialTailTerm]
  norm_num
  ring

/-- For `2 ≤ n`, `binomialTailTerm n k` is strictly decreasing in `k`. -/
theorem strictAnti_binomialTailTerm {n : ℕ} (hn : 2 ≤ n) :
    StrictAnti (binomialTailTerm n) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [binomialTailTerm, binomialTailTerm]
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hlin : (k : ℝ) + 1 + 3 < ((k : ℝ) + 3) * 2 := by linarith
  have hmul : ((k : ℝ) + 3) * 2 ≤ ((k : ℝ) + 3) * (n : ℝ) := by gcongr
  calc
    ((k : ℝ) + 1 + 3) * (12 * (n : ℝ) ^ (k + 4))
      < (((k : ℝ) + 3) * (n : ℝ)) * (12 * (n : ℝ) ^ (k + 4)) :=
        mul_lt_mul_of_pos_right (hlin.trans_le hmul) (by positivity)
    _ = ((k : ℝ) + 3) * (12 * (n : ℝ) ^ (k + 1 + 4)) := by
        rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]
        ring

/-- For `2 ≤ n`, `binomialTailTerm n k → 0` as `k → ∞`. -/
theorem tendsto_binomialTailTerm_zero {n : ℕ} (hn : 2 ≤ n) :
    Filter.Tendsto (binomialTailTerm n) Filter.atTop (nhds 0) := by
  have hpow := summable_pow_mul_geometric_of_norm_lt_one 1
    (r := 1 / (n : ℝ)) (by
      have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (div_lt_one (by positivity)).mpr hn1)
  have hgeom := summable_geometric_of_lt_one (r := 1 / (n : ℝ)) (by positivity) (by
      have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
      exact (div_lt_one (by positivity)).mpr hn1)
  have hsum : Summable (binomialTailTerm n) := by
    have hc := (hpow.add (hgeom.mul_left 3)).mul_left (1 / (12 * (n : ℝ) ^ 4))
    refine hc.congr fun k ↦ ?_
    rw [binomialTailTerm, one_div_pow]
    simp only [pow_one]
    rw [pow_add]
    ring
  exact hsum.tendsto_atTop_zero

/-- Alternating binomial tail series expansion of
`(1 / (12 * (n + 1) ^ 2) - 1 / (12 * n ^ 3)) - (1 / (12 * n ^ 2) - 1 / (4 * n ^ 3))` for
`2 ≤ n`. -/
theorem hasSum_alternating_binomialTailTerm {n : ℕ} (hn : 2 ≤ n) :
    HasSum (fun k ↦ (-1 : ℝ) ^ k * binomialTailTerm n k)
      ((1 / (12 * ((n : ℝ) + 1) ^ 2) - 1 / (12 * (n : ℝ) ^ 3)) -
        (1 / (12 * (n : ℝ) ^ 2) - 1 / (4 * (n : ℝ) ^ 3))) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hr_norm : ‖-(1 / (n : ℝ))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hn_pos)]
    exact (div_lt_one hn_pos).mpr hn1
  have hchoose := hasSum_choose_mul_geometric_of_norm_lt_one 1 hr_norm
  have hshift := (hasSum_nat_add_iff' 2).mpr hchoose
  have hscaled := hshift.mul_left (1 / (12 * (n : ℝ) ^ 2))
  convert hscaled using 1
  · ext k
    rw [binomialTailTerm, show k + 2 + 1 = k + 3 by omega, Nat.choose_one_right,
      neg_eq_neg_one_mul (1 / (n : ℝ)), mul_pow, one_div_pow]
    have hp : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by rw [pow_add]; norm_num
    have hnk4 : (n : ℝ) ^ (k + 4) ≠ 0 := pow_ne_zero (k + 4) hn0
    have hnk2 : (n : ℝ) ^ (k + 2) ≠ 0 := pow_ne_zero (k + 2) hn0
    rw [hp]
    push_cast
    field_simp
    rw [show k + 4 = (k + 2) + 2 by omega, pow_add (n : ℝ) (k + 2) 2]
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_one_right, sub_neg_eq_add]
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have h1r_ne : 1 + 1 / (n : ℝ) ≠ 0 := by positivity
    norm_num
    field_simp
    ring

/-- At `n = 1`, the ordered partial sums `∑ k ∈ range m, (-1) ^ k * binomialTailTerm 1 k` do not
converge to any real limit. -/
theorem not_exists_tendsto_sum_alternating_binomialTailTerm_one :
    ¬ ∃ S : ℝ, Filter.Tendsto
      (fun m ↦ ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * binomialTailTerm 1 k)
      Filter.atTop (nhds S) := by
  rintro ⟨S, hS⟩
  have hzero := (tendsto_term_zero_of_tendsto_sum_range hS).norm
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs] at hzero
  rw [Metric.tendsto_atTop] at hzero
  obtain ⟨N, hN⟩ := hzero (1 / 12) (by positivity)
  have hdist := hN N le_rfl
  rw [Real.dist_eq] at hdist
  simp only [abs_zero, sub_zero, abs_abs] at hdist
  have hval : |binomialTailTerm 1 N| ≥ 3 / 12 := by
    rw [binomialTailTerm, Nat.cast_one, one_pow, mul_one, abs_of_pos (by positivity)]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  linarith

/-- At `n = 1`, the alternating binomial tail series `∑ (-1) ^ k * binomialTailTerm 1 k` diverges
because its general term grows unboundedly in magnitude. -/
theorem not_summable_alternating_binomialTailTerm_one :
    ¬ Summable (fun k ↦ (-1 : ℝ) ^ k * binomialTailTerm 1 k) :=
  fun hs ↦ not_exists_tendsto_sum_alternating_binomialTailTerm_one ⟨_, hs.hasSum.tendsto_sum_nat⟩

end Papers.arxiv_2204_09226
