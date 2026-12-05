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

public import Papers.arxiv_2204_09226.PlanarRegions
public import Papers.arxiv_2204_09226.SeriesEstimates

/-!
# Quadratic Harmonic Approximation and Error Bounds

This module completes the formalization of Mark B. Villarino, *A Quadratic Harmonic Approximation*
(`arXiv:2204.09226v1`), uniting the two-dimensional Lebesgue area decomposition from
`PlanarRegions.lean` with the analytic kernel, Leibniz alternating-series, integral-test, and
binomial-tail estimates from `SeriesEstimates.lean`. All declarations are proved unconditionally in
standard Lean axioms.

Starting from the exact geometric identity
$$H_n = \ln n + \gamma + \frac{1}{2n} - \sum_{p=n}^\infty \sigma_p$$
for $n \ge 1$, where $\sigma_p$ is the two-dimensional Lebesgue area (`sliverArea p`) of the sliver
between $y = 1 / x$ and its secant chord on $[p, p + 1]$, we establish:
1. the bridge $\sigma_n = \text{sliverKernel}(1 / n)$ and its convergent alternating power-series
   expansion for $n \ge 2$;
2. the strict cubic-quartic enclosure $\frac{1}{6n^3} - \frac{1}{4n^4} < \sigma_n < \frac{1}{6n^3}$
   for all $n \ge 1$ (together with its direct Leibniz proof for $n \ge 2$) and the sharper
   telescoping upper bound $\sigma_n < \frac{1}{12n^2} - \frac{1}{12(n+1)^2}$;
3. two-sided bounds on both the shifted sliver remainder $\sum_{p=n+1}^\infty \sigma_p$ and the
   full sliver tail $\sum_{p=n}^\infty \sigma_p$:
   $$\frac{1}{12(n+1)^2} - \frac{1}{12n^3} < \sum_{p=n}^\infty \sigma_p < \frac{1}{12n^2};$$
4. strict positivity and cubic upper bound $0 < \varepsilon_n < \frac{1}{4n^3}$ for the quadratic
   approximation error $\varepsilon_n = \frac{1}{12n^2} - \sum_{p=n}^\infty \sigma_p$, yielding the
   main quadratic harmonic approximation
   $$H_n = \ln n + \gamma + \frac{1}{2n} - \frac{1}{12n^2} + \varepsilon_n, \qquad
     0 < \varepsilon_n < \frac{1}{4n^3};$$
5. Young's linear harmonic approximation
   $$H_n = \ln n + \gamma + \frac{1}{2(n + \theta_n)}, \qquad 0 < \theta_n < 1,$$
   and a joint benchmark at $n = 2$ connecting the planar area decomposition, quadratic harmonic
   formula, error bounds, and Young's parameter.

## Main declarations

* `Papers.arxiv_2204_09226.sliverArea_eq_sliverKernel_one_div`,
  `Papers.arxiv_2204_09226.hasSum_alternating_sliverSeriesTerm_sliverArea`,
  `Papers.arxiv_2204_09226.tsum_alternating_sliverSeriesTerm_eq_sliverArea`: identification of the
  planar Lebesgue area `sliverArea n` with `sliverKernel (1 / n)` for $n \ge 1$ and its alternating
  series expansion for $n \ge 2$.
* `Papers.arxiv_2204_09226.sliverArea_gt_cubic_sub_quartic`,
  `Papers.arxiv_2204_09226.sliverArea_lt_cubic`,
  `Papers.arxiv_2204_09226.sliverArea_bounds`,
  `Papers.arxiv_2204_09226.sliverArea_bounds_of_two_le_via_leibniz`,
  `Papers.arxiv_2204_09226.sliverArea_lt_quadratic_telescoping`: strict two-sided bounds and
  quadratic-telescoping upper bound on $\sigma_n$.
* `Papers.arxiv_2204_09226.sliverTail_succ_bounds`,
  `Papers.arxiv_2204_09226.sliverTail_gt`,
  `Papers.arxiv_2204_09226.sliverTail_lt`,
  `Papers.arxiv_2204_09226.sliverTail_bounds`,
  `Papers.arxiv_2204_09226.tsum_sliverArea_subtype_bounds`: two-sided bounds on the shifted and
  unshifted sliver area tails for all $n \ge 1$.
* `Papers.arxiv_2204_09226.one_div_forty_eight_lt_tsum_sliverArea_succ`,
  `Papers.arxiv_2204_09226.not_tsum_sliverArea_succ_lt_one_div_twelve_sq`,
  `Papers.arxiv_2204_09226.not_pos_literal_quadraticError`: counterexamples refuting the literal
  unshifted index $\sum_{k=1}^\infty \sigma_k$ for all $n \ge 2$.
* `Papers.arxiv_2204_09226.quadraticError`,
  `Papers.arxiv_2204_09226.quadraticError_def`,
  `Papers.arxiv_2204_09226.quadraticError_one`,
  `Papers.arxiv_2204_09226.quadraticError_eq_harmonic_sub`,
  `Papers.arxiv_2204_09226.quadraticError_pos`,
  `Papers.arxiv_2204_09226.quadraticError_lt`,
  `Papers.arxiv_2204_09226.quadraticError_bounds`,
  `Papers.arxiv_2204_09226.quadraticError_lt_of_two_le_via_binomial`,
  `Papers.arxiv_2204_09226.tendsto_quadraticError_zero`: the quadratic harmonic error term
  $\varepsilon_n$ and its strict enclosure $0 < \varepsilon_n < \frac{1}{4n^3}$.
* `Papers.arxiv_2204_09226.harmonic_eq_quadratic_approx_add_error`,
  `Papers.arxiv_2204_09226.quadratic_harmonic_approximation`,
  `Papers.arxiv_2204_09226.harmonic_quadratic_bounds`: the main quadratic harmonic approximation
  and its explicit two-sided harmonic inequality.
* `Papers.arxiv_2204_09226.youngTheta`,
  `Papers.arxiv_2204_09226.youngTheta_def`,
  `Papers.arxiv_2204_09226.youngTheta_one`,
  `Papers.arxiv_2204_09226.youngTheta_bounds`,
  `Papers.arxiv_2204_09226.harmonic_eq_log_add_euler_add_youngTheta`,
  `Papers.arxiv_2204_09226.young_linear_harmonic_approximation`,
  `Papers.arxiv_2204_09226.quadratic_approx_benchmark_two`: Young's linear harmonic approximation
  and the joint intended-domain benchmark at $n = 2$.

## Source correspondence

* Section 1, unnumbered display `eq:young` (`main.tex`, lines 117–122):
  `youngTheta`, `youngTheta_def`, `youngTheta_one`, `youngTheta_bounds`,
  `harmonic_eq_log_add_euler_add_youngTheta`, `young_linear_harmonic_approximation`.
* Section 1, Theorem 1 (`th:quadratic`, `eq:quadratic`, `main.tex`, lines 129–137):
  `harmonic_eq_quadratic_approx_add_error`, `quadratic_harmonic_approximation`,
  `harmonic_quadratic_bounds`, `quadratic_approx_benchmark_two`.
* Section 2, sliver kernel bridge and alternating expansion (`main.tex`, lines 235–248):
  `sliverArea_eq_sliverKernel_one_div`, `hasSum_alternating_sliverSeriesTerm_sliverArea`,
  `tsum_alternating_sliverSeriesTerm_eq_sliverArea`.
* Section 2, Equation (7) (`eq:sigma-error`, `main.tex`, lines 263–267):
  `sliverArea_gt_cubic_sub_quartic`, `sliverArea_lt_cubic`, `sliverArea_bounds`,
  `sliverArea_bounds_of_two_le_via_leibniz`, `sliverArea_lt_quadratic_telescoping`.
* Section 2, Equation (8) (`eq:sigma-error-1`, `main.tex`, lines 268–285):
  `sliverTail_succ_bounds`, `sliverTail_gt`, `sliverTail_lt`, `sliverTail_bounds`,
  `tsum_sliverArea_subtype_bounds`.
* Section 2, quadratic error definition and Equation (9) (`eq:epsilon`, `main.tex`, lines 286–308):
  `quadraticError`, `quadraticError_def`, `quadraticError_one`, `quadraticError_eq_harmonic_sub`,
  `quadraticError_pos`, `quadraticError_lt`, `quadraticError_bounds`,
  `quadraticError_lt_of_two_le_via_binomial`, `tendsto_quadraticError_zero`.

## Formalization Notes

* Section 2, Equation (8) (`eq:sigma-error-1`, `arXiv:2204.09226v1`, line 282) and inline
  definition of $\varepsilon_n$ (`arXiv:2204.09226v1`, line 301): both displays write the infinite
  sum as $\sum_{n=1}^\infty \sigma_n$, reusing the free parameter $n$ as a bound summation index
  starting at $1$ instead of $\sum_{p=n}^\infty \sigma_p$. Taken literally as the unshifted series
  $\sum_{k=1}^\infty \sigma_k = \gamma - \frac{1}{2}$, the sum strictly exceeds $\frac{1}{48}$
  (`one_div_forty_eight_lt_tsum_sliverArea_succ`), so $\sum_{k=1}^\infty \sigma_k < \frac{1}{12n^2}$
  and $0 < \frac{1}{12n^2} - \sum_{k=1}^\infty \sigma_k$ fail for every $n \ge 2$
  (`not_tsum_sliverArea_succ_lt_one_div_twelve_sq`, `not_pos_literal_quadraticError`). In addition,
  applying the integral-test remainder inequality $R_n = \sum_{k=1}^\infty f(n + k)$ to
  $\frac{1}{6x^3}$ and $\frac{1}{4x^4}$ directly bounds the shifted remainder
  $\sum_{p=n+1}^\infty \sigma_p$ (`sliverTail_succ_bounds`). The intended enclosure for the full
  tail $\sum_{p=n}^\infty \sigma_p$ (`sliverTail_bounds`, `tsum_sliverArea_subtype_bounds`) holds
  for all $n \ge 1$ by combining `sliverTail_succ_bounds` with $\sigma_n > 0$ for the lower bound
  and telescoping `sliverArea_lt_quadratic_telescoping` for the upper bound.
* Section 2, Leibniz and binomial series steps (`arXiv:2204.09226v1`, lines 242–267 and 288–299):
  the power-series and binomial-series expansions converge for $n \ge 2$
  (`sliverArea_bounds_of_two_le_via_leibniz`, `quadraticError_lt_of_two_le_via_binomial`), whereas
  at $n = 1$ the series lie at the radius-of-convergence boundary $1 / n = 1$ and diverge (proved
  in `SeriesEstimates.lean`). The resulting algebraic inequalities for $\sigma_n$,
  $\sum_{p=n}^\infty \sigma_p$, and $\varepsilon_n$, as well as Theorem 1, nevertheless hold for
  all $n \ge 1$ (`sliverArea_bounds`, `sliverTail_bounds`, `quadraticError_bounds`,
  `quadratic_harmonic_approximation`).
-/

public section

namespace Papers.arxiv_2204_09226

/-! ### 1. Bridge Between Planar Sliver Area and Analytic Kernel / Alternating Series -/

/-- For every integer $n \ge 1$, the two-dimensional Lebesgue sliver area `sliverArea n` coincides
with the analytic kernel `sliverKernel (1 / n)`. -/
theorem sliverArea_eq_sliverKernel_one_div {n : ℕ} (hn : 1 ≤ n) :
    sliverArea n = sliverKernel (1 / (n : ℝ)) := by
  rw [sliverArea_eq_log hn, sliverKernel_one_div hn]

/-- For $n \ge 2$, the alternating power series $\sum_{k=0}^\infty (-1)^k a_{n,k}$ with unsigned
coefficients `sliverSeriesTerm n k` converges to the planar Lebesgue area `sliverArea n`. -/
theorem hasSum_alternating_sliverSeriesTerm_sliverArea {n : ℕ} (hn : 2 ≤ n) :
    HasSum (fun k ↦ (-1 : ℝ) ^ k * sliverSeriesTerm n k) (sliverArea n) := by
  rw [sliverArea_eq_sliverKernel_one_div (by omega : 1 ≤ n)]
  exact hasSum_alternating_sliverSeriesTerm hn

/-- Evaluation of the alternating power series $\sum_{k=0}^\infty (-1)^k a_{n,k}$ as `sliverArea n`
for $n \ge 2$. -/
theorem tsum_alternating_sliverSeriesTerm_eq_sliverArea {n : ℕ} (hn : 2 ≤ n) :
    (∑' k, (-1 : ℝ) ^ k * sliverSeriesTerm n k) = sliverArea n :=
  (hasSum_alternating_sliverSeriesTerm_sliverArea hn).tsum_eq

/-! ### 2. Two-Sided Cubic-Quartic and Telescoping Bounds on `sliverArea` -/

/-- Strict lower bound $\frac{1}{6n^3} - \frac{1}{4n^4} < \sigma_n$ on the sliver area for every
integer $n \ge 1$. -/
theorem sliverArea_gt_cubic_sub_quartic {n : ℕ} (hn : 1 ≤ n) :
    1 / (6 * (n : ℝ) ^ 3) - 1 / (4 * (n : ℝ) ^ 4) < sliverArea n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [sliverArea_eq_sliverKernel_one_div hn]
  refine lt_of_eq_of_lt ?_ (sliverKernel_gt_cubic_sub_quartic (one_div_pos.mpr hn_pos))
  rw [one_div_pow, one_div_pow, div_div, div_div]
  ring

/-- Strict cubic upper bound $\sigma_n < \frac{1}{6n^3}$ on the sliver area for every integer
$n \ge 1$. -/
theorem sliverArea_lt_cubic {n : ℕ} (hn : 1 ≤ n) :
    sliverArea n < 1 / (6 * (n : ℝ) ^ 3) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [sliverArea_eq_sliverKernel_one_div hn]
  refine (sliverKernel_lt_cubic (one_div_pos.mpr hn_pos)).trans_eq ?_
  rw [one_div_pow, div_div, mul_comm]

/-- Combined strict two-sided enclosure
$\frac{1}{6n^3} - \frac{1}{4n^4} < \sigma_n < \frac{1}{6n^3}$ valid for every integer $n \ge 1$. -/
theorem sliverArea_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (6 * (n : ℝ) ^ 3) - 1 / (4 * (n : ℝ) ^ 4) < sliverArea n ∧
      sliverArea n < 1 / (6 * (n : ℝ) ^ 3) :=
  ⟨sliverArea_gt_cubic_sub_quartic hn, sliverArea_lt_cubic hn⟩

/-- Direct derivation of $\frac{1}{6n^3} - \frac{1}{4n^4} < \sigma_n < \frac{1}{6n^3}$ for $n \ge 2$
from Leibniz's alternating-series convergence and truncation bounds applied to
`sliverSeriesTerm n`. -/
theorem sliverArea_bounds_of_two_le_via_leibniz {n : ℕ} (hn : 2 ≤ n) :
    1 / (6 * (n : ℝ) ^ 3) - 1 / (4 * (n : ℝ) ^ 4) < sliverArea n ∧
      sliverArea n < 1 / (6 * (n : ℝ) ^ 3) := by
  obtain ⟨S, hS⟩ := leibniz_alternating_series (strictAnti_sliverSeriesTerm hn).antitone
    (tendsto_sliverSeriesTerm_zero hn)
  have hS_eq : S = sliverArea n :=
    tendsto_nhds_unique hS (hasSum_alternating_sliverSeriesTerm_sliverArea hn).tendsto_sum_nat
  simpa only [sliverSeriesTerm_zero, sliverSeriesTerm_one, hS_eq] using
    leibniz_strict_bounds_of_hasSum (strictAnti_sliverSeriesTerm hn)
      (hS_eq.symm ▸ hasSum_alternating_sliverSeriesTerm_sliverArea hn)

/-- Sharper quadratic-telescoping upper bound
$\sigma_n < \frac{1}{12n^2} - \frac{1}{12(n + 1)^2}$ valid for every integer $n \ge 1$. -/
theorem sliverArea_lt_quadratic_telescoping {n : ℕ} (hn : 1 ≤ n) :
    sliverArea n < 1 / (12 * (n : ℝ) ^ 2) - 1 / (12 * ((n : ℝ) + 1) ^ 2) := by
  rw [sliverArea_eq_sliverKernel_one_div hn]
  exact sliverKernel_one_div_lt_telescoping hn

/-! ### 3. Sliver Tail Bounds and Disproof of the Literal Unshifted Sum -/

private lemma summable_of_tsum_pos {f : ℕ → ℝ} (hpos : 0 < ∑' k : ℕ, f k) :
    Summable f := by
  by_contra hns
  rw [tsum_eq_zero_of_not_summable hns] at hpos
  exact lt_irrefl 0 hpos

private lemma tsum_lt_tsum_of_forall_lt {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (hfg : ∀ k : ℕ, f k < g k) :
    (∑' k : ℕ, f k) < ∑' k : ℕ, g k := by
  let d : ℕ → ℝ := fun k ↦ g k - f k
  have hd : HasSum d ((∑' k : ℕ, g k) - ∑' k : ℕ, f k) := hg.hasSum.sub hf.hasSum
  have hd0_le : d 0 ≤ (∑' k : ℕ, g k) - ∑' k : ℕ, f k := by
    rw [← hd.tsum_eq]
    simpa only [Finset.sum_singleton] using
      hd.summable.sum_le_tsum ({0} : Finset ℕ) (fun k _ ↦ sub_nonneg.mpr (hfg k).le)
  have hd0_pos : 0 < d 0 := sub_pos.mpr (hfg 0)
  linarith

/-- Two-sided enclosure
$\frac{1}{12(n + 1)^2} - \frac{1}{12n^3} < \sum_{p=n+1}^\infty \sigma_p < \frac{1}{12n^2}$ for the
shifted sliver remainder `sliverTail (n + 1)` when $n \ge 1$, obtained directly from the
cubic-quartic sliver bounds and the integral-test remainder estimates. -/
theorem sliverTail_succ_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * ((n : ℝ) + 1) ^ 2) - 1 / (12 * (n : ℝ) ^ 3) < sliverTail (n + 1) ∧
      sliverTail (n + 1) < 1 / (12 * (n : ℝ) ^ 2) := by
  have hcube := tsum_one_div_six_cube_add_one_bounds hn
  have hquart := tsum_one_div_four_fourth_add_one_bounds hn
  have hsum_u : Summable (fun k : ℕ ↦ 1 / (6 * ((n : ℝ) + (k + 1 : ℕ)) ^ 3)) :=
    summable_of_tsum_pos ((by positivity : (0 : ℝ) < 1 / (12 * ((n : ℝ) + 1) ^ 2)).trans hcube.1)
  have hsum_v : Summable (fun k : ℕ ↦ 1 / (4 * ((n : ℝ) + (k + 1 : ℕ)) ^ 4)) :=
    summable_of_tsum_pos ((by positivity : (0 : ℝ) < 1 / (12 * ((n : ℝ) + 1) ^ 3)).trans hquart.1)
  have hsum_s : Summable (fun k : ℕ ↦ sliverArea (n + (k + 1))) := by
    refine (summable_sliverArea_add (n := n + 1) (by omega)).congr fun k ↦ ?_
    congr 1
    omega
  have h_lower_term : ∀ k : ℕ,
      1 / (6 * ((n : ℝ) + (k + 1 : ℕ)) ^ 3) - 1 / (4 * ((n : ℝ) + (k + 1 : ℕ)) ^ 4) <
        sliverArea (n + (k + 1)) := by
    intro k
    have hb := sliverArea_gt_cubic_sub_quartic (n := n + (k + 1)) (by omega)
    rwa [Nat.cast_add] at hb
  have h_upper_term : ∀ k : ℕ,
      sliverArea (n + (k + 1)) < 1 / (6 * ((n : ℝ) + (k + 1 : ℕ)) ^ 3) := by
    intro k
    have hb := sliverArea_lt_cubic (n := n + (k + 1)) (by omega)
    rwa [Nat.cast_add] at hb
  have htsum_sub :
      (∑' k : ℕ, (1 / (6 * ((n : ℝ) + (k + 1 : ℕ)) ^ 3) -
        1 / (4 * ((n : ℝ) + (k + 1 : ℕ)) ^ 4))) =
        (∑' k : ℕ, 1 / (6 * ((n : ℝ) + (k + 1 : ℕ)) ^ 3)) -
          ∑' k : ℕ, 1 / (4 * ((n : ℝ) + (k + 1 : ℕ)) ^ 4) :=
    (hsum_u.hasSum.sub hsum_v.hasSum).tsum_eq
  have hlt_lower := tsum_lt_tsum_of_forall_lt (hsum_u.sub hsum_v) hsum_s h_lower_term
  have hlt_upper := tsum_lt_tsum_of_forall_lt hsum_s hsum_u h_upper_term
  rw [htsum_sub, ← sliverTail_eq_tsum_add_one hn] at hlt_lower
  rw [← sliverTail_eq_tsum_add_one hn] at hlt_upper
  exact ⟨by linarith [hcube.1, hquart.2], hlt_upper.trans hcube.2⟩

/-- Strict lower bound
$\frac{1}{12(n + 1)^2} - \frac{1}{12n^3} < \sum_{p=n}^\infty \sigma_p$ on the full sliver tail
`sliverTail n` for every integer $n \ge 1$. -/
theorem sliverTail_gt {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * ((n : ℝ) + 1) ^ 2) - 1 / (12 * (n : ℝ) ^ 3) < sliverTail n := by
  rw [sliverTail_eq_add_succ hn]
  linarith [sliverArea_pos hn, (sliverTail_succ_bounds hn).1]

private lemma hasSum_quadratic_telescoping {n : ℕ} (hn : 1 ≤ n) :
    HasSum
      (fun k : ℕ ↦
        1 / (12 * ((n + k : ℕ) : ℝ) ^ 2) - 1 / (12 * (((n + k : ℕ) : ℝ) + 1) ^ 2))
      (1 / (12 * (n : ℝ) ^ 2)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hpart : ∀ m : ℕ,
        (∑ k ∈ Finset.range m,
          (1 / (12 * ((n + k : ℕ) : ℝ) ^ 2) - 1 / (12 * (((n + k : ℕ) : ℝ) + 1) ^ 2))) =
          1 / (12 * (n : ℝ) ^ 2) - 1 / (12 * ((n + m : ℕ) : ℝ) ^ 2) := by
      intro m
      induction m with
      | zero =>
        simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, show n + (m + 1) = (n + m) + 1 by omega]
        push_cast
        ring
    simp_rw [hpart]
    have hlim : Filter.Tendsto (fun m : ℕ ↦ 1 / (12 * ((n + m : ℕ) : ℝ) ^ 2))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_) tendsto_one_div_nat_add_one
      have hm1 : (m : ℝ) + 1 ≤ (n + m : ℕ) := by
        exact_mod_cast (by omega : m + 1 ≤ n + m)
      have hsq : (m : ℝ) + 1 ≤ 12 * ((n + m : ℕ) : ℝ) ^ 2 := by
        nlinarith
      exact one_div_le_one_div_of_le (by positivity) hsq
    simpa using tendsto_const_nhds.sub hlim
  · intro k
    have hnk_pos : (0 : ℝ) < (n + k : ℕ) := Nat.cast_pos.mpr (by omega)
    have hle : 1 / (12 * (((n + k : ℕ) : ℝ) + 1) ^ 2) ≤ 1 / (12 * ((n + k : ℕ) : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr; linarith)
    linarith

/-- Strict quadratic upper bound $\sum_{p=n}^\infty \sigma_p < \frac{1}{12n^2}$ on the full sliver
tail `sliverTail n` for every integer $n \ge 1$. -/
theorem sliverTail_lt {n : ℕ} (hn : 1 ≤ n) :
    sliverTail n < 1 / (12 * (n : ℝ) ^ 2) := by
  have htel := hasSum_quadratic_telescoping hn
  have hlt := tsum_lt_tsum_of_forall_lt (summable_sliverArea_add hn) htel.summable fun k ↦
    sliverArea_lt_quadratic_telescoping (hn.trans (Nat.le_add_right n k))
  rwa [← sliverTail_def, htel.tsum_eq] at hlt

/-- Combined strict two-sided enclosure
$\frac{1}{12(n + 1)^2} - \frac{1}{12n^3} < \sum_{p=n}^\infty \sigma_p < \frac{1}{12n^2}$ on
`sliverTail n` for every integer $n \ge 1$. -/
theorem sliverTail_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * ((n : ℝ) + 1) ^ 2) - 1 / (12 * (n : ℝ) ^ 3) < sliverTail n ∧
      sliverTail n < 1 / (12 * (n : ℝ) ^ 2) :=
  ⟨sliverTail_gt hn, sliverTail_lt hn⟩

/-- Subtype-indexed form
$\frac{1}{12(n + 1)^2} - \frac{1}{12n^3} < \sum_{p \ge n} \sigma_p < \frac{1}{12n^2}$ of the sliver
tail bounds for every integer $n \ge 1$. -/
theorem tsum_sliverArea_subtype_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * ((n : ℝ) + 1) ^ 2) - 1 / (12 * (n : ℝ) ^ 3) <
        (∑' p : {p : ℕ // n ≤ p}, sliverArea p) ∧
      (∑' p : {p : ℕ // n ≤ p}, sliverArea p) < 1 / (12 * (n : ℝ) ^ 2) := by
  rw [← sliverTail_eq_tsum_subtype]
  exact sliverTail_bounds hn

/-- Concrete lower bound $\frac{1}{48} < \sum_{k=0}^\infty \sigma_{k + 1}$ on the unshifted total
sliver series $\sum_{p=1}^\infty \sigma_p = \gamma - \frac{1}{2}$. -/
theorem one_div_forty_eight_lt_tsum_sliverArea_succ :
    (1 : ℝ) / 48 < ∑' k : ℕ, sliverArea (k + 1) := by
  have h0 := tsum_sliverArea_add_one_zero
  have h1 := sliverTail_one
  have hsplit := sliverTail_eq_add_succ (n := 1) le_rfl
  have hs1 := sliverArea_one
  have htail2 : 0 < sliverTail 2 := sliverTail_pos (by omega : 1 ≤ 2)
  have hlog2 := Real.log_two_lt_d9
  linarith

/-- Refutation of the literal unshifted upper bound
$\sum_{k=0}^\infty \sigma_{k + 1} < \frac{1}{12n^2}$ for every integer $n \ge 2$. -/
theorem not_tsum_sliverArea_succ_lt_one_div_twelve_sq {n : ℕ} (hn : 2 ≤ n) :
    ¬ ((∑' k : ℕ, sliverArea (k + 1)) < 1 / (12 * (n : ℝ) ^ 2)) := by
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hle : 1 / (12 * (n : ℝ) ^ 2) ≤ (1 : ℝ) / 48 := by
    have h48 : (48 : ℝ) ≤ 12 * (n : ℝ) ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) h48
  linarith [one_div_forty_eight_lt_tsum_sliverArea_succ]

/-! ### 4. Quadratic Error Term and Strict Cubic Enclosure -/

/-- The error term $\varepsilon_n := \frac{1}{12n^2} - \sum_{p=n}^\infty \sigma_p$ in the quadratic
harmonic approximation. -/
noncomputable def quadraticError (n : ℕ) : ℝ :=
  1 / (12 * (n : ℝ) ^ 2) - sliverTail n

/-- Definitional unfolding of `quadraticError`. -/
theorem quadraticError_def (n : ℕ) :
    quadraticError n = 1 / (12 * (n : ℝ) ^ 2) - sliverTail n := by
  rfl

/-- Exact evaluation $\varepsilon_1 = \frac{7}{12} - \gamma$ of `quadraticError` at $n = 1$. -/
@[simp, grind =]
theorem quadraticError_one :
    quadraticError 1 = 7 / 12 - Real.eulerMascheroniConstant := by
  rw [quadraticError_def, sliverTail_one]
  norm_num
  ring

/-- Exact expression of `quadraticError n` as the difference between $H_n$ and the quadratic
approximant $\ln n + \gamma + \frac{1}{2n} - \frac{1}{12n^2}$ for $n \ge 1$. -/
theorem quadraticError_eq_harmonic_sub {n : ℕ} (hn : 1 ≤ n) :
    quadraticError n =
      (harmonic n : ℝ) -
        (Real.log n + Real.eulerMascheroniConstant + 1 / (2 * (n : ℝ)) -
          1 / (12 * (n : ℝ) ^ 2)) := by
  rw [quadraticError_def]
  linarith [harmonic_eq_log_add_euler_add_one_div_two_mul_sub_sliverTail hn]

/-- Strict positivity $0 < \varepsilon_n$ of the quadratic harmonic error for every integer
$n \ge 1$. -/
theorem quadraticError_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < quadraticError n := by
  rw [quadraticError_def]
  linarith [sliverTail_lt hn]

/-- Strict cubic upper bound $\varepsilon_n < \frac{1}{4n^3}$ on the quadratic harmonic error for
every integer $n \ge 1$. -/
theorem quadraticError_lt {n : ℕ} (hn : 1 ≤ n) :
    quadraticError n < 1 / (4 * (n : ℝ) ^ 3) := by
  rw [quadraticError_def]
  linarith [sliverTail_gt hn, one_div_twelve_sq_sub_one_div_four_cube_lt hn]

/-- Combined strict enclosure $0 < \varepsilon_n < \frac{1}{4n^3}$ for `quadraticError n` when
$n \ge 1$. -/
theorem quadraticError_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 < quadraticError n ∧ quadraticError n < 1 / (4 * (n : ℝ) ^ 3) :=
  ⟨quadraticError_pos hn, quadraticError_lt hn⟩

/-- Derivation of $\varepsilon_n < \frac{1}{4n^3}$ for $n \ge 2$ directly via the alternating
binomial tail series `hasSum_alternating_binomialTailTerm` and Leibniz's truncation inequality. -/
theorem quadraticError_lt_of_two_le_via_binomial {n : ℕ} (hn : 2 ≤ n) :
    quadraticError n < 1 / (4 * (n : ℝ) ^ 3) := by
  have hleib := (leibniz_strict_bounds_of_hasSum (strictAnti_binomialTailTerm hn)
    (hasSum_alternating_binomialTailTerm hn)).1
  have hpos : 0 < binomialTailTerm n 0 - binomialTailTerm n 1 :=
    sub_pos.mpr (strictAnti_binomialTailTerm hn Nat.zero_lt_one)
  rw [quadraticError_def]
  linarith [sliverTail_gt (by omega : 1 ≤ n)]

/-- Asymptotic vanishing $\lim_{n \to \infty} \varepsilon_n = 0$ of `quadraticError`. -/
theorem tendsto_quadraticError_zero :
    Filter.Tendsto quadraticError Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto (fun n : ℕ ↦ 1 / (4 * (n : ℝ) ^ 3)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_)
      (tendsto_const_div_atTop_nhds_zero_nat 1)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hle : (n : ℝ) ≤ 4 * (n : ℝ) ^ 3 := by
        rw [pow_succ]
        nlinarith
      exact one_div_le_one_div_of_le (by positivity) hle
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (quadraticError_pos hn).le
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (quadraticError_lt hn).le

/-- Refutation of positivity for the literal unshifted expression
$\frac{1}{12n^2} - \sum_{k=0}^\infty \sigma_{k + 1}$ for every integer $n \ge 2$. -/
theorem not_pos_literal_quadraticError {n : ℕ} (hn : 2 ≤ n) :
    ¬ (0 < 1 / (12 * (n : ℝ) ^ 2) - ∑' k : ℕ, sliverArea (k + 1)) := by
  have h := not_tsum_sliverArea_succ_lt_one_div_twelve_sq hn
  linarith

/-! ### 5. Main Quadratic Approximation, Young's Linear Formula, and `n = 2` Benchmark -/

/-- Explicit quadratic harmonic approximation identity
$H_n = \ln n + \gamma + \frac{1}{2n} - \frac{1}{12n^2} + \varepsilon_n$ for every integer
$n \ge 1$. -/
theorem harmonic_eq_quadratic_approx_add_error {n : ℕ} (hn : 1 ≤ n) :
    (harmonic n : ℝ) =
      Real.log n + Real.eulerMascheroniConstant + 1 / (2 * (n : ℝ)) -
        1 / (12 * (n : ℝ) ^ 2) + quadraticError n := by
  linarith [quadraticError_eq_harmonic_sub hn]

/-- Existential quadratic harmonic approximation: for every integer $n \ge 1$, there exists a real
error $\varepsilon$ with $0 < \varepsilon < \frac{1}{4n^3}$ such that
$H_n = \ln n + \gamma + \frac{1}{2n} - \frac{1}{12n^2} + \varepsilon$. -/
theorem quadratic_harmonic_approximation {n : ℕ} (hn : 1 ≤ n) :
    ∃ ε : ℝ,
      (harmonic n : ℝ) =
        Real.log n + Real.eulerMascheroniConstant + 1 / (2 * (n : ℝ)) -
          1 / (12 * (n : ℝ) ^ 2) + ε ∧
        0 < ε ∧ ε < 1 / (4 * (n : ℝ) ^ 3) :=
  ⟨quadraticError n, harmonic_eq_quadratic_approx_add_error hn,
    quadraticError_pos hn, quadraticError_lt hn⟩

/-- Explicit two-sided quadratic harmonic bounds for every integer $n \ge 1$:
$$\ln n + \gamma + \frac{1}{2n} - \frac{1}{12n^2} < H_n <
  \ln n + \gamma + \frac{1}{2n} - \frac{1}{12n^2} + \frac{1}{4n^3}.$$ -/
theorem harmonic_quadratic_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.log n + Real.eulerMascheroniConstant + 1 / (2 * (n : ℝ)) -
        1 / (12 * (n : ℝ) ^ 2) < (harmonic n : ℝ) ∧
      (harmonic n : ℝ) <
        Real.log n + Real.eulerMascheroniConstant + 1 / (2 * (n : ℝ)) -
          1 / (12 * (n : ℝ) ^ 2) + 1 / (4 * (n : ℝ) ^ 3) := by
  have heq := harmonic_eq_quadratic_approx_add_error hn
  obtain ⟨hpos, hlt⟩ := quadraticError_bounds hn
  constructor <;> linarith

/-- Explicit shift parameter
$\theta_n := \frac{1}{2(H_n - \ln n - \gamma)} - n$ in Young's linear harmonic approximation. -/
noncomputable def youngTheta (n : ℕ) : ℝ :=
  1 / (2 * ((harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant)) - (n : ℝ)

/-- Definitional unfolding of `youngTheta`. -/
theorem youngTheta_def (n : ℕ) :
    youngTheta n =
      1 / (2 * ((harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant)) - (n : ℝ) := by
  rfl

/-- Base-case evaluation $\theta_1 = \frac{1}{2(1 - \gamma)} - 1$ of `youngTheta` at $n = 1$. -/
@[simp, grind =]
theorem youngTheta_one :
    youngTheta 1 = 1 / (2 * (1 - Real.eulerMascheroniConstant)) - 1 := by
  rw [youngTheta_def]
  norm_num [harmonic]

private lemma harmonic_sub_log_sub_euler_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * ((n : ℝ) + 1)) < (harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant ∧
      (harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant < 1 / (2 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hident := one_div_two_mul_eq_harmonic_sub_log_sub_euler_add_sliverTail hn
  have htail_pos := sliverTail_pos hn
  have htail_lt := sliverTail_lt hn
  have hrat : 1 / (2 * ((n : ℝ) + 1)) < 1 / (2 * (n : ℝ)) - 1 / (12 * (n : ℝ) ^ 2) := by
    rw [← sub_pos]
    have hrew : (1 / (2 * (n : ℝ)) - 1 / (12 * (n : ℝ) ^ 2)) - 1 / (2 * ((n : ℝ) + 1)) =
        (5 * (n : ℝ) - 1) / (12 * (n : ℝ) ^ 2 * ((n : ℝ) + 1)) := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [hrew]
    exact div_pos (by linarith) (by positivity)
  constructor <;> linarith

/-- For every integer $n \ge 1$, Young's shift parameter `youngTheta n` lies strictly in
$(0, 1)$. -/
theorem youngTheta_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 < youngTheta n ∧ youngTheta n < 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨hlow, hhigh⟩ := harmonic_sub_log_sub_euler_bounds hn
  set D : ℝ := (harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant
  have hD_pos : 0 < D := (by positivity : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1))).trans hlow
  have h2D_lt : 2 * D < 1 / (n : ℝ) := by
    have h2 : 2 * (1 / (2 * (n : ℝ))) = 1 / (n : ℝ) := by ring
    linarith
  have h2D_gt : 1 / ((n : ℝ) + 1) < 2 * D := by
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 * (1 / (2 * ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) := by field_simp
    linarith
  have hn_lt : (n : ℝ) < 1 / (2 * D) := by
    have hrec := one_div_lt_one_div_of_lt (by positivity : 0 < 2 * D) h2D_lt
    rwa [one_div_one_div] at hrec
  have h_lt_n1 : 1 / (2 * D) < (n : ℝ) + 1 := by
    have hrec := one_div_lt_one_div_of_lt (by positivity : 0 < 1 / ((n : ℝ) + 1)) h2D_gt
    rwa [one_div_one_div] at hrec
  rw [youngTheta_def]
  change 0 < 1 / (2 * D) - (n : ℝ) ∧ 1 / (2 * D) - (n : ℝ) < 1
  constructor <;> linarith

/-- Exact Young representation
$H_n = \ln n + \gamma + \frac{1}{2(n + \theta_n)}$ in terms of `youngTheta n` for $n \ge 1$. -/
theorem harmonic_eq_log_add_euler_add_youngTheta {n : ℕ} (hn : 1 ≤ n) :
    (harmonic n : ℝ) =
      Real.log n + Real.eulerMascheroniConstant + 1 / (2 * ((n : ℝ) + youngTheta n)) := by
  obtain ⟨hlow, _⟩ := harmonic_sub_log_sub_euler_bounds hn
  set D : ℝ := (harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant
  have hD_pos : 0 < D := (by positivity : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1))).trans hlow
  have hD_ne : D ≠ 0 := hD_pos.ne'
  rw [youngTheta_def]
  change (harmonic n : ℝ) =
    Real.log n + Real.eulerMascheroniConstant + 1 / (2 * ((n : ℝ) + (1 / (2 * D) - (n : ℝ))))
  have hsimp : 1 / (2 * ((n : ℝ) + (1 / (2 * D) - (n : ℝ)))) = D := by
    field_simp
    ring
  rw [hsimp]
  dsimp [D]
  ring

/-- Young's linear harmonic approximation: for every integer $n \ge 1$, there exists $\theta \in
(0, 1)$ such that $H_n = \ln n + \gamma + \frac{1}{2(n + \theta)}$. -/
theorem young_linear_harmonic_approximation {n : ℕ} (hn : 1 ≤ n) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      (harmonic n : ℝ) = Real.log n + Real.eulerMascheroniConstant + 1 / (2 * ((n : ℝ) + θ)) :=
  ⟨youngTheta n, (youngTheta_bounds hn).1, (youngTheta_bounds hn).2,
    harmonic_eq_log_add_euler_add_youngTheta hn⟩

/-- Joint intended-domain benchmark at $n = 2$ simultaneously verifying the two-dimensional planar
area decomposition, the quadratic harmonic approximation formula, the strict bounds
$0 < \varepsilon_2 < \frac{1}{32}$, and $0 < \theta_2 < 1$. -/
theorem quadratic_approx_benchmark_two :
    trapezoidArea 2 = rectArea 2 + curvilinearArea 2 + sliverArea 2 ∧
      (harmonic 2 : ℝ) =
        Real.log 2 + Real.eulerMascheroniConstant + 1 / 4 - 1 / 48 + quadraticError 2 ∧
      0 < quadraticError 2 ∧
      quadraticError 2 < 1 / 32 ∧
      0 < youngTheta 2 ∧ youngTheta 2 < 1 := by
  have h2 : 1 ≤ 2 := by omega
  have htrap := trapezoidArea_eq_add h2
  have hquad := harmonic_eq_quadratic_approx_add_error h2
  rw [Nat.cast_ofNat] at hquad
  have hq_pos := quadraticError_pos h2
  have hq_lt := quadraticError_lt h2
  rw [Nat.cast_ofNat] at hq_lt
  obtain ⟨hy0, hy1⟩ := youngTheta_bounds h2
  refine ⟨htrap, ?_, hq_pos, ?_, hy0, hy1⟩
  · linarith
  · linarith

end Papers.arxiv_2204_09226
