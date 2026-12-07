# Bounds on Irrationality Measures and the Flint–Hills Series (`arXiv:2208.13356v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A formalization in Lean 4 of Alex Meiburg, *Bounds on Irrationality Measures and the Flint-Hills Series* (`arXiv:2208.13356v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Bounds on Irrationality Measures and the Flint-Hills Series*
- **Author(s)**: Alex Meiburg
- **Copyright**: Copyright © 2022 Alex Meiburg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.13356 (`arXiv:2208.13356v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2208_13356.ConvergenceAtCriticalExponentConjecture` (Conjecture 3.1, `main.tex` line 326), formalized as a `Prop` definition rather than a kernel axiom.
  - `Papers.arxiv_2208_13356.flintHills_summable_of_irrationalityMeasure_lt` and `Papers.arxiv_2208_13356.flintHills_summable_of_irrationalityMeasure_lt_weak` take the unproved assumption `irrationalityMeasure Real.pi < ENNReal.ofReal (5 / 2)` (resp. `< ENNReal.ofReal ((3 + Real.sqrt 3) / 2)`) as an explicit hypothesis rather than an axiom.

## Mathematical Scope

This formalization covers all definitions, theorems, facts, corollaries, and open conjectures in the compiled manuscript `main.tex` (`arXiv:2208.13356v1`) under standard Lean axioms:

- **Density of good rational approximations (Theorem 2.1)**: For positive reals `α, ε₁, ε₂` with `0 < ε₂ < 1` and `1 + ε₁ / (1 - ε₂) < μ(α) < ∞`, the ordered sequence of denominators `Q` of `ε₁`-good rational approximations to `α` grows at least as `c * n ^ (1 / (1 - ε₂))`, with `c > 0` depending only on `α` and `ε₁` (`goodApproxDens_nth_growth_uniform`).
- **Necessary and sufficient conditions for generalized Flint–Hills series (Theorems 2.2, 2.3, 2.4, Theorem 2.5, and Fact 2.1)**: For any sine-like periodic function `P` with irrational period `α` (`B₁ |x| ≤ P(x) ≤ B₂ |x|` for `|x| ≤ α / 2`), convergence of the terms `A_{u,v}(n)` or partial sums `S_{u,v}(n)` implies `μ(α) ≤ 1 + u / v`, while divergence of `A_{u,v}(n)` implies `μ(α) ≥ 1 + u / v` (Theorems 2.2–2.3). Conversely, for `v ≥ 1` and `μ(α) < 1 + u / v`, the series `∑_{n=1}^∞ n ^ (-u) P(n) ^ (-v)` converges (Theorem 2.5; proved first via a 3-set partition in Fact 2.1). In particular, `μ(π) < 5 / 2` implies convergence of the classical Flint–Hills series `∑_{n=1}^∞ 1 / (n ^ 3 sin(n) ^ 2)`.
- **Sharpness at the critical exponent `μ(α) = 1 + u / v` (Theorem 3.1 & Conjecture 3.1)**: For every `0 < v ≤ u`, there exists an irrational `α > 0` with `μ(α) = 1 + u / v` (constructed explicitly via continued fractions) such that for every sine-like function `P` with period `α`, the generalized Flint–Hills series diverges (`A_{u,v}(n) ↛ 0`). See [Formalization Notes](#formalization-notes) below for the necessity of `v ≤ u` (so that `1 + u / v ≥ 2`) and the absolute-value correction in the sine-like sandwich. Conjecture 3.1 (existence of convergent periods at `μ(α) = 1 + u / v > 2`) is formalized as a `Prop` definition (`ConvergenceAtCriticalExponentConjecture`).

## Formalization Notes

1. **Lower bound `v ≤ u` (`1 + u / v ≥ 2`) in Theorem 3.1 (`main.tex:305–324`, `arXiv:2208.13356v1`)**: The manuscript states Theorem 3.1 for all `u, v > 0`. However, every irrational real number satisfies `μ(α) ≥ 2` by Dirichlet's approximation theorem, so whenever `0 < u < v` we have `1 + u / v < 2` and no irrational `α` can realize `μ(α) = 1 + u / v` (in the proof's construction `a_{n+1} = ⌈α B₂ q_n^{u/v - 1}⌉`, `u / v - 1 < 0` forces `a_{n+1} = 1` for all sufficiently large `n`, yielding `μ(α) = 2 ≠ 1 + u / v`; note that Conjecture 3.1 at `main.tex:327` includes `1 + u / v > 2`). The literal universal statement is refuted under standard Lean axioms by `Papers.arxiv_2208_13356.not_exists_irrational_irrationalityMeasure_eq_of_lt`, its concrete instantiation `Papers.arxiv_2208_13356.not_exists_irrational_irrationalityMeasure_one_two` (`u = 1`, `v = 2`), `Papers.arxiv_2208_13356.not_forall_exists_irrational_irrationalityMeasure_eq`, and `Papers.arxiv_2208_13356.not_theorem_canDiv_literal`. Under the sharp condition `0 < v ≤ u` (`1 + u / v ≥ 2`), `Papers.arxiv_2208_13356.exists_irrational_irrationalityMeasure_eq_divergent` constructs `divergentPeriod u v` and proves divergence for every sine-like function with that period (witnessed unconditionally at `(u, v) = (3, 2)` by `Papers.arxiv_2208_13356.divergentPeriod_three_two_witness`).
2. **Absolute-value bars and real domain in the sine-like linear sandwich (`main.tex:102–106`, `arXiv:2208.13356v1`)**: Property 2 of a sine-like function `P` with period `α > 0` and constants `B₁, B₂ > 0` is printed as `B₁ x ≤ P(x) ≤ B₂ x` on `|x| ≤ α / 2` without absolute-value bars around `x`. At `x = -(α / 2)`, this would yield `P(-(α / 2)) ≤ -B₂ α / 2 < 0`, contradicting periodicity `P(-(α / 2)) = P(α / 2) ≥ B₁ α / 2 > 0`. `Papers.arxiv_2208_13356.not_sineLike_without_abs` proves under standard Lean axioms that no periodic function satisfies the unbarred inequality for `α, B₁, B₂ > 0`, while `Papers.arxiv_2208_13356.IsSineLike` formalizes the intended symmetric condition `B₁ |x| ≤ P(x) ≤ B₂ |x|` with `ℤ`-periodicity on `ℝ` (as used in `P(n) = P(n - α m)` at `main.tex:137` and `|sin(0)| = 0`).

## Section-to-Module Mapping

| Paper Item | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Definition 2.1 (Irrationality measure `μ(α)`) | `Papers/arxiv_2208_13356/Defs.lean` | `irrationalityMeasure`, `two_le_irrationalityMeasure`, `infinite_rat_of_lt_irrationalityMeasure`, `finite_rat_of_gt_irrationalityMeasure`, `infinite_pair_of_lt_irrationalityMeasure`, `finite_pair_of_gt_irrationalityMeasure` |
| Definition 2.2 (`ε`-good approximation & set `Q`) | `Papers/arxiv_2208_13356/Defs.lean` | `IsEpsGoodApprox`, `goodApproxDens`, `mem_goodApproxDens_of_rat` |
| Definition 2.3 (Approximation exponent `r_α(q)`) | `Papers/arxiv_2208_13356/Defs.lean` | `approxExponent`, `ciInf_abs_inv_sub_div`, `approxExponent_eq_neg_logb_iInf`, `abs_inv_sub_round_div_le`, `approxExponent_eq_one_sub`, `rpow_neg_approxExponent`, `abs_sub_mul_round_eq` |
| Definition 2.4 (`δ`-close approximations) | `Papers/arxiv_2208_13356/Defs.lean` | `IsDeltaClose` |
| Section 2 (Sine-like functions & Flint–Hills series) | `Papers/arxiv_2208_13356/Defs.lean` | `IsSineLike`, `isSineLike_of_nat_periodic`, `not_sineLike_without_abs`, `isSineLike_abs_sin`, `isSineLike_abs_sin_scaled`, `flintHillsTerm`, `flintHillsPartialSum`, `flintHillsClassicalTerm` |
| Theorem 2.1 (Good approximations are rare; growth of `Q_n`) | `Papers/arxiv_2208_13356/Density.lean`, `Papers/arxiv_2208_13356/UniformDensity.lean` | `goodApproxDens_infinite`, `exists_max_gap_goodApproxDens`, `goodApproxDens_interval_ncard_le`, `goodApproxDens_nth_growth`, `goodApproxDens_nth_growth_one_indexed`, `summable_rpow_neg_of_subset_goodApproxDens`, `goodApproxDens_nth_growth_goldenRatio`, `goodApproxDens_card_Icc_le`, `goodApproxDens_nth_growth_uniform`, `goodApproxDens_nth_growth_one_indexed_uniform`, `goodApproxDens_nth_growth_uniform_goldenRatio` |
| Theorem 2.2 (`[Alekseyev, Corollary 3]`) | `Papers/arxiv_2208_13356/Convergence.lean` | `irrationalityMeasure_le_of_tendsto_flintHillsTerm`, `le_irrationalityMeasure_of_not_tendsto_flintHillsTerm_zero`, `le_irrationalityMeasure_of_not_exists_tendsto_flintHillsTerm`, `irrationalityMeasure_le_of_tendsto_flintHillsTerm_goldenRatio_witness` |
| Theorem 2.3 (`[Alekseyev, Corollary 4]`) | `Papers/arxiv_2208_13356/Convergence.lean` | `irrationalityMeasure_le_of_tendsto_flintHillsPartialSum`, `irrationalityMeasure_le_of_summable_flintHillsTerm` |
| Theorem 2.4 (`[Alekseyev, Theorem 5]`) | `Papers/arxiv_2208_13356/Convergence.lean` | `summable_flintHillsTerm_of_irrationalityMeasure_lt_alekseyev`, `tendsto_flintHillsPartialSum_of_irrationalityMeasure_lt_alekseyev`, `summable_flintHillsTerm_alekseyev_goldenRatio_witness` |
| Theorem 2.5 (Main convergence result) & Flint–Hills corollary | `Papers/arxiv_2208_13356/Convergence.lean` | `summable_flintHillsTerm_of_irrationalityMeasure_lt`, `tendsto_flintHillsPartialSum_of_irrationalityMeasure_lt`, `summable_flintHillsTerm_iff_tendsto_partialSum`, `flintHills_summable_of_irrationalityMeasure_lt`, `summable_flintHillsTerm_goldenRatio_witness` |
| Fact 2.1 (Weaker main result; 3-set partition) | `Papers/arxiv_2208_13356/Convergence.lean` | `weak_partition_solvable_iff`, `summable_flintHillsTerm_weak`, `tendsto_flintHillsPartialSum_weak`, `flintHills_summable_of_irrationalityMeasure_lt_weak`, `summable_flintHillsTerm_weak_goldenRatio_witness` |
| Theorem 3.1 (Divergence at `μ(α) = 1 + u / v`) | `Papers/arxiv_2208_13356/Divergence.lean` | `divergentPartialQuotients`, `divergentPeriod`, `irrationalityMeasure_divergentPeriod`, `exists_irrational_irrationalityMeasure_eq_divergent`, `not_exists_irrational_irrationalityMeasure_eq_of_lt`, `not_exists_irrational_irrationalityMeasure_one_two`, `not_forall_exists_irrational_irrationalityMeasure_eq`, `not_theorem_canDiv_literal`, `divergentPeriod_three_two_witness` |
| Conjecture 3.1 (Convergence at critical exponent) | `Papers/arxiv_2208_13356/Divergence.lean` | `ConvergenceAtCriticalExponentConjecture`, `convergenceAtCriticalExponentConjecture_iff_tendsto` |
