# Caustics of Light Rays and Euler's Angle of Inclination

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergiy Koshkin and Ivan Rocha, *Caustics of light rays and Euler's angle of inclination* (`arXiv:2206.09510v1`).

## Source & Attribution

- **Title**: Caustics of light rays and Euler's angle of inclination
- **Authors**: Sergiy Koshkin and Ivan Rocha
- **Source**: [arXiv:2206.09510v1](https://arxiv.org/abs/2206.09510) (`arXiv:2206.09510v1`, published 2022-06-19; *PUMP Journal of Undergraduate Research*, 3 (2020) 205–225)
- **Copyright**: Copyright © 2020, 2022 Sergiy Koshkin and Ivan Rocha (retained under CC BY 4.0)
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this formalization are provided as-is without warranties of any kind (see CC BY 4.0 Section 5).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2206_09510/**`) together with `README.md` are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement**: Neither the authors nor the licensors endorse this adapted formalization or its maintainers.

## Scope

Every compiled definition, equation, lemma, theorem, and corollary across Sections 1–5 of `main.tex` (`arXiv:2206.09510v1`) is formalized unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2206_09510`, with zero custom axioms and zero `sorry`s.

Plane curves and caustics are modeled on `EuclideanSpace ℝ (Fin 2)` using canonical `Mathlib` differential and analytic calculus (`HasDerivAt`, `HasDerivWithinAt`, `ContDiff`, `AnalyticAt`, `AnalyticOnNhd`, `analyticOrderAt`, `Submodule.reflection`, interval integration) and `PaperLib` carriers (`EuclideanGeometry.planarCross`, `EuclideanGeometry.planarRot`, `EuclideanGeometry.rot90`, `EuclideanGeometry.planarEvolute`, `EuclideanGeometry.focusDirectrixConic`, `ODE.IsSecondOrderLinearSol`, `Real.lambertW`, `Real.lambertWNeg`, `Real.tanSeriesCoeff`, `PaperLib.Complex.sinc`). Numerical plots in Figures 12–14 are illustrative; the underlying mathematical phenomena discussed in Section 5 for `m ≥ 2` (non-vanishing of `R(π)`, the pole of `Q(θ) = R(θ) / sin θ` at `θ = π`, and non-constancy of `R(θ + π) / R(θ)`) are proved rigorously in [`PantographGlobal.lean`](Papers/arxiv_2206_09510/PantographGlobal.lean).

## Section-to-Module Map

| Source section | Mathematical content | Lean module |
| :--- | :--- | :--- |
| Section 1 | Moving frame `(T, N)`, `O(2)` symmetries, inclination parametrization, reconstruction Eq. (4), Frenet–Serret Eq. (1) | [`Preliminaries.lean`](Papers/arxiv_2206_09510/Preliminaries.lean) |
| Section 1 | Evolutes, natural velocity Eq. (2), inclination formula Eq. (3), bridges to `EuclideanGeometry.planarEvolute`, circle & cycloid witnesses | [`Evolutes.lean`](Papers/arxiv_2206_09510/Evolutes.lean) |
| Section 2.1–2.3 | Normal envelope, moving coframe `(τ, ν)`, conormal caustic inclination formula (Theorem 1), parallel-ray degeneracy | [`ConormalCaustics.lean`](Papers/arxiv_2206_09510/ConormalCaustics.lean) |
| Section 2.4 (Corollary 1) | Euclidean similarity characterization `SimEq ↔ IsCausticSimilarOn` (Eq. (12)), circle & logarithmic-spiral witnesses | [`CausticSimilarity.lean`](Papers/arxiv_2206_09510/CausticSimilarity.lean) |
| Section 3.1–3.2 | Skew-evolutes, exact shift `simEq_const_tilt_iff`, point-by-point & inverse-position classifications (Corollary 2), free-constant `α`, circle involute evolute-is-circle, log-spiral reconstruction | [`SkewEvolutes.lean`](Papers/arxiv_2206_09510/SkewEvolutes.lean) |
| Section 3.3–3.4 (Corollary 3) | Delay characteristic Lambert equation (Eq. (14)), real & complex roots, finite/infinite delay series (Eq. (15)), Puiseux cuspidal spirals & cusp geometry | [`DelayLambertSpirals.lean`](Papers/arxiv_2206_09510/DelayLambertSpirals.lean) |
| Section 4.1–4.2 | Vertical mirrors (`IsVerticalCurveOn`), `y`-monotonicity implication, reflection caustics (Corollary 4), cusp locations (Corollary 5), parabolic mirror focus & `focusDirectrixConic` bridge | [`VerticalMirrors.lean`](Papers/arxiv_2206_09510/VerticalMirrors.lean), [`Mirrors.lean`](Papers/arxiv_2206_09510/Mirrors.lean) |
| Section 4.3–4.4 | Reflection similarity Eq. (18), mirror pantograph Eq. (19), auxiliary substitution Eq. (20), cycloidal mirror (`a = 1 / 2`), cusp collinearity (Corollary 6) | [`MirrorPantograph.lean`](Papers/arxiv_2206_09510/MirrorPantograph.lean) |
| Section 5.1 (coefficients) | Simplified pantograph Eq. (21), auxiliary recurrence `auxPantographCoeff`, sharp sign/parity analysis, `(z / sin z) ^ 4` at `k = -4`, `(1 / 2) ^ m` & `(2 / π) ^ m` bounds | [`PantographCoeff.lean`](Papers/arxiv_2206_09510/PantographCoeff.lean) |
| Section 5.1 (Lemma 1) | Complex/real power series on `ball 0 2` & `ball 0 (π / 2)`, complex/real ODEs, Laurent existence & uniqueness (Lemma 1) | [`PantographSeries.lean`](Papers/arxiv_2206_09510/PantographSeries.lean) |
| Section 5.2 (continuation) | `mirrorRatio`, local complex seed, doubling continuation Eq. (26) to entire `globalMirrorPantographC` & real-analytic `globalMirrorPantograph`, global ODE | [`Pantograph.lean`](Papers/arxiv_2206_09510/Pantograph.lean) |
| Section 5.2–5.3 (Theorem 2) | `HasOrderAtZero` & `analyticOrderAt`, global uniqueness & existence on `[0, ∞)` and `ℝ` (Theorem 2), cycloid identification, `m ≥ 2` non-vanishing/pole/ratio theorems, `m = 0..3` witnesses | [`PantographGlobal.lean`](Papers/arxiv_2206_09510/PantographGlobal.lean) |
| Discrepancy witnesses | Counterexamples for the four compiled-source discrepancies below | [`Errata.lean`](Papers/arxiv_2206_09510/Errata.lean) |

## Formalization Notes

Four minor mathematical discrepancies were identified in the compiled LaTeX source (`main.tex`, `arXiv:2206.09510v1`, 2022-06-19). Each item is verified by a compiling standard-Lean-axioms counterexample in [`Errata.lean`](Papers/arxiv_2206_09510/Errata.lean) alongside the sharp repaired theorem in the corresponding module; all downstream results hold unconditionally under the sharp statements. Additionally, for Corollary 3 (Eq. (15), stated formally in the source with convergence deferred to the surrounding prose), `isDelaySkewSol_tsum` in [`DelayLambertSpirals.lean`](Papers/arxiv_2206_09510/DelayLambertSpirals.lean) requires only locally uniform convergence of the partial sums of the series to its `tsum`; because the delay differential equation expresses each mode's derivative linearly in the mode itself, no separate derivative-series bound or `Summable A` hypothesis is needed.

1. **Angle shift in the constant-tilt similarity equation (`main.tex:240`, `arXiv:2206.09510v1`, Eq. (13))**
   - Substituting constant tilting angle $\phi(\theta) \equiv \phi$ into Eq. (12) (`l. 224`) yields argument $\pm(\theta + \frac{\pi}{2} - \phi - \beta) = \pm(\theta - \alpha)$ with $\alpha = \beta - \frac{\pi}{2} + \phi$, rather than $\alpha = \beta - \frac{\pi}{2}$ (which omits $+\phi$). Since $\beta \in \mathbb{R}$ is free, $\alpha$ still ranges over all of $\mathbb{R}$.
   - Counterexample: `Papers.arxiv_2206_09510.erratum_skew_relabeling_alpha` ([`Errata.lean`](Papers/arxiv_2206_09510/Errata.lean)).
   - Repaired statement: `Papers.arxiv_2206_09510.simEq_const_tilt_iff` ([`SkewEvolutes.lean`](Papers/arxiv_2206_09510/SkewEvolutes.lean)).

2. **Index shift in the tangent Taylor coefficient formula (`main.tex:442-448`, `arXiv:2206.09510v1`, Eq. (23))**
   - The coefficient formula $\tau_{2n} = 2\frac{2^{2n}-1}{\pi^{2n}}\zeta(2n)$ paired with $\sum_{n=0}^{\infty}\tau_{2n}\theta^{2n+1}$ is shifted by one index: at $n = 0$ it gives $0$ instead of $1 = \tan'(0)$, and at $n = 1$ it gives $1$ instead of $\frac{1}{3} = \frac{1}{3!}\tan'''(0)$.
   - Counterexample: `Papers.arxiv_2206_09510.erratum_tanCoeff_index_shift` ([`Errata.lean`](Papers/arxiv_2206_09510/Errata.lean)).
   - Repaired statement: `Real.tanSeriesCoeff` with $\tau_{2n} = 2\frac{2^{2n+2}-1}{\pi^{2n+2}}\zeta(2n+2)$ (`Real.hasSum_tan`, `Real.tanSeriesCoeff_le_pi_sq_div_three` in `PaperLib.Analysis.SpecialFunctions.TangentSeries`).

3. **Sign, parity, recursion upper index, and denominator claims in Lemma 1 (`main.tex:450-478`, `arXiv:2206.09510v1`, Eq. (25))**
   - The same-sign claim for all same-parity $a_n$ fails for $k \in \{-3, -2, -1\}$ (where $a_{k+2}$ has opposite sign to $a_k$ when $a_{k+1} = 0$, e.g. $a_1 = -\frac{1}{21}a_{-1}$ at $k = -1$) and at $k = 0$ (where the unique solution is constant, so $a_{2j} = 0$ for $j \ge 1$). At $k = -3$ ($a = 1$), the two-parameter family admits nonzero opposite-parity $a_{-2}$. In Eq. (25) (`l. 462`), the upper limit $\lfloor (n - 1) / 2 \rfloor$ omits active terms whenever $k < 0$; the exact upper limit is $\lfloor (n - k) / 2 \rfloor$. Finally, for $k \le -4$ ($a \le 0$) and $n > k$, the denominator $2^{n+3}a - n - 4$ is strictly negative (and grows only linearly at $k = -4, a = 0$), so the proof's positivity and ratio step at `ll. 464-468` does not apply directly; at $k = -4$ the exact solution is $Q(\theta) = a_0 / \sin^4\theta = a_0 \theta^{-4}(\theta / \sin\theta)^4$ (with regular power-series factor $a_0(\theta / \sin\theta)^4$).
   - Counterexamples: `Papers.arxiv_2206_09510.erratum_solQ_neg_one_opposite_sign`, `Papers.arxiv_2206_09510.erratum_solQ_zero_vanishing`, `Papers.arxiv_2206_09510.erratum_solQ_neg_three_opposite_parity`, `Papers.arxiv_2206_09510.erratum_solQ_neg_four_denom_neg`, and `Papers.arxiv_2206_09510.erratum_solQ_rec_upper_bound_omits_term` ([`Errata.lean`](Papers/arxiv_2206_09510/Errata.lean)).
   - Repaired statements: [`PantographCoeff.lean`](Papers/arxiv_2206_09510/PantographCoeff.lean) and [`PantographSeries.lean`](Papers/arxiv_2206_09510/PantographSeries.lean) (`auxPantographCoeff`, `auxPantographDenom_ne_zero`, `auxPantographCoeff_same_sign_of_one_le`, `auxPantographCoeff_zero_eq_zero`, `auxPantographCoeff_two_opposite_sign`, `auxPantographSol_neg_four_eq`, `exists_pos_abs_auxPantographCoeff_le`, `isAuxPantographSolOn_auxPantographSol`, `isAuxPantographSolOn_analytic_uniqueness`).

4. **Equation label in the Section 5 Global Analytic Solution Theorem (Theorem 2, `main.tex:480`, `arXiv:2206.09510v1`)**
   - The statement cites the auxiliary equation Eq. (20) ($\tan\theta\,Q'(\theta) = 8a Q(2\theta) - 4Q(\theta)$) instead of the mirror pantograph equation Eq. (19) ($\sin\theta\,R'(\theta) = 4a R(2\theta) - 3\cos\theta\,R(\theta)$). Both the preceding sentence (`l. 479`), the doubling formula Eq. (26) in the proof (`ll. 492-496`), and the characteristic ratio $a = \frac{m+3}{2^{m+2}}$ apply to Eq. (19) via $R(\theta) = Q(\theta)\sin\theta$ with $k = m - 1$.
   - Counterexample: `Papers.arxiv_2206_09510.erratum_global_thm_eq_label_m0` ([`Errata.lean`](Papers/arxiv_2206_09510/Errata.lean)).
   - Repaired statement: `Papers.arxiv_2206_09510.existsUnique_global_analytic_mirrorPantographSol_iff` ([`PantographGlobal.lean`](Papers/arxiv_2206_09510/PantographGlobal.lean)).
