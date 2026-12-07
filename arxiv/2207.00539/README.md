# Exactly-Solvable Self-Trapping Lattice Walks. Part I: Trapping in Ladder Graphs (`arXiv:2207.00539v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander R. Klotz and Everett Sullivan, *Exactly-Solvable Self-Trapping Lattice Walks. Part I: Trapping in Ladder Graphs* (`arXiv:2207.00539v1`, `main.tex`), strictly inside `namespace Papers.arxiv_2207_00539`.

## Formalization Notes

The notes below record typographical and computational discrepancies identified during formalization of Alexander R. Klotz and Everett Sullivan, *Exactly-Solvable Self-Trapping Lattice Walks. Part I: Trapping in Ladder Graphs* (`arXiv:2207.00539v1`, `main.tex`). In every case below, the intended mathematical result is sound under minor repair; both the corrected statement and a formal disproof of the literal printed statement (under standard Lean axioms) are committed in `Papers.arxiv_2207_00539`.

1. **Unbiased $L_\infty$ bivariate generating function numerator (`main.tex:820`, Section 2.2.3)**
   - **Printed**: Theorem statement prints numerator factor $(4 - x^3 y)$ for $L_\infty(x, y)$ (while the proof display at `main.tex:838` uses the correct factor $(4 - x^3 y^2)$).
   - **Correction**: $L_\infty(x, y) = \frac{x^5 y^2 (4 - x^3 y^2)}{3 (x^2 y - 2)^2 (x^3 y^2 - 4 x^2 y - 4 x y + 8)}$.
   - **Lean symbols**: `Papers.arxiv_2207_00539.twoSidedSquare_bivariate_ogf` (amended theorem) and `Papers.arxiv_2207_00539.twoSidedSquare_bivariate_ogf_printed_ne` (counterexample at $(x, y) = (1, 1/2)$).

2. **Unbiased $L_\infty$ width generating function numerator (`main.tex:848`, Section 2.2.3)**
   - **Printed**: Corollary inherits the typo from line 820 and prints numerator $(4 - y)$ in $L_\infty(1, y)$.
   - **Correction**: $L_\infty(1, y) = \frac{y^2 (4 - y^2)}{3 (y - 2)^2 (y^2 - 8 y + 8)}$.
   - **Lean symbols**: `Papers.arxiv_2207_00539.twoSidedSquare_width_ogf` (amended theorem) and `Papers.arxiv_2207_00539.twoSidedSquare_width_ogf_printed_ne` (counterexample at $y = 1/2$).

3. **Unbiased $L_\infty$ trapping width variance (`main.tex:868`, Section 2.2.3)**
   - **Printed**: Corollary states width variance $740/9 \approx 82.2$ ($\text{std} \approx 9.1$) from differentiating the misprinted $L_\infty(1, y)$ at line 848; the same line also approximates $28/3$ as $\approx 9.6$ (whereas $28/3 = 9.\overline{3} \approx 9.33$).
   - **Correction**: The exact variance of the trapping width on $L_\infty$ is $380/9 \approx 42.22$ ($\text{std} \approx 6.50$), with mean $28/3$.
   - **Lean symbols**: `Papers.arxiv_2207_00539.twoSidedSquare_expected_width`, `Papers.arxiv_2207_00539.twoSidedSquare_variance_width` (exact values), and `Papers.arxiv_2207_00539.twoSidedSquare_variance_width_ne_printed` (disproof of $740/9$).

4. **One-sided triangular wide-corner OGF renewal equation (`main.tex:1209`, Section 2.3.3)**
   - **Printed**: Lemma omits the crooked-path term $C(x) N(x)$ in its statement (the term is included in the proof display at `main.tex:1227` and in the closed-form theorem at `main.tex:1236–1238`).
   - **Correction**: $W(x) = H^d(x) + H^u(x) + T^u(x) W(x) + T^d(x) N(x) + C(x) N(x) + \frac{x^2}{3} N(x)$.
   - **Lean symbols**: `Papers.arxiv_2207_00539.triWide_ogf_eq` (amended equation) and `Papers.arxiv_2207_00539.triWide_ogf_printed_ne` (counterexample at $x = 1$).

5. **Double-sided triangular OGF $\Delta(x)$ numerator sign (`main.tex:1287` and proof display `main.tex:1341`, Section 2.3.4)**
   - **Printed**: Theorem and its proof display (written $S(x)$) print numerator factor $(x^4 + x^3 - 6x - 12)$, giving negative values for $x \in (0, 1]$.
   - **Correction**: $\Delta(x) = \frac{x^4 (2 + x) (12 + 6x - x^3 - x^4)}{4 (x^2 - 3)^2 (x^4 - 6 x^3 + 2 x^2 - 30 x + 36)}$, with the negated numerator polynomial $(12 + 6x - x^3 - x^4)$.
   - **Lean symbols**: `Papers.arxiv_2207_00539.triDouble_ogf` (amended theorem) and `Papers.arxiv_2207_00539.triDouble_ogf_printed_ne` (counterexample at $x = 1$).

6. **Biased left-walled twist precursor OGF $\underline{T}^{\ast}(x, y)$ display (`main.tex:1600`, Section 2.4.2)**
   - **Printed**: The boxed final step of the proof drops the first term $\frac{C x^2 y}{C + 1}$ that appears in the preceding lines `main.tex:1597–1599` (all subsequent Sections 2.4.3–2.4.4 generating functions and moments use the complete expression).
   - **Correction**: $\underline{T}^{\ast}(x, y) = \frac{C x^2 y}{C + 1} + \frac{x^3 y^2}{2 (1 + C) (1 + C^2)} + \frac{x^4 y^3}{2 (1 + C)^2 (2 - x y)}$.
   - **Lean symbols**: `Papers.arxiv_2207_00539.biasedUnderTwist_ogf` (complete formula) and `Papers.arxiv_2207_00539.biasedUnderTwist_ogf_printed_ne` (counterexample at $(x, y) = (1, 1)$ for every $C > 0$).

7. **Unbiased $L_\infty$ recurrence inhomogeneous prefactor (`main.tex:1774–1780`, Section 3, Eq. (1))**
   - **Printed**: Equation (1) omits the prefactor $\frac{1}{3}$ on the alternating inhomogeneous term.
   - **Correction**: For all $N \ge 5$,
     $$P_N = \frac{P_{N-1}}{2} + \frac{P_{N-2}}{2} - \frac{P_{N-3}}{8} + \frac{1}{3} \begin{cases} -(N - 6) 2^{-(N+4)/2} & \text{even } N, \\ (N - 3) 2^{-(N+3)/2} & \text{odd } N. \end{cases}$$
   - **Lean symbols**: `Papers.arxiv_2207_00539.twoSidedSquareProbL_rec` (repaired recurrence) and `Papers.arxiv_2207_00539.twoSidedSquareProbL_rec_printed_ne` (counterexample for all $N \ge 5$, $N \neq 6$).

8. **Unbiased $\Delta_\infty$ recurrence initial-index boundary (`main.tex:1783–1789`, Section 3, Eq. (2))**
   - **Printed**: Equation (2) is written without explicitly stating $N \ge 6$, whereas `main.tex:1791` lists $\delta_4 = 1/54$, $\delta_5 = 11/324$, $\delta_6 = 43/972$, $\delta_7 = 95/1944$ as its four initial values.
   - **Correction**: Equation (2) holds identically for all $N \ge 6$, while at $N = 4$ and $N = 5$ the recurrence formula differs from the true values $\delta_4 = 1/54$ and $\delta_5 = 11/324$ (since the generating function's inhomogeneous term includes boundary $x^4$ and $x^5$ contributions).
   - **Lean symbols**: `Papers.arxiv_2207_00539.triDoubleProb_rec` (exact for $N \ge 6$) and `Papers.arxiv_2207_00539.triDoubleProb_rec_printed_ne_four_five_and_mono` (boundary disproofs at $N = 4, 5$).

## Source & Attribution

- **Title**: *Exactly-Solvable Self-Trapping Lattice Walks. Part I: Trapping in Ladder Graphs*
- **Author(s)**: Alexander R. Klotz, Everett Sullivan
- **Copyright**: Copyright © 2022 Alexander R. Klotz, Everett Sullivan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.00539 (`arXiv:2207.00539v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2207_00539.lean` — Root export importing all 13 modules below.
- `Papers/arxiv_2207_00539/Graphs.lean` — Ladder graphs `finiteLadderGraph` (`L_n`), `oneSidedSquareLadder` (`L*_∞`), `twoSidedSquareLadder` (`L_∞`), `oneSidedTriangularLadder` (`Δ*_∞`), `triangularLadder` (`Δ_∞`), distinguished vertices (`narrowCorner`, `wideCorner`, `triOrigin`), `biasedWall`, and horizontal walk span `walkWidth`.
- `Papers/arxiv_2207_00539/Defs.lean` — Trapped GSAW predicate `IsTrapped`, `availableNeighbors`, `neighborEnergy`, `stepProb`, `walkProb`, finite enumerations `pathsOfLength` / `trappedWalksOfLength`, `trappedProb`, `trappedProbLW`, probability conservation, and summability.
- `Papers/arxiv_2207_00539/Transfer.lean` — Graph isomorphism invariance, barrier congruence, induced-subgraph separation transfer, `prefixTrappedProbLW` unrolling, and starting-vertex symmetries on `L*_∞` and `L_∞`.
- `Papers/arxiv_2207_00539/GeneratingFunctions.lean` — Shifted geometric series, bivariate Cauchy convolutions, Fubini width-marginal extraction, single and coupled renewal summation theorems, and rational/polynomial OGF moment and variance extractors (`moments_of_rational_ogf`, `moments_of_poly_ogf`).
- `Papers/arxiv_2207_00539/SquarePrecursors.lean` — Square-ladder length and length-width distributions, explicit hook and twist precursor walks, closed-form `walkProb` sequences, and precursor bivariate OGFs for biased (`C > 0`) and unbiased (`C = 1`) GSAWs.
- `Papers/arxiv_2207_00539/SquareRenewal.lean` — Column-barrier transfer theorems (`biasedUnderProbLW_one`, `trappedProbLW_oneSided_wall_transfer`, `trappedProbLW_twoSided_wall_transfer`) and exact finite-unrolling bivariate renewal equations on `\underline{L}*_∞`, `L*_∞`, and `L_∞`.
- `Papers/arxiv_2207_00539/TriangularPrecursors.lean` — Triangular-ladder vertex transitivity (`trappedProb_triangular_vertex_symm`), ray-cut transfer lemmas, explicit precursor walks (`T^u_n`, `C_n`, `H^u_n`, `T^d_n`, `H^d_n`), closed-form probabilities, and univariate OGFs.
- `Papers/arxiv_2207_00539/UnbiasedTriangular.lean` — Coupled renewal system, closed-form OGFs `N(x)`, `W(x)`, `Δ(x)`, almost-sure termination, exact means and variances (`91/6`, `793/4` on `Δ*_∞` wide; `103/6`, `801/4` on `Δ*_∞` narrow; `941/48`, `51919/256` on `Δ_∞`), initial values `δ_0, …, δ_7`, and formalization note disproofs (`triWide_ogf_printed_ne`, `triDouble_ogf_printed_ne`).
- `Papers/arxiv_2207_00539/UnbiasedSquare.lean` — Bivariate, length, and width OGFs, almost-sure termination, exact means and variances (`13`, `98`, `7`, `40` on `L*_∞`; `17`, `104`, `28/3`, `380/9` on `L_∞`), initial values `P_0, …, P_7`, and formalization note disproofs (`twoSidedSquare_bivariate_ogf_printed_ne`, `twoSidedSquare_width_ogf_printed_ne`, `twoSidedSquare_variance_width_ne_printed`).
- `Papers/arxiv_2207_00539/BiasedSquare.lean` — Exact bivariate, length, and width OGFs, quartic denominator polynomial `biasedSquareQuartic`, almost-sure termination, and all twelve exact rational mean and variance formulas for biased (`C > 0`) GSAWs on `L*_∞`, `\underline{L}*_∞`, and `L_∞`.
- `Papers/arxiv_2207_00539/Recurrences.lean` — Power-series uniqueness (`eq_zero_of_abs_tsum_eq_zero`), repaired Eq. (1) (`twoSidedSquareProbL_rec`) and disproof (`twoSidedSquareProbL_rec_printed_ne`), small-`N` parity reversals (`twoSidedSquareProbL_parity_small`), and Eq. (2) (`triDoubleProb_rec` for `N ≥ 6`) with boundary counterexamples (`triDoubleProb_rec_printed_ne_four_five_and_mono`).
- `Papers/arxiv_2207_00539/Asymptotics.lean` — Simple-pole analytic asymptotic extraction, cubic equation and bounds for `cos (π / 7)`, square-ladder tail `P_N / cos (π / 7)^N → c_sq > 0` (`twoSidedSquareProbL_asymptotic`), triangular quartic dominant root `x_tri ∈ (1.073, 1.074)` (`triDecayPole_exists_unique`, `triDecayPole_min_root`) and tail (`triDoubleProb_asymptotic`), and strict comparison `square_vs_triangular_mean_and_decay`.
- `Papers/arxiv_2207_00539/Discussion.lean` — Biased expected length unique global minimum `C_* ∈ (1.629, 1.630)` (`biasedDouble_expected_length_min`), limits as `C → ∞` and `C → 0⁺` (`biasedDouble_expected_length_tendsto_atTop`, `biasedDouble_expected_length_tendsto_zero`), biased quartic decay pole (`biasedDecayPole_spec`, `biasedDecayPole_one`), exact radii of convergence (`biasedDoubleProbL_radius`, `biasedOneSidedProbL_radius`, `biasedUnderProbL_radius`), decay-constant global minimum `C_{**} ∈ (1.74, 1.765)` (`biasedDouble_decay_min`), strict separation `C_* < C_{**}` (`biased_decay_min_gt_mean_min`), and Section 2.4.2 display disproof (`biasedUnderTwist_ogf_printed_ne`).

## Scope

- **Mathematical coverage**: All definitions, precursor generating functions, renewal equations, bivariate and univariate generating functions, termination probabilities, expected lengths and widths, variances, initial values, inhomogeneous recurrences, asymptotic decay poles and tail limits, and biased optimization/asymptotic claims in Sections 1–3 of `arXiv:2207.00539v1` are formalized with zero `sorry`s. The Appendix subsection *Infinite Lattices: numerical results* (`main.tex:1845–1856`, Figure `fig:trapinf`) presents empirical Monte Carlo histograms on finite `512 × 512` grids rather than theorems and is not part of the mathematical claims formalized here.
- **Repaired printed formalization notes**: Eight typographical or computational discrepancies in `main.tex` (`arXiv:2207.00539v1`) are resolved with both proved exact formulas and formal counterexamples under standard Lean axioms; see `## Formalization Notes` for exact `main.tex` lines and symbol references.
