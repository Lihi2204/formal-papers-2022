# Optimal Strategies and Rules for the Game of Horse (`arXiv:2201.06560`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Optimal Strategies and Rules for the Game of Horse* by Daniel Rosenthal and Jeffrey S. Rosenthal (`arXiv:2201.06560`).

## Formalization Notes

Two minor domain and boundary discrepancies in `horse.tex` (`arXiv:2201.06560`) were identified and resolved during formalization. Both have compiling counterexamples in [`SummaryAndErrata.lean`](Papers/arxiv_2201_06560/SummaryAndErrata.lean).

### 1. Lower Endpoint of the Linear-Difference Domain (`horse.tex`, line 286)

- **Source statement**: In the linear difference case $p_2 = p_1 - d$ with fixed $d \in (-1, 1)$, `horse.tex` (line 286) states: *"To ensure that $p_1, p_2 \in (0, 1)$, we restrict to $p_1 \in (0, \min[1, 1 + d])$."*
- **Note**: When $d \in (0, 1)$, $\min(1, 1 + d) = 1$, so $(0, \min(1, 1 + d)) = (0, 1)$. For $p_1 \in (0, d]$, we have $p_1 \in (0, 1)$ yet $p_2 = p_1 - d \le 0 \notin (0, 1)$. For instance, at $d = 1/2$ and $p_1 = 1/4 \in (0, 1)$, $p_2 = -1/4 \notin (0, 1)$ (`Papers.arxiv_2201_06560.linearDiff_upper_only_counterexample`).
- **Resolution**: The exact open interval ensuring $p_1, p_2 \in (0, 1)$ is $(\max(0, d), \min(1, 1 + d))$, which equals $(d, 1)$ for $d \in [0, 1)$ and $(0, 1 + d)$ for $d \in (-1, 0)$ (`linearDiffDomain` in [`LinearDifference.lean`](Papers/arxiv_2201_06560/LinearDifference.lean)). Because $(1 + d)/2 \in (\max(0, d), \min(1, 1 + d))$ for all $d \in (-1, 1)$, all maximization claims in `horse.tex` (lines 294–322) hold verbatim on this domain.

### 2. Boundary Regime $r \ge 2$ in the Ratio Comparison Prose (`horse.tex`, lines 382–384 and 435–438)

- **Source statement**: After establishing $1 - \sqrt{1 - r} > r / 2$ for $r \in (0, 1)$, `horse.tex` states at lines 383–384: *"So, regardless of whether $r > 1$ or $r < 1$, the Pops Rules encourage more difficult shots than the Traditional Rules do"*, and at lines 435–438: *"Nevertheless, in all situations, the Pops Rules always lead to a smaller optimal $p_1$"*.
- **Note**: As correctly recorded in `horse.tex` lines 349–351 and Summary Table Row 4 (lines 417–419), when $r \ge 2$ (for example, $r = 2$, where $p_2 = p_1 / 2$), both $B(p_1, p_1 / r)$ and $A(p_1, p_1 / r)$ are strictly increasing on $(0, 1)$ and attain no interior maximum on $(0, 1)$; both rules favor $p_1 \nearrow 1$ (`Papers.arxiv_2201_06560.ratio_ge_two_both_unbounded_opt`).
- **Resolution**: In the ratio case, the strict optimal-strategy inequality $p_1^{\mathrm{PR}} < p_1^{\mathrm{TR}}$ holds for all $r \in (0, 2)$ (comparing $r / 2$ against $1 - \sqrt{1 - r}$ for $0 < r < 1$ and against $1$ for $1 \le r < 2$), while for $r \ge 2$ both rules share the limiting optimal strategy $p_1 \nearrow 1$ (`summary_row4_ratio_ge_two`, `summary_row5_ratio_one_to_two`, and `summary_row6_ratio_lt_one` in [`SummaryAndErrata.lean`](Papers/arxiv_2201_06560/SummaryAndErrata.lean)).

## Source & Attribution

- **Title**: *Optimal Strategies and Rules for the Game of Horse*
- **Author(s)**: Daniel Rosenthal, Jeffrey S. Rosenthal
- **Copyright**: Copyright © 2022 Daniel Rosenthal, Jeffrey S. Rosenthal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.06560 (`arXiv:2201.06560v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, probability identity, derivative, optimization result, comparative inequality, summary-table case, and numerical example in `horse.tex` is formalized inside `namespace Papers.arxiv_2201_06560` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two illustrative figures referenced in `horse.tex` (`HorseEqual` at lines 174–183 and `HorseUnequal` at lines 263–279) are not bundled as separate image files in the arXiv source archive; their captions describe graphs and heatmaps of the closed-form functions $A(p), B(p)$ and $A(p_1, p_2), B(p_1, p_2)$ along with the five parameter lines analyzed explicitly in the text (`p₂ = p₁ + 0.2`, `p₂ = p₁ / 0.8`, `p₂ = p₁`, `p₂ = p₁ / 1.1`, `p₂ = p₁ - 0.2`), all of which are formalized directly.

## Module Structure

- [`Papers/arxiv_2201_06560/GameModel.lean`](Papers/arxiv_2201_06560/GameModel.lean): discrete shot-attempt outcomes (`S1`, `S2`, `S3`) from independent Bernoulli trials, Markov transition kernels (`ProbabilityTheory.Kernel.ofPMF`) and $n$-step state distributions for Traditional Rules (TR) and Pops Rules (PR), limiting turn-scoring probabilities, the TR renewal equation $A(p_1, p_2) = \P(S_2) + \P(S_3) A(p_1, p_2)$, non-terminating TR play at $p_1 = p_2 = 1$, strict dominance $B(p_1, p_2) < A(p_1, p_2)$ on $(0, 1)^2$, and coordinate monotonicity.
- [`Papers/arxiv_2201_06560/EqualPlayers.lean`](Papers/arxiv_2201_06560/EqualPlayers.lean): equal-player (`p₁ = p₂ = p`) analysis (`Q1`, `Q2`, Discussion, and Summary Table Row 1), showing $B(p) = p(1 - p)$ is uniquely maximized at $p = 1/2$ with value $1/4$, while $A(p) = p / (1 + p)$ is strictly increasing on $(0, 1)$ with left-hand limit and supremum $1/2$ as $p \nearrow 1$.
- [`Papers/arxiv_2201_06560/LinearDifference.lean`](Papers/arxiv_2201_06560/LinearDifference.lean): unequal-player linear difference regime $p_2 = p_1 - d$ for $d \in (-1, 1)$ (Summary Table Rows 2–3), characterizing the exact domain $(\max(0, d), \min(1, 1 + d))$, the TR derivative, global PR maximization at $(1 + d)/2$, TR monotonicity as $p_1 \nearrow 1$ for $d \in [0, 1)$, interior TR maximization at $1 - \sqrt{-d}$ for $d \in (-1, 0)$, strict comparison $p_1^{\mathrm{PR}} < p_1^{\mathrm{TR}}$, and the numerical examples $d = 0.2$ and $d = -0.2$.
- [`Papers/arxiv_2201_06560/RatioCase.lean`](Papers/arxiv_2201_06560/RatioCase.lean): unequal-player ratio regime $p_2 = p_1 / r$ for $r > 0$ (Summary Table Rows 4–6), characterizing the domain $(0, \min(1, r))$, the TR derivative, PR monotonicity for $r \ge 2$ and interior maximization at $r / 2$ (where $p_2 = 1/2$) for $0 < r < 2$, TR monotonicity for $r \ge 1$ and interior maximization at $1 - \sqrt{1 - r}$ for $0 < r < 1$, strict comparison $p_1^{\mathrm{PR}} < p_1^{\mathrm{TR}}$ for $r \in (0, 2)$, and the numerical examples $r = 1.1$ and $r = 0.8$.
- [`Papers/arxiv_2201_06560/SummaryAndErrata.lean`](Papers/arxiv_2201_06560/SummaryAndErrata.lean): consolidated six-row summary table and compiling counterexamples for the two domain/boundary notes documented in `## Formalization Notes`.
