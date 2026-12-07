# Inexact Reduced Gradient Methods in Nonconvex Optimization (`arXiv:2204.01806v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Pham Duy Khanh, Boris S. Mordukhovich, and Dat Ba Tran, *Inexact reduced gradient methods in nonconvex optimization* (`arXiv:2204.01806v2`, 2022).

## Formalization Notes

The notes below record two typographical slips verified in the compiled LaTeX source (`main.tex`, `arXiv:2204.01806v2`) of Pham Duy Khanh, Boris S. Mordukhovich, and Dat Ba Tran, *Inexact reduced gradient methods in nonconvex optimization*. Both are straightforward local typos that do not affect the validity of the paper's main theorems.

### 1. Index/sign typo in Lemma 3.8 and proof of Theorem 3.9

- **Location**: `main.tex`, Lemma 3.8 (, line 578) and the proof of Theorem 3.9 (, line 648).
- **Statement in `arXiv:2204.01806v2`**: Both displays write the recurrence hypothesis for a nonnegative sequence $\{s_k\}$ converging to $0$ (with $\alpha, \beta > 0$) as
  $$s_k^\alpha \le \beta (s_k - s_{k-1})$$
  for all sufficiently large $k \in \mathbb{N}$.
- **Issue**: For the tail sums $s_i = \sum_{k=i}^\infty \|x^{k+1} - x^k\|$ used in the proof of Theorem 3.9 (`main.tex:618`), the increment $\|x^{i+1} - x^i\|$ equals $s_i - s_{i+1}$, not $s_i - s_{i-1}$. Moreover, as stated, $s_k^\alpha \le \beta(s_k - s_{k-1})$ forces $s_{k-1} \le s_k$ for all large $k$, which combined with $s_k \ge 0$ and $s_k \to 0$ forces $s_k = 0$ eventually; in particular, the positive geometric sequence $s_k = (1/2)^k$ fails the printed inequality for every $\alpha, \beta > 0$ and $k \ge 1$.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2204_01806.lemma_KL_sign_typo_counterexample` in `Papers/arxiv_2204_01806/AbstractLinesearch.lean` proves both that $s_k = (1/2)^k$ violates $s_k^\alpha \le \beta (s_k - s_{k-1})$ for all $\alpha, \beta > 0, k \ge 1$ and that any nonnegative null sequence eventually satisfying $s_k^\alpha \le \beta(s_k - s_{k-1})$ must be eventually identically $0$.
  - Repair: Replacing $s_k - s_{k-1}$ by the intended forward difference $s_k - s_{k+1}$ (matching `[aragon18, Lemma 1]`) restores both parts of Lemma 3.8, proved in `lemma_KL_repaired_linear` and `lemma_KL_repaired_sublinear`, and yields Theorem 3.9 (`general_rate_of_powerKL`) without altering its statement.

### 2. Typographical slips in the displayed derivative of the Section 2 piecewise example

- **Location**: `main.tex`, Section 2, displayed piecewise formula for $\nabla f(x)$ (lines 233–239; specifically lines 236 and 238).
- **Statement in `arXiv:2204.01806v2`**: For the univariate function
  $$f(x) = \begin{cases} \frac{3}{4} x^2 & |x| < \frac{2}{3}, \\ -\frac{3}{2} x^2 + 3x - 1 & \frac{2}{3} \le x \le 1, \\ -\frac{3}{2} x^2 - 3x - 1 & -1 \le x \le -\frac{2}{3}, \\ |x| - \frac{x^2}{2} & |x| > 1, \end{cases}$$
  the displayed derivative prints $\nabla f(x) = 3x - 3$ on $[-1, -2/3]$ (line 236) and $\nabla f(x) = -1 - x$ on $x < 1$ (line 238).
- **Issue**: Differentiating $-\frac{3}{2} x^2 - 3x - 1$ gives $-3x - 3$ (not $3x - 3$), and the bottom branch domain is $x < -1$ (not $x < 1$, which overlaps all upper branches). For example, at $x = -5/6 \in [-1, -2/3]$, the true derivative is $f'(-5/6) = -1/2$, whereas $3(-5/6) - 3 = -11/2$.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2204_01806.piecewiseDescent_displayed_grad_counterexample` in `Papers/arxiv_2204_01806/Preliminaries.lean` witnesses $x = -5/6 \in [-1, -2/3]$ with `deriv piecewiseDescentFn x = -1 / 2 ≠ 3 * x - 3`.
  - Repair: `piecewiseDescentDeriv` and `hasDerivAt_piecewiseDescentFn` establish the exact derivative with `-3 * x - 3` on `[-1, -2/3]` and `-1 - x` on `x < -1`, and `piecewiseDescentFn_descentCondition_three_halves` and `piecewiseDescentFn_grad_lipschitz_sharp` verify both the paper's sharp claims ($3/2$-descent condition and minimal gradient Lipschitz constant $L = 3$).

## Source & Attribution

- **Title**: *Inexact reduced gradient methods in nonconvex optimization*
- **Author(s)**: Pham Duy Khanh, Boris S. Mordukhovich, Dat Ba Tran
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2204.01806 (`arXiv:2204.01806v2`); arXiv math.OC (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Ambient space**: Results are stated over general real Hilbert spaces (`[NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]`), adding `[ProperSpace E]` only where Ostrowski compactness is used, and specializing to `EuclideanSpace ℝ (Fin n)` or `ℝ` for the concrete examples in Sections 2 and 6.
- **Coverage**: All compiled definitions, lemmas, propositions, theorems, corollaries, and mathematical remarks from Sections 2–6 of `main.tex` (`arXiv:2204.01806v2`) are formalized inside `namespace Papers.arxiv_2204_01806`. The MATLAB benchmark runs, runtime tables (Tables 1–2), and empirical plots (Figures 1–6) in Section 6 are experimental illustrations outside theorem-proving scope; all mathematical derivations in Section 6 (LAD Moreau-envelope reduction, proximal suboptimality bound, IPPM tolerance summability, and global minimizers of the Dixon & Price and Rosenbrock 1 objectives) are formalized in `Applications.lean`.
- **Formalization notes**: Two minor typographical slips in `arXiv:2204.01806v2` (the difference sign/index in Lemma 3.8 / Theorem 3.9 proof and two branch typos in the displayed derivative of the Section 2 piecewise example) are documented with formal counterexamples and repairs in `## Formalization Notes`.

## Module Map

| Module | Paper Section(s) | Main Contents |
| --- | --- | --- |
| `Papers/arxiv_2204_01806/Defs.lean` | Sections 2–5 | `IsStationaryPoint`, `DescentCondition`, `IsGradientAssociated`, `IsGradientRelated`, `IsSufficientDescent`, `IsArmijoStepsize`, `IsDiminishingStepsize`, `IsConstantStepsizeRange`, `HasLocallyLipschitzGradAt`, `AbsilKLAt`, `AbsilPowerKLAt`, `AttouchKLAt`, `frechetEpsSubdiff`, `IRGTrace` (Algorithm 1), `IRGBacktracking`, `nullIter`, `activeIdx`, `activeSeq`, `activeStep` |
| `Papers/arxiv_2204_01806/Preliminaries.lean` | Sections 2, 4.1 | `L`-descent characterizations (convexity equivalence, Lipschitz gradient, quadratic-minus-convex, `‖C x - d‖⁴`), sharp univariate example (`piecewiseDescentFn`, `L = 3`, `L̃ = 3/2`) + formalization note counterexample, gradient-association criteria, Attouch-to-Absil KL implication (Remark 2.3), and Proposition 4.1 (`frechetEpsSubdiff_eq_closedBall`) |
| `Papers/arxiv_2204_01806/AbstractLinesearch.lean` | Section 3 | Lemma 3.1, Remark 3.2, Ostrowski Lemma 3.3, Theorem 3.4, Corollary 3.5, Bertsekas comparisons (Remark 3.6), Proposition 3.7, Lemma 3.8 (counterexample to printed typo + repaired linear/sublinear rates), and Theorem 3.9 (`general_rate_of_powerKL`) |
| `Papers/arxiv_2204_01806/IRGFramework.lean` | Section 4.2, 5 | Remarks 4.2–4.3 (inexact accuracy, exact reduced gradient, closed-ball projection characterization), Proposition 4.4 (sufficient descent with `κ = 1`), Propositions 4.6–4.7 (null/active iterations, `ε_k, r_k → 0`, cluster equivalence), Corollary 4.8 (`IRGTrace.isGradientAssociated`), and active-subsequence `z^k` identities |
| `Papers/arxiv_2204_01806/IRGConvergence.lean` | Section 5 (Part 1) | Proposition 5.1 (well-definedness of backtracking), Theorem 5.2 (backtracking convergence), Theorem 5.3 (diminishing/constant-stepsize convergence), Lemma 5.4 (`‖∇ f(x^k)‖ ≤ 3 ‖d^k‖`), and Theorems 5.5–5.6 (global convergence under Absil KL) |
| `Papers/arxiv_2204_01806/IRGRates.lean` | Section 5 (Part 2) | Proposition 5.7 (`irgBacktracking_stepsize_bddBelow`), Theorem 5.8 (`irgBacktracking_convergence_rate`), Theorem 5.9 (`irgConstant_convergence_rate`), and end-to-end Hilbert-space non-vacuity instantiations (`exists_irgConstant_rate_nonvacuity`, `exists_irgBacktracking_rate_nonvacuity`) |
| `Papers/arxiv_2204_01806/Applications.lean` | Section 6 | LAD objective & unit Moreau envelope (`C¹`, `1`-Lipschitz gradient, stationary-point/minimizer equivalence, strong-convexity proximal error bound, IPPM tolerance summability for `p > 2`), and global minimizer characterizations of the Dixon & Price and Rosenbrock 1 functions |
| `Papers/arxiv_2204_01806.lean` | All | Root module re-exporting all seven submodules |
