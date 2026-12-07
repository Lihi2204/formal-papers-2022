# Greedy Approximation of a Step Function with a Waveform Dictionary (`arXiv:2206.11158v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, main theorems, modulation counterexample
analysis, and iterative wavelet matching pursuit algorithm of `arXiv:2206.11158v2`, verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` declarations
and zero extra axioms.

## Formalization Notes

The notes below record two statement discrepancies identified while formalizing
Jorge Andres Rivero and Pierluigi Vellucci, *"A Solution for the Greedy Approximation of a Step
Function with a Waveform Dictionary"* (`arXiv:2206.11158v2`, `0templateArxiv.tex`, DOI:
`10.1016/j.cnsns.2022.106890`) in Lean 4 under standard Lean axioms. Both items arise from routine
notational conventions in the preprint and are accompanied by verified counterexamples on the
paper's canonical $L^2(\mathbb{R})$ carriers in `Papers/arxiv_2206_11158/MainResults.lean`.

---

### 1. Half-Integer Translation Midpoints for Even Integer Scales $t \ge 1$

- **Source location**: `0templateArxiv.tex`, lines 209–210 (Theorem 1.1),
  lines 230–231 (Theorem 1.2), and line 760 (Section 4), in `arXiv:2206.11158v2`.
- **Informal statement**: Theorems 1.1 and 1.2 state that $|\langle f, G_\gamma \rangle|$
  (respectively $|\langle f, G_{\widetilde{\gamma}} \rangle|$) attains its maximum when $u$ and
  $t \ge 1$ are integers, and Section 4 (line 760) identifies the optimal center $u_0^*$ for even
  $t_0^*$ with one of the two middle integer indices of the optimal consecutive subsequence.
- **Note**: Each unit step $\mathrm{rect}(x - j)$ has support $[j - 1/2, j + 1/2]$, so a
  consecutive block $\{n, n + 1, \dots, n + t - 1\}$ of integer length $t \ge 1$ has combined
  support
  $$\bigcup_{j = n}^{n + t - 1} \left[j - \frac{1}{2},\ j + \frac{1}{2}\right]
    = \left[n - \frac{1}{2},\ n + t - \frac{1}{2}\right],$$
  whose midpoint is
  $$u = n + \frac{t - 1}{2}$$
  (matching Eq. (37), line 574 of the paper's proof at the triangle vertices
  $(s, t) \in \{(0, k + 1), (0, k), (1, k + 1)\}$ of Lemma 2.5). When $t$ is odd,
  $u = n + (t - 1) / 2$ is an integer; when $t$ is even, $u \in \mathbb{Z} + \frac{1}{2}$ is a
  half-integer ($2u \in \mathbb{Z}$), whereas shifting $u$ to an integer translates the window
  $[u - t/2, u + t/2]$ by half a unit outside the block support.
- **Formal repair and verified counterexample**: `MainResults.lean` defines
  `blockMidpoint n t := (n : ℝ) + ((t : ℝ) - 1) / 2` (proving `two_mul_blockMidpoint_eq_intCast`
  and `exists_int_eq_blockMidpoint_of_odd`) and proves attainment at `u = blockMidpoint n t` in
  `theorem_gen_wavelet`, `theorem_positive_const_sign`, and `theorem_positive_nonneg`. For the
  non-negative two-step sequence $a = (1, 1)$ (`errataSeqEvenBlock`), `errata_even_block_sSup` and
  `errata_even_block_attained_half_int` prove that $\sup_{\gamma \in \Gamma} |\langle f, G_\gamma \rangle| = \sqrt{2}$,
  attained at $(t, \xi, u) = (2, 0, 3/2)$, while `errata_even_block_strict_lt_at_int_translation`
  proves that for every integer $t \ge 1$, every integer $u \in \mathbb{Z}$, and every
  $\xi \in \mathbb{R}$,
  $$|\langle f, G_{(t, \xi, u)} \rangle| \le \frac{2}{\sqrt{3}} < \sqrt{2}.$$

---

### 2. Absolute Value Bars in Display Equation (3) for Non-Positive Sequences

- **Source location**: `0templateArxiv.tex`, lines 208–216 (Theorem 1.1, Eq. (3)) and line 623
  (Section 3.1), in `arXiv:2206.11158v2`.
- **Informal statement**: Theorem 1.1 allows scalar sequences $\{a_j\}_{j=1}^N$ that are either
  non-positive or non-negative, while display equation (3) writes the three
  candidate block averages $\sum a_j / \sqrt{\cdot}$ without absolute value bars.
- **Note**: In the proof of Theorem 1.1 (line 623), the non-positive case is handled by
  noting *"where we retain the notation of $a_j$ despite a potential change of sign"*, effectively
  replacing $a_j$ by $|a_j| = -a_j$, without updating display equation (3) with absolute value bars
  $|\sum a_j|$ as in Theorem 1.2's equation (4). When all $a_j \le 0$ and at
  least one $a_j < 0$, every nonempty sum $\sum a_j$ is non-positive while
  $\sup_{\gamma \in \Gamma} |\langle f, G_\gamma \rangle| > 0$.
- **Formal repair and verified counterexample**: `MainResults.lean` proves both
  `theorem_positive_const_sign` (showing that for any non-positive or non-negative sequence, the
  global maximum over $\Gamma$ equals the absolute-value formula `waveletMaxFormula` of Eq. (4))
  and `theorem_positive_nonneg` (showing that for non-negative sequences $a_j \ge 0$, the global
  maximum equals the un-barred formula `positiveMaxFormula` of Eq. (3) verbatim). For the
  non-positive sequence $a = (-1, -2)$ (`errataSeqNeg`), `errata_neg_seq_sSup` and
  `errata_neg_seq_unbarred_mismatch` prove that
  $\sup_{\gamma \in \Gamma} |\langle f, G_\gamma \rangle| = 3 / \sqrt{2} > 0$, whereas the
  un-barred expression `positiveMaxFormula` evaluates to $0 < 3 / \sqrt{2}$.

---

### 3. Minor Display Typo in Section 4 Iterative Expansion Equations

- **Source location**: `0templateArxiv.tex`, lines 776–786 (Section 4, display equations (52)–(53)),
  in `arXiv:2206.11158v2`.
- **Note**: After stating the $(m - 1)$-th order telescoping greedy expansion
  $f = \sum_{k=0}^{m-1} \langle R^k f, G_{\gamma_k} \rangle G_{\gamma_k} + R^m f$ accurately in
  Section 2.1 (line 343, Eq. (14)), Section 4's summary display equations (52)–(53) write
  $\langle R^m f(x), G_{\widetilde{\gamma}_i^*} \rangle$ inside the sum over $i$ in place of
  $\langle R^i f, G_{\widetilde{\gamma}_i^*} \rangle$ (and $\sum_{j=1}^N R^m a_j \mathrm{rect}(x - j)$
  in place of the partial-sum coefficient difference $a_j - R^{m+1} a_j$). `Defs.lean`
  (`eq_sum_greedy_add_mpIterResidual`) and `Algorithm.lean`
  (`stepFunLp_eq_iterGreedyApproxLp_add_residual`, `iterGreedyApproxLp_eq_stepFunLp_sub`) formalize
  the exact telescoping expansion consistent with Section 2.1 Eq. (14).

## Source & Attribution

- **Title**: *A Solution for the Greedy Approximation of a Step Function with a Waveform Dictionary*
- **Author(s)**: Jorge Andres Rivero, Pierluigi Vellucci
- **Copyright**: Copyright © 2022 Jorge Andres Rivero, Pierluigi Vellucci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.11158 (`arXiv:2206.11158v2`, `arXiv:2206.11158`); DOI: https://doi.org/10.1016/j.cnsns.2022.106890; *Communications in Nonlinear Science and Numerical Simulation* (Elsevier Mathematics Journals)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All mathematical results from Sections 1–4 of `arXiv:2206.11158v2` (`0templateArxiv.tex`) are
formalized under standard Lean axioms on canonical $L^2(\mathbb{R})$ function spaces
(`MeasureTheory.Lp ℝ 2 volume` and `MeasureTheory.Lp ℂ 2 volume`), together with a general
Hilbert-space formalization of the Temlyakov–Livshitz Weak Greedy Algorithm convergence criterion in
`PaperLib/Analysis/InnerProductSpace/WeakGreedy.lean`:

- **Window functions, rectangular waveform/wavelet dictionaries, step functions, and matching pursuit
  (`Papers/arxiv_2206_11158/Defs.lean`)**: Formalizes general $L^2(\mathbb{R})$ window functions and
  time-frequency atoms (Definition 2.1), verifies the window conditions on the unit rectangular
  indicator `rect` (Eq. (2)), establishes unit norm and $L^2(\mathbb{R})$ density of both the
  rectangular wavelet dictionary and the full waveform dictionary, defines integer-grid step
  functions (Eq. (1)) with their Parseval isometry, and proves the orthogonal residual and
  telescoping greedy expansion identities of Section 2.1 (Eqs. (10)–(13)).
- **Small-scale model case and quasiconvex triangle maximization
  (`Papers/arxiv_2206_11158/Lemmas.lean`)**: Evaluates the cell-window Fourier overlap integrals,
  proves Lemma 2.4 (maximization over $(0, 1] \times \mathbb{R}^2$), proves quasiconvexity of
  $t \mapsto |At + B| / \sqrt{t}$ on $(0, \infty)$ via `QuasiconvexOn`, and proves Lemma 2.5
  (vertex maximization of $\psi_k(s, t)$ over the triangle $T_k$) together with the general $t \ge 1$
  grid-cell reduction.
- **Closed-form waveform and wavelet maximization (`Papers/arxiv_2206_11158/MainResults.lean`)**:
  Proves Theorem 1.2 (Eq. (4)) for arbitrary real scalar sequences over the rectangular wavelet
  dictionary and Theorem 1.1 (Eq. (3)) for constant-sign (non-positive or non-negative) scalar
  sequences over the full complex waveform dictionary, together with the un-barred specialization
  for non-negative sequences and verified counterexamples accompanying `## Formalization Notes`.
- **Alternating-step modulation analysis (`Papers/arxiv_2206_11158/ModulationRemark.lean`)**:
  Formalizes Remark 3.1, including the four support-overlap integral regimes,
  vanishing as $t \to 0^+$, countability of the frequency zero locus at $t = 2$, and strict
  suboptimality of zero modulation $\xi = 0$ on alternating two-step signals.
- **Iterative discrete wavelet matching pursuit and $L^2(\mathbb{R})$ convergence
  (`Papers/arxiv_2206_11158/Algorithm.lean`, `Papers/arxiv_2206_11158/GreedyConvergence.lean`)**:
  Formalizes Section 4's $N(N + 1) / 2$ consecutive-subarray search space (Remark 4.1), exact
  step-function closure under block-average orthogonal projection, residual sign-mixing after the
  first iteration, Theorem 2.2 (proved in full generality in
  `PaperLib.Analysis.InnerProductSpace.WeakGreedy`), and unconditional convergence of the
  iterative rectangular wavelet matching pursuit approximations to the target step function in
  $L^2(\mathbb{R})$.

Section 5 of `arXiv:2206.11158v2` consists solely of numerical simulations and empirical plots on
time-series data and introduces no additional mathematical definitions or theorems. Two minor
statement discrepancies in Theorems 1.1–1.2 (half-integer translation midpoints
$u = n + (t - 1) / 2$ when the optimal scale $t$ is even, and absolute value bars in Eq. (3) when
the scalar sequence is non-positive) and a display-index typo in Section 4 are documented with
verified counterexamples in `## Formalization Notes`.
