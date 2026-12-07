# The Hausdorff Dimension of Spectrum of a Class of Generalized Thue–Morse Hamiltonians

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Qinghui Liu and Zhiyi Tang, *"The Hausdorff dimension of spectrum of a class of gerneralized Thue-Morse Hamiltonians"* (`arXiv:2202.08592v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Inductive Base Level in Section 4 (`m = 2`, `gtm2022.tex` lines 411–433)

- **Source location**: `gtm2022.tex` (`arXiv:2202.08592v1`), Section 4, lines 411–433.
- **Note**: After noting at line 411 that $x_{n+1}(t) = 2$ whenever $n \ge 2$ and $x_n(t) \in \{0, 2\}$, the inductive construction of $(\mathscr{G}_n)_{n \ge 1}$ at lines 421–433 starts at level $n = 1$ with $\mathscr{G}_1 = \{I\} \subset \mathscr{F}_1$ and takes $u \le t_0 < t_1 \le v$ in $J = [u, v] \in \mathscr{G}_n$ with $x_n(t_i) \in \{0, 2\}$, asserting *"Since $x_{n+1}(t_0) = x_{n+1}(t_1) = 2$, ..."*. For $n = 1$ and any $\lambda > 0$, one of $t_0, t_1$ satisfies $x_1(t_i) = 2$; at that point $x_1(t) = (t^2 - \lambda^2)^2 - 4t^2 + 2 = 2$ implies $(t^2 - \lambda^2)^2 = 4t^2$ and $t \ne 0$, whereas $y_1(t) - 2 = -4\lambda^2(t^2 - \lambda^2)^2 = -16\lambda^2 t^2$, yielding
  $$x_2(t) = x_1(t)^2 (y_1(t) - 2) + 2 = 2 - 64\lambda^2 t^2 < 2.$$
  Thus $x_{n+1}(t_0) = x_{n+1}(t_1) = 2$ does not hold at $n = 1$.
- **Lean counterexample**:
  - `Papers.arxiv_2202_08592.errata_m_eq_two_level_one_counterexample` (`Papers/arxiv_2202_08592/DimensionBounds.lean`): proves that for every $\lambda > 0$, every level-1 band $I \in \mathscr{F}_1$, and any $t_0 < t_1$ in $I$ with $x_1(t_0), x_1(t_1) \in \{0, 2\}$, we have $\neg(x_2(t_0) = 2 \land x_2(t_1) = 2)$.
  - `Papers.arxiv_2202_08592.errata_m_eq_two_lam_one_concrete_counterexample` (`Papers/arxiv_2202_08592/DimensionBounds.lean`): explicit numerical witness at $\lambda = 1$ and $t = \sqrt{2} - 1$, where $x_1(\sqrt{2} - 1) = 2$ and $x_2(\sqrt{2} - 1) = 2 - 64(\sqrt{2} - 1)^2 < 2$.
- **Formalization repair**: Starting the inductive band splitting at $n = 2$ (`gtmTwoRawLevel` initialized at a level-2 band $I_2 \in \mathscr{F}_2$, indexed as the level-shifted separating nested structure `gtmTwoShiftedSNS lam k := gtmTwoRawLevel lam (k + 1)` for $k \ge 1$) places every step in the regime $n \ge 2$ where $y_n - 2 = (x_n - 2)(x_{n-1}^2 - 2)^2$ holds, preserving the branching factor $2$, derivative recurrence, and final lower bound $\dim_H \sigma(H_{2,\lambda}) \ge \log \Lambda_2 / \log \gamma_2 > \log 2 / \log 88$ (`gtm_dimH_lower_bound_two`).

### 2. Level Indexing in Proposition 3 (`gtm2022.tex` lines 369–385)

- **Source location**: `gtm2022.tex` (`arXiv:2202.08592v1`), Section 3, Proposition 3, lines 369–385.
- **Note**: For a separating nested structure $(\mathscr{I}_n)_{n \ge 1}$ indexed by positive integers $n \ge 1$, conditions i) and ii) in the preprint are written with $\forall n \ge 0$ (and $\forall n, k \ge 0$). In `Papers.arxiv_2202_08592.sns_dimH_lower_bound` (`Papers/arxiv_2202_08592/SeparatingNestedStructure.lean`), the level quantifier is indexed over $1 \le n$ (and $0 \le k$) to match the domain $(\mathscr{I}_n)_{n \ge 1}$, and positivity of the descendant count in the denominator of condition ii) is made explicit.

## Source & Attribution

- **Title**: *The Hausdorff dimension of spectrum of a class of gerneralized Thue-Morse Hamiltonians*
- **Author(s)**: Qinghui Liu, Zhiyi Tang
- **Copyright**: Copyright © 2022 Qinghui Liu, Zhiyi Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.08592 (`arXiv:2202.08592v1`); arXiv math.SP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, intermediate lemmas, propositions, theorems, and corollaries of `gtm2022.tex` (`arXiv:2202.08592v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Discrete Schrödinger Operator & Trace Recurrence (Sections 1–2)**: The generalized Thue–Morse substitution $\tau_m(a) = a^m b^m$, $\tau_m(b) = b^m a^m$ (`m ≥ 2`), two-sided fixed-point sequence $\xi \in \{a, b\}^{\mathbb{Z}}$, bounded self-adjoint discrete Schrödinger operator $H_{m,\lambda}$ on $\ell^2(\mathbb{Z}; \mathbb{C})$, Kolář–Ali trace recurrence via second-kind Chebyshev polynomials $d_k$, and trigonometric/exterior Chebyshev estimates.
- **Floquet–Toda Theory & Exact Spectral Identity (Section 2)**: Real-rootedness of $p \pm 2$ via Hermitian Floquet–Bloch Jacobi matrices, non-vanishing first derivative on $|p(t)| < 2$, Toda's concavity inequality $p''(t) < 0$ at upper critical points, monotone Floquet band decomposition $\mathscr{F}(x_n)$ of cardinality $(2m)^n$, and the exact spectral identity
  $$\sigma(H_{m,\lambda}) = \overline{\bigcap_{n \ge 1} \bigcup_{k \ge n} \sigma_k}.$$
- **Separating Nested Structures & Dimension Bounds (Sections 3–4)**: General Hausdorff dimension lower bound for balanced separating nested structures (Proposition 3, citing Liu–Qu–Yao Proposition 5.7), the $m > 2$ branching and derivative-growth construction (`gtm_dimH_lower_bound_of_gt_two`), the $m = 2$ level-1 counterexample and repaired level-2 construction (`gtm_dimH_lower_bound_two`), Theorem 1 (`gtm_spectrum_dimH_lower_bound`, `gtm_spectrum_toReal_dimH_lower_bound`):
  $$\dim_H \sigma(H_{m,\lambda}) \ge \frac{\log \Lambda_m}{\log \gamma_m} > \frac{\log \Lambda_m}{\log(64m + 4)} \quad (m \ge 2,\; \lambda > 0),$$
  and Corollary 2 (`tendsto_dimH_spectrum_gtmHamiltonian`): $\lim_{m \to \infty} \dim_H \sigma(H_{m,\lambda}) = 1$.

See `## Formalization Notes` for a statement discrepancy in Section 4 (`m = 2`) at inductive level $n = 1$ and its level-$2$ repair.

## Module Structure

| Module | Paper Section | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2202_08592.lean` | All | Public root module importing all eight formalization leaves |
| `Papers/arxiv_2202_08592/HamiltonianTraceMap.lean` | Sections 1, 2, 4 | Substitution $\tau_m$, two-sided sequence $\xi$, $H_{m,\lambda}$, $\Lambda_m$, $\gamma_m$, transfer matrices $T_n$, Kolář–Ali recurrence (5), $m = 2$ recurrence (14), Chebyshev bounds (6)–(9) |
| `Papers/arxiv_2202_08592/FloquetRoots.lean` | Section 2 | Hermitian Bloch–Jacobi matrices, Chambers determinant identity, real linear splitting in $[-2, 2]$, non-vanishing derivative on $|p(t)| < 2$, Toda inequality (4) |
| `Papers/arxiv_2202_08592/FloquetBands.lean` | Sections 2–4 | Monotone Floquet band family $\mathscr{F}(p)$, interior disjointness, exact band count, union identity, local-maximum band splitting |
| `Papers/arxiv_2202_08592/SeparatingNestedStructure.lean` | Section 3 | Separating nested structures (SNS), symbolic path space Prokhorov measure, Proposition 3, uniform-branching specialization |
| `Papers/arxiv_2202_08592/LowerSpectralInclusion.lean` | Section 2 | Polynomial bridge $x_n = \mathrm{wordTracePoly}$, Weyl's criterion on $\ell^2(\mathbb{Z}; \mathbb{C})$, lower spectral inclusion via unimodular eigenvectors and tent cutoffs |
| `Papers/arxiv_2202_08592/SpectralIdentity.lean` | Section 2 | Periodic approximants $H_{m,\lambda}^{(r)}$, Floquet Green's function resolvent bound, upper spectral inclusion, exact spectral identity (2) |
| `Papers/arxiv_2202_08592/GtTwoDimensionBound.lean` | Section 3 | Shared monotone-band SNS/Lyapunov lemmas, $m > 2$ band splitting and SNS, derivative growth bound, $\dim_H \sigma(H_{m,\lambda}) \ge \log \Lambda_m / \log \gamma_m$ |
| `Papers/arxiv_2202_08592/DimensionBounds.lean` | Sections 1, 4 | Section 4 ($m = 2$) level-1 counterexample, repaired level-2 SNS dimension bound, Theorem 1, Corollary 2, joint non-vacuity witness |
