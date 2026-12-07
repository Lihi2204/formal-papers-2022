# The Laplacians, Kirchhoff Index and Complexity of Linear Möbius and Cylinder Octagonal-Quadrilateral Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jia-Bao Liu, Lu-Lu Fang, Qian Zheng, and Xin-Bei Peng**, *"The Laplacians, Kirchhoff index and complexity of linear Möbius and cylinder octagonal-quadrilateral networks"*, `arXiv:2205.00866v2` (2022).

## Source & Attribution

- **Title**: *The Laplacians, Kirchhoff index and complexity of linear Möbius and cylinder octagonal-quadrilateral networks*
- **Author(s)**: Jia-Bao Liu, Lu-Lu Fang, Qian Zheng, Xin-Bei Peng
- **Copyright**: Copyright © 2022 Jia-Bao Liu, Lu-Lu Fang, Qian Zheng, Xin-Bei Peng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.00866 (`arXiv:2205.00866v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2205.00866v2` (Sections 1–4 in full; Section 5 is concluding prose with no formal mathematical statements).
- **Canonical carriers**: Uses `SimpleGraph.kirchhoffIndex` (`PaperLib.Combinatorics.ElectricalNetwork.KirchhoffIndex`), `SimpleGraph.spanningTreeCount` (`PaperLib.Combinatorics.MatrixTree.SpectralKirchhoff`), and `SimpleGraph.wienerIndex` (`PaperLib.Combinatorics.SimpleGraph.WienerIndex`).
- **Namespace**: All declarations reside in `namespace Papers.arxiv_2205_00866`, exported via `Papers/arxiv_2205_00866.lean`.

## Mathematical Overview

Let $L_n^{8,4}$ (`linearOctQuadGraph n`) denote the linear octagonal-quadrilateral chain of $n$ octagons and $n$ quadrilaterals on $8n + 2$ vertices (`LinearOctQuadVertex n := Fin (4 * n + 1) ⊕ Fin (4 * n + 1)`), formed by two parallel $(4n + 1)$-vertex rails linked by $2n + 1$ vertical rungs at indices congruent to $0$ or $3$ modulo $4$ ($10n + 1$ edges in total). Identifying the opposite outer rung edges at $0$ and $4n$ in reverse (`mobiusIdentMap`) produces the Möbius octagonal-quadrilateral network $Q_n(8,4)$ (`mobiusOctQuadGraph n`, `mobiusOctQuadGraph_adj_iff_linearOctQuadGraph`), whereas identifying them in order (`cylinderIdentMap`) produces the cylinder octagonal-quadrilateral network $Q'_n(8,4)$ (`cylinderOctQuadGraph n`, `cylinderOctQuadGraph_adj_iff_linearOctQuadGraph`) on `OctQuadVertex n := Fin (4 * n) ⊕ Fin (4 * n)`. Both $Q_n(8,4)$ and $Q'_n(8,4)$ are connected simple graphs with $8n$ vertices and $10n$ edges (`1 ≤ n`).

1. **Automorphism Block Decomposition & Cycle Spectrum (Section 2)**:
   For any finite simple graph $G$ admitting an involutive automorphism $\varpi$, conjugation of the Laplacian matrix $L(G)$ by an explicit orthogonal block matrix $P$ (`involutionDecompP`) block-diagonalizes $L(G)$ into symmetric and anti-symmetric blocks $L_A$ and $L_S$, factoring the characteristic polynomial as $P_{L(G)}(x) = P_{L_A}(x) P_{L_S}(x)$ (Lemma 2.1) and decomposing the Moore–Penrose pseudoinverse trace. Combined with the Gutman–Mohar reciprocal-eigenvalue formula for the Kirchhoff index $Kf(G)$ (Lemma 2.2), the nonzero-eigenvalue product formula for spanning-tree complexity $\mathscr{L}(G)$ (Lemma 2.3), and the explicit Fourier spectrum and Kirchhoff index $Kf(C_m) = (m^3 - m)/12$ of the cycle graph $C_m$ (Lemma 2.4), the rail-swap automorphism $\pi = (1, 1')\cdots(4n, (4n)')$ reduces $Q_n(8,4)$ and $Q'_n(8,4)$ to $L_A = L'_A = L(C_{4n})$ paired with $(4n) \times (4n)$ signed-corner 4-periodic tridiagonal matrices $L_S$ and $L'_S$.

2. **4-Periodic Tridiagonal Recurrences, Kirchhoff Index & Complexity (Section 3)**:
   With conjugate quadratic units $\mu = 15 + 4\sqrt{14}$ and $\nu = 15 - 4\sqrt{14}$ ($\mu + \nu = 30$, $\mu \nu = 1$), solving the coupled 4-periodic tridiagonal recurrences for the principal minors $q_j = \det M_j$ and $q'_j = \det M'_j$ (Claims 1 and 2) yields
   $$\det L_S = \mu^n + \nu^n + 2, \qquad \det L'_S = \mu^n + \nu^n - 2,$$
   and summing all $4n$ deleted principal minors across the four residue classes modulo $4$ gives $(-1)^{4n-1} b_{4n-1} = \frac{9n\sqrt{14}(\mu^n - \nu^n)}{14}$ (Claims 3 and 4, Lemma 3.1). Substituting these into Vieta's formula establishes Theorems 3.2, 3.3, and 3.4 for all $n \ge 1$:
   $$Kf\big(Q_n(8,4)\big) = \frac{32n^3 - 2n}{3} + \frac{36n^2\sqrt{14}}{7} \cdot \frac{\mu^n - \nu^n}{\mu^n + \nu^n + 2},$$
   $$Kf\big(Q'_n(8,4)\big) = \frac{32n^3 - 2n}{3} + \frac{36n^2\sqrt{14}}{7} \cdot \frac{\mu^n - \nu^n}{\mu^n + \nu^n - 2},$$
   $$\mathscr{L}\big(Q_n(8,4)\big) = 2n(\mu^n + \nu^n + 2), \qquad \mathscr{L}\big(Q'_n(8,4)\big) = 2n(\mu^n + \nu^n - 2),$$
   along with exact rational Kirchhoff indices and `< 1 / 200` two-decimal rounding bounds for all $n = 1, \dots, 15$ in Table 1 and exact integer spanning-tree complexities for all $n = 1, \dots, 8$ in Table 2.

3. **Wiener Index & Asymptotic Wiener-to-Kirchhoff Ratio (Section 4)**:
   Partitioning vertices into the $4n$ non-rung vertices of degree $2$ and $4n$ rung vertices of degree $3$ and computing exact shortest-path transmissions via dihedral automorphism orbits yields
   $$W\big(Q_n(8,4)\big) = 32n^3 + 16n^2 + 4n \quad (n \ge 2), \qquad W\big(Q'_n(8,4)\big) = 32n^3 + 16n^2 + 8n \quad (n \ge 1),$$
   with $W(Q_1(8,4)) = 50$ at the $n = 1$ boundary, and establishes Corollary 4.3:
   $$\lim_{n \to \infty} \frac{W(Q_n(8,4))}{Kf(Q_n(8,4))} = 3, \qquad \lim_{n \to \infty} \frac{W(Q'_n(8,4))}{Kf(Q'_n(8,4))} = 3.$$

## Module Structure & Source Correspondence

| Source section / item (`arXiv:2205.00866v2`) | Module | Principal Lean declarations |
|:--- |:--- |:--- |
| Abstract & Section 1: $L_n^{8,4}$, opposite-edge identifications to $Q_n(8,4)$ & $Q'_n(8,4)$, vertex/edge counts, $Kf(G)$ (`SimpleGraph.kirchhoffIndex`), $\mathscr{L}(G)$ (`SimpleGraph.spanningTreeCount`), Section 3 Laplacian blocks | `Papers/arxiv_2205_00866/Defs.lean` | `kirchhoffIndex_eq_sum_sym2`, `kirchhoffIndex_fin_eq_sum_lt`, `OctQuadVertex`, `LinearOctQuadVertex`, `linearOctQuadGraph`, `mobiusOctQuadGraph`, `cylinderOctQuadGraph`, `mobiusOctQuadGraph_adj_iff_linearOctQuadGraph`, `cylinderOctQuadGraph_adj_iff_linearOctQuadGraph`, `card_octQuadVertex`, `card_linearOctQuadVertex`, `card_edgeFinset_linearOctQuadGraph`, `card_edgeFinset_mobiusOctQuadGraph`, `card_edgeFinset_cylinderOctQuadGraph`, `connected_linearOctQuadGraph`, `connected_mobiusOctQuadGraph`, `connected_cylinderOctQuadGraph`, `mobiusLapA`, `mobiusLapS`, `cylinderLapA`, `cylinderLapS`, `lapMatrix_mobiusOctQuadGraph`, `lapMatrix_cylinderOctQuadGraph` |
| Section 2: Eqs. (2.2)–(2.4), Lemma 2.1 (block decomposition), Lemma 2.2 (Gutman–Mohar), Lemma 2.3 (complexity product), Lemma 2.4 ($C_n$ spectrum & $Kf(C_n)$) | `Papers/arxiv_2205_00866/Preliminaries.lean` | `involutionDecompP`, `charpoly_involutionBlockMatrix`, `charpoly_lapMatrix_of_involutive_aut`, `kirchhoffIndex_eq_card_mul_sum_inv_lapEigenvaluesAsc`, `complexity_eq_inv_card_mul_prod_lapEigenvaluesAsc`, `spectrum_lapMatrix_cycleGraph`, `kirchhoffIndex_cycleGraph` |
| Section 3: Claims 1–4, Eq. (3.9), Lemma 3.1 (4-periodic tridiagonal minors & reciprocal eigenvalue sums) | `Papers/arxiv_2205_00866/TridiagonalRecurrence.lean` | `muVal`, `nuVal`, `qDet_four_periodic_system`, `qDet_eq_closedForm`, `qPrimeDet_eq_closedForm`, `periodicLapS`, `det_periodicLapS_one`, `det_periodicLapS_neg_one`, `neg_one_pow_mul_charpoly_coeff_one_periodicLapS`, `sum_inv_eigenvalues_periodicLapS_one`, `sum_inv_eigenvalues_periodicLapS_neg_one` |
| Section 3: Theorems 3.2, 3.3, 3.4, Table 1 ($n = 1, \dots, 15$), Table 2 ($n = 1, \dots, 8$); Section 4: Corollary 4.3 | `Papers/arxiv_2205_00866/MainResults.lean` | `kirchhoffIndex_mobiusOctQuadGraph`, `kirchhoffIndex_cylinderOctQuadGraph`, `complexity_mobiusOctQuadGraph`, `complexity_cylinderOctQuadGraph`, `kirchhoffIndex_mobiusOctQuadGraph_four_to_fifteen`, `kirchhoffIndex_cylinderOctQuadGraph_four_to_fifteen`, `kirchhoffIndex_mobiusOctQuadGraph_one_to_fifteen_approx`, `kirchhoffIndex_cylinderOctQuadGraph_one_to_fifteen_approx`, `complexity_mobiusOctQuadGraph_four_to_eight`, `complexity_cylinderOctQuadGraph_four_to_eight`, `tendsto_wienerIndex_div_kirchhoffIndex_mobiusOctQuadGraph`, `tendsto_wienerIndex_div_kirchhoffIndex_cylinderOctQuadGraph`, `intended_domain_octQuad_three_witness` |
| Section 4: Eqs. (4.12)–(4.17), Theorems 4.1 & 4.2 (Wiener indices & boundary/sum repairs) | `Papers/arxiv_2205_00866/WienerIndex.lean` | `mobiusOmega1_eq`, `mobiusOmega2_eq`, `wienerIndex_mobiusOctQuadGraph`, `wienerIndex_mobiusOctQuadGraph_one`, `cylinderOmega1_eq`, `cylinderOmega2_eq`, `wienerIndex_cylinderOctQuadGraph` |

## Formalization Notes

Four minor display/boundary discrepancies in `arXiv:2205.00866v2` are documented below with compiling counterexamples and amended statements: the $+8n$ vs. $-8n$ linear term when halving Equations (4.15)–(4.16) in Theorem 4.2 / Equation (4.17), making the proof's $n \ge 2$ condition explicit in Theorem 4.1 ($W(Q_1(8,4)) = 50 \neq 52$), starting the spanning-tree eigenvalue product at $i = 2$ rather than $i = 1$ in Lemma 2.3, and the $+2$ vs. $-2$ denominator typo in Equation (3.11).

All citations below refer to the compiled LaTeX source
`The_Laplacians,_Kirchhoff_index_and_complexity_of_linear_M__bius_and_cylinder_octagonal-quadrilateral_networks.tex`
of Jia-Bao Liu, Lu-Lu Fang, Qian Zheng, and Xin-Bei Peng, *"The Laplacians, Kirchhoff index and
complexity of linear Möbius and cylinder octagonal-quadrilateral networks"*, `arXiv:2205.00866v2`
(2022). Every counterexample and amended statement below compiles under standard Lean axioms on
connected finite simple graphs (`SimpleGraph`).

### 1. Theorem 4.2 and Equation (4.17) (Section 4, lines 833–856): $+8n$ vs. $-8n$ in $W(Q'_n(8,4))$

- **Compiled source (`arXiv:2205.00866v2`, Section 4, Theorem 4.2, lines 833–838, and Equation (4.17), lines 850–856)**:
  Theorem 4.2 and the final line of Equation (4.17) state the Wiener index of the cylinder
  octagonal-quadrilateral network $Q'_n(8,4)$ as
  $$W\big(Q'_n(8,4)\big) = 32n^3 + 16n^2 - 8n.$$
- **Note**:
  The degree-stratified interval-sum formulas derived in Equations (4.15) and (4.16) (lines
  841–847) for the $4n$ vertices of degree $2$ and the $4n$ vertices of degree $3$ in $Q'_n(8,4)$
  evaluate for every $n \ge 1$ to
  $$\omega_1 = 4n\left[\left(\sum_{k=1}^{2n-1} k + \sum_{k=1}^{2n} k + \sum_{k=2}^{2n} k + \sum_{k=3}^{2n+1} k\right) + 3 + 4\right] = 4n(8n^2 + 4n + 4),$$
  $$\omega_2 = 4n\left[1 + \left(\sum_{k=1}^{2n-1} k + \sum_{k=1}^{2n} k + \sum_{k=2}^{2n} k + \sum_{k=2}^{2n+1} k\right)\right] = 4n(8n^2 + 4n).$$
  Taking half their sum in Equation (4.17) gives
  $$W\big(Q'_n(8,4)\big) = \frac{\omega_1 + \omega_2}{2} = 32n^3 + 16n^2 + 8n,$$
  with linear term $+8n$ rather than $-8n$. In particular, for $n = 1$ ($8$ vertices, $10$ edges)
  and $n = 2$ ($16$ vertices, $20$ edges), the true Wiener indices of $Q'_1(8,4)$ and $Q'_2(8,4)$
  are $56$ and $336$, whereas $32n^3 + 16n^2 - 8n$ evaluates to $40$ and $304$.
- **Lean counterexamples (`Papers/arxiv_2205_00866/WienerIndex.lean`)**:
  - `Papers.arxiv_2205_00866.wienerIndex_cylinderOctQuadGraph_ne_sub_eight_mul`: for all
    `1 ≤ n`, `(cylinderOctQuadGraph n).wienerIndex ≠ 32 * n ^ 3 + 16 * n ^ 2 - 8 * n`.
  - `Papers.arxiv_2205_00866.wienerIndex_cylinderOctQuadGraph_one_counterexample`:
    `cylinderOctQuadGraph 1` is connected and satisfies
    `(cylinderOctQuadGraph 1).wienerIndex = 56 ≠ 40`.
  - `Papers.arxiv_2205_00866.wienerIndex_cylinderOctQuadGraph_two_counterexample`:
    `cylinderOctQuadGraph 2` is connected and satisfies
    `(cylinderOctQuadGraph 2).wienerIndex = 336 ≠ 304`.
- **Repaired Lean theorems (`Papers/arxiv_2205_00866/WienerIndex.lean`, `MainResults.lean`)**:
  - `Papers.arxiv_2205_00866.cylinderOmega1_eq`,
    `Papers.arxiv_2205_00866.cylinderOmega2_eq`,
    `Papers.arxiv_2205_00866.sum_transmission_cylinderOctQuadGraph_degree_two`, and
    `Papers.arxiv_2205_00866.sum_transmission_cylinderOctQuadGraph_degree_three` verify Equations
    (4.15) and (4.16) both algebraically and from shortest-path graph distances.
  - `Papers.arxiv_2205_00866.wienerIndex_cylinderOctQuadGraph` proves
    `(cylinderOctQuadGraph n).wienerIndex = 32 * n ^ 3 + 16 * n ^ 2 + 8 * n` for all `1 ≤ n`.
  - Because the cubic leading term $32n^3$ is unchanged, Corollary 4.3
    ($\lim_{n\to\infty} W(Q'_n(8,4)) / Kf(Q'_n(8,4)) = 3$) holds as stated
    (`Papers.arxiv_2205_00866.tendsto_wienerIndex_div_kirchhoffIndex_cylinderOctQuadGraph`).

### 2. Theorem 4.1 (Section 4, lines 802–831): Explicit $n \ge 2$ Bound for $W(Q_n(8,4))$

- **Compiled source (`arXiv:2205.00866v2`, Section 4, Theorem 4.1, lines 802–806, and proof line 809)**:
  Theorem 4.1 states
  $$W\big(Q_n(8,4)\big) = 32n^3 + 16n^2 + 4n$$
  without displaying a lower bound on $n$ in the theorem statement, while the opening sentence of
  its proof (line 809) notes $(n \ge 2)$ and Equation (4.12) (line 817) writes $\sum_{k=3}^{2n} k$.
- **Note**:
  At $n = 1$, $Q_1(8,4)$ is a connected simple graph on $8$ vertices and $10$ edges (evaluated at
  $n = 1$ in Theorems 3.2 and 3.4 and Tables 1–2), but each of its four degree-$2$ vertices has
  shortest-path transmission $14$ rather than $8(1)^2 + 4(1) + 3 = 15$ because a path across the
  twisted rung shortens the antipodal distance from $4$ to $3$. Hence
  $W(Q_1(8,4)) = \frac{4 \cdot 14 + 4 \cdot 11}{2} = 50$, whereas
  $32(1)^3 + 16(1)^2 + 4(1) = 52$.
- **Lean counterexample (`Papers/arxiv_2205_00866/WienerIndex.lean`)**:
  - `Papers.arxiv_2205_00866.wienerIndex_mobiusOctQuadGraph_one_counterexample` (with
    `wienerIndex_mobiusOctQuadGraph_one` and `wienerIndex_mobiusOctQuadGraph_one_ne_formula`):
    `mobiusOctQuadGraph 1` is connected and satisfies
    `(mobiusOctQuadGraph 1).wienerIndex = 50 ≠ 52`.
- **Repaired Lean theorem (`Papers/arxiv_2205_00866/WienerIndex.lean`)**:
  - `Papers.arxiv_2205_00866.wienerIndex_mobiusOctQuadGraph` makes the proof's condition `2 ≤ n`
    explicit in the theorem signature and proves
    `(mobiusOctQuadGraph n).wienerIndex = 32 * n ^ 3 + 16 * n ^ 2 + 4 * n` for every `2 ≤ n`,
    alongside `wienerIndex_mobiusOctQuadGraph_one` for `n = 1`.

### 3. Lemma 2.3 (Section 2, lines 187–192): Product Lower Index $i = 2$ vs. $i = 1$

- **Compiled source (`arXiv:2205.00866v2`, Section 2, Lemma 2.3, lines 187–192)**:
  Under the paper's ascending Laplacian eigenvalue convention $0 = \mu_1 < \mu_2 \le \cdots \le \mu_n$
  (Section 1, line 88; Lemma 2.2, line 185), Lemma 2.3 displays the spanning-tree complexity as
  $$\mathscr{L}(G) = \frac{1}{n}\prod_{i=1}^{n} \mu_i.$$
- **Note**:
  Starting the product at $i = 1$ includes the zero Laplacian eigenvalue $\mu_1 = 0$, making the
  right-hand side identically $0$ for every nonempty graph, whereas a connected graph has at least
  one spanning tree. In the cited reference (H. Y. Chen and F. J. Zhang, *Discrete Appl. Math.* 155
  (2007), 654–661) and in Section 3 of `arXiv:2205.00866v2` itself (proof of Theorem 3.4, lines
  756–775), the product is taken over the $n - 1$ nonzero eigenvalues $i = 2, \dots, n$.
- **Lean counterexample (`Papers/arxiv_2205_00866/Preliminaries.lean`)**:
  - `Papers.arxiv_2205_00866.prod_univ_lapEigenvaluesAsc_eq_zero` proves that the full product
    over all indices vanishes on every nonempty finite graph, and
    `Papers.arxiv_2205_00866.lemma2_3_literal_product_counterexample` verifies on the connected
    3-cycle `SimpleGraph.cycleGraph 3` that `(SimpleGraph.cycleGraph 3).spanningTreeCount = 3`
    while $\frac{1}{3}\prod_{i=1}^{3} \mu_i = 0 \neq 3$.
- **Repaired Lean theorem (`Papers/arxiv_2205_00866/Preliminaries.lean`)**:
  - `Papers.arxiv_2205_00866.complexity_eq_inv_card_mul_prod_lapEigenvaluesAsc` proves
    `(G.spanningTreeCount : ℝ) = (1 / |V|) * ∏ k ∈ univ.filter (0 < ·.val), lapEigenvaluesAsc G k`
    for every nonempty finite simple graph `G`.

### 4. Equation (3.11) in the Proof of Lemma 3.1 (Section 3, line 618): Denominator $+2$ vs. $-2$

- **Compiled source (`arXiv:2205.00866v2`, Section 3, Equation (3.11), line 618)**:
  Combining Claims 3 and 4 at the end of the proof of Lemma 3.1, Equation (3.11) displays
  $$\sum_{j=1}^{4n} \frac{1}{\beta_j} = \frac{9n\sqrt{14}}{14}\left(\frac{\mu^n - \nu^n}{\mu^n + \nu^n - 2}\right)$$
  for the eigenvalues $\beta_1, \dots, \beta_{4n}$ of the Möbius block $L_S$.
- **Note**:
  Claim 3 (line 473) establishes $\det L_S = \mu^n + \nu^n + 2$, and Theorem 3.2 (lines 624 and
  631–632) immediately uses $\mu^n + \nu^n + 2$ in the denominator (whereas $\mu^n + \nu^n - 2$ is
  $\det L'_S$ for the cylinder block in Theorem 3.3, line 686). At $n = 1$, the reciprocal
  eigenvalue sum of $L_S$ for $Q_1(8,4)$ equals $\frac{9}{4}$, whereas the $-2$ denominator gives
  $\frac{18}{7} \neq \frac{9}{4}$. (Lines 631–632 in the proof of Theorem 3.2 also omit the
  superscript $n$ on $\nu$ in two intermediate lines, while the theorem statement on line 624
  writes $\nu^n$.)
- **Lean discrepancy witness (`Papers/arxiv_2205_00866/TridiagonalRecurrence.lean`)**:
  - `Papers.arxiv_2205_00866.eq3_11_minus_two_discrepancy_n_one` verifies at $n = 1$ that
    $\sum_{j=1}^{4} \beta_j^{-1} = \frac{9}{4}$ while the expression with $-2$ in the denominator
    evaluates to $\frac{18}{7} \neq \frac{9}{4}$.
- **Repaired Lean theorems (`Papers/arxiv_2205_00866/TridiagonalRecurrence.lean`, `MainResults.lean`)**:
  - `Papers.arxiv_2205_00866.sum_inv_eigenvalues_periodicLapS_one` and
    `Papers.arxiv_2205_00866.sum_inv_eigenvalues_mobiusLapS` prove the $+2$ formula for $L_S$
    for all `1 ≤ n` (while `sum_inv_eigenvalues_periodicLapS_neg_one` and
    `sum_inv_eigenvalues_cylinderLapS` prove the $-2$ formula for $L'_S$).
