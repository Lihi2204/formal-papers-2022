# Reciprocal Distance Energy of Complete Multipartite Graphs (`arXiv:2204.09872v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Rakshith B. R. and B. J. Manjunatha, *Reciprocal distance energy of
complete multipartite graphs* (`arXiv:2204.09872v1`, 2022-04-21), contained inside
`namespace Papers.arxiv_2204_09872` and proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Formalization Notes

All references below are to the compiled text of
`Reciprocal_distance_energy.tex` (`arXiv:2204.09872v1`, 2022-04-21).
The discrepancies in Notes 1–2 below are proved formally inside `namespace Papers.arxiv_2204_09872`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and Note 3 records the
explicit standing connectedness and non-degeneracy hypotheses.

### 1. Quadratic Coefficient in Bipartite Edge-Deleted Spectrum (Section 4, Lemma 4.3, p. 8, line 377)

- **Compiled statement**: Lemma 4.3 (`Reciprocal_distance_energy.tex`, lines
  374–379) states that the reciprocal distance spectrum of $K_{m,n} \setminus \{e\}$ consists of
  $-1/2$ with multiplicity $m + n - 4$ and the four roots of
  $$144 t^4 + (-72 m - 72 n + 288) \lambda^3 + ((-108 n - 108) m - 108 q + 344) \lambda^2
    + ((-108 n - 22) m - 22 n + 136) \lambda + (21 n - 41) m - 41 n + 57,$$
  where the proof on line 388 sets $p = m - 1$ and $q = n - 1$ and substitutes $a = 1/3$,
  $b = 1/2$, $c = 1$ into Lemma 4.2.
- **Note**: Substituting $a = 1/3$, $b = 1/2$, $c = 1$, $p = m - 1$, and $q = n - 1$ into
  Lemma 4.2 and clearing the denominator $144$ yields the quadratic coefficient
  $$144 \left(-\frac{3}{4} p q - \frac{3}{2} p - \frac{3}{2} q + \frac{5}{36}\right)
    = (-108 n - 108) m - 108 n + 344,$$
  so the term printed as $-108 q$ should be $-108 n$ (matching $q = n - 1$ with an extra $+108$
  merged into $+236 + 108 = +344$).
- **Compiling counterexample**:
  `Papers.arxiv_2204_09872.bipartiteMinusEdgePrintedPoly_counterexample_two_two`
  (`Papers/arxiv_2204_09872/EdgeDeletionSpectrum.lean`) constructs the connected edge-deleted
  graph $G = K_{2,2} \setminus \{e\}$ ($m = n = 2$, $q = n - 1 = 1$, satisfying all standing
  hypotheses) and proves that `(reciprocalDistanceMatrix G).charpoly.roots` differs from the
  root multiset produced by the printed quadratic coefficient (`bipartiteMinusEdgePrintedPoly 2 2 1`).
- **Amended formalization**: `Papers.arxiv_2204_09872.bipartiteMinusEdgePoly`,
  `Papers.arxiv_2204_09872.charpoly_reciprocalDistanceMatrix_completeBipartite_deleteEdge`, and
  `Papers.arxiv_2204_09872.roots_charpoly_reciprocalDistanceMatrix_completeBipartite_deleteEdge`
  prove the exact characteristic polynomial and root multiset using $-108 n + 344$.

### 2. Lower-Bound Quotient Average in the Proof of Case (iii) (Section 2, Theorem 2.3(iii), p. 6, lines 241–249)

- **Compiled text**: On line 105, the paper sets $\frac{r_1}{n_1} = \max_{1 \le i \le k} \frac{r_i}{n_i}$
  and $\frac{r_k}{n_k} = \min_{1 \le i \le k} \frac{r_i}{n_i}$. Theorem 2.3(iii) (`Reciprocal_distance_energy.tex`,
  line 121) assumes $a < 0$ and $a(k - 1) + \frac{r_k}{n_k} \le \lambda_{n_i}(M_i) \le 0$ for all
  $1 \le i \le k$. However, in Case III of the proof (lines 241 and 249), the text assumes and
  applies the strictly stronger inequality $a(k - 1) + \frac{r_1}{n_1} \le \lambda_{i n_i} \le 0$.
- **Note**: Under the stated hypotheses of Theorem 2.3(iii) with $\frac{r_k}{n_k} = \min_j \frac{r_j}{n_j}$,
  the proof's inequality $a(k - 1) + \max_j \frac{r_j}{n_j} \le \lambda_{\min}(M_i)$ need not
  hold whenever the block row-sum averages $\frac{r_j}{n_j}$ are not constant across blocks.
- **Compiling counterexample**:
  `Papers.arxiv_2204_09872.partitionedMatrix_caseIII_max_bound_counterexample`
  (`Papers/arxiv_2204_09872/PartitionedEnergy.lean`) exhibits $k = 2$, block sizes `![2, 1]`,
  symmetric trace-zero constant-row-sum blocks $M_0 = J_2 - I_2$ ($r_0 = 1$, $\lambda_{\min}(M_0) = -1$)
  and $M_1 = 0$ ($r_1 = 0$, $\lambda_{\min}(M_1) = 0$), and $a = -1 < 0$. Every standing
  assumption of Theorem 2.3(iii) holds ($a(k - 1) + \min_j (r_j / p_j) = -1 \le \lambda_{\min}(M_i) \le 0$)
  together with the Case (iii) energy conclusion, whereas
  $a(k - 1) + \max_j (r_j / p_j) = -1 + 1/2 = -1/2 > -1 = \lambda_{\min}(M_0)$.
- **Amended formalization**: Theorem 2.3(iii) itself
  (`Papers.arxiv_2204_09872.traceNorm_partitionedMatrix_eq_sum_sub_two_mul_min`) holds verbatim as
  stated on line 121 and is proved without the $\max_j (r_j / p_j)$ inequality via the Rayleigh
  quotient of `partitionedSymmQuotient` on $x_j = 1 / \sqrt{p_j}$ combined with
  $\mathrm{trace}(M_i) = 0$.

### 3. Explicit Standing Connectedness and Non-Degeneracy Hypotheses (Sections 1–4)

Section 1 (`Reciprocal_distance_energy.tex`, line 88) imposes a standing convention that all graphs
considered are simple, connected, and undirected, and matrix/block dimensions are positive. In Lean,
natural-number dimensions start at `0`, so the formal statements record these implicit
non-degeneracy and connectedness hypotheses explicitly:

- **Lemma 2.1 (`Reciprocal_distance_energy.tex`, lines 108–111)**: `exists_ostrowski_theta` and
  `exists_ostrowski_theta_real` (`Papers/arxiv_2204_09872/GraphMatrices.lean`) include `0 < n`
  so the extremal eigenvalues $\lambda_1(S^T S)$ and $\lambda_n(S^T S)$ are well-indexed on `Fin n`.
- **Theorem 2.3 (`Reciprocal_distance_energy.tex`, lines 96–122)**:
  `traceNorm_partitionedMatrix_eq_sum`, `traceNorm_partitionedMatrix_eq_two_mul_max`, and
  `traceNorm_partitionedMatrix_eq_sum_sub_two_mul_min` (`Papers/arxiv_2204_09872/PartitionedMatrix.lean`,
  `Papers/arxiv_2204_09872/PartitionedEnergy.lean`) include `∀ i, 1 ≤ p i` (and `1 ≤ k` in Case (iii))
  so block dimensions $n_i$ are positive and the averages $r_i / p_i$ and $\lambda_n(M)$ are
  non-vacuously defined.
- **Lemma 4.2 (`Reciprocal_distance_energy.tex`, lines 360–373)**: `charpoly_edgeDeletedBlockMatrix`
  and `roots_charpoly_edgeDeletedBlockMatrix` (`Papers/arxiv_2204_09872/EdgeDeletionSpectrum.lean`)
  include `1 ≤ p` and `1 ≤ q`, matching the $p - 1$ and $q - 1$ eigenvector families and four-block
  indexing used in the proof (lines 364–365; without $1 \le p, q$, e.g. at $p = 0, q = 1$, the
  $3 \times 3$ matrix $E$ cannot have the degree-$4$ characteristic polynomial on the right-hand side).
- **Lemma 4.3 (`Reciprocal_distance_energy.tex`, lines 374–388)**:
  `charpoly_reciprocalDistanceMatrix_completeBipartite_deleteEdge` and
  `roots_charpoly_reciprocalDistanceMatrix_completeBipartite_deleteEdge`
  (`Papers/arxiv_2204_09872/EdgeDeletionSpectrum.lean`) include `2 ≤ m` and `2 ≤ n`, which is sharp
  for the standing connectedness convention (witnessed by
  `not_connected_completeBipartiteGraph_deleteEdge_one_two` on $K_{1,2} \setminus \{e\}$) and matches
  $p = m - 1 \ge 1$, $q = n - 1 \ge 1$ in the proof (line 388).
- **Multipartite and tripartite results (`Reciprocal_distance_energy.tex`, lines 251–286, 429–431)**:
  Section 2–3 multipartite theorems explicitly carry `2 ≤ k` and `1 ≤ p i` (or `2 ≤ p i` in
  Corollaries 2.4 and 2.9 as stated), and Theorem 4.5 includes `1 ≤ p`, `1 ≤ q`, `1 ≤ r` so
  $K_{p,q,r}$ has three nonempty parts and $K_{p,q,r} \setminus \{e\}$ remains connected
  (`connected_completeTripartiteGraph_deleteEdge`).

## Source & Attribution

- **Title**: *Reciprocal distance energy of complete multipartite graphs*
- **Author(s)**: Rakshith B. R., B. J. Manjunatha
- **Copyright**: Copyright © 2022 Rakshith B. R., B. J. Manjunatha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.09872 (`arXiv:2204.09872v1`, 2022-04-21); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source file**: `Reciprocal_distance_energy.tex` (`arXiv:2204.09872v1`,
  compiled through `\end{document}` at line 513).
- **Completeness**: Formalizes all graph-matrix definitions, lemmas, theorems, and Section 2–4
  corollaries of the preprint on canonical shared carriers (`SimpleGraph.completeMultipartiteGraphFin`,
  `SimpleGraph.distanceMatrix`, `SimpleGraph.seidelMatrix`, `SimpleGraph.energy`,
  `SimpleGraph.spectralRadius`, `Matrix.traceNorm`, `Matrix.blockEquitableMatrix`,
  `Matrix.realSpectralRadius`), together with non-vacuity benchmarks ($K_{2,2}$, $K_{3,2,1}$,
  $K_{7,7} \setminus \{e\}$, $K_{8,8} \setminus \{e\}$, $K_{2,2,2} \setminus \{e\}$) and compiling
  disproofs for the two statement/proof discrepancies recorded in
  `## Formalization Notes`.

## Module Map

- [`GraphMatrices.lean`](Papers/arxiv_2204_09872/GraphMatrices.lean) — `negEigenvalueSum` and trace-zero identity
  $\mathcal{E}(H) = -2 S^-(H)$; reciprocal distance (`reciprocalDistanceMatrix`,
  `reciprocalDistanceEnergy`, `reciprocalDistanceSpectralRadius`), distance (`distanceEnergy`),
  Seidel (`seidelEnergy`), complementary distance (`complementaryDistanceMatrix`,
  `complementaryDistanceEnergy`), and reciprocal complementary distance
  (`reciprocalComplementaryDistanceMatrix`, `reciprocalComplementaryDistanceEnergy`) matrices and
  energies; Ostrowski's quantitative law of inertia (`exists_ostrowski_theta`,
  `exists_ostrowski_theta_real`); and Weyl's additive eigenvalue inequalities
  (`weyl_eigenvalues₀_add_lower`, `weyl_eigenvalues₀_add_upper`).
- [`PartitionedMatrix.lean`](Papers/arxiv_2204_09872/PartitionedMatrix.lean) — special partitioned matrix
  `partitionedMatrix`, quotient `partitionedQuotientMatrix` and symmetric quotient
  `partitionedSymmQuotient`, characteristic polynomial factorization `charpoly_partitionedMatrix` and
  root multiset decomposition `roots_charpoly_partitionedMatrix`, negative-sum reduction
  `traceNorm_partitionedMatrix_eq_sum_sub_two_mul_negSum`, and Cases (i)–(ii) of the partitioned
  matrix energy theorem (`traceNorm_partitionedMatrix_eq_sum`,
  `traceNorm_partitionedMatrix_eq_two_mul_max`).
- [`PartitionedEnergy.lean`](Papers/arxiv_2204_09872/PartitionedEnergy.lean) — Case (iii) of the partitioned matrix energy
  theorem (`traceNorm_partitionedMatrix_eq_sum_sub_two_mul_min`), all six Section 2 complete
  multipartite graph energy corollaries (distance, reciprocal distance, Seidel, ordinary adjacency,
  complementary distance, and reciprocal complementary distance energies), benchmark on $K_{2,2}$,
  and `partitionedMatrix_caseIII_max_bound_counterexample`.
- [`ExtremalMultipartite.lean`](Papers/arxiv_2204_09872/ExtremalMultipartite.lean) — complete split graph
  `completeSplitGraph` ($CS(n, k)$), canonical multipartite isomorphisms with $CS(n, k)$ and
  Mathlib's Turán graph $T(n, k)$, Cauchy's interlacing theorem `cauchy_interlacing_eigenvalues₀`,
  strict monotonicity of reciprocal distance spectral radius and energy under part balancing
  (`reciprocalDistanceSpectralRadius_lt_of_balance`, `reciprocalDistanceEnergy_lt_of_balance`), the
  extremality inequalities $\mathcal{E}_{RD}(CS(n, k - 1)) \le \mathcal{E}_{RD}(G) \le
  \mathcal{E}_{RD}(T(n, k))$ with if-and-only-if equality characterizations
  (`extremal_reciprocalDistanceEnergy_completeMultipartite`), and the $K_{3,2,1}$ benchmark.
- [`EdgeDeletionSpectrum.lean`](Papers/arxiv_2204_09872/EdgeDeletionSpectrum.lean) — entrywise nonnegative spectral radius
  monotonicity (`maxEigenvalue_mono_of_nonneg`), four-block edge-deleted matrix
  `edgeDeletedBlockMatrix` and its characteristic polynomial factorization
  (`charpoly_edgeDeletedBlockMatrix`, `roots_charpoly_edgeDeletedBlockMatrix`), reciprocal distance
  characteristic polynomial and spectrum of $K_{m,n} \setminus \{e\}$
  (`charpoly_reciprocalDistanceMatrix_completeBipartite_deleteEdge`,
  `roots_charpoly_reciprocalDistanceMatrix_completeBipartite_deleteEdge`), and the compiling
  counterexample `bipartiteMinusEdgePrintedPoly_counterexample_two_two`.
- [`EdgeDeletion.lean`](Papers/arxiv_2204_09872/EdgeDeletion.lean) — exact reciprocal distance spectral radius and energy
  of $K_{q,q}$ and $K_{q,q} \setminus \{e\}$, the threshold transition
  ($\mathcal{E}_{RD}(K_{q,q} \setminus \{e\}) < \mathcal{E}_{RD}(K_{q,q})$ for $2 \le q \le 7$ vs.
  $\mathcal{E}_{RD}(K_{q,q}) < \mathcal{E}_{RD}(K_{q,q} \setminus \{e\})$ for $q \ge 8$),
  complete tripartite graph `completeTripartiteGraph` ($K_{p,q,r}$), single-positive-eigenvalue
  energy identity and edge-deletion non-increase
  $\mathcal{E}_{RD}(K_{p,q,r} \setminus \{e\}) \le \mathcal{E}_{RD}(K_{p,q,r})$
  (`reciprocalDistanceEnergy_completeTripartite_deleteEdge_le`), and benchmarks at $q = 7$, $q = 8$,
  and $K_{2,2,2}$.

## Source Correspondence

| Source item (`Reciprocal_distance_energy.tex`, `arXiv:2204.09872v1`) | Lean 4 declaration(s) in `Papers.arxiv_2204_09872` | Module |
|:--- |:--- |:--- |
| Section 2 (`eq1`, L125–128): $\mathcal{E}(H) = -2 S^-(H)$ | `negEigenvalueSum`, `traceNorm_eq_neg_two_mul_negEigenvalueSum` | `GraphMatrices` |
| Section 1 (L88–92): $RD(G)$, $\mathcal{E}_{RD}$, $D$, $S$, $CD$, $RCD$, $CS(n, k)$, $T(n, k)$ | `reciprocalDistanceMatrix`, `reciprocalDistanceEnergy`, `distanceEnergy`, `seidelEnergy`, `complementaryDistanceMatrix`, `reciprocalComplementaryDistanceMatrix`, `completeSplitGraph`, `turanGraphIsoCompleteMultipartite` | `GraphMatrices`, `ExtremalMultipartite` |
| Lemma 2.1 (`ost`, L108–111): Ostrowski's inertia theorem | `exists_ostrowski_theta`, `exists_ostrowski_theta_real` | `GraphMatrices` |
| Lemma 2.2 (`l2`, L113–116): Weyl's additive inequalities | `weyl_eigenvalues₀_add_lower`, `weyl_eigenvalues₀_add_upper` | `GraphMatrices` |
| Section 2 (`spec`, `eq3`, L218–232): partitioned spectrum & reduction | `charpoly_partitionedMatrix`, `roots_charpoly_partitionedMatrix`, `traceNorm_partitionedMatrix_eq_sum_sub_two_mul_negSum` | `PartitionedMatrix` |
| Theorem 2.3(i)–(ii) (`thm1`, L117–120): partitioned energy Cases (i)–(ii) | `traceNorm_partitionedMatrix_eq_sum`, `traceNorm_partitionedMatrix_eq_two_mul_max` | `PartitionedMatrix` |
| Theorem 2.3(iii) (`thm1`, L121): partitioned energy Case (iii) | `traceNorm_partitionedMatrix_eq_sum_sub_two_mul_min` (+ `partitionedMatrix_caseIII_max_bound_counterexample`) | `PartitionedEnergy` |
| Corollary 2.4 (L251–256): $\mathcal{E}_D(K_{p_0,\dots,p_{k-1}}) = 4(n - k)$ | `distanceEnergy_completeMultipartiteGraphFin` | `PartitionedEnergy` |
| Corollary 2.5 (`cor`, L257–262): $\mathcal{E}_{RD}(K_{p_0,\dots,p_{k-1}}) = 2 \lambda_1(RD)$ | `reciprocalDistanceEnergy_completeMultipartiteGraphFin`, `reciprocalDistanceEnergy_eq_two_mul_max_of_iso_completeMultipartite` | `PartitionedEnergy` |
| Corollary 2.6 (L263–268): $\mathcal{E}_S(K_{p_0,\dots,p_{k-1}}) = 2(n - k) - 2 \lambda_{\min}(S)$ | `seidelEnergy_completeMultipartiteGraphFin` | `PartitionedEnergy` |
| Corollary 2.7 (L269–274): $\mathcal{E}(K_{p_0,\dots,p_{k-1}}) = 2 \lambda_1(A)$ | `energy_completeMultipartiteGraphFin` | `PartitionedEnergy` |
| Corollary 2.8 (L275–280): $\mathcal{E}_{CD}(K_{p_0,\dots,p_{k-1}}) = 2 \lambda_1(CD)$ | `complementaryDistanceEnergy_completeMultipartiteGraphFin` | `PartitionedEnergy` |
| Corollary 2.9 (L281–286): $\mathcal{E}_{RCD}(K_{p_0,\dots,p_{k-1}}) = 2(n - k)$ | `reciprocalComplementaryDistanceEnergy_completeMultipartiteGraphFin` | `PartitionedEnergy` |
| Lemma 3.1 (`bo`, L290–292): Cauchy's interlacing theorem | `cauchy_interlacing_eigenvalues₀` | `ExtremalMultipartite` |
| Lemma 3.2 (`lemma5`, L293–334): part-balancing spectral radius increase | `reciprocalDistanceSpectralRadius_completeBipartiteFin`, `reciprocalDistanceSpectralRadius_lt_of_balance`, `reciprocalDistanceSpectralRadius_lt_of_adj_balance` | `ExtremalMultipartite` |
| Theorem 3.3 (L335–347): $CS(n, k - 1)$ and $T(n, k)$ extremality & equality | `extremal_reciprocalDistanceEnergy_completeMultipartite` (and equality iff theorems) | `ExtremalMultipartite` |
| Lemma 4.1 (`cl`, L350–352): nonnegative matrix spectral radius monotonicity | `maxEigenvalue_mono_of_nonneg`, `eigenvalues₀_zero_mono_of_nonneg` | `EdgeDeletionSpectrum` |
| Lemma 4.2 (`ld1`, L360–373): spectrum of four-block matrix $E$ | `edgeDeletedBlockMatrix`, `edgeDeletedBlockPoly`, `charpoly_edgeDeletedBlockMatrix`, `roots_charpoly_edgeDeletedBlockMatrix` | `EdgeDeletionSpectrum` |
| Lemma 4.3 (`dl2`, L374–388): $RD$-spectrum of $K_{m,n} \setminus \{e\}$ | `bipartiteMinusEdgePoly`, `charpoly_reciprocalDistanceMatrix_completeBipartite_deleteEdge`, `roots_charpoly_reciprocalDistanceMatrix_completeBipartite_deleteEdge` (+ `bipartiteMinusEdgePrintedPoly_counterexample_two_two`) | `EdgeDeletionSpectrum` |
| Theorem 4.4 (L389–420): $K_{q,q} \setminus \{e\}$ vs. $K_{q,q}$ transition at $q = 7, 8$ | `reciprocalDistanceEnergy_completeBipartite_self`, `reciprocalDistanceEnergy_completeBipartite_deleteEdge_eq_two`, `_eq_of_three_le`, `_lt`, `_lt_deleteEdge` | `EdgeDeletion` |
| Theorem 4.5 (L429–446): $\mathcal{E}_{RD}(K_{p,q,r} \setminus \{e\}) \le \mathcal{E}_{RD}(K_{p,q,r})$ | `completeTripartiteGraph`, `connected_completeTripartiteGraph_deleteEdge`, `reciprocalDistanceEnergy_completeTripartite_deleteEdge_eq_two_mul_max`, `reciprocalDistanceEnergy_completeTripartite_deleteEdge_le` | `EdgeDeletion` |
