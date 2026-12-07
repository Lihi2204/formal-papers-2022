# The Generalized Reciprocal Distance Matrix of Graphs (`arXiv:2204.03787v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Gui-Xian Tian, Mei-Jiao Cheng, and Shu-Yu Cui**, *"The generalized
reciprocal distance matrix of graphs"* (`arXiv:2204.03787v1`, `math.CO`, 2022).

## Source & Attribution

- **Title**: *The generalized reciprocal distance matrix of graphs*
- **Author(s)**: Gui-Xian Tian, Mei-Jiao Cheng, Shu-Yu Cui
- **Copyright**: Copyright © 2022 Gui-Xian Tian, Mei-Jiao Cheng, Shu-Yu Cui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.03787 (`arXiv:2204.03787`, formalized from `arXiv:2204.03787v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For a finite simple graph $G = (V, E)$, let $RD(G)$ denote its reciprocal distance (Harary) matrix
with off-diagonal entries $1 / d_G(u, v)$ (and $0$ on the diagonal or between disconnected
vertices), and let $RT(G) = \mathrm{diag}(RTr_G(u))_{u \in V}$ denote its diagonal matrix of vertex
reciprocal transmissions $RTr_G(u) = \sum_{v \ne u} 1 / d_G(u, v)$. Following Nikiforov's convex
interpolation $A_\alpha(G)$ of degree and adjacency matrices, `arXiv:2204.03787v1` studies the
one-parameter family

$$RD_\alpha(G) = \alpha\,RT(G) + (1 - \alpha)\,RD(G), \qquad \alpha \in [0, 1],$$

which unifies the reciprocal distance matrix $RD_0(G) = RD(G)$, the scaled reciprocal distance
signless Laplacian $RD_{1/2}(G) = \frac{1}{2} RQ(G)$, the diagonal transmission matrix
$RD_1(G) = RT(G)$, and the difference identity $RD_\alpha(G) - RD_\beta(G) = (\alpha - \beta) RL(G)$.

Every definition, lemma, proposition, theorem, corollary, remark, and positive-semidefiniteness
threshold formula across Sections 1–5 of `arXiv:2204.03787v1` is formalized and proved from first
principles under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
imported custom axioms. Seven minor statement discrepancies identified during formalization
(such as omitted $\alpha < 1$ hypotheses in equality characterizations where $RD_1(G) = RT(G)$
becomes diagonal) are accompanied by explicit machine-checked counterexamples and sharp repaired
theorems; see [Formalization Notes](#formalization-notes) for details.

## Module Map

All declarations live in `namespace Papers.arxiv_2204_03787` across the 15 standalone modules under
[`Papers/arxiv_2204_03787/`](Papers/arxiv_2204_03787/).

| Module | Source Coverage (`arXiv:2204.03787v1`) | Principal Formalized Content |
| :--- | :--- | :--- |
| `Defs.lean` | §1 (L41–65), §4 eq. (19) (L604–615) | `reciprocalDistMatrix`, `reciprocalTransmission`, `hararyIndex`, `IsReciprocalTransmissionRegular`, `IsReciprocalTransmissionRegularGraph`, `reciprocalTransMatrix`, `reciprocalLapMatrix`, `reciprocalSignlessLapMatrix`, `genReciprocalDistMatrix`, quadratic-form expansions, and positive semidefiniteness for $\alpha \ge 1/2$ (`posSemidef_genReciprocalDistMatrix_of_half_le`) |
| `Spectrum.lean` | §1 (L56–65), §5 (L884–890) | `genReciprocalDistCharpoly`, `genReciprocalDistSpectrum`, `genReciprocalDistEigenvalues`, `genReciprocalDistSpectralRadius`, trace identity, irreducibility and Perron–Frobenius eigenvector for $0 \le \alpha < 1$, and generalized reciprocal distance energy `genReciprocalDistEnergy` |
| `WeylEquality.lean` | §3 Lemma 3.1 (L298–312) | Courant–Fischer min-max/max-min characterization, Weyl's eigenvalue inequalities for Hermitian and real symmetric matrices, and So's common-eigenvector equality criterion (`isHermitian_eigenvalues₀_add_eq_iff`, `isHermitian_le_eigenvalues₀_add_eq_iff`) |
| `JoinCharpoly.lean` | §2 opening & Lemma 2.1 (L68–116) | $RD_\alpha(K_n) = A_\alpha(K_n)$, spectra of $K_n$ and connected diameter-$2$ regular graphs, `matrixCoronal`, Matrix Determinant Lemma (`det_add_vecMulVec_eq`), and complete-join characteristic polynomial (`genReciprocalDistCharpoly_join`, `eval_genReciprocalDistCharpoly_join`) |
| `JoinSpectra.lean` | §2 Thm. 2.2 & Cors. 2.3–2.5 (L117–186) | Explicit $RD_\alpha$-spectra and spectral radii of joins of regular graphs (`genReciprocalDistSpectrum_join_of_regular`), $K_a \vee \overline{K}_b$, $K_{a, b}$, and wheel graphs (`wheelJoinGraph` and `SimpleGraph.wheelGraph`) |
| `ClusterSpectra.lean` | §2 Prop. 2.6 & Thm. 2.7 (L188–271) | Module eigenvalue multiplicities (`Connected.card_sub_one_le_count_genReciprocalDistSpectrum_of_isModule_isIndepSet`, `card_sub_one_le_count_genReciprocalDistSpectrum_of_isModule_isClique`), clusters `IsCluster`, clique replacement `clusterCliqueGraph`, and equitable quotient factorizations |
| `ClusterMultipartite.lean` | §2 Remark 1 & Thm. 2.8 (L272–294) | Pendent/quasi-pendent multiplicity $\ge p - q$ of $-1/2$ in $\sigma(RD(G))$ (`Connected.card_pendent_sub_quasiPendent_le_count_genReciprocalDistSpectrum_zero`) and $RD_\alpha$-characteristic polynomial of complete multipartite graphs $K_{p_1, \dots, p_k}$ (`genReciprocalDistCharpoly_completeMultipartiteGraph`) |
| `EigenvalueMonotonicity.lean` | §3 Props. 3.2, 3.3, 3.5 & Cors. 3.4, 3.6 (L314–389) | Subgraph/edge-addition monotonicity of $\lambda_i(RD_\alpha(G))$ for $1/2 \le \alpha \le 1$, strict monotonicity of $\rho(RD_\alpha(G))$ for $0 \le \alpha < 1$, connected bipartite upper bound and equality iff $G \cong K_{a, n-a}$, and monotonicity in $\alpha$ |
| `SpectralRadiusRelations.lean` | §3 Prop. 3.7, eq. (10), Prop. 3.8 (L393–432) | Extremal Rayleigh bounds, Weyl bounds via $RTr_n$ and $RTr_1$, subadditivity $\rho(RQ(G)) \le \rho(RD_\alpha(G)) + \rho(RD_{1-\alpha}(G))$, and sharp two-sided bounds on $[0, 1/2]$ and $[1/2, 1]$ |
| `PosSemidefThresholds.lean` | §3 Prob. 3.9, Prop. 3.10, Thms. 3.11–3.12 (L434–496) | Existence of the positive-semidefiniteness threshold $\alpha_0 \in (0, 1/2]$ (`Connected.exists_posSemidef_threshold`), exact threshold $-\lambda_{\min}(RD(G))/(k - \lambda_{\min}(RD(G)))$ for $k$-reciprocal transmission regular graphs, and closed-form thresholds for $K_{a, n-a}$ and odd/even wheel graphs $W(n)$ |
| `RowSumBounds.lean` | §3 Lemmas 3.13, 3.15 & Thms. 3.14, 3.16 (L497–550) | You–Shu–Zhang sparsity bound for complex irreducible matrices, Minc's row-sum bounds for nonnegative irreducible matrices, and first/second reciprocal transmission bounds on $\rho(RD_\alpha(G))$ |
| `SpectralBounds.lean` | §3 Lemma 3.17, Thm. 3.18, Cor. 3.19 (L552–597) | Zhou–Trinajstić quadratic-mean and root-ratio bounds (with bipartite biregular equality characterization) and Harary-index lower bounds $\rho(RD_\alpha(G)) \ge 2H(G)/n$, $\rho(RD(G)) \ge 2H(G)/n$, and $\rho(RQ(G)) \ge 4H(G)/n$ |
| `VertexConnectivityExtremal.lean` | §4 opening & Thm. 4.1 (L598–677), §5 Thm. 5.1 (L870) | Split clique-union graphs $K_r \vee (K_a \cup K_b)$, boundary characterizations $\kappa(G) = n - 1 \iff G = K_n$ and $\kappa'(G) = n - 1 \iff G = K_n$, and unique maximizer `extremalConnectivityGraph n r` ($K_r \vee (K_1 \cup K_{n - r - 1})$) of $\rho(RD_\alpha(G))$ ($0 \le \alpha < 1$) and $\rho(RQ(G))$ for fixed vertex connectivity $r$ |
| `EdgeConnectivityExtremal.lean` | §4 Lemma 4.2 & Thm. 4.3 (L681–768) | Edge-cut cardinality `edgeCutCard`, West's minimum-degree bound (`minDegree_lt_card_of_edgeCutCard_lt`), and unique maximizer `extremalConnectivityGraph n r` ($K_r \vee (K_1 \cup K_{n - r - 1})$) of $\rho(RD_\alpha(G))$ ($0 \le \alpha < 1$) for fixed edge connectivity $r$ |
| `ColoringIndepExtremal.lean` | §4 Thms. 4.4 & 4.5 (L769–863) | Unique Turán-graph maximizer `SimpleGraph.turanGraph n χ` of $\rho(RD_\alpha(G))$ for fixed chromatic number $\chi$ when $0 \le \alpha \le 7/16$ (`max_spectralRadius_of_chromaticNumber_eq`), and unique join maximizer $\overline{K}_k \vee K_{n-k}$ for fixed independence number $k$ when $0 \le \alpha < 1$ (`max_spectralRadius_of_indepNum_eq`) |

## Formalization Notes

This section records seven statement discrepancies and minor boundary clarifications encountered
while formalizing **Gui-Xian Tian, Mei-Jiao Cheng, and Shu-Yu Cui**, *"The generalized reciprocal
distance matrix of graphs"*, `arXiv:2204.03787v1` (`main.tex`), in Lean 4 under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Each of the seven statement discrepancies
below (Proposition 2.6(ii), Corollary 3.4, Theorem 3.14, Lemma 3.15, Theorem 3.16, Lemma 3.17,
and Theorem 3.18) is accompanied in `Papers/arxiv_2204_03787/` by a concrete counterexample
theorem to the literal statement and by the repaired theorem capturing the intended mathematical
result. None of these discrepancies obstructs any Section 4 or Section 5 extremal theorem.

---

### 1. Proposition 2.6(ii) (`main.tex`, Lines 190, 193–194)

- **Source statement**: Let $G$ be a connected graph and let $C \subseteq V(G)$ ($|C| = c$) be an
  independent set or a clique such that $N_G(u) \setminus C = N_G(v) \setminus C$ for all
  $u, v \in C$ (so $RTr_G(v) = t$ for all $v \in C$). Part (ii) states that if $C$ is a clique,
  then $\alpha(t + \frac{1}{2}c + \frac{1}{2}) - 1$ is an eigenvalue of $RD_\alpha(G)$ with
  multiplicity at least $c - 1$.
- **Discrepancy**: For a clique module $C$ in $G$, any two distinct vertices $u, v \in C$ satisfy
  $d_G(u, v) = 1$, so on the zero-sum subspace $\{x \in \mathbb{R}^V : \mathrm{supp}(x) \subseteq C,\;
  \sum_{u \in C} x_u = 0\}$ the matrix $RD_\alpha(G)$ acts as the scalar
  $\alpha t - (1 - \alpha) = \alpha(t + 1) - 1$. The formula
  $\alpha(t + \frac{1}{2}c + \frac{1}{2}) - 1$ arises in Theorem 2.7(ii) for the clique-substituted
  graph $G(K_c)$, where $t = RTr_G(v)$ denotes the reciprocal transmission in the *pre-substitution*
  independent-cluster graph $G$ (so $RTr_{G(K_c)}(v) = t + \frac{1}{2}(c - 1)$). On $G = K_3$ with
  $C = \{0, 1\}$ ($c = 2$), $t = RTr_{K_3}(v) = 2$, and $\alpha = 1/2$, the literal formula gives
  $3/4 \notin \sigma(RD_{1/2}(K_3)) = \{2, 1/2, 1/2\}$.
- **Counterexample**:
  `Papers.arxiv_2204_03787.not_mem_genReciprocalDistSpectrum_completeGraph_three_errata`
  (`ClusterSpectra.lean`).
- **Repaired statement**: For any graph module $C$ that is a clique in $G$ with $RTr_G(v) = t$ on
  $C$, $\alpha(t + 1) - 1$ is an eigenvalue of $RD_\alpha(G)$ with multiplicity at least $|C| - 1$:
  `Papers.arxiv_2204_03787.card_sub_one_le_count_genReciprocalDistSpectrum_of_isModule_isClique`
  (`ClusterSpectra.lean`).

---

### 2. Corollary 3.4 (`main.tex`, Lines 347–359)

- **Source statement**: For a connected bipartite graph $G$ of order $n$ with bipartition sizes
  $a$ and $n - a$ ($1 \le a \le \lfloor n / 2 \rfloor$), $\rho(RD_\alpha(G))$ is bounded above by
  $\rho(RD_\alpha(K_{a, n-a}))$, "with equality if and only if $G = K_{a, n-a}$" (without
  restricting $\alpha < 1$).
- **Discrepancy**: The inequality holds for all $0 \le \alpha \le 1$, but Proposition 3.3's strict
  edge-addition monotonicity requires $0 \le \alpha < 1$. At $\alpha = 1$,
  $RD_1(G) = RT(G)$ is diagonal and $\rho(RD_1(G)) = \max_{u \in V} RTr_G(u)$. On $P_4$ with parts
  $\{0, 2\}$ and $\{1, 3\}$ ($n = 4$, $a = 2$), an internal vertex has reciprocal transmission
  $1 + 1 + 1/2 = 5/2 = \rho(RD_1(K_{2, 2}))$, yet $P_4 \not\cong K_{2, 2}$.
- **Counterexample**:
  `Papers.arxiv_2204_03787.genReciprocalDistSpectralRadius_one_pathGraph_four_bipartite_errata`
  (`EigenvalueMonotonicity.lean`).
- **Repaired statements**:
  - Upper bound for $0 \le \alpha \le 1$:
    `Papers.arxiv_2204_03787.Connected.genReciprocalDistSpectralRadius_le_of_isBipartiteWith`.
  - Equality characterization for $0 \le \alpha < 1$:
    `Papers.arxiv_2204_03787.Connected.genReciprocalDistSpectralRadius_eq_iff_of_isBipartiteWith`
    (`EigenvalueMonotonicity.lean`).

---

### 3. Theorem 3.14 (`main.tex`, Lines 510–516)

- **Source statement**: For a connected graph $G$ of order $n$, displays the upper bound
  $\rho(RD_\alpha(G)) \le \max_{1 \le i \le n}\{\alpha RTr_G(v_i) + \sqrt{(1 - \alpha)^2 (n - 1)
  \sum_{j \ne i} 1 / d_G(v_i, v_j)^2}\}$ and states that if equality holds, then the bracketed
  expression is constant over all $i \in \{1, \dots, n\}$, without restricting $\alpha < 1$.
- **Discrepancy**: The upper bound holds for all $0 \le \alpha \le 1$, whereas the equality
  implication invokes Lemma 3.13, which requires irreducibility of $RD_\alpha(G)$. At $\alpha = 1$,
  $RD_1(G) = RT(G)$ is diagonal (reducible for $n \ge 2$), and the bracketed expression reduces to
  $RTr_G(v_i)$, so equality $\rho(RD_1(G)) = \max_i RTr_G(v_i)$ holds for every connected graph even
  when vertex reciprocal transmissions are not all equal (for example on $P_3$, where
  $RTr_{P_3} = (3/2, 2, 3/2)$).
- **Counterexample**:
  `Papers.arxiv_2204_03787.genReciprocalDistSpectralRadius_one_pathGraph_three_errata`
  (`RowSumBounds.lean`).
- **Repaired statements**:
  - Upper bound for $0 \le \alpha \le 1$:
    `Papers.arxiv_2204_03787.Connected.genReciprocalDistSpectralRadius_le_max_add_sqrt`.
  - Equality implication for $0 \le \alpha < 1$:
    `Papers.arxiv_2204_03787.Connected.add_sqrt_eq_of_genReciprocalDistSpectralRadius_eq`
    (`RowSumBounds.lean`).

---

### 4. Lemma 3.15 (`main.tex`, Lines 518–522)

- **Source statement**: States Minc's row-sum bounds $\min_i R_i \le \rho(M) \le \max_i R_i$ (with
  equality iff all row sums $R_i = \sum_j m_{ij}$ are equal) for "a complex irreducible matrix
  $M = (m_{ij})_{n \times n}$", omitting entrywise nonnegativity.
- **Discrepancy**: Minc (1988) establishes these bounds for *nonnegative* irreducible matrices. For
  signed or complex irreducible matrices, row sums need not be real and can be strictly negative
  while $\rho(M) \ge 0$; for instance $M = \begin{pmatrix} 0 & -1 \\ -1 & 0 \end{pmatrix}$ is
  irreducible with $\rho(M) = 1 > -1 = \max_i R_i$.
- **Counterexample**:
  `Papers.arxiv_2204_03787.isComplexIrreducible_mincCounterexample_not_le_rowSum`
  (`RowSumBounds.lean`).
- **Repaired statements**: Proved for nonnegative irreducible real matrices (`M.IsIrreducible`) in
  `Papers.arxiv_2204_03787.inf_rowSum_le_realSpectralRadius`,
  `Papers.arxiv_2204_03787.realSpectralRadius_le_sup_rowSum`,
  `Papers.arxiv_2204_03787.realSpectralRadius_eq_inf_rowSum_iff`, and
  `Papers.arxiv_2204_03787.realSpectralRadius_eq_sup_rowSum_iff` (`RowSumBounds.lean`).

---

### 5. Theorem 3.16 (`main.tex`, Lines 524–550)

- **Source statement**: Bounds $\rho(RD_\alpha(G))$ between the minimum and maximum of
  $\alpha RTr_G(u) + (1 - \alpha) RT_u / RTr_G(u)$ and states in the theorem header (Line 530) that
  "if $\frac{1}{2} \le \alpha \le 1$, then equality holds in either of these inequalities if and
  only if $G$ is a reciprocal transmission regular graph" (note that Line 549 of the proof itself
  writes $\frac{1}{2} \le \alpha < 1$).
- **Discrepancy**: At $\alpha = 1$, the conjugated matrix $RT(G)^{-1} RD_1(G) RT(G) = RT(G)$ is
  diagonal rather than irreducible, and the upper bound equals $\max_u RTr_G(u) = \rho(RD_1(G))$
  for every connected graph (for instance on $P_3$, which is not reciprocal transmission regular).
- **Counterexample**:
  `Papers.arxiv_2204_03787.genReciprocalDistSpectralRadius_one_pathGraph_three_secondTransmission_errata`
  (`RowSumBounds.lean`).
- **Repaired statements**:
  - Lower and upper bounds for $0 \le \alpha \le 1$:
    `Papers.arxiv_2204_03787.Connected.inf_add_secondReciprocalTransmission_le_genReciprocalDistSpectralRadius`
    and
    `Papers.arxiv_2204_03787.Connected.genReciprocalDistSpectralRadius_le_sup_add_secondReciprocalTransmission`.
  - Equality characterizations for $\frac{1}{2} \le \alpha < 1$:
    `Papers.arxiv_2204_03787.Connected.genReciprocalDistSpectralRadius_eq_inf_secondReciprocalTransmission_iff`
    and
    `Papers.arxiv_2204_03787.Connected.genReciprocalDistSpectralRadius_eq_sup_secondReciprocalTransmission_iff`
    (`RowSumBounds.lean`).

---

### 6. Lemma 3.17 (`main.tex`, Lines 552–563)

- **Source statement**: Quotes Zhou and Trinajstić's quadratic-mean lower bound and root-ratio
  upper bound on $\rho(M)$ for a nonnegative irreducible symmetric matrix $M$, stating that
  equality holds if and only if all row sums of $M$ are equal or there is a permutation matrix $P$
  such that $P^{\mathrm{T}} M P = \begin{pmatrix} 0 & C \\ C^{\mathrm{T}} & 0 \end{pmatrix}$ "where
  all row sums of $C$ are equal" (omitting that all row sums of $C^{\mathrm{T}}$, i.e., column sums
  of $C$, must also be equal).
- **Discrepancy**: In Zhou and Trinajstić (2008, Theorem 2), bipartite equality requires both $C$
  and $C^{\mathrm{T}}$ to have constant row sums (semiregularity). For the $2 \times 3$ positive
  block $C = \begin{pmatrix} 2 & 1 & 1 \\ 1 & 2 & 1 \end{pmatrix}$ on `Fin 2 × Fin 3`, every row of
  $C$ sums to $4$ (while the column sums are $(3, 3, 2)$), yet
  $\sqrt{\sum_i R_i^2 / 5} = \sqrt{54/5} < \rho(M) = \sqrt{11} < 2\sqrt{3} =
  \max_i \sum_j m_{ij}\sqrt{R_j / R_i}$.
- **Counterexample**:
  `Papers.arxiv_2204_03787.isBipartiteRowRegularBlock_zhouCounterexampleMatrix_strict_bounds`
  (`SpectralBounds.lean`).
- **Repaired statements**: Formulated with the biregular block predicate `IsBipartiteBiregularBlock`
  in `Papers.arxiv_2204_03787.realSpectralRadius_eq_sqrt_sum_rowSum_sq_div_card_iff` and
  `Papers.arxiv_2204_03787.realSpectralRadius_eq_sup_sum_mul_sqrt_rowSum_div_iff`
  (`SpectralBounds.lean`).

---

### 7. Theorem 3.18 (`main.tex`, Lines 565–579)

- **Source statement**: For a connected graph $G$ of order $n$, states both the quadratic-mean
  lower bound $\rho(RD_\alpha(G)) \ge \sqrt{\sum_i RTr_G(v_i)^2 / n}$ and the root-ratio upper bound
  $\rho(RD_\alpha(G)) \le \max_i \{\alpha RTr_G(v_i) + (1 - \alpha) \sum_{j \ne i} \frac{1}{d_G(v_i, v_j)}
  \sqrt{RTr_G(v_j) / RTr_G(v_i)}\}$, and asserts that "equality holds in either of these
  inequalities if and only if $G$ is a reciprocal transmission regular graph", without restricting
  $\alpha < 1$ in the upper-bound equality characterization.
- **Discrepancy**: Lower-bound equality holds iff $G$ is reciprocal transmission regular for all
  $0 \le \alpha \le 1$, and both inequalities hold for all $0 \le \alpha \le 1$. However, at
  $\alpha = 1$ the factor $1 - \alpha$ vanishes and the upper bound reduces to
  $\max_i RTr_G(v_i) = \rho(RD_1(G))$ for every connected graph (including $P_3$, which is not
  reciprocal transmission regular).
- **Counterexample**:
  `Papers.arxiv_2204_03787.genReciprocalDistSpectralRadius_one_pathGraph_three_sqrt_div_errata`
  (`SpectralBounds.lean`).
- **Repaired statements**:
  - Lower bound and lower equality characterization for all $0 \le \alpha \le 1$:
    `Papers.arxiv_2204_03787.Connected.sqrt_sum_reciprocalTransmission_sq_div_card_le` and
    `Papers.arxiv_2204_03787.Connected.genReciprocalDistSpectralRadius_eq_sqrt_sum_sq_div_card_iff`.
  - Upper bound for $0 \le \alpha \le 1$ and upper equality characterization for $0 \le \alpha < 1$:
    `Papers.arxiv_2204_03787.Connected.genReciprocalDistSpectralRadius_le_sup_add_sum_sqrt_div`
    and
    `Papers.arxiv_2204_03787.Connected.genReciprocalDistSpectralRadius_eq_sup_add_sum_sqrt_div_iff`
    (`SpectralBounds.lean`).

---

### Additional Formalization Notes

- **Trivial one-vertex graph in Problem 3.9 and Proposition 3.10 (`PosSemidefThresholds.lean`)**:
  On a single vertex ($n = 1$), $RD_\alpha(K_1) = 0$ is positive semidefinite for every
  $\alpha \in \mathbb{R}$, so $\lambda_{\min}(RD_0(K_1)) = 0$ (not $< 0$), no positive threshold
  $\alpha_0 \in (0, 1/2]$ exists, and the regular threshold formula
  $-\lambda_{\min}(RD(G))/(k - \lambda_{\min}(RD(G)))$ has denominator $0$
  (`posSemidef_genReciprocalDistMatrix_fin_one_errata`). Accordingly, Problem 3.9 and
  Proposition 3.10 carry `[Nontrivial V]` ($n \ge 2$), while the $n \le 1$ case is recorded
  directly in `posSemidef_genReciprocalDistMatrix_of_subsingleton`.
- **Nonzero reciprocal transmission denominators in Theorems 3.16 and 3.18 (`RowSumBounds.lean`,
  `SpectralBounds.lean`)**: The second-reciprocal-transmission bounds and equality characterizations
  in Theorem 3.16 and the root-ratio upper declarations in Theorem 3.18 carry `[Nontrivial V]`
  ($n \ge 2$, matching Theorem 3.18's stated hypothesis in `main.tex`), guaranteeing
  $RTr_G(u) > 0$ in denominators and avoiding `0 / 0` on $K_1$.
- **Factor connectivity in Lemma 2.1 (`JoinCharpoly.lean`)**: In a complete join $G_1 \vee G_2$ of
  nonempty finite graphs, any two nonadjacent vertices in $G_1$ share a common neighbor in $G_2$ and
  therefore have distance $2$ in $G_1 \vee G_2$ regardless of whether $G_1$ or $G_2$ is connected;
  `genReciprocalDistCharpoly_join` and `eval_genReciprocalDistCharpoly_join` are stated at this
  natural generality.
