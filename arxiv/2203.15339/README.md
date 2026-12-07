# Spectra of Weighted Uniform Hypertrees (`arXiv:2203.15339`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Spectra of Weighted Uniform Hypertrees* by Jiang-Chao Wan, Yi Wang, and
Fu-Tao Hu (`arXiv:2203.15339`; *The Electronic Journal of Combinatorics* 29(2), Paper #P2.36,
2022), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Spectra of Weighted Uniform Hypertrees*
- **Author(s)**: Jiang-Chao Wan, Yi Wang, Fu-Tao Hu
- **Copyright**: Copyright © 2022 Jiang-Chao Wan, Yi Wang, Fu-Tao Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.15339 (`arXiv:2203.15339v1`); DOI: https://doi.org/10.37236/10942; *The Electronic Journal of Combinatorics* 29(2), Paper #P2.36 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, remark, lemma, theorem, and corollary in `main.tex`
is formalized inside `namespace Papers.arxiv_2203_15339` (exported via
`Papers/arxiv_2203_15339.lean`) under standard Lean axioms, with zero external megatheorems and
zero unproved conjecture or preprint assumptions. The Perron–Frobenius theorem for weakly
irreducible nonnegative tensors cited in Lemma 2.1 (Friedland–Gaubert–Han 2013; Yang–Yang 2010)
is applied to the symmetric weighted adjacency tensors via
`PaperLib/LinearAlgebra/NonnegativeTensor/PerronFrobenius.lean` under standard Lean axioms. The
divisibility question for characteristic polynomials mentioned in prose in Section 5 (*Concluding
Remarks*) is an open remark not used in any theorem of the paper. Three intermediate lemma
statement discrepancies and their compiling counterexamples and sharp repairs are documented in
[Formalization Notes](#formalization-notes); all headline theorems and corollaries of the paper
hold as stated.

## Module & Source Correspondence Map

| Module | Compiled Source (`main.tex`) | Key Declarations (`Papers.arxiv_2203_15339`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2203_15339/Defs.lean` | Sections 1 and 2.1–2.2, Equations (2.1)–(2.2) | `Weighting`, `IsNonnegWeighting`, `weightedAdjTensor`, `contract_weightedAdjTensor_apply`, `isEigenvector_weightedAdjTensor_iff`, bridges to `Hypergraph.adjTensor` / `lapTensor` / `signlessLapTensor` |
| `Papers/arxiv_2203_15339/MatchingPoly.lean` | Section 1 (weighted, unweighted, Clark–Cooper, and Laplacian matching polynomials) | `weightedMatchingPoly`, `monic_weightedMatchingPoly`, `degree_weightedMatchingPoly`, `unweightedMatchingPoly`, `clarkCooperPoly`, `unweightedMatchingPoly_eq_X_pow_mul_clarkCooperPoly`, `lapMatchingPoly`, `signlessLapMatchingPoly` |
| `Papers/arxiv_2203_15339/PendantDeletion.lean` | Section 2.3, Lemma 2.2 | `IsSubhypertree`, `IsSubhypertree.eq_induce`, `deleteEdgeIsolated`, `IsPendantEdge`, `isEigenvalue_weightedAdjTensor_of_deleteEdgeIsolated` |
| `Papers/arxiv_2203_15339/SubtreeReduction.lean` | Section 2.3, Lemma 2.3 (pendant-edge deletion sequences and counterexample) | `IsPendantDeletionSeq`, `not_lemma_2_3_edgeless_subhypertree_fin_three`, `exists_isPendantDeletionSeq_iff` |
| `Papers/arxiv_2203_15339/SubtreeReduction.lean` | Section 2.3, Theorem 2.4 (subtree support reduction) | `isEigenvalue_weightedAdjTensor_vertex`, `isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree` |
| `Papers/arxiv_2203_15339/AlphaNormalDefs.lean` | Section 3, Definition 3.1 (normality predicates) | `IsWeightedIncidenceMatrix`, `IsSeqNormal`, `IsLambdaNormal`, `walkRatio`, `IsConsistentlyLambdaNormal`, `IsRootConsistentlyLambdaNormal` |
| `Papers/arxiv_2203_15339/AlphaNormalDefs.lean` | Section 3, Remark 3.2 (degree-one incidence value) | `IsSeqNormalWith.apply_eq_one_of_degree_eq_one` |
| `Papers/arxiv_2203_15339/AlphaNormal.lean` | Section 3, Lemma 3.3 | `isConsistentlyLambdaNormal_of_isEigenvector`, `exists_fullSupport_isEigenvector_iff_isRootConsistentlyLambdaNormal`, `not_lemma_3_3_sufficiency_complete_three_fin_four`, `exists_fullSupport_isEigenvector_iff_isConsistentlyLambdaNormal` |
| `Papers/arxiv_2203_15339/MultivariateMatching.lean` | Section 4, Equation (4.1) and deletion recurrences | `edgeRatioFactor`, `matchingMvPoly`, `tildeMuEval`, `tildeMuClearedMvPoly`, `isRoot_weightedMatchingPoly_iff_tildeMuEval_eq_zero`, `tildeMuEval_eq_deleteEdge_sub`, `tildeMuEval_eq_induce_sdiff_singleton_sub_sum` |
| `Papers/arxiv_2203_15339/HypertreeBranches.lean` | Section 4 (rooted hypertree branches and product factorizations) | `branchSubhypergraph`, `isHypertree_branchSubhypergraph`, `tildeMuEval_deleteEdge_eq_prod_branchSubhypergraph`, `tildeMuEval_induce_sdiff_singleton_eq_prod_branchSubhypergraph`, `tildeMuEval_induce_sdiff_edge_eq_prod_branchSubhypergraph` |
| `Papers/arxiv_2203_15339/SupportForest.lean` | Section 1, Remark 1.3 ($k = 2$ sharpness) | `singleEdgeTwoFinTwo_k_eq_two_sharpness` |
| `Papers/arxiv_2203_15339/SupportForest.lean` | Section 2.1, Lemma 2.1 (Perron–Frobenius bridge) | `perron_frobenius_weightedAdjTensor`, `isEigenvalue_spectralRadius_weightedAdjTensor`, `isGreatest_norm_eigenvalues_spectralRadius_weightedAdjTensor` |
| `Papers/arxiv_2203_15339/SupportForest.lean` | Section 3, Theorem 3.4 and Section 4 (zero-weight support forest) | `supportSubhypergraph`, `isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree_isConsistentlyLambdaNormal`, `isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree_isLambdaNormal` |
| `Papers/arxiv_2203_15339/LoosePathSharpness.lean` | Section 4, Lemma 4.1 (sufficiency counterexample) | `loosePathFourFinNine`, `not_lemma_4_1_sufficiency_loose_path_four_fin_nine` |
| `Papers/arxiv_2203_15339/MatchingNormality.lean` | Section 4, Lemma 4.1 (necessity, sharp characterization, and subtree extraction) | `IsSeqNormal.tildeMuEval_eq_zero`, `isSeqNormal_iff_tildeMuEval_eq_zero_and_branchSubhypergraph_ne_zero`, `exists_isSubhypertree_isLambdaNormal_of_isRoot_weightedMatchingPoly` |
| `Papers/arxiv_2203_15339/MainTheorem.lean` | Section 1, Theorem 1.1 (Clark–Cooper unweighted spectrum) | `isEigenvalue_adjTensor_toComplex_iff_exists_induce_isRoot_clarkCooperPoly`, `isEigenvalue_unweighted_iff_exists_isSubhypertree_isRoot_clarkCooperPoly`, `isGreatest_isRoot_unweightedMatchingPoly_spectralRadius`, `twoEdgeThreeFinFive_spectrum_witness` |
| `Papers/arxiv_2203_15339/MainTheorem.lean` | Section 1, Theorem 1.2 (weighted hypertree spectrum and spectral radius) | `weighted_hypertree_spectrum`, `isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree_isRoot_weightedMatchingPoly`, `isGreatest_isRoot_weightedMatchingPoly_spectralRadius` |
| `Papers/arxiv_2203_15339/MainTheorem.lean` | Section 1, Corollary 1.4 (Laplacian and signless Laplacian spectra) | `isEigenvalue_lapTensor_toComplex_iff_exists_isSubhypertree`, `isEigenvalue_signlessLapTensor_toComplex_iff_exists_isSubhypertree`, `isGreatest_isRoot_signlessLapMatchingPoly_signlessLapSpectralRadius` |

## Formalization Notes

Source: Jiang-Chao Wan, Yi Wang, and Fu-Tao Hu, *"Spectra of Weighted Uniform Hypertrees"*,
`arXiv:2203.15339` (`main.tex`; published in *The Electronic Journal
of Combinatorics* 29(2), Paper #P2.36, 2022, DOI: `10.37236/10942`).

All main results of the paper — Theorem 1.1, Theorem 1.2, Corollary 1.4, Theorem 2.4, and
Theorem 3.4 — hold unconditionally as stated. In three intermediate lemmas along the proof chain,
edge cases or cyclic/branch boundary configurations require minor refinements, each documented
below with a compiling counterexample satisfying all standing assumptions of the paper and a sharp
mathematical characterization proved under standard Lean axioms.

---

### 1. Pendant-Edge Deletion Sequences and Edgeless $1$-Vertex Subtrees (Lemma 2.3)

- **Compiled source location**: `main.tex`, Section 2.3, Lemma 2.3 (cited from Clark and Cooper,
  *Electron. J. Combin.* 25(2), 2018, #P2.48).
- **Compiled statement**: Let $T$ be a $k$-tree. If $T'$ is a subtree of $T$, then there exists a
  sequence of edges $(e_1, \dots, e_s)$ such that for each $1 \le i \le s$, $e_i$ is a pendant edge
  of $T_{i-1}$, where $T_0 = T$, $T_i = T_{i-1} \setminus e_i$ (deleting $e_i$ along with resultant
  isolated vertices), and $T_s = T'$.
- **Statement discrepancy**: Under the paper's definitions of walk, connectedness, and Berge
  acyclicity (Section 2.2), an edgeless $1$-vertex hypergraph $T' = (\{v_0\}, \emptyset)$ with
  $v_0 \in V(T)$ is connected and acyclic, hence a subtree of $T$ (and in fact arises as a
  connected component of $T[\mathfrak{s}(\mathbf{x})]$ in the proof of Theorem 2.4 when
  $\mathbf{x}$ is supported on a single vertex). However, by definition a pendant edge $e$ of a
  $k$-uniform hypergraph $H$ contains $(k - 1)$ vertices of degree $1$ and one attachment vertex of
  degree $\ge 2$, so $H \setminus e$ always retains at least one hyperedge incident to that
  attachment vertex (`Papers.arxiv_2203_15339.IsPendantEdge.edgeSet_deleteEdgeIsolated_nonempty`).
  Consequently, when $E(T) \neq \emptyset$, no sequence of pendant-edge deletions can reach an
  edgeless $1$-vertex subtree $T'$.
- **Counterexample in Lean**:
  `Papers.arxiv_2203_15339.not_lemma_2_3_edgeless_subhypertree_fin_three`
  (`Papers/arxiv_2203_15339/SubtreeReduction.lean`), on the single-edge $3$-tree
  `singleEdgeThreeFinThree` on `Fin 3` and its $1$-vertex subtree `trivialOn {0}`.
- **Sharp repair and downstream impact**:
  `Papers.arxiv_2203_15339.exists_isPendantDeletionSeq_iff` proves that for any finite
  $k$-uniform hypertree $T$ ($k \ge 2$) and any subhypertree $T'$ of $T$, $T'$ is obtained from $T$
  by a pendant-edge deletion sequence if and only if $E(T') \neq \emptyset$ or $T' = T$. Theorem 2.4
  holds unconditionally
  (`Papers.arxiv_2203_15339.isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree`), because
  when $E(T') = \emptyset$ we have $T' = (\{v_0\}, \emptyset)$ and $\lambda = \mathbf{w}(v_0)$,
  which is directly an eigenvalue of $\mathcal{A}(T, \mathbf{w})$ for $k \ge 3$ by
  `Papers.arxiv_2203_15339.isEigenvalue_weightedAdjTensor_vertex`.

---

### 2. Cyclic Root Monodromy in the Weighted $\alpha$-Normal Characterization (Lemma 3.3)

- **Compiled source location**: `main.tex`, Section 3, Lemma 3.3.
- **Compiled statement**: Let $\Gamma = (H, \mathbf{w})$ be a connected weighted $k$-graph of order
  $n$ (with the Section 3 standing convention $\mathbf{w}(e) \neq 0$ for all $e \in E(H)$). If
  $\lambda \neq \mathbf{w}(v)$ for all $v \in V(H)$, then $\mathcal{A}(\Gamma)$ admits an
  eigenpair $(\lambda, \mathbf{x})$ with $\mathfrak{s}(\mathbf{x}) = V(H)$ if and only if $\Gamma$
  is consistently $\lambda$-normal (Definition 3.1). (Note also the minor quantifier phrasing in
  Lemma 3.3, *"let $\mathbf{x} \in \mathbb{C}^n$ ... $(\lambda, \mathbf{x})$ is an eigenpair ...
  if and only if $\Gamma$ is consistently $\lambda$-normal"*, where the proof existentially
  quantifies over $\mathbf{x}$.)
- **Statement discrepancy**: Necessity holds for all uniform hypergraphs
  (`Papers.arxiv_2203_15339.isConsistentlyLambdaNormal_of_isEigenvector`). In the sufficiency
  argument, $\mathbf{y}_u$ is defined by taking a $k$-th root of the path ratio
  product from a base vertex $v_0$ to $u$. While Condition (C3) guarantees that the $k$-th power
  $\mathbf{y}_u^k$ is path-independent, on hypergraphs with Berge cycles individual $k$-th roots
  along spanning paths only satisfy Equation (3.1) up to $k$-th roots of unity on non-tree
  hyperedges, so the product $\mathbf{y}^e = \prod_{u \in e} \mathbf{y}_u$ in Equation (3.2) can
  acquire a nontrivial root-of-unity factor.
- **Counterexample in Lean**:
  `Papers.arxiv_2203_15339.not_lemma_3_3_sufficiency_complete_three_fin_four`
  (`Papers/arxiv_2203_15339/AlphaNormal.lean`), on the complete $3$-uniform hypergraph
  `completeThreeFinFour` ($K_4^{(3)}$ on `Fin 4`) with vertex weights $0$, hyperedge $\{1, 2, 3\}$
  weighted by $\omega = (-1 + i\sqrt{3})/2$, the other three hyperedges weighted by $1$, and
  $\lambda = 3$: $B(v, e) = 1/3$ for $v \in e$ satisfies Conditions (C1), (C2) (since
  $\omega^3 = 1$), and (C3), yet $\mathcal{A}(\Gamma)$ has no full-support eigenvector for
  $\lambda = 3$.
- **Sharp repair and downstream impact**:
  On general uniform hypergraphs, full-support eigenvectors are characterized by root-consistent
  $\lambda$-normality
  (`Papers.arxiv_2203_15339.exists_fullSupport_isEigenvector_iff_isRootConsistentlyLambdaNormal`).
  On $k$-uniform hypertrees over an algebraically closed field, Berge acyclicity eliminates cycle
  monodromy and unique parent-edge recursion chooses coherent $k$-th roots across all hyperedges, so
  Lemma 3.3 holds unconditionally on hypertrees
  (`Papers.arxiv_2203_15339.exists_fullSupport_isEigenvector_iff_isConsistentlyLambdaNormal`,
  `Papers.arxiv_2203_15339.exists_fullSupport_isEigenvector_iff_isLambdaNormal`), and Theorem 3.4
  holds unconditionally
  (`Papers.arxiv_2203_15339.isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree_isConsistentlyLambdaNormal`).

---

### 3. Vanishing Branch Denominators in Multivariate Matching Normality (Lemma 4.1)

- **Compiled source location**: `main.tex`, Section 4, Lemma 4.1.
- **Compiled statement**: Let $\Gamma = (T, \mathbf{w})$ be a weighted $k$-tree, and let
  $\{\lambda_e\}_{e \in E(T)}$ be a family of complex numbers satisfying
  $\lambda_e \neq \mathbf{w}(v)$ for all $v \in e$. Then $\Gamma$ is $\{\lambda_e\}$-normal if and
  only if $\{\lambda_e\}_{e \in E(T)}$ is a root of $\tilde{\mu}(\Gamma)$.
- **Statement discrepancy**: Necessity holds unconditionally for every finite hypertree
  (`Papers.arxiv_2203_15339.IsSeqNormal.tildeMuEval_eq_zero`,
  `Papers.arxiv_2203_15339.IsSeqNormal.eval_tildeMuClearedMvPoly_eq_zero`). For sufficiency
  (*"conversing the above steps"*), reversing Equations (4.2)–(4.4)
  sets $B(u, f) = 1 - \sum_{g \in P(u)} \prod_{v \in g} \frac{\mathbf{w}(g)}{\lambda_g - \mathbf{w}(v)}$
  and divides by $B(u, f)$ in Equation (4.2). When a proper rooted
  branch of $T$ already vanishes under $\tilde{\mu}$, this expression equals $0$, violating the
  weighted incidence matrix requirement $B(u, f) \neq 0$ for $u \in f$.
- **Counterexample in Lean**:
  `Papers.arxiv_2203_15339.not_lemma_4_1_sufficiency_loose_path_four_fin_nine`
  (`Papers/arxiv_2203_15339/LoosePathSharpness.lean`), on the unweighted $4$-edge $3$-uniform loose
  path `loosePathFourFinNine` ($P_4^{(3)}$ on `Fin 9`, edges $\{0,1,2\}, \{2,3,4\}, \{4,5,6\},
  \{6,7,8\}$) with $\mathbf{w}(v) = 0$, $\mathbf{w}(e) = 1 > 0$, and constant $\lambda_e = 1 \neq 0$:
  $\tilde{\mu}(P_4^{(3)}, \{1\}) = 1 - 4 + 3 = 0$, yet any $\{\lambda_e\}$-normal incidence matrix
  must have $B(0, e_0) = B(1, e_0) = 1$, hence $B(2, e_0) = 1$ by (C2) and $B(2, e_1) = 0$ by (C1),
  contradicting $2 \in e_1$.
- **Sharp repair and downstream impact**:
  `Papers.arxiv_2203_15339.isSeqNormal_iff_tildeMuEval_eq_zero_and_branchSubhypergraph_ne_zero`
  and `Papers.arxiv_2203_15339.isLambdaNormal_iff_tildeMuEval_eq_zero_and_branchSubhypergraph_ne_zero`
  (`Papers/arxiv_2203_15339/MatchingNormality.lean`) establish that $\Gamma = (T, \mathbf{w})$ is
  $\{\lambda_e\}$-normal if and only if $\tilde{\mu}(T, \mathbf{w}, \{\lambda_e\}) = 0$ and
  $\tilde{\mu}(T_e(v), \mathbf{w}, \{\lambda_f\}) \neq 0$ for every $e \in E(T)$ and $v \in e$,
  where $T_e(v)$ is the rooted branch `branchSubhypergraph T e v` of $T \setminus e$ at $v$.
  Furthermore, descending to a size-minimal vanishing branch extracts a $\{\lambda_e\}$-normal
  (and for univariate roots, $\lambda$-normal) subhypertree $T'$ of $T$ without extra hypotheses
  (`Papers.arxiv_2203_15339.exists_isSubhypertree_isSeqNormal_of_tildeMuEval_eq_zero`,
  `Papers.arxiv_2203_15339.exists_isSubhypertree_isLambdaNormal_of_isRoot_weightedMatchingPoly`),
  so Theorem 1.2, Theorem 1.1, and Corollary 1.4 hold unconditionally in `MainTheorem.lean`.
