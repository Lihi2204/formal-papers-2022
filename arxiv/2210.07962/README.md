# `arXiv:2210.07962v1` — Spectral Bayesian Network Theory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization (`sorry`-free, under standard Lean axioms; including
compiling counterexample disproofs and sharp repairs for the three source issues noted in
`## Formalization Notes` below: Lemma B.3.1, Section 2.2 / Appendix B.4 eigenvalue multiplicity,
and Theorem 3(b)) of:

> Luke Duttweiler, Sally W. Thurston, and Anthony Almudevar, *Spectral Bayesian Network Theory*,
> `arXiv:2210.07962v1` (`main.tex`).

## Source & Attribution

- **Title**: *Spectral Bayesian Network Theory*
- **Author(s)**: Luke Duttweiler, Sally W. Thurston, Anthony Almudevar
- **Copyright**: Copyright © 2022 Luke Duttweiler, Sally W. Thurston, Anthony Almudevar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.07962 (`arXiv:2210.07962v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture

### Reusable Hypergraph Spectral Theory (`PaperLib`)
- `PaperLib/Combinatorics/IncidenceWeightedHypergraph/Laplacian.lean`
  (`PaperLib.Combinatorics.IncidenceWeightedHypergraph.Laplacian`):
  incidence-simple hypergraphs `IncidenceHypergraph V E`, real incidence-weighted hypergraphs
  `IncidenceWeightedHypergraph V E`, vertex degree `deg`, hyperedge size `edgeSize`, maximum degree
  `maxDeg` ($\Delta$), maximum hyperedge size `maxEdgeSize` ($\nabla$), vertex magnitude `mag`,
  hyperedge effect `eff`, pairwise hyperedge adjacency weights `adjWeight` ($\zeta_e$), hypergraph
  matrices $M(G)$, $M^{-1/2}(G)$, $H(G)$, $A(G)$, $C(G)$, $K(G) = M(G) - A(G) = H(G) H(G)^\top$, and
  $L(G) = M^{-1/2}(G) K(G) M^{-1/2}(G) = I - C(G)$, Rayleigh–Ritz min-max characterizations
  (`Matrix.IsHermitian.isGreatest_rayleighQuotient`, `Matrix.IsHermitian.isLeast_rayleighQuotient`),
  normalized Laplacian Rayleigh quotient (`IncidenceWeightedHypergraph.rayleighQuotient_normLaplacian_of_pos`),
  and the Mulas–Duttweiler spectral upper bound
  `IncidenceWeightedHypergraph.eigenvalues₀_zero_normLaplacian_le_maxEdgeSize`
  ($\lambda_1(L(G)) \le \nabla$).

### Paper Formalization (`Papers/arxiv_2210_07962.lean`, `namespace Papers.arxiv_2210_07962`)
1. `Papers/arxiv_2210_07962/HypergraphRecall.lean`:
   1-to-1 paper-namespace recalls of Definitions 1–6 (`Papers.arxiv_2210_07962.Hypergraph`,
   `hypergraphAdjGraph`, `Papers.arxiv_2210_07962.WeightedHypergraph`, `hypergraphDeg`,
   `hypergraphEdgeSize`, `hypergraphMaxDeg`, `hypergraphMaxEdgeSize`, `hypergraphMag`,
   `hypergraphEff`, `hypergraphAdjWeight`, `hypergraphMagMatrix`, `hypergraphInvSqrtMagMatrix`,
   `hypergraphIncMatrix`, `hypergraphAdjMatrix`, `hypergraphNormAdjMatrix`,
   `hypergraphKirchhoffLaplacian`, `hypergraphNormLaplacian`,
   `hypergraphKirchhoffLaplacian_eq_incMatrix_mul_transpose`,
   `hypergraphNormLaplacian_eq_one_sub_normAdjMatrix`) and Appendix A.1 **Lemmas A.1.1–A.1.3**
   (`Papers.arxiv_2210_07962.lemma_A_1_1_max`, `Papers.arxiv_2210_07962.lemma_A_1_1_min`,
   `Papers.arxiv_2210_07962.lemma_A_1_2`, `Papers.arxiv_2210_07962.lemma_A_1_3`).
2. `Papers/arxiv_2210_07962/MoralGraph.lean`:
   Pearl's Markov boundary `Papers.arxiv_2210_07962.markovBoundary` and minimal $d$-separation
   blanket properties (`Papers.arxiv_2210_07962.isDSeparated_singleton_markovBoundary`,
   `Papers.arxiv_2210_07962.markovBoundary_subset_of_isDSeparated`), real-weighted DAGs
   `Papers.arxiv_2210_07962.WeightedDAG` with nilpotent adjacency matrix
   `WeightedDAG.isNilpotent_adjMatrix` and nonsingular $(I - A)^{-1}$ identities, max-indegree /
   closed-parent-family / bipartite characterizations of moral forests
   (`Papers.arxiv_2210_07962.moralGraph_isAcyclic_iff_forall_inDegree_le_one`,
   `Papers.arxiv_2210_07962.moralGraph_isAcyclic_iff_isBipartite`,
   `Papers.arxiv_2210_07962.moralGraph_isTree_iff_isBipartite_of_connected`), and the compiling
   `Fin 3` disproof of **Lemma B.3.1** on disconnected DAGs
   (`Papers.arxiv_2210_07962.disconnectedMoralCounterexample`,
   `Papers.arxiv_2210_07962.not_forall_moralGraph_isTree_iff_isBipartite`).
3. `Papers/arxiv_2210_07962/StructuralHypergraph.lean`:
   measure-theoretic linear structural equation models
   `Papers.arxiv_2210_07962.LinearBayesianNetwork` ($X = A^\top X + \epsilon$) with topological
   local Markov error independence (`LinearBayesianNetwork.indepFun_err_obs_lt`) and
   product-Gaussian realizations (`WeightedDAG.gaussianLinearBN`), covariance and normalized
   precision matrices `LinearBayesianNetwork.covMatrix` ($\Sigma$, bridged to `TauCeti.covMatrix`)
   and `LinearBayesianNetwork.normInvCovMatrix` ($\Omega$), structural hypergraphs
   `LinearBayesianNetwork.structuralHypergraph` ($G_{ST}$), **Theorem 1**
   (`Papers.arxiv_2210_07962.LinearBayesianNetwork.inv_covMatrix_eq_kirchhoffLaplacian`,
   `Papers.arxiv_2210_07962.LinearBayesianNetwork.normInvCovMatrix_eq_normLaplacian`),
   **Lemma A.2.1**
   (`Papers.arxiv_2210_07962.LinearBayesianNetwork.moralGraph_isAcyclic_iff_maxEdgeSize_le_two`),
   **Theorem 2**
   (`Papers.arxiv_2210_07962.LinearBayesianNetwork.eigenvalues₀_zero_normInvCovMatrix_le_two_of_isAcyclic`,
   `Papers.arxiv_2210_07962.LinearBayesianNetwork.eigenvalues₀_zero_normInvCovMatrix_le_two_of_isTree`,
   `Papers.arxiv_2210_07962.LinearBayesianNetwork.eigenvalues₀_zero_normInvCovMatrix_le_two_of_le_isTree`),
   the collider converse-failure witness
   (`Papers.arxiv_2210_07962.WeightedDAG.weightedColliderFinThree_gaussianLinearBN_converse_counterexample`),
   **Assumption 1** (`Papers.arxiv_2210_07962.LinearBayesianNetwork.IsEdgeFaithful`), and
   **Lemmas B.2.1–B.2.2**
   (`Papers.arxiv_2210_07962.LinearBayesianNetwork.moralGraph_adjMatrix_eq_one_iff_exists_weight_mul_ne_zero`,
   `Papers.arxiv_2210_07962.LinearBayesianNetwork.IsEdgeFaithful.normAdjMatrix_eq_zero_iff_moralGraph_adjMatrix_eq_zero`).
4. `Papers/arxiv_2210_07962/SpectralSymmetry.lean`:
   multiplicity-preserving ordered spectrum symmetry
   `Papers.arxiv_2210_07962.IsSpectrumSymmetricAbout` and set-level symmetry
   `Papers.arxiv_2210_07962.IsSetEigenvalueSymmetricAbout`, bipartite signed diagonal similarity
   (`Papers.arxiv_2210_07962.isSpectrumSymmetricAbout_zero_of_isBipartite_support`), odd spectral
   moment vanishing (`Papers.arxiv_2210_07962.IsSpectrumSymmetricAbout.trace_pow_eq_zero_of_odd`),
   the `Fin 7` multiplicity-sharpness counterexample
   (`Papers.arxiv_2210_07962.exists_fin_seven_isSetEigenvalueSymmetricAbout_zero_trace_cube_ne_zero`),
   König odd-walk-free bipartiteness
   (`Papers.arxiv_2210_07962.isBipartite_of_forall_odd_adjMatrix_pow_diag_eq_zero`), four-vertex
   triangle product vanishing
   (`Papers.arxiv_2210_07962.mul_mul_mul_eq_zero_of_cube_diag_eq_zero_of_card_le_four`), and the
   `Fin 6` Paley conference counterexample algebra (built on `Matrix.paleyConferenceSign` from
   `PaperLib.Combinatorics.BlockDesign.ConferenceMatrix`:
   `Papers.arxiv_2210_07962.paleyConferenceSix`, `Papers.arxiv_2210_07962.paleyDagWeightSix`,
   `Papers.arxiv_2210_07962.paleyErrVarSix`,
   `Papers.arxiv_2210_07962.one_sub_paleyDagWeightSix_mul_diagonal_inv_mul_transpose`).
5. `Papers/arxiv_2210_07962/Genericity.lean`:
   parametric structural hypergraphs (`Papers.arxiv_2210_07962.arcWeightHypergraph`) and
   `MvPolynomial` zero-locus proofs of almost-sure faithfulness under independent atomless arc
   weights (`Papers.arxiv_2210_07962.ae_forall_arcWeight_ne_zero`,
   `Papers.arxiv_2210_07962.ae_assumption_one_arcWeightHypergraph`,
   `Papers.arxiv_2210_07962.ae_trace_normAdjMatrix_pow_ne_zero_of_not_moralGraph_isAcyclic`,
   `Papers.arxiv_2210_07962.ae_assumption_two_arcWeightHypergraph`).
6. `Papers/arxiv_2210_07962/EigenvalueSymmetry.lean`:
   **Assumption 2** (`Papers.arxiv_2210_07962.LinearBayesianNetwork.SatisfiesOddTraceZeroDiag`) and
   triangle non-cancellation (`Papers.arxiv_2210_07962.LinearBayesianNetwork.IsTriangleFaithful`),
   **Lemma 1** on random linear Bayesian network families
   (`Papers.arxiv_2210_07962.ae_isEdgeFaithful_and_satisfiesOddTraceZeroDiag`,
   `Papers.arxiv_2210_07962.ae_isEdgeFaithful_and_satisfiesOddTraceZeroDiag_of_hasPDF`, and
   Gaussian specializations), **Theorem 3(a)**
   (`Papers.arxiv_2210_07962.LinearBayesianNetwork.isSpectrumSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isAcyclic`,
   `Papers.arxiv_2210_07962.LinearBayesianNetwork.isSpectrumSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isTree`),
   compiling disproofs of literal **Theorem 3(b)**
   (`Papers.arxiv_2210_07962.WeightedDAG.disconnectedForestCounterexampleBN` on `Fin 3` and
   `Papers.arxiv_2210_07962.WeightedDAG.paleyCounterexampleBN` on `Fin 6`), all three sharp
   repaired **Theorem 3(b)** characterizations ($\lvert V \rvert \le 4$, `IsTriangleFaithful`, and
   almost-sure random arc weights), and joint intended-domain non-vacuity witnesses
   (`Papers.arxiv_2210_07962.WeightedDAG.weightedPathFinThree_joint_main_theorems_witness`,
   `Papers.arxiv_2210_07962.colliderDigraphFinThree_randomGaussianArcWeights_witness`).

## Formalization Notes

Every sound definition, lemma, and theorem in `main.tex` (`arXiv:2210.07962v1`)
—including Theorem 1, Theorem 2, Lemma 1, Theorem 3(a), and Appendix Lemmas A.1.1–A.2.1 and B.2.1–B.2.2—is
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
During formalization, three gaps were uncovered in Appendix B.3 (Lemma B.3.1), Section 2.2
vs. Appendix B.4 (eigenvalue-symmetry multiplicity), and Section 4.2 / Appendix B.4 (Theorem 3(b));
for each we provide both a compiling standard-Lean-axioms disproof under the stated hypotheses
and the sharp repaired theorem(s) (no downstream results from `main.tex` are omitted):

### 1. Appendix B.3, Lemma B.3.1 (, `main.tex:751–765`, `arXiv:2210.07962v1`) — Disconnected Moral Forests vs. Trees

- **Source location**: `main.tex:751–753` (*"Let $G = (V, E)$ be a DAG
  with moral graph $G_M$. Then, $G_M$ is a tree if and only if $G_M$ is bipartite."*) and proof step
  at `main.tex:759` (*"Since $G_M$ is not a tree, there exists an undirected cycle within $G_M$."*),
  contrasted with Section 2.3's definition of *tree* vs. *sub-tree* (`main.tex:214`) and Lemma A.2.1
  (, `main.tex:627`: *"tree (or sub-tree)"*).
- **Explanation**: By `main.tex:214` and `SimpleGraph.IsTree`, a tree must be both acyclic and
  connected, whereas a disconnected acyclic graph is a forest (*sub-tree*, `SimpleGraph.IsAcyclic`).
  On the $3$-vertex DAG on `Fin 3` with single arc $0 \to 1$ and isolated vertex $2$, the moral
  graph $G_M$ has a single undirected edge $\{0, 1\}$ and isolated vertex $2$, so $G_M$ is acyclic
  and bipartite ($2$-colorable) yet disconnected and therefore not a tree.
- **Compiling Lean disproof (`Papers/arxiv_2210_07962/MoralGraph.lean`)**:
  `Papers.arxiv_2210_07962.disconnectedMoralCounterexample` (with
  `isAcyclic_disconnectedMoralCounterexample`, `nonempty_arcSet_disconnectedMoralCounterexample`,
  `isBipartite_moralGraph_disconnectedMoralCounterexample`,
  `isAcyclic_moralGraph_disconnectedMoralCounterexample`,
  `not_connected_moralGraph_disconnectedMoralCounterexample`,
  `not_isTree_moralGraph_disconnectedMoralCounterexample`) and the quantified disproof
  `Papers.arxiv_2210_07962.not_forall_moralGraph_isTree_iff_isBipartite`.
- **Sharp repaired theorems (`Papers/arxiv_2210_07962/MoralGraph.lean`)**:
  `Papers.arxiv_2210_07962.moralGraph_isAcyclic_iff_isBipartite` (unconditional moral-forest
  equivalence) and `Papers.arxiv_2210_07962.moralGraph_isTree_iff_isBipartite_of_connected`
  (connected moral-tree equivalence under `D.moralGraph.Connected`).

### 2. Section 2.2 (`main.tex:193`) vs. Appendix B.4 (`main.tex:805–814`, `arXiv:2210.07962v1`) — Multiplicity in Additive Eigenvalue Symmetry

- **Source location**: `main.tex:193` (*"we say that the eigenvalues
  of a symmetric matrix $B$ are symmetric about a number $a \in \mathbb{R}$ if, when $\lambda$ is an
  eigenvalue of $B$, then so is $2a - \lambda$"*) vs. Appendix B.4 (`main.tex:805–814`, deducing
  $\lambda_1^s + \dots + \lambda_{p_V}^s = 0$ for all odd $s \ge 1$).
- **Explanation**: `main.tex:193` states set-level reflection symmetry without multiplicity
  (`Papers.arxiv_2210_07962.IsSetEigenvalueSymmetricAbout`), whereas `main.tex:809–814` sum odd
  powers counted with algebraic multiplicity. On `Fin 7`, the real symmetric diagonal matrix
  $B = \mathrm{diag}(2, -2, -2, 1, 1, 1, -1)$ has eigenvalue set $\{-2, -1, 1, 2\}$ (symmetric about
  $0$ as a set) and $\mathrm{tr}(B) = 0$, yet $\mathrm{tr}(B^3) = -6 \neq 0$. Vanishing of odd
  spectral moments requires multiplicity-preserving ordered-spectrum reflection symmetry
  `Papers.arxiv_2210_07962.IsSpectrumSymmetricAbout a` ($\lambda_k + \lambda_{p_V + 1 - k} = 2a$).
- **Compiling Lean disproof (`Papers/arxiv_2210_07962/SpectralSymmetry.lean`)**:
  `Papers.arxiv_2210_07962.exists_fin_seven_isSetEigenvalueSymmetricAbout_zero_trace_cube_ne_zero`.
- **Sharp repaired formulation (`Papers/arxiv_2210_07962/SpectralSymmetry.lean` & `EigenvalueSymmetry.lean`)**:
  `Papers.arxiv_2210_07962.IsSpectrumSymmetricAbout.isSetEigenvalueSymmetricAbout`,
  `Papers.arxiv_2210_07962.IsSpectrumSymmetricAbout.trace_pow_eq_zero_of_odd`, and Theorem 3(a)
  proved in the stronger multiplicity-preserving form
  (`Papers.arxiv_2210_07962.LinearBayesianNetwork.isSpectrumSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isAcyclic`,
  `Papers.arxiv_2210_07962.LinearBayesianNetwork.isSpectrumSymmetricAbout_one_normInvCovMatrix_of_moralGraph_isTree`)
  with set-level corollaries derived alongside.

### 3. Section 4.2 & Appendix B.4, Theorem 3(b) (, `main.tex:471`, `805–826`, `arXiv:2210.07962v1`) — Disconnected Forests and Signed Odd-Walk Cancellation

- **Source location**: `main.tex:471` (*"Under Assumptions 1 and 2,
  if the eigenvalues of $\Omega$ are additively symmetric about $1$, then $G_M$ is a tree."*) and
  Appendix B.4 (`main.tex:825`, inferring $\mathrm{diag}(A_M^s) = 0$ from $\mathrm{diag}(C(G_{ST})^s)
  = 0$ and Lemma B.2.2).
- **Explanation**: Even with multiplicity-preserving eigenvalue symmetry (`IsSpectrumSymmetricAbout 1`),
  Theorem 3(b) has two independent obstructions:
  - **Disconnected moral forests (`|V| = 3`)**: Applying Lemma B.3.1 at `main.tex:825` overlooks
    disconnected moral forests such as the unit-variance Gaussian network on `Fin 3` with single arc
    $0 \to 1$ of weight $1$ and isolated vertex $2$, which satisfies Assumptions 1 and 2 and
    multiplicity-preserving symmetry about $1$, yet has disconnected moral graph.
  - **Signed odd-walk cancellation on connected moral graphs (`|V| = 6`)**: Unlike the nonnegative
    adjacency matrix $A_M$, $C(G_{ST})$ carries signed off-diagonal entries, so closed odd walks of
    length $s \ge 3$ can cancel in sum even when every edge weight is nonzero. Taking $S \in
    \{0, \pm 1\}^{6 \times 6}$ to be the symmetric $6 \times 6$ Paley conference matrix
    (`Papers.arxiv_2210_07962.paleyConferenceSix`, $S^2 = 5 I_6$), the positive definite matrix
    $\Omega = I_6 - \frac{1}{3} S$ admits an exact rational upper-triangular Cholesky factorization
    $(I_6 - B)\,\mathrm{diag}(\sigma_1^{-2}, \dots, \sigma_6^{-2})\,(I_6 - B)^\top$ on the complete
    transitive tournament $i < j$ on `Fin 6` with arc weights `paleyDagWeightSix` and error
    variances `paleyErrVarSix` $= (9/4, 2, 15/8, 6/5, 9/8, 1)$. The resulting Gaussian linear
    Bayesian network satisfies Assumption 1 (`IsEdgeFaithful`), Assumption 2
    (`SatisfiesOddTraceZeroDiag`, since $C(G_{ST})^{2m+1} = \frac{5^m}{3^{2m+1}} S$ has zero
    diagonal), and multiplicity-preserving eigenvalue symmetry about $1$, while its moral graph
    $G_M = K_6$ is connected and neither bipartite, acyclic, nor a tree.
- **Compiling Lean disproofs (`Papers/arxiv_2210_07962/EigenvalueSymmetry.lean`)**:
  - Disconnected `Fin 3` forest: `Papers.arxiv_2210_07962.WeightedDAG.disconnectedForestFinThree`,
    `Papers.arxiv_2210_07962.WeightedDAG.disconnectedForestCounterexampleBN`,
    `Papers.arxiv_2210_07962.WeightedDAG.disconnectedForestCounterexampleBN_properties`, and
    `Papers.arxiv_2210_07962.LinearBayesianNetwork.not_forall_moralGraph_isTree_of_isSpectrumSymmetricAbout_one`.
  - Connected `Fin 6` Paley conference Gaussian BN:
    `Papers.arxiv_2210_07962.WeightedDAG.paleyCompleteFinSix`,
    `Papers.arxiv_2210_07962.WeightedDAG.paleyCounterexampleBN`,
    `Papers.arxiv_2210_07962.WeightedDAG.paleyCounterexampleBN_properties`,
    `Papers.arxiv_2210_07962.LinearBayesianNetwork.not_forall_moralGraph_isAcyclic_of_isSpectrumSymmetricAbout_one`,
    and
    `Papers.arxiv_2210_07962.LinearBayesianNetwork.not_forall_connected_moralGraph_isTree_of_isSpectrumSymmetricAbout_one`.
- **Sharp repaired theorems (`Papers/arxiv_2210_07962/EigenvalueSymmetry.lean`)**:
  - **Small networks ($\lvert V \rvert \le 4$, no extra faithfulness assumptions)**:
    `Papers.arxiv_2210_07962.LinearBayesianNetwork.moralGraph_isAcyclic_of_isSpectrumSymmetricAbout_one_of_card_le_four`,
    `Papers.arxiv_2210_07962.LinearBayesianNetwork.moralGraph_isAcyclic_iff_isSpectrumSymmetricAbout_one_of_card_le_four`,
    and connected
    `Papers.arxiv_2210_07962.LinearBayesianNetwork.moralGraph_isTree_iff_isSpectrumSymmetricAbout_one_of_connected_of_card_le_four`.
  - **General finite `V` under triangle non-cancellation (`IsTriangleFaithful`)**:
    `Papers.arxiv_2210_07962.LinearBayesianNetwork.moralGraph_isAcyclic_of_isSpectrumSymmetricAbout_one`,
    `Papers.arxiv_2210_07962.LinearBayesianNetwork.moralGraph_isAcyclic_iff_isSpectrumSymmetricAbout_one`,
    and connected
    `Papers.arxiv_2210_07962.LinearBayesianNetwork.moralGraph_isTree_iff_isSpectrumSymmetricAbout_one_of_connected`.
  - **Almost-sure generic biconditional for arbitrary finite `V` (Lemma 1 setting, zero extra
    assumptions)**:
    `Papers.arxiv_2210_07962.ae_moralGraph_isAcyclic_iff_isSpectrumSymmetricAbout_one` and
    `Papers.arxiv_2210_07962.ae_moralGraph_isTree_iff_isSpectrumSymmetricAbout_one_of_connected`.
