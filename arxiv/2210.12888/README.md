# Formalization of *Turán Problems for Mixed Graphs* (`arXiv:2210.12888v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All theorem, proposition, lemma, corollary, and observation statements in
`arxiv_submission.tex` (`arXiv:2210.12888v4`) hold without adding extra hypotheses when
$\theta(F) \in [1, \infty]$ is modeled in extended nonnegative reals `ℝ≥0∞` (matching the paper's
convention $\theta(F) = \infty$). Below we record two formalization notes: a clarifying note on
the inductive step of Proposition 3.5, and a proof-construction error in Theorem 1.10 together
with a compiling Lean counterexample and repaired proof.

---

### 1. Nonempty Undirected Part $C$ When $|B| > 0$ in the Inductive Step of Proposition 3.5 ($r \ge 3$)

- **Source location**: `arxiv_submission.tex` (`arXiv:2210.12888v4`),
  Section 3.2, proof of Proposition 3.5.
- **Mathematical explanation**: In the proof of Proposition 3.5 for $n$-vertex
  $\overrightarrow{K_{r+1}}$-free mixed graphs maximizing
  $e_{\mathrm{u}}(G) + \frac{\binom{n}{2}}{t(n, r)} e_{\mathrm{d}}(G)$ and satisfying Zykov
  neighborhood equivalence on non-adjacent vertices with maximum independent set $A$, the vertex
  set is partitioned as $V(G) = A \sqcup B \sqcup C$ where $B$ (resp. $C$) is joined to $A$ by
  directed (resp. undirected) edges. In the base case $r = 2$, $B$ and $C$ cannot both be nonempty
  (since any $a \in A, b \in B, c \in C$ forms a $\overrightarrow{K_3}$), **whereas for $r \ge 3$
  both $B$ and $C$ can be nonempty**. Taking $n = r = 3$ ($\overrightarrow{K_4}$-free) and
  $G = \overrightarrow{K_3}$ on `Fin 3` (`0 → 1` directed, `{0, 2}` and `{1, 2}` undirected), $G$
  is $\overrightarrow{K_4}$-free by cardinality, maximizes the weighted objective over `Fin 3`,
  satisfies Zykov neighborhood equivalence vacuously (every distinct pair is adjacent), and has
  maximum independent set $A = \{0\}$ with both $B = \{1\} \ne \emptyset$ and
  $C = \{2\} \ne \emptyset$.
- **Compiling Lean example**:
  `Papers.arxiv_2210_12888.singleArcClique_three_nonempty_dir_and_undir_parts` in
  `Papers/arxiv_2210_12888/ESSExamples.lean`.
- **Proof structure**: As in `arxiv_submission.tex` (`arXiv:2210.12888v4`), Proposition 3.5 holds
  unconditionally for all $n \ge r \ge 2$ without assuming $C = \emptyset$. When $|B| > 0$, Zykov
  neighborhood equivalence implies $K_{r+1} \not\subseteq \widetilde{G}$ (extending any
  $(r + 1)$-clique in $\widetilde{G}$ to meet both $A$ and $B$ would produce a
  $\overrightarrow{K_{r+1}}$), so Turán's theorem applies directly
  (`Papers.arxiv_2210_12888.weightedEdgeCount_le_choose_two_of_free_singleArcClique` and
  `Papers.arxiv_2210_12888.weightedDensity_le_one_of_free_singleArcClique` in
  `Papers/arxiv_2210_12888/ESSAnalogue.lean`).

---

### 2. First-Row vs. Last-Row Deletion for Odd Algebraic Degrees in Theorem 1.10

- **Source location**: `arxiv_submission.tex` (`arXiv:2210.12888v4`),
  Section 5.3, proof of Theorem 1.10:
  > `For odd algebraic degrees, let $B_k'$ be the principal submatrix obtained by deleting the first row/column from the matrices in $B_k$; define $\mathcal{F}_k'$ for $B_k'$ in the same fashion as $\mathcal{F}_k$ is defined for $B_k$. By repeating essentially the same argument as above, we find that $\theta(\mathcal{F}_k')$ has algebraic degree $2k-1$ for all $k \ge 1$...`
- **Mathematical explanation**: In the recursive definition of $B_{k+1}$, the two newly prepended
  rows/columns occupy indices $1$ and $2$ (the top-left $2 \times 2$ block, with row $1$ being the
  directed apex having arcs $2$ to all subsequent parts and row $2$ having only undirected $1$s to
  the $B_k$ block), while $B_k$ sits in the bottom-right block. Consequently, deleting the
  **first** row and column of $B_1$ removes the only directed vertex and leaves
  $B = \left(\begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}, \begin{bmatrix} 0 & 0 \\ 0 & 0 \end{bmatrix}\right)$,
  which has $D = \mathbf{0}$ (violating the $D \ne \mathbf{0}$ hypothesis of Lemma 5.2),
  matrix threshold $\theta(B) = \infty$, and forbidden-family threshold $\theta(\mathcal{F}_B) = \infty$
  rather than algebraic degree $2(1) - 1 = 1$. Deleting the **last** row and column of $B_k$
  instead removes the base `([0], [0])` vertex while preserving the recursive top-left extension
  structure, giving $B'_1 = \left(\begin{bmatrix} 0 & 0 \\ 0 & 0 \end{bmatrix}, \begin{bmatrix} 0 & 2 \\ 0 & 0 \end{bmatrix}\right)$
  with $g_\rho(B'_1) = \rho / 2$ ($\theta = 2$, degree $1$) and iterating the exact recurrence of
  Corollary 5.5 to produce Eisenstein polynomials of every odd degree $2k - 1$.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2210_12888.evenMatrix_one_deleteFirst_counterexample` in
  `Papers/arxiv_2210_12888/AlgebraicDegree.lean`.
- **Amended construction / theorem**: Deleting the **last** row and column of $B_{m+1}$ via
  `Fin.castSuccEmb` yields `Papers.arxiv_2210_12888.oddMatrix m`
  (`Papers.arxiv_2210_12888.oddMatrix_eq_evenMatrix_restrict_castSucc`), whose finite forbidden
  family achieves exact algebraic degree $2m + 1$ over $\mathbb{Q}$
  (`Papers.arxiv_2210_12888.familyTuranDensityCoeff_oddMatrix`), proving Theorem 1.10
  unconditionally for every positive integer $k \ge 1$
  (`Papers.arxiv_2210_12888.exists_finite_family_turanDensityCoeff_algDegree` in
  `Papers/arxiv_2210_12888/AlgebraicDegree.lean`).

## Source & Attribution

- **Title**: *Turán problems for mixed graphs*
- **Author(s)**: Nitya Mani, Edward Yu
- **Copyright**: Copyright © 2024 Nitya Mani, Edward Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12888v4 (`arXiv:2210.12888v4`, `arxiv_submission.tex`); DOI: https://doi.org/10.1016/j.jctb.2024.02.004; *Journal of Combinatorial Theory, Series B*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of Nitya Mani and Edward Yu,
*Turán Problems for Mixed Graphs* (`arXiv:2210.12888v4`), including all compiled definitions,
theorems, propositions, lemmas, corollaries, observations, claims, concrete graph/matrix examples
(Figures 10–21), and the Section 1 single-graph algebraic-degree open question.

## Module Layout

### Shared Mixed-Graph Foundations (`PaperLib/Combinatorics/MixedGraph/`)

| Module | Contents |
|:--- |:--- |
| `PaperLib/Combinatorics/MixedGraph/Defs.lean` | Canonical `Combinatorics.MixedGraph V` carrier (`undir : SimpleGraph V`, `dir : Digraph V`), `empty`, `ofSimpleGraph`, `ofDigraph`, `reverse`, `underlying`, `Adj`, `chromaticNumber`, `induce`, `IsHead`/`IsTail`, finite degrees & handshaking identities |
| `PaperLib/Combinatorics/MixedGraph/Morphisms.lean` | Weak homomorphisms (`IsWeakHom`, `WeakHom`), subgraph copies (`Copy`), containment (`IsContained`, `⊑ₘ`), freeness (`Free`), isomorphism (`Iso`, `≃ₘ`), equivalence with vertex/edge deletion and orientation forgetting |
| `PaperLib/Combinatorics/MixedGraph/Blowup.lean` | Balanced blowups (`blowup`), quadratic edge scaling, `dirCompleteBipartite` ($K_{\overrightarrow{a,b}}$), `singleArcClique` ($\overrightarrow{K_r}$), monochromatic-head proper $2$-coloring criterion |

### Paper Modules (`Papers/arxiv_2210_12888/`)

All paper-specific declarations reside in `namespace Papers.arxiv_2210_12888` and are exported via
`Papers/arxiv_2210_12888.lean`:

| Module | Source Coverage |
|:--- |:--- |
| `Defs.lean` | Section 1 (Definition 1.2), Section 4.1, Appendices A.1–A.2: `undirDensity`, `dirDensity`, `weightedEdgeCount`, `weightedDensity`, `weightedDegree`, `weightedDegreeOn` |
| `TuranDensityCoeff.lean` | Observation 2.1, Section 4.1 (Equation (4.1)), Section 5.3: `turanDensityCoeff`, `turanDensityCoeffReal`, `familyTuranDensityCoeff`, `familyTuranDensityCoeffReal`, maximum achievement & `limsup` equivalence |
| `Supersaturation.lean` | Section 2.1: Lemma 2.3 (supersaturation) and Lemma 2.5 (blowup invariance) |
| `BipartiteUndirected.lean` | Section 2.2: Proposition 2.6 (bipartite dichotomy) and Observation 2.7 (undirected mixed graphs) |
| `Collapsibility.lean` | Section 3.1: `IsUncollapsible`, `IsCollapsible`, `headTailCollapse` (Definition 3.1), `mxnGraph` (Definition 3.2), Proposition 3.3, Corollary 3.4 |
| `ESSAnalogue.lean` | Sections 3.2–3.3 & Theorem 1.6: Claim 3.6 & Proposition 3.5 (Zykov symmetrization), Corollary 3.7 & Lemma 3.8 (single-arc exact formula), Lemma 3.10 (collapsing bounds) |
| `ESSExamples.lean` | Example 3.9, Example 3.11 (tightness of $1 + 1/\chi(F)$), and Proposition 3.5 $r = 3$ nonempty-$C$ example |
| `MixedAdjMatrix.lean` | Section 4.1 & Appendix A.1: `MixedAdjMatrix` (Definition 4.2), `matrixGraph` (Definition 4.3), `density` (Definition 4.6) & Lipschitz continuity (Observation 4.12), `IsCondensed` (Definition 4.8) |
| `MatrixConvergence.lean` | Appendix A.1: Proposition A.1, `maxMatrixGraph` & Proposition A.3, Lemma A.4 (Zykov), Lemma 4.10 & Claims A.5–A.7 (convergence to `optVec`), Corollary A.8, Proposition A.10 (Lagrangians) |
| `Augmentation.lean` | Appendix A.2: `IsAugmentation` & Proposition A.12 (density increase), Lemma A.13 (Augmentation Lemma, with Claims A.14–A.16), sequential containment TFAE |
| `Zarankiewicz.lean` | Appendix A.3: Zarankiewicz minimum degree (`maxMinWeightedDegree`), `IsAsymptoticallyExtremal`, Claim A.28 (vertex peeling) |
| `ExtremalMatrix.lean` | Appendix A.3: Proposition A.19, Proposition A.20, `augFamily` & Proposition A.22 (finiteness), Proposition A.23, `extremalMatrix` & Corollary A.25, Lemma A.27 (Extremal Lemma) |
| `Variational.lean` | Sections 4.1–4.2 & Proposition A.29: `familyCandidateMatrices`, `candidateMatrices` (Definition 4.9), Proposition A.29, Theorem 4.11, `simplexRatio`, `matrixTheta`, Theorem 4.13 (variational characterization) |
| `IrrationalExample.lean` | Section 5.1 & Figures 16–21: `exIrrationalF`, `exIrrationalG2`–`exIrrationalG7`, size-$\le 3$ permutation classification, optimization table minima, and Proposition 5.1 proving $\theta(F) = 1 + 1/\sqrt{2}$ is irrational |
| `Algebraicity.lean` | Section 5.2, Theorem 1.9, Example 4.4, and Section 1 open question `SingleGraphAlgDegreeQuestion` with unconditional $k = 1$ and $k = 2$ cases |
| `AlgebraicDegreePoly.lean` | Section 5.3 polynomial recurrences (`polyRecPair`, `evenPolyDiff`, `oddPolyDiff`) and Eisenstein irreducibility over $\mathbb{Z}$ and $\mathbb{Q}$ |
| `QuadraticStep.lean` | Section 5.3 two-variable quadratic step maximization (`quadStep`, `quadStepOptU`, `quadStepOptV`, `quadStepMax`) and rational recurrence evaluation bridge |
| `AlgebraicDegree.lean` | Section 5.3: Lemma 5.2, `algDegreeStep`, maximizing-vector Proposition 5.4, Corollary 5.5, `evenMatrix` & `oddMatrix`, odd-degree first-row-deletion counterexample, and Theorem 1.10 achieving every algebraic degree $k \ge 1$ |
