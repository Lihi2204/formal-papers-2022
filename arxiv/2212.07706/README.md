# Switching Checkerboards (`arXiv:2212.07706`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of David Ellison, Bertrand Jouve, and Lewi Stone,
*Switching checkerboards in (0,1)-matrices* (`arXiv:2212.07706`, published in *Linear Algebra and
its Applications*, 2024, DOI `10.1016/j.laa.2023.10.008`), verified strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or megatheorems.

## Formalization Notes

The notes below record discrepancies between the informal prose of David Ellison, Bertrand Jouve, and
Lewi Stone, *Switching checkerboards in (0,1)-matrices* (`arXiv:2212.07706`, compiled source
`Chb_Arxiv.tex`, DOI `10.1016/j.laa.2023.10.008`), and the
mechanically verified statements in `Papers/arxiv_2212_07706/`.

### 1. Converse of Corollary 4 (Section 3.1, `Chb_Arxiv.tex` lines 644–646)

- **Source statement**: After proving that $M_2$ and $Z_2$ are non-decreasing along arcs of
  $G(\mathcal{D})$ (Proposition 5, lines 634–640) and noting that $M_2$ and $Z_2$ are constant
  precisely along arcs corresponding to checkerboards $(i, j, k, l)$ with $d_i = d_j$ or
  $d_k = d_l$ (line 642), Corollary 4 states:
  > *"The sources and sinks of $G(\mathcal{D})$ are, respectively, the local minima and maxima of
  > $M_2$ and $Z_2$."*
- **Issue**: Under the standing sorting convention (`Antitone D`, line 615), every source of
  $G(\mathcal{D})$ is indeed a local minimum of $M_2$ and $Z_2$ and every sink is a local maximum
  (proved unconditionally in `secondZagrebIndex_le_of_isSource_orientedDegSeqDigraph`,
  `zagrebIndexZ2_le_of_isSource_orientedDegSeqDigraph`,
  `secondZagrebIndex_le_of_isSink_orientedDegSeqDigraph`, and
  `zagrebIndexZ2_le_of_isSink_orientedDegSeqDigraph`). However, the converse fails whenever an
  equal-degree positive switch exists, because $M_2$ and $Z_2$ remain constant across that arc.
- **Counterexample (`Papers.arxiv_2212_07706.cor4_converse_false`)**: On `Fin 4` with
  non-increasing degree sequence $\mathcal{D} = (1, 1, 1, 1)$, the matching
  $G = \{\{0, 2\}, \{1, 3\}\} \in \mathcal{M}(\mathcal{D})$ has $M_2(G) = 2$ and $Z_2(G) = 1$,
  which is simultaneously a global (hence local) minimum and global (hence local) maximum of both
  $M_2$ and $Z_2$ over $\mathcal{M}(\mathcal{D})$. Yet $G$ is neither a source nor a sink of
  $G(\mathcal{D})$: it receives a positive switch from $\{\{0, 3\}, \{1, 2\}\}$ and admits an
  outgoing positive switch to $\{\{0, 1\}, \{2, 3\}\}$.
- **Amended converses**:
  - Strict local extrema are always sources/sinks
    (`isSource_of_strict_local_min_secondZagrebIndex`,
    `isSink_of_strict_local_max_secondZagrebIndex`,
    `isSource_of_strict_local_min_zagrebIndexZ2`,
    `isSink_of_strict_local_max_zagrebIndexZ2`).
  - Exact biconditional characterizations hold once equal-degree switches are ruled out
    (`isSource_orientedDegSeqDigraph_iff_local_min_secondZagrebIndex`,
    `isSink_orientedDegSeqDigraph_iff_local_max_secondZagrebIndex`,
    `isSource_orientedDegSeqDigraph_iff_local_min_zagrebIndexZ2`,
    `isSink_orientedDegSeqDigraph_iff_local_max_zagrebIndexZ2`).

### 2. Quantification of Marginals $(R, C)$ in Conjecture 1 (Section 2.2, `Chb_Arxiv.tex` lines 591–599)

- **Source statement**: After noting *"it seems that if for some $i$, $\mathcal{P}_i(\mathbf{M})$
  is not simply connected, it should be possible to create an instance where
  $\mathbf{A} \not\to \mathbf{A}'$, like in Example 3"* (`Chb_Arxiv.tex:591`), Conjecture 1 states:
  > *"Let $R \in \mathbb{N}^p$, $C \in \mathbb{N}^q$ and let $\mathbf{M} \in
  > \mathcal{M}_{p,q}(\{-1,0,1\})$. We have $\mathbf{A} \to \mathbf{A}'$ for all
  > $\mathbf{A}, \mathbf{A}' \in \mathcal{M}(R, C)$ such that $\mathbf{A}' - \mathbf{A} =
  > \mathbf{M}$ if and only if $\mathbf{M}$ satisfies (i) and (ii)."*
- **Issue**: Conditions (i) and (ii) depend solely on $\mathbf{M}$ (not on $R$ or $C$). If
  $(R, C)$ were fixed outside the biconditional (even assuming realizability
  $\exists \mathbf{A}, \mathbf{A}' \in \mathcal{M}(R, C),\; \mathbf{A}' - \mathbf{A} =
  \mathbf{M}$), the conjecture would fail because a restricted marginal class $\mathcal{M}(R, C)$
  can prevent any negative counterexample from occurring while $\mathbf{M}$ fails Condition (ii).
- **Counterexample (`Papers.arxiv_2212_07706.not_orientedReachabilityConjecture_fixed_marginals`)**:
  Take $p = q = 4$, $R = C = (1, 1, 1, 1)$, and
  $\mathbf{M} = \mathbf{A}_{\text{ex2}}' - \mathbf{A}_{\text{ex2}} \in \{-1, 0, 1\}^{4 \times 4}$.
  In $\mathcal{M}(R, C)$ (the $4 \times 4$ permutation matrices), the unique pair satisfying
  $\mathbf{A}' - \mathbf{A} = \mathbf{M}$ is $B, B'$ (`!![0,0,0,1; 0,1,0,0; 0,0,1,0; 1,0,0,0]`
  and `!![1,0,0,0; 0,0,1,0; 0,1,0,0; 0,0,0,1]`), and $B \to^* B'$ in four positive switches. Yet
  the unique unitary decomposition $T_0 = \bigl(\begin{smallmatrix} 1 & 1 & 1 \\ 1 & 0 & 1 \\ 1 & 1
  & 1 \end{smallmatrix}\bigr)$ of $\mathbf{M}$ has level-$1$ set equal to a translate of the hollow
  $3 \times 3$ ring (`hollowRing3x3`), which is connected and not simply connected. (Example 3 adds
  stationary $1$s to obtain $R = (1,3,3,1), C = (3,1,1,3)$ realizing the same $\mathbf{M}$ with
  non-reachability.)
- **Formalization**: `OrientedReachabilityConjecture` in `SufficientReachability.lean` quantifies
  $\mathbf{M} \in \mathrm{zeroRowColSumSubmodule}\;p\;q\;\mathbb{Z}$ with entries in
  $\{-1, 0, 1\}$ on the outside and quantifies $(R, C, \mathbf{A}, \mathbf{A}')$ universally
  inside the left-hand side of the biconditional, matching the intended statement.

### 3. Minor Indexing & Standing-Convention Notes (No Formal Contradictions)

For transparency, three minor notational/convention points from `Chb_Arxiv.tex` are handled
explicitly without constituting mathematical discrepancies:

- **Vertical reflection formula (`Chb_Arxiv.tex` line 230)**: The text writes
  $b_{ij} = 1 - a_{n-i,j}$ (informal $1$-indexed shorthand for reversing row order, whereas exact
  $1$-indexed row reversal is $n + 1 - i$, as confirmed by the four $6 \times 6$ matrices in
  Example 1, lines 234–268). In `Defs.lean`, `verticalReflection` uses exact `Fin.rev` (`0`-indexed
  `p - 1 - i`), matching all four matrices of Example 1 verbatim (`example_zebra_and_antiZebra`).
- **Standing non-increasing degree order (`Chb_Arxiv.tex` line 615)**: Section 3.1 fixes the
  standing convention that vertices are ordered by non-increasing degree (`Antitone D`).
  `exists_not_antitone_no_sink_maximizes_adjSpectralRadius` confirms sharpness on `Fin 5` with
  $\mathcal{D} = (1, 2, 1, 2, 2)$, where Theorem 4 fails without `Antitone D`.
- **Non-full / non-empty rows and columns in Claim 1 (`Chb_Arxiv.tex` lines 273–289)**: Claim 1
  explicitly excludes full (resp. empty) rows and columns; the necessity of this hypothesis for
  the converse is confirmed by `exists_not_hasZebraForbidden_and_not_isZebra`.

## Source & Attribution

- **Title**: *Switching checkerboards in (0,1)-matrices*
- **Author(s)**: David Ellison, Bertrand Jouve, Lewi Stone
- **Copyright**: Copyright © 2022 David Ellison, Bertrand Jouve, Lewi Stone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.07706 (`arXiv:2212.07706v1`); DOI: https://doi.org/10.1016/j.laa.2023.10.008; *Linear Algebra and its Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source**: `Chb_Arxiv.tex` (`arXiv:2212.07706v1`,
  compiled TeX Sections 1, 2.1, 2.2, 3.1, and Appendix A.1–A.2; Section 3.2 consists of empirical
  Erdős–Rényi and Small-World Monte Carlo simulations and figures rather than mathematical theorems).
- **Open conjecture**: Conjecture 1 of Section 2.2 is formalized as an explicit `Prop` predicate
  `Papers.arxiv_2212_07706.OrientedReachabilityConjecture` (not assumed as an axiom).
- **Formalization notes**: See `## Formalization Notes` for the disproved converse of Corollary 4
  (`cor4_converse_false` on `Fin 4` with $\mathcal{D} = (1, 1, 1, 1)$) together with sharp repaired
  converses, the fixed-marginal refutation of the literal reading of Conjecture 1
  (`not_orientedReachabilityConjecture_fixed_marginals`), and notes on standing sorting conventions
  (`Antitone D`) and `Fin.rev` vertical reflection.

## Module Overview

### Paper Modules (`namespace Papers.arxiv_2212_07706`)

- [`Papers/arxiv_2212_07706.lean`](Papers/arxiv_2212_07706/): top-level export module importing all
  six paper modules.
- [`Defs.lean`](Papers/arxiv_2212_07706/Defs.lean): binary matrix class $\mathcal{M}(R, C)$, checkerboards, Ryser's
  theorem (Theorem 1), oriented switching digraph $G(R, C)$, weighted index $I(\mathbf{A})$,
  acyclicity & connectedness (Proposition 1), nested/anti-nested matrices (Proposition 2,
  Corollary 1), and zebra / split-zebra / anti-zebra definitions.
- [`Zebra.lean`](Papers/arxiv_2212_07706/Zebra.lean): concrete $6 \times 6$ zebra and anti-zebra benchmark matrices
  (Example 1), forbidden $2 \times 2$ sub-matrix characterizations (Claim 1), length-$3$ sub-vector
  exclusions (Claim 2), unique-sink theorem for split zebras and split anti-zebras (Theorem 2,
  Appendix A.1), universal reachability & unique-source corollaries (Corollaries 2–3), and concrete
  `6 × 6` joint non-vacuity and sharpness witnesses.
- [`OrientedReachability.lean`](Papers/arxiv_2212_07706/OrientedReachability.lean): nonnegative integer unitary switching
  decompositions (Proposition 3 and Remark 1), benchmark $3 \times 3$ and $4 \times 4$ examples
  (Examples 2–4, including the non-reachable counterexample and $X$-pentomino level set with
  minimum length $4$), boundary recurrence (Lemma 1), level-set polyominoes, and no-diagonal-touching
  (Lemma 2 and Remark 2).
- [`SufficientReachability.lean`](Papers/arxiv_2212_07706/SufficientReachability.lean): Figure 7 contour motif definitions
  (`IsContourMotif1`, `IsContourMotif2`, `IsContourMotif3`, `IsContourMotif`) and existence lemma
  (Appendix A.2, Lemma 5), sufficient oriented reachability condition in $G(R, C)$
  (Theorem 3, Appendix A.2), joint intended-domain non-vacuity witness
  (`ex1_simplyConnected_lipschitz_witness`), open conjecture (`OrientedReachabilityConjecture`,
  Conjecture 1), and fixed-marginal counterexample
  (`not_orientedReachabilityConjecture_fixed_marginals`).
- [`DegreeDigraph.lean`](Papers/arxiv_2212_07706/DegreeDigraph.lean): degree-realization class $\mathcal{M}(\mathcal{D})$,
  symmetric switching digraph $G(\mathcal{D})$, Zagreb indices $Z_1, Z_2$ and degree assortativity
  $r$, connectedness and acyclicity of $G(\mathcal{D})$ (Proposition 4), exact $M_2$ switching
  variation (Lemma 3), monotonicity along arcs of $G(\mathcal{D})$ (Proposition 5), Corollary 4
  forward extremality, converse disproof (`cor4_converse_false`), and sharp repaired converses.
- [`SpectralRadius.lean`](Papers/arxiv_2212_07706/SpectralRadius.lean): quadratic-form and spectral-radius lower bound
  along positive switch sequences (Lemma 4), Perron eigenvector monotonicity at a spectral-radius
  maximizer (Proposition 6), global spectral-radius maximality at a sink of $G(\mathcal{D})$
  (Theorem 4), sharpness without `Antitone D`, and concrete `Fin 5` intended-domain witnesses.

### Supporting Reusable `PaperLib/` Leaves

- `PaperLib.Combinatorics.GaleRyser.Switching`: switching matrices, unitary telescoping, 2D
  prefix-sum basis of `zeroRowColSumSubmodule`, checkerboard switches, and Ryser's 1957 theorem.
- `PaperLib.Combinatorics.SimpleGraph.TwoSwitch`: simple-graph 2-switches, symmetric switching
  matrix quadratic-form identity, and Berge's 1970 degree-sequence 2-switch connectedness theorem.
- `PaperLib.Combinatorics.Grid.PolyominoEuler` and
  `PaperLib.Combinatorics.Grid.SimplyConnectedPolyomino`: lattice polyominoes, simple
  connectivity, no-diagonal-pinch lemma, horizontal stack tree theorem, three-side-exposed attached
  subrectangles (`IsExposedRect*`), and leaf-rectangle cropping preserving simple connectivity.

## Source Correspondence Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Sec. 1, Thm. 1 (`Chb_Arxiv.tex:162`) | `ryser_switching` (`Defs.lean`) | Exact match: `A, A' ∈ binaryMatrixSet R C`. | Exact match: `ReflTransGen AdjCheckerboardSwitch A A'`. | `binaryMatrixSet`, `Matrix.AdjCheckerboardSwitch` (`PaperLib.Combinatorics.GaleRyser.Switching`). | Proved from Ryser's theorem under standard Lean axioms; zero extra hypotheses. | `FAITHFUL` |
| Sec. 2.1, Prop. 1 (`Chb_Arxiv.tex:189`) | `isAcyclic_orientedMatrixDigraph`, `connected_orientedMatrixDigraph`, `connected_and_isAcyclic_orientedMatrixDigraph` (`Defs.lean`) | Exact match: `R : Fin p → ℕ`, `C : Fin q → ℕ` (nonempty class for `Connected`). | Exact match: `orientedMatrixDigraph R C` is acyclic (`I(A)` strict increase) and its underlying graph is connected. | `orientedMatrixDigraph`, `weightedIndexSum`, `Digraph.IsAcyclic`. | Follows paper's `weightedIndexSum` proof verbatim; zero extra hypotheses. | `FAITHFUL` |
| Sec. 2.1, Prop. 2 (`Chb_Arxiv.tex:208`) | `isNested_iff_not_hasCheckerboard` (`Defs.lean`) | Exact match: `Antitone R`, `Antitone C`, `A ∈ binaryMatrixSet R C`. | Exact match: `IsNested A ↔ ¬ HasCheckerboard A`. | `IsNested`, `HasCheckerboard`, `binaryMatrixSet`. | Direct proof matching both directions of the paper. | `FAITHFUL` |
| Sec. 2.1, Cor. 1 (`Chb_Arxiv.tex:218`) | `existsUnique_mem_binaryMatrixSet_iff`, `ncard_binaryMatrixSet_eq_one_iff` (`Defs.lean`) | Exact match: `R : Fin p → ℕ`, `C : Fin q → ℕ`. | Exact match: `binaryMatrixSet R C` is a singleton iff it contains a matrix whose monotone-sorted submatrix is nested. | `binaryMatrixSet`, `Matrix.monotoneSubmatrix`, `IsNested`. | Permutation invariance of `HasCheckerboard` + Prop. 2 + Thm. 1. | `FAITHFUL` |
| Sec. 2.1, Ex. 1 (`Chb_Arxiv.tex:234`) | `exampleZebraA`, `exampleAntiZebraB`, `exampleSplitZebraA'`, `exampleSplitAntiZebraB'`, `example_zebra_and_antiZebra` (`Zebra.lean`) | Concrete `6 × 6` matrices matching source entries verbatim. | Verified zebra/non-split, horizontally split zebra, anti-zebra/non-split, and horizontally split anti-zebra properties. | `IsZebra`, `IsSplitZebra`, `IsHorizSplitZebra`, `IsAntiZebra`, `binaryComplement`, `verticalReflection`. | Exact `Fin.rev` row reflection confirms all four source matrices. | `FAITHFUL` |
| Sec. 2.1, Claim 1 (`Chb_Arxiv.tex:273`) | `isZebra_iff_not_hasZebraForbidden`, `isAntiZebra_iff_not_hasAntiZebraForbidden` (`Zebra.lean`) | Exact match: `A.IsZeroOneValued`, `HasNoFullRowCol A` (resp. `HasNoEmptyRowCol A`). | Exact match: biconditional forbidden `2 × 2` sub-matrix characterizations; sharpness witness `exists_not_hasZebraForbidden_and_not_isZebra`. | `IsZebra`, `IsAntiZebra`, `HasZebraForbiddenH/V`, `HasAntiZebraForbiddenH/V`, `HasNoFullRowCol`, `HasNoEmptyRowCol`. | Both directions proved (including converse left as exercise in paper); joint witness verified. | `FAITHFUL` |
| Sec. 2.1, Claim 2 (`Chb_Arxiv.tex:297`) | `IsHorizSplitZebra.not_hasSubVectors`, `at_most_one_subpattern_of_split` (`Zebra.lean`) | Exact match: split zebra, split anti-zebra, or binary complement thereof. | Exact match: at most one of the four length-3 patterns occurs; horizontally split zebras omit `(1,0,1)`, `(0,1,0)`, and column `(0,1,0)`. | `IsSplitZebra`, `IsSplitAntiZebra`, `HasSubRow101`, `HasSubRow010`, `HasSubCol101`, `HasSubCol010`. | Verified on `6 × 6` split and non-split witnesses. | `FAITHFUL` |
| Sec. 2.1 & App. A.1, Thm. 2 (`Chb_Arxiv.tex:331, 728`) | `eq_of_not_hasNegCheckerboard_of_isSplitZebra_or_isSplitAntiZebra`, `existsUnique_isSink_orientedMatrixDigraph_of_isSplitZebra_or_isSplitAntiZebra` (`Zebra.lean`) | Exact match: `B ∈ binaryMatrixSet R C` is a split zebra or split anti-zebra. | Exact match: `B` is the unique sink of `orientedMatrixDigraph R C`. | `IsSplitZebra`, `IsSplitAntiZebra`, `orientedMatrixDigraph`, `Digraph.IsSink`. | Full alternating-cycle left-turn elimination and spiral reduction proof; joint `6 × 6` non-vacuity witnesses verified. | `FAITHFUL` |
| Sec. 2.1, Cors. 2–3 (`Chb_Arxiv.tex:339, 343`) | `reflTransGen_orientedMatrixDigraph_of_isSplit`, `existsUnique_isSource_orientedMatrixDigraph_of_binaryComplement_isSplit` (`Zebra.lean`) | Exact match: split zebra / split anti-zebra (Cor. 2) or complement thereof (Cor. 3) in `binaryMatrixSet R C`. | Exact match: universal positive-switch reachability to `B` (Cor. 2); unique source and reachability from complement (Cor. 3). | `binaryComplement`, `orientedMatrixDigraph`, `Digraph.IsSource`. | Verified on concrete `6 × 6` witnesses. | `FAITHFUL` |
| Sec. 2.2, Prop. 3 & Rem. 1 (`Chb_Arxiv.tex:358, 371`) | `existsUnique_hasNonnegUnitaryDecomp_of_reflTransGen_orientedMatrixDigraph`, `hasNonnegUnitaryDecomp_posSwitch_iff` (`OrientedReachability.lean`) | Exact match: `A, A' ∈ binaryMatrixSet R C` with directed path `A →* A'`. | Exact match: unique `T : Fin (p - 1) → Fin (q - 1) → ℕ` with `HasNonnegUnitaryDecomp (A' - A) T`, plus exact rectangular decrement under switches. | `HasNonnegUnitaryDecomp`, `Matrix.unitarySwitchingMatrix`, `Matrix.prefixSum2D`. | Uniqueness proved via `prefixSum2D` inversion on unitary switching basis. | `FAITHFUL` |
| Sec. 2.2, Exs. 2–4 (`Chb_Arxiv.tex:384, 427, 500`) | `ex1_two_paths_and_unique_decomp`, `ex2_hasNonnegUnitaryDecomp_not_reachable`, `ex3_reachability_and_min_four_switches` (`OrientedReachability.lean`) | Concrete `3 × 3` and `4 × 4` matrices matching source entries verbatim. | Verified two distinct paths + unique `T` (Ex. 2); non-reachability despite Condition (i) (Ex. 3); `X`-pentomino level set + 4-switch path + lower bound `≥ 4` (Ex. 4). | `ex1MatrixA/A'`, `ex2MatrixA/A'`, `ex3MatrixA/A'`, `levelCells`, `Combinatorics.Grid.xPentomino`. | Exact entry-by-entry match with source matrices and level-set polyominoes. | `FAITHFUL` |
| Sec. 2.2, Lem. 1 (`Chb_Arxiv.tex:455`) | `entry_eq_extCoeff_diff` (`OrientedReachability.lean`) | Exact match: `HasNonnegUnitaryDecomp M T`. | Exact match: `M i j = extCoeff T i j + extCoeff T (i-1) (j-1) - extCoeff T i (j-1) - extCoeff T (i-1) j`. | `HasNonnegUnitaryDecomp`, `Matrix.extCoeff`. | Proved directly from zero-padded boundary recurrence. | `FAITHFUL` |
| Sec. 2.2, Lem. 2 & Rem. 2 (`Chb_Arxiv.tex:566, 574`) | `mem_or_mem_levelCells_of_diag_add_one`, `mem_or_mem_levelCells_of_diag_sub_one`, `not_corner_touching_connectedComponents_levelCells` (`OrientedReachability.lean`) | Exact match: `A, A'` binary, `HasNonnegUnitaryDecomp (A' - A) T`, `1 ≤ ℓ`. | Exact match: diagonally adjacent cells in `levelCells T ℓ` share an orthogonal neighbor in `levelCells T ℓ`, so distinct components cannot corner-touch. | `levelCells`, `polyominoGraph`, `Matrix.IsZeroOneValued`. | Direct proof via `entry_eq_extCoeff_diff` and `M i j ∈ {-1, 0, 1}`. | `FAITHFUL` |
| App. A.2, Fig. 7 & Lem. 5 (`Chb_Arxiv.tex:860, 902`) | `IsContourMotif1`, `IsContourMotif2`, `IsContourMotif3`, `IsContourMotif`, `exists_contourMotif_of_isSimplyConnectedPolyomino` (`SufficientReachability.lean`) | Exact match: `IsSimplyConnectedPolyomino P`. | Exact match: nonempty rectangle in `P` realizing Contour Motif 1, 2, or 3 whose cropping preserves simple connectivity (or empties `P`). | `IsSimplyConnectedPolyomino`, `IsExposedRect`, `rectFinset`. | Motif 1–3 definitions and partition proved in `SufficientReachability.lean` using leaf-rectangle cropping (`PaperLib.Combinatorics.Grid.SimplyConnectedPolyomino`). | `FAITHFUL` |
| Sec. 2.2 & App. A.2, Thm. 3 (`Chb_Arxiv.tex:578, 926`) | `reflTransGen_posSwitchStep_of_simplyConnected_lipschitz`, `reflTransGen_orientedMatrixDigraph_of_simplyConnected_lipschitz` (`SufficientReachability.lean`) | Exact match: `A, A' ∈ binaryMatrixSet R C`, `HasNonnegUnitaryDecomp (A' - A) T`, `IsLevelSimplyConnected T`, `IsChebyshevLipschitz T`. | Exact match: `ReflTransGen (orientedMatrixDigraph R C).Adj A A'`. | `HasNonnegUnitaryDecomp`, `IsLevelSimplyConnected`, `IsChebyshevLipschitz`, `orientedMatrixDigraph`. | Induction on total weight cropping maximum-level contour motifs; joint witness `ex1_simplyConnected_lipschitz_witness`. | `FAITHFUL` |
| Sec. 2.2, Conj. 1 (`Chb_Arxiv.tex:593`) | `OrientedReachabilityConjecture`, `not_orientedReachabilityConjecture_fixed_marginals` (`SufficientReachability.lean`) | `M ∈ Matrix.zeroRowColSumSubmodule p q ℤ` with entries in `{-1, 0, 1}`, quantifying `(R, C)` inside LHS of `↔`. | Open conjecture stated as `Prop` predicate (`∀ R C A A', A' - A = M → A →* A'` iff Conditions (i)+(ii)); fixed-`(R, C)` literal reading disproved on `Fin 4` `R = C = ![1,1,1,1]`. | `HasNonnegUnitaryDecomp`, `IsLevelSimplyConnected`, `orientedMatrixDigraph`. | Counterexample `not_orientedReachabilityConjecture_fixed_marginals` verified using `hollowRing3x3`; documented in `## Formalization Notes`. | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Sec. 3.1, Prop. 4 (`Chb_Arxiv.tex:617`) | `isAcyclic_orientedDegSeqDigraph`, `connected_orientedDegSeqDigraph`, `connected_and_isAcyclic_orientedDegSeqDigraph` (`DegreeDigraph.lean`) | Exact match: `D : Fin n → ℕ` (nonempty `degSeqGraphSet D` for connectedness). | Exact match: `orientedDegSeqDigraph D` is connected (Berge 1970) and acyclic (`weightedIndexSum`). | `degSeqGraphSet`, `orientedDegSeqDigraph`, `SimpleGraph.CanTwoSwitch`. | Proved from Berge's 2-switch connectedness (`PaperLib.Combinatorics.SimpleGraph.TwoSwitch`) + `weightedIndexSum`. | `FAITHFUL` |
| Sec. 3.1, Lem. 3 (`Chb_Arxiv.tex:625`) | `secondZagrebIndex_twoSwitch_sub`, `secondZagrebIndex_sub_of_posGraphSwitchStep` (`DegreeDigraph.lean`) | Exact match: positive two-switch `(i, j, k, l)` on `G ∈ degSeqGraphSet D`. | Exact match: `M_2(G') - M_2(G) = (D i - D j)(D k - D l)`. | `SimpleGraph.secondZagrebIndex`, `SimpleGraph.twoSwitch`, `degSeqGraphSet`. | Exact algebraic variation identity. | `FAITHFUL` |
| Sec. 3.1, Prop. 5 (`Chb_Arxiv.tex:634`) | `secondZagrebIndex_le_of_orientedDegSeqDigraph_adj`, `zagrebIndexZ2_le_of_orientedDegSeqDigraph_adj`, `secondZagrebIndex_twoSwitch_eq_iff` (`DegreeDigraph.lean`) | Exact match: `Antitone D` (standing sorting convention, line 615) and arc `G → G'` in `orientedDegSeqDigraph D`. | Exact match: `M_2` and `Z_2` are non-decreasing along arcs, constant iff `D i = D j ∨ D k = D l`. | `SimpleGraph.secondZagrebIndex`, `zagrebIndexZ2`, `orientedDegSeqDigraph`. | Includes exact equality characterization from line 642. | `FAITHFUL` |
| Sec. 3.1, Cor. 4 (`Chb_Arxiv.tex:644`) | `secondZagrebIndex_le_of_isSource_orientedDegSeqDigraph`, `secondZagrebIndex_le_of_isSink_orientedDegSeqDigraph`, `cor4_converse_false`, `isSource_orientedDegSeqDigraph_iff_local_min_secondZagrebIndex`, `isSink_orientedDegSeqDigraph_iff_local_max_secondZagrebIndex` (`DegreeDigraph.lean`) | Forward: `Antitone D`. Repaired converse: strict local extrema or exclusion of equal-degree switches. | Forward: sources/sinks are local minima/maxima of `M_2, Z_2`. Converse disproved on `Fin 4` `D = ![1,1,1,1]`; sharp repaired converses proved. | `orientedDegSeqDigraph`, `Digraph.IsSource`, `Digraph.IsSink`, `secondZagrebIndex`, `zagrebIndexZ2`. | Counterexample `cor4_converse_false` + repaired converses documented in `## Formalization Notes`. | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Sec. 3.1, Lem. 4 (`Chb_Arxiv.tex:650`) | `dotProduct_adjMatrix_mulVec_sub_of_isPosSwitchSeq`, `adjSpectralRadius_sub_ge_of_isPosSwitchSeq` (`SpectralRadius.lean`) | Exact match: `IsPosSwitchSeq G sw G'`, unit principal eigenvector `x` of `G.adjMatrix ℝ`. | Exact match: `2 * ∑ (x i - x j)(x k - x l) ≤ G'.adjSpectralRadius - G.adjSpectralRadius`. | `IsPosSwitchSeq`, `SimpleGraph.adjSpectralRadius`, `SimpleGraph.adjMatrix`. | Rayleigh-quotient variation matching the paper's proof. | `FAITHFUL` |
| Sec. 3.1, Prop. 6 (`Chb_Arxiv.tex:663`) | `eigenvector_le_of_degree_lt_of_max_adjSpectralRadius` (`SpectralRadius.lean`) | Generalizes: arbitrary `D : Fin n → ℕ` (no `Antitone D` or connectedness needed), maximizer `G ∈ degSeqGraphSet D`, nonnegative unit principal eigenvector `x`, `D j < D i`. | Exact match: `x j ≤ x i`. | `degSeqGraphSet`, `SimpleGraph.adjSpectralRadius`. | Proved for general (possibly disconnected) simple graphs maximizing spectral radius. | `GENERALIZES` |
| Sec. 3.1, Thm. 4 (`Chb_Arxiv.tex:678`) | `exists_isSink_maximizes_adjSpectralRadius`, `exists_not_antitone_no_sink_maximizes_adjSpectralRadius` (`SpectralRadius.lean`) | Exact match: `Antitone D` and `(degSeqGraphSet D).Nonempty`. | Exact match: there exists a sink of `orientedDegSeqDigraph D` attaining the global maximum of `adjSpectralRadius` over `degSeqGraphSet D`. | `degSeqGraphSet`, `orientedDegSeqDigraph`, `Digraph.IsSink`, `SimpleGraph.adjSpectralRadius`. | Joint `Fin 5` intended-domain witness (`spectralRadius_fin5_intended_domain_witness`) + sharpness witness without `Antitone D`. | `FAITHFUL` |
