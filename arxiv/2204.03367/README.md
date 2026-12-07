# Formalization of arXiv:2204.03367 (v2) — *A matrix for counting paths in acyclic colored digraphs*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Source Paper**: Sudip Bera, *A matrix for counting paths in acyclic colored digraphs*
(`GEN_OF_STANLEY_THM_5_R_1.tex`, staged 2024-04-03 snapshot
for `arXiv:2204.03367` (v2), CC BY 4.0).  
**Umbrella Target**: `Papers.arxiv_2204_03367` (`Papers/arxiv_2204_03367.lean`).  
**Axiom Footprint**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only;
zero `sorry`, `admit`, custom axioms, megatheorem axioms, or `native_decide`.

## Source & Attribution

- **Title**: *A matrix for counting paths in acyclic colored digraphs*
- **Author(s)**: Sudip Bera
- **Copyright**: Copyright © 2022 Sudip Bera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.03367 (`arXiv:2204.03367` (v2)); DOI: https://doi.org/10.1007/s00373-024-02785-6; *Graphs and Combinatorics* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Highlights

All definitions, theorems, remarks, and worked examples in the paper are formalized under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over `Mathlib`, `TauCeti`, and
`PaperLib.Combinatorics.Digraph`:

- **Colored Digraphs & Path Matrices (`ColoredDigraph`)**:
  `ColoredDigraph V C` models a directed multigraph whose arcs between each ordered pair `(u, v)`
  receive distinct colors from `C` via `ofColor : C → Digraph V` (Definition 4). Under `IsAcyclic`,
  colored walks `ColoredPath` form a finite set `pathsFinset` with vertex-color-summed weight
  `pathWeight`, and `coloredPathMatrix_eq_one_sub_add` decomposes $A_{\Gamma_{k,R}}$ (Equation (2))
  into $(I - W) + r \mathbf{1}^\top$.
- **Main Determinant Theorem & Stanley Specialization (`MainTheorem`)**:
  `ColoredDigraph.det_coloredPathMatrix` proves Theorem 5
  over any commutative ring `R` and finite topologically ordered `ColoredDigraph V C` (with
  specializations `det_coloredPathMatrix_fin`, `det_coloredPathMatrix_mvPolynomial`, and the
  order-free existential topological ordering `IsAcyclic.exists_equiv_fin_det_coloredPathMatrix`).
  Specializing to `ofDigraph D` via `coloredPathMatrix_ofDigraph_eq_stanleyMatrix` derives
  Stanley's path-counting theorem (`ColoredDigraph.det_stanleyMatrix`, Theorem 1 via Remark 6, plus
  order-free `exists_equiv_fin_det_stanleyMatrix` and witness `stanleyMatrix_path3_witness`), and
  `figureOneDigraph_det_coloredPathMatrix_eq` verifies all 37 monomials of Example 7 (Figure 2).
- **Linear Subdigraphs, Singularity & Involution (`LinearSubdigraph`, `Singularity`, `InvolutionBasics`, `DiagramWitnesses`, `Involution`)**:
  Formalizes graphical determinant expansion (`det_eq_sum_permWeight_orbitCount`), standard cycle
  representation (`permCycleStd`), increasing/decreasing paths, IDI corners (`isIDICorner_iff`),
  enclosure (`isEnclosedBy_iff_exists_down_step`), points of singularity (Definition 3), singular
  cycles, complex linear subdigraphs (`IsComplex`, Definition 2, Figure 1) with computable
  `Decidable` instances, canonical singularity selection (`minSingularInitial`,
  `minSingularityPoint`), and Case 1 / Case 2 swap vertices (`case1SwapVertex`, `case2SwapVertex`).
  `LinearSubdigraph.involution` formalizes the sign-reversing, weight-preserving involution
  $f : \mathcal{C} \to \mathcal{C}$ of Section 3 (Figure 3), proving `involution_involutive`,
  `orbitCount_involution_case1`/`case2`, `permWeight_involution`, `sum_isComplex_eq_zero`, and
  `det_coloredPathMatrix_eq_sum_not_isComplex`, together with the concrete 11-vertex test case
  `diagram1Perm`/`diagram2Perm` and `involution_diagram1Perm`/`involution_diagram2Perm`.
- **Word Algebra, Inclusion–Exclusion & Full Combinatorial Proof (`WordAlgebra`, `WordW1Bridge`, `WordW2Counterexample`, `WordOrderedProducts`, `WordNonComplexPerm`, `WordNonComplexInverse`, `WordCombinatorialProof`)**:
  Formalizes the free-monoid algebra $\mathbb{Z}[W^*]$, nice words, bad pairs, best words, the
  bijection with colored path weights (`eval_bestWords_eq_one_add_sum_pathWeight`), the
  Inclusion–Exclusion expansion $S = \sum_m (-1)^m W_m$ (`sum_bestWords_eq_alternating_pieTerm`),
  ordered noncommutative products (`pieTerm_zero_eq_list_prod`, `w1SingleBadPair_eq_list_prod`,
  Equations (3)–(4)), explicit matching of $W_0$ and $W_1(r, s)$ with the $2^{c-1}$ non-complex
  linear subdigraphs $L_{T'}$ and the cancellation identity `X = 1` (Equations (6)–(9),
  `prod_one_add_sub_sum_eq_one`, `sum_cycleSubdigraphPerm_eq_neg_w1PairEval`), the $r = 1, s = 2$
  and $r = 1, s = 4$ subdigraph identities (Equation (10), `example_r1_s2_subdigraph`,
  `example_r1_s4_four_subdigraphs`, `example_r1_s4_four_subdigraphs_general`), the exact
  $W_2 = \mathrm{disjointW2Sum} + \mathrm{overlapW2Sum}$ decomposition (`wordEvalHom_pieTerm_two`),
  the general bijection `permOfPairs` between non-complex permutations and valid non-overlapping
  ascending pair sets (`sum_not_isComplex_eq_alternating_pieTerm`), and the full Section 3
  combinatorial proof of Theorem 5 (`det_coloredPathMatrix_combinatorial`, complementing the
  algebraic proof `det_coloredPathMatrix` via $(I - W)^{-1}$ and the rank-one determinant lemma in
  `MainTheorem`).

## Module Architecture

All fifteen core, proof, and witness modules below are re-exported by the umbrella module
`Papers/arxiv_2204_03367.lean`:

| Module | Role & Source Coverage |
| :--- | :--- |
| `Defs.lean` | Core carriers and definitions: `ColoredDigraph`, `toDigraph`, `IsAcyclic`, `IsTopologicallyOrdered`, `AdjHom`, `ColoredPath`, `pathPrefixWeight`, `pathWeight`, `coloredPathMatrix`, `rowWeightSum`, `adjWeightMatrix`, `ofDigraph`, `stanleyMatrix`, `reindex`, `LinearSubdigraph.permWeight`, `sameCycleFinset`, `cycleMin`/`cycleMax`, `permCycleVertices`, `permCycleStd`, `IsIncreasingPath`/`IsDecreasingPath`, `IsIDICorner`, `IsEnclosedBy`, `IsPointOfSingularity`, `IsSingularCycle`, `IsComplex`, `IsNiceWord`, `IsBadPair`, `IsBestWord`, `wordEvalHom`, and `badPositions`. |
| `ColoredDigraph.lean` | `IsAcyclic` orderings, colored walks, `pathsFinset`, `pathWeight`, `coloredPathMatrix` / `adjWeightMatrix` entry API, `coloredPathMatrix_eq_one_sub_add`, `ofDigraph`, `stanleyMatrix`, and `figureOneDigraph`. |
| `LinearSubdigraph.lean` | Graphical determinant formula (`det_eq_sum_permWeight_orbitCount`), `sameCycleFinset`, `cycleMin`/`cycleMax`, `permCycleStd`, and `exists_peak_prefix_of_nodup_not_isChain`. |
| `Singularity.lean` | `IsIDICorner` (`isIDICorner_iff`), `IsEnclosedBy` (`isEnclosedBy_iff_exists_down_step`), `HasIDIPath`, `IsPointOfSingularity`, `IsSingularCycle`, `IsComplex`, and computable `Decidable` instances. |
| `InvolutionBasics.lean` | Cycle-indexing and swap-orbit helpers, `minSingularInitial`, `minSingularityPoint`, unique `case1SwapVertex` / `case2SwapVertex`, and maximal decreasing suffix lemmas. |
| `DiagramWitnesses.lean` | Concrete 11-vertex linear subdigraph witnesses `diagram1Perm` and `diagram2Perm` illustrating the Section 3 involution (retained from the earlier preprint revision; Figure 3 in v2 is symbolic), with orbit counts, singularity-point sets, and `IsComplex` proofs. |
| `Involution.lean` | `involution`, `involution_involutive`, cycle-count shift $\pm 1$, weight preservation (`permWeight_involution`), complex cancellation (`sum_isComplex_eq_zero`), `diagram1Perm ↔ diagram2Perm`, and Case 2 prefix witness. |
| `WordAlgebra.lean` | Free-monoid algebra $\mathbb{Z}[W^*]$, `wordOfOptionMap` / `optionMapOfWord` bijection, nice/best words, path-weight bijection (`eval_bestWords_eq_one_add_sum_pathWeight`), full PIE `S = ∑ m, (-1)^m • W_m`, and $W_0$ evaluation. |
| `WordW1Bridge.lean` | `w1PairEval`, $W_1(r, s)$ decomposition (`wordEvalHom_pieTerm_one`), $W_0$ matching, `cycleSubdigraphPerm`, `X = 1` identity (`prod_one_add_sub_sum_eq_one`), and $r = 1, s = 4$ subdigraph identities. |
| `WordW2Counterexample.lean` | `disjointW2Sum` and `overlapW2Sum`, closed-form $W_2$ identity (`wordEvalHom_pieTerm_two`), and the 3-vertex edgeless counterexample (`disjointW2Sum_counterexample`). |
| `WordOrderedProducts.lean` | Noncommutative ordered products in $\mathbb{Z}[W^*]$ for $W_0$ (`pieTerm_zero_eq_list_prod`) and $w_{rs}^{(i,j)}$ (`w1SingleBadPair_eq_list_prod`), non-complexity of $W_1(r, s)$ cycles, and $r = 1, s = 2$ identity. |
| `WordNonComplexPerm.lean` | Valid non-overlapping ascending pair sets `IsValidPairSet`, forward construction `permOfPairs`, non-complexity (`not_isComplex_permOfPairs`), and orbit count (`orbitCount_permOfPairs`). |
| `WordNonComplexInverse.lean` | Inverse map `(ascPairs σ, descInterior σ)` on non-complex permutations (`permOfPairs_ascPairs_descInterior`), weight factorization (`permWeight_permOfPairs`), and `pairSetOfWordSubset`. |
| `WordCombinatorialProof.lean` | General non-complex-to-PIE bridge (`sum_not_isComplex_eq_alternating_pieTerm`) and end-to-end Section 3 combinatorial proof of Theorem 5 (`det_coloredPathMatrix_combinatorial`). |
| `MainTheorem.lean` | Algebraic proof of Theorem 5 (`det_coloredPathMatrix`, `MvPolynomial`, and order-free `IsAcyclic` forms), Stanley's Theorem 1 via Remark 6 (`det_stanleyMatrix`), 37-term determinant expansion for `figureOneDigraph`, and `nonOrderedAcyclic_det_witness`. |

## Formalization Notes

All theorems, definitions, remarks, and examples in the staged v2 manuscript
`GEN_OF_STANLEY_THM_5_R_1.tex` (`arXiv:2204.03367` (v2), dated 2024-04-03) hold mathematically as
stated. One Section 3 proof-formula discrepancy remains in v2 and is documented below with a
compiling Lean counterexample and repaired formalization, followed by a note on the revised v2
Case 2 involution proof (and the role of `DiagramWitnesses.lean` /
`diagram2_no_idiPath_from_cycleMin`) and three minor print notes.

1. **Omitted overlapping bad-pair case ($q = r$) in the $W_2$ formula (Section 3, Equation (5))**:
   - **Source citation**: `GEN_OF_STANLEY_THM_5_R_1.tex`, Section 3, proof of Theorem 5,
     Equation (5).
   - **Statement discrepancy**: For two consecutive bad pairs $(x_p^{(i)}, x_q^{(j)})$ and
     $(x_r^{(\ell)}, x_s^{(m)})$ in a nice word ($p < q \le r < s$), the displayed expression in
     Equation (5),
     $$w_{pq, rs}^{(i, j, \ell, m)} = \prod_{g=1}^{p-1}\left(1+\sum_{a=1}^k x_g^{(a)}\right)
     x_p^{(i)} x_q^{(j)} \prod_{g=q+1}^{r-1}\left(1+\sum_{a=1}^k x_g^{(a)}\right)
     x_r^{(\ell)} x_s^{(m)} \prod_{g=s+1}^{n}\left(1+\sum_{a=1}^k x_g^{(a)}\right),$$
     only covers the disjoint case $q < r$: when $q = r$ (consecutive bad pairs overlapping at
     vertex $q$ with $j = \ell$), nice words contain only a single factor $x_q^{(j)}$ rather than
     $x_q^{(j)} x_q^{(\ell)}$.
   - **Compiling Lean counterexample**: `ColoredDigraph.disjointW2Sum_counterexample` in
     `Papers/arxiv_2204_03367/WordW2Counterexample.lean` evaluates on the 3-vertex, 1-color
     arcless digraph `G₀ := (⊥ : ColoredDigraph (Fin 3) (Fin 1))` with constant weight
     `x₀ := fun _ _ ↦ (1 : ℤ)`: the disjoint-only sum `disjointW2Sum G₀ x₀` vanishes (as no
     quadruple $p < q < r < s$ exists on `Fin 3`), giving
     `W₀ - W₁ + disjointW2Sum = 8 - 5 + 0 = 3 ≠ 4 = S`, whereas including the overlapping
     3-letter word $x_0^{(0)} x_1^{(0)} x_2^{(0)}$ yields `W₂ = 1` and `8 - 5 + 1 = 4 = S`.
   - **Repaired formalization**: `ColoredDigraph.pieTerm` and
     `ColoredDigraph.sum_bestWords_eq_alternating_pieTerm` in `WordAlgebra.lean` define $W_m$ over
     all `m`-element subsets of consecutive bad-pair positions `badPositions G w`, treating
     disjoint and overlapping bad pairs uniformly, and `ColoredDigraph.wordEvalHom_pieTerm_two` in
     `WordW2Counterexample.lean` proves $W_2 = \mathrm{disjointW2Sum} + \mathrm{overlapW2Sum}$.

2. **Revised Case 2 involution proof in v2 and role of the 11-vertex witnesses (`DiagramWitnesses.lean`, `Involution.lean`)**:
   - **Source context**: In `GEN_OF_STANLEY_THM_5_R_1.tex` (v2), Section 3 (proof of Theorem 5,
     Figure 3), the Case 2 involution argument was revised so that it no longer assumes the cycle
     prefix from the initial vertex $u_1$ to the peak preceding the smallest point of singularity
     $v_s$ is vertex-increasing, and the concrete 11-vertex example from the earlier preprint
     revision was replaced with the symbolic diagram in Figure 3.
   - **Role of `DiagramWitnesses.lean` and `diagram2_no_idiPath_from_cycleMin`**: The Lean modules
     `Papers/arxiv_2204_03367/DiagramWitnesses.lean` (`diagram1Perm`, `diagram2Perm`) and
     `Papers/arxiv_2204_03367/Involution.lean` (`involution_diagram1Perm`,
     `involution_diagram2Perm`, `diagram2_not_isIncreasingPath_to_idiPeak`,
     `diagram2_no_idiPath_from_cycleMin`) retain that 11-vertex linear-subdigraph pair as a
     concrete computational witness for `LinearSubdigraph.involution` and explicitly confirm why
     the v2 Case 2 wording is needed: in `diagram2Perm`, the minimal singular cycle has initial
     vertex `0 = cycleMin diagram2Perm 0` ($1$) and minimum point of singularity
     `3 = minSingularityPoint diagram2Perm diagram2Perm_isComplex` ($4$, with IDI peak $9$, i.e.,
     $10$), yet the directed prefix `[0, 6, 5, 8, 9]` ($1 \to 7 \to 6 \to 9 \to 10$) is not
     vertex-increasing (`¬ IsIncreasingPath [0, 6, 5, 8, 9]` because `6 > 5`) and no IDI path to
     `3` along `permCycleStd diagram2Perm 0` begins at `0`.
   - **Formalization**: Consistent with the revised v2 argument,
     `LinearSubdigraph.case2SwapVertex` (`InvolutionBasics.lean`) and `LinearSubdigraph.involution`
     (`Involution.lean`) require only `IsIDICorner` at the minimum point of singularity (without
     assuming an increasing prefix from $u_1$) and identify the unique down-step vertex crossing it
     on the maximal decreasing suffix ending at $u_1$, proving `involution_involutive` and
     `sum_isComplex_eq_zero`.

*(Minor typographical notes in Section 3 proof prose of `GEN_OF_STANLEY_THM_5_R_1.tex` that do not
affect any formal statement: in the $w(L_{T'})$ display, the product index $[n] \setminus T$ should
be $[n] \setminus (\{r, s\} \cup T')$; in the expansion of $X$ following Equation (9), the product
$\prod_{g=1}^{i-1}$ in the $i < j \in T$ sum should start at $g = r + 1$; and in the signed weights
for the $r = 1, s = 4$ example following Equation (10), the product indices
$g \in [k] \setminus \cdots$ should be $g \in [n] \setminus \cdots$ and the summation index $c = 1$
in the third line should be $c' = 1$.)*
