# Connecting Slow Solutions to Nested Recurrences with Linear Recurrent Sequences

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled definition, construction, lemma, proposition, theorem, corollary, conversion algorithm, TikZ tree diagram, and illustrative example in Nathan Fox, *Connecting Slow Solutions to Nested Recurrences with Linear Recurrent Sequences* (`arXiv:2203.09340v1`, `TreeStuff.tex`), **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms. Seven statement or formula discrepancies identified in the preprint are formally witnessed by counterexample theorems under standard Lean axioms and repaired in `## Formalization Notes`.

## Formalization Notes

All notes below refer strictly to the compiled text of Nathan Fox, *Connecting Slow Solutions to Nested Recurrences with Linear Recurrent Sequences* (`arXiv:2203.09340v2`, `TreeStuff.tex`). Each item is witnessed by a `0-sorry` counterexample theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2203_09340`, together with the sharp amended statement used for all downstream proofs.

### 1. Statement and Formula Discrepancies

#### 1.1 `def:valid` (`TreeStuff.tex:563`, `arXiv:2203.09340v2`): `M` must be nonnegative (`M ≥ 0`), not positive

- **Preprint statement**: Definition  writes "a positive integer $M$" for the index bound of an $a$-valid sequence $d_M, d_{M-1}, \dots, d_0$, which forces length $M + 1 \ge 2$ and excludes $1$-digit sequences ($M = 0$).
- **Effect**: Under $M \ge 1$ (`IsStrictAZeckWord`), `prop:zcount` fails at $t = 1$ (since $0 \neq a_1 - 1 = \Lambda - 1$), `cor:zcount` fails at $t = 0$, and `prop:placeval` fails for $N = a_0 = 1$.
- **Lean witness**: `Papers.arxiv_2203_09340.erratum_defValid_counterexample` (`Papers/arxiv_2203_09340/Zeckendorf.lean`) proves for `a = LinearRecSpec.constMul 2 le_rfl` that `{ d | IsStrictAZeckWord a d ∧ d.length ≤ 1 }` has cardinality `0`, whereas `a.seq 1 - 1 = 1`.
- **Formalization**: `IsAZeckWord` (`Papers/arxiv_2203_09340/Zeckendorf.lean`) requires $d \neq []$ ($M \ge 0$), making `prop:zcount`, `cor:zcount`, and `prop:placeval` hold across all parameters.

#### 1.2 `prop:ztree` (`TreeStuff.tex:675`, `arXiv:2203.09340v2`): starting vertex of the Digits-to-Leaves traversal

- **Preprint statement**: Proposition  states that starting at "the $M^{th}$ supernode" and following the digits $d_M, \dots, d_0$ reaches the corresponding leaf.
- **Effect**: At $M = 0$ (`d = [1]`), the $0$-th special node (`special a 0 = .leaf0`) is a leaf rather than a supernode, and with 1-based supernode numbering (`special a 1 = .supernode 0`, `special a 2 = .supernode 1`), starting a $2$-digit word `[1, 1]` (`M = 1`) from `.supernode 1` fails because `.supernode 1` heads the $2$-nd sub-skeleton (depth $3$ leaves, length-$3$ words), whereas `[1, 1]` needs `special a 2` or, when indexing supernodes from $0$, `.supernode M`.
- **Lean witness**: `Papers.arxiv_2203_09340.erratum_propZtree_counterexample` (`Papers/arxiv_2203_09340/ZeckendorfTree.lean`) verifies that on `LinearRecSpec.conolly`, `¬ (special a 0).isSupernode`, `walkChildren a (special a 0) [1] = none`, and `walkChildren a (special a 1) [1, 1] = none`.
- **Formalization**: `digitsToLeaf?` and `walkChildren_special_digits` (`Papers/arxiv_2203_09340/ZeckendorfTree.lean`) start at `special a d.length` (the `(M + 1)`-st special node, which is `.supernode M` for $d.\text{length} = M + 1$).

#### 1.3 `cor:Nsatrec` (`TreeStuff.tex:1016`, `arXiv:2203.09340v2`): swapped index inequality `0 ≤ j ≤ t`

- **Preprint statement**: Corollary  prints "For all integers $0 \le j \le t$, the sequence $(L(j+n, t+n))_{n \ge 0}$ satisfies the recurrence $a$."
- **Effect**: By `TreeStuff.tex:764` and  (`TreeStuff.tex:806`), $L(j, t)$ counts leaves at the $t$-th special node inside $T_j$ and requires $0 \le t \le j$. When $j < t$, $T_{j+n}$ has height $j + n < t + n$ and no $(t+n)$-th special node exists, while the rational formula in Proposition  can take negative values.
- **Lean witness**: `Papers.arxiv_2203_09340.erratum_corNsatrec_counterexample` (`Papers/arxiv_2203_09340/LeafCounting.lean`) proves on `LinearRecSpec.conolly` with $j = 0, t = 2$ that `(finiteTree a (0 + n)).height < 2 + n` for every $n$ and `subtreeCountFormulaRat a 0 2 = -2`.
- **Formalization**: `isSolution_finiteSubtreeLeafCount_shift` (`LeafCounting.lean`) and `isSolution_subtreeCountFormula_shift` (`AsymptoticsBase.lean`) state the hypothesis with $t \le j$.

#### 1.4 Section 5 (`TreeStuff.tex:1345–1356`, `arXiv:2203.09340v2`): exact combinatorial formula for `N^*`

- **Preprint statement**: Writing $d_M, \dots, d_0$ for the $a$-Zeckendorf representation of $N$, the proof of Theorem  states:
  $$N^* = \sum_{r=0}^M a_r + \sum_{i : d_i \neq 0} (d_i - 1) \sum_{r=0}^i L(i-r, i-r) + \sum_{(i,j) \in P} \sum_{r=0}^i L(j-r, i-r).$$
- **Effect**: Two offsets occur:
  1. Counting the leftmost leaf (`nthSkeletonLeaf a 0 = .leaf0`) as the $1$-st leaf, the $N$-th leaf for $N \ge 2$ is `nthSkeletonLeaf a (N - 1) = digitsToLeaf a (aZeckRep a (N - 1))`, corresponding to $N - 1$ rather than $N$.
  2. The displayed triple sum counts `prefixNodes a M`, the $d'_M - 1$ full copies of $T_{M'}$ to the left, and the branched left subtrees, omitting the $M' + 2 = d'.\text{length} + 1$ vertices along the direct ancestor spine from `supernode M'` through the root and path ancestors down to the $N$-th leaf.
- **Lean witness**: `Papers.arxiv_2203_09340.erratum_nodeCountFormula_counterexample` (`Papers/arxiv_2203_09340/Asymptotics.lean`) proves for `a = LinearRecSpec.conolly` at $N = 3$ that `((nthSkeletonLeaf a (3 - 1)).nodesBelow a).card = 6`, whereas `nodeCountFormula a (aZeckRep a 3).digits = 4` and `nodeCountFormula a (aZeckRep a (3 - 1)).digits = 3`.
- **Formalization**: `card_nodesBelow_nthSkeletonLeaf` (`Papers/arxiv_2203_09340/Asymptotics.lean`) establishes for $N \ge 2$ and $w = \text{aZeckRep } a\ (N - 1)$ that
  `((nthSkeletonLeaf a (N - 1)).nodesBelow a).card = nodeCountFormula a w.digits + (w.digits.length + 1)`.
  Since $(w.\text{digits.length} + 1) / N \to 0$, Theorem  holds unchanged.

#### 1.5 Appendix A.2 (`TreeStuff.tex:1521`, `arXiv:2203.09340v2`): missing second `- s` shift in Fibonacci nested recurrence

- **Preprint statement**: Displays $L_{T,s}(n) = L_{T,s}(n - s - L_{T,s}(n - 1)) + L_{T,s}(n - s - 1 - L_{T,s}(n - 2) - L_{T,s}(n - s - 2 - L_{T,s}(n - 2)))$.
- **Effect**: Because $\mu_1 = 2$ for `[1, 1]`, evaluating $R(C, n, 2, s, 1)$ applies $x \mapsto x - s - C(x - 1)$ twice, yielding outer shift $n - 2s - 1$ rather than $n - s - 1$. The displayed formula disagrees whenever $s \ge 1$.
- **Lean witness**: `Papers.arxiv_2203_09340.erratum_fibNestedRec_counterexample` (`Papers/arxiv_2203_09340/Examples.lean`) proves at $s = 1, n = 10$ (`firstLeafLabel fib 1 3 = 6 < 10`) that `leafCount LinearRecSpec.fib 1 10 = 4`, whereas the printed formula evaluates to `5 ≠ 4`.
- **Formalization**: `fibNestedRhs` and `leafCount_fib_rec` (`Papers/arxiv_2203_09340/Examples.lean`) use `n - 2 * s - 1` for all $s \in \mathbb{N}$.

#### 1.6 Appendix A.3 (`TreeStuff.tex:1588–1603`, `arXiv:2203.09340v2`): omitted `- s` shifts in the `[1, 2, 0, 3]` recurrence

- **Preprint statement**: Displays a six-term recurrence for $L_{T,s}$ in which every $- s$ shift has been omitted from all nested arguments (corresponding solely to $s = 0$).
- **Effect**: For $s \ge 1$, the printed right-hand side diverges from $L_{T,s}$.
- **Lean witness**: `Papers.arxiv_2203_09340.erratum_ex1203NestedRec_counterexample` (`Papers/arxiv_2203_09340/Examples.lean`) proves at $s = 1, n = 100$ (`firstLeafLabel ex1203 1 51 = 95 < 100`) that `leafCount LinearRecSpec.ex1203 1 100 = 51`, whereas the printed $s = 0$ formula evaluates on $L_{T,1}$ to `54 ≠ 51`.
- **Formalization**: `ex1203NestedRhs` and `leafCount_ex1203_rec` (`Papers/arxiv_2203_09340/Examples.lean`) restore `- s` in every `R` step for general $s \in \mathbb{N}$, and `leafCount_ex1203_zero_rec` confirms the printed display at $s = 0$.

#### 1.7 Appendix B `alg:nz` (`TreeStuff.tex:1707, 1710`, `arXiv:2203.09340v2`): out-of-domain `L(j, t)` evaluation at `j = -1`

- **Preprint statement**: Algorithm  initializes $j \gets -1$ on line 1704 and enters the `if j = -1 or N - sofar ≥ L(j, t)` branch on lines 1707 and 1710, directly subtracting/adding $L(j, t)$ (i.e., $L(-1, M)$) on the initial iteration $t = M$, even though $L(j, t)$ is defined only for $0 \le t \le j$ (`TreeStuff.tex:764`).
- **Effect**: Unlike `alg:zn` (lines 1653–1657) and `alg:nzfast` (`left ← a_M`, line 1733), `alg:nz` omits the `if j = -1 then a_M else L(j, t)` dispatch. Substituting generic totalized defaults (`0` or `1`) for `L(-1, M)` yields invalid digit sequences such as `[2, 0]` on `conolly`.
- **Lean witness**: `Papers.arxiv_2203_09340.erratum_algNz_counterexample` (`Papers/arxiv_2203_09340/Algorithms.lean`) verifies `numToZeckUnbranched 0 a 2 = [2, 0]`, `numToZeckUnbranched 1 a 3 = [2, 0]`, `¬ IsAZeckWord a [2, 0]`, and `(aZeckRep a 2).digits = [1, 0]` for `a = LinearRecSpec.conolly`.
- **Formalization**: `numToZeckStep` and `numToZeck` (`Papers/arxiv_2203_09340/Algorithms.lean`) match `alg:zn` and `alg:nzfast` by taking $a_M$ when $j$ is unset (`none`) and $L(j, t)$ otherwise, yielding exact round-trips (`zeckToNum_numToZeck`, `numToZeck_zeckToNum`).

---

### 2. Minor Notation and Typographical Notes

These slips do not affect mathematical validity or Lean formalization, and are noted for reference:

1. `thm:main` proof (`TreeStuff.tex:507`): writes "Suppose $n > a_k$" instead of "Suppose $n > t$" (where $t$ is the minimum index with $L_{T,s}(t) = a_k$, matching the statement on line 85).
2. `cor:zcount` (`TreeStuff.tex:622, 625`): prints lowercase $n$ for $N$ on line 622 and "$t$ digits" instead of "$t + 1$ digits" in the concluding sentence on line 625.
3. `prop:Nsatrec` proof (`TreeStuff.tex:977`): prints $\lambda_{t_0+1} L(j - i, 0)$ instead of $\lambda_{t_0+1} L(j - (t_0 + 1), 0)$ (both equal $\lambda_{t_0+1}$ by `cor:tj0`).
4. `lem:leafasym` (`TreeStuff.tex:1247, 1259`): writes $B_{t,c}$ in the lemma statement and $B_{t+c,t}$ on line 1259 where the constant depends only on the fixed offset $c$ (formalized uniformly as `leafAsymCoeff a c`).
5. Section 5 (`TreeStuff.tex:1349, 1358`): writes "the $t^{th}$ special node of $T_j$" with index $i$ on line 1351, and lowercase $m$ on line 1358 ("$n_N + m + s$") for $M$.
6. Appendix B (`TreeStuff.tex:1707, 1738`): prints lowercase $n$ for $N$ inside the division formula.

## Source & Attribution

- **Title**: *Connecting Slow Solutions to Nested Recurrences with Linear Recurrent Sequences*
- **Author(s)**: Nathan Fox
- **Copyright**: Copyright © 2022 Nathan Fox (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.09340 (`arXiv:2203.09340`, pinned source version `arXiv:2203.09340v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axioms**: Every declaration across all 13 paper modules and all supporting reusable library modules uses strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or `sorry`.
- **Canonical shared carriers**:
  - `PaperLib.Combinatorics.RecursiveTree.OrderedTree` and `PaperLib.Combinatorics.RecursiveTree.LeafHeight`: `OrderedTree α`, leaf predicates, leaf/nonleaf/vertex counts, height, and root-to-leaf paths.
  - `Mathlib.Algebra.LinearRecurrence`: `LinearRecurrence ℚ`, `IsSolution`, `charPoly`.
  - `PaperLib.Algebra.LinearRecurrence.DominantRoot`: `Polynomial.IsUniqueSimpleDominantRoot`, `LinearRecurrence.HasUniqueSimpleDominantRoot`, `LinearRecurrence.dominantCoeff`, Binet asymptotic growth (`tendsto_div_pow_dominantCoeff`, `exists_pos_abs_sub_dominantCoeff_mul_pow_le`).
  - `PaperLib.Analysis.Polynomial.CauchyOstrovsky`: Cauchy–Ostrovsky dominant positive root theorem (`Polynomial.cauchyOstrovskyPoly`, `Polynomial.existsUnique_pos_root_cauchyOstrovskyPoly`, `Polynomial.one_lt_of_isRoot_cauchyOstrovskyPoly`, `Polynomial.cauchy_ostrovsky`, proving Fox's cited Theorem  from Prasolov directly under standard Lean axioms).
- **Preprint formalization notes**: See `## Formalization Notes` for the seven formal statement/formula discrepancies (`def:valid`, `prop:ztree`, `cor:Nsatrec`, Section 5 `N*` vertex count, Appendix A.2 Fibonacci recurrence, Appendix A.3 `[1, 2, 0, 3]` recurrence, and Appendix B `alg:nz`), each witnessed by a counterexample theorem and repaired cleanly.

## Module Map

All paper declarations live inside `namespace Papers.arxiv_2203_09340` and are re-exported by `Papers/arxiv_2203_09340.lean`:

| Module | Sections & Source Scope | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2203_09340.lean` | Root umbrella module | Re-exports all 13 paper modules |
| `Recurrence.lean` | §1, §1.1, §2.1, Tables 1–2 | `IsSlowSeq`, `seqFreq`, `genConolly`, `conollySeq`, `tannySeq`, `LinearRecSpec`, `seq`, `bigLambda`, `totalLambda`, `mu`, `delta`, `nestedArg`, `IsNestedRecSolution`, `eq_of_isNestedRecSolution` |
| `FiniteTrees.lean` | §2.2 (`def:ti`, `prop:tperf`, `prop:tilr`) | `IsPerfectTree`, `pruneTree`, `IsPath`, `subtreeAt`, `allPaths`, `compareList`, `finiteSpine`, `finiteTree`, `isPerfectTree_finiteTree`, `pruneTree_finiteTree` |
| `Skeleton.lean` | §1.1, §2.2 (`def:type`, `def:special`, `def:subtree`, `def:stree`, `def:t`, `prop:tperf`, `prop:tlr`, `prop:tchildcount`) | `SkeletonNode`, `special`, `subskeletonIndex`, `level`, `isLeaf`, `isSpecial`, `isSupernode`, `isRegular`, `nodeType`, `parent`, `children`, `IsAncestor`, `pruneSkeletonEquiv`, `instLinearOrder`, `prefixNodes` |
| `TreeLabeling.lean` | §1.1, §3 (weighted labeling `T^{(s)}`, pruning bijections) | `SkeletonNode.nodeWeight`, `SkeletonNode.cumWeight`, `leafCount`, `leafCount_isSlowSeq`, `leafCount_conolly_checks`, `leafCountOfType`, `zeroRunLeafCount`, `prune_zeroRunLeaf_card` |
| `NestedTheorem.lean` | §1.1, §3 (`thm:main`, `thm:contree`) | `firstLeafLabel`, `leafCount_isNestedRecSolution`, `isNestedRecSolution_leafCount_iff`, `leafCount_conolly_eq_genConolly`, `leafCount_conolly_zero_eq_conollySeq`, `leafCount_conolly_one_eq_tannySeq` |
| `Zeckendorf.lean` | §4 (`def:valid`, `prop:validz`, `prop:zcount`, `cor:zcount`) | `trailingZeros`, `IsAZeckWord`, `IsStrictAZeckWord`, `erratum_defValid_counterexample`, `ncard_allowed_after_zeros`, `AZeckWord`, `card_wordFinsetLe`, `aZeckOrderIso`, `aZeckRep`, `length_aZeckRep_of_seq_le_lt` |
| `PlaceValue.lean` | §4 (`def:placeval`, `prop:placeval`) | `evalPlaceVal`, `IsPlaceValueSeq`, `IsPlaceValueRep`, `eq_seq_of_isPlaceValueSeq`, `isPlaceValueRep_iff`, `isPlaceValueRep_conolly`, `isPlaceValueRep_fib`, `not_isPlaceValueRep_ex1203` |
| `ZeckendorfTree.lean` | §4.1 (`prop:ztree`, `cor:ztree`, `prop:ztreecount`, `fig:conbij`) | `walkChildren`, `erratum_propZtree_counterexample`, `digitsToLeaf`, `leafToDigitsWalk`, `zeckLeafSubtreeEquiv`, `zeckLeafOrderIso`, `nthSkeletonLeaf`, `card_leavesLt_eq_iff`, `ncard_leaves_below_special`, `seqFreq_leafCount_eq` |
| `AsymptoticsBase.lean` | §4.2, §5 (`lem:poly`, `lem:Aasym`, `lem:leafasym`, algebraic `L(j, t)`) | `specCharPolyReal`, `specDomRoot`, `hasUniqueSimpleDominantRoot_seqRat`, `seq_binet_asymptotics`, `tendsto_sum_Icc_div_pow_of_tendsto`, `subtreeCountFormula`, `leafAsymCoeff`, `subtreeCountFormula_asymptotics` |
| `LeafCounting.lean` | §4.2 (`lem:Ntt`, `lem:Nrec`, `prop:tjleafcount`, `cor:tjfarleft`, `cor:tj0`, `prop:Nsatrec`, `cor:Nsatrec`, `prop:Nform`, `prop:addzero`) | `finiteSubtreeLeafCount`, `finiteSubtreeLeafCount_eq_subtreeCountFormula`, `erratum_corNsatrec_counterexample`, `zeckValueFormula`, `aZeckRep_eq_zeckValueFormula`, `appendZerosWord`, `appendZerosVal`, `isSolution_appendZerosVal` |
| `Algorithms.lean` | Appendix B (`alg:zn`, `alg:znfast`, `alg:nz`, `alg:nzfast`) | `zeckToNum`, `zeckToNumFast`, `zeckTopIndex`, `erratum_algNz_counterexample`, `numToZeck`, `numToZeckFast`, `zeckToNum_numToZeck`, `numToZeck_zeckToNum`, `zeckToNumFast_numToZeckFast`, `numToZeckFast_zeckToNumFast`, `ex1203_algorithms_checks` |
| `Asymptotics.lean` | §5 (`thm:asympt`, exact `N^*`) | `nodeCount_finiteSpine`, `length_subskeletonNodes`, `nodeCountFormula`, `erratum_nodeCountFormula_counterexample`, `card_nodesBelow_nthSkeletonLeaf`, `firstLeafLabel_int_eq_card_nodesBelow`, `leafCount_div_tendsto`, `main_asymptotics_theorem` |
| `Examples.lean` | Appendix A (`sec:examples`: `λ a_{n-1}`, `[1, 1]`, `[1, 2, 0, 3]`) | `constMul_leafCount_div_tendsto`, `conollySeq_div_tendsto`, `tannySeq_div_tendsto`, `fib_seq`, `fib_zeckendorf_rep`, `leafCount_fib_rec`, `erratum_fibNestedRec_counterexample`, `specDomRoot_fib`, `ex1203_finiteTree_counts`, `leafCount_ex1203_rec`, `erratum_ex1203NestedRec_counterexample`, `specDomRoot_ex1203_bounds`, `ex1203_limit_approx` |

## Source-to-Lean Result Index

| Source Result (`TreeStuff.tex`) | Lean Formalization (`Papers.arxiv_2203_09340.*`) | Notes |
|:--- |:--- |:--- |
| §1 slow & frequency sequences, Tables 1–2 | `IsSlowSeq`, `seqFreq`, `conollySeq_table1_*`, `tannySeq_table2_*` | Exact first terms & frequencies |
| §1.1 `def:type`, `def:special`, `def:subtree`, `def:stree` | `SkeletonNode.{nodeType,isSpecial,IsAncestor,subskeletonIndex}` | Unambiguous formalization of `T[a]` |
| §1.1 `thm:contree` & Figs. 1–4 | `leafCount_conolly_eq_genConolly`, `leafCount_conolly_checks` | Binary tree pruning proof via `NestedTheorem.lean` |
| §2.1 `ss:not` (`[λ_1,...,λ_k]`, `R`, `C_a`) | `LinearRecSpec`, `nestedArg`, `IsNestedRecSolution` | Verified on `constMul`, `conolly`, `fib`, `ex1203` |
| §2.2 `def:ti`, `def:t`, `prop:tperf`, `prop:tilr`, `prop:tlr`, `prop:tchildcount` | `finiteTree`, `SkeletonNode`, `isPerfectTree_finiteTree`, `pruneTree_finiteTree`, `pruneSkeletonEquiv`, `supernode_children_length`, `regular_children_length` | Perfection, pruning, child counts |
| §3 `thm:main` | `isNestedRecSolution_leafCount_iff` | Necessary & sufficient recurrence characterization |
| §4 `def:valid`, `prop:validz`, `prop:zcount`, `cor:zcount` | `IsAZeckWord`, `ncard_allowed_after_zeros`, `ncard_aZeckWord_length_le`, `length_aZeckRep_of_seq_le_lt` | `M ≥ 0` repair (`erratum_defValid_counterexample`) |
| §4 `def:placeval`, `prop:placeval` | `IsPlaceValueRep`, `eq_seq_of_isPlaceValueSeq`, `isPlaceValueRep_iff` | Exact `k = 1 ∨ (k > 1 ∧ Λ = 2)` criterion |
| §4.1 `prop:ztree`, `cor:ztree`, `prop:ztreecount` | `zeckLeafOrderIso`, `card_leavesLt_eq_iff`, `ncard_leaves_below_special`, `seqFreq_leafCount_eq` | Repaired supernode indexing (`erratum_propZtree_counterexample`) |
| §4.2 `lem:Ntt`, `lem:Nrec`, `prop:tjleafcount`, `cor:tjfarleft`, `cor:tj0`, `prop:Nsatrec`, `cor:Nsatrec` | `finiteSubtreeLeafCount_*`, `isSolution_finiteSubtreeLeafCount_shift` | Repaired `t ≤ j` hypothesis (`erratum_corNsatrec_counterexample`) |
| §4.2 `prop:Nform`, `prop:addzero` | `aZeckRep_eq_zeckValueFormula`, `isSolution_appendZerosVal` | Value decomposition & trailing-zero recurrence |
| §5 `thm:ostro`, `lem:poly`, `lem:Aasym`, `lem:leafasym`, `thm:asympt` | `Polynomial.cauchy_ostrovsky`, `seq_binet_asymptotics`, `tendsto_sum_Icc_div_pow_of_tendsto`, `finiteSubtreeLeafCount_asymptotics`, `card_nodesBelow_nthSkeletonLeaf`, `main_asymptotics_theorem` | Repaired exact `N*` formula (`erratum_nodeCountFormula_counterexample`) |
| Appendix A `sec:examples` | `Examples.lean` (`constMul_*`, `fib_*`, `ex1203_*`) | Repaired A.2/A.3 `s`-shifts; verified TikZ trees & root bounds |
| Appendix B `alg:zn`, `alg:znfast`, `alg:nz`, `alg:nzfast` | `zeckToNum`, `zeckToNumFast`, `numToZeck`, `numToZeckFast` | Repaired `j = -1` initial case (`erratum_algNz_counterexample`) |
