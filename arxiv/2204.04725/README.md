# `arxiv-2204.04725`: The Hausdorff and Packing Measure of Some Digital Expansions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Ingebretson, *The Hausdorff and packing measure of some digital
expansions* (`arXiv:2204.04725`), verifying all compiled definitions, intermediate propositions and
lemmas, and Theorem 1 under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Formalization notes for Daniel Ingebretson, *The Hausdorff and packing measure of some digital
expansions* (`arXiv:2204.04725`, DOI: `10.4064/aa220124-25-11`, `main.tex`).

### Note

#### 1. Proposition 3.6 (, `main.tex`, lines 372–375 and proof line 406)

- **Compiled statement in `arXiv:2204.04725`**:
  > For $k \ge 1$ and $i \in \{0, \dots, k - 1\}$, if $U \in \mathfrak{C}_i^{(k)}$ is a union of
  > at least two clusters of type $(i, k)$, and $U'$ is a cluster of type $(i, k)$ that is
  > separated from $U$ by a gap of type $(i, k)$, then $d(U) \le d(U \cup U')$.
- **Mathematical issue**: The claim does not hold for $i \ge 1$. In the proof
  (`main.tex`, line 406), the inequality
  $|U \cup U'|^s \le |U|^s + |U'|^s$ is deduced from $s < 1$; however, when $i \ge 1$, the
  type-$(i, k)$ gap separating $U$ and $U'$ has strictly positive length $g(i, k) > 0$, so
  $|U \cup U'| = |U| + |U'| + g(i, k) > |U| + |U'|$. Consequently, $|U \cup U'|^s$ can exceed
  $|U|^s + |U'|^s$ (indeed $p |U \cup U'|^s$ can exceed $\lambda^{-1}|U|^s + p|U'|^s$), and
  $d(U \cup U')$ can be strictly smaller than $d(U)$.
- **Genuine-carrier counterexample** (verified in
  `Papers.arxiv_2204_04725.not_digitDensity_le_union_adjacent_cluster`,
  `Papers/arxiv_2204_04725/HausdorffMeasure.lean`):
  Take $n = 12$, $l = 13$, $k = 2$, $i = 1$,
  $U = C([0]) \cup C([1]) \in \mathfrak{C}_1^{(2)}$ (a consecutive union of $p = 2$ clusters of
  type $(1, 2)$), and $U' = C([2])$ (a cluster of type $(1, 2)$ separated from $U$ by the
  type-$(1, 2)$ gap $(25/169, 26/169)$). Then
  $|U| = 25/169$, $|U \cup U'| = 38/169$, $\mu(U) = 2/12$, $\mu(U \cup U') = 3/12$, and since
  $12^{32} > 13^{31}$ and $(38/25)^{31} > (3/2)^{32}$, one has $s = \log 12 / \log 13 > 31/32$
  and $(38/25)^s > 3/2$, giving
  \[
    d(U \cup U') = \frac{3/12}{(38/169)^s} < \frac{2/12}{(25/169)^s} = d(U).
  \]
- **Valid special case and adjusted formulation**:
  - For $i = 0$, the type-$(0, k)$ gap has zero length, so $|U \cup U'| = |U| + |U'|$ and
    Proposition 3.6 holds (`Papers.arxiv_2204_04725.digitDensity_le_union_adjacent_zero_cluster`).
  - For all $i \in \{0, \dots, k - 1\}$, replacing single-cluster adjunction with full
    **cluster-boundary rounding** (`Papers.arxiv_2204_04725.exists_consecutiveClusterUnion_succ_le_digitDensity`)
    repairs the induction in Proposition 3.1: for any $U \in \mathfrak{C}_i^{(k)}$, varying the
    number $t$ of type-$(i, k)$ clusters inside a partially filled parent type-$(i + 1, k)$ cluster
    makes both $\mu(U_t)$ and $|U_t|$ affine in $t$, so concavity of $t \mapsto t^s$ ($0 < s < 1$)
    forces $d(U_t)$ to be quasiconvex and bounded above by the maximum at the two boundary values
    ($t = 0$, dropping the partial parent and its adjacent higher-type gap, and $t = n$, filling
    the parent cluster completely). Rounding first the right boundary and then the left boundary
    produces $W \in \mathfrak{C}_{i + 1}^{(k)}$ with $d(U) \le d(W)$, yielding Proposition 3.1
    (`Papers.arxiv_2204_04725.maxBasicDensity_eq_digitDensity_levelUnion`) and Theorem 1
    (`Papers.arxiv_2204_04725.exactMeasures_digitCantorSet`) without loss.

## Source & Attribution

- **Title**: *The Hausdorff and packing measure of some digital expansions* (titled *The Hausdorff
  and packing measure of some decimal expansions* in the preprint LaTeX source)
- **Author(s)**: Daniel Ingebretson
- **Copyright**: Copyright © 2022 Daniel Ingebretson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.04725 (`arXiv:2204.04725v2`); DOI:
  https://doi.org/10.4064/aa220124-25-11; Acta Arithmetica
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Main Results

For integers $2 \le n < l$, let $C(n, l) \subseteq [0, 1]$ be the set of real numbers admitting a
base-$l$ expansion with digits in $\{0, 1, \dots, n - 1\}$ (`digitCantorSet n l`), and let
$s(n, l) = \log n / \log l$ (`digitDim n l`). The main theorem
`Papers.arxiv_2204_04725.exactMeasures_digitCantorSet` establishes under standard Lean axioms:

- $\mathcal{H}^{s(n, l)}(C(n, l)) = \bigl(\frac{n - 1}{l - 1}\bigr)^{s(n, l)}$
  (`hausdorffMeasure_digitCantorSet_eq`),
- $\mathcal{P}^{s(n, l)}(C(n, l)) = 2^{s(n, l)}$
  (`packingMeasure_digitCantorSet_eq`),
- $\dim_H(C(n, l)) = \dim_P(C(n, l)) = s(n, l)$ and $\mathcal{L}^1(C(n, l)) = 0$
  (`dimH_digitCantorSet`, `packingDim_digitCantorSet`, `volume_digitCantorSet`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2204_04725/Defs.lean` | Base-$l$ IFS `digitIFS`, similarity dimension `digitDim`, right endpoint `digitSup`, basic intervals, level-$k$ approximations `levelUnion`, and `digitCantorSet`. |
| `Papers/arxiv_2204_04725/Basic.lean` | Self-similar probability measure `digitMeasure`, density `digitDensity`, finite-word blow-up and reflection invariance, `maximalIntervalDensity`, `maxBasicDensity`, and `minimalCenteredDensity`. |
| `Papers/arxiv_2204_04725/SelfSimilarDensity.lean` | General Section 2 Hausdorff and packing density identities (`d_max⁻¹`, `d_mc⁻¹`), Marion's basic-union approximation theorem, Feng's centered-density relation, and Hausdorff/packing dimensions of $C(n, l)$. |
| `Papers/arxiv_2204_04725/ClustersAndGaps.lean` | Base-$n$ lexicographic word indexing, clusters of type $(i, k)$, connected components of $[0, 1] \setminus O_k$, Lemma 3.4 (gap lengths), and Lemma 3.5 (cluster diameters). |
| `Papers/arxiv_2204_04725/HausdorffMeasure.lean` | Consecutive cluster unions $\mathfrak{C}_i^{(k)}$, compiling counterexample to Proposition 3.6 for $i \ge 1$ (`not_digitDensity_le_union_adjacent_cluster`), valid $i = 0$ case, sharp cluster-boundary rounding theorem, and Proposition 3.1 ($\max_{\mathfrak{B}_k} d = d(O_k)$). |
| `Papers/arxiv_2204_04725/PackingMeasure.lean` | Blow-up reduction for centered intervals, explicit witness $[r - l^{-1}, r + l^{-1}]$, Lemma 4.1 (`one_le_digitDensity_Icc_zero_and_digitSup`), and Corollary 4.2 ($d_{\mathrm{mc}} = 2^{-s(n, l)}$). |
| `Papers/arxiv_2204_04725/ExactMeasures.lean` | Theorem 1 (`exactMeasures_digitCantorSet`) and concrete witnesses for $C(2, 3)$ and $C(3, 10)$. |
| `Papers/arxiv_2204_04725.lean` | Public umbrella module exporting all paper declarations. |

## Scope & Verification Notes

- All theorems in `Papers.arxiv_2204_04725` and all supporting `PaperLib` modules
  (`PaperLib.MeasureTheory.Geometric.HausdorffConvexDensity`,
  `PaperLib.MeasureTheory.Geometric.PackingDensity`) are proved under **standard Lean axioms**
  only (`propext`, `Classical.choice`, `Quot.sound`), with zero `megatheorem` axioms and zero
  conditional conjecture hypotheses.
- Proposition 3.6 in Section 3.2 of `arXiv:2204.04725` is false for
  $i \ge 1$; see `## Formalization Notes` and
  `not_digitDensity_le_union_adjacent_cluster`. Proposition 3.1 and
  Theorem 1 remain unconditionally true and are proved via cluster-boundary
  rounding (`exists_consecutiveClusterUnion_succ_le_digitDensity`).
