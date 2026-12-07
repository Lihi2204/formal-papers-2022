# Linear MSRD Codes with Various Matrix Sizes and Unrestricted Lengths (`arXiv:2206.02330v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hao Chen**, *"Linear MSRD codes with Various Matrix Sizes and Unrestricted
Lengths"* (`arXiv:2206.02330v3`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Source: Hao Chen, *"Linear MSRD codes with Various Matrix Sizes and Unrestricted Lengths"*,
`arXiv:2206.02330v3` (`main.tex`).

### 1. Theorem 3.1 (`main.tex`, lines 77–80): Intra-block Distance Range $1 \le d_1 \le n_j$ vs. $0 \le d_1 \le n_j - 1$

- **Compiled source statement**: In Section 3, Theorem 3.1 (`main.tex`, line 77), the minimum
  sum-rank distance decomposition is written as
  $$d_{sr} = \sum_{i=1}^{j-1} n_i + d_1 \quad \text{where } j \in \{1, \ldots, t\} \text{ and } 0 \le d_1 \le n_j - 1,$$
  with claimed code cardinality $q^{n_j (n_j - d_1 + 1) + \sum_{i = j+1}^t n_i^2}$ (`main.tex`,
  line 80).
- **Note**: In Section 1 (`main.tex`, line 44), the unique block decomposition of $d_{sr}$ in
  the sum-rank Singleton bound (Byrne–Gluesing-Luerssen–Ravagnani, Theorem III.2) is stated as
  $d_{sr} = \sum_{i=1}^{j-1} n_i + \delta + 1$ with $0 \le \delta \le n_j - 1$ and Singleton bound
  $q^{n_j (n_j - \delta) + \sum_{i = j+1}^t n_i^2}$, which corresponds to
  $d_1 = \delta + 1 \in \{1, \ldots, n_j\}$. Taking $d_1 = 0$ literally in Theorem 3.1 omits the
  $+1$ shift while retaining $+1$ inside $n_j - d_1 + 1$:
  - At $j = 1$ ($0$-indexed `j = 0`) and $d_1 = 0$, the claimed exponent
    $n_1 (n_1 - 0 + 1) + \sum_{i=2}^t n_i^2 = n_1^2 + n_1 + \sum_{i=2}^t n_i^2$ strictly exceeds
    the $\mathbb{F}_q$-dimension $\sum_{i=1}^t n_i^2$ of the entire ambient matrix space
    $\bigoplus_{i=1}^t \mathbb{F}_q^{n_i \times n_i}$. For example, over $\mathbb{F}_2$ (`ZMod 2`)
    with $t = 2$ and $(n_1, n_2) = (8, 2)$ ($8 > 2 > 0$, Hypothesis 1 vacuous at $j = 1$, and
    Hypothesis 2 satisfied via $8 \ge 2^2 = 4$), no code of cardinality $2^{76}$ exists inside the
    $68$-dimensional space $M_{8 \times 8}(\mathbb{F}_2) \times M_{2 \times 2}(\mathbb{F}_2)$.
  - Moreover, for $j \ge 2$, $d_1 = 0$ duplicates $j - 1$ with $d_1 = n_{j-1}$ so the
    representation $d_{sr} = \sum_{i=1}^{j-1} n_i + d_1$ is neither unique nor covers
    $d_{sr} = \sum_{i=1}^t n_i$.
- **Formalized counterexample and adjusted formulation**:
  - Counterexample on genuine finite-field matrix carriers:
    `Papers.arxiv_2206_02330.no_code_at_literal_d1_zero` in
    `Papers/arxiv_2206_02330/Main.lean`.
  - Amended Theorem 3.1 with $1 \le d_1 \le n_j$ (matching $d_1 = \delta + 1$ for
    $0 \le \delta \le n_j - 1$ in Section 1 line 44 and covering every $1 \le d_{sr} \le \sum_{i=1}^t n_i$
    uniquely): `Papers.arxiv_2206_02330.card_generalMSRDCode`,
    `Papers.arxiv_2206_02330.minSumRankDist_generalMSRDCode`,
    `Papers.arxiv_2206_02330.isMSRD_generalMSRDCode`, and
    `Papers.arxiv_2206_02330.theorem31_msrd_code` in `Papers/arxiv_2206_02330/General.lean`.

## Source & Attribution

- **Title**: *Linear MSRD codes with Various Matrix Sizes and Unrestricted Lengths*
- **Author(s)**: Hao Chen
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2206.02330 (`arXiv:2206.02330v3`); arXiv cs.IT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, construction, theorem, and corollary in `arXiv:2206.02330v3`
(Sections 1–4) is formalized and proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms, zero megatheorems, and zero external
conjecture hypotheses.

## Mathematical Summary & Module Map

The paper constructs explicit $\mathbb{F}_q$-linear maximum sum-rank distance (MSRD) codes over an
arbitrary finite field $\mathbb{F}_q$ in heterogeneous square matrix ambient spaces
$\bigoplus_{i=0}^{t-1} M_{n_i \times n_i}(\mathbb{F}_q)$ whenever $n_i \ge \sum_{s > i} n_s^2$ for
$0 \le i < t - 1$, attaining equality in the sum-rank Singleton bound for every prescribed minimum
sum-rank distance $1 \le d_{sr} \le \sum_{i=0}^{t-1} n_i$ without any upper bound on the block
count $t$ or total length $N = \sum_{i=0}^{t-1} n_i$ in terms of $q$.

| Module | Contents | Source correspondence |
|:--- |:--- |:--- |
| `PaperLib/InformationTheory/Coding/SumRankMetric.lean` | General sum-rank weight `SumRankMetric.sumRankWeight`, sum-rank metric `SumRankMetric.sumRankDist`, minimum sum-rank distance `SumRankMetric.minSumRankDist`, unique block decomposition `SumRankMetric.existsUnique_block_decomp`, sum-rank Singleton bound `SumRankMetric.finrank_le_sumRankSingletonDim`, and `SumRankMetric.IsMSRD` | Section 1 (`main.tex`, lines 30–45) |
| `Papers/arxiv_2206_02330/Defs.lean` | Degree-$n$ extension fields `extField F n`, $q$-polynomial matrix equivalence `qPolyMatrixLinearEquiv`, linearized degree-rank and monomial full-rank lemmas, and direct-sum subspace-slicing embeddings `subspaceSliceMap` | Sections 1–3 (`main.tex`, lines 42, 59–60, 65, 68, 83–86) |
| `Papers/arxiv_2206_02330/BlockTwo.lean` | Explicit two-block ($t = 2$, $n_1 \ge n_2^2$) linear MSRD code `blockTwoCode` and Theorem 2.1 (`finrank_blockTwoCode`, `card_blockTwoCode`, `minSumRankDist_blockTwoCode`, `isMSRD_blockTwoCode`) | Section 2, Theorem 2.1 (`main.tex`, lines 61–70) |
| `Papers/arxiv_2206_02330/General.lean` | Explicit multi-block linear MSRD code `generalMSRDCode` from coupled repetition subcodes and Theorem 3.1 (`finrank_generalMSRDCode`, `card_generalMSRDCode`, `minSumRankDist_generalMSRDCode`, `isMSRD_generalMSRDCode`, `theorem31_msrd_code`) | Section 3, Theorem 3.1 (`main.tex`, lines 77–93) |
| `Papers/arxiv_2206_02330/Main.lean` | Corollary 3.1 (`corollaryMSRDCode`, `minSumRankDist_corollaryMSRDCode`, `isMSRD_corollaryMSRDCode`, `corollary31_msrd_code`), boundary counterexample `no_code_at_literal_d1_zero`, and concrete three-block $\mathbb{F}_2$ MSRD witness `example_threeBlock_msrd_over_f2` ($n = (25, 4, 2)$, $N = 31$) | Section 3, Corollary 3.1 (`main.tex`, lines 98–99); `## Formalization Notes` |
| `Papers/arxiv_2206_02330.lean` | Public umbrella module re-exporting `Defs`, `BlockTwo`, `General`, and `Main` | Whole paper |

See `## Formalization Notes` for the boundary-index shift ($1 \le d_1 \le n_j$ vs. $0 \le d_1 \le n_j - 1$) in
Theorem 3.1 (`main.tex`, line 77) and its formal counterexample `no_code_at_literal_d1_zero`.
