# Rook Theory of the Etzion–Silberstein Conjecture (`arXiv:2209.05114`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Anina Gruica** and **Alberto Ravagnani**, *"Rook Theory of the
Etzion-Silberstein Conjecture"*, `arXiv:2209.05114` (*Algebraic Combinatorics*, DOI:
`10.5802/alco.337`).

## Scope

Every definition, proposition, lemma, theorem, corollary, concrete example, and benchmark table row
in `main.tex` is formalized inside `namespace
Papers.arxiv_2209_05114` (exported via `Papers/arxiv-2209.05114.lean`) and verified under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorems. The open Etzion–Silberstein conjecture itself (Conjecture 1.7, `main.tex:433–436`)
is stated as the proposition `RankMetric.EtzionSilbersteinBoardConjecture : Prop` in
`PaperLib/InformationTheory/Coding/FerrersRank.lean` (never assumed as an axiom), while all
constructive, asymptotic, combinatorial-existence, and enumerative results of the paper are proved
unconditionally under standard Lean axioms. Minor boundary discrepancies identified in `main.tex`
are documented with explicit counterexamples and sharp amended theorems in
`## Formalization Notes`.

## Shared Foundations (`PaperLib/`)

- `PaperLib/Combinatorics/Enumerative/QRook.lean`: top-right-aligned Ferrers boards
  `Combinatorics.FerrersBoard`, non-attacking rook placements, rook inversion statistic `rookInv`,
  and Garsia–Remmel $q$-rook polynomials `qRookPoly` with column-deletion recursion.
- `PaperLib/Combinatorics/Enumerative/HaglundRank.lean`: board-supported matrix spaces
  `FerrersBoard.supportedMatrices`, Haglund's matrix-rank connection (`eval_haglundRankPoly_eq_card_rank`),
  ball polynomials `haglundBallPoly`, and degree–trailing-degree duality.
- `PaperLib/InformationTheory/Coding/ReedSolomon.lean` &
  `PaperLib/InformationTheory/Coding/ExtendedReedSolomon.lean`: Reed–Solomon codes
  `TauCeti.reedSolomonCode`, singly extended Reed–Solomon codes `TauCeti.extendedReedSolomonCode`,
  and MDS optimality up to length $|F| + 1$.
- `PaperLib/InformationTheory/Coding/FerrersRank.lean`: proper Ferrers diagrams
  `FerrersBoard.IsProper`, `FerrersDiagram`, the Etzion–Silberstein bound `etzionSilbersteinBound`,
  rank-metric Ferrers spaces `RankMetric.IsFerrersRankSpace`, the upper bound
  `RankMetric.finrank_le_etzionSilbersteinBound`, and `RankMetric.EtzionSilbersteinBoardConjecture`.

## Paper Module Map (`Papers/arxiv-2209.05114/`)

| Module | Paper Section(s) | Main Formalized Content |
|:--- |:--- |:--- |
| `Basic.lean` | §1–§2 (`main.tex:300–553`) | Matrix support `supportFinset`, `[1,3,3,4,5,5]` & `[1,3,3,4,6,6]` benchmarks, matrix-board diagonals `boardDiag`, `diagCells`, `diagCard` |
| `MDSConstructible.lean` | §2 (`main.tex:572–606`, `970–1035`) | `IsMDSConstructibleOrig`, `IsMDSConstructible`, diagonal lower bound on `κ(B, d)`, symmetric `(m + n - 1)`-diagonal equivalence |
| `DiagonalConstruction.lean` | §2 (`main.tex:559–587`) | Active diagonals `activeDiags`, diagonal linear embedding `diagCodeSpace`, MDS-constructible optimality `etzionSilbersteinConjectureAt_of_isMDSConstructible` |
| `MDSConstructedSpaces.lean` | §4 (`main.tex:1391–1408`) | `mdsConstructedSpaces` (`MC(B, d)`), field-isomorphism invariance, Gaussian-binomial product upper bound `natCard_mdsConstructedSpaces_le` |
| `BallDegrees.lean` | §2–§3 (`main.tex:645–735`, `1161–1188`) | `trailingDegBot`, `[1,3,3,4,5]` rook benchmark, `[1,1,3]` degree counterexamples, `κ(B, r) ≥ 1 ↔ qRookPoly B r ≠ 0`, `(q - 1) ∣ B_q(B, r) - 1` |
| `RookDeletion.lean` | §2 (`main.tex:753–870`) | Row-shrunk column deletion `dropLastColProper`, rook/Haglund/κ invariance, diagonal monotonicity & truncation claims |
| `RookTrailingDegree.lean` | §2 (`main.tex:743–965`, `1041–1048`) | Technical diagonal recursion, closed trailing-degree formula `natTrailingDegree_qRookPoly_eq_sum_diagCard_sub`, rook characterization `isMDSConstructible_iff_etzionSilbersteinBound_eq_natTrailingDegree` |
| `PrimePowDensity.lean` | §3 (`main.tex:1071–1102`) | `PrimePow`, `PrimePowField`, Ferrers rank-space counts and density `ferrersRankDensityAt`, low-rank projective line asymptotics |
| `SubspaceMoments.lean` | §3 (`main.tex:1147–1199`) | First- and second-moment bounds on low-rank lines in Grassmannians, polynomial-ball asymptotic trichotomy, `2 × 2` benchmark (`→ 1 / 2`) |
| `TwoRowThreshold.lean` | §3 (`main.tex:1220–1223`) | Eigenvalue-free endomorphism bijection and inclusion-exclusion limit `∑_{j=0}^m (-1)^j / j! ∈ [1 / 3, 1 / 2]` on `FerrersBoard.full 2 m` for all `2 ≤ m` |
| `Asymptotics.lean` | §3–§4 (`main.tex:1118–1249`, `1412–1437`) | Rook-trailing-degree trichotomy, `δ_q(B, κ, d) → 1 ↔ IsMDSConstructible B d`, combinatorial large-`q` optimality, rectangular MRD sparseness (`3 ≤ min n m`), `O(q^{-κ(|B| - κ - d + 1)})` sparseness of `MC(B, d)` |
| `Existence.lean` | §4 (`main.tex:1273–1384`) | Combinatorial lower bound `existenceLowerBound`, `[2,3,3,3,4,5]` over `𝔽_3`, and all 5 parameter rows of the existence table over `𝔽_2`, `𝔽_3`, `𝔽_4`, `𝔽_5` |
| `GridPaths.lean` | §5 (`main.tex:1449–1468`) | Down-and-right `gridPaths`, bijection `properFerrersBoardsEquivGridPaths`, binomial count `(m + n - 2).choose (n - 1)` |
| `GeneralizedDyckPaths.lean` | §5 (`main.tex:1469–1545`) | `IsGeneralizedDyckPath`, `generalizedDyckPaths`, bijection with `strictBallotWords`, closed formula `(m + 1 - n) * (m + n - 2).choose (n - 1) / m`, Catalan diagonal count, `RRDRDRRD` benchmark |
| `CountingRankTwo.lean` | §5 (`main.tex:1516–1563`) | Transposition symmetry `mdsConstructibleTransposeEquiv`, `d = 2` column-height characterization, closed count `card_mdsConstructible_two` |
| `CountingRankThree.lean` | §5 (`main.tex:1575–1620`) | Square `d = 2 → d = 3` chain for `3 ≤ n` (with `n = 2` counterexample and non-square/`d = 4` failure witnesses), closed square `d = 3` formula `catalan (n - 1) + 2 * catalan (n - 2)` |

## Formalization Notes

**Paper**: Anina Gruica and Alberto Ravagnani, *"Rook Theory of the Etzion-Silberstein
Conjecture"*, `arXiv:2209.05114` (*Algebraic Combinatorics*, DOI: `10.5802/alco.337`).

This document records minor boundary and typographical discrepancies identified in
`main.tex` (`arXiv:2209.05114`) during formalization, together with
explicit counterexamples on proper Ferrers diagrams and the corresponding amended statements
verified in Lean 4. None of these items affect the main theorems of the paper.

---

### 1. Rightmost Column Height Identity $c_m = m$ vs. $c_m = n$ (`main.tex:308`)

- **Source location**: `main.tex`, line 308 (Definition 1.1):
  *"By the definition of Ferrers diagram, we have $1 \le c_1 \le c_2 \le \dots \le c_m = m$."*
- **Mathematical analysis**: For an $n \times m$ Ferrers diagram $\mathcal{F} \subseteq [n] \times
  [m]$, column $m$ consists of cells $(i, m)$ with $1 \le i \le n$. Because $(n, m) \in \mathcal{F}$
  and $\mathcal{F}$ is top-aligned, column $m$ has height $c_m = n$ rather than $m$. On the
  $5 \times 6$ Ferrers diagram $\mathcal{F} = [1, 3, 3, 4, 5, 5]$ of Figure 1 (`main.tex:314–353`),
  $c_6 = 5 \ne 6$.
- **Lean counterexample** (`Papers/arxiv-2209.05114/Basic.lean`):
  - `Papers.arxiv_2209_05114.instIsProperFigOneBoard`
  - `Papers.arxiv_2209_05114.figOneBoard_colHeight_last_eq_row`
  - `Papers.arxiv_2209_05114.figOneBoard_colHeight_last_ne_col`
- **Amended statement** (`PaperLib/InformationTheory/Coding/FerrersRank.lean`):
  Every proper $n \times m$ Ferrers diagram satisfies $1 \le c_1 \le \dots \le c_m = n$:
  - `Combinatorics.FerrersBoard.IsProper.colHeight_pos`,
    `Combinatorics.FerrersBoard.colHeight_mono`,
    `Combinatorics.FerrersBoard.IsProper.colHeight_last`, and
    `Combinatorics.FerrersBoard.isProper_iff_colHeight`.

---

### 2. Optimal Dimension on $[1, 3, 3, 4, 5, 5]$ at $d = 4$ (`main.tex:420–424`)

- **Source location**: `main.tex`, lines 420–424 (Example 1.6):
  *"Let $\mathcal{F} = [1, 3, 3, 4, 5, 5]$ be the Ferrers diagram of Figure 1. Then an
  $[\mathcal{F}, 4]_q$-space is optimal if its dimension is $7$, where the minimum in (1.1) can be
  attained by deleting the top row and the 2 rightmost columns."*
- **Mathematical analysis**: On the $5 \times 6$ diagram $\mathcal{F} = [1, 3, 3, 4, 5, 5]$ at
  $d = 4$, deleting $j = 1$ top row and $2$ rightmost columns leaves $\kappa_1(\mathcal{F}, 4) =
  0 + 2 + 2 + 3 = 7$, whereas deleting $j = 3$ top rows and $0$ columns leaves
  $\kappa_3(\mathcal{F}, 4) = 0 + 0 + 0 + 1 + 2 + 2 = 5 < 7$. Thus $\kappa(\mathcal{F}, 4) = 5$,
  and by the Etzion–Silberstein upper bound (Theorem 1.5), no $[\mathcal{F}, 4]$-space
  over any field has dimension $7$. As suggested by the label of Figure 1, on the
  $6 \times 6$ diagram $[1, 3, 3, 4, 6, 6]$ one indeed has $\kappa_3 = 7$ and $\kappa = 7$.
- **Lean counterexample** (`Papers/arxiv-2209.05114/Basic.lean`):
  - `Papers.arxiv_2209_05114.figOneBoard_kappaAt_four_one`
  - `Papers.arxiv_2209_05114.figOneBoard_kappaAt_four_three`
  - `Papers.arxiv_2209_05114.figOneBoard_etzionSilbersteinBound_four`
  - `Papers.arxiv_2209_05114.not_exists_isFerrersRankSpace_figOneBoard_finrank_seven`
- **Amended statements** (`Papers/arxiv-2209.05114/Basic.lean`):
  - `Papers.arxiv_2209_05114.figOneBoard_etzionSilbersteinBound_four` ($\kappa([1,3,3,4,5,5], 4) = 5$)
  - `Papers.arxiv_2209_05114.figOneRepairedBoard_kappaAt_four_one` and
    `Papers.arxiv_2209_05114.figOneRepairedBoard_etzionSilbersteinBound_four`
    ($\kappa([1,3,3,4,6,6], 4) = 7$).

---

### 3. Non-Vanishing Hypothesis in Haglund Rank Degree Duality (Theorem 2.13, `main.tex:711–716`)

- **Source location**: `main.tex`, lines 711–716 (Theorem 2.13):
  *"Let $\mathcal{F}$ be an $n \times m$ Ferrers diagram and let $r \ge 0$ be an integer. Then
  $P_q(\mathcal{F}, r)$ is a polynomial in $q$ whose degree satisfies $\deg(P_q(\mathcal{F}, r)) +
  \tau(\mathcal{F}, r) = |\mathcal{F}|$."*
- **Mathematical analysis**: Under the paper's convention (`main.tex:645` and `main.tex:949`) that
  the zero polynomial has degree $-\infty$ and trailing degree $-\infty$, whenever
  $\mathrm{NAR}(\mathcal{F}, r) = \emptyset$ (equivalently $R_q(\mathcal{F}, r) = 0$) both
  $P_q(\mathcal{F}, r) = 0$ and $R_q(\mathcal{F}, r) = 0$. On the proper $3 \times 3$ Ferrers
  diagram $\mathcal{F} = [1, 1, 3]$ ($|\mathcal{F}| = 5$) at $r = 3 \le \min\{3, 3\}$, columns $1$
  and $2$ share only row $1$, so $\mathrm{NAR}(\mathcal{F}, 3) = \emptyset$ and
  $\deg(P_q(\mathcal{F}, 3)) + \tau(\mathcal{F}, 3) = (-\infty) + (-\infty) = -\infty \ne 5$ (and
  in `ℕ`-valued `natDegree`/`natTrailingDegree`, $0 + 0 = 0 \ne 5$). The cited reference
  (Gluesing-Luerssen and Ravagnani, Proposition 7.11) includes $\mathrm{NAR}(\mathcal{F}, r) \ne
  \emptyset$.
- **Lean counterexample** (`Papers/arxiv-2209.05114/BallDegrees.lean`):
  - `Papers.arxiv_2209_05114.instIsProperBoard113`
  - `Papers.arxiv_2209_05114.not_natDegree_haglundRankPoly_add_eq_board113`
- **Amended statements** (`PaperLib/Combinatorics/Enumerative/HaglundRank.lean` and
  `Papers/arxiv-2209.05114/BallDegrees.lean`):
  Under `qRookPoly B r ≠ 0`, the identity holds in both `ℕ` and `WithBot ℕ`:
  - `Combinatorics.natDegree_haglundRankPoly_add_natTrailingDegree_qRookPoly`
  - `Papers.arxiv_2209_05114.degree_haglundRankPoly_add_trailingDegBot_qRookPoly` and
    `Papers.arxiv_2209_05114.degree_haglundRankPoly_add_trailingDegBot_eq_iff`.

---

### 4. Intermediate Claims B (`main.tex:782–792`) and C (`main.tex:830–832`) in Lemma 2.16

- **Source location**: `main.tex`, lines 782–792 (Claim B)
  and lines 830–832 (Claim C), inside the proof of Lemma 2.16.
- **Mathematical analysis**:
  1. Claim B writes $\sum_{i=1}^{m+n-1} \min\{r, |D_i \cap \mathcal{F}|\} =
     \sum_{i=1}^{c_{m-1}+m-1} \min\{r, |D_i \cap \mathcal{F}|\}$ on $\mathcal{F}$ by asserting
     $|D_i \cap \mathcal{F}| = 0$ for $i \ge c_{m-1} + m$. While the deleted board $\mathcal{F}'$
     vanishes on diagonals $j > c_{m-1} + m - 2$, on $\mathcal{F}$ itself column $m$ reaches row
     $n$: for the $5 \times 2$ diagram $\mathcal{F} = [1, 5]$ at $r = 1$, $c_1 + m - 1 = 2$, yet
     $(5, 2) \in D_5 \cap \mathcal{F}$ and $\sum_{i=1}^6 \min\{1, |D_i \cap \mathcal{F}|\} = 5 \ne
     2$.
  2. Claim C writes that for $r < \min\{n, m\}$, if $r \le i < \min\{n, m\}$ and
     $|D_i \cap \mathcal{F}| \le r$, then $|D_{i+1} \cap \mathcal{F}| \le r$. At the boundary
     $i = r$, $|D_r| = r$, so $|D_r \cap \mathcal{F}| \le r$ does not force $D_r \setminus
     \mathcal{F} \ne \emptyset$: on the $3 \times 3$ full diagram $[3, 3, 3]$ with $r = i = 1$,
     $|D_1 \cap \mathcal{F}| = 1 \le 1$ while $|D_2 \cap \mathcal{F}| = 2 > 1$. (In Claim D,
     Claim C is only needed at $i = i_s > r$.)
- **Lean counterexamples** (`Papers/arxiv-2209.05114/RookDeletion.lean`):
  - `Papers.arxiv_2209_05114.sum_min_diagCard_ne_colHeight_trunc_board15`
  - `Papers.arxiv_2209_05114.not_diagCard_succ_le_full_three_at_one`
- **Amended statements** (`Papers/arxiv-2209.05114/RookDeletion.lean` and
  `Papers/arxiv-2209.05114/RookTrailingDegree.lean`):
  - `Papers.arxiv_2209_05114.sum_min_diagCard_eq_sum_max` and
    `Papers.arxiv_2209_05114.diagCard_dropLastColProper_eq_zero_of_gt`
  - `Papers.arxiv_2209_05114.diagCard_succ_le_of_lt_min` (for $r < i < \min\{n, m\}$), establishing
    the unmodified statements of Lemma 2.16
    (`Papers.arxiv_2209_05114.sum_min_diagCard_eq_max_dropLastColProper`) and Theorem 2.15
    (`Papers.arxiv_2209_05114.natTrailingDegree_qRookPoly_eq_sum_diagCard_sub`).

---

### 5. Non-Vanishing Hypothesis in Ball Degree Identity (Corollary 3.8, `main.tex:1177–1181`)

- **Source location**: `main.tex`, lines 1177–1181 (Corollary 3.8):
  *"Let $\mathcal{F}$ be an $n \times m$ Ferrers diagram and let $r \ge 0$ be an integer. Then
  $P_q(\mathcal{F}, r)$ and $\bm{b}_q(\mathcal{F}, r)$ are polynomials in $q$ of the same degree.
  In particular, $\tau(\mathcal{F}, r) = |\mathcal{F}| - \deg(\bm{b}_q(\mathcal{F}, r))$."*
- **Mathematical analysis**: When $R_q(\mathcal{F}, r) = 0$, $P_q(\mathcal{F}, r) = 0$ whereas
  $\bm{b}_q(\mathcal{F}, r) = \sum_{i=0}^r P_q(\mathcal{F}, i) \ge P_q(\mathcal{F}, 0) = 1$ is
  nonzero. On $\mathcal{F} = [1, 1, 3]$ ($3 \times 3$) at $r = 3$, $P_q(\mathcal{F}, 3) = 0$ while
  $\bm{b}_q(\mathcal{F}, 3) = q^5$ has degree $5$. (In Theorem 3.6, Corollary 3.8 is applied at
  $r = d - 1$ under $\kappa(\mathcal{F}, d) \ge 1$, which implies $R_q(\mathcal{F}, d - 1) \ne 0$.)
- **Lean counterexample** (`Papers/arxiv-2209.05114/BallDegrees.lean`):
  - `Papers.arxiv_2209_05114.not_natDegree_haglundBallPoly_add_eq_board113`
- **Amended statements** (`Papers/arxiv-2209.05114/BallDegrees.lean`):
  Under `qRookPoly B r ≠ 0`:
  - `Papers.arxiv_2209_05114.degree_haglundBallPoly_eq_degree_haglundRankPoly`
  - `Papers.arxiv_2209_05114.natDegree_haglundBallPoly_eq_natDegree_haglundRankPoly`
  - `Papers.arxiv_2209_05114.natTrailingDegree_qRookPoly_eq_card_sub_natDegree_haglundBallPoly`.

---

### 6. Boundary $n = 2$ in Rectangular MRD-Sparseness Remark (`main.tex:1207–1210`)

- **Source location**: `main.tex`, lines 1207–1210 (Remark 3.9):
  *"In the special case where $\mathcal{F} = [m, \dots, m]$ is an $n \times m$ Ferrers diagram,
  the optimal $[\mathcal{F}, d]_q$-spaces correspond exactly to $n \times m$ MRD codes of minimum
  distance $d$. Note that for $n \ge 2$ we always have $m(n - d + 1) = \kappa(\mathcal{F}, d) \ge
  \sum_{i=1}^{m+n-1} \max\{0, |D_i \cap \mathcal{F}| - d + 1\} + 2 = (m - d + 1)(n - d + 1) + 2$."*
- **Mathematical analysis**: For $n \le m$ and $2 \le d \le n$, subtracting
  $(m - d + 1)(n - d + 1)$ from $m(n - d + 1)$ gives $(d - 1)(n - d + 1)$. At $n = 2$ and $d = 2$
  (for every $m \ge 2$), $(d - 1)(n - d + 1) = 1 < 2$, so $\kappa(\mathcal{F}, 2) = m < (m - 1) + 2
  = m + 1$; indeed, as noted immediately below in `main.tex:1220–1223`, $2 \times m$ MRD codes of
  minimum rank $2$ have positive limiting density $\sum_{j=0}^m (-1)^j / j! \ge 1 / 3$ and are not
  sparse. The inequality and resulting MRD sparseness hold for all $3 \le \min\{n, m\}$ and
  $2 \le d \le \min\{n, m\}$.
- **Lean counterexample** (`Papers/arxiv-2209.05114/Asymptotics.lean`):
  - `Papers.arxiv_2209_05114.not_etzionSilbersteinBound_full_ge_add_two_two_row`
- **Amended statements** (`Papers/arxiv-2209.05114/Asymptotics.lean`):
  - `Papers.arxiv_2209_05114.etzionSilbersteinBound_full_ge_natTrailingDegree_add_two` and
    `Papers.arxiv_2209_05114.tendsto_ferrersRankDensityAt_full_zero`.

---

### 7. Lower Bound $n \ge 3$ in Square MDS-Constructibility Chain (Corollary 5.8, `main.tex:1575–1577`)

- **Source location**: `main.tex`, lines 1575–1577 (Corollary 5.8):
  *"If $\mathcal{F}$ is an $n \times n$ Ferrers diagram such that $(\mathcal{F}, 2)$ is
  MDS-constructible, then also $(\mathcal{F}, 3)$ is MDS-constructible."*
- **Mathematical analysis**: By Definition 2.20 (`main.tex:1032–1035`), MDS-constructibility
  of $(\mathcal{F}, d)$ requires $1 \le d \le \min\{n, m\}$. At $n = 2$ on the proper $2 \times 2$
  Ferrers diagram $\mathcal{F} = [1, 2]$, $(\mathcal{F}, 2)$ is MDS-constructible whereas $d = 3 >
  2$ lies outside the valid rank range (note that Corollary 5.10 immediately below on
  `main.tex:1591` explicitly assumes $n \ge 3$).
- **Lean counterexample** (`Papers/arxiv-2209.05114/CountingRankThree.lean`):
  - `Papers.arxiv_2209_05114.not_isMDSConstructible_three_squareTwoStaircaseBoard` and
    `Papers.arxiv_2209_05114.not_forall_isMDSConstructible_three_of_two`
- **Amended statement** (`Papers/arxiv-2209.05114/CountingRankThree.lean`):
  - `Papers.arxiv_2209_05114.isMDSConstructible_three_of_two` (for $3 \le n$).

## Source & Attribution

- **Title**: *Rook Theory of the Etzion-Silberstein Conjecture*
- **Author(s)**: Anina Gruica, Alberto Ravagnani
- **Copyright**: Copyright © 2022 Anina Gruica, Alberto Ravagnani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.05114 (`arXiv:2209.05114v1`); DOI: https://doi.org/10.5802/alco.337; *Algebraic Combinatorics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
