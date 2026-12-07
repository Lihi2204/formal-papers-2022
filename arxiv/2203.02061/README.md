# Dyson's Crank and Unimodal Compositions (`arXiv:2203.02061v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of **Cristina Ballantine and Mircea Merca**, *Dyson's crank and unimodal compositions* (`arXiv:2203.02061v1`), proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or unproved hypotheses.

## Formalization Notes

Source: Cristina Ballantine and Mircea Merca, *Dyson's crank and unimodal compositions*, `arXiv:2203.02061v1` (`main.tex`).

Below we record three minor statement and typographical discrepancies noted during the Lean 4 formalization of `arXiv:2203.02061v1`, together with the amended formulations and counterexamples verified under standard Lean axioms inside `namespace Papers.arxiv_2203_02061`.

---

### 1. Boundary Equality Cases in the First Corollary After Theorem 1.2 (`main.tex` lines 232–238)

- **Source location**: Section 1, first corollary (`main.tex` lines 232–238, `arXiv:2203.02061v1`).
- **Printed statement**: For positive integers $k, n$ and $m \in \{0, 1, 2\}$,
  $$(-1)^k \left( C_m(n) - \sum_{j = 1 - k}^k (-1)^j u_m\big(n - j(3j - 1)/2\big) \right) \geqslant 0,$$
  *"with strict inequality if $n \geqslant k(3k + 1)/2$."*
- **Observation**: By Theorem 1.2, the left-hand side equals the Cauchy convolution $\sum_{j=0}^n C_m(j) M_k(n - j)$, where $M_k(r) = 0$ for $r < N_k := k(3k + 1)/2$ and $M_k(N_k) = M_k(N_k + 1) = 1$ (attained uniquely by $((k+1)^k, k-1, \dots, 1)$ at $N_k$, and $(k+2, (k+1)^{k-1}, k-1, \dots, 1)$ at $N_k + 1$).
  - The non-strict inequality $\geqslant 0$ holds unconditionally for all $k, n \geqslant 1$ and $m \in \{0, 1, 2\}$ (including $m = 2$, where $C_2(1) = -1$ is compensated by the monotonicity $M_k(n) \geqslant M_k(n - 1)$).
  - When $m = 1$, strict inequality $> 0$ holds for every $n \geqslant N_k$ because $C_1(0) = 1$.
  - When $m = 0$ and $n = N_k$, every term in $\sum_{j=0}^{N_k} C_0(j) M_k(N_k - j)$ vanishes because $C_0(0) = 0$ (the empty partition of $0$ has crank $0$) and $M_k(N_k - j) = 0$ for $j \geqslant 1$; for instance, at $(m, k, n) = (0, 1, 2)$ the expression equals $0$.
  - When $m = 2$ and $n = N_k + 1$, we have $C_2(0) M_k(N_k + 1) + C_2(1) M_k(N_k) = 1 \cdot 1 + (-1) \cdot 1 = 0$ and $M_k(N_k + 1 - j) = 0$ for $j \geqslant 2$, so the convolution again equals $0$; for instance, at $(m, k, n) = (2, 1, 3)$ the expression equals $0$.
- **Amended statement & Lean declarations** (`TruncatedCrank.lean`, `AndrewsMercaBounds.lean`):
  - Non-strict inequality for all $k, n \geqslant 1$ and $m \in \{0, 1, 2\}$: `truncated_crank_andrews_merca_nonneg`.
  - Exact strict-inequality characterization for $n \geqslant N_k$: `truncated_crank_andrews_merca_pos_iff` proves that strict positivity holds if and only if $(m = 0 \to N_k < n) \land (m = 2 \to n \neq N_k + 1)$.
  - Verified boundary counterexamples for all $k \geqslant 1$: `corollary_one_three_strict_boundary_counterexamples` (and `convCrankAM_zero_threshold`, `convCrankAM_two_threshold_add_one`).

---

### 2. Subscript Slip in Definition 3 (`main.tex` lines 374, 377)

- **Source location**: Section 3, Definition 3 and the following sentence (`main.tex` lines 374, 377, `arXiv:2203.02061v1`).
- **Printed statement**: *"Let $\pi = (\pi_1, \pi_2, \pi_3)$ be a triple of partitions such that $\pi_1$ has distinct parts and $\pi_2$ and $\pi_3$ are unrestricted. Then the crank of $\pi$ is defined as $r(\pi) = \ell(\pi_2) - \ell(\pi_2)$."* (Line 377 similarly writes $\pi = (\pi_1, \pi_2, \pi_2)$ before $|\pi_1| + |\pi_2| + |\pi_3| = n$.)
- **Observation**: This is a purely typographical subscript repetition for Garvan's vector crank $r(\pi) = \ell(\pi_2) - \ell(\pi_3)$ on triples $\pi = (\pi_1, \pi_2, \pi_3)$, which the paper itself uses explicitly in Section 5 (`main.tex` line 499: $\ell(\pi_2) - \ell(\pi_3) = k$). Under $\ell(\pi_2) - \ell(\pi_2) \equiv 0$, the weighted count at $k = 2, n = 2$ is $0$, whereas the partition $(2)$ of $2$ has crank $2$.
- **Amended definition & Lean declarations** (`Defs.lean`, `CrankGeneratingSeries.lean`):
  - `VectorPartition` and `vectorCrank` formalize $\pi = (\pi_1, \pi_2, \pi_3)$ and $r(\pi) = \ell(\pi_2) - \ell(\pi_3)$.
  - Verified counterexample to the literal $\ell(\pi_2) - \ell(\pi_2)$ reading at $(k, n) = (2, 2)$: `vectorCrank_typo_counterexample`.

---

### 3. Sign and Pentagonal-Shift Slip in Remark 2 (`main.tex` line 574, Eq. )

- **Source location**: Section 6, Remark 2 (`main.tex` line 574, Eq. , `arXiv:2203.02061v1`).
- **Printed statement**: For $k, n \geqslant 1$,
  $$(-1)^k \sum_{j = 1 - k}^k (-1)^j p\big(n - j(3j + 1)/2\big) = M_k(n).$$
- **Observation**: Extracting the coefficient of $q^n$ ($n \geqslant 1$) in Theorem 3.1 (, Eq. : $(-1)^{k-1} (q; q)_\infty^{-1} \sum_{j = 1 - k}^k (-1)^j q^{j(3j - 1)/2} = (-1)^{k-1} + \sum_{n=0}^\infty M_k(n) q^n$) gives the prefactor $(-1)^{k-1}$ and pentagonal shift $j(3j - 1)/2$ on $j \in [1 - k, k]$ (or equivalently, under $j \mapsto -j$, the prefactor $(-1)^{k-1}$ and shift $j(3j + 1)/2$ on $j \in [-k, k - 1]$). At $k = 1, n = 1$, the printed formula evaluates to $(-1)^1 (p(1) - p(-1)) = -1$, whereas $M_1(1) = 0$ (and summing Eq.  with Eq.  at $k = 1, n = 1$ would give $-1 + 0 = -1 \neq 0 = p(-1)$ in Eq. ).
- **Amended statement & Lean declarations** (`TruncatedPentagonalSeries.lean`):
  - Amended identities for all $k, n \geqslant 1$: `andrews_merca_combinatorial_sum` ($(-1)^{k-1} \sum_{j = 1 - k}^k (-1)^j p(n - j(3j - 1)/2) = M_k(n)$) and `andrews_merca_combinatorial_sum_add` ($(-1)^{k-1} \sum_{j = -k}^{k - 1} (-1)^j p(n - j(3j + 1)/2) = M_k(n)$), which combine with `xia_zhao_truncated_pentagonal` to yield Eq.  (`andrewsMercaCount_add_xiaZhaoCount`).
  - Verified counterexample at $(k, n) = (1, 1)$: `remark_two_printed_formula_counterexample`.

## Source & Attribution

- **Title**: *Dyson's crank and unimodal compositions*
- **Author(s)**: Cristina Ballantine, Mircea Merca
- **Copyright**: Copyright © 2022 Cristina Ballantine, Mircea Merca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.02061 (`arXiv:2203.02061v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Structure

All declarations live inside `namespace Papers.arxiv_2203_02061` and are stated on Mathlib, TauCeti, and PaperLib shared carriers (`Composition n`, `IsUnimodalFin`, `IsModeOfFin`, `Nat.Partition n`, `Nat.Partition.conjugate`, `Nat.Partition.largestPart`, `Nat.Partition.smallestPart`, `Nat.Partition.partitionSeries`, `rectPartitions`, `pentagonal`, `PowerSeries.pentagonalSeries`, `QAnalogue.qPochhammer`, `QAnalogue.qBinom`, and `Int.extendZero`):

- **`Defs.lean`**: Definitions 1, 2, and 3 (`unimodalCount`, `partitionCrank`, `crankCount`, `andrewsMercaCount`, `xiaZhaoCount`, `VectorPartition`, `vectorCrank`, `weightedVectorCount`), formal power series (`unimodalSeries`, `crankSeries`, `andrewsMercaSeries`, `xiaZhaoSeries`), basic API lemmas, and concrete witnesses from the examples in Section 1 (`section_one_concrete_witnesses`).
- **`UnimodalIdentity.lean`**: Both the analytic $q$-series proof (`hasSum_unimodalSeries_zero`, `hasSum_unimodalSeries_of_pos`, `unimodalSeries_one_sub_two`, `unimodalCount_zero_eq_sub_analytic`) and the combinatorial bijective proof (`phiUnimodal`, `phiUnimodal_injective`, `range_phiUnimodal`, `psiUnimodalEquiv`, `unimodalCount_zero_eq_sub`) of Theorem 1.1 ($u_0(n) = u_1(n) - u_2(n)$ for $n \ge 0$), together with Remark 1 (`remarkOneEquiv`, `unimodalCount_one_eq_sum_compMaxPartCount`).
- **`CrankGeneratingSeries.lean`**: Garvan's generating function identity for $N_V(k, n)$ (`vectorCrankSeries_eq_garvan`), the Andrews–Garvan theorem $N_V(k, n) = |\{\lambda \vdash n \mid c(\lambda) = k\}|$ for $n \ne 1$ (`weightedVectorCount_eq_card_crank`), and the generating-series formulas for $C_0(n)$, $C_1(n)$, and $C_2(n)$ (`crankSeries_zero_eq`, `crankSeries_one_eq`, `crankSeries_two_eq`).
- **`VectorUnimodalBijection.lean`**: Section 5's combinatorial building blocks: pentagonal partitions $G_j$ (`pentagonalPartition`), Franklin's sign-reversing involution on non-pentagonal distinct partitions (`franklinInvolution`, `oddEvenVectorEquiv`, `weightedVectorCount_eq_finsum_pentagonal`), conjugate compositions $\lambda'$ and $\lambda^*$ (`conjugateDescComp`, `conjugateAscComp`), and the three explicit bijections between unrestricted partition pairs $(\pi_2, \pi_3)$ and $\mathcal{U}_2$, $\mathcal{U}_0$, and $\mathcal{U}_1$ (`pairEqLenEquivUnimodalTwo`, `pairGtLenEquivUnimodalZero`, `pairGeLenEquivUnimodalOne`).
- **`CrankDecomposition.lean`**: Section 5's combinatorial proof of the bilateral pentagonal decomposition of $C_m(n)$ (`hasSum_crankCount_unimodal`, `crankCount_eq_tsum_unimodal`), the formal power-series reciprocity $\sum_{n=0}^\infty u_m(n) X^n = (X; X)_\infty^{-1} \sum_{n=0}^\infty C_m(n) X^n$ (`unimodalSeries_eq_partitionSeries_mul_crankSeries`), and Stanley's generating-function identities (`stanley_unimodalSeries_zero_eq`, `stanley_unimodalSeries_one_eq`).
- **`XiaZhaoCombinatorial.lean`**: Section 6's bijective combinatorial proof of the Xia–Zhao truncated pentagonal number theorem (`xia_zhao_truncated_pentagonal`), including the base-case bijections (`noOneTwoEquivBothComplStar`, `starOneTwoEquivXiaZhaoOne`, `xiaZhaoCount_one_eq`), the disjoint-union bijection $g$ for $k \ge 2$ (`xiaZhaoCaseIIaEquiv`, `xiaZhaoCaseOneTwoEquiv`, `xiaZhaoDisjointUnionEquiv`, `xiaZhaoCount_add_pred`), and Section 6's concrete partition examples (`section_six_concrete_witnesses`).
- **`TruncatedPentagonalSeries.lean`**: Sections 3, 4, and 6 $q$-series and partition-count identities: the Gaussian $q$-binomial generating function for $p(N, M, n)$ (`rectPartitions_series_eq_qBinom`), the generating functions for $M_k(n)$ and $\widetilde{P}_k(n)$ (`hasSum_andrewsMercaSeries`, `hasSum_xiaZhaoSeries`), the Xia–Zhao and Andrews–Merca truncated pentagonal power-series theorems (`xiaZhao_truncated_pentagonal_series`, `andrews_merca_truncated_pentagonal_series`), the partition-count sum $p(n - k(3k+1)/2) = M_k(n) + \widetilde{P}_k(n)$ (`andrewsMercaCount_add_xiaZhaoCount`), the repaired combinatorial sum of Remark 2 (`andrews_merca_combinatorial_sum`), and the characterization of $M_k(n)$ inside $\widetilde{\mathcal{P}}_{k-1}(n)$ (`andrewsMercaCount_eq_card_xiaZhaoSet_notMem`).
- **`AndrewsMercaBounds.lean`**: Combinatorial monotonicity $M_k(n - 1) \le M_k(n)$ and $\widetilde{P}_k(n - 1) \le \widetilde{P}_k(n)$ (`andrewsMercaCount_mono`, `xiaZhaoCount_mono`), exact pentagonal threshold values $M_k(N_k) = M_k(N_k + 1) = 1$ and $M_k(r) \ge 2$ for $r \ge N_k + 2$ (`andrewsMercaCount_threshold`, `andrewsMercaCount_threshold_add_one`, `two_le_andrewsMercaCount_of_add_two_le`), non-negativity of the Cauchy convolutions (`convCrankAM_nonneg`, `convCrankXZ_nonneg`), and exact strict-positivity characterization (`convCrankAM_pos_iff`).
- **`TruncatedCrank.lean`**: Theorems 1.2 and 1.4 (`truncated_crank_andrews_merca`, `truncated_crank_xia_zhao`), Corollaries 1.3 and 1.5 (`truncated_crank_andrews_merca_nonneg`, `truncated_crank_andrews_merca_pos_iff`, `truncated_crank_inequality_k_one`, `truncated_crank_inequality_k_two`, `truncated_crank_inequality_k_three`, `truncated_crank_xia_zhao_nonneg`), analytic stabilization as $k \to \infty$ (`eventually_truncated_unimodal_eq_crankCount`), Corollary 1.7 (`hasSum_unimodalCount_crank_mul_add`, `unimodalCount_eq_tsum_crank_mul_add`), and joint intended-domain non-vacuity (`joint_intended_domain_nonvacuity`).

## Source-to-Lean Correspondence

| Source result (`arXiv:2203.02061v1`) | Lean declaration(s) |
|:--- |:--- |
| Theorem 1.1, analytic & combinatorial | `unimodalCount_zero_eq_sub_analytic`, `unimodalCount_zero_eq_sub` |
| Theorem 1.2 | `truncated_crank_andrews_merca`, `truncated_crank_andrews_merca_series` |
| Corollary 1.3 (non-strict, strict, and $k = 1, 2, 3$) | `truncated_crank_andrews_merca_nonneg`, `truncated_crank_andrews_merca_pos_iff`, `truncated_crank_inequality_k_one`, `truncated_crank_inequality_k_two`, `truncated_crank_inequality_k_three` |
| Theorem 1.4 | `truncated_crank_xia_zhao`, `truncated_crank_xia_zhao_series` |
| Corollary 1.5 | `truncated_crank_xia_zhao_nonneg` |
| Corollary 1.6 (, Eq. ) | `hasSum_crankCount_unimodal`, `crankCount_eq_tsum_unimodal`, `eventually_truncated_unimodal_eq_crankCount` |
| Corollary 1.7 (, Eq. ) | `hasSum_unimodalCount_crank_mul_add`, `unimodalCount_eq_tsum_crank_mul_add` |
| Section 2, Remark 1 | `remarkOneEquiv`, `unimodalCount_one_eq_sum_compMaxPartCount` |
| Section 3, Eq.  & Andrews–Garvan theorem | `vectorCrankSeries_eq_garvan`, `weightedVectorCount_eq_card_crank` |
| Section 3, Theorem 3.1 (, Eqs. , ) | `andrews_merca_truncated_pentagonal_series`, `andrews_merca_truncated_pentagonal_series_tsum`, `hasSum_andrewsMercaSeries` |
| Section 4, Eq.  | `xiaZhao_truncated_pentagonal_series`, `xiaZhao_truncated_pentagonal_series_tsum`, `hasSum_xiaZhaoSeries` |
| Section 6, Theorem 6.1 (, Eqs. , , ) | `xia_zhao_truncated_pentagonal`, `xiaZhaoCount_one_eq`, `xiaZhaoCount_add_pred`, `starOneTwoEquivXiaZhaoOne`, `xiaZhaoDisjointUnionEquiv` |
| Section 6, Remark 2 & Eqs. , ,  | `andrews_merca_combinatorial_sum`, `andrewsMercaCount_add_xiaZhaoCount`, `rectPartitions_series_eq_qBinom`, `andrewsMercaCount_eq_card_xiaZhaoSet_notMem` |
