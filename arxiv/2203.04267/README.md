# A Bijective Proof of a Generalization of the Non-Negative Crank–Odd Mex Identity (`arXiv:2203.04267`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of all definitions, constructions, lemmas, propositions, theorems, corollaries, and worked examples from Isaac Konan's paper (`main.tex`), proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or unproven hypotheses. Several minor statement/display discrepancies in the source text are paired with explicit counterexamples and repaired formulations documented in [Formalization Notes](#formalization-notes).

## Formalization Notes

The items below record minor statement, display, or example discrepancies identified while formalizing Isaac Konan's paper (`main.tex`, `arXiv:2203.04267`). Each is accompanied by a verified counterexample and a repaired formalization in `namespace Papers.arxiv_2203_04267` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). None affects the validity of the main theorems (Theorems 1.3, 1.4, 1.6, 1.10, and 1.12, and Corollaries 1.2 and 1.11).

### 1. Monotonicity Condition in the Inverse Durfee Remark (Remark 1.9)

- **Location**: Remark 1.9 (`main.tex:184`, `arXiv:2203.04267`).
- **Source statement**: For the inverse Durfee reconstruction $\lambda \equiv (t, \mu, \nu)$, the text states that $\mu$ and $\nu$ are *"increasing sequences of $t$ non-negative integers"*.
- **Discrepancy**: Because $\mu_i = \lambda_i - i$ and $\nu_i = \lambda'_i - i$ for a non-increasing partition $\lambda$, the differences $\mu_i$ and $\nu_i$ are strictly decreasing (`StrictAnti`) rather than increasing. Feeding strictly increasing sequences into the displayed formula produces parts $\lambda_i = \mu_i + i$ that strictly increase with $i$.
- **Lean counterexample & repair** ([Papers/arxiv_2203_04267/Defs.lean](Papers/arxiv_2203_04267/Defs.lean)):
  - `rem_durfee_increasing_counterexample`: for $t = 2$ and strictly increasing $\mu = \nu = (0, 1)$, the literal formula `remDurfeeFormula` gives $\lambda_1 = 1 < 3 = \lambda_2$, violating antitonicity.
  - `ofFrobeniusSeq`, `equivFrobeniusSeq`, and `partitionEquivFrobeniusSeq` formalize the bijection with `StrictAnti μ` and `StrictAnti ν` via `YoungDiagram.ofFrobenius`.

### 2. Sign Factor in the Jacobi Triple Product Display (Section 2)

- **Location**: Section 2 (`main.tex:234` and `main.tex:238`, `arXiv:2203.04267`).
- **Source statement**: Line 234 displays
  $$(-x; q)_\infty (-x^{-1} q; q)_\infty = \frac{1}{(q; q)_\infty} \sum_{k \in \mathbb{Z}} (-1)^k x^k q^{k(k-1)/2},$$
  and line 238 inserts this `(-1)^k` factor into the product with $(1 + x q^j)^{-1} = \sum_{k \ge 0} (-1)^k x^k q^{jk}$.
- **Discrepancy**: The left-hand side $(-x; q)_\infty (-x^{-1} q; q)_\infty$ has no alternating sign $(-1)^k$ on the $k$-th Laurent term. With `(-1)^k`, at $q = 1/2$ and $x = 1$ the right-hand side vanishes identically (canceling $k$ against $1 - k$) while the left-hand side is strictly nonzero; moreover, substituting `(-1)^k` into line 238 would cancel the alternating sign from $\sum_{k \ge 0} (-1)^k x^k q^{jk}$ instead of producing the alternating series on line 240.
- **Lean counterexample & repair** ([Papers/arxiv_2203_04267/AnalyticProof.lean](Papers/arxiv_2203_04267/AnalyticProof.lean)):
  - `jacobi_line234_sign_counterexample` proves that at $(q, x) = (1/2, 1)$ (`‖q‖ < 1`, `x ≠ 0`), the left-hand infinite product is nonzero whereas the series with `(-1)^k` equals `0`.
  - `jacobi_triple_product_repaired` proves the positive-sign Jacobi triple product, from which line 240 (`avoidsFrob_genFun`, `analytic_thm_mainbis`, `analytic_cor_mainbis`) follows verbatim.

### 3. Empty-Diagram Orbit Formula for $\phi_j^u((\Delta_{j, 2k}, \emptyset))$ (Section 3.1, Example 3.1)

- **Location**: Example 3.1 (`main.tex:274–278`, before Example 3.2, `arXiv:2203.04267`).
- **Source statement**: The example asserts $\Phi_j((\Delta_{j, 2k}, \emptyset)) = (\Delta_{j, 0}, \Delta_{j, 2k})$ because $\phi_j^u((\Delta_{j, 2k}, \emptyset)) = (\Delta_{j, 2k - 2u}, \Delta_{j + 2k - 2u, 2u})$ for $0 \le u \le k$.
- **Discrepancy**: For $u = 0, 1$ and $k \le 1$, the formula holds (`phiStep_iter_bot_of_le_one`, `phiPairMap_bot_of_le_one`). However, $\Delta_{s, 2}$ has $d_s^{\Delta_{s, 2}} = 1$ (not $2$), so the second step applies $\phi_j$ using $d_s = 1$: for instance, at $j = 0, k = 2$,
  $$\phi_0((\Delta_{0, 4}, \emptyset)) = (\Delta_{0, 2}, (4, 3)), \qquad \phi_0^2((\Delta_{0, 4}, \emptyset)) = (\Delta_{0, 0}, (3, 3, 3, 1)) \neq (\Delta_{0, 0}, \Delta_{0, 4}),$$
  and $(3, 3, 3, 1) \notin \mathcal{F}_0$ (`d_0 = 3`, row 3 equals `3`), requiring one more Case 1 step to reach the fixed partition $\Phi_0((\Delta_{0, 4}, \emptyset)) = (4, 4, 1, 1)$.
- **Lean counterexample & verified scope** ([Papers/arxiv_2203_04267/MainBijection.lean](Papers/arxiv_2203_04267/MainBijection.lean)):
  - `phiStep_iter_bot_of_le_one` and `phiPairMap_bot_of_le_one` verify the exact formula for `u ≤ 1` and `k ≤ 1`.
  - `ex_bot_counterexample` verifies the full $j = 0, k = 2$ orbit, proving `(phiStep 0)^[2] (2, ⊥) = (0, (3, 3, 3, 1)) ≠ (0, shiftedStaircase 0 4)` and `phiPairMap 0 2 ⊥ = (4, 4, 1, 1) ≠ shiftedStaircase 0 4`.

### 4. Staircase Parameter in Row 3 of Example 6.3

- **Location**: Example 6.3 (`main.tex:668`, `arXiv:2203.04267`).
- **Source statement**: For $j \ge 1$, row 3 tabulates $\lambda = \Delta_{j-1, 2k}$ with $d_j^\lambda = k$, $\Gamma_j(\lambda) = (2k - 1 + j, \dots, k + j, k + j, \dots, 1 + j, 1^{k+j})$, and crank $-j - \chi(k \ge 1)$.
- **Discrepancy**: For $j \ge 1$, $\Delta_{j-1, 0} = \emptyset \notin \overline{\mathcal{P}}_j$, and for $k \ge 1$, $\Delta_{j-1, 2k} = (2k - 1 + j, \dots, j)$ has $k$-th part $\lambda_k = k + j$, so $\lambda_k - k = j$ (`¬ AvoidsFrobPart _ j`) and $|\Delta_{j-1, 2k}|$ is strictly smaller than the weight of the listed image in column 4 by $2k + j$. Replacing $2k$ by $2k + 1$ gives $\lambda = \Delta_{j-1, 2k+1} = (2k + j, \dots, j) \in \mathcal{F}_j \cap \overline{\mathcal{P}}_j$, matching all remaining columns of row 3.
- **Lean counterexample & repair** ([Papers/arxiv_2203_04267/CrankFrobenius.lean](Papers/arxiv_2203_04267/CrankFrobenius.lean)):
  - `example_crank_frobenius_row3_counterexample` proves non-containment of part $j$ at $k = 0$, non-avoidance of Frobenius arm $j$ for all $j \ge 1, k \ge 1$, and the $j = 1, k = 1$ weight mismatch (`3 ≠ 6`).
  - `example_crank_frobenius_row3_repaired` evaluates $\Gamma_j$ on $\Delta_{j-1, 2k+1}$ for all $j \ge 1, k \ge 0$, verifying $\mathcal{F}_j \cap \overline{\mathcal{P}}_j$ membership, $d_j^\lambda = k$, the exact piecewise row lengths of column 4, and crank $-j - \chi(k \ge 1)$.

### 5. Minor Typographic and Notation Notes

- **Section 5 (`main.tex:601`)**: *"Similarly, $\Phi'_j$ is obtained by $\Psi_j$ by replacing `$2k$` by `$2k+1$`"* is a typographic slip for $\Psi'_j$.
- **Section 7 (`main.tex:714, 725`)**: Line 714 prints `crank(\nu) = -crank(\mu)` (intended `-crank(\lambda)`), and line 725 repeats `\rho(\lambda) > \omega(\lambda)` twice in the second branch (intended `\rho(\lambda) = \omega(\lambda)`).
- **Section 8 (`main.tex:762, 767`, Example 8.2)**: The caption and table header swap the symbols $\Gamma$ and $\Lambda$ (writing *"applying $\Phi_0$, $\Lambda_0$ and $\Gamma$"*, `\Lambda_i(\Phi_0(\lambda)) \in \mathcal{C}_{\le 0}`, and `\Gamma(\Lambda_i(\Phi_0(\lambda))) \in \mathcal{C}_{\ge 0}`), whereas the entries in columns 3 and 4 evaluate $\Gamma_0(\Phi_0(\lambda)) \in \mathcal{C}_{\le 0}$ and $\Lambda(\Gamma_0(\Phi_0(\lambda))) \in \mathcal{C}_{\ge 0}$, as verified across all 16 partitions of 9 in `ex_conclusion_2` ([Papers/arxiv_2203_04267/CrankSymmetry.lean](Papers/arxiv_2203_04267/CrankSymmetry.lean)).

## Source & Attribution

- **Title**: *A Bijective Proof of a Generalization of the Non-Negative Crank-Odd Mex Identity*
- **Author(s)**: Isaac Konan
- **Copyright**: Copyright © 2022 Isaac Konan (retained under CC BY 4.0; journal version published 2023 in The Electronic Journal of Combinatorics).
- **Source**: https://arxiv.org/abs/2203.04267 (`arXiv:2203.04267v2`); DOI: https://doi.org/10.37236/11472; The Electronic Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Carriers

All paper declarations reside in `namespace Papers.arxiv_2203_04267`, built on canonical shared partition and $q$-series carriers:
- `Mathlib`: `Nat.Partition`, `YoungDiagram`, `PowerSeries`, `LaurentSeries`.
- `TauCeti`: `TauCeti.Nat.Partition.ones`, `TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`.
- `PaperLib`:
  - `PaperLib.Combinatorics.Enumerative.PartitionCrank.{Basic,Involution,GeneratingSeries}`: Dyson's crank, Hopkins–Sellers–Yee characterization, Berkovich–Garvan crank-sign reversing involution $\Lambda$, and Garvan's crank generating series.
  - `PaperLib.Combinatorics.Young.{RowLens,FrobeniusSymbol,NearBalanced}`: Frobenius critical index `frobeniusCritIdx`, `AvoidsFrobeniusTop`, `shiftedStaircase`, `mexFrom`, and Frobenius decomposition `ofFrobenius` / `equivFrobenius`.
  - `PaperLib.Combinatorics.Enumerative.{Partition,PartitionStats,WeightedPartitionAnalytic}`, `PaperLib.NumberTheory.QSeries.JacobiTripleProduct`, and `PaperLib.Analysis.QCalculus.{QBinomial,QGauss}`: Durfee decompositions, generating-series summability, and Jacobi triple product identities.

## Module Map

- [Papers/arxiv_2203_04267.lean](Papers/arxiv_2203_04267/): Top-level umbrella re-exporting all seven modules below.
- [Papers/arxiv_2203_04267/Defs.lean](Papers/arxiv_2203_04267/Defs.lean): Section 1 foundations (`hasPart`, `crank_bounds`, `garvan_crank_genFun_paper`, `IsOddMexPart`, `partAt`, `konanCritIdx`, `AvoidsFrobPart`, Remarks 1.8 and 1.9 + counterexample, `mexFrom_decomp_equiv`, `oddMexDiagramEquiv`, `evenMexDiagramEquiv`, and `(5, 3, 2, 2)` witnesses).
- [Papers/arxiv_2203_04267/AnalyticProof.lean](Papers/arxiv_2203_04267/AnalyticProof.lean): Section 2 trivariate $j$-mex generating series (`mexFrom_trivariate_genFun`), specialization (`oddMex_genFun`), Jacobi triple product counterexample and repair (`jacobi_line234_sign_counterexample`, `jacobi_triple_product_repaired`), `[x^0]` extraction (`coeffXZero_frob_product_eq_avoidsFrobPowerSeries`), and analytic proofs of Theorem 1.10 (`analytic_thm_mainbis`) and Corollary 1.11 (`analytic_cor_mainbis`).
- [Papers/arxiv_2203_04267/StepBijection.lean](Papers/arxiv_2203_04267/StepBijection.lean): Sections 3 and 4.1 single-step maps `phiStep` ($\phi_j$) and `psiStep` ($\psi_j$), weight/length/small-part conservation, piecewise `rowLen` formulas, and Proposition 4.1 branchwise inverse bijections (`phiPsiBranch1Equiv`, `phiPsiBranch2Equiv`, `phiPsiActiveEquiv`).
- [Papers/arxiv_2203_04267/MainBijection.lean](Papers/arxiv_2203_04267/MainBijection.lean): Sections 4.2–4.4 Propositions 4.2 and 4.3 finite-termination proofs, iterated maps `phiPairMap` ($\Phi_j$) and `psiPairMap` ($\Psi_j$), mutual invertibility (`phiPairEquiv`, `phiDiagramEquiv`, `phiPartEquiv`, `phiPartHasPartEquiv`), Theorem 1.10 (`thm_mainbis`), and Section 3.1 examples (`ex_bot_counterexample`, `ex_main_j0`, `ex_main_j1`, `ex_main_j3`, `ex_main_j5`, `ex_main_decomp_all`).
- [Papers/arxiv_2203_04267/CorBijection.lean](Papers/arxiv_2203_04267/CorBijection.lean): Section 5 Frobenius top-row shift Lemma 5.1 (`notAvoidsFrobeniusTopEquiv`, `notAvoidsFrobPairEquiv`), $\Phi'_j$ / $\Psi'_j$ (`phiPrimePairEquiv`), bijective proof of Corollary 1.11 (`phiPrimeDiagramEquiv`, `phiPrimePartEquiv`, `bijective_cor_mainbis`), and non-vacuity witnesses (`ex_cor_bijection`).
- [Papers/arxiv_2203_04267/CrankFrobenius.lean](Papers/arxiv_2203_04267/CrankFrobenius.lean): Section 6 Hopkins–Sellers–Yee lemma (`crank_le_neg_iff_konanCritIdx`) and remark, Konan's surgery maps `gammaDiagram` ($\Gamma_j$) and `gammaInvDiagram` ($\Gamma_j^{-1}$), `gammaDiagramEquiv`, `gammaPartEquiv`, Theorem 1.12 (`thm_crank_frobenius`), `n = 1` sharpness (`thm_crank_frobenius_sharp_one_zero`), and all six rows of Example 6.3 (`example_crank_frobenius_row1..6`, including row 3 counterexample and odd-length repair).
- [Papers/arxiv_2203_04267/CrankSymmetry.lean](Papers/arxiv_2203_04267/CrankSymmetry.lean): Section 7 Berkovich–Garvan involution $\Lambda$ (`lambdaDiagram`, `lambdaPart`, piecewise `rowLen` formulas), Corollary 1.2 (`cor_cranksym`), Example 7.1 (`ex_cor`), Section 8 composite bijection $\Lambda \circ \Gamma_j \circ \Phi_j$ (`mainCompositeEquiv`), Theorems 1.6 (`thm_main2`), 1.4 (`thm_main`), and 1.3 (`thm_crank_mex`), `n = 1, j = 1` sharpness (`thm_main_sharp_one_one`), and Section 8 worked tables (`ex_conclusion_1`, `ex_conclusion_2`).

## Main Formalized Results

| Source Result / Section | Lean Identifier (`Papers.arxiv_2203_04267`) | Summary |
| :--- | :--- | :--- |
| Theorem 1.1 | `garvan_crank_genFun_paper`, `garvan_crank_genFun_prod_paper` | Garvan's crank generating function |
| Corollary 1.2 | `cor_cranksym`, `card_filter_le_crank_eq_paper` | Crank symmetry $C(m, n) = C(-m, n)$ |
| Theorem 1.3 | `thm_crank_mex` | Odd mex = non-negative crank for all `n : ℕ` |
| Theorem 1.4 | `thm_main`, `thm_main_sharp_one_one` | Generalized odd $j$-mex / crank identity (`1 < n`) |
| Definition 1.5 | `IsOddMexPart`, `sectionOne_witnesses` | Shifted odd-$j$-mex partition predicate $\mathcal{M}_j$ |
| Theorem 1.6 | `thm_main2`, `mainCompositeEquiv` | Set-notation main theorem via $\Lambda \circ \Gamma_j \circ \Phi_j$ |
| Equation (1.3), Remark 1.8 | `konanCritIdx`, `konanCritIdx_eq_max`, `konanCritIdx_sub_succ_eq_zero_or_one` | Critical index $d_j^\lambda$ and unit-step monotonicity |
| Remark 1.9 | `equivFrobeniusSeq`, `partitionEquivFrobeniusSeq` | Durfee decomposition (+ `StrictAnti` repair) |
| Theorem 1.10 | `analytic_thm_mainbis`, `thm_mainbis` | $|\mathcal{M}_j(n)| = |\mathcal{F}_j(n)|$ (analytic & bijective) |
| Corollary 1.11 | `analytic_cor_mainbis`, `bijective_cor_mainbis` | $|\overline{\mathcal{M}}_j(n)| = |\overline{\mathcal{F}}_j(n)|$ (analytic & bijective) |
| Theorem 1.12 | `thm_crank_frobenius`, `gammaPartEquiv` | Crank $\le -j$ / $\mathcal{F}_j \cap \overline{\mathcal{P}}_j$ bijection (`1 < n`) |
| Section 2 | `mexFrom_trivariate_genFun`, `oddMex_genFun`, `avoidsFrob_genFun` | Analytic generating-series proof (+ JTP repair) |
| Proposition 4.1 | `phiPsiBranch1Equiv`, `phiPsiBranch2Equiv`, `phiPsiActiveEquiv` | Active-domain inverse bijection between $\phi_j$ and $\psi_j$ |
| Propositions 4.2 & 4.3 | `exists_unique_min_phiStep_stopping`, `exists_unique_min_psiStep_stopping` | Finite termination of $\phi_j$ and $\psi_j$ |
| Section 5 (Lemma 5.1) | `notAvoidsFrobPairEquiv`, `phiPrimePairEquiv`, `phiPrimePartEquiv` | Lemma 5.1 shift and $\Phi'_j / \Psi'_j$ bijection |
| Lemma 6.1 | `crank_le_neg_iff_konanCritIdx` | Hopkins–Sellers–Yee crank inequality |
| Section 7, Example 7.1 | `rowLen_lambdaDiagram_case1a/1b/2`, `ex_cor` | Berkovich–Garvan $\Lambda$ piecewise formulas & table |
| Section 8 (Examples 8.1 & 8.2) | `mainCompositeEquiv`, `ex_conclusion_1`, `ex_conclusion_2` | Composite bijection, weight-54 examples, and all 16 weight-9 partitions |
