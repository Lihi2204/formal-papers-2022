# Littlewood–Richardson Coefficients as a Signed Sum of Kostka Numbers

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sagar Shrivastava, *"Littlewood-Richardson coefficients as a signed sum of Kostka numbers"* (`arXiv:2211.10669`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source & Attribution

- **Title**: *Littlewood-Richardson coefficients as a signed sum of Kostka numbers*
- **Author(s)**: Sagar Shrivastava
- **Copyright**: Copyright © 2022 Sagar Shrivastava (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.10669 (`arXiv:2211.10669v3`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, propositions, corollaries, identities, and worked examples of `main.tex` are formalized inside `namespace Papers.arxiv_2211_10669` under standard Lean axioms (no additional axioms). All core results in Sections 1–3 (King–Tollu–Toumazet identity, Cauchy's identity, Proposition 1, Kostant's formula for Kostka numbers, Theorem 1, Corollary 1, and Theorem 2 / Steinberg's formula) hold as stated and are proved faithfully. For Section 4's algorithm and complexity analysis, three discrepancies in the compiled preprint (`main.tex:321–331`, `main.tex:325–327`, and `main.tex:335, 348–351`) are documented in [Formalization Notes](#formalization-notes), accompanied by formalized counterexamples and sharp repairs.

## Module Map

| Module | Paper Section | Key Declarations |
|---|---|---|
| [`Papers/arxiv_2211_10669/Defs.lean`](Papers/arxiv_2211_10669/Defs.lean) | §§1–2 | `staircaseVec`, `tupleStabilizer`, `cosetActTuple`, `weylChamberPerm`, `weylChamberDiagram`, `signedWeylSchur`, `signedWeylSchur_mul_alternant_staircase`, `schur_bialternant_identity`, `schurPoly_mul_eq_sum_lr`, `lrCoeff_eq_hallInner`, `hsymmPart_eq_sum_kostka_schurPoly`, `generatingSeries_hsymm`, `cauchy_identity_degree`, `cauchy_identity_powerSeries`, `kostkaNumber_532_433_eq_two` |
| [`Papers/arxiv_2211_10669/KostkaDominance.lean`](Papers/arxiv_2211_10669/KostkaDominance.lean) | §§1–2 | `greedyThresholdRow`, `greedyReducedDiagram`, `greedyReducedDiagram_dominates`, `exists_ssyt_of_dominates_greedy`, `proposition1_kostka_ne_zero_iff`, `proposition1_iff_dominates`, `rowLens_greedyReducedDiagram_muEx14_seven`, `kostkaNumber_eq_littlewoodRichardsonCoeff_ktt` |
| [`Papers/arxiv_2211_10669/MainTheorem.lean`](Papers/arxiv_2211_10669/MainTheorem.lean) | §3 | `cauchy_alternant_expansion`, `main_theorem_schur_mul`, `shiftedDiff`, `sortedDiffPartition`, `corollary1_lrCoeff_eq_signed_sum_kostka`, `corollary1_lrCoeff_eq_sum_coeff_schurPoly`, `littlewoodRichardsonCoeff_532_433_965` |
| [`Papers/arxiv_2211_10669/KostantFormula.lean`](Papers/arxiv_2211_10669/KostantFormula.lean) | §2 | `glKostantPartition`, `glKostantPartition_generating_relation`, `permEquivGLWeylGroup`, `weylSign_permEquivGLWeylGroup`, `mvToGLChar`, `mvToGLChar_diagramSchurPoly_coeff_perm_invariant`, `mvToGLChar_diagramSchurPoly_mul_weylDenominator`, `mvToGLChar_diagramSchurPoly_coeff_eq_kostant`, `kostkaNumber_eq_signed_sum_kostantPartition` |
| [`Papers/arxiv_2211_10669/SteinbergAndAlgorithm.lean`](Papers/arxiv_2211_10669/SteinbergAndAlgorithm.lean) | §§3–4 | `steinberg_formula`, `matchesShiftedDiff`, `singleMatchAlgorithmSum`, `step3_singleMatch_counterexample`, `step3_greedy_dead_end_counterexample`, `step2_bitSize_complexity_counterexample`, `repaired_algorithm_by_dominated_partitions`, `card_dominated_partitions_le_unary_bound`, `lrCoeffOracleEval`, `lrCoeffOracleEval_eq_littlewoodRichardsonCoeff`, `lrCoeffOracleEval_queryCount_le` |
| [`Papers/arxiv_2211_10669.lean`](Papers/arxiv_2211_10669/) | Umbrella | Exports all five submodules |

## Main Results Correspondence

- **Section 1, King–Tollu–Toumazet identity (`main.tex:90–97`)**: `Papers.arxiv_2211_10669.kostkaNumber_eq_littlewoodRichardsonCoeff_ktt`
- **Section 2, Worked example $K_{(5,3,2),(4,3,3)} = 2$ (`main.tex:130–137`)**: `Papers.arxiv_2211_10669.kostkaNumber_532_433_eq_two`
- **Section 2, Cauchy's Identity (`main.tex:163–166`)**: `Papers.arxiv_2211_10669.cauchy_identity_degree`, `Papers.arxiv_2211_10669.cauchy_identity_powerSeries`
- **Section 2, Proposition 1 (`main.tex:172–202`)**: `Papers.arxiv_2211_10669.proposition1_kostka_ne_zero_iff`, `Papers.arxiv_2211_10669.exists_ssyt_of_dominates_greedy`, `Papers.arxiv_2211_10669.rowLens_greedyReducedDiagram_muEx14_seven`
- **Section 2, Kostant formula for Kostka numbers (`main.tex:204–213`)**: `Papers.arxiv_2211_10669.kostkaNumber_eq_signed_sum_kostantPartition`, `Papers.arxiv_2211_10669.mvToGLChar_diagramSchurPoly_coeff_eq_kostant`
- **Section 3, Theorem 1 (`main.tex:101–105, 219–264`)**: `Papers.arxiv_2211_10669.main_theorem_schur_mul`
- **Section 3, Corollary (`main.tex:110–114, 266–279`)**: `Papers.arxiv_2211_10669.corollary1_lrCoeff_eq_signed_sum_kostka`
- **Section 3, Worked example $c_{(5,3,2),(4,3,3)}^{(9,6,5)} = 1$ (`main.tex:281–283`)**: `Papers.arxiv_2211_10669.littlewoodRichardsonCoeff_532_433_965`
- **Section 3, Theorem — Steinberg's formula (`main.tex:116–119, 285–309`)**: `Papers.arxiv_2211_10669.steinberg_formula`
- **Section 4, Algorithm & complexity analysis (`main.tex:314–351`)**: counterexamples `step3_singleMatch_counterexample`, `step3_greedy_dead_end_counterexample`, `step2_bitSize_complexity_counterexample`; repairs `repaired_algorithm_by_dominated_partitions`, `card_dominated_partitions_le_unary_bound`, `lrCoeffOracleEval_eq_littlewoodRichardsonCoeff`, `lrCoeffOracleEval_queryCount_le` (see [Formalization Notes](#formalization-notes)).

## Formalization Notes

Source: Sagar Shrivastava, *"Littlewood-Richardson coefficients as a signed sum of Kostka numbers"*, `arXiv:2211.10669` (`main.tex`).

All core theorems in Sections 1–3 (King–Tollu–Toumazet identity, Cauchy's identity, Proposition 1, Kostant's formula for Kostka numbers, Theorem 1, Corollary 1, and Theorem 2 / Steinberg's formula) are mathematically sound as stated. Three localized discrepancies occur in Section 4's algorithm and complexity analysis; each is documented below with a formally verified counterexample and sharp repair in `Papers/arxiv_2211_10669/SteinbergAndAlgorithm.lean`.

### 1. Section 4, Step 3 — Multiple Permutations Matching the Same Dominated Partition (`main.tex:321–331`)

- **Claim in source**: For each $\psi \trianglelefteq \mu$, Step 3 checks whether $\psi = \tau(\eta(\nu + \rho) - (\lambda + \rho))$ for some $\eta, \tau \in S_n$, and if `true`, adds $(-1)^\eta K_{\mu \psi}$ once to $c_{\lambda \mu}^\nu$ (`main.tex:321, 331`).
- **Discrepancy**: Distinct permutations $\eta \in S_n$ can produce the same sorted partition $\psi \trianglelefteq \mu$, so adding $(-1)^\eta K_{\mu \psi}$ at most once per $\psi$ omits terms from Corollary 1.
- **Formalized counterexample**: `Papers.arxiv_2211_10669.step3_singleMatch_counterexample` (`Papers/arxiv_2211_10669/SteinbergAndAlgorithm.lean`). Take $n = 3$, $\lambda = (1, 1, 0)$, $\mu = (3, 2, 0)$, and $\nu = (3, 2, 2)$:
  - $c_{\lambda \mu}^\nu = 0$ (`littlewoodRichardsonCoeff_11_32_322`).
  - For $\psi = (3, 2, 0) \trianglelefteq \mu$ (with $K_{\mu \psi} = 1$), both $\eta_1 = (1\,2)$ and $\eta_2 = (0\,1)$ (both of sign $-1$) satisfy $\psi = \tau(\eta(\nu + \rho) - (\lambda + \rho))$, while $\psi = (2, 2, 1) \trianglelefteq \mu$ (with $K_{\mu \psi} = 2$) is matched uniquely by $\eta = 1$.
  - Consequently, for every choice function picking one matching permutation per $\psi \trianglelefteq \mu$, the single-match sum equals $+2 - 1 = 1 \neq 0$.
- **Sharp repair**: Sum $(-1)^\eta$ over **all** matching permutations $\eta \in S_n$ for each $\psi \trianglelefteq \mu$, formalized in `Papers.arxiv_2211_10669.repaired_algorithm_by_dominated_partitions`.

### 2. Section 4, Step 3(c)–(e) — Greedy Matching Without Backtracking (`main.tex:325–327`)

- **Claim in source**: At Step 3(c), if an entry $\psi_j + \lambda_1 + n - 1$ matches an entry $\nu_k + n - k$, the algorithm deletes $(j, k)$ and recurses on the remaining entries without backtracking (`main.tex:325–327`).
- **Discrepancy**: An arbitrary valid match $(j, k)$ at Step 3(c) can lead to a dead end with no matches at Step 3(d), even when a valid permutation $\eta \in S_n$ exists.
- **Formalized counterexample**: `Papers.arxiv_2211_10669.step3_greedy_dead_end_counterexample` (`Papers/arxiv_2211_10669/SteinbergAndAlgorithm.lean`). Take $n = 3$, $\lambda = (3, 1, 0)$ ($\lambda + \rho = (5, 2, 0)$), $\psi = (4, 1, 0)$, and $\nu = (4, 4, 1)$ ($\nu + \rho = (6, 5, 1)$):
  - $\eta = (0\,1)$ validly matches $\psi$ since $\eta(\nu + \rho) - (\lambda + \rho) = (0, 4, 1)$ sorts to $(4, 1, 0)$.
  - At Step 3(c), choosing the valid first-step match $\psi_2 + (\lambda_1 + 2) = 1 + 5 = 6 = (\nu + \rho)_1$ (0-indexed: $j = 1, k = 0$) leaves remaining entries $(4, 0)$ and $(5, 1)$, so Step 3(d) yields $\psi^{(2)} = (4 + 2, 0 + 2) = (6, 2)$, which shares no entry with $(5, 1)$.
- **Sharp repair**: Search over all valid permutations $\eta \in S_n$ (equivalently backtracking across all Step 3(c) choices, or iterating directly over $\eta \in S_n$ via `Papers.arxiv_2211_10669.lrCoeffOracleEval`).

### 3. Section 4, Step 2 & Conclusion — Bit-Size Complexity Bound (`main.tex:335, 348–351`)

- **Claim in source**: Step 2 is claimed to run in $O(\mathbf{size}(\mu)^n)$ time (`main.tex:335`), where $\mathbf{size}(\mu)$ denotes the number of bits describing $\mu$ (`main.tex:123`), leading to the Conclusion (`main.tex:348–351`) that the algorithm computes $c_{\lambda \mu}^\nu$ in polynomial time given a Kostka-number oracle.
- **Discrepancy**: Even for fixed $n = 2$, the number of partitions $\psi \trianglelefteq \mu$ grows linearly in $|\mu|$ and hence exponentially in the binary bit-length $\mathbf{size}(\mu)$.
- **Formalized counterexample**: `Papers.arxiv_2211_10669.step2_bitSize_complexity_counterexample` (`Papers/arxiv_2211_10669/SteinbergAndAlgorithm.lean`). For $n = 2$ and $\mu_m = (2 \cdot 2^m, 0)$, there are exactly $2^m + 1$ dominated partitions with at most $2$ parts (`card_dominated_twoRow_indiscrete`), whereas the binary bit-length is $m + 2$, so no polynomial $C \cdot (\lfloor \log_2(2 \cdot 2^m) \rfloor + 1)^d$ bounds the dominated-partition count uniformly in $m$.
- **Sharp repairs**:
  1. Using the coordinate bound $\psi_i \le |\mu| / (i + 1)$ (`rowLen_le_div_succ`), the number of dominated partitions with at most $n$ parts is bounded by $\prod_{i=0}^{n-1} (\lfloor |\mu| / (i + 1) \rfloor + 1) \le (|\mu| + 1)^n$ (`Papers.arxiv_2211_10669.card_dominated_partitions_le_unary_bound`), which is polynomial in the unary size $|\mu|$ for fixed $n$ (pseudo-polynomial in binary bit-length).
  2. Avoiding Step 2 altogether and evaluating Corollary 1 directly over $\eta \in S_n$ (`Papers.arxiv_2211_10669.lrCoeffOracleEval`, `lrCoeffOracleEval_eq_littlewoodRichardsonCoeff`, `lrCoeffOracleEval_queryCount_le`) computes $c_{\lambda \mu}^\nu$ exactly using at most $n!$ queries to a Kostka oracle ($O(1)$ oracle queries and polynomial arithmetic in $\mathbf{size}(\lambda, \mu, \nu)$ for fixed $n$).
