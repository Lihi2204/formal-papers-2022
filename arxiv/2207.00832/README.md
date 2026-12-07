# Formalization of `arXiv:2207.00832v1`: *Balanced reconstruction codes for single edits*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Rongsheng Wu and Xiande Zhang, *Balanced reconstruction codes for single edits* (`arXiv:2207.00832v1`), residing entirely inside `namespace Papers.arxiv_2207_00832`.

## Source & Attribution

- **Title**: *Balanced reconstruction codes for single edits*
- **Author(s)**: Rongsheng Wu, Xiande Zhang
- **Copyright**: Copyright © 2022 Rongsheng Wu, Xiande Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.00832 (`arXiv:2207.00832v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes all mathematical definitions, examples, lemmas, propositions, theorems, corollaries, and Remark  in Sections 1–5 of `main.tex` (`arXiv:2207.00832v1`). All cited external ingredients—binomial bounds (`\cite{JJ09}`), Graham–Sloane and Johnson constant-weight bounds (`\cite{GS80}`, `\cite{AVZ00}`), hypergraph fractional matching/transversal LP duality (`\cite{KK13}`), error-ball intersection characterizations (`\cite{L01}`, `\cite{CKNY21}`), and inversion-number separation (`\cite[Theorem 17]{CKNY21}`)—are proved directly in Lean 4 on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`PaperLib.InformationTheory.Coding.VarshamovTenengolts`, `PaperLib.Combinatorics.Hypergraph.Defs`, `PaperLib.Optimization.LinearProgramming.StrongDuality`).
- **Source Discrepancies**: Four statement and proof-parameter discrepancies in `arXiv:2207.00832v1` (most notably the `n = 2` zero-denominator case and unbound `N` in Theorem , the `m = 1` wording in Proposition (iii), the suffix typo in the Type-B example, and the odd parameter `P = 2⌈log₂ n⌉ + 3` in the proof of Theorem ) are documented with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv_2207_00832.lean](Papers/arxiv_2207_00832/): Root module re-exporting all submodules.
- [Defs.lean](Papers/arxiv_2207_00832/Defs.lean): Core definitions (`balancedWords`, single-edit error balls, `EditChannel`, `readCoverage`, `IsBalancedReconstructionCode`, `maxBalancedReconSize`, `codeRedundancy`, `optBalancedRedundancy`, `balancedSpaceRedundancy`, `TypeAConfusable`, `TypeBConfusable`, `bvtCode`, `HasPeriod`, `periodicFreeBalancedWords`, `inversionCount`, `bltCode`) and foundational API lemmas.
- [SubstitutionAndBalls.lean](Papers/arxiv_2207_00832/SubstitutionAndBalls.lean): Section 2.1 central binomial bounds, Graham–Sloane and Johnson single-read bounds, substitution ball intersection, and optimal redundancy under $B^{\mathrm{S}}$.
- [ConfusabilityBounds.lean](Papers/arxiv_2207_00832/ConfusabilityBounds.lean): Section 2.2 cardinality upper bounds and redundancy lower bounds for balanced codes avoiding Type-A, Type-B, or $m = 1$ confusable pairs (Proposition ), together with `lowerbound_typeB_one_literal_false`.
- [DeletionRunCounts.lean](Papers/arxiv_2207_00832/DeletionRunCounts.lean): Run count $r(\mathbf{x})$, deletion monotonicity, $|B^{\mathrm{D}}(\mathbf{x})| = r(\mathbf{x})$, and run-count enumerations in $U_n$ and $V_{n-1}$ (Lemma ).
- [HypergraphFractional.lean](Papers/arxiv_2207_00832/HypergraphFractional.lean): Hypergraph matching/transversal numbers, fractional LP strong duality (Lemma ), binomial ratio inequality (Lemma ), and $2^n \le \sqrt{2n}\binom{n}{n/2}$.
- [BallIntersections.lean](Papers/arxiv_2207_00832/BallIntersections.lean): Section 2.2 confusability examples (`example_typeAConfusable`, `example_typeBConfusable`, `example_typeBConfusable_suffix_zero_false`), Hamming-distance properties, and sharp first-difference characterizations of $B^{\mathrm{D}}(\mathbf{x}) \cap B^{\mathrm{D}}(\mathbf{y})$ and $B^{\mathrm{I}}(\mathbf{x}) \cap B^{\mathrm{I}}(\mathbf{y})$.
- [DeletionInsertionIntersections.lean](Papers/arxiv_2207_00832/DeletionInsertionIntersections.lean): Full proof of Proposition  and $\rho_b(n, N; B_2) = \Delta$ for $B_2 \in \{B^{\mathrm{D}}, B^{\mathrm{I}}\}$ and $N \ge 3$.
- [CombinedBallIntersections.lean](Papers/arxiv_2207_00832/CombinedBallIntersections.lean): Section 2 ball example for $1010 \in U_4$, $\Delta = \frac{1}{2}\log_2 n + \Theta(1)$, Corollary , Proposition , and Proposition .
- [DeletionSingleRead.lean](Papers/arxiv_2207_00832/DeletionSingleRead.lean): Section 3.1 ($N = 1$): `deletion1_counterexample_two`, `deletion1_counterexample_two_false`, sharp repair `deletion1_repaired`, Remark  (`bvtCode_isBalancedReconstructionCode_one`, `re1_lower_ratio_ge`, `re1_upper_ratio_le`, `re1_ratio_limits`), and Theorem .
- [PeriodicFreeWords.lean](Papers/arxiv_2207_00832/PeriodicFreeWords.lean): Section 3.2 examples ($\mathcal{R}_2^b(6, 1, 2)$, $\mathrm{Inv}(1010110) = 7$), period-free cardinality bounds (Lemmas  and ), and inversion-number separation bounds (`\cite[Theorem 17]{CKNY21}`).
- [DeletionMultiRead.lean](Papers/arxiv_2207_00832/DeletionMultiRead.lean): Section 3.2 ($N \ge 2$): `c2Code`, Theorems  and , `dIRedundancy_proof_param_odd_false`, and `deletion1_counterexample_N_ge_three`.
- [SubstDelInsEdit.lean](Papers/arxiv_2207_00832/SubstDelInsEdit.lean): Sections 4–5: $BLT_a(n)$, $\mathcal{D}_2(n, t, P)$, even-position parity codes $\mathcal{C}_a$, $\mathcal{E}_2(n, t, P)$, Corollary , Theorems , , and  for $B^{\mathrm{edit}}$, and Section 5 normalized redundancy $\rho'_b$.
- [Formalization Notes](#formalization-notes): Source discrepancies, counterexamples, and repaired statements.

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 2, `1010` ball example (`main.tex:160`) | `ballS_exampleWord1010`, `ballD_exampleWord1010`, `ballI_exampleWord1010`, `ballDI_exampleWord1010`, `ballSD_exampleWord1010`, `ballSI_exampleWord1010`, `ballEdit_exampleWord1010` |
| Lemma  (`main.tex:228-231`) | `centralBinom_lower_bound`, `centralBinom_upper_bound`, `centralBinom_bounds` |
| Example  (`main.tex:236-254`) | `grahamSloane_nat_lower_bound`, `grahamSloane_real_lower_bound`, `johnson_nat_upper_bound`, `johnson_real_upper_bound` |
| Lemma  (`main.tex:258-266`) | `card_ballS_inter_eq_two`, `card_ballS_inter_eq_zero` |
| Theorem  (`main.tex:271-282`) | `optBalancedRedundancy_S_lower_bound`, `optBalancedRedundancy_S_upper_bound`, `optBalancedRedundancy_S_isBigO`, `optBalancedRedundancy_S_eq_balancedSpaceRedundancy`, `balancedSpaceRedundancy_isBigO` |
| Definition  & Example (`main.tex:290-308`) | `TypeAConfusable`, `TypeBConfusable`, `example_typeAConfusable`, `example_typeBConfusable` |
| Proposition  (`main.tex:313-324`) | `ballInterCard_D_I_eq_one_iff_of_dist_two`, `ballInterCard_D_I_eq_two_iff`, `card_ballD_inter_eq_card_ballI_inter`, `optBalancedRedundancy_D_I_eq_balancedSpaceRedundancy` |
| Corollary  (`main.tex:328-330`) | `ballInterCard_DI_mem`, `ballInterCard_DI_eq_four_iff`, `optBalancedRedundancy_DI_eq_balancedSpaceRedundancy` |
| Proposition  (`main.tex:334-342`) | `ballInterCard_SDI_mem_of_dist_two`, `ballInterCard_SDI_eq_four_iff_of_dist_two`, `ballInterCard_SDI_eq_three_iff_of_dist_two`, `ballInterCard_SDI_le_two_of_four_le_dist`, `ballInterCard_SDI_eq_two_iff_of_four_le_dist`, `ballInterCard_SD_eq_SI`, `optBalancedRedundancy_SDI_eq_balancedSpaceRedundancy` |
| Proposition  (`main.tex:344-351`) | `ballInterCard_edit_mem`, `ballInterCard_edit_mem_of_dist_two`, `ballInterCard_edit_eq_six_iff_of_dist_two`, `ballInterCard_edit_eq_four_iff_of_dist_two`, `ballInterCard_edit_mem_of_four_le_dist`, `ballInterCard_edit_eq_four_iff_of_four_le_dist`, `optBalancedRedundancy_edit_eq_balancedSpaceRedundancy` |
| Proposition  (`main.tex:355-362`) | `lowerbound_typeA`, `lowerbound_typeB`, `lowerbound_typeB_one` |
| Definition  (`main.tex:378-381`) | `bvtCode` |
| Lemma  (`main.tex:404-407`) | `fractional_duality` |
| Lemma  (`main.tex:424-435`) | `card_balancedWords_runCount_eq`, `card_delBallAmbient_runCount_eq` |
| Theorem  (`main.tex:437-444, 491-498`) | `deletion1_counterexample_two`, `deletion1_counterexample_two_false`, `deletion1_repaired` |
| Lemma  (`main.tex:459-489`) | `estimate_sum_ineq` |
| Remark  (`main.tex:500-511`) | `bvtCode_isBalancedReconstructionCode_one`, `pigeonhole_maxBalancedReconSize_D`, `re1_lower_ratio_ge`, `re1_upper_ratio_le`, `re1_ratio_limits` |
| Theorem  (`main.tex:517-520`) | `redundancy_DI1_bounds`, `redundancy_DI1_isBigO` |
| Definition  & examples (`main.tex:537-545, 647-649`) | `HasPeriod`, `periodicFreeBalancedWords`, `periodicFreeBalancedWords_six_one_two_card`, `inversionCount`, `example_inversionCount` |
| Lemma  (`main.tex:549-574`) | `card_periodicFreeBalancedWords_one_ge`, `card_periodicFreeBalancedWords_one_clog_ge` |
| Lemma  (`main.tex:576-612`) | `card_periodicFreeBalancedWords_two_ge`, `card_periodicFreeBalancedWords_two_clog_ge` |
| Theorem  (`main.tex:653-673`) | `c2Code_isBalancedReconstructionCode_D_I`, `redundancy_D_I_two_isBigO`, `redundancy_D_I_characterization` |
| Theorem  (`main.tex:677-689`) | `c2Code_isBalancedReconstructionCode_DI`, `redundancy_DI_le_two_isBigO`, `redundancy_DI_three_four_isBigO`, `redundancy_DI_characterization` |
| Corollary  (`main.tex:695-698`) | `redundancy_SDI1_bounds`, `redundancy_SDI1_isBigO` |
| Theorem  (`main.tex:702-730`) | `d2Code_isBalancedReconstructionCode`, `parityEvenPosCode_isBalancedReconstructionCode_SDI`, `redundancy_SDI_three_isBigO`, `redundancy_SDI_four_bounds_and_tendsto`, `redundancy_SDI_characterization` |
| Theorem  (`main.tex:738-744`) | `bltCode_isBalancedReconstructionCode_one`, `redundancy_E1_bounds`, `redundancy_E1_isBigO` |
| Theorem  for $B^{\mathrm{edit}}$ (`main.tex:748-771`) | `e2Code_isBalancedReconstructionCode`, `parityEvenPosCode_isBalancedReconstructionCode_edit`, `redundancy_edit_three_four_isBigO`, `redundancy_edit_five_six_bounds_and_tendsto`, `redundancy_edit_characterization` |
| Section 5 normalized redundancy $\rho'_b$ (`main.tex:780-782`) | `normBalancedRedundancy`, `normBalancedRedundancy_eq_sub`, `normBalancedRedundancy_one_isBigO`, `normBalancedRedundancy_mid_isBigO`, `normBalancedRedundancy_const_tendsto_one` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2207_00832'
lake exe axioms --module 'Papers.arxiv_2207_00832'
```

## Formalization Notes

This file documents mathematical and notational discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2207.00832v1`) of Rongsheng Wu and Xiande Zhang, *Balanced reconstruction codes for single edits*, under the paper's standing assumptions, together with compiling counterexamples and repaired statements in `Papers/arxiv_2207_00832/`.

### 1. Theorem  (`main.tex:437-444, 497`): $n = 2$ denominator and unbound $N$

- **Compiled source**: Theorem  (`main.tex:437-444`) states:
  > Let $n \ge 2$ be even. Then the maximum size of a balanced $(n, 1; B^{\mathrm{D}})$-reconstruction code satisfies $A^{\mathrm{D}}(n) \le \frac{2(\binom{n}{n/2} - 2)}{n - 2}$. Consequently, the optimal redundancy $\rho_b(n, N; B^{\mathrm{D}})$ is at least $\frac{3}{2}\log_2 n - O(1)$.
- **Discrepancy**:
  1. At $n = 2$ (which satisfies the hypothesis "$n \ge 2$ even"), the denominator $n - 2$ vanishes while $A^{\mathrm{D}}(2) = 1$ (since $U_2 = \{01, 10\}$ and $B^{\mathrm{D}}(01) = B^{\mathrm{D}}(10) = \{0, 1\}$). Under totalized real division ($x / 0 = 0$), the literal inequality evaluates to $1 \le 0$. In the proof, `main.tex:455` also multiplies by $\frac{4}{n - 2}$, and Lemma  (`main.tex:427`) indexes run counts $2 \le i \le n - 1$, which is empty at $n = 2$.
  2. Lines `main.tex:443` and `main.tex:497` write $\rho_b(n, N; B^{\mathrm{D}})$ with an unbound parameter $N$ instead of $N = 1$; for $N \ge 3$, Proposition  gives $\rho_b(n, N; B^{\mathrm{D}}) = \Delta = \frac{1}{2}\log_2 n + \Theta(1)$, which is strictly smaller than $\frac{3}{2}\log_2 n - O(1)$.
- **Lean counterexamples & repair**:
  - `Papers.arxiv_2207_00832.deletion1_counterexample_two` (`Papers/arxiv_2207_00832/DeletionSingleRead.lean`): proves `Even 2 ∧ maxBalancedReconSize 2 1 .D = 1 ∧ (2 : ℕ) - 2 = 0`.
  - `Papers.arxiv_2207_00832.deletion1_counterexample_two_false` (`Papers/arxiv_2207_00832/DeletionSingleRead.lean`): disproves the literal $n = 2$ inequality.
  - `Papers.arxiv_2207_00832.deletion1_counterexample_N_ge_three` (`Papers/arxiv_2207_00832/DeletionMultiRead.lean`): shows that for every $N \ge 3$ and any constant $C_0$, there exists even $n = 2k \ge 4$ with $\rho_b(2k, N; B^{\mathrm{D}}) < \frac{3}{2}\log_2(2k) - C_0$.
  - `Papers.arxiv_2207_00832.deletion1_repaired` (`Papers/arxiv_2207_00832/DeletionSingleRead.lean`): proves the sharp bound $A^{\mathrm{D}}(n) \le \frac{2(\binom{n}{n/2} - 2)}{n - 2}$ and $\rho_b(n, 1; B^{\mathrm{D}}) \ge \frac{3}{2}\log_2 n - 2$ for all even $n \ge 4$.

### 2. Proposition (iii) (`main.tex:360`): literal Type-B confusability with $m = 1$

- **Compiled source**: Definition  (`main.tex:299-300`) defines Type-A confusability for $m \ge 1$ and Type-B confusability for $m \ge 2$ ($\{01^m, 1^m 0\}$ or $\{10^m, 0^m 1\}$). Proposition (iii) (`main.tex:360`) then states:
  > If every pair of distinct words in $\mathcal{C}$ are not Type-B-confusable with $m = 1$, then the redundancy of $\mathcal{C}$ is at least $\Delta + 1 - o(1)$.
- **Discrepancy**: Because Definition  restricts Type-B confusability to $m \ge 2$, no distinct pair in $U_n$ can literally be Type-B-confusable with $m = 1$; thus the full balanced space $\mathcal{C} = U_{2k}$ vacuously satisfies the literal hypothesis while having redundancy $\Delta < \Delta + 1 - o(1)$. As the authors clarify in the proof of Theorem  (`main.tex:729`, *"otherwise the two words are Type-A-confusable with $m = 1$"*), $\{01^1, 1^1 0\} = \{(01)^1, (10)^1\}$ is Type-A confusability with $m = 1$.
- **Lean counterexample & repair**:
  - `Papers.arxiv_2207_00832.lowerbound_typeB_one_literal_false` (`Papers/arxiv_2207_00832/ConfusabilityBounds.lean`): proves `∀ x y, ¬ TypeBConfusable x y 1` while `balancedWords (2 * k)` has redundancy `balancedSpaceRedundancy (2 * k) < balancedSpaceRedundancy (2 * k) + 1 - 1 / 2`.
  - `Papers.arxiv_2207_00832.lowerbound_typeB_one` (`Papers/arxiv_2207_00832/ConfusabilityBounds.lean`): formalizes Proposition (iii) under the intended hypothesis `¬ TypeAConfusable x y 1`.

### 3. Section 2.2 Example (`main.tex:305`): common suffix in $U_6$

- **Compiled source**: The example at `main.tex:305` states that $\mathbf{x}' = 111000$ and $\mathbf{y}' = 101100$ in $U_6$ are Type-B-confusable with $m = 2$, $\mathbf{u} = 1$, and $\mathbf{v} = 0$.
- **Discrepancy**: Concatenating $\mathbf{u} = 1$, a length-3 Type-B block $\mathbf{c} \in \{110, 011, 100, 001\}$, and $\mathbf{v} = 0$ yields length $5 \ne 6$. The actual common suffix is $\mathbf{v} = 00$ ($\mathbf{x}' = 1 \cdot 110 \cdot 00$, $\mathbf{y}' = 1 \cdot 011 \cdot 00$).
- **Lean counterexample & repair**:
  - `Papers.arxiv_2207_00832.example_typeBConfusable_suffix_zero_false` (`Papers/arxiv_2207_00832/BallIntersections.lean`): disproves the $\mathbf{v} = 0$ decomposition for `exampleTypeBX`.
  - `Papers.arxiv_2207_00832.example_typeBConfusable` (`Papers/arxiv_2207_00832/BallIntersections.lean`): verifies `TypeBConfusable exampleTypeBX exampleTypeBY 2` with $\mathbf{u} = 1$ and $\mathbf{v} = 00$.

### 4. Proofs of Theorems  and  (`main.tex:664-668, 688`): odd parameter $P$

- **Compiled source**: In the proof of Theorem  (`main.tex:664-668`, reused at `main.tex:688`), the authors define $\mathcal{C}_2(n, t, P) = \{\mathbf{c} \in \mathcal{R}_2^b(n, 2, P) : \mathrm{Inv}(\mathbf{c}) \equiv t \pmod{1 + P / 2}\}$ specifying *"where $t \in \mathbb{Z}_{1 + P / 2}$ and $P$ is even"*, and then instantiate $P = 2\lceil \log_2 n \rceil + 3$ to apply Lemma  and deduce $|\mathcal{C}_2(n, t, P)| \ge \binom{n}{n/2} / (2 + P)$. (Similarly, `main.tex:765` prints $\lceil 2\log_2 n \rceil + 3$ before writing $2\lceil \log_2 n \rceil + 3$ at `main.tex:766` for $\mathcal{E}_2$, where the modulus $1 + P$ does not require $P$ to be even.)
- **Discrepancy**: $P = 2\lceil \log_2 n \rceil + 3$ is always odd, so $P / 2 \notin \mathbb{Z}$ and under integer division $2(1 + \lfloor P / 2 \rfloor) = P + 1 \ne 2 + P$.
- **Lean counterexample & repair**:
  - `Papers.arxiv_2207_00832.dIRedundancy_proof_param_odd_false` (`Papers/arxiv_2207_00832/DeletionMultiRead.lean`): confirms `¬ Even (2 * Nat.clog 2 n + 3)` and `2 * (1 + (2 * Nat.clog 2 n + 3) / 2) ≠ 2 + (2 * Nat.clog 2 n + 3)`.
  - `Papers.arxiv_2207_00832.exists_c2Code_card_ge` (`Papers/arxiv_2207_00832/DeletionMultiRead.lean`): repairs the proof using the even parameter $P = 2\lceil \log_2 n \rceil + 4$, obtaining $\mathcal{R}_2^b(n, 2, 2\lceil \log_2 n \rceil + 3) \subseteq \mathcal{R}_2^b(n, 2, 2\lceil \log_2 n \rceil + 4)$ by monotonicity (`periodicFreeBalancedWords_mono_m`) and exact division $2(1 + P / 2) = 2 + P$.
