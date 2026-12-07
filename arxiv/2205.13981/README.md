# Formalization of `arXiv:2205.13981v1` ($\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear codes: rank and kernel)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *$\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear codes: rank and kernel*
- **Author(s)**: Minjia Shi, Shukai Wang, Xiaoxiao Li
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2205.13981 (`arXiv:2205.13981v1`); arXiv cs.IT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the compiled mathematical content of `main.tex` (`arXiv:2205.13981v1`, Sections 1–5 up to `\end{document}`) in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms or unproved external hypotheses.

All compiled definitions, constructions, lemmas, propositions, theorems, remarks, and explicit matrix examples are formalized, including explicit disproofs and sharp repairs for minor statement discrepancies documented in [Formalization Notes](#formalization-notes):
- the typographical $\beta + \gamma + \kappa$ upper bound (corrected to $\beta + \delta + \kappa$) in Theorem 5(ii) and the Section 5 rank-bound display; and
- the omitted $s = \beta - (\gamma - \kappa) - \delta \ge 1$ condition when $\overline{k} \ge 1$ in Theorem 13(ii).

## Module Map

Root barrel module: [`Papers/arxiv_2205_13981.lean`](Papers/arxiv_2205_13981/) (`Papers.arxiv_2205_13981`).

| Module | Source Scope | Main Formalized Results |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2205_13981/Defs.lean) | Sec. 1–2 | Gray map $\phi$ & homogeneous isometry, $\Phi$, `ZpZp2AdditiveCode`, rank, kernel, `IsType`, Eq. (1), `IsGeneratorBasis`, `mixedInnerProd`, `dualCode` |
| [`Carry.lean`](Papers/arxiv_2205_13981/Carry.lean) | Sec. 2–3 | Carry maps $P, P'$, Gray additivity defect (Lemma 2, Remark 3), linearity criterion (Lemma 4), $p = 2, 3$ carry formulas |
| [`CodeType.lean`](Papers/arxiv_2205_13981/CodeType.lean) | Sec. 2 | Existence & uniqueness of code type, cardinality formulas, generator-basis existence, additive equivalence with $\mathbb{Z}_p^\gamma \times \mathbb{Z}_{p^2}^\delta$ |
| [`StandardMatrix.lean`](Papers/arxiv_2205_13981/StandardMatrix.lean) | Sec. 2 | Standard generator matrix $\mathcal{G}_S$, block decompositions, type existence characterization (Eq. (1)) |
| [`StandardForm.lean`](Papers/arxiv_2205_13981/StandardForm.lean) | Sec. 2 | Mixed permutation equivalence to standard form (Theorem 1) |
| [`DualType.lean`](Papers/arxiv_2205_13981/DualType.lean) | Sec. 1–2 | Dual code type $(\alpha, \beta; \alpha + \gamma - 2\kappa, \beta + \kappa - \gamma - \delta; \alpha - \kappa)$ and $\alpha = 0$ Euclidean dual |
| [`Kernel.lean`](Papers/arxiv_2205_13981/Kernel.lean) | Sec. 4 | Kernel characterization (Lemma 9), carry additivity (Lemma 10), additive kernel $\mathcal{K}(\mathcal{C})$, coset decomposition (Proposition 11) |
| [`KernelBounds.lean`](Papers/arxiv_2205_13981/KernelBounds.lean) | Sec. 4 | Kernel bounds (Lemma 12, Theorem 13(i)), Remark 15, literal Theorem 13(ii) disproof & sharp repair, Example 14 ($(\alpha, 9; 2, 5; 1)$) |
| [`RankBounds.lean`](Papers/arxiv_2205_13981/RankBounds.lean) | Sec. 3 | Componentwise multiplication, $\mathbb{Z}_3$-span generators (Theorem 5(i)), literal Theorem 5(ii) disproof & repair, $\mathbb{Z}_3\mathbb{Z}_9$-linearity of $\langle C \rangle$ (Theorem 5(iii)) |
| [`RankConstruction.lean`](Papers/arxiv_2205_13981/RankConstruction.lean) | Sec. 3 | Construction blocks $\bar{A}, \bar{B}, \bar{C}, \bar{D}, \bar{E}, M$, linear independence of carry monomials, Theorem 6, Example 7 ($(\alpha, \beta; 2, 4; 1)$), Remark 8 |
| [`RankKernelPairs.lean`](Papers/arxiv_2205_13981/RankKernelPairs.lean) | Sec. 5 | Lemma 16, Section 5 rank-upper-bound disproof & repair, Theorem 17, Example 18 / Table 1 and explicit matrices $S_{15,10}$–$S_{21,10}$ |

## Formalization Notes

This section records mathematical statement discrepancies found in the compiled text of Minjia Shi, Shukai Wang, and Xiaoxiao Li, *$\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear codes: rank and kernel* (`main.tex`, `arXiv:2205.13981v1`, lines 1–1125 up to `\end{document}`). All items below are repairable minor statement discrepancies: each literal claim is refuted under standard Lean axioms by a concrete counterexample satisfying all standing and local hypotheses, and its repaired form together with all downstream results is proved in full.

### 1. Rank upper bound $\beta + \gamma + \kappa$ vs. $\beta + \delta + \kappa$ (Theorem 5(ii) and Section 5)

- **Source locations**: `main.tex`, Theorem 5(ii) (line 385) and the Section 5 rank-bound display following Lemma 16 (line 900), `arXiv:2205.13981v1`.
- **Discrepancy**: Theorem 5(ii) (line 385) writes
  $$\mathrm{rank}(C) \in \left\{\gamma + 2\delta, \dots, \min\left(\beta + \gamma + \kappa,\; \gamma + \delta + \binom{\delta+1}{2} + \binom{\delta+2}{3}\right)\right\},$$
  and line 900 writes the same $\beta + \gamma + \kappa$ term in the rank bound for fixed kernel dimension. However, line 386 immediately writes $\overline{r} \le \min(\beta - (\gamma - \kappa) - \delta, \dots)$, which for $\mathrm{rank}(C) = \gamma + 2\delta + \overline{r}$ corresponds to $\beta + \delta + \kappa$ rather than $\beta + \gamma + \kappa$, and Theorem 6 (line 426; proof line 455) likewise uses $\beta + \delta + \kappa$.
- **Counterexamples & disproofs**: Whenever $\delta > \gamma$ and $\beta = \delta + \gamma - \kappa$, the general lower bound $\mathrm{rank}(C) \ge \gamma + 2\delta$ exceeds $\beta + \gamma + \kappa = \delta + 2\gamma$:
  - **Theorem 5(ii) (`main.tex:385`)**: At $(\alpha, \beta; \gamma, \delta; \kappa) = (1, 3; 1, 3; 1)$ over $\mathbb{Z}_3\mathbb{Z}_9$, all parameters are positive, Eq. (1) holds, and the standard-form code has type $(1, 3; 1, 3; 1)$ and $\mathrm{rank}(C) \ge 7 > 5 = \min(3 + 1 + 1,\; 1 + 3 + \binom{4}{2} + \binom{5}{3})$. Proven in `Papers.arxiv_2205_13981.th5_literal_counterexample` and `Papers.arxiv_2205_13981.th5_literal_disproof` (`RankBounds.lean`).
  - **Section 5 display (`main.tex:900`)**: At $(\alpha, \beta; \gamma, \delta; \kappa) = (1, 4; 1, 3; 1)$ with $\overline{k} = 1$, $\delta + \gamma = 4 < 5 = \beta + \kappa$, so a code of type $(1, 4; 1, 3; 1)$ with $\ker(C) = 6 = \gamma + 2\delta - 1$ exists (`Papers.arxiv_2205_13981.sec5_rank_upper_nonvacuity`), yet $\mathrm{rank}(C) \ge 8 > 6 = \min(4 + 1 + 1,\; 7 + \binom{1}{2} + \binom{3}{3})$. Proven in `Papers.arxiv_2205_13981.sec5_rank_upper_literal_counterexample` and `Papers.arxiv_2205_13981.sec5_rank_upper_literal_disproof` (`RankKernelPairs.lean`).
- **Repair**: Replace $\beta + \gamma + \kappa$ with $\beta + \delta + \kappa$, proved in `Papers.arxiv_2205_13981.IsType.codeRank_le_beta_add_delta_add_kappa`, `Papers.arxiv_2205_13981.IsType.codeRank_bounds` (`RankBounds.lean`), and `Papers.arxiv_2205_13981.IsType.codeRank_bounds_of_codeKernelDim_eq` (`RankKernelPairs.lean`).

### 2. Omitted strict inequality $\delta + \gamma < \beta + \kappa$ for $\overline{k} \ge 1$ in Theorem 13(ii)

- **Source location**: `main.tex`, Theorem 13(ii) (lines 674–676), `arXiv:2205.13981v1`.
- **Discrepancy**: Literal Theorem 13(ii) states that under parameter condition Eq. (1), for every $\overline{k} \in \{0, 1, \dots, \delta\}$ there exists a $\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear code $C$ of type $(\alpha, \beta; \gamma, \delta; \kappa)$ with $\ker(C) = \gamma + 2\delta - \overline{k}$. Its proof constructs a $\delta \times s$ block $S_k$ with $s = \beta - (\gamma - \kappa) - \delta$ (line 685), which requires $s \ge 1$ (i.e., $\delta + \gamma < \beta + \kappa$) whenever $\overline{k} \ge 1$.
- **Counterexample & disproof**: When $\delta + \gamma = \beta + \kappa$ (so $s = 0$), the $S$-block of $\mathcal{G}_S$ is empty, which forces $\{0\} \times (p\mathbb{Z}_{p^2})^\beta \subseteq \mathcal{C}$ for every standard-form code of that type. By Lemma 4, every $\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear code of that type is $\mathbb{Z}_p$-linear (`Papers.arxiv_2205_13981.IsType.isLinearCodeSet_of_add_eq`), so $\ker(C) = \gamma + 2\delta$ (`Papers.arxiv_2205_13981.IsType.codeKernelDim_eq_add_of_add_eq`) and no code has $\overline{k} \ge 1$. Explicitly, for type $(1, 1; 1, 1; 1)$ (inhabited in `Papers.arxiv_2205_13981.th13_nonvacuity`) and $\overline{k} = 1$, all positivity and Eq. (1) hypotheses hold, yet no code attains $\ker(C) = 2$. Proven for primes $p > 2$ in `Papers.arxiv_2205_13981.th13_literal_counterexample` and `Papers.arxiv_2205_13981.th13_literal_disproof` (and for arbitrary primes $p$ in `Papers.arxiv_2205_13981.th13_literal_disproof_prime`, `KernelBounds.lean`).
- **Repair**: Add the hypothesis $1 \le \overline{k} \to \delta + \gamma < \beta + \kappa$, yielding the sharp necessary and sufficient characterization `Papers.arxiv_2205_13981.IsType.exists_codeKernelDim_eq_iff` (`KernelBounds.lean`).
