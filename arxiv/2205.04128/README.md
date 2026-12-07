# A Note on Additive Complements (`arXiv:2205.04128`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fang-Yu Ma, *"A Note on Additive Complements"* (`arXiv:2205.04128`).

## Source & Attribution

- **Title**: *A Note on Additive Complements*
- **Author(s)**: Fang-Yu Ma
- **Copyright**: Copyright © 2022 Fang-Yu Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.04128 (`arXiv:2205.04128v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, and theorem in `main.tex` is
formalized without `sorry` inside `namespace Papers.arxiv_2205_04128` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), reusing the canonical additive-combinatorics
carriers from `PaperLib.Combinatorics.Additive.AdditiveComplement` and
`PaperLib.Combinatorics.Additive.PerfectComplement` (`Set.natCount`, `Set.realCount`,
`Set.IsAdditiveComplement`, `Set.mixedRadixEvenSet`, `Set.mixedRadixOddSet`, `Nat.mixedRadixProd`,
`Nat.mixedRadixEval`) together with `Mathlib`.

Two minor statement omissions in Section 3 (Lemmas 3.4 and 3.5, where positive leading digits
$1 \le \varepsilon_{2k}$ and $1 \le \varepsilon_{2k+1}$ were implicitly assumed in the proofs but
omitted in the lemma statements) are resolved by proving explicit counterexamples to the unguarded
statements alongside sharp repaired versions under the intended leading-digit hypotheses; see
[Formalization Notes](#formalization-notes). All downstream results (`Lemma 2.1`, `Lemma 2.2`, and `Theorems 1.1–1.3`)
follow faithfully from the repaired lemmas.

## Module Map

| File | Contents |
| :--- | :--- |
| [`../arxiv-2205.04128.lean`](Papers/arxiv_2205_04128/) | Root export module re-exporting all paper modules |
| [`Defs.lean`](Papers/arxiv_2205_04128/Defs.lean) | Admissible radix sequences `IsAdmissibleRadix`, Cantor complements `(compA, compB)`, extremal sequences `(seqY, seqZ)`, alternating sums `(termD, termDStar)`, ratio functions, and `scriptL` |
| [`AlternatingSums.lean`](Papers/arxiv_2205_04128/AlternatingSums.lean) | Alternating antitone sum bounds, `D_k`/`D_k^*` inequalities, quotient identities `y_k/a_{2k}` and `z_k/a_{2k+1}`, excess-count equivalence, and `EReal`/`ℝ` `limsup` bridges |
| [`CountingLemmas.lean`](Papers/arxiv_2205_04128/CountingLemmas.lean) | Unique mixed-radix representation (Lemma 3.1), exact counting formulas and extremal ratios (Lemma 3.2), and linear fractional monotonicity (Lemma 3.3) |
| [`ExtremalSetup.lean`](Papers/arxiv_2205_04128/ExtremalSetup.lean) | Shared parity-sum bound, three-term alternating bounds for `D_{2k}^*` and `D_{2k+1}^*`, and rational inequalities for Case 1 |
| [`ExtremalEven.lean`](Papers/arxiv_2205_04128/ExtremalEven.lean) | Counterexample `lemma_3_4_counterexample` and sharp repaired Lemma 3.4 (`IsAdmissibleRadix.ratioAB_le_seqY`) |
| [`ExtremalOdd.lean`](Papers/arxiv_2205_04128/ExtremalOdd.lean) | Counterexample `lemma_3_5_counterexample` and sharp repaired Lemma 3.5 (`IsAdmissibleRadix.ratioAB_le_seqZ`) |
| [`MainLemma.lean`](Papers/arxiv_2205_04128/MainLemma.lean) | Proofs of Lemma 2.1 (`lemma_2_1`), `scriptL` criterion, subsequence/off-subsequence `limsup` evaluation, and Lemma 2.2 (`lemma_2_2`) |
| [`BlockRadix.lean`](Papers/arxiv_2205_04128/BlockRadix.lean) | Block-concatenated radix construction, limit `deltaLimit`, `scriptL` interval bound in `(16/9, 2)`, and injectivity (`deltaLimit_injective`) |
| [`MainTheorems.lean`](Papers/arxiv_2205_04128/MainTheorems.lean) | Proofs of Theorem 1.1 (`theorem_1_1`), Theorem 1.2 (`theorem_1_2`), Theorem 1.3 (`theorem_1_3`), and `2 ∈ \mathcal{L}'` (`two_mem_derivedSet_scriptL`) |

## Source Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2205_04128.*`) | Notes |
| :--- | :--- | :--- |
| Additive complements & counting functions (`main.tex:46-49`) | `Set.IsAdditiveComplement`, `Set.natCount`, `Set.realCount` | Reused from `PaperLib.Combinatorics.Additive.AdditiveComplement` |
| Set $\mathcal{L}$ and $\mathcal{L}'$ (`main.tex:100-107`) | `scriptL`, `derivedSet scriptL` | `derivedSet` reused from `Mathlib.Topology.DerivedSet` |
| Theorem 1.1 (`main.tex:89-93`, proof `130-134`) | `theorem_1_1`, `two_mem_scriptL`, `IsAdmissibleRadix.limsup_erealRatioAB_eq_two_of_liminf_inv_eq_zero` | Uses `b_j = j + 1` via Lemma 2.1 |
| Theorem 1.2 (`main.tex:94-98`, proof `136-200`) | `theorem_1_2`, `exists_irrational_mem_scriptL`, `deltaLimit`, `deltaLimit_injective`, `blockRadix_ratio_mem_scriptL` | Uncountable injective family `(ℕ → Bool) → (16/9, 2) ∩ \mathcal{L}` |
| Observation $2 \in \mathcal{L}'$ (`main.tex:107`) | `two_mem_derivedSet_scriptL` | Proved unconditionally via `lemma_2_2_mem_scriptL` with `a = 2, l = 1, b = k + 4 → ∞` |
| Theorem 1.3 (`main.tex:108-110`, proof `225-228`) | `theorem_1_3` | Cluster points via `lemma_2_2_mem_scriptL` with odd `l = 2k + 1 → ∞` |
| Lemma 2.1 & $D_k$ (`main.tex:115-128`, proof `451-462`) | `lemma_2_1`, `termD`, `IsAdmissibleRadix.limsup_erealRatioAB_compA_compB`, `IsAdmissibleRadix.infinite_nat_excess_eq_one_compA_compB` | Constructed on `compA b`, `compB b` (`mixedRadixEvenSet`, `mixedRadixOddSet`) |
| Lemma 2.2 (`main.tex:202-223`) | `lemma_2_2`, `lemma_2_2_mem_scriptL` | Periodic radix blocks of odd length `l` |
| Lemma 3.1 (`main.tex:231-251`) | `IsAdmissibleRadix.existsUnique_finite_radix_repr` | Bridged to `Nat.existsUnique_mixedRadixEval` |
| Definitions $A, B, y_k, z_k$ (`main.tex:254-269`) | `compA`, `compB`, `seqY`, `seqZ` | Built on `Set.mixedRadixEvenSet` / `OddSet` and prefix maxima |
| Lemma 3.2 & $D_k^*$ (`main.tex:273-302`) | `termDStar`, `IsAdmissibleRadix.ratioAB_seqY`, `IsAdmissibleRadix.ratioAB_seqZ` | Exact counting formulas via `compA_natCount_eq`, `compB_natCount_eq`, `compA_natCount_of_between`, `compB_natCount_of_between` |
| Lemma 3.3 (`main.tex:304-308`) | `linear_frac_int_le` | Monotonicity of integer linear fractional maps |
| Lemma 3.4 (`main.tex:310-380`) | `lemma_3_4_counterexample`, `IsAdmissibleRadix.ratioAB_le_seqY` | Unguarded statement refuted when `ε_{2k} = 0`; sharp repair proved under `1 ≤ ε k` (see [Formalization Notes](#formalization-notes)) |
| Lemma 3.5 (`main.tex:382-449`) | `lemma_3_5_counterexample`, `IsAdmissibleRadix.ratioAB_le_seqZ` | Unguarded statement refuted when `ε_{2k+1} = 0`; sharp repair proved under `1 ≤ ε k` (see [Formalization Notes](#formalization-notes)) |

## Formalization Notes

This document records statement discrepancies identified during formalization of Fang-Yu Ma,
*"A Note on Additive Complements"* (`arXiv:2205.04128`,
`main.tex`), together with the corresponding counterexamples and
sharp repairs verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Missing positive leading-digit hypothesis in Lemma 3.4 (`main.tex:310-315`)

- **Source statement (`main.tex:310-315`)**:
  For the Cantor complements $A$ and $B$ associated with an admissible radix sequence $\{b_j\}$
  ($b_0 = 1$, $b_j \ge 2$ for $j \ge 1$), Lemma 3.4 states that if
  $$x = \varepsilon_0 + \varepsilon_2 a_2 + \varepsilon_4 a_4 + \dots + \varepsilon_{2k-2} a_{2k-2} + \varepsilon_{2k} a_{2k} \in A, \quad 0 \le \varepsilon_j \le b_{j+1} - 1,$$
  then
  $$\frac{A(x)B(x)}{x} \le \frac{A(y_k)B(y_k)}{y_k}.$$
- **Discrepancy**: The statement omits the intended non-vanishing leading-digit condition
  $\varepsilon_{2k} \ge 1$. When $\varepsilon_{2k} = 0$ is permitted (even restricting to positive
  integers $x > 0$ in $A$), $x$ can lie in a smaller mixed-radix block whose counting ratio exceeds
  $A(y_k)B(y_k)/y_k$. Notice that the proof immediately splits into Case 1 ($2 \le \varepsilon_{2k} \le b_{2k+1}-1$)
  and Case 2 ($\varepsilon_{2k} = 1$, since $x \neq y_k$), showing that $\varepsilon_{2k} \ge 1$ was
  tacitly assumed.
- **Formal disproof (`Papers.arxiv_2205_04128.lemma_3_4_counterexample` in `ExtremalEven.lean`)**:
  Take $b_0 = 1$, $b_j = 2$ for all $j \ge 1$, $k = 1$, $\varepsilon_0 = 1$, and $\varepsilon_2 = 0$.
  All standing and local hypotheses hold ($b$ is admissible, $0 \le \varepsilon_j \le b_{j+1}-1$,
  $x = 1 > 0$, $x \in A$), yet $A(1) = 2$, $B(1) = 1$, and $y_1 = 5$ ($A(5) = 4$, $B(5) = 2$), so
  $$\frac{A(1)B(1)}{1} = 2 > \frac{8}{5} = \frac{A(y_1)B(y_1)}{y_1}.$$
- **Sharp repair (`Papers.arxiv_2205_04128.IsAdmissibleRadix.ratioAB_le_seqY` in `ExtremalEven.lean`)**:
  Adding the leading-digit condition `1 ≤ ε k` (`1 ≤ ε_{2k}` in the source indexing) restores the
  inequality in full generality, and all downstream results (`Lemma 2.1`, `Lemma 2.2`, and
  `Theorems 1.1–1.3`) are proved using this repaired bound by selecting the largest index $k$ with
  nonzero digit.

### 2. Missing positive leading-digit hypothesis in Lemma 3.5 (`main.tex:382-387`)

- **Source statement (`main.tex:382-387`)**:
  Lemma 3.5 states that if
  $$x = \varepsilon_1 a_1 + \varepsilon_3 a_3 + \varepsilon_5 a_5 + \dots + \varepsilon_{2k-1} a_{2k-1} + \varepsilon_{2k+1} a_{2k+1} \in B, \quad 0 \le \varepsilon_j \le b_{j+1} - 1,$$
  then
  $$\frac{A(x)B(x)}{x} \le \frac{A(z_k)B(z_k)}{z_k}.$$
- **Discrepancy**: As in Lemma 3.4, the statement omits the leading-digit hypothesis
  $\varepsilon_{2k+1} \ge 1$ (while the proof immediately branches on $2 \le \varepsilon_{2k+1}$ and
  $\varepsilon_{2k+1} = 1$). When $\varepsilon_{2k+1} = 0$ is permitted with $x > 0$ in $B$, the
  inequality can fail.
- **Formal disproof (`Papers.arxiv_2205_04128.lemma_3_5_counterexample` in `ExtremalOdd.lean`)**:
  Take $b_0 = 1$, $b_j = 2$ for all $j \ge 1$, $k = 1$, $\varepsilon_1 = 1$, and $\varepsilon_3 = 0$.
  All standing and local hypotheses hold ($b$ is admissible, $0 \le \varepsilon_j \le b_{j+1}-1$,
  $x = 2 > 0$, $x \in B$), yet $A(2) = 2$, $B(2) = 2$, and $z_1 = 10$ ($A(10) = 4$, $B(10) = 4$), so
  $$\frac{A(2)B(2)}{2} = 2 > \frac{8}{5} = \frac{A(z_1)B(z_1)}{z_1}.$$
- **Sharp repair (`Papers.arxiv_2205_04128.IsAdmissibleRadix.ratioAB_le_seqZ` in `ExtremalOdd.lean`)**:
  Adding the leading-digit condition `1 ≤ ε k` (`1 ≤ ε_{2k+1}` in the source indexing) yields the
  intended inequality for all admissible radix sequences, and all downstream results follow without
  modification.
