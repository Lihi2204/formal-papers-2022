# Formalization of *An infinitary Zero sum theorem* (`arXiv:2202.01070`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Sayan Goswami's preprint *An infinitary Zero sum theorem* (`arXiv:2202.01070`, staged from `main.tex`, 2022-01-31).

---

### 1. Infinite-Range Hypothesis in the Main Theorem

- **Source location**: `main.tex`, Theorem 2 (`\begin{theorem}...\end{theorem}`, lines 144–161) and its proof (lines 170–174, 193–195).

#### Summary of Discrepancy

The statement of Theorem 2 asks for $m, n \in \mathbb{N}$ and "$m$ distinct sequences" $\langle x_{i,1} \rangle_{i=1}^\infty, \ldots, \langle x_{i,m} \rangle_{i=1}^\infty$, and asserts that for any central set $B \subseteq \mathbb{N}$ there exist sequences of finite sets $(F_{i,j})_{i=1}^\infty \subseteq \langle x_{i,j} \rangle_{i=1}^\infty$ satisfying:
1. $F_{i_1, j} \cap F_{i_2, j} = \emptyset$ for $i_1 \neq i_2$,
2. $|F_{i,j}| = n$ for all $i \in \mathbb{N}$,
3. $\sum_{t \in F_{i,j}} t \equiv 0 \pmod{n}$ for all $i \in \mathbb{N}$, and
4. $(F_{i_1, j_1} + z_{i_1, j_1}) + \cdots + (F_{i_k, j_k} + z_{i_k, j_k}) \subseteq B$ for all $i_1 < \cdots < i_k$ and $j_p \in \{1, \ldots, m\}$.

In the proof (lines 170–174 and 193–195), the argument selects a finite block of $(2n - 1)r$ distinct elements from each sequence $\langle x_{i,j} \rangle_{i=1}^\infty$ at the base step, and fresh blocks disjoint from $\bigcup_{i=1}^l F_{i,j}$ at stage $l + 1$. However, requiring only that the $m$ sequences be distinct from one another does not prevent individual sequences from having finite range (e.g., constant sequences $x_{i,1} = 1$ and $x_{i,2} = 2$). When $\mathrm{range}(x_{\cdot, j})$ is finite of size $M$:
- if $n > M$ (for instance $M = 1$, $n = 2$), no $n$-element subset $F_{i,j} \subseteq \mathrm{range}(x_{\cdot, j})$ exists at all;
- even for $n = 1$ (and $M = 1$), no infinite family of pairwise disjoint $1$-element subsets of $\mathrm{range}(x_{\cdot, j})$ exists.

#### Compiling Lean Counterexamples

Three counterexamples on genuine carriers (`ℕ+` and `ℕ`) satisfying every literal hypothesis of Theorem 2 are proved in `Papers/arxiv_2202_01070/MainTheorem.lean`:

- `Papers.arxiv_2202_01070.infinitary_zero_sum_literal_counterexample`: takes $m = 2$, $n = 2$, the two distinct sequences $x_{i,1} = 1$ and $x_{i,2} = 2$ in $\mathbb{N}_+$, and the central set $B = \mathbb{N}_+$ (`Set.univ`), and proves that no family $(F_{i,j})$ of subsets of $\mathrm{range}(x_{\cdot, j})$ satisfies $|F_{i,j}| = 2$.
- `Papers.arxiv_2202_01070.infinitary_zero_sum_literal_counterexample_one`: takes $m = 2$, $n = 1$, the same constant sequences, and $B = \mathbb{N}_+$, and proves that no pairwise disjoint family $(F_{i,j})$ of $1$-element subsets of $\mathrm{range}(x_{\cdot, j})$ exists.
- `Papers.arxiv_2202_01070.infinitary_zero_sum_literal_counterexample_nat`: proves the corresponding counterexample in `ℕ` for $m = 2$, $n = 2$.

#### Amended Statements

1. **Sharp repaired value-set theorem (`Papers.arxiv_2202_01070.infinitary_zero_sum_theorem`, `_injective`, `_nat`)**: adds the exact necessary and sufficient condition `(∀ j : Fin m, (Set.range (x j)).Infinite)` (which holds in particular whenever each sequence has pairwise distinct terms, `Function.Injective (x j)`), and drops the unnecessary distinctness assumption across distinct indices $j_1 \neq j_2$.
2. **Unconditional index-set formulation (`Papers.arxiv_2202_01070.infinitary_zero_sum_indexed_theorem`)**: for completely arbitrary sequences `x : Fin m → ℕ+ → ℕ+` without any infinite-range assumption, constructs pairwise disjoint $n$-element *index* finsets `H i j : Finset ℕ+` satisfying $n \mid \sum_{t \in H_{i,j}} x_{t,j}$ and shifted sumsets of `((H (i p) (j p)).image (x (j p)))` inside $B$.

## Source & Attribution

- **Title**: *An infinitary Zero sum theorem*
- **Author**: Sayan Goswami
- **Source**: [arXiv:2202.01070v1](https://arxiv.org/abs/2202.01070) (`https://arxiv.org/abs/2202.01070`, staged from `main.tex`, dated 2022-01-31)
- **Copyright**: Copyright © 2022 Sayan Goswami (retained under the Creative Commons license).
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications**: This directory and its Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint, including a sharp repair to Theorem 2 and formal proofs of all supporting Stone–Čech semigroup and Ramsey subset properties as documented in `## Formalization Notes`.
- **Non-endorsement**: Adapted and published without endorsement by the original author.

## Scope

This formalization covers all mathematical content in `main.tex`, verified in Lean 4 (`v4.36.0`) using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Finite $r$-partition Erdős–Ginzburg–Ziv lemmas** (Introduction, lines 74–79): both the linear $(2n - 1)r$ threshold and the quadratic $rn^2$ threshold.
2. **Algebra of the Stone–Čech compactification $\beta S$** (lines 89–114): compact Hausdorff right topological semigroup structure on `Ultrafilter S`, topological center containment of principal ultrafilters, right/left/two-sided ideals, maximal subgroups $R \cap L$ and their isomorphisms, minimal kernel $K(\beta S)$, minimal idempotents, and `Ultrafilter.betaAddStar` absorption.
3. **Thick, syndetic, piecewise syndetic, and central subsets** (Definition 1, lines 115–143): full equivalence between piecewise syndeticity and syndetic-intersection-thick decompositions in arbitrary semigroups, partition regularity, and all concrete examples on $\mathbb{N}_+$ ($\bigcup_n [2^n, 2^n + n]$, even and odd numbers, and $2\mathbb{N}_+ \cap \bigcup_n [2^n, 2^n + n]$).
4. **Main Infinitary Zero-Sum Theorem** (Theorem 2, lines 144–199):
   - The literal statement in `main.tex` asks for pairwise disjoint $n$-element value subsets $(F_{i,j})$ drawn from "$m$ distinct sequences" without assuming each sequence takes infinitely many distinct values; counterexamples for finite-range constant sequences are formalized in `MainTheorem.lean` and documented in `## Formalization Notes`.
   - The repaired main theorem (`infinitary_zero_sum_theorem`, plus injective and zero-indexed `ℕ` variants) adds the sharp condition `(∀ j, (Set.range (x j)).Infinite)`, and an unconditional index-set formulation (`infinitary_zero_sum_indexed_theorem`) is also proved for arbitrary sequences without infinite range.
   - A concrete joint-satisfiability witness (`infinitary_zero_sum_witness_even`) instantiates the main theorem on the nontrivial proper central set of even positive integers with $m = 2$, $n = 3$.

## Module Structure

| File | Role |
|:--- |:--- |
| [Preliminaries.lean](Papers/arxiv_2202_01070/Preliminaries.lean) | Finite $r$-partition EGZ lemmas, nonempty semigroup finite sums `finAdd` and pointwise set sumsets, Definition 1 concrete examples on `ℕ+`, and simultaneous EGZ block extraction for piecewise syndetic sets. |
| [MainTheorem.lean](Papers/arxiv_2202_01070/MainTheorem.lean) | Coherent `Nat.rec` prefix-tower construction, repaired main theorem on `ℕ+` and `ℕ`, injective specialization, unconditional indexed formulation, nontrivial even-integers witness, and literal counterexamples. |
| [../arxiv-2202.01070.lean](Papers/arxiv_2202_01070/) | Top-level Lean module re-exporting `Preliminaries` and `MainTheorem`. |

## Key Declarations

In namespace `Papers.arxiv_2202_01070`:

- `erdos_ginzburg_ziv_fin_partition`, `erdos_ginzburg_ziv_fin_partition_sq`: finite $r$-partition Erdős–Ginzburg–Ziv corollaries.
- `finAdd`, `mem_finAdd_set_iff`, `finAdd_shift_set_subset_iff`: nonempty finite sums and pointwise shifted sumsets.
- `definition_one_thick_example`, `definition_one_syndetic_examples`, `definition_one_piecewise_syndetic_example`: concrete examples from Definition 1 on `ℕ+`.
- `infinitary_zero_sum_theorem`, `infinitary_zero_sum_theorem_injective`, `infinitary_zero_sum_theorem_nat`: repaired infinitary zero-sum theorems on `ℕ+` and `ℕ`.
- `infinitary_zero_sum_indexed_theorem`: unconditional indexed formulation for arbitrary sequences on `ℕ+`.
- `infinitary_zero_sum_witness_even`: nontrivial witness on `2ℕ+` ($m = 2$, $n = 3$).
- `infinitary_zero_sum_literal_counterexample`, `infinitary_zero_sum_literal_counterexample_one`, `infinitary_zero_sum_literal_counterexample_nat`: counterexamples to the un-repaired literal statement.
