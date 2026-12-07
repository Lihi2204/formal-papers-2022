# An inductive proof of the Bollobás two family theorem (`arXiv:2210.17072v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sayan Goswami, *"An inductive proof of the Bollobás two family theorem"*
(`arXiv:2210.17072v1`, staged TeX source dated `2022-10-31`).

## Source & Attribution

- **Title**: An inductive proof of the Bollobás two family theorem
- **Author**: Sayan Goswami (The Institute of Mathematical Sciences, Chennai)
- **Copyright**: Copyright © 2022 Sayan Goswami (retained by the author under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2210.17072](https://arxiv.org/abs/2210.17072)
  (`arXiv:2210.17072v1`, `math.CO`, staged TeX source dated `2022-10-31`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Both the source work and this adapted work are provided as-is and
  without warranties of any kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2210_17072.lean`,
  `Papers/arxiv_2210_17072/InductiveProof.lean`, `Papers/arxiv_2210_17072/Errata.lean`, and
  `README.md`) is an AI-generated adaptation translating the theorem and inductive argument of
  the preprint into Lean 4, with the inductive step and empty-set reduction repaired as documented
  under `## Formalization Notes` below. No endorsement by or affiliation with the original author
  or copyright holder is implied.

## Mathematical Scope

Theorem 1 of `main.tex` (`arXiv:2210.17072v1`, Bollobás's two-family
theorem) is formalized completely and unconditionally via induction on the ambient ground-set
cardinality, reusing the cross-disjoint set-pair predicate `Finset.IsCrossDisjointPairs` from
`PaperLib.Combinatorics.FormalizedPaper.SetPair`. Two repairable proof-step gaps in the
preprint's attempted inductive argument are formalized with compiling standard-Lean-axioms
counterexamples in `Papers/arxiv_2210_17072/Errata.lean` and repaired in
`Papers/arxiv_2210_17072/InductiveProof.lean` (see `## Formalization Notes`).

## Formalization Notes

Theorem 1 itself holds unconditionally as intended (noting that `main.tex:98` omits `i ≠ j` on
$A_i \cap B_j \neq \emptyset$ as an obvious typographical slip in quoting Bollobás's two-family
theorem, which is supplied explicitly as `i ≠ j` in
`Papers.arxiv_2210_17072.bollobas_two_family_Icc`). Two intermediate assertions inside
`\begin{proof}` in `main.tex` (`arXiv:2210.17072v1`) do not hold in
general under all standing hypotheses; both are documented with compiling standard-Lean-axioms
counterexamples in `Papers/arxiv_2210_17072/Errata.lean` and sharply repaired in
`Papers/arxiv_2210_17072/InductiveProof.lean`:

1. **Conditional-probability and expectation step (`main.tex:113-130`, `arXiv:2210.17072v1`)**:
   - *Source passage*: For $x \in X = \{1, \dots, n\}$ and
     $\mathcal{G}_1(x) = \{A_i \in \mathcal{F}_1 : x \notin A_i \text{ and } x \in B_i\}$, the
     proof writes
     $$\mathbb{E}\!\left(\sum_{A_i \in \mathcal{G}_1(x)} \frac{1}{\binom{|A_i| + |B_i| - 1}{|A_i|}}\right)
     = \sum_{A_i \in \mathcal{F}_1} \mathbb{P}\bigl(A_i \in \mathcal{G}_1(x)\bigr) \cdot \frac{1}{\binom{|A_i| + |B_i| - 1}{|A_i|}}
     = \sum_{A_i \in \mathcal{F}_1} \mathbb{P}(x \in B_i \mid x \in A_i \cup B_i) \cdot \frac{1}{\binom{|A_i| + |B_i| - 1}{|A_i|}}
     = \sum_{A_i \in \mathcal{F}_1} \frac{1}{\binom{|A_i| + |B_i|}{|A_i|}}.$$
   - *Mathematical divergence and counterexamples*: For $x$ drawn uniformly from $X$,
     $\mathbb{P}(A_i \in \mathcal{G}_1(x)) = |B_i| / |X|$, whereas
     $\mathbb{P}(x \in B_i \mid x \in A_i \cup B_i) = |B_i| / (|A_i| + |B_i|)$, which differ
     whenever $A_i \cup B_i \subsetneq X$ and $B_i \neq \emptyset$ (unlike Frankl's LYM proof,
     where $B_i = X \setminus A_i$). Since $A_i \cup B_i$ varies with $i$, no single probability
     distribution on $X$ satisfies $\mathbb{P}(x \in B_i) = |B_i| / (|A_i| + |B_i|)$ across all $i$.
     In `Papers/arxiv_2210_17072/Errata.lean`:
     - `Papers.arxiv_2210_17072.isCrossDisjointPairs_paperSubfamilyIndices_erase` and
       `Papers.arxiv_2210_17072.paperSubfamilyIndices_subset_erase` confirm that
       $(\mathcal{G}_1(x), \mathcal{G}_2(x))$ (`main.tex:109-112`) preserves cross-disjointness and
       support over $X \setminus \{x\}$.
     - `Papers.arxiv_2210_17072.exists_counterexample_paper_expectation_ne` gives $X = \{1, 2, 3\}$
       (`Finset.Icc 1 3`), $m = 2$, $A_0 = \{1\}$, $B_0 = \{2\}$, $A_1 = \{2\}$, $B_1 = \{1, 3\}$
       (all hypotheses of Theorem 1 with $B_i \ne \emptyset$), where $|B_0|/|X| = 1/3 \ne 1/2 =
       |B_0|/|A_0 \cup B_0|$ and the uniform expectation over $x \in X$ equals $2/3 \ne 5/6$.
     - `Papers.arxiv_2210_17072.not_exists_prob_weights_paper_step` proves that on the same family
       no normalized real weight function $w$ on $X$ ($\sum_{x \in X} w(x) = 1$) can satisfy
       $\sum_{x \in B_i} w(x) = |B_i| / (|A_i| + |B_i|)$ for both $i$.
   - *Sharp repair (`Papers/arxiv_2210_17072/InductiveProof.lean`)*: When $m \ge 2$ (so every
     $B_i \ne \emptyset$), restricting instead to $\mathcal{H}_1(x) = \{A_i \in \mathcal{F}_1 : x \notin A_i\}$
     and $\mathcal{H}_2(x) = \{B_i \setminus \{x\} : A_i \in \mathcal{H}_1(x)\}$ preserves
     cross-disjointness over $X \setminus \{x\}$
     (`Papers.arxiv_2210_17072.isCrossDisjointPairs_filter_notMem_erase`) and splits
     $x \in X \setminus A_i$ into $x \in B_i$ and $x \in X \setminus (A_i \cup B_i)$ to give
     `Papers.arxiv_2210_17072.sum_erase_inv_choose_eq_card_mul`, proving Theorem 1 by induction
     on $|X|$ (`Papers.arxiv_2210_17072.sum_inv_choose_add_le_one_of_subset_inductive` and
     `Papers.arxiv_2210_17072.bollobas_two_family_Icc`).

2. **Empty-right exception scope (`main.tex:106-108`, `arXiv:2210.17072v1`)**:
   - *Source passage*: After defining $\mathcal{G}_1(x)$, the proof remarks that *"for every pair
     (except the family $\mathcal{F}_1 = \{X\}$ and $\mathcal{F}_2 = \{\emptyset\}$, where the
     result trivially true) of $(A_i, B_i)$ one such $x \in X$ exists, infact every $x \in B_i$
     will work."*
   - *Mathematical divergence and counterexample*: Any single-pair family with $B_0 = \emptyset$ and
     $A_0 \subsetneq X$ satisfies all hypotheses of Theorem 1 with
     $(\mathcal{F}_1, \mathcal{F}_2) \ne (\{X\}, \{\emptyset\})$ yet has $B_0 = \emptyset$.
     `Papers.arxiv_2210_17072.exists_counterexample_empty_right_not_full` exhibits $X = \{1, 2\}$
     (`Finset.Icc 1 2`), $m = 1$, $A_0 = \{1\} \ne X$, $B_0 = \emptyset$, where
     $\mathcal{G}_1(x) = \emptyset$ for all $x \in X$ (uniform expectation $0 \ne 1$).
   - *Sharp repair (`Papers/arxiv_2210_17072/InductiveProof.lean`)*: Whenever some $B_i = \emptyset$,
     cross-disjointness forces $m \le 1$
     (`Papers.arxiv_2210_17072.card_le_one_of_isCrossDisjointPairs_exists_empty_right`), for which
     the bound holds immediately; dispatching $m \le 1$ first guarantees $B_i \ne \emptyset$ for
     every $i$ entering the inductive step.

## Module Map & Source Correspondence

| Source (`main.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Theorem 1 statement (lines 94–100) | `Papers/arxiv_2210_17072/InductiveProof.lean` | `Papers.arxiv_2210_17072.bollobas_two_family_Icc`, `Papers.arxiv_2210_17072.sum_inv_choose_add_le_one_inductive`, `Papers.arxiv_2210_17072.isCrossDisjointPairs_injective_left`, `Papers.arxiv_2210_17072.isCrossDisjointPairs_injective_right`, `Papers.arxiv_2210_17072.exists_bollobas_two_family_Icc_eq_one` |
| Repaired inductive proof (lines 102–132) | `Papers/arxiv_2210_17072/InductiveProof.lean` | `Papers.arxiv_2210_17072.subsingleton_of_isCrossDisjointPairs_exists_empty_right`, `Papers.arxiv_2210_17072.card_le_one_of_isCrossDisjointPairs_exists_empty_right`, `Papers.arxiv_2210_17072.isCrossDisjointPairs_filter_notMem_erase`, `Papers.arxiv_2210_17072.sum_erase_inv_choose_eq_card_mul`, `Papers.arxiv_2210_17072.sum_inv_choose_add_le_one_of_subset_inductive` |
| Subfamily `𝒢₁(x)` check & proof-step notes (lines 105–130) | `Papers/arxiv_2210_17072/Errata.lean` | `Papers.arxiv_2210_17072.paperSubfamilyIndices`, `Papers.arxiv_2210_17072.isCrossDisjointPairs_paperSubfamilyIndices_erase`, `Papers.arxiv_2210_17072.paperSubfamilyIndices_subset_erase`, `Papers.arxiv_2210_17072.exists_counterexample_paper_expectation_ne`, `Papers.arxiv_2210_17072.not_exists_prob_weights_paper_step`, `Papers.arxiv_2210_17072.exists_counterexample_empty_right_not_full` |
| Root umbrella export | `Papers/arxiv_2210_17072.lean` | Re-exports `InductiveProof` and `Errata` |
