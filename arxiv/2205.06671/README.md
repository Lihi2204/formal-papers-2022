# Improved Upper Bound on Independent Domination Number for Hypercubes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Debabani Chowdhury, Debesh K. Das, and Bhargab B. Bhattacharya,
*"Improved Upper Bound on Independent Domination Number for Hypercubes"* (`arXiv:2205.06671v1`),
verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Improved Upper Bound on Independent Domination Number for Hypercubes*
- **Author(s)**: Debabani Chowdhury, Debesh K. Das, Bhargab B. Bhattacharya
- **Copyright**: Copyright © 2022 Debabani Chowdhury, Debesh K. Das, Bhargab B. Bhattacharya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.06671 (`arXiv:2205.06671v1`); arXiv cs.DM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, procedure, lemma, theorem, worked example, and numerical benchmark in
`arXiv:2205.06671v1` is formalized on the canonical $n$-dimensional hypercube graph
`SimpleGraph.hypercubeGraph n : SimpleGraph (Fin n → Bool)` and canonical independent domination
invariants `SimpleGraph.IsIndepDominatingSet` and `SimpleGraph.indepDominationNumber` ($\alpha_n$),
with all proofs verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Sphere-packing lower bound (Section 2, Lemma 1)**:
   In $Q_n$, $|V_n| = 2^n$ and every vertex has degree $n$, so each vertex dominates at most
   $n + 1$ vertices in its closed neighborhood, yielding $2^n \le \alpha_n (n + 1)$,
   $\lfloor 2^n / (n + 1) \rfloor \le \alpha_n$ (`div_succ_le_indepDominationNumber`), and the
   ceiling refinement $\lceil 2^n / (n + 1) \rceil \le \alpha_n$
   (`ceil_div_succ_le_indepDominationNumber`).
2. **Procedure 1 — Dimension-increment doubling $Q_n \to Q_{n+1}$ (Section 3, Lemma 2, Lemma 3)**:
   Given an independent dominating set $S_n$ of $Q_n$ ($n \ge 1$), flipping the least significant
   bit produces a disjoint independent dominating set $S'_n$ of $Q_n$ of the same cardinality, and
   placing $S_n$ and $S'_n$ in opposite most-significant-bit subcubes yields an independent
   dominating set $S_{n+1}$ of $Q_{n+1}$ of cardinality $|S_{n+1}| = 2 |S_n|$
   (`procedure1`, `card_procedure1`, `isIndepDominatingSet_procedure1`), establishing
   $\alpha_{n+1} \le 2 \alpha_n$ (`indepDominationNumber_hypercubeGraph_succ_le`).
3. **Procedure 2 — Odd-dimension construction $Q_p \to Q_{2p+1}$ and Hamming dimensions (Section 4,
   Procedure 2, Lemma 4, Theorem 1, Lemma 5, Example 1, Table 1, Figure 1)**:
   Given an independent dominating set $S_p$ of $Q_p$, Procedure 2 ranges over all $2^p$ binary
   masks $A^N \in \{0, 1\}^p$ and codewords $s \in S_p$ to form $(2p + 1)$-bit vectors whose MSB
   is the parity of $A^N$, whose middle $p$ bits are $A^N$, and whose low $p$ bits are the
   conditional bitwise complement $A^N \oplus s$. The resulting set $S_{2p+1}$ has cardinality
   $2^p |S_p|$ (`card_procedure2`) and is an independent dominating set of $Q_{2p+1}$
   (`isIndepSet_procedure2`, `isDominatingSet_procedure2`, `isIndepDominatingSet_procedure2`).
   Iterating Procedure 2 from $Q_1$ and combining with the sphere-packing lower bound establishes
   $\alpha_n = 2^{n-k}$ for all $n = 2^k - 1, k > 0$
   (`indepDominationNumber_hypercubeGraph_eq_of_eq_pow_two_sub_one`).
4. **Improved upper bounds on dyadic subintervals and numerical benchmarks (Sections 5–6,
   Theorem 2, Theorem 3, Theorem 4, Table 2, Table 3)**:
   Starting from the explicit 12-element Stanton–Kalbfleisch independent dominating set of $Q_6$
   ($\alpha_6 \le 12 = 3 \times 2^{6 - 2 - 2}$, `stantonKalbfleischSet6`,
   `isIndepDominatingSet_stantonKalbfleischSet6`), iterating Procedure 2 along
   $n_k = 7 \times 2^{k-2} - 1$ ($k > 1$, where $n_{k+1} = 2 n_k + 1$) proves
   $\alpha_n \le 3 \times 2^{n - k - 2}$ for $n = 7 \times 2^{k-2} - 1$
   (`indepDominationNumber_le_of_eq_seven_mul_pow_sub_one`). Iterating Procedure 1 then gives
   $\alpha_n \le 3 \times 2^{n - k - 2} < 2^{n - k}$ for all
   $n \ge 7 \times 2^{k-2} - 1$ ($k > 1$, generalizing $7 \times 2^{k-2} - 1 \le n < 2^{k+1} - 1$,
   `indepDominationNumber_le_three_mul_pow_of_le`, `three_mul_pow_sub_two_lt_pow`) and
   $\alpha_n \le 2^{n - k}$ for all $n \ge 2^k - 1$ ($k > 0$, generalizing
   $2^k - 1 \le n < 7 \times 2^{k-2} - 1$, `indepDominationNumber_le_pow_sub_of_le`), together
   with the dyadic interval partitions `indepDominationNumber_dyadic_interval_cases` and
   `indepDominationNumber_le_of_pos`.

## Formalization Notes

- **Lemma 1 (parentheses and ceiling refinement)**: The source statement writes
  $\lfloor 2^n / n + 1 \rfloor$ without parentheses around $n + 1$, while the proof immediately
  uses $2^n / (n + 1)$. The formalization proves the intended floor bound
  $\lfloor 2^n / (n + 1) \rfloor \le \alpha_n$ (`div_succ_le_indepDominationNumber`), together with
  the multiplicative form $2^n \le \alpha_n (n + 1)$ and the sharper ceiling refinement
  $\lceil 2^n / (n + 1) \rceil \le \alpha_n$ (`ceil_div_succ_le_indepDominationNumber`).
- **Lemma 3 (target dimension in Procedure 1)**: The source statement of Lemma 3 refers to
  $S_{n+1}$ as an independent dominating set of $Q_n$, an evident typographical slip for $Q_{n+1}$
  (consistent with the opening sentence of Section 3). The formalization proves the intended
  statement that Procedure 1 maps any independent dominating set of $Q_{n+1}$ to an independent
  dominating set of $Q_{n+2}$ (`isIndepDominatingSet_procedure1`) and establishes
  $\alpha_{n+1} \le 2 \alpha_n$ for all $n \in \mathbb{N}$
  (`indepDominationNumber_hypercubeGraph_succ_le`).
- **Theorem 1 (general domination proof for Procedure 2)**: The source proof of domination for
  Procedure 2 argues by cardinality counting under the assumption that distinct vertices of $S_n$
  have pairwise disjoint neighborhoods ($N(v_1) \cap N(v_2) = \emptyset$), which holds for perfect
  Hamming codes ($n = 2^k - 1$) but not for arbitrary independent dominating sets. In Lean,
  `isDominatingSet_procedure2` is proved directly via a constructive vertex-by-vertex case analysis
  valid for any dominating set $S_p$ of $Q_p$ and all $p \in \mathbb{N}$.
- **Table 3 (`n = 60` typographical exponent)**: For $n = 60$ ($k = 5$), the Theorem 3 upper bound
  $\alpha_n \le 3 \times 2^{n - k - 2}$ evaluates to $3 \times 2^{60 - 5 - 2} = 3 \times 2^{53}$
  (improving $2^{60 - 5} = 2^{55}$), whereas Table 3 prints $3 \times 2^{57}$ as a typographical
  slip. The formalized Table 3 benchmarks in `UpperBounds.lean`
  (`indepDominationNumber_hypercubeGraph_fifty_five_to_sixty_two`) prove the exact bound
  $\alpha_{60} \le 3 \times 2^{53}$.

## Section-to-Module Mapping

| Paper Section (`arXiv:2205.06671v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction & small-dimension baselines) | `Papers/arxiv_2205_06671/IterativeConstruction.lean`, `Papers/arxiv_2205_06671/UpperBounds.lean` | `indepDominationNumber_hypercubeGraph_one`, `indepDominationNumber_hypercubeGraph_two`, `indepDominationNumber_hypercubeGraph_three`, `indepDominationNumber_hypercubeGraph_four`, `stantonKalbfleischSet6`, `indepDominationNumber_hypercubeGraph_six_le` |
| Section 2 (Concepts and techniques, Lemma 1) | `Papers/arxiv_2205_06671/IterativeConstruction.lean` | `card_hypercube_vertices`, `card_closedNeighborFinset_hypercubeGraph`, `two_pow_le_indepDominationNumber_mul_succ`, `div_succ_le_indepDominationNumber`, `ceil_div_succ_le_indepDominationNumber` |
| Section 3 (Procedure 1, Lemma 2, Lemma 3) | `Papers/arxiv_2205_06671/IterativeConstruction.lean` | `flipLSB`, `procedure1ShiftedSet`, `snocMSB`, `procedure1`, `card_procedure1`, `isIndepSet_procedure1`, `isDominatingSet_procedure1`, `isIndepDominatingSet_procedure1`, `indepDominationNumber_hypercubeGraph_succ_le`, `indepDominationNumber_hypercubeGraph_le_pow_sub_mul` |
| Section 4 (Procedure 2, Lemma 4, Theorem 1, Lemma 5, Example 1, Table 1, Figure 1) | `Papers/arxiv_2205_06671/OddDimensionConstruction.lean` | `wordParity`, `condComplement`, `procedure2Vector`, `splitOddDimEquiv`, `procedure2`, `card_procedure2`, `isIndepSet_procedure2`, `isDominatingSet_procedure2`, `isIndepDominatingSet_procedure2`, `indepDominationNumber_hypercubeGraph_two_mul_add_one_le`, `indepDominationNumber_hypercubeGraph_pow_two_sub_one`, `indepDominationNumber_hypercubeGraph_eq_of_eq_pow_two_sub_one`, `table1Set3`, `figure1Set3`, `isIndepDominatingSet_procedure2_table1Set3`, `isIndepDominatingSet_procedure2_figure1Set3`, `figure1_vector_example` |
| Section 5 (Theorem 2, Theorem 3, Theorem 4) | `Papers/arxiv_2205_06671/UpperBounds.lean` | `sevenMulPowSubOne`, `exists_isIndepDominatingSet_sevenMulPowSubOne`, `indepDominationNumber_le_of_eq_seven_mul_pow_sub_one`, `exists_isIndepDominatingSet_card_eq_three_mul_pow`, `indepDominationNumber_le_three_mul_pow_of_le`, `three_mul_pow_sub_two_lt_pow`, `exists_isIndepDominatingSet_card_eq_pow_sub`, `indepDominationNumber_le_pow_sub_of_le`, `rat_lt_seven_mul_zpow_sub_one_iff` |
| Section 6 (Summary, Table 2, Table 3) | `Papers/arxiv_2205_06671/UpperBounds.lean` | `nat_log_succ_eq_iff`, `four_mul_succ_lt_seven_mul_pow_iff`, `indepDominationNumber_dyadic_interval_cases`, `indepDominationNumber_le_of_pos`, `indepDominationNumber_hypercubeGraph_eight_to_twelve`, `indepDominationNumber_hypercubeGraph_thirteen_le`, `indepDominationNumber_hypercubeGraph_fourteen_le`, `indepDominationNumber_hypercubeGraph_fifteen`, `indepDominationNumber_hypercubeGraph_twenty_seven_to_thirty`, `indepDominationNumber_hypercubeGraph_thirty_one`, `indepDominationNumber_hypercubeGraph_fifty_five_to_sixty_two` |
| Umbrella module | `Papers/arxiv_2205_06671.lean` | Re-exports all paper modules under `Papers.arxiv_2205_06671` |
