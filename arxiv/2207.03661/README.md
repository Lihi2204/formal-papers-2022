# Combinatorial meaning of the number of the even parts in a partition of $n$ into distinct parts

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2207.03661` by Jiyou Li and Sicheng Zhao.

## Formalization Notes

# Statement Discrepancies & Formalization Notes (`arXiv:2207.03661`)

All general definitions, lemmas, counting identities, bijections, and main theorems (Lemma 2.1,
Lemma 2.3, Theorems 1.5 and 1.6, and eqs. (1)–(3) and (8)) in `arXiv:2207.03661` hold verbatim as
stated. One discrepancy occurs in a concrete illustrative example in Section 3.

## Source & Attribution

- **Title**: *Combinatorial meaning of the number of the even parts in a partition of $n$ into distinct parts*
- **Author(s)**: Jiyou Li, Sicheng Zhao
- **Copyright**: Copyright © 2022 Jiyou Li, Sicheng Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.03661 (`arXiv:2207.03661v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, counting proof (Section 2), explicit combinatorial
bijection (Section 3), and concrete worked example in `arXiv:2207.03661` is formalized and proved
with zero `sorry`s.

All partition families are defined directly on Mathlib's canonical `Nat.Partition n` carrier
(`Nat.Partition.distincts n`, `Nat.Partition.odds n`), and the Section 3 bijections are proved for
an arbitrary family of odd-to-distinct bijections `OddDistinctBij` and instantiated with the
constructive Euler--Glaisher bijection `Nat.Partition.glaisherOddDistinctEquiv` from
`PaperLib.Combinatorics.Enumerative.GlaisherBijection`.

One arithmetic slip occurs in a worked example at $n = 24$ in Section 3 (`main.tex:377`); see
`## Formalization Notes` for details and the formally verified discrepancy and repair.

## Module Layout

| Module | Paper sections | Key declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2207_03661.Defs` | Section 1 (Defs. 1.1–1.4, $n = 6, 7$ examples), Section 2 (Def. 2.2, Lemma 2.3) | `distinctCount`, `distinctAvoidCount`, `evenPartsInDistincts`, `distinctEvenPartPairs`, `HasUniqueEvenPart`, `uniqueEvenOddLen`, `uniqueEvenEvenLen`, `bOdd`, `bEven`, `bDiff`, `HasUniqueRepeatedPart`, `uniqueRepeatedOdd`, `uniqueRepeatedEven`, `cOdd`, `cEven`, `cDiff`, `uniqueEvenOddMult`, `uniqueEvenEvenMult`, `bPrimeOdd`, `bPrimeEven`, `bPrimeDiff`, `uniqueEvenOddLen_eq_of_even`, `uniqueEvenOddLen_eq_of_odd`, `uniqueEvenEvenLen_eq_of_even`, `uniqueEvenEvenLen_eq_of_odd`, `neg_one_pow_mul_bDiff_eq_bPrimeDiff`, `section1_examples_six`, `section1_examples_seven` |
| `Papers.arxiv_2207_03661.CountingProof` | Section 2 (Lemma 2.1, counting proofs of Theorems 1.5 and 1.6) | `distinctAvoidCountInt_eq_sub`, `distinctAvoidCountInt_eq_sum`, `distinctAvoidCount_eq_sum`, `distinctAvoidCountInt_eq_finsum`, `bPrimeOdd_eq_sum`, `bPrimeEven_eq_sum`, `cOdd_eq_sum`, `cEven_eq_sum`, `sum_Icc_neg_one_pow_sub`, `bPrimeOdd_eq_cOdd_counting`, `bPrimeEven_eq_cEven_counting`, `evenPartsInDistincts_eq_sum_avoid`, `evenPartsInDistincts_eq_bPrimeDiff_counting`, `bPrimeDiff_eq_cDiff_counting`, `theorem_1_5_counting`, `theorem_1_6_counting` |
| `Papers.arxiv_2207_03661.CombinatorialProof` | Section 1 (Beck's identity), Section 3 (eqs. (1)–(3), eq. (8), bijective proofs of Theorems 1.5 and 1.6) | `OddDistinctBij`, `equivBOddPrimeCOdd`, `equivBOddPrimeCOdd_parts`, `equivBOddPrimeCOdd_symm_parts`, `bPrimeOdd_eq_cOdd_combinatorial`, `equivBEvenPrimeCEven`, `equivBEvenPrimeCEven_parts`, `bPrimeEven_eq_cEven_combinatorial`, `equivBOddPrimeBEvenPrimeSumDistinctEven`, `equivBOddPrimeBEvenPrimeSumDistinctEven_apply`, `bPrimeOdd_eq_bPrimeEven_add_evenParts_combinatorial`, `evenPartsInDistincts_eq_bPrimeDiff_combinatorial`, `equivUniqueEvenUniqueRepeated`, `equivBOddCOddOfEven`, `equivBOddCEvenOfOdd`, `equivBEvenCEvenOfEven`, `equivBEvenCOddOfOdd`, `theorem_1_5_of_equiv`, `theorem_1_6_of_equiv`, `theorem_1_5`, `theorem_1_6`, `bOdd_add_bEven_eq_cOdd_add_cEven` |
| `Papers.arxiv_2207_03661.Examples` | Section 1 (Glaisher example at $n = 33$), Section 3 (examples at $n = 11, 13, 14, 24$) | `example_134_glaisher`, `example_351`, `example_375_and_379`, `example_377_discrepancy_and_repair`, `example_377_branch2_witness` |
| `Papers.arxiv_2207_03661` | Umbrella re-export | Re-exports all four modules above |

## Shared Prerequisite Module

- `PaperLib.Combinatorics.Enumerative.GlaisherBijection`: constructs Glaisher's explicit
  base-$m$ partition bijection (`Nat.Partition.glaisherBaseEquiv` for $m \ge 2$) and its $m = 2$
  Euler--Glaisher specialization (`Nat.Partition.glaisherOddDistinctEquiv`,
  `Nat.Partition.glaisherDistinctOddEquiv`) on `Nat.Partition n`.

## Verification

```bash
lake build --no-ansi -q PaperLib.Combinatorics.Enumerative.GlaisherBijection 'Papers.arxiv_2207_03661'
lake exe axioms --module 'Papers.arxiv_2207_03661'
```

## 1. Section 3 Worked Example at $n = 24$ (`main.tex:377`, `arXiv:2207.03661`)

- **Source text**: While illustrating the second branch of eq. (8) for the map
  $\theta : B_o'(n) \to B_e'(n) \sqcup A(n)$ using Glaisher's bijection $\varphi$, the text writes:
  > For the partition $\lambda = \{6_3, 3_2\}$ of $24$, since $\varphi(\{3_2\}) = \{6\}$ does not
  > include $6$ as a part, $\{6_2\} + \varphi^{-1}(\{6, 6\}) = \{6_2, 3_4\}$.

- **Note**: For $\lambda = \{6_3, 3_2\} \in B_o'(24)$, the unique even part is $2k = 6$
  (with multiplicity $2s - 1 = 3$, i.e., $s = 2$) and the odd subpartition is $\{3_2\}$. Under
  Glaisher's map $\varphi$, the image is $D = \varphi(\{3_2\}) = \{6\}$, which **does** contain
  $2k = 6$ as a part. Consequently:
  1. The first branch of eq. (8) ($2k \in D$) applies rather than the second branch ($2k \notin D$,
     $s \ne 1$), yielding
     $\theta(\{6_3, 3_2\}) = \{6_4\} + \varphi^{-1}(D \setminus \{6\}) = \{6_4\} \in B_e'(24)$.
  2. In the written expression $\{6_2\} + \varphi^{-1}(\{6, 6\})$, the multiset $\{6, 6\}$ is not
     a distinct partition, so $\varphi^{-1}$ is not defined on $\{6, 6\}$ as a map from distinct
     partitions to odd partitions.

- **Repaired evaluation**: Under the exact definition of $\theta$ in eq. (8) with Glaisher's
  bijection:
  - $\theta(\{6_3, 3_2\}) = \{6_4\} \in B_e'(24)$;
  - the unique preimage of $\{6_2, 3_4\} \in B_e'(24)$ under $\theta$ is
    $\lambda' = \{6, 3_6\} \in B_o'(24)$ (since $\varphi(\{3_6\}) = \{12, 6\}$ contains $6$, and
    $\{6_2\} + \varphi^{-1}(\{12\}) = \{6_2, 3_4\}$).
  Note that the paper's general construction in eq. (8) and the proof of eq. (3) are unaffected;
  an illustration of the second branch of eq. (8) at $n = 24$ is, for example,
  $\lambda = \{6_3, 5, 1\} \in B_o'(24)$, where $D = \varphi(\{5, 1\}) = \{5, 1\}$ avoids $6$ and
  $s = 2 \ne 1$, giving $\theta(\{6_3, 5, 1\}) = \{6_2\} + \varphi^{-1}(\{6, 5, 1\}) = \{6_2, 5, 3_2, 1\}$.

- **Lean verification**: Formally verified under standard Lean axioms in
  `Papers.arxiv_2207_03661.example_377_discrepancy_and_repair` and
  `Papers.arxiv_2207_03661.example_377_branch2_witness`
  (`Papers/arxiv_2207_03661/Examples.lean`), which prove jointly that
  $6 \in \varphi(\{3_2\})$, that $\{6, 6\}$ is not `Nodup`, that
  $\theta(\{6_3, 3_2\}) = \mathrm{inl}(\{6_4\}) \ne \mathrm{inl}(\{6_2, 3_4\})$, that
  $\theta(\{6, 3_6\}) = \mathrm{inl}(\{6_2, 3_4\})$, and that the Branch 2 example
  $\lambda = \{6_3, 5, 1\}$ satisfies $\theta(\{6_3, 5, 1\}) = \mathrm{inl}(\{6_2, 5, 3_2, 1\})$.
