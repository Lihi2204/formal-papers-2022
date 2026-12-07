# Counting Rotational Subsets of the Circle $\mathbb{R}/\mathbb{Z}$ under the Angle-Multiplying Map $t \mapsto dt$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yee Ern Tan, *Counting rotational subsets of the circle $\mathbb{R}/\mathbb{Z}$ under the angle-multiplying map $t \mapsto dt$* (`arXiv:2207.03594`, compiled manuscript `main.tex`, `\date{June 24, 2023}`).

## Formalization Notes

Source manuscript: Yee Ern Tan, *Counting rotational subsets of the circle $\mathbb{R}/\mathbb{Z}$ under the angle-multiplying map $t \mapsto dt$*, `arXiv:2207.03594` (`main.tex`, `\date{June 24, 2023}`).

All three items below are minor, repairable discrepancies in the source text; all downstream results of the paper remain true and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. All-$(d - 1)$ periodic tuple in Lemma 2.3 and the preceding remark (`main.tex:83, 105–110`)

- **Source statement**: Following Definition 2.1, `main.tex:83` states without restriction that the lexicographical order on base-$d$ periodic $q$-tuples $(a_0, \dots, a_{q-1}) \in \{0, \dots, d-1\}^q$ agrees with the $[0, 1)$-order on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$, and Lemma 2.3 (`\label{lex}`, `main.tex:105–110`) states that if $m \ne 0$, $a_i \le b_i$ for $i \ne m$, and $a_{m-1} < b_{m-1}$, then $s < t$ in $\mathbb{T}$.
- **Note**: The constant tuple $(d - 1, \dots, d - 1)$ evaluates to $0.\overline{d - 1} = 1 \equiv 0 \in \mathbb{R}/\mathbb{Z}$, whose $[0, 1)$-representative is $0$, the minimum element of $\mathbb{T}$. Taking $d = 2, q = 2, m = 1$, $s = (0, 1) = 1/3$, and $t = (1, 1) = 0 \in \mathbb{T}$ satisfies every hypothesis of Lemma 2.3, yet $t < s$ in $\mathbb{T}$.
- **Formal counterexample**: `Papers.arxiv_2207_03594.counterexample_lemma_2_3_all_max` (`Papers/arxiv_2207_03594/SupportingLemmas.lean`).
- **Formalization**: Exclude the all-$(d - 1)$ tuple for $b$ (equivalently `∃ j, (b j).val < d - 1`, or `periodicTuple d q b ≠ 0`), which holds automatically in every rotational-orbit application since $0 \notin A$. Proved in `Papers.arxiv_2207_03594.lemma_2_3_periodicTuple_lt` and `Papers.arxiv_2207_03594.lemma_2_3_periodicTuple_lt_of_ne_zero`; the unconditional integer-value comparison holds for all tuples (`Papers.arxiv_2207_03594.lemma_2_3_periodicTupleNat_lt`).

### 2. Index bound $1 \le i \le r - 1$ vs. $1 \le i \le k - 1$ in Lemma 2.4 (`main.tex:117`)

- **Source statement**: Lemma 2.4 (`\label{bij}`, `main.tex:116–122`) states that there is a bijection between the set $\mathscr{A}$ of $r$-sequences of length $k$ satisfying $a_i < a_{i+1}$ *"for some fixed $1 \le i \le r - 1$"* and the set $\mathscr{B}$ of $(r - 1)$-sequences of length $k$.
- **Note**: The condition $a_i < a_{i+1}$ requires $i$ and $i + 1$ to be valid indices of a length-$k$ sequence, i.e. $1 \le i \le k - 1$, not $1 \le i \le r - 1$. When $k < r$ (for example $r = 4, k = 2, i = 2$), the literal range $1 \le i \le r - 1$ allows $i + 1 = 3 > k$, which does not index an entry of $a_1, \dots, a_k$; conversely, the bijection is used later in Definition 3.1 at positions $i$ that can exceed $r - 1$ (e.g., $d = 2, q = 4, p = 1$ gives $r = 2, k = 4, i = 3$).
- **Formal counterexample / witness**: `Papers.arxiv_2207_03594.counterexample_lemma_2_4_index_bound` (`Papers/arxiv_2207_03594/SupportingLemmas.lean`).
- **Formalization**: Replace the index bound $1 \le i \le r - 1$ with $1 \le i \le k - 1$ (equivalently `i.val + 1 < k` in $0$-based `Fin k` indexing, requiring `1 ≤ r`). Proved in `Papers.arxiv_2207_03594.rSequenceJumpEquiv` and `Papers.arxiv_2207_03594.lemma_2_4_jump_bijection`.

### 3. Printed denominator `1028` instead of `1023` in Example 3.1 (`main.tex:203`)

- **Source statement**: In Example 3.1 (`\label{alg}`, `main.tex:200–204`), the base-$4$ periodic $5$-tuple $(0, 1, 3, 1, 2)$ is converted to $\frac{118}{1028}$, and the resulting $\sigma_4$-rotational orbit is printed as $\{\frac{118}{1028}, \frac{391}{1028}, \frac{472}{1028}, \frac{541}{1028}, \frac{865}{1028}\}$.
- **Note**: Since $4^5 - 1 = 1024 - 1 = 1023$ (not $1028$), the periodic base-$4$ tuple $(0, 1, 3, 1, 2)$ evaluates to $(0 \cdot 4^4 + 1 \cdot 4^3 + 3 \cdot 4^2 + 1 \cdot 4 + 2)/(4^5 - 1) = \frac{118}{1023}$. With denominator $1028$, $\sigma_4(\frac{472}{1028}) = \frac{1888}{1028} \equiv \frac{860}{1028} \pmod 1$, which does not belong to the printed set; thus the printed set is neither $\sigma_4$-invariant nor $\sigma_4$-rotational.
- **Formal counterexample**: `Papers.arxiv_2207_03594.counterexample_example_3_1_printed_1028` (`Papers/arxiv_2207_03594/Examples.lean`).
- **Formalization**: Replacing the typographical denominator `1028` with $4^5 - 1 = 1023$ gives the exact $\sigma_4$-rotational orbit $\{\frac{118}{1023}, \frac{391}{1023}, \frac{472}{1023}, \frac{541}{1023}, \frac{865}{1023}\}$ of rotation number $\frac{2}{5}$. Proved in `Papers.arxiv_2207_03594.example_3_1_periodicTuple` and `Papers.arxiv_2207_03594.example_3_1_orbit_1023`.

## Source & Attribution

- **Title**: *Counting rotational subsets of the circle $\mathbb{R}/\mathbb{Z}$ under the angle multiplying map $t\mapsto dt$*
- **Author(s)**: Yee Ern Tan
- **Copyright**: Copyright © 2022 Yee Ern Tan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.03594 (`arXiv:2207.03594v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

Every compiled definition, lemma, proposition, theorem, corollary, and worked example (including the interlacing graph of Figure 1 and its exact clique counts) in `main.tex` is formalized in `namespace Papers.arxiv_2207_03594` with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three minor discrepancies in the source manuscript (Lemma 2.3's omission of the all-$(d - 1)$ tuple representing $0 \in \mathbb{R}/\mathbb{Z}$, Lemma 2.4's index bound $1 \le i \le r - 1$ instead of $1 \le i \le k - 1$, and Example 3.1's printed denominator $1028$ instead of $4^5 - 1 = 1023$) are each formalized with both a counterexample to the literal printed text and the sharp amended statement; see `## Formalization Notes`. The expository remark after Figure 1 (`main.tex`, line 301) citing McMullen [5], Zakeri [7], and Edelsbrunner–Grayson [4] on edgewise subdivisions of the $(d - 2)$-simplex is background commentary rather than a claimed result of the paper.

## Module Structure

All paper declarations live in `namespace Papers.arxiv_2207_03594` and are re-exported by `Papers/arxiv_2207_03594.lean`:

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2207_03594/Defs.lean` | Section 1 (Def. 1.1) | `IsRotationalWith`, `IsRotationalFor`, `IsRotationalSet`, `IsRotationalOrbitWith`, `rotationNumber`, `circleSortedZMod`, `circleMulOrbitSet`, `circleMulOrbitFinset`, `zmodInvNat` |
| `Papers/arxiv_2207_03594/InterlacedOrbits.lean` | Section 1 (Prop. 1.1), Section 2 (Lemma 2.1) | `rotationalSuborbit`, `IsConsecutiveZMod`, `prop_1_1_interlaced_orbits`, `lemma_2_1_rotational_orbit_iff` |
| `Papers/arxiv_2207_03594/SupportingLemmas.lean` | Section 2 (Def. 2.1, Eq. (1), Lemmas 2.2–2.4) | `eq_1_shift_periodicTuple`, `preimageOpenInterval`, `lemma_2_2_leading_digit_lt_iff`, `lemma_2_3_periodicTuple_lt`, `counterexample_lemma_2_3_all_max`, `RSequence`, `card_rSequence`, `rSequenceJumpEquiv`, `lemma_2_4_jump_bijection`, `counterexample_lemma_2_4_index_bound` |
| `Papers/arxiv_2207_03594/OrbitCharacterization.lean` | Section 3 (Thm. 3.1, Cor. 3.1) | `interlacedTupleSeq`, `theorem_3_1_interlaced_orbits_iff`, `corollary_3_1_single_orbit_iff` |
| `Papers/arxiv_2207_03594/Interlacing.lean` | Section 3 (Def. 3.1, Cor. 3.2) | `repSeqToTuple`, `orbitOfRepSeq`, `rotationalOrbitEquivRepSeq`, `interlaceRepSeq`, `IsInterlacedOrder`, `CanBeInterlaced`, `InterlacedStrictChain`, `rotationalSetEquivInterlacedStrictChain`, `corollary_3_2_union_rotational_iff`, `corollary_3_2_union_rotational_iff_general` |
| `Papers/arxiv_2207_03594/Enumeration.lean` | Section 3 (Cors. 3.3–3.4, Thm. 3.5, Prop. 3.6) | `rotationalSetCount`, `corollary_3_3_card_rotationalOrbits`, `corollary_3_4_gcd_le`, `corollary_3_4_rotationalSetCount_eq_zero`, `rSequenceMulEquivSigmaInterlacedStrictChain`, `theorem_3_5_recursive`, `theorem_3_5_nonrecursive`, `proposition_3_6_pascal_pow`, `proposition_3_6_binomial_inversion_fin`, `proposition_3_6_binomial_inversion_Icc` |
| `Papers/arxiv_2207_03594/Examples.lean` | Sections 1 & 3 (Examples 1.1, 3.1, 3.2, Fig. 1) | `example_1_1_orbit_1_15`, `example_1_1_two_orbit_set`, `example_3_1_orbit_1023`, `counterexample_example_3_1_printed_1028`, `interlacingGraph`, `isNClique_interlacingGraph_iff`, `nCliqueEquivRotationalSet`, `example_3_2_card_1_cliques`, `example_3_2_card_2_cliques`, `example_3_2_card_3_cliques`, `example_3_2_total_rotational_sets` |

### Shared Foundations Used

Paper-independent carriers and combinatorial results are imported from:
- `PaperLib.Dynamics.Circle.PeriodicExpansion` (`UnitAddCircle`, `circleMulMap`, `unitCircleRep`, `circleFinsetSorted`, `periodicTuple`)
- `PaperLib.Combinatorics.Enumerative.MonotoneSequence` (`orderHomFinEquivPowersetCard`, `card_orderHom_fin`, `jumpShiftEquiv`, `card_jumpIndices_le`, `monotoneEquivJumpStrictChain`)
- `PaperLib.Combinatorics.Enumerative.BinomialInversion` (`pascalMatrix`, `pascalInvMatrix`, `binomialInversion_Icc_one_iff`, `binomialInversion_rec_Icc_one_split_iff`, `binomialInversion_fin_Iio_iff`)
- `Mathlib.Combinatorics.SimpleGraph.Clique` (`SimpleGraph`, `SimpleGraph.IsNClique`, `SimpleGraph.cliqueFinset`)
