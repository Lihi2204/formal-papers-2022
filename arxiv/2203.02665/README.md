# On Unit-Weighted Zero-Sum Constants of $\mathbb Z_n$ (`arXiv:2203.02665`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of every formalizable definition, observation, remark, lemma,
theorem, corollary, and worked example in Santanu Mondal, Krishnendu Paul, and Shameek Paul,
*On unit-weighted zero-sum constants of $\mathbb Z_n$* (`arXiv:2203.02665`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following two statement discrepancies were found in the compiled source
`main.tex` of Santanu Mondal, Krishnendu Paul, and Shameek Paul,
*On unit-weighted zero-sum constants of $\mathbb Z_n$* (`arXiv:2203.02665v2`; `SOURCE_LICENSE.txt`
records the initial publication date `2022-03-05` without an explicit arXiv version tag, while the
staged `main.tex` reflects the `2023-04-05` revision containing 2023 bibliographic updates).

### 1. Corollary 5.9 (`arXiv:2203.02665`, `main.tex`, lines 424–431): Typo `$m > n$` instead of `$m \le n$`

- **Printed statement**: "Let $m$ and $n$ be such that $m$ be even, $m > n$ and $m \ge 2^{n-m}$. Then
  we have that $l(n, \bar m) = m - 1$."
- **Note**: In $\mathbb Z_2^n$, every vector has Hamming weight at most $n$, so when $m > n$
  no vector in $\mathbb Z_2^n$ can have weight $m$; hence the whole space $\mathbb Z_2^n$ avoids
  weight $m$, giving $l(n, \bar m) = n < m - 1$ whenever $m \ge n + 2$. In the proof
  (lines 429–430), the subspace $\mathrm{span}\{e_1, \dots, e_{m-1}\} \subseteq \mathbb Z_2^n$
  and the invocation of Corollary 5.7 with $a = n - m \ge 0$ both rely on $m \le n$ (and $m \ge 1$).
- **Counterexample**: For $n = 2$ and $m = 4$, $m$ is even, $m > n$, and $2^{n-m} = 2^{-2} \le 4$
  (and in $\mathbb N$ arithmetic $2^{2-4} = 1 \le 4$), yet $l(2, \bar 4) = 2 \ne 3 = m - 1$.
  Formalized in `Papers/arxiv_2203_02665/BinaryZeroSumSubsequences.lean` as
  `Papers.arxiv_2203_02665.maxDimAvoidingWeight_two_four_counterexample`.
- **Formalized statement**: Replacing $m > n$ with $1 \le m \le n$ (given $m$ even and
  $2^{n - m} \le m$), we obtain $l(n, \bar m) = m - 1$. Formalized in
  `Papers/arxiv_2203_02665/BinaryZeroSumSubsequences.lean` as
  `Papers.arxiv_2203_02665.maxDimAvoidingWeight_eq_sub_one`.

### 2. Theorem 7.3 (`arXiv:2203.02665`, `main.tex`, lines 585–593): Hypothesis `$\{m\} \subseteq A \subseteq B$` instead of `$m \cdot U(n) \subseteq A \subseteq B$`

- **Printed statement**: "Let $n$ be even, $v_2(n) = r$ and $m = n / 2^r$. Let $B$ denote the set
  of all odd elements of $\mathbb Z_n$ and $\{m\} \subseteq A \subseteq B$. Then we have that
  $D_A(n) = r + 1$."
- **Note**: In the proof (line 590), applying Theorem 4.4 to the image of a length-$(r+1)$
  sequence in $\mathbb Z_{2^r}$ yields a subsequence $T$ and units $a_i \in U(n)$ such that
  $2^r \mid \sum_{i \in I} a_i x_i$. Multiplying by $m = n / 2^r$ produces
  $\sum_{i \in I} (m a_i) x_i \equiv 0 \pmod n$, which uses weights $m a_i \in m \cdot U(n)$ rather
  than the single weight $m$. When $A = \{m\}$, unweighted zero-sum subsequences do not suffice:
  - For $n = 4$ ($r = 2$, $m = 1$) and $A = \{1\} \subseteq B = \{1, 3\}$, the sequence $(1, 1, 1)$
    of length $3 = r + 1$ has no $\{1\}$-weighted zero-sum subsequence, so
    $D_{\{1\}}(4) = 4 \ne 3 = r + 1$.
  - For $n = 12$ ($r = 2$, $m = 3$) and $A = \{3\} \subseteq B$, the sequence $(1, 1, 1)$ of
    length $3 = r + 1$ has no $\{3\}$-weighted zero-sum subsequence, so
    $D_{\{3\}}(12) = 4 \ne 3 = r + 1$.
- **Counterexamples**: Formalized in `Papers/arxiv_2203_02665/OtherWeightSets.lean` as
  `Papers.arxiv_2203_02665.weightedDavenport_odd_singleton_counterexample` ($n = 4, A = \{1\}$)
  and `Papers.arxiv_2203_02665.weightedDavenport_odd_singleton_counterexample_twelve`
  ($n = 12, A = \{3\}$).
- **Formalized statement**: Replacing $\{m\} \subseteq A \subseteq B$ with
  $m \cdot U(n) \subseteq A \subseteq B$ yields $D_A(n) = r + 1$ (including the special case
  $A = B$). Formalized in `Papers/arxiv_2203_02665/OtherWeightSets.lean` as
  `Papers.arxiv_2203_02665.weightedDavenport_odd_range` and
  `Papers.arxiv_2203_02665.weightedDavenport_all_odd`.

## Source & Attribution

- **Title**: *On unit-weighted zero-sum constants of $\mathbb Z_n$*
- **Author(s)**: Santanu Mondal, Krishnendu Paul, Shameek Paul
- **Copyright**: Copyright © 2022 Santanu Mondal, Krishnendu Paul, Shameek Paul (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.02665v2 (`arXiv:2203.02665v2`, canonical ID https://arxiv.org/abs/2203.02665); arXiv math.NT (submitted 2022-03-05, revised 2023-04-05). Note: `SOURCE_LICENSE.txt` records the initial publication date `2022-03-05` without an explicit arXiv version tag, while the staged `main.tex` reflects `arXiv:2203.02665v2` containing 2023 bibliographic updates (e.g., `[SKS]` *Discrete Math.* 346 (2023), 113350).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Carriers**: All definitions and theorems are stated on canonical `Mathlib` and `PaperLib`
  carriers (`List.IsWeightedZeroSum`, `List.HasWeightedZeroSumSubseq`,
  `List.HasWeightedConsecZeroSum`, `Module.weightedDavenport`, `Module.weightedConsecZeroSum`,
  `ZMod.unitPowSet`, `hammingNorm`) inside `namespace Papers.arxiv_2203_02665`.
- **Source discrepancies & conventions**: Two compiled statements in the staged `arXiv:2203.02665`
  source (Corollary 5.9 and Theorem 7.3) require corrected hypotheses; both are formalized in their
  sharp amended form alongside compiling counterexamples to the literal printed statements (see
  `## Formalization Notes`). In Remark 7.4, following the cited paper of Xia and Li
  (*Ars Combin.* 88, 2008), the even weight set excludes `0` (as `0 ∈ A` collapses
  `D_A(n) = C_A(n) = 1`), and non-emptiness requires `n ≥ 4` for even `n` and `n ≥ 3` for odd `n`.
  Section 8 consists of open questions and concluding prose remarks without theorem statements.

## Section-to-Module Mapping

| Paper Section | Source Items | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| Section 1 | Definitions 1.1–1.4, Remark 1.5, Definition 1.6 (plus `IsDExtremal` supporting Remark 6.2) | `Papers/arxiv_2203_02665/WeightedConstants.lean` | `HasWeightedZeroSumSubseqOfLength`, `weightedGao`, `weightedDavenport_le_weightedConsecZeroSum_le_card`, `weightedDavenport_add_card_sub_one_le_weightedGao`, `IsEExtremal`, `IsCExtremal`, `IsDExtremal` |
| Section 2 | Theorems 2.1–2.4 | `Papers/arxiv_2203_02665/WeightedConstants.lean` | `instModuleProd`, `weightedConsecZeroSum_prod_ge_mul`, `weightedConsecZeroSum_prod_same_ge_mul`, `weightedDavenport_prod_ge_add_sub_one`, `weightedDavenport_prod_same_ge_add_sub_one` |
| Section 3 | Theorems 3.1–3.2, Remark 3.3, Lemmas 3.4–3.5, Observation 3.6, Lemma 3.7, Theorem 3.8 | `Papers/arxiv_2203_02665/UnitWeightedConstants.lean` | `weightedConsecZeroSum_pow_zmod_two`, `weightedConsecZeroSum_eq_card_of_addCommGroup`, `exists_consec_ones_dotProduct_eq_zero`, `exists_consec_finset_even_inter`, `isWeightedZeroSum_unitPowSet_one_iff_primeFactors`, `isWeightedZeroSum_unitPowSet_one_of_even_not_dvd_pow`, `weightedConsecZeroSum_unitPowSet_one` |
| Section 4 | Theorem 4.1, Lemmas 4.2–4.3, Theorem 4.4 | `Papers/arxiv_2203_02665/UnitWeightedConstants.lean` | `weightedDavenport_pow_zmod_two`, `exists_ne_zero_dotProduct_eq_zero`, `exists_nonempty_finset_even_inter`, `weightedDavenport_unitPowSet_one` |
| Section 5 | Observation 5.1, Theorem 5.2, Lemmas 5.3–5.4, Theorem 5.5, Remark 5.6, Corollary 5.7, Definition 5.8, Corollary 5.9 (repaired + counterexample) | `Papers/arxiv_2203_02665/BinaryZeroSumSubsequences.lean` | `sum_map_sub_eq_zero_iff`, `exists_zeroSum_sublist_length_pow_zmod_two`, `hasWeightedZeroSumSubseqOfLength_pow_zmod_two`, `exists_weight_eq_dotProduct_eq_zero`, `exists_finset_card_eq_even_inter`, `hasWeightedZeroSumSubseqOfLength_unitPowSet_one`, `exists_mem_submodule_hammingNorm_eq`, `maxDimAvoidingWeight`, `maxDimAvoidingWeight_eq_sub_one`, `maxDimAvoidingWeight_two_four_counterexample` |
| Section 6 (Part I) | Definition 6.1, Remark 6.2, Theorem 6.3 | `Papers/arxiv_2203_02665/UnitWeightedGao.lean` | `AreEquiv`, `AreEquiv.isEExtremal_iff`, `AreEquiv.isDExtremal_iff`, `weightedGao_unitPowSet_one`, `weightedGao_unitPowSet_one_pow_two` |
| Section 6 (Part II) | Lemmas 6.5 & 6.7, Theorem 6.8, $\mathbb Z_8$ $C$-extremal example | `Papers/arxiv_2203_02665/CExtremalPowerOfTwo.lean` | `isWeightedZeroSum_unitPowSet_one_of_even_units_pow_two`, `isWeightedZeroSum_unitPowSet_one_of_prime_dvd`, `isCExtremal_pow_two_iff`, `isCExtremal_eight_iff` |
| Section 6 (Part III) | Theorems 6.4 & 6.6, $\mathbb Z_8$ $E$-extremal example | `Papers/arxiv_2203_02665/EExtremalPowerOfTwo.lean` | `eExtremalCanonical`, `isEExtremal_of_areEquiv_canonical`, `areEquiv_canonical_of_isEExtremal`, `isEExtremal_pow_two_iff`, `isEExtremal_eight_iff` |
| Section 7 | Theorems 7.1–7.3 (7.3 repaired + counterexamples), Remark 7.4, Theorem 7.5 (+ $k = 2$ sharpness), Lemma 7.6, Corollaries 7.7–7.8 | `Papers/arxiv_2203_02665/OtherWeightSets.lean` | `weightedDavenport_Icc_one`, `weightedConsecZeroSum_Icc_one`, `weightedConsecZeroSum_odd_range`, `weightedDavenport_odd_range`, `weightedDavenport_odd_singleton_counterexample`, `weightedDavenport_odd_singleton_counterexample_twelve`, `weightedDavenport_and_consec_nonzero_even_of_even`, `weightedDavenport_and_consec_odd_of_odd`, `weightedDavenport_and_consec_nonzero_even_of_odd`, `weightedDavenport_unitPowSet_le_of_prime`, `weightedDavenport_unitPowSet_two_three_gt_two`, `not_hasWeightedZeroSumSubseq_pair_field_iff`, `three_le_weightedDavenport_field_of_lt_top`, `three_le_weightedDavenport_unitPowSet_prime` |

All modules are re-exported by `Papers/arxiv_2203_02665.lean`.

## Building

```bash
lake build
```
