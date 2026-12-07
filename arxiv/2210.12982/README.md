# Formalization of *Unfocused notes on the Markoff equation and T-Singularities* (`arXiv:2210.12982v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Seven localized source discrepancies in `arXiv:2210.12982v1` have explicit formal counterexamples
proven under standard Lean axioms together with sharp amended theorems (details below):

1. Proposition 4.4(ii) (`markov_notes.tex:1011–1014`): odd-indexed Pell
   weights `P_{2n-1}, P_{2n-3}` replaced by `P_{2n}, P_{2n-1}` (`firstoffprop_ii_paper_counterexample`,
   repaired by `firstoffprop_ii`).
2. Section 4 (`markov_notes.tex:1238`): literal `\bigcap_g I_g = \emptyset`
   (`iInter_markoffInterval_eq_empty`, repaired by `markoffCantorSet_eq_iInter_level` and
   `markoffCantorSet_eq_iInter_sdiff_gap`).
3. Corollary 7.7(iii)–(iv) (`markov_notes.tex:1961–1975`): triples on the `f = 5` ray `L R^k` such
   as `(13, 194, 5)` (`cor_7_7_paper_counterexample`, repaired under `T.f ≠ 5` by
   `tSingCF_fibonacci_subtree_iff`, `tSingCF_pell_subtree_iff`, and
   `tSingCF_pell_subtree_or_root_iff`).
4. Theorem 7.8 (`markov_notes.tex:2097–2100`): even-`s` sign `a_{s+1} + 2`
   should be `a_{s+1} - 2` (`leProposition_even_paper_counterexample`, repaired by
   `tSingLE_of_tSingCF_even`, plus `tSingLE_of_tSingCF_odd_one` for `s = 1`).
5. Lemma 7.9(ii) (`markov_notes.tex:2117–2123`): cites Pell coweights `Q_{2n-3}, Q_{2n-1}` instead
   of T-weights `S_{2n-3}, S_{2n-1}` (`pell_le_q_paper_counterexample`, repaired by
   `tSingLE_pell_branch`).
6. Lemma A.1 (`markov_notes.tex:2309–2313`): forward typo `q > q - p` and
   converse boundary `(2, 1)` (`exists_negativecontfrac_forward_literal_counterexample`,
   `negativecontfrac_converse_two_one_counterexample`, repaired by `negativecontfrac_forward`,
   `negativecontfrac_converse`, and `negativecontfrac_converse_of_one_lt`).
7. Lemma B.4(iv) (`markov_notes.tex:2551–2560`): sign `(-1)^j` instead
   of `(-1)^{j-1}` (`productformulas_iv_paper_counterexample`, repaired by
   `tSemiContinuant_add_signed_eq` and `tSemiContinuant_eq_sum_tContinuant`).

The subsections below record verified mathematical discrepancies found in the compiled LaTeX source
`markov_notes.tex` (`arXiv:2210.12982v1`) of Markus Perling,
*Unfocused notes on the Markoff equation and T-Singularities*. For each item below, we provide a
formal counterexample theorem under standard Lean axioms inside `namespace Papers.arxiv_2210_12982`
together with the sharp amended statement used for all downstream results.

### 1. Proposition 4.4(ii) (`markov_notes.tex:1011–1014`, `arXiv:2210.12982v1`)

- **Source statement**: For $p = R^n \bar{L}$ ($n \ge 1$), the closed-form quadratic limit is
  printed as
  $$\mathfrak{l}_p = 1 + [\overline{1, 2_{2n}, 1}] = \frac{1}{2}\frac{3P_{2n + 1} + 2P_{2n - 1} + \sqrt{9 P_{2n + 1}^2 - 4}}{3 P_{2n - 1} + P_{2n - 3}},$$
  using the odd-indexed Pell numbers $P_{2n - 1}$ and $P_{2n - 3}$ in place of $P_{2n}$ and
  $P_{2n - 1}$.
- **Counterexample** (`Papers/arxiv_2210_12982/MarkoffSpectrum.lean`):
  `Papers.arxiv_2210_12982.firstoffprop_ii_paper_counterexample` proves at $n = 2$ ($p = R^2 \bar{L}$)
  that $\mathfrak{l}_p = (111 + \sqrt{7565}) / 82$, which differs from the printed expression
  $(97 + \sqrt{7565}) / 32$.
- **Amended theorem** (`Papers/arxiv_2210_12982/MarkoffSpectrum.lean`):
  `Papers.arxiv_2210_12982.firstoffprop_ii` establishes the exact formula using the Frobenius
  weights $(r_g, s_g) = (P_{2n}, P_{2n - 1})$ of $(P_{2n - 1}, P_{2n + 1}, 2)$:
  $\frac{1}{2} (3 P_{2n + 1} + 2 P_{2n} + \sqrt{9 P_{2n + 1}^2 - 4}) / (3 P_{2n} + P_{2n - 1})$.

### 2. Section 4 Interval Intersection (`markov_notes.tex:1237–1239`, `arXiv:2210.12982v1`)

- **Source statement**: Line 1238 writes
  $$\bigcap_{n \geq 0} C_n = \bigcap_g I_g = \left[\frac{1}{2}(3 - \sqrt{5}), \sqrt{2} - 1\right] \setminus \bigcup_g J_g,$$
  equating the Cantor set $\bigcap_{n \geq 0} C_n$ (an intersection of finite unions $C_n = \bigcup_{i=1}^{2^n} I_{g_i^n}$) with the intersection $\bigcap_g I_g$ of all individual tree intervals $I_g$.
- **Counterexample** (`Papers/arxiv_2210_12982/MarkoffCantor.lean`):
  `Papers.arxiv_2210_12982.iInter_markoffInterval_eq_empty` proves that
  `⋂ T : RegularMarkoffTriple, markoffInterval T = ∅` (already $I_{13} \cap I_{29} = \emptyset$
  since the root gap $J_5$ separates the left and right subtrees) and hence is distinct from
  `markoffCantorSet`.
- **Amended theorems** (`Papers/arxiv_2210_12982/MarkoffCantor.lean`):
  `Papers.arxiv_2210_12982.markoffCantorSet_eq_iInter_level` formalizes
  $\mathfrak{M} = \bigcap_{n \ge 0} C_n$, and
  `Papers.arxiv_2210_12982.markoffCantorSet_eq_iInter_sdiff_gap` /
  `Papers.arxiv_2210_12982.markoffCantorSet_eq_sdiff_iUnion_gap` formalize
  $\mathfrak{M} = \bigcap_T ([(3-\sqrt{5})/2, \sqrt{2}-1] \setminus J_T) = [(3-\sqrt{5})/2, \sqrt{2}-1] \setminus \bigcup_T J_T$.

### 3. Corollary 7.7(iii)–(iv) (`markov_notes.tex:1961–1975`, `arXiv:2210.12982v1`)

- **Source statement**: Corollary 7.7 asserts:
  - *(iii)* A triple $(e, g, f)$ with $g > 13$ is a descendant of the Fibonacci branch iff $a_i = 5$
    for some $i$ iff $a_i \in \{1, 3, 5, 6, 8\}$ for every $i$.
  - *(iv)* A triple $(e, g, f)$ is a descendant of the Pell branch iff $a_i = 4$ for some $i$ iff
    $a_i \in \{1, 3, 4, 6, 8\}$ for every $i$.
- **Counterexample** (`Papers/arxiv_2210_12982/TSingularityBranches.lean`):
  Every triple on the right-mutation ray $p = L R^k$ ($k \ge 1$) from $(1, 13, 5)$ has $f = 5$,
  $g > 13$, and partial quotients exclusively in $\{1, 3, 6, 8\}$ (containing neither $4$ nor $5$).
  In particular, `Papers.arxiv_2210_12982.cor_7_7_paper_counterexample` proves at
  $T = \mathrm{markoffAt}\,[L, R] = (13, 194, 5)$ that $g = 194 > 13$, $T$ lies in the Fibonacci
  subtree ($p = L :: [R]$), yet `tSingCF T = [6, 3, 1, 6, 8, 1, 3, 6]`, so $5 \notin \mathrm{tSingCF}\,T$
  (counterexample to *(iii)*) and all entries lie in $\{1, 3, 4, 6, 8\}$ even though $T$ is not in the Pell
  subtree (counterexample to *(iv)*).
- **Amended theorems** (`Papers/arxiv_2210_12982/TSingularityBranches.lean`):
  `Papers.arxiv_2210_12982.tSingCF_f_eq_five_entries` characterizes the $f = 5$ edge ($L R^k$,
  entries in $\{1, 3, 6, 8\}$); `Papers.arxiv_2210_12982.tSingCF_fibonacci_subtree_iff` restores
  *(iii)* under `(markoffAt p).f ≠ 5`; `Papers.arxiv_2210_12982.tSingCF_pell_subtree_iff` restores
  *(iv)* on non-root triples (`p ≠ []`, `(markoffAt p).f ≠ 5`), and
  `Papers.arxiv_2210_12982.tSingCF_pell_subtree_or_root_iff` includes the root $(1, 5, 2)$
  (`tSingCF = [6, 4]`, `p = [] ∨ ∃ q, p = .R :: q`) under `(markoffAt p).f ≠ 5` alone.

### 4. Theorem 7.8 (`markov_notes.tex:2093–2100`, `arXiv:2210.12982v1`)

- **Source statement**: For a regular Markoff triple $(e, g, f)$ with
  $g^2 / (g w_g - 1) = [a_1, \dots, a_{2s}]$ ($a_1, a_{2s} > 1$), Theorem 7.8 writes the right-half
  length-encoding recovery for even $s$ on line 2098 as
  $$a_{s + 1} + 2, a_{s + 2}, \dots, a_{2s - 1}, a_{2s} - 1$$
  (with `+ 2` instead of `- 2`). In addition, when $s = 1$ (only the root triple $(1, 5, 2)$, where
  $[a_1, a_2] = [6, 4]$), the odd-$s$ left-half expression $a_s - 2, a_{s-1}, \dots, a_2, a_1 - 1$
  merges the endpoints into $[a_1 - 3] = [3]$.
- **Counterexample** (`Papers/arxiv_2210_12982/MarkoffLengthEncoding.lean`):
  `Papers.arxiv_2210_12982.leProposition_even_paper_counterexample` proves at
  $T = \mathrm{markoffAt}\,[L] = (1, 13, 5)$ ($w_g = 2$, $a = [6, 1, 3, 6]$, $s = 2$) that the
  printed right-half formula yields $[a_3 + 2, a_4 - 1] = [5, 5]$, which differs from
  `tSingLE T = [1, 5]` and does not satisfy `IsLengthEncoding [5, 5] 13 2`.
- **Amended theorems** (`Papers/arxiv_2210_12982/MarkoffLengthEncoding.lean`):
  `Papers.arxiv_2210_12982.tSingLE_of_tSingCF_even` proves both halves for even $s$ with
  `a[s]! - 2` (`a_{s+1} - 2` in 1-based indexing), while `tSingLE_of_tSingCF_odd`,
  `tSingLE_of_tSingCF_odd_three_le`, and `tSingLE_of_tSingCF_odd_one` cover all odd $s \ge 1$
  including the $s = 1$ root case.

### 5. Lemma 7.9(ii) (`markov_notes.tex:2117–2123`, `arXiv:2210.12982v1`)

- **Source statement**: Lemma 7.9(ii) states: *"Consider a Markoff triple of the form
  $(P_{2n - 1}, P_{2n + 1}, 2)$ for $n \ge 2$ with weights $(Q_{2n - 3}, Q_{2n - 1}, 1)$. Then the
  LE of $P_{2n + 1}^2 / (P_{2n + 1} Q_{2n - 1} - 1)$ is given by ..."* (citing $Q_{2n - 3}, Q_{2n - 1}$
  instead of $S_{2n - 3}, S_{2n - 1}$, where $Q_k = P_{k + 2} - S_k$ from Section 5).
- **Counterexample** (`Papers/arxiv_2210_12982/MarkoffLengthEncoding.lean`):
  `Papers.arxiv_2210_12982.pell_le_q_paper_counterexample` proves at $n = 2$
  ($T = \mathrm{markoffAt}\,[R] = (5, 29, 2)$) that the actual T-weights satisfying $w_g < g / 2$ are
  $(1, 7, 1) = (S_1, S_3, 1)$ rather than $(Q_1, Q_3, 1) = (4, 22, 1)$ (where
  $\neg(Q_3 < g - Q_3)$), and `cfNat (leToCF [6, 3]) = 29 / 7 ≠ 29 / 22`, although
  `IsLengthEncoding [6, 3] 29 22` still holds by $k \leftrightarrow n - k$ duality ($29 - 7 = 22$).
- **Amended theorem** (`Papers/arxiv_2210_12982/MarkoffLengthEncoding.lean`):
  `Papers.arxiv_2210_12982.tSingLE_pell_branch` proves the exact branch T-weights
  $(S_{2n - 3}, S_{2n - 1}, 1)$, the LE formulas, and `IsLengthEncoding` for both $S_{2n - 1}$ and
  $Q_{2n - 1}$.

### 6. Lemma A.1 (`markov_notes.tex:2309–2313`, `arXiv:2210.12982v1`)

- **Source statement**: Lemma A.1 states: *"Let $0 < q < p$ be coprime integers. If $q > q - p$
  and $p / (p - q) = [a_1, \dots, a_n]$ then $p / q = [1, a_1 - 1, a_2, \dots, a_n]$. Conversely, if
  $p / q = [1, a_1, \dots, a_n]$ then $q > p - q$ and $p / (p - q) = [a_1 + 1, a_2, \dots, a_n]$."*
- **Counterexamples** (`Papers/arxiv_2210_12982/Continuants.lean`):
  1. Forward direction: line 2310 has the sign typo `q > q - p` (trivially true for every $p > 0$)
     instead of `q > p - q` (and implicitly $a_1 \ge 2$).
     `Papers.arxiv_2210_12982.exists_negativecontfrac_forward_literal_counterexample` proves at
     $(p, q) = (5, 2)$ that $\gcd(5, 2) = 1$, $0 < 2 < 5$, $2 > 2 - 5$, and $5 / (5 - 2) = [1, 1, 2]$,
     where $a_1 = 1 < 2$.
  2. Converse direction: at $(p, q) = (2, 1)$ with $2 / 1 = [1, 1]$, strict inequality $p - q < q$
     fails ($2 - 1 = 1 \not< 1$), proved by
     `Papers.arxiv_2210_12982.negativecontfrac_converse_two_one_counterexample`.
- **Amended theorems** (`Papers/arxiv_2210_12982/Continuants.lean`):
  `Papers.arxiv_2210_12982.negativecontfrac_forward` assumes `p - q < q` (yielding `2 ≤ a₁`), and
  `negativecontfrac_converse_aux`, `negativecontfrac_converse` (assuming `2 ≤ a₁ ∨ rest ≠ []`),
  and `negativecontfrac_converse_of_one_lt` (assuming `1 < q`) restore the sharp converse.

### 7. Lemma B.4(iv) (`markov_notes.tex:2551–2560`, `arXiv:2210.12982v1`)

- **Source statement**: Lemma B.4(iv) writes
  $$S_m(c_1, \dots, c_{m - 1}) + (-1)^i S_{m - i + 1}(c_1, \dots, c_{m - i}) = \sum_{j = 1}^{i - 1} (-1)^j T_{m - j}(c_1, \dots, c_{m - j}),$$
  and for $i = m$:
  $$S_m(c_1, \dots, c_{m - 1}) = \sum_{j = 1}^{m - 1} (-1)^j T_{m - j}(c_1, \dots, c_{m - j}) - (-1)^m,$$
  with $(-1)^j$ in place of $(-1)^{j - 1}$.
- **Counterexample** (`Papers/arxiv_2210_12982/TContinuants.lean`):
  `Papers.arxiv_2210_12982.productformulas_iv_paper_counterexample` proves at $m = 2$, $i = 2$, and
  constant sequence $c \equiv 1$ that the literal printed equations fail ($3 \neq -3$ and
  $2 \neq -4$).
- **Amended theorems** (`Papers/arxiv_2210_12982/TContinuants.lean`):
  `Papers.arxiv_2210_12982.tSemiContinuant_add_signed_eq` and
  `Papers.arxiv_2210_12982.tSemiContinuant_eq_sum_tContinuant` establish both identities with
  the exact alternating factor `(-1 : R) ^ (j - 1)`.

## Source & Attribution

- **Title**: *Unfocused notes on the Markoff equation and T-Singularities*
- **Author(s)**: Markus Perling
- **Copyright**: Copyright © 2022 Markus Perling (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12982 (`arXiv:2210.12982v1`); arXiv math.AG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Markus Perling's paper *Unfocused notes on the Markoff equation and
T-Singularities* (`arXiv:2210.12982v1`, `markov_notes.tex`). Every
declaration is placed inside `namespace Papers.arxiv_2210_12982`, organized across the leaf
modules in `Papers/arxiv_2210_12982/*.lean`, and proven with zero `sorry`s under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) using shared canonical carriers from `Mathlib`,
`TauCeti`, and `PaperLib` (including `TauCeti.NumberTheory.Markoff.Tree`,
`TauCeti.Topology.Instances.CantorSpace`, `TauCeti.LowDimTopology.Plumbing`,
`PaperLib.Algebra.ContinuedFractions.*`, `PaperLib.NumberTheory.Markoff.Coprime`,
`PaperLib.LowDimTopology.Plumbing.HirzebruchJung`, `PaperLib.Topology.Instances.BrouwerCantor`,
and `PaperLib.MeasureTheory.*`).

There are zero axiomatized external megatheorems and zero open-conjecture axioms; the Markoff
uniqueness conjecture (`TauCeti.MarkoffUniquenessConjecture`) is carried strictly as an
explicit `Prop` equivalence in `MarkoffTree.lean` and `FrobeniusWords.lean`.

## Module Map

| Module | Paper Coverage | Main Declarations |
| --- | --- | --- |
| `Continuants.lean` | Appendix A (A.1–A.6, Lemma A.1, Prop. A.2) | `cfRat`, `cfReal`, `cfNat`, `IsCanonicalCF`, `canonicalCFNat`, `continuant_factorization`, `continuant_cassini`, `cfNat_reverse`, `negativecontfrac_forward`, `negativecontfrac_converse`, `concatenationlaw` |
| `PeriodicCF.lean` | Appendix A (A.7–A.8, periodic continued fractions and shifts) | `purePeriodicSeq`, `purePeriodicVal`, `tendsto_cfNat_prefix_of_infSeq`, `purePeriodicVal_eq_sqrt`, `purePeriodicVal_rotate_eq_periodshift1`, `purePeriodicVal_rotate_eq_periodshift2`, `purePeriodicConj`, `purePeriodicVal_reverse_rotate_eq_reverseperiodshift` |
| `CantorScheme.lean` | Appendix C Part I (Binary Cantor interval schemes) | `prefixWord`, `BinaryCantorScheme`, `BinaryCantorScheme.cantorSet`, `BinaryCantorScheme.homeomorph`, `BinaryCantorScheme.nonempty_homeomorph_cantorSet`, `BinaryCantorScheme.volume_cantorSet_eq_zero_of_ratio_sum_le`, `BinaryCantorScheme.localHausdorffDim` |
| `LocalHausdorff.lean` | Appendix C Part II (Lemma C.1, Thm. C.2, Cors. C.3–C.4) | `lowerPointwiseDim_le_liminf_interval`, `BinaryCantorScheme.baekWeight`, `BinaryCantorScheme.baekMeasure`, `dimH_cantorSet_le_iSup_localHausdorffDim`, `dimH_cantorSet_eq_zero_of_forall`, `jsLocalDimH`, `middleThirdScheme` |
| `MarkoffTree.lean` | Sec. 2, Sec. 3.2 SB bijection, Sec. 4 paths | `TreeDir`, `InMarkoffTree`, `RegularMarkoffTriple`, `markoffAt`, `pathOfTriple`, `markoffEquiv`, `pell`, `SBTriple`, `sbAt`, `sbEquiv`, `markoffUniquenessConjecture_iff_injective_g`, `TreePath`, `InfPath` |
| `FrobeniusWeights.lean` | Sec. 3.1 (Eq. (3.1), Lemma 3.1, Cor. 3.2, Lemmas 3.4–3.5) | `modInvMul`, `RegularMarkoffTriple.rE/.rG/.rF`, `RegularMarkoffTriple.sE/.sG/.sF`, `slope_strictMono_lex`, `left_mutation_tfae`, `pellQ`, `pellR`, `pellS`, `delta1`, `delta2`, `somewhat_sharp_bound`, `growth_lemma` |
| `FrobeniusWords.lean` | Sec. 3.2 & 3.9 (complement symmetry) | `sbPairToExtRat`, `frobeniusMarkoff`, `injective_frobeniusMarkoff_iff`, `sbAt_lattice_basis_unique`, `frobeniusKappa`, `frobeniusS`, `frobeniusCF`, `frobeniusS_swap`, `frobeniusS_zipWith_add`, `frobeniusS_reverse`, `frobeniusS_concat` |
| `FrobeniusCF.lean` | Sec. 3.2 (Thm. 3.6, Example 3.7, Fib segments, Cor. 3.8, snake diagrams) | `frobeniusCF_continuants`, `frobeniusCF_eq_canonicalCFNat`, `frobenius_theorem`, `frobenius_example_8_5`, `fibonacciSegment`, `frobeniusSegments`, `frobenius_corollary`, `reconstruct_from_frobeniusCF`, `snakeBoxes`, `snakeDiagram_eq_frobeniusCF` |
| `MarkoffSpectrum.lean` | Sec. 4 Part I (Props. 4.3–4.5) | `quotient_strictAnti_lex`, `markoff_quotient_bounds`, `markoff_slope_bounds`, `pathLimit`, `limitsexist`, `irrational_pathLimit`, `firstoffprop_i`, `firstoffprop_ii`, `quadraticspectrum1`, `quadPeriod_zipWith_add` |
| `MarkoffCantor.lean` | Sec. 4 Part II (Thm. 4.8, Cor. 4.9, Thm. 4.11) | `markoffA`, `markoffB`, `markoffLeftEnd`, `markoffRightEnd`, `markoffInterval`, `markoffGap`, `markoffCantorScheme`, `markoffCantorSet`, `lebesguetheorem`, `gapsum`, `hausdorfftheorem` |
| `TWeights.lean` | Sec. 5 (Lemma 5.3, Cor. 5.4, Lemmas 5.5–5.6) | `RegularMarkoffTriple.wE/.wG/.wF`, `RegularMarkoffTriple.vE/.vG/.vF`, `affine_transform`, `v_eq_linear`, `tcofactor_lemma`, `t_cofactor_lemma`, `RegularMarkoffTriple.cyclic_quotient_modEq_g`, `fibonacci_pell_t_weights` |
| `TSingularities.lean` | Sec. 6 (Lemma 6.1, Cor. 6.2, Lemma 6.3, Prop. 6.4) | `IsTSingHJ`, `tSingResolutionPlumbing`, `isNegativeDefinite_tSingResolutionPlumbing`, `leToHJ`, `IsLengthEncoding`, `isLengthEncoding_symm_sub`, `leToCF`, `contfracevenodd`, `paliEven`, `paliOdd`, `palisplit` |
| `TContinuants.lean` | Appendix B (Lemmas B.1, B.3–B.4) | `jSets`, `iSets`, `IsEvenOdd`, `tSemiContinuant`, `tContinuant`, `tContinuant_eq_continuant_leToCF`, `isLengthEncoding_reverse_of_isLengthEncoding`, `tContinuant_add`, `tContinuant_update`, `tSemiContinuant_add_signed_eq`, `tContinuant_sub_tContinuant` |
| `TSingularityCF.lean` | Sec. 7 Part IA (Props. 7.1–7.2) | `canonicalCFNat_eq_of_isCanonicalCF`, `tSingCF`, `tSingCFE`, `tSingCFF`, `append8`, `tSingCF_append8`, `continuant_tSingCF_period_left`, `continuant_tSingCF_period_right`, `juxtaposeCF`, `tSingCF_eq_juxtaposeCF` |
| `TSingularityBranches.lean` | Sec. 7 Part IB (Prop. 7.5, Cors. 7.6–7.7) | `cyclicRepeat`, `insertAt1`, `tSingCF_fibonacci_branch`, `tSingCF_pell_branch`, `tSingCF_fibonacci_rightMut`, `tSingCF_pell_leftMut`, `tSingCF_zipWith_add_reverse_flip`, `tSingCF_fibonacci_subtree_iff`, `tSingCF_pell_subtree_iff`, `tSingCF_pell_subtree_or_root_iff` |
| `MarkoffLengthEncoding.lean` | Sec. 7 Part II (Thm. 7.8, Lemma 7.9, Cor. 7.10) | `tSingLE`, `isLengthEncoding_tSingLE`, `isNegativeDefinite_tSingResolutionPlumbing_tSingLE`, `tSingLE_of_tSingCF_even`, `tSingLE_of_tSingCF_odd`, `tSingLE_of_tSingCF_odd_one`, `tSingLE_fibonacci_branch`, `tSingLE_pell_branch`, `tSingLE_zipWith_add_flip` |
| `TCantor.lean` | Sec. 7 Part III (Thm. 7.11, periodic T-spectrum) | `tQuotient`, `tSlope`, `tPathLimit`, `irrational_tPathLimit`, `tPeriodLeft`, `tPeriodRight`, `tPathLimit_left_const_R`, `tPathLimit_right_const_L`, `tPeriod_zipWith_add`, `tCantorScheme`, `tCantorSet`, `tCantorSet_eq_image`, `volume_tCantorSet`, `dimH_tCantorSet`, `tcantor` |

## Scope, Expository Sections, and Minor Clarifications

- **Sections 1–7 and Appendices A–C**: Every mathematical definition, construction, lemma,
  proposition, theorem, and corollary in Sections 2–7 and Appendices A–C is formalized in the
  modules above. Section 1 is the expository introduction summarizing background on the Markoff
  equation and the Markoff uniqueness conjecture (its formal equivalence to `g`-injectivity is
  proved in `MarkoffTree.lean` and `FrobeniusWords.lean`).
- **Appendices D–F (`markov_notes.tex:2701–3540`, `arXiv:2210.12982v1`)**: These appendices
  consist solely of illustrative tree diagrams (Appendix D), a 300-row table of
  Markoff triples, weights, continued fractions, and length encodings (Appendix E), and
  experimental Python plots/remarks (Appendix F); they contain no definitions, lemmas,
  propositions, theorems, or corollaries.
- **Minor notation clarifications**:
  - Appendix C (Theorem C.2, `markov_notes.tex:2662` vs `2668`): the denominator
    product index is printed as `k = 0..n` instead of `0..n-1`; `baekWeight` uses
    `Finset.range w.length` so cylinder finite additivity holds directly.
  - Appendix C (Lemma C.1): the inclusion
    `I_{p|_n} ⊆ closedBall (S.point p) (S.len (p|_n))` gives the unconditional pointwise bound
    `lowerPointwiseDim_le_liminf_interval`.
  - Section 4 (`markov_notes.tex:1306`): writes $h(x) = \inf_{s \ge 0} \{h^s(x) > 0\}$ (a
    typo for $= 0$, matching Appendix C line 2626); `localHausdorffDim` uses `h^s(x) = 0`.
  - Section 4 (Proposition 4.5, `markov_notes.tex:1050`): states $e > 1, f > 2$, while
    `quadraticspectrum1` holds unconditionally for every `T : RegularMarkoffTriple`.
  - Section 7 Part III (`markov_notes.tex:2145`): reuses the symbol
    `\mathfrak{l}_p` for the limits of `g / w_g` instead of `g / r_g`; formalized separately as
    `tPathLimit` alongside `pathLimit`.
