# Defining Long Words Succinctly in FO and MSO (`arXiv:2202.10180v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all results and proofs in Lauri Hella and Miikka Vilander, *Defining long words succinctly in FO and MSO* (`arXiv:2202.10180v1`, `singlewords.tex`).

## Source & Attribution

- **Title**: *Defining long words succinctly in FO and MSO*
- **Author(s)**: Lauri Hella, Miikka Vilander
- **Copyright**: Copyright © 2022 Lauri Hella, Miikka Vilander (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.10180 (`arXiv:2202.10180v1`); arXiv cs.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies the maximum length $\mathrm{DN}(L)$ of a nonempty word over $\Sigma = \{l, r\}$ definable by a sentence in a size-bounded fragment $\mathrm{FO}[n]$ or $\mathrm{MSO}[n]$, together with the closely related finite Löwenheim–Skolem number $\mathrm{LS}(L)$ and Hanf number $\mathrm{H}(L)$:

$$
\mathrm{tower}(\sqrt[5]{n/c}) \le \mathrm{DN}(\mathrm{FO}[n]), \mathrm{H}(\mathrm{FO}[n]) \le \mathrm{tower}\!\left(\frac{n}{2} + \log^*\!\left(\left(\frac{n}{2}\right)^2 + \frac{n}{2}\right) + 1\right), \qquad \mathrm{LS}(\mathrm{FO}[n]) \ge \mathrm{tower}(\sqrt[3]{n/c}),
$$

$$
\mathrm{tower}(\sqrt{n/c}) \le \mathrm{DN}(\mathrm{MSO}[n]), \mathrm{LS}(\mathrm{MSO}[n]), \mathrm{H}(\mathrm{MSO}[n]) \le \mathrm{tower}\!\left(\frac{n}{2} + \log^*\!\left(\left(\frac{n}{2} + 1\right)^2\right) + 1\right).
$$

## Module Map

- [`Papers/arxiv-2202.10180.lean`](Papers/arxiv_2202_10180/): Top-level entry module re-exporting all sections of the formalization.
- [`Papers/arxiv-2202.10180/Words.lean`](Papers/arxiv_2202_10180/Words.lean): Two-letter alphabet $\Sigma = \{l, r\}$, nonempty words $\Sigma^+$, concatenation, prefix/suffix decomposition, shortlex well-order (`Word.LexLt`, `Word.wellFounded_lexLt`), and first-order word structures (`wordLanguage`, `Word.toStructure`).
- [`Papers/arxiv-2202.10180/Defs.lean`](Papers/arxiv_2202_10180/Defs.lean): Syntax, size, quantifier rank, and semantics of $\mathrm{FO}$ and $\mathrm{MSO}$ on words; translation to `FirstOrder.Language.BoundedFormula` (`FOFormula.toBoundedFormula`); size fragments $\mathrm{FO}[n], \mathrm{MSO}[n]$ and quantifier-rank fragments $\mathrm{FO}_k, \mathrm{MSO}_k$; type counts $N_L$; exponential tower $\mathrm{tower}$ and iterated logarithm $\log^*$; minimal/maximal model lengths $\mu(\varphi), \nu(\varphi)$; definability, Löwenheim–Skolem, and Hanf numbers $\mathrm{DN}(L), \mathrm{LS}(L), \mathrm{H}(L)$; and Proposition 1.
- [`Papers/arxiv-2202.10180/CumulativeHierarchy.lean`](Papers/arxiv_2202_10180/CumulativeHierarchy.lean): Finite levels $V_i$ of the cumulative hierarchy (`HFSet`), cardinality $|V_{i+1}| = \mathrm{tower}(i)$, canonical linear order (`hfLinearOrder`), balanced-brace word encodings (`encodeSet`, `encodeUniverse`), and length lower bound $\mathrm{tower}(i) \le |\mathrm{enc}_i(V_i)|$.
- [`Papers/arxiv-2202.10180/UpperBounds/HintikkaFO.lean`](Papers/arxiv_2202_10180/UpperBounds/HintikkaFO.lean): Finite Hintikka type codes for $\mathrm{FO}_k$ on $s$-interpretations and Ehrenfeucht–Fraïssé / back-and-forth equivalence invariance.
- [`Papers/arxiv-2202.10180/UpperBounds/HintikkaMSO.lean`](Papers/arxiv_2202_10180/UpperBounds/HintikkaMSO.lean): Finite Hintikka type codes for $\mathrm{MSO}_k$ on $(r, s)$-interpretations and equivalence invariance.
- [`Papers/arxiv-2202.10180/UpperBounds/RankBounds.lean`](Papers/arxiv_2202_10180/UpperBounds/RankBounds.lean): Catenation preservation for $\mathrm{FO}_k$ and $\mathrm{MSO}_k$ (Theorem 3.1), model-length pumping bounds via $N_L$ (Proposition 2, Corollary 1), quantifier-rank reduction $\mathrm{FO}[2n] \le \mathrm{FO}_n$ via normal-form elimination of uncompared quantified variables (Lemma 1, Corollary 2 for $\mathrm{FO}$).
- [`Papers/arxiv-2202.10180/UpperBounds/RankBoundsMSO.lean`](Papers/arxiv_2202_10180/UpperBounds/RankBoundsMSO.lean): Quantifier-rank reduction $\mathrm{MSO}[2n] \le \mathrm{MSO}_n$ via normal-form elimination of uncompared first-order and monadic second-order variables (Lemma 1, Corollary 2 for $\mathrm{MSO}$).
- [`Papers/arxiv-2202.10180/UpperBounds/SmallFragments.lean`](Papers/arxiv_2202_10180/UpperBounds/SmallFragments.lean): Exact small-size analysis for $\mathrm{FO}[3]$ and $\mathrm{MSO}[3]$ needed for the odd-$n$ case $n = 3$ of Corollary 4.
- [`Papers/arxiv-2202.10180/UpperBounds.lean`](Papers/arxiv_2202_10180/UpperBounds.lean): Appendix recurrence bounds on $F_k(s)$ and $M_k(m)$ (Lemma 2, Lemma 3), exponential-tower bounds on $N_{\mathrm{FO}_k}$ and $N_{\mathrm{MSO}_k}$ (Theorem 3.2), and upper bounds for $\mathrm{FO}_k, \mathrm{MSO}_k$ (Corollary 3) and $\mathrm{FO}[n], \mathrm{MSO}[n]$ (Corollary 4).
- [`Papers/arxiv-2202.10180/FOLowerBound/Formulas.lean`](Papers/arxiv_2202_10180/FOLowerBound/Formulas.lean): Recursive $\mathrm{FO}$ subformulas $\mathrm{core}, \mathrm{set}_i, \in_i, \sim_i, \prec_i, \mathrm{oset}_i, \mathrm{add}_i, V_i, \psi_i$, unordered variant $\psi^{\mathrm{unord}}_i$, semantics, and polynomial size bounds $O(i^5)$ and $O(i^3)$.
- [`Papers/arxiv-2202.10180/FOLowerBound.lean`](Papers/arxiv_2202_10180/FOLowerBound.lean): Soundness and uniqueness of $\psi_i$ defining `encodeUniverse i`, finiteness of `FOFragment n`, Theorem 4.1 (`fo_defNum_lower_bound`), Corollary 5 (`fo_hanfNum_lower_bound`), and Corollary 6 (`fo_lsNum_lower_bound`).
- [`Papers/arxiv-2202.10180/MSOLowerBound/Formulas.lean`](Papers/arxiv_2202_10180/MSOLowerBound/Formulas.lean): Level-partitioned $\mathrm{MSO}$ subformulas $\mathrm{set}_i, \mathrm{levels}_i, \sim_i, \mathrm{add}_i, V_i, \phi_i, \phi'_i, \psi_i$, predicate-substitution semantics, and quadratic size bound $O(i^2)$.
- [`Papers/arxiv-2202.10180/MSOLowerBound/Levels.lean`](Papers/arxiv_2202_10180/MSOLowerBound/Levels.lean): Canonical depth partition `canonLevels` on `encodeSet` and proof of $\mathrm{levels}_i$ (`canonLevels_isLevelPartition`).
- [`Papers/arxiv-2202.10180/MSOLowerBound/Encoding.lean`](Papers/arxiv_2202_10180/MSOLowerBound/Encoding.lean): Subword-isomorphism invariance of $\mathrm{set}_k, \sim_k, \mathrm{add}_k, V_k$ and forward satisfaction of $\phi_i$ on `encodeUniverse i` (`encodeUniverse_satisfiesPhi`).
- [`Papers/arxiv-2202.10180/MSOLowerBound.lean`](Papers/arxiv_2202_10180/MSOLowerBound.lean): Level-pair decoding soundness (`ntower_le_len_of_univPair`), shortlex-least model selection (`msoPsi_sat_iff`, `wStar`, `definesWordMSO_msoPsi`), Theorem 5.1 (`mso_defNum_lower_bound`), and Corollary 7 (`mso_lsNum_and_hanfNum_lower_bound`).

## Paper-to-Lean Result Correspondence

| Paper Result (`singlewords.tex`) | Lean Declaration(s) in `Papers.arxiv_2202_10180` |
|---|---|
| Proposition 1 | `defNumFO_le_lsNumFO`, `defNumFO_le_hanfNumFO`, `defNumMSO_le_lsNumMSO`, `defNumMSO_le_hanfNumMSO` |
| Theorem 3.1 | `wordEquivFO_append`, `wordEquivMSO_append` |
| Proposition 2 | `minModelLenFO_le_numTypesFO`, `maxModelLenFO_le_numTypesFO`, `minModelLenMSO_le_numTypesMSO`, `maxModelLenMSO_le_numTypesMSO` |
| Corollary 1 | `lsNumFO_forankFragment_le`, `hanfNumFO_forankFragment_le`, `defNumFO_forankFragment_le`, `lsNumMSO_msorankFragment_le`, `hanfNumMSO_msorankFragment_le`, `defNumMSO_msorankFragment_le` |
| Lemma 1 | `exists_equiv_forankFragment_of_foFragment`, `exists_equiv_msorankFragment_of_msoFragment` |
| Corollary 2 | `defNumFO_foFragment_two_mul_le`, `lsNumFO_foFragment_two_mul_le`, `hanfNumFO_foFragment_two_mul_le`, `defNumMSO_msoFragment_two_mul_le`, `lsNumMSO_msoFragment_two_mul_le`, `hanfNumMSO_msoFragment_two_mul_le` |
| Theorem 3.2 (Section 3.2 & Appendix) | `numTypesFO_forankFragment_le_tower`, `numTypesMSO_msorankFragment_le_tower` |
| Corollary 3 (Section 3.2) | `defNumFO_forankFragment_le_tower`, `lsNumFO_forankFragment_le_tower`, `hanfNumFO_forankFragment_le_tower`, `defNumMSO_msorankFragment_le_tower`, `lsNumMSO_msorankFragment_le_tower`, `hanfNumMSO_msorankFragment_le_tower` |
| Corollary 4 (Section 3.2) | `lsNumFO_foFragment_le_tower`, `hanfNumFO_foFragment_le_tower`, `defNumFO_foFragment_le_tower`, `lsNumMSO_msoFragment_le_tower`, `hanfNumMSO_msoFragment_le_tower`, `defNumMSO_msoFragment_le_tower` |
| Theorem 4.1 (Section 4) | `fo_defNum_lower_bound` |
| Corollary 5 (Section 4) | `fo_hanfNum_lower_bound` |
| Corollary 6 (Section 4) | `fo_lsNum_lower_bound` |
| Theorem 5.1 (Section 5) | `mso_defNum_lower_bound` |
| Corollary 7 (Section 5) | `mso_lsNum_and_hanfNum_lower_bound` |
| Lemma 2 (Appendix) | `numInterpTypesFO_zero_le`, `numInterpTypesMSO_zero_le` |
| Lemma 3 (Appendix) | `numInterpTypesFO_succ_le`, `numInterpTypesMSO_succ_le` |
