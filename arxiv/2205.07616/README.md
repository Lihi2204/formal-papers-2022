# The logic of planetary combination in Vettius Valens (`arXiv:2205.07616v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, worked example, and Appendix theorems of Claire Hall and Liam P. Shaw, *The logic of planetary combination in Vettius Valens* (`arXiv:2205.07616v1`), proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on mathematical discrepancies observed while formalizing Claire Hall and Liam P. Shaw, *The logic of planetary combination in Vettius Valens* (`arXiv:2205.07616v1`, `valens.tex`).

### 1. Eq. (12) and Table 4 on Random Z-Code Conjunction Counts (`valens.tex`, lines 532–555)

- **Compiled claim (`valens.tex`, lines 533–536, 544–553)**: After defining $p_k = p_k^{12,7}$ as the probability that a uniform random seven-planet Z-code uses $k$ distinct zodiac signs, the text states that *"For at least $x$ distinct conjunctions, the proportion is"*
  $$P(x) = \sum_{k=1}^x p_k \qquad \text{(Eq. 12)},$$
  and reports Table 4 values (`88.9%`, `49.9%`, `12.7%`, `1.1%` for $x = 1, 2, 3, 4$).
- **Note**:
  1. **Reversed summation bounds in Eq. (12)**: Literally evaluated, $\sum_{k=1}^x p_k$ disagrees with the complement tail sum `table4TailSum x = ∑ k ∈ Finset.Icc 1 (7 - x), wordProb k 12 7` actually tabulated in Table 4. At $x = 0$ and $x = 1$, $\sum_{k=1}^0 p_k = 0 \ne 1$ and $\sum_{k=1}^1 p_k = 12/12^7 \ne 3071/3456$, as witnessed by `Papers.arxiv_2205_07616.eq12_false_at_zero_and_one` (`ConjunctionCount.lean`).
  2. **Excess multiplicity vs. distinct conjunction-signs**: Even the complement tail sum $\sum_{k=1}^{7-x} p_k$ tabulated in Table 4 equals the probability that the excess multiplicity $7 - |\mathrm{Im}(z)|$ is at least $x$ (`table4TailSum_eq_excessMultiplicity_prob`), rather than the probability that at least $x$ distinct zodiac signs contain a conjunction (`distinctConjCount z ≥ x`). While both events coincide at $x = 1$ (`one_le_distinctConjCount_iff_excessMultiplicity`), we always have `distinctConjCount z ≤ excessMultiplicity z` (`distinctConjCount_le_excessMultiplicity`) and `distinctConjCount z ≤ 3` by pigeonhole (`distinctConjCount_le_three`). In particular, `card_filter_four_le_distinctConjCount` proves that the exact probability of at least $4$ separate conjunction-signs is `0` (not `1.1%`), and `distinctConj_prob_lt_table4TailSum` proves `P(x ≤ distinctConjCount) < table4TailSum x` strictly for all $2 \le x \le 6$ (including $x \in \{2, 3, 4\}$), witnessed by `tripleConjWitness` ($|\mathrm{Im}| = 5$, excess $2$, distinct conjunctions $1$), `quadConjWitness` ($|\mathrm{Im}| = 4$, excess $3$, distinct conjunctions $1$), and `septupleConjWitness`.

### 2. Appendix Case 1 Subcase Arithmetic and Joint Link Remark (`valens.tex`, lines 618–620)

- **Compiled claim (`valens.tex`, lines 616–621)**: In Case 1 ($a$ has non-aspectual links to four planets $w, x, y, z$, and $e, f$ are the remaining two planets):
  1. Line 618 (when $e$ links to $w, x, y, z$) states that *"Similarly [$f$] can either have non-aspectual links with $a$ or with $w, x, y, z$ or with $e$, but not more than one of those. So at most $+4$ non-aspectual links."*
  2. Line 620 (when $e$ links to $a$, adding $+1$) states that $f$ *"can have at most links with $e$ and $w,x,y,z$. So at most $+5$ non-aspectual links. So $I_{\mathrm{non\text{-}aspect}}$ is at most $4 + 1 + 4 = 9$."*
- **Discrepancy and repair**:
  1. In line 618, $f$ can simultaneously have non-aspectual links to **both** $a$ and $e$ (while linking to none of $\{w,x,y,z\}$), as witnessed by `Papers.arxiv_2205_07616.case1AeWitness` (`case1_subcase_ten_ae_witness` in `Aspects.lean`, where `f = .moon` is adjacent to both `a = .saturn` and `e = .mercury`). Since $2 \le 4$ (and total non-aspect count is $10 \le 12$), the $+4$ bound still holds.
  2. In line 620, adding $+5$ to $4 + 1$ yields $4 + 1 + 5 = 10$ rather than $4 + 1 + 4 = 9$, realized by `Papers.arxiv_2205_07616.case1TenWitness` (`case1_subcase_ten_witness`, where $f$ has degree $5$ and total non-aspect count is $10$). Since $10 \le 12$, the overall Case 1 bound $I_{\mathrm{non\text{-}aspect}} \le 12$ (`nonAspectCount_le_twelve_of_exists_four_le_degree`) and the theorem $I_{\mathrm{aspect}}^{\min} = 9$ (`aspectCount_min_eq_nine`) remain true under all standing assumptions.

## Source & Attribution

- **Title**: *The logic of planetary combination in Vettius Valens*
- **Author(s)**: Claire Hall, Liam P. Shaw
- **Copyright**: Copyright © 2022 Claire Hall, Liam P. Shaw (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.07616 (`arXiv:2205.07616v1`); arXiv physics.hist-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- [`Papers/arxiv_2205_07616.lean`](Papers/arxiv_2205_07616/): root module re-exporting all submodules.
- [`Defs.lean`](Papers/arxiv_2205_07616/Defs.lean):
  - `Planet`, `planetEquivFin7`, `card_powersetCard_two_planet` (`21`), `card_powersetCard_three_planet` (`35`).
  - `zodiacDist`, `zodiacDist_eq_min_abs`, `AspectType`, `IsAspectDist`, `IsAspectual`, `IsNonAspectual`, and parity characterization on `ZMod 12`.
  - `aspectGraph`, `nonAspectGraph`, `aspectCount`, `nonAspectCount`, and `aspectCount_add_nonAspectCount` ($I_{\mathrm{aspect}} + I_{\mathrm{non\text{-}aspect}} = \binom{|\alpha|}{2} = 21$).
  - `exampleHoroscope` (`A6300B5`, matching Figure 6 / `example_horoscope.png` with 12 aspectual and 9 non-aspectual pairs).
  - `sentimentIndex`, `sentimentIndex_mem_Icc`, `sentimentIndex_saturn` ($-46/75$), and `tripleMixCombined_eq` (Eqs. (1)–(2) and algebraic relation between Eqs. (5)–(7)).
- [`Aspects.lean`](Papers/arxiv_2205_07616/Aspects.lean):
  - `fact1_aspect_of_nonAspect` (Fact 1), `nonAspectGraph_cliqueFree_three`, `nonAspectGraph_isBipartiteWith`.
  - `nonAspectCount_le_ten_of_forall_degree_le_three` (Case 2), `nonAspectCount_le_twelve_of_exists_four_le_degree` (Case 1), `nonAspectCount_le_twelve`, `nonAspectCount_le_twelve_turan` (corroboration via Turán/Mantel), and `nine_le_aspectCount`.
  - `sharpHoroscope` (`0101010`), `aspectCount_min_eq_nine` ($I_{\mathrm{aspect}}^{\min} = 9$), `nonAspectCount_max_eq_twelve` ($I_{\mathrm{non\text{-}aspect}}^{\max} = 12$).
  - `case1_subcase_ten_ae_witness` and `case1_subcase_ten_witness` (Appendix Case 1 witnesses).
- [`ConjunctionCount.lean`](Papers/arxiv_2205_07616/ConjunctionCount.lean):
  - `wordCount`, `card_filter_card_image_eq`, `wordCount_eq_factorial_div` ($N(k, m, n) = \binom{m}{k} k! S_n^{(k)} = \frac{m!}{(m-k)!} S_n^{(k)}$).
  - `funProb`, `wordProb`, `wordProb_eq_funProb`, `sum_wordProb_eq_one`, `wordProb_seven_twelve_seven` ($p_7^{12, 7} = 385/3456$), `noConjunction_prob_eq`, `atLeastOneConjunction_prob_eq` ($3071/3456$).
  - `distinctConjCount`, `excessMultiplicity`, `table4TailSum`, `distinctConjCount_le_three`, `card_filter_four_le_distinctConjCount`, `four_le_distinctConjCount_prob_eq_zero`, `distinctConjCount_le_excessMultiplicity`, `table4TailSum_eq_excessMultiplicity_prob`, `one_le_distinctConjCount_iff_excessMultiplicity`, `eq12_false_at_zero_and_one`, and `distinctConj_prob_lt_table4TailSum`.

## Scope and Formalization Notes

All mathematical definitions, algebraic identities, worked horoscope computations, and Appendix theorems in `valens.tex` (up to `\end{document}`) are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Sections 1–4 of the preprint (historical philology of Vettius Valens' *Anthologies*, astronomical Swiss Ephemeris tabulations for 1–200 CE, manual sentiment coding of Greek terms, and empirical OLS / Pearson correlation / AIC regressions) concern historical and empirical corpus analysis rather than deductive mathematics; only their underlying mathematical formulas (`sentimentIndex`, `tripleMixCombined_eq`, `A6300B5`) are included. See `## Formalization Notes` for statement discrepancies in Eq. (12), Table 4, and Appendix Case 1.
