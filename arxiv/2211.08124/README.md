# Symmetric Polynomials over Finite Fields (`arXiv:2211.08124v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Symmetric polynomials over finite fields* (`arXiv:2211.08124v2`) by Mátyás Domokos and Botond Miklósi.

All definitions, lemmas, propositions, theorems, corollaries, concrete witness verifications, and non-irreplaceability results in the compiled source `main.tex` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Formalization Notes

All notes below concern compiled text in `main.tex` (`arXiv:2211.08124v2`).

### 1. Cardinality of the Draisma–Kemper–Wehlau Separating Set in Example `example:26`

* **Source location**: `main.tex:709-711` and `718-719` (`example:26`, referencing `prop:DKW` at `637-641`, `arXiv:2211.08124v2`).
* **Note**: Example `example:26` states that the separating set in $A_{n,m}^{S_n}$ given by Proposition `prop:DKW`,
  $$\left\{\sum_{\alpha_2 + 2\alpha_3 + \cdots + (m-1)\alpha_m = d} s_{k,\alpha}^{(n)} \;\middle|\; k = 1, \dots, n;\; d = 0, 1, \dots, (m-1)n\right\},$$
  "has $n(n(m-1)+1)$ elements in general, so it has $26\cdot 27 = 702$ elements in our case $n=26$, $m=2$" (part (i)) and "$72$ elements" for $n=8$, $m=2$ (part (ii)).
* **Explanation**: The *index set* $\{1, \dots, n\} \times \{0, \dots, (m-1)n\}$ indeed has cardinality $n(n(m-1)+1)$ (`Papers.arxiv_2211_08124.dkw_index_ncard`). However, every nonzero polarization $s_{k,\alpha}^{(n)}$ satisfies $\alpha_1 + \cdots + \alpha_m = k$, so $\alpha_2 + 2\alpha_3 + \cdots + (m-1)\alpha_m \le (m-1)k$. Whenever $d > (m-1)k$, the sum over $\alpha$ is empty and the corresponding element equals $0$. For $m = 2$, the distinct elements of the Proposition `prop:DKW` separating set form a set of cardinality $2n$ for $n \le 1$ and $1 + n(n+3)/2$ for $n \ge 2$ (`Papers.arxiv_2211_08124.dkw_set_ncard_two`), which is strictly smaller than the index count $n(n+1)$ for every $n \ge 3$ (`Papers.arxiv_2211_08124.dkw_strict_lt_of_three_le`):
  * For $(n, m) = (8, 2)$, the actual separating set has `45` elements rather than `72` (`Papers.arxiv_2211_08124.dkw_counterexample_eight`, under standard Lean axioms).
  * For $(n, m) = (26, 2)$, the actual separating set has `378` elements rather than `702` (`Papers.arxiv_2211_08124.dkw_counterexample_twentySix`, under standard Lean axioms).
* **Impact on downstream results**: None. Proposition `prop:DKW` (`prop_DKW`), Proposition `prop:amitsur` (`prop_amitsur`), Theorem `thm:multisymmetric` (`thm_multisymmetric`), and all remaining counts in Example `example:26` (`example_26_part1`, `example_26_part2`) hold verbatim and are formalized under standard Lean axioms.

## Source & Attribution

- **Title**: *Symmetric polynomials over finite fields*
- **Author(s)**: Mátyás Domokos, Botond Miklósi
- **Copyright**: Copyright © 2022 Mátyás Domokos, Botond Miklósi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.08124 (`arXiv:2211.08124v2`); arXiv math.AC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Repository Structure

### Paper Modules (`namespace Papers.arxiv_2211_08124`)

* `Papers/arxiv_2211_08124.lean`: root umbrella importing all paper modules below.
* `Papers/arxiv_2211_08124/Defs.lean`: prime-power parameters (`cardPrime`, `cardExponentPred`), separating index set `sepEsymmIndices` (`[n]_q`), orbit multiplicity functions `OrbitWeight`, generating polynomials `genPoly`, base-`p` digit decompositions (`truncDigits`, `remDigits`, `shiftRemDigits`), and `IsIrreplaceable`.
* `Papers/arxiv_2211_08124/SeparatingEsymm.lean`: distinct-root lacunary bounds (`lemma_distinct_roots`, `cor_i1_eq_zero`, `lemma_i1_eq_j1`), inductive digit recovery (`lemma_zero`, `lemma_inductive_step`, `cor_s_t`), and the main theorems (`thm_main`, `thm_main_reformulation`).
* `Papers/arxiv_2211_08124/Minimality.lean`: variable-count monotonicity (`lemma_monotonity`), subfield descent (`lemma_subfield`), `cor_overfield`, characterizations (`lemma_characterization`, `isIrreplaceable_iff_exists_poly`, `isIrreplaceable_iff_exists_genPoly`), power-of-`p` propagation (`lemma_irreplaceable_for_all`), `cor_minimality`, divisor/pigeonhole criteria (`isIrreplaceable_of_dvd_card_sub_one`, `isIrreplaceable_of_factorial_le_card`), and the gap bound `d_p(n) ≤ p - 2` (`prop_distanceFromMinimal_le`).
* `Papers/arxiv_2211_08124/SmallFieldWitnesses.lean`: witness verifications for Subsection 4.1 (`q ∈ {3, 5, 7, 11}`), Reed–Solomon / partition reduction (`powSum_eq_of_coeff_genPoly_eq`, `reedSolomon_eval_eq_sum_of_powSum`, `noPartition_sound`), separation of `{s_1^{(5)}, ..., s_4^{(5)}}` over 7-element fields (`subsec_p7_separating`, `subsec_p7_not_isIrreplaceable`), and the `(q, n) = (3, 9)` example (`example_q3_n9`).
* `Papers/arxiv_2211_08124/PElevenSSeven.lean`: computer-assisted proof that `s_7^{(7)}` is not irreplaceable over any 11-element field (`subsec_p11_s7_not_irreplaceable`).
* `Papers/arxiv_2211_08124/PElevenSeparation.lean`: separation and minimality of `{s_1^{(10)}, ..., s_7^{(10)}, s_{10}^{(10)}}` over 11-element fields (`subsec_p11_n10_separating`, `subsec_p11_n10_minimal_separating`), non-irreplaceability of `s_8^{(n)}` for all `n` (`subsec_p11_not_isIrreplaceable_8_all`, `subsec_p11_not_isIrreplaceable_8_range`), and non-irreplaceability of `s_9^{(9)}` and `s_9^{(10)}` (`subsec_p11_not_isIrreplaceable_9_9`, `subsec_p11_not_isIrreplaceable_10_9`).
* `Papers/arxiv_2211_08124/SmallFieldMinimality.lean`: Corollary `cor:p=3,5,7` (`cor_minimality_card_three`, `cor_minimality_card_four`, `cor_minimality_card_five`, `cor_minimality_card_seven_nat`, `cor_minimality_card_seven`, `cor_minimality_seven_five`).
* `Papers/arxiv_2211_08124/Multisymmetric.lean`: multisymmetric separating sets (`prop_DKW`, `prop_amitsur`, `thm_multisymmetric`), `example_26_part1` (`q=3, m=2, n=26`), `example_26_part2` (`q=3, m=2, n=8`), and exact cardinality counts for the `prop:DKW` set (`dkw_set_ncard_two`, `dkw_strict_lt_of_three_le`, `dkw_counterexample_eight`, `dkw_counterexample_twentySix`).

### Supporting General Infrastructure (`PaperLib/`)

* `PaperLib/RingTheory/Polynomial/LacunaryRoots.lean`: distinct-root lower bound over algebraic closures for polynomials with vanishing low-degree coefficients.
* `PaperLib/RingTheory/Invariant/SeparatingSet.lean`: separating sets, minimal separating sets, symmetric orbit counting, and the Kemper–Lopatin–Reimers minimal cardinality theorem (`FiniteField.sInf_ncard_isSeparating_eq_clog`).
* `PaperLib/RingTheory/Invariant/MultisymmetricSeparation.lean`: multisymmetric polynomials, polarized elementary symmetric polynomials, cheap polarizations (`isMultisymmSeparating_cheapPolarizedEsymm`), and Amitsur–Domokos monomial invariants (`isMultisymmSeparating_esymmMonomial`).

## Scope & Notes

* **Open research questions**: Problems 4.11 and 4.12 (`main.tex`, lines 565–571) ask whether `s_k^{(n)}` is irreplaceable over `\mathbb{F}_p` for some `n` for every prime `p` and `1 ≤ k ≤ p - 1`, and to determine the minimal fields `\mathbb{F}_q` making `s_k^{(n)}` irreplaceable; these are open problems rather than proved claims and are not axiomatized.
* **Literature remarks**: Section 6 (`main.tex`, lines 730–732) remarks on an analogy between `cor_i1_eq_zero` and Rédei's theorem on lacunary polynomials; this comparison is not relied upon by any result in the paper.
* **Verified cardinality note**: In Example `example:26` (`main.tex`, lines 709–711 and 718–719), the paper counts the separating set from Proposition `prop:DKW` by its index set cardinality `n * (n * (m - 1) + 1)` (`702` for `n = 26, m = 2` and `72` for `n = 8, m = 2`). Because cheap polarizations with `d > (m - 1) * k` equal `0`, the actual set of distinct polynomials has `378` elements at `n = 26, m = 2` and `45` elements at `n = 8, m = 2`; see `## Formalization Notes`.
