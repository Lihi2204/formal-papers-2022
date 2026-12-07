# Genera and Crossing Numbers of $2$-Bridge Knots

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Masaaki Suzuki and Anh T. Tran, *Genera and crossing numbers of $2$-bridge knots* (`arXiv:2204.09238v1`).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Genera and crossing numbers of $2$-bridge knots*
- **Author(s)**: Masaaki Suzuki, Anh T. Tran
- **Copyright**: Copyright © 2022 Masaaki Suzuki, Anh T. Tran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.09238 (`arXiv:2204.09238v1`); Fundamenta Mathematicae
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, lemma, proposition, theorem, asymptotic statement, and Table 1 value in `main.tex` (`arXiv:2204.09238v1`) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including direct proofs of the cited Ernst–Sumners (1987) enumeration formulas (Theorems 2.1 and 5.1) and the continued-fraction crossing-number identity.

## Shared Canonical Theory (`PaperLib`)

Two reusable modules were added to `PaperLib/KnotTheory/TwoBridge/` extending `PaperLib.KnotTheory.TwoBridge.FareyRecursion` and `PaperLib.KnotTheory.RationalTangle.Slope`:

- `PaperLib.KnotTheory.TwoBridge.EvenContinuedFraction`: even continued fractions $[2a_1, \dots, 2a_{2m}]$ (`EvenCFList`, `evenCFVal`), existence and uniqueness bijection `evenCFEquiv` with $\{r \in \mathbb{Q} : |r| < 1,\; 2 \nmid \mathrm{den}(r),\; 2 \mid \mathrm{num}(r)\}$, matrix reversal/negation Schubert duality, adjacent sign-change count `signChanges`, positive continued-fraction partial-quotient sum `posCFSum`, and the crossing-number continued-fraction identity `posCFSum_evenCFVal`.
- `PaperLib.KnotTheory.TwoBridge.NormalForm`: Schubert's classification of $2$-bridge knots (`OddDenRat`, `SchubertEquiv`, `TwoBridgeKnot`), mirror involution `TwoBridgeKnot.mirror`, amphicheirality `TwoBridgeKnot.IsAmphicheiral`, unoriented quotient up to mirror image `TwoBridgeKnotUpToMirror`, canonical genus `genus` and crossing number `crossingNumber`, finiteness of fixed crossing-number slices, and concrete witnesses (unknot, trefoil, figure-eight knot).

## Paper Modules (`namespace Papers.arxiv_2204_09238`)

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2204_09238.BinomialIdentities` | Preliminary binomial identities, parity-split weighted binomial sums, Lemma 2.2 (`lemma_2_2_alpha`, `lemma_2_2_beta`, `lemma_2_2_alpha_two`, `lemma_2_2_beta_two`), and Lemma 2.3 (`lemma_2_3_alpha`, `lemma_2_3_beta`). |
| `Papers.arxiv_2204_09238.Compositions` | Positive integer compositions (`compositions`), Boolean sign-change vectors (`signVecs`), palindromic and anti-palindromic symmetry counts, and signed list bijection (`applySigns`). |
| `Papers.arxiv_2204_09238.Defs` | Fixed crossing-number sets, `TK`, `TG`, `avgGenus`, `TKStar`, `TGStar`, `avgGenusStar`, mirror-involution Burnside identities, sign-change bounds, the sets `S_bl` (with examples $S_{(1,1),0}$ and $S_{(1,1),1}$), and exact double-sum slice decompositions. |
| `Papers.arxiv_2204_09238.EvenCrossings` | Section 3.1 even crossing-number counting ($A_l$, $B_l$, `three_mul_TK_even`, `TK_even_real`, `thirty_six_mul_TG_even`, `TG_even_real`). |
| `Papers.arxiv_2204_09238.OddCrossings` | Section 3.2 odd crossing-number counting ($A_l$, $B_l$, `TK` and `TG` for $c \equiv 1 \pmod 4$ and $c \equiv 3 \pmod 4$). |
| `Papers.arxiv_2204_09238.MainTheorem` | Theorem 2.1 (`theorem_2_1_ernst_sumners`), Proposition 3.1 (`proposition_3_1_total_genus`), and Theorem 1 (`theorem_1_avg_genus`, `theorem_1_oblique_asymptote`, `theorem_1_asymptotic_ratio`). |
| `Papers.arxiv_2204_09238.UpToMirror` | Appendix amphicheiral counts, Theorem 5.1 (`theorem_5_1_ernst_sumners_up_to_mirror`), Proposition 5.2 (`proposition_5_2_total_genus_up_to_mirror`), Theorem 5.3 (`theorem_5_3_avg_genus_up_to_mirror`, `theorem_5_3_oblique_asymptote`, `theorem_5_3_asymptotic_ratio`), and Table 1 verification (`table_1_TK` through `table_1_avgGenusStar` for $3 \le c \le 15$). |

## Source Correspondence

- **Theorem 1** (, `main.tex:140-155`): `theorem_1_avg_genus`, `theorem_1_oblique_asymptote`, `theorem_1_asymptotic_ratio`
- **Theorem 2.1** (, `main.tex:198-212`): `theorem_2_1_ernst_sumners`
- **Lemma 2.2** (, `main.tex:224-237`): `lemma_2_2_alpha`, `lemma_2_2_beta`, `lemma_2_2_alpha_two`, `lemma_2_2_beta_two`
- **Lemma 2.3** (, `main.tex:276-282`): `lemma_2_3_alpha`, `lemma_2_3_beta`
- **Proposition 3.1** (, `main.tex:324-343`): `proposition_3_1_total_genus`
- **Theorem 5.1** (, `main.tex:685-701`): `theorem_5_1_ernst_sumners_up_to_mirror`
- **Proposition 5.2** (, `main.tex:706-722`): `proposition_5_2_total_genus_up_to_mirror`
- **Theorem 5.3** (, `main.tex:743-759`): `theorem_5_3_avg_genus_up_to_mirror`, `theorem_5_3_oblique_asymptote`, `theorem_5_3_asymptotic_ratio`
- **Table 1** (, `main.tex:766-790`): `table_1_TK`, `table_1_TG`, `table_1_avgGenus`, `table_1_TKStar`, `table_1_TGStar`, `table_1_avgGenusStar`
