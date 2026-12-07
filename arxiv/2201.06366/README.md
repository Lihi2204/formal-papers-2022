# A characterization of abelian group codes in terms of their parameters

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fatma Altunbulak Aksu and İpek Tuvay, *A characterization of abelian group codes in terms of their parameters* (`arXiv:2201.06366`, DOI `10.55730/1300-0098.3296`).

## Scope

This formalization proves 100% of the compiled mathematical statements, examples, and proofs in `main.tex` (`arXiv:2201.06366`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or `sorry` placeholders. Three localized claims or proof steps in the source LaTeX that fail literally under the stated assumptions are documented with Lean counterexamples and amended theorems in `## Formalization Notes`.

## Formalization Notes

All observations below concern the compiled LaTeX source `main.tex` of Fatma Altunbulak Aksu and İpek Tuvay, *A characterization of abelian group codes in terms of their parameters* (`arXiv:2201.06366`, DOI `10.55730/1300-0098.3296`).

1. **Missing abelian hypothesis in Proposition `prop11` (`main.tex`, lines 268–271, citing Proposition 1.1 of `[AT]`)**
   - **Compiled statement**: "Let $G$ be a finite group and let $H$, $K$ be cocyclic subgroups of $G$. Then $H$ and $K$ are $G$-isomorphic if and only if they are isomorphic."
   - **Note**: Without assuming $G$ is abelian, isomorphic cocyclic (normal, with cyclic quotient) subgroups need not be $G$-isomorphic.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2201_06366.exists_not_isGIsomorphic_of_nonempty_mulEquiv_nonabelian` in [`PrimaryCocyclic.lean`](Papers/arxiv_2201_06366/PrimaryCocyclic.lean) constructs the semidirect product $G = C_4 \rtimes C_4$ of order $16$ (with the second factor acting by inversion mod $2$) and two normal subgroups $H, K \trianglelefteq G$ with $G/H \cong G/K \cong C_2$ and $H \simeq^* K$ that are not conjugate under $\mathrm{Aut}(G)$ (witnessed by commutator squares in $G$).
   - **Formalized statement**: `Papers.arxiv_2201_06366.isGIsomorphic_iff_nonempty_mulEquiv` in [`PrimaryCocyclic.lean`](Papers/arxiv_2201_06366/PrimaryCocyclic.lean) establishes the equivalence for all finite abelian groups $G$ (used throughout Sections 2–4).

2. **Non-cyclic element step in the proof of the $\mathcal{I}_{\min}(\mathbb{F}G)$ theorem (`main.tex`, line 419)**
   - **Compiled proof step**: In proving $(ii) \implies (iii)$ of the theorem at lines 406–415, the text states that if a finite abelian $p$-group $G$ is not elementary abelian, then "$G$ has a direct factor of order $p^n$ where $n > 1$. Then there are elements $g, h \in G$ such that $h \notin \langle g \rangle$ and $g$ has order $p^n$ and $h$ has order $p$."
   - **Note**: When $G \cong C_{p^n}$ ($n > 1$) is itself cyclic, there is only one cyclic direct factor, and any element $g$ of order $p^n$ generates all of $G$, so no $h \in G$ satisfies $h \notin \langle g \rangle$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2201_06366.erratum_zmod9_not_exists_order_gt_and_not_mem_zpowers` in [`PGroupCharacterization.lean`](Papers/arxiv_2201_06366/PGroupCharacterization.lean) verifies this for $G = \mathrm{Multiplicative}(\mathbb{Z}/9\mathbb{Z})$ ($p = 3$).
   - **Amended proof**: The theorem statement (`Papers.arxiv_2201_06366.nontrivialCharIdealSet_pGroup_tfae` in [`PGroupCharacterization.lean`](Papers/arxiv_2201_06366/PGroupCharacterization.lean)) holds as stated and is proved by exhibiting two nontrivial characters of distinct orders $p^2$ and $p$ via Pontryagin duality (`exists_characters_different_order_of_not_isElementaryAbelianPGroup` in [`ElementaryAbelian.lean`](Papers/arxiv_2201_06366/ElementaryAbelian.lean)), without requiring an order-$p$ element outside $\langle g \rangle$.

3. **Typo $c^2$ vs. $c^7$ in Example `counterex` (`main.tex`, lines 562–564)**
   - **Compiled statement**: Inside $G = \langle a \rangle \times \langle b \rangle \times \langle c \rangle \cong C_9 \times C_9 \times C_{49}$, the text defines $H = \langle a \rangle \times \langle c \rangle \cong C_9 \times C_{49}$ and $K = \langle a \rangle \times \langle b \rangle \times \langle c^2 \rangle \cong C_9 \times C_9 \times C_7$, asserting $\dim(I_K) = \frac{|G|}{|K|}(1 - \frac{1}{7}) = 6$ and $|K| \ne |H|$.
   - **Note**: Because $|c| = 49$ and $\gcd(2, 49) = 1$, $\langle c^2 \rangle = \langle c \rangle \cong C_{49}$, so the literal subgroup $K_{\mathrm{err}} = \langle a \rangle \times \langle b \rangle \times \langle c^2 \rangle$ equals $G = \top$, is not cocyclic, and generates the $1$-dimensional ideal $I_G$ ($\dim = 1 \ne 6$).
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2201_06366.counterex_erratum_disproof_of_ne_zero` and `counterex_erratum_disproof` in [`CompositeDimension.lean`](Papers/arxiv_2201_06366/CompositeDimension.lean) prove $K_{\mathrm{err}} = \top$, $\neg\mathrm{IsCocyclic}(K_{\mathrm{err}})$, and $\dim(I_{K_{\mathrm{err}}}) = 1 \ne 6$.
   - **Amended example**: `Papers.arxiv_2201_06366.counterex_repaired_of_ne_zero` and `counterex_repaired` in [`CompositeDimension.lean`](Papers/arxiv_2201_06366/CompositeDimension.lean) verify the intended subgroup $K = \langle a \rangle \times \langle b \rangle \times \langle c^7 \rangle \cong C_9 \times C_9 \times C_7$, which is cocyclic with $|H| = 441 \ne 567 = |K|$ and $\dim(I_H) = \dim(I_K) = 6$.

## Source & Attribution

- **Title**: *A characterization of abelian group codes in terms of their parameters*
- **Author(s)**: Fatma Altunbulak Aksu, İpek Tuvay
- **Copyright**: Copyright © 2022 Fatma Altunbulak Aksu, İpek Tuvay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.06366 (`arXiv:2201.06366v1`); DOI: https://doi.org/10.55730/1300-0098.3296; Published (math.GR, DOI 10.55730/1300-0098.3296)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2201_06366`](Papers/arxiv_2201_06366/) | Top-level paper export |
| [`Defs`](Papers/arxiv_2201_06366/Defs.lean) | Cocyclic subgroups, $G$-isomorphism, homocyclic groups, coding parameters, $G$-equivalence, Conditions A/B/C, $\widehat{H}$, $H^*$, $e_H$, $\mathcal{I}_{\mathbb{F}_q G}$, $\mathcal{I}_{\min}(\mathbb{F}G)$ |
| [`IdempotentAlgebra`](Papers/arxiv_2201_06366/IdempotentAlgebra.lean) | Idempotence and orthogonality of $\widehat{H}$ and $e_H$; $e_H = \widehat{H} - \widehat{H^*}$ in $p$-groups |
| [`CocyclicCover`](Papers/arxiv_2201_06366/CocyclicCover.lean) | Prime-power cyclic quotients and existence/uniqueness of $H^*$ |
| [`ElementaryAbelian`](Papers/arxiv_2201_06366/ElementaryAbelian.lean) | Constant socle height characterization of homocyclic $p$-groups, $\mathrm{Aut}(G)$-transitivity, and character duality |
| [`CornerReduction`](Papers/arxiv_2201_06366/CornerReduction.lean) | Corner algebra isomorphism $\varphi_T : \widehat{T}(\mathbb{F}G)\widehat{T} \simeq \mathbb{F}(G/T)$ and Lemma `reduction1` |
| [`KaplanskyExtension`](Papers/arxiv_2201_06366/KaplanskyExtension.lean) | Height-preserving extension and `[AT]` Prop. 1.1 for finite abelian $p$-groups |
| [`CharacterIdempotents`](Papers/arxiv_2201_06366/CharacterIdempotents.lean) | Character expansions, completeness $\sum e_H = 1$, nonvanishing, and cocyclic dimension formulas |
| [`PrimaryCocyclic`](Papers/arxiv_2201_06366/PrimaryCocyclic.lean) | Primary decomposition, `[AT]` Prop. 1.1 for finite abelian groups, and the $C_4 \rtimes C_4$ counterexample |
| [`MinimalIdeals`](Papers/arxiv_2201_06366/MinimalIdeals.lean) | Lemma `equivGiso`, character-ideal $G$-equivalence, and `[FM]` Thm. 4.1 (`cocyclicIdealSet_eq_setOf_isAtom`) |
| [`CocyclicWeight`](Papers/arxiv_2201_06366/CocyclicWeight.lean) | Minimum weight formulas $w(I_G) = |G|$, $w(I_H) = 2^{|\pi([G:H])|}|H|$, and $w(I_H) = 2|H|$ |
| [`HomocyclicClassification`](Papers/arxiv_2201_06366/HomocyclicClassification.lean) | `[AT]` Thm. 1.7 and Cor. 2.4(i)–(ii) (`nonisoexist`) |
| [`PGroupCharacterization`](Papers/arxiv_2201_06366/PGroupCharacterization.lean) | Section 3: Thm. `main1A`, Ex. `prime2`, Cor. `qgenerator`, Thm. `dimension`, Cor. `qgenetarordim`, Ex. $C_3/\mathbb{F}_4$, $\mathcal{I}_{\min}$ splitting-field theorems, and $C_9$ proof-step disproof |
| [`CompositeWeightAndEquiv`](Papers/arxiv_2201_06366/CompositeWeightAndEquiv.lean) | Composite $e_H = \prod_p e_{H_p}$, Lemma `reduction2`, Thms. `main2A` and `main2B`, and Ex. $C_6/\mathbb{F}_5$ |
| [`CompositeDimension`](Papers/arxiv_2201_06366/CompositeDimension.lean) | Lemma `dimeH`, repaired Ex. `counterex`, Prop. `equaldim`, two-odd-prime Condition C sufficiency, and Thm. `dimC` |

## Theorem Index

- **Section 1 & Preliminaries (`Sec:2`)**:
  - Forward preservation of parameters under $G$-equivalence (`IsGEquivalent.idealWeight_eq`, `.idealWeightDist_eq`, `.idealDim_eq`) and `conditionB_of_conditionA` (`Defs.lean`).
  - Cocyclic idempotent algebra (`isIdempotentElem_cocyclicIdem`, `cocyclicIdem_mul_cocyclicIdem_of_ne`, `cocyclicIdem_eq_sub_of_isPGroup`, `sum_cocyclicIdem_eq_one`) and primary product `cocyclicIdem_eq_prod_primaryPart` (`IdempotentAlgebra.lean`, `CharacterIdempotents.lean`, `CompositeWeightAndEquiv.lean`).
  - Corner algebra isomorphism $\varphi_T$ and Lemma `reduction1` (`quotientCornerAlgEquiv`, `wordWeight_eq_card_mul_wordWeight_quotientCornerAlgEquiv`, `idealWeight_quotientIdealOfCornerIdeal` in `CornerReduction.lean`).
  - Lemma `equivGiso` (`isGEquivalent_cocyclicIdeal_iff` in `MinimalIdeals.lean`), `[AT]` Prop. 1.1 (`isGIsomorphic_iff_nonempty_mulEquiv` + non-abelian counterexample in `PrimaryCocyclic.lean`), `[AT]` Thm. 1.7 and Cor. `nonisoexist` (`card_cocyclic_isoClasses_eq_card_divisors_exponent_iff`, `exists_not_mulEquiv_cocyclic_of_not_isHomocyclic`, `nonempty_mulEquiv_iff_card_eq_of_isHomocyclic` in `HomocyclicClassification.lean`).
- **Section 3 ($p$-groups)**:
  - Theorem `main1A` (`cocyclicIdealSet_pGroup_tfae`), Example `prime2` (`example_c2_zmod3`), Corollary `qgenerator` (`isAtom_pGroup_tfae_of_zmod_exponent_gen`), Theorem `dimension` (`conditionC_cocyclicIdealSet_pGroup_iff`), Corollary `qgenetarordim` (`conditionC_isAtom_pGroup_iff_of_zmod_exponent_gen`), Example $C_3/\mathbb{F}_4$ (`example_c3_galoisField_2_2`), splitting-field $\mathcal{I}_{\min}(\mathbb{F}G)$ characterizations (`nontrivialCharIdealSet_pGroup_tfae`, `conditionC_nontrivialCharIdealSet_pGroup_iff`), and the $C_9$ proof-step disproof (`erratum_zmod9_not_exists_order_gt_and_not_mem_zpowers`) in `PGroupCharacterization.lean`.
- **Section 4 (Composite groups)**:
  - Lemma `reduction2` (`idealWeight_cocyclicIdeal_eq_pow_sub`, `idealWeight_cocyclicIdeal_eq_pow_sdiff`), Theorem `main2A` (`conditionA_cocyclicIdealSet_iff`), Example $C_6/\mathbb{F}_5$ (`example_c6_zmod5`), and Theorem `main2B` (`conditionB_cocyclicIdealSet_iff`) in `CompositeWeightAndEquiv.lean`.
  - Lemma `dimeH` (`idealDim_cocyclicIdeal_eq_rat_prod`, `idealDim_cocyclicIdeal_eq_rat_cover`, `idealDim_cocyclicIdeal_eq_of_card_eq`), Example `counterex` disproof and repair (`counterex_erratum_disproof`, `counterex_repaired`), Proposition `equaldim` (`natCard_eq_of_idealDim_cocyclicIdeal_eq`), two-odd-prime sufficiency (`conditionC_cocyclicIdealSet_of_two_odd_primes`), and Theorem `dimC` (`isHomocyclic_sylow_of_conditionC_cocyclicIdealSet`, generalized beyond odd $|G|$) in `CompositeDimension.lean`.
