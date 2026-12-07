# Formalization of *On the structure of finite groups determined by the arithmetic and geometric means of element orders*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the structure of finite groups determined by the arithmetic and geometric means of element orders*
- **Author(s)**: Valentina Grazian, Carmine Monetta, Marialaura Noce
- **Copyright**: Copyright © 2022–2024 Valentina Grazian, Carmine Monetta, Marialaura Noce (arXiv preprint submitted 2022, v2 2023; published in *Communications in Algebra* 2024; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.13770v2 (`arXiv:2212.13770v2`, submitted 2022-12-28, revised 2023-03-06); published in *Communications in Algebra* **52** (2024), no. 7, 2715–2723 (DOI: https://doi.org/10.1080/00927872.2024.2305283)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, notations, preliminary lemmas, structural theorems, corollaries, and sharpness remarks/examples in `main.tex` (`arXiv:2212.13770v2`), including Section 2 properties (Lemmas 2.1–2.6, Notation 2.7, Lemma 2.8), Section 3 auxiliary lemmas (Lemmas 3.1–3.3), cited index criteria **Theorem 1.1** (a)–(e) (with (e) in `SolvabilityRemark.lean`), **Theorem A** ($p = 2$), **Theorem B** (odd prime $p$), **Theorem C** ($p = 3$, $p \le 5$, $p \le 13$), **Corollary 1.2**, **Corollary 1.3**, the Baniasad Azad–Khosravi $\psi''(D_{2p})$ theorem, all Section 1 sharpness examples and infinite witness families, and `nonvacuity_solvability_remark`.

- **Non-formalized background/computational remarks**: GAP numerical approximations displayed in Tables 1–2 (`0.437`, `0.420`, ..., `0.055`, `0.337`) are background software computations; exact algebraic values (such as $\psi''(C_2 \times C_2) = 7/16$ and $l(D_{2p}) = 2^{-1/2} p^{-(p+1)/(2p)}$) and strict benchmark inequalities are formalized directly. The brief literature remark in Section 1 citing Baniasad Azad–Khosravi–Jafarpour (2022, Theorem 1.2; boundary equality $\psi''(G) = \psi''(D_{2p})$ for $p > 5$) is not used in any proof of this paper.

## Module Map

### Paper Modules (`Papers/arxiv_2212_13770/`)

- [`Properties.lean`](Papers/arxiv_2212_13770/Properties.lean) — Section 2 properties (Lemmas 2.1–2.6: `lemma_2_1_bounds` through `lemma_2_6_cyclic_sylow_prod`; Notation 2.7: `theta_eq`, `theta_strictAnti`; Lemma 2.8: `lemma_2_8_semidirect_formula`, `lemma_2_8_semidirect_prime_complement`) and Section 3 auxiliary lemmas (`lemma_3_1_*`, `lemma_3_2_*`, `lemma_3_3_*`).
- [`PNilpotency.lean`](Papers/arxiv_2212_13770/PNilpotency.lean) — Cited index criteria `theorem_1_1_{a,b,c,d}_{sum,prod}`, `theoremA_two_nilpotent`, `dihedral_prodRatio_strictAnti`, `theoremB_main`, and `theoremB_pNilpotent`.
- [`MainResults.lean`](Papers/arxiv_2212_13770/MainResults.lean) — `akpnil_sumRatio_gt_dihedral`, `theoremC_{cyclicity,nilpotency,supersolvability}_{sum,prod}`, `corollary_1_2_two_primes_nilpotent`, `corollary_1_3_odd_order_cyclic`, `corollary_1_3_odd_order_cyclic_iff`, and `nonvacuity_main_results`.
- [`Sharpness.lean`](Papers/arxiv_2212_13770/Sharpness.lean) — Section 1 sharpness witnesses (`not_isPNilpotent_two_alternatingGroup_fin_four`, `not_isPNilpotent_dihedral_prime`, `elementOrderProdRatio_eq_and_isEmpty_mulEquiv_s3_c3_d18`, $C_p \times A_4$, $C_p \times A_5$, $C_p \times Q_8$, $C_p \times S_3$, strict benchmark separations, and $C_{315}$).
- [`SolvabilityRemark.lean`](Papers/arxiv_2212_13770/SolvabilityRemark.lean) — `theorem_1_1_e_sum`, `theorem_1_1_e_prod`, and `nonvacuity_solvability_remark`.

### Supporting `PaperLib` Modules (`PaperLib/GroupTheory/OrderOfElement/ElementOrderMean/`)

- `PaperLib/GroupTheory/OrderOfElement/ElementOrderMean/Basic.lean` — Core definitions of `elementOrderProd` ($\rho$), `elementOrderSumRatio` ($\psi''$), and `elementOrderProdRatio` ($l$) in `PaperLib.GroupTheory.OrderOfElement`, AM–GM bounds, coprime multiplicativity, quotient/cyclic-subgroup monotonicity, averaging principle above $p^{-1}$, cyclic prime-power and dihedral closed forms, and exact small-group evaluations.
- `PaperLib/GroupTheory/OrderOfElement/ElementOrderMean/SmallOrderBounds.lean` — Landau element-order bounds for symmetric groups of degree $\le 18$, $\mathrm{PSL}_2(\mathbb{F}_q)$ order bound $q + 1$, and $|\mathrm{Aut}(A_5)| = 120$ ($S_5 \simeq^* \mathrm{Aut}(A_5)$).
- `PaperLib/GroupTheory/OrderOfElement/ElementOrderMean/SemidirectProd.lean` — Semidirect-product formulas for $\rho(G)$ and $l(G)$, cyclic normal Sylow quotient bounds, $\theta_p(x)$ monotonicity and $C_p \rtimes C_q$ dichotomy, real monotonicity profiles, odd-order cyclic few-prime bound, and Frattini/$p'$-core/supersolvable $p$-nilpotency lifting.
- `PaperLib/GroupTheory/OrderOfElement/ElementOrderMean/SumDihedralCriteria.lean` — Baniasad Azad–Khosravi structure theorems above $\psi''(D_{2p})$ (supersolvability, abelian $G'$, $[G', G'] \le Z(G)$, $p$-nilpotency, and $O_p(G) \times O_{p'}(G)$ splitting).
- `PaperLib/GroupTheory/OrderOfElement/ElementOrderMean/IndexCriteria.lean` — Structural index criteria above $C_2 \times C_2$, $Q_8$, $S_3$, and $A_4$ for both $\psi''$ and $l$ under standard Lean axioms.
- `PaperLib/GroupTheory/OrderOfElement/ElementOrderMean/SimpleCyclicIndex.lean` — CFSG classification of finite nonabelian simple groups with a cyclic subgroup of index $\le 18$ and resulting solvability criteria above $A_5$.

## Axioms

- All declarations in [`Properties.lean`](Papers/arxiv_2212_13770/Properties.lean), [`PNilpotency.lean`](Papers/arxiv_2212_13770/PNilpotency.lean), [`MainResults.lean`](Papers/arxiv_2212_13770/MainResults.lean), [`Sharpness.lean`](Papers/arxiv_2212_13770/Sharpness.lean), and `nonvacuity_solvability_remark` in [`SolvabilityRemark.lean`](Papers/arxiv_2212_13770/SolvabilityRemark.lean) rely exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Only the cited background solvability criteria `theorem_1_1_e_sum` and `theorem_1_1_e_prod` in [`SolvabilityRemark.lean`](Papers/arxiv_2212_13770/SolvabilityRemark.lean) depend transitively (via `PaperLib.GroupTheory.OrderOfElement.ElementOrderMean.SimpleCyclicIndex`) on the Classification of Finite Simple Groups (CFSG) `@[megatheorem]` declaration `PaperLib.GroupTheory.FiniteSimpleGroup.finite_isSimpleGroup_and_natCard_eq_iff` in `PaperLib`.

## Formalization Notes

None. All definitions, lemmas, Theorem 1.1(a)–(e), Theorems A–C, Corollaries 1.2–1.3, and Section 1 sharpness examples are formalized faithfully with respect to `main.tex` (`arXiv:2212.13770v2`).
