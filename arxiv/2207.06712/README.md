# On the Divisibility of 7-Elongated Plane Partition Diamonds by Powers of 8

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *On the Divisibility of 7-Elongated Plane Partition Diamonds by Powers of 8* (`arXiv:2207.06712v2`).

## Source & Attribution

- **Title**: On the Divisibility of 7-Elongated Plane Partition Diamonds by Powers of 8
- **Authors**: James A. Sellers, Nicolas Allen Smoot
- **Copyright**: Copyright © 2022 the authors (retained under the Creative Commons license below).
- **Source**: [https://arxiv.org/abs/2207.06712](https://arxiv.org/abs/2207.06712) (`arXiv:2207.06712v2`, submitted 2022-07-14, revised 2023-06-28; source file `main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: As stated in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the original source work is licensed as-is and provided without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 formalization (`Papers/arxiv_2207_06712.lean`, the modules under `Papers/arxiv_2207_06712/`, and `README.md`) is an AI-generated adaptation translating the mathematical definitions, lemmas, theorems, and proofs from the source preprint into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- All declarations in this formalization live inside `namespace Papers.arxiv_2207_06712` with zero `sorry`s and rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The paper's modular-function identities—namely the degree-18 polynomial identity for $L_1$, the modular equation `modX_thm`, and the Appendix formulas for $U(x^n)$ ($0 \le n \le 3$)—are proved directly in formal power series $\mathbb{Z}\llbracket q \rrbracket$ from Ramanujan $\varphi$/$\psi$ theta identities (`PaperLib.NumberTheory.QSeries.RamanujanTheta`) via a $z$-parameterization and $U_4$-projection, and `ModularBridge.lean` further connects $x(\tau)$ to the analytic Dedekind eta quotient on the upper half-plane $\mathbb{H}$ (`IsNewmanEtaQuotient`, weight-$0$ $\Gamma_0(8)$-invariance, exact cusp orders on $\Gamma_0(8)$, `qExpansion` agreement, and analytic Theorem 2.2 `modeqntheorem_analytic`).
- `UOp_LSeries` and `mainlemmag` / `mainlemmag_array` strictly generalize the $\alpha \ge 1$ and $n \ge 1$ index ranges in the paper to all $\alpha, n \in \mathbb{N}$.

## Module Overview

| Section / Topic | Source References | Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| $q$-Pochhammer series, $d_k(n)$, $\lambda_\alpha$, $L_\alpha$, $U$, $x$, $a_j$ | Lemma 2.1; Eq. (1.1), Eq. (1.2), Eq. (2.1)–(2.5), Eq. (2.7)–(2.8) | `Defs.lean` | `eulerProd`, `diamondSeries`, `diamondCount`, `diamondCount_zero_eq_card_partition`, `lambdaSeq`, `LSeries`, `UOp`, `UOp_LSeries`, `xSeries`, `aSeries`, `phiExp`, `aCoeff` |
| Ramanujan $\varphi/\psi$ identities, $z$- and $Y$-parameterizations, quartic dilation | Supports Section 5 & Appendix | `ThetaIdentities.lean` | `phiNegSeries_mul_eulerProd_two`, `ramanujanPsi_sq_eq_ramanujanPhi_mul_expand_two`, `ramanujanPhi_sq_add_rescale_neg_one`, `phiSeries_mul_phiNegSeries`, `zSeries`, `ySeries`, `xSeries_mul_one_sub_two_z_sq`, `zSeries_pow_four_eq_expand_four_ySeries` |
| $z$-relations for $\mathcal{A}$ and $D_7$, $U_4$-projection, $\mathbb{Z}[z]$ normalizer | Supports Section 5 & Appendix | `ZParamAlgebra.lean` | `ASeries_mul_eq_zSeries`, `prefactorLSeries_four_mul_q_diamondSeries_seven`, `U4Op_evalIntList_zSeries`, `evalIntList`, `everyFourth`, `listTrim` |
| Modular equation, $L_1$ expansion, Appendix $U(x^n)$ ($0 \le n \le 3$) and $2$-adic bounds | Theorem 2.2; Eq. (1.3), Eq. (2.6), Appendix Eq. (7.1)–(7.4) | `InitialRelations.lean` | `modX_thm`, `l1Coeffs`, `LSeries_one_eq`, `two_pow_dvd_l1Coeffs`, `u0Coeffs`–`u3Coeffs`, `UOp_one_eq`–`UOp_xSeries_cube_eq`, `UOp_xSeries_pow_base` |
| $2$-adic valuation bound $\pi(n,r)$ and induction for $U(x^n)$ | Section 3, Lemma 3.1; Eq. (3.1)–(3.2) | `MainLemma.lean` | `piExp`, `piExp_le_add_phiExp`, `UOp_xSeries_pow_induc`, `mainlemmag`, `mainlemmag_array` |
| Subspace $\mathcal{V}$, $U$-stability, divisibility by powers of $8$, concrete checks | Theorem 1.1, Theorem 1.2, Section 4, Theorem 4.1 | `MainTheorem.lean` | `thetaExp`, `VSpace`, `bigtheorem`, `LSeries_mem_eight_pow_VSpace`, `Thmmaintoc`, `Thm12`, `Thm12_int`, `diamondCount_seven_three_eq`, `LSeries_one_ne_zero` |
| Analytic $\Gamma_0(8)$ eta-quotient bridge, cusp orders, analytic modular equation | Section 2, Theorem 2.2; Eq. (2.5)–(2.6) | `ModularBridge.lean` | `xExp`, `xModular`, `xModular_isNewman`, `xModular_slash_Gamma0`, `cuspOrderGamma0`, `xModular_cuspOrders`, `qExpansion_xModular`, `modeqntheorem_analytic` |
| Umbrella re-export | All sections | `Papers/arxiv_2207_06712.lean` | Re-exports all modules in `Papers/arxiv_2207_06712/` |
