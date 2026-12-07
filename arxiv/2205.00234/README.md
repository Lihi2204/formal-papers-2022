# Characteristic properties of $\sigma$-A-nuclei of a quasigroup (`arXiv:2205.00234`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Characteristic properties of $\sigma$-A-nuclei of a quasigroup* by Dimpy Chauhan, Indivar Gupta, and Rashmi Verma (`arXiv:2205.00234`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below concern compiled statements in `main.tex` (`arXiv:2205.00234`, Dimpy Chauhan, Indivar Gupta, and Rashmi Verma). Every discrepancy listed has a verified counterexample and amended statement proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers.arxiv_2205_00234`.

1. **Parastrophe `(1 2 3)` and `(1 3 2)` prose convention (`main.tex:92-93`)**
   - *Compiled text*: Displays $x \ast y = z \iff y \ast^{(1\,2\,3)} z = x \iff z \ast^{(1\,3\,2)} x = y$.
   - *Discrepancy & repair*: Under the left-to-right right-action convention $M_{A^\sigma}(x_1, x_2, x_3) \iff M_A(x_{\sigma 1}, x_{\sigma 2}, x_{\sigma 3})$ used consistently throughout Table 2 (`main.tex:252-262`), Theorem 4 (`main.tex:669-698`), Table 5 (`main.tex:777-792`), Table 6 (`main.tex:915-1037`), and equation `(15)` (`main.tex:1054-1058`), the `(1 2 3)` and `(1 3 2)` parastrophes are the opposite pair: $x \ast y = z \iff z \ast^{(1\,2\,3)} x = y \iff y \ast^{(1\,3\,2)} z = x$.
   - *Formal witness*: `Papers.arxiv_2205_00234.erratum_lines_92_93_parastrophe_swap` (`WitnessesAndErrata.lean`) and `mulRel_parastrophe` (`Defs.lean`).

2. **Isotope equation `(1)` left- vs. right-action convention (`main.tex:142`)**
   - *Compiled text*: Defines the isotopic image $(G, \circ) = (G, \ast)R$ with $R = (\alpha_1, \alpha_2, \alpha_3)$ by $x \circ y = \alpha_3^{-1}(\alpha_1 x \ast \alpha_2 y)$.
   - *Discrepancy & repair*: Under left-to-right permutation composition in `RPerm Q` (`(f * g).unop x = g.unop (f.unop x)`), Table 2 (`main.tex:252-262`), Theorem 4 (`main.tex:669-698`), Table 5 (`main.tex:777-792`), and equation `(15)` (`main.tex:1054-1058`) require the dual right-action isotope $u \circ v = \alpha_3(\alpha_1^{-1} u \ast \alpha_2^{-1} v)$ (replacing $R$ by $R^{-1}$ relative to literal equation `(1)`), equivalently $\alpha_1 x \circ \alpha_2 y = \alpha_3(x \ast y)$. Evaluating Table 2 or equation `(15)` with literal equation `(1)` (`R⁻¹` relative to `isotope`) fails on `(ZMod 5, 2x + 3y)`.
   - *Formal witness*: `Papers.arxiv_2205_00234.erratum_line_142_eq1_left_vs_right` (`WitnessesAndErrata.lean`) and `groupoidIsotope`, `isotope`, `qmul_isotope` (`Defs.lean`).

3. **Isostrophe binary formula (`main.tex:162`)**
   - *Compiled text*: States $B(x_1, x_2) = A(x_1, x_2)(\sigma, R) = \alpha_3^{-1} A(\alpha_1 x_{\sigma^{-1} 1}, \alpha_2 x_{\sigma^{-1} 2})$ for general $\sigma \in S_3$.
   - *Discrepancy & repair*: Both for $\sigma(3) = 3$ (inheriting the $R$ vs. $R^{-1}$ convention from equation `(1)`) and for $\sigma(3) \neq 3$ (where the third coordinate $x_3 = B(x_1, x_2)$ is omitted from the permutation action on the right-hand side, leaving $x_3$ unpermuted in $A(\dots)$), the literal binary formula fails. The ternary relation characterization $B = (A^\sigma)R$ (`main.tex:167-169`) is universally valid: $M_B(x_1, x_2, x_3) \iff M_A(\alpha_{\sigma 1}^{-1}(x_{\sigma 1}), \alpha_{\sigma 2}^{-1}(x_{\sigma 2}), \alpha_{\sigma 3}^{-1}(x_{\sigma 3}))$.
   - *Formal witness*: `Papers.arxiv_2205_00234.erratum_line_162_isostrophe_eq2_false` (`WitnessesAndErrata.lean`) and `mulRel_isostrophe` (`Defs.lean`).

4. **Inverse of an isostrophism third-coordinate index typo (`main.tex:198`)**
   - *Compiled text*: Prints $(\sigma, R)^{-1} = (\sigma^{-1}, (\alpha_{\sigma 1}^{-1}, \alpha_{\sigma 2}^{-1}, \alpha_{\sigma 2}^{-1}))$.
   - *Discrepancy & repair*: The third coordinate should be $\alpha_{\sigma 3}^{-1}$ (matching equation `(8)` at `main.tex:385`).
   - *Formal witness*: `Papers.arxiv_2205_00234.erratum_line_198_inv_third_coord_typo` (`WitnessesAndErrata.lean`) and `Isostrophism.inv_mk` (`Defs.lean`).

5. **Trivial component sets when the $\sigma$-A-nucleus is empty (`main.tex:281`)**
   - *Compiled text*: Asserts unconditionally that $\prescript{\sigma}{2} N_l^A = \prescript{\sigma}{1} N_r^A = \prescript{\sigma}{3} N_m^A = \{\varepsilon\}$.
   - *Discrepancy & repair*: When $\prescript{\sigma}{} N_u^A = \emptyset$, all of its component sets are $\emptyset$, not $\{\varepsilon\}$. The equality to $\{\varepsilon\}$ holds precisely when $\prescript{\sigma}{} N_u^A \neq \emptyset$.
   - *Formal witness*: `Papers.arxiv_2205_00234.erratum_line_281_trivial_comp_when_empty` (`WitnessesAndErrata.lean`), `sigmaANucleusComp_fixedIdx_of_nonempty`, and `sigmaANucleusComp_eq_empty_of_empty` (`Defs.lean`).

6. **Remark 1 inverse tuple formula (`main.tex:285`)**
   - *Compiled text*: Writes $(\sigma, (\alpha_1, \alpha_2, \alpha_3)) \in \prescript{\sigma}{}N_l^A \iff (\sigma^{-1}, (\alpha_{\sigma^{-1} 1}, \alpha_{\sigma^{-1} 2}, \alpha_{\sigma^{-1} 3})) \in \prescript{\sigma^{-1}}{}N_v^A$.
   - *Discrepancy & repair*: Both inverse operations on $\alpha_j$ and the forward index $\sigma j$ are needed: $(\sigma, R)^{-1} = (\sigma^{-1}, (\alpha_{\sigma 1}^{-1}, \alpha_{\sigma 2}^{-1}, \alpha_{\sigma 3}^{-1}))$. The nonemptiness equivalence `(5)` at `main.tex:292` holds unconditionally as stated.
   - *Formal witness*: `Papers.arxiv_2205_00234.erratum_line_285_remark1_inv_formula` (`WitnessesAndErrata.lean`), `mem_sigmaANucleus_inv_iff`, and `sigmaANucleus_nonempty_iff_inv` (`Defs.lean`).

7. **Table 4 right-hand sides for $(\sigma, \tau) = ((1\,2), (1\,2\,3))$ in the middle rows (`main.tex:589, 591`)**
   - *Compiled text*: Line 589 writes $\prescript{(1\,2)}{3}N_l^A \prescript{(1\,2\,3)}{1}N_m^A = \prescript{(1\,3)}{1}N_l^A$, and line 591 writes $\prescript{(1\,2)}{1}N_l^A \prescript{(1\,2\,3)}{2}N_m^A = \prescript{(1\,3)}{2}N_l^A$ (and Table 4 omits the $\neq \emptyset$ factor hypotheses of Theorem 3).
   - *Discrepancy & repair*: By Theorem 3(3) (`main.tex:492-500`), the right-hand sides belong to the middle $(1\,3)$-A-nucleus: $\prescript{(1\,3)}{1}N_m^A$ and $\prescript{(1\,3)}{2}N_m^A$, respectively, under left-factor nonemptiness (which strictly generalizes the two-factor nonemptiness condition of Theorem 3). (Also note Table 3 at `main.tex:434` omits the `=` sign in $(\prescript{(1\,3)}{3}N_l^A)^{-1} = \prescript{(1\,3)}{1}N_l^A$.)
   - *Formal witness*: `Papers.arxiv_2205_00234.table4_printed_line589_counterexample`, `Papers.arxiv_2205_00234.table4_printed_line591_counterexample` (`InversesAndProducts.lean`), `Papers.arxiv_2205_00234.erratum_lines_589_591_table4` (`WitnessesAndErrata.lean`), and repaired `table4_perm12_perm123_mid_0_repaired`, `table4_perm12_perm123_mid_1_repaired` (`InversesAndProducts.lean`).

8. **Theorem 4 forward implication (`main.tex:669, 680, 690`)**
   - *Compiled text*: Claims $\prescript{\sigma}{}N_l^\circ = \theta^{-1} \prescript{\tau\sigma\tau^{-1}}{} N_v^\ast \theta \iff \sigma = \varepsilon \text{ or } (1\,3)$ (and analogously $\sigma \in \{\varepsilon, (2\,3)\}$ for $N_r$ and $\sigma \in \{\varepsilon, (1\,2)\}$ for $N_m$) for an arbitrary isostrophy $\theta = (\tau, (\alpha_1, \alpha_2, \alpha_3))$.
   - *Discrepancy & repair*: The backward implication ($\Longleftarrow$) and all component formulas hold unconditionally. However, the forward implication ($\Longrightarrow$) fails whenever $\alpha_{\sigma^{-1} f} = \alpha_f$ at the fixed index $f$ (for example when $\alpha_1 = \alpha_2 = \alpha_3$, including all parastrophes in Theorem 5) or when both $\prescript{\sigma}{}N_u^\circ$ and $\prescript{\tau\sigma\tau^{-1}}{}N_v^\ast$ are empty. The exact necessary-and-sufficient condition is $\alpha_{\sigma^{-1} f} = \alpha_f \lor (\prescript{\sigma}{}N_u^\circ = \emptyset \land \prescript{\tau\sigma\tau^{-1}}{}N_v^\ast = \emptyset)$.
   - *Formal witness*: `Papers.arxiv_2205_00234.erratum_theorem4_forward_false` (`WitnessesAndErrata.lean`) and `sigmaANucleus_isostrophe_eq_iff` (`IsostrophyAndParastrophe.lean`).

9. **Corollary on isostrophic component sets (`main.tex:799-801`)**
   - *Compiled text*: States that isostrophic quasigroups have isomorphic components of $\sigma$-A-nucleus for $\sigma \in \{\varepsilon, (1\,2), (1\,3), (2\,3)\}$.
   - *Discrepancy & repair*: For $\sigma = \varepsilon$, component sets are subgroups and Table 2 gives genuine group isomorphisms (`MulEquiv`) to the corresponding permuted `(v, j)` component of Table 2 (generally a different nucleus kind/index). For $\sigma \in \{(1\,2), (1\,3), (2\,3)\}$, component sets need not be subgroups (e.g. $\prescript{(1\,3)}{1}N_l^A$ on $(\mathbb{Z}/3\mathbb{Z}, +)$ does not contain the identity and is not closed under composition), and Table 5 establishes bijections (`Equiv`) along the matched `(σ, u)` pairs `(1 3)/l`, `(2 3)/r`, `(1 2)/m` onto the permuted Table 5 partner `(τστ⁻¹, v, τ⁻¹ i)` rather than group isomorphisms or same-`(σ, u, i)` preservation.
   - *Formal witness*: `Papers.arxiv_2205_00234.erratum_corollary_not_subgroup_and_cross_u` (`WitnessesAndErrata.lean`), `aNucleusCompSubgroupEquiv`, and `sigmaANucleusCompEquiv` (`IsostrophyAndParastrophe.lean`).

10. **WIP quasigroup identification as $(J, \varepsilon, J)$-inverse (`main.tex:1072`)**
    - *Compiled text*: States that a WIP quasigroup with respect to $J$ ($x \cdot J(y \cdot x) = J y$) is a $(J, \varepsilon, J)$-inverse quasigroup ($J(x \cdot y) \cdot x = J y$).
    - *Discrepancy & repair*: $x \cdot J(y \cdot x) = J y$ holds if and only if $((1\,3\,2), (\varepsilon, J, J)) \in \mathrm{Aus}(Q, \cdot)$, which inverts to $((1\,2\,3), (J^{-1}, \varepsilon, J^{-1})) \in \mathrm{Aus}(Q, \cdot)$, i.e. a WIP quasigroup is a $(J^{-1}, \varepsilon, J^{-1})$-inverse quasigroup (agreeing with $(J, \varepsilon, J)$-inverse iff $J^2 = \varepsilon$). All downstream WIP normalizer assertions (`main.tex:1073, 1106`) remain unconditionally true because $(J^{-2}, J^{-2}, J^{-2}) = (J^2, J^2, J^2)^{-1}$ and normalizers are closed under inversion. (At `main.tex:1151`, "an LIP-quasigroup is a $\rho$-inverse quasigroup" is a typographical slip for "an RIP-quasigroup".)
    - *Formal witness*: `Papers.arxiv_2205_00234.erratum_line_1072_wip_not_j1j_inverse` (`WitnessesAndErrata.lean`) and `isWIP_iff_alphaBetaGammaInverse`, `wip_sq_mem_normalizer`, `wip_sq_mem_normalizer_mid_comp` (`InverseQuasigroups.lean`).

## Source & Attribution

- **Title**: *Characteristic properties of $\sigma$-A-nuclei of a quasigroup*
- **Author(s)**: Dimpy Chauhan, Indivar Gupta, Rashmi Verma
- **Copyright**: Copyright © 2022 Dimpy Chauhan, Indivar Gupta, Rashmi Verma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.00234 (`arXiv:2205.00234v1`); arXiv math.GR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All definitions, theorems, tables (all cells of Tables 2, 3, 4, 5, and 6), corollaries, and applications to inverse quasigroups from `main.tex` are formalized in `namespace Papers.arxiv_2205_00234` on general `[Mul Q]` groupoids (Definition 2 isotopes/autotopies and Definition 4 nuclear elements), canonical `Quasigroup` and `TQuasigroup` carriers (`PaperLib.Algebra.Loop.Basic`, `PaperLib.Algebra.TQuasigroup.Basic`), Mathlib's opposite permutation groups `(Equiv.Perm _)ᵐᵒᵖ` for left-to-right composition, and `Subgroup.normalizer` / `Pointwise` set operations.

Every compiled result is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with adjusted formulations and concrete counterexamples documented in `## Formalization Notes` for the statement discrepancies identified in the source text (parastrophe cycle convention at lines 92–93, isotope eq. `(1)` right-action convention at line 142, isostrophe binary eq. `(2)` at line 162, line 198 inverse typo, empty trivial components at line 281, Remark 1 inverse tuple at line 285, Table 4 entries at lines 589 and 591, Theorem 4 forward `⇒` condition at lines 669/680/690, the Corollary's bijection vs. subgroup distinction at lines 799–801, and WIP's `(J⁻¹, 1, J⁻¹)`-inverse identification at line 1072).

## Module Map

- [`PermAndNuclei.lean`](Papers/arxiv_2205_00234/PermAndNuclei.lean): Left-to-right $S_3$ and $\mathrm{Sym}(Q)$ permutation conventions, `NucleusKind`, quasigroup translations, groupoid nuclear predicates, and Garrison–Pflugfelder nucleus theorems (Section 2).
- [`Defs.lean`](Papers/arxiv_2205_00234/Defs.lean): The isostrophism group `Isostrophism Q`, general groupoid isotopes/autotopy groups (`groupoidIsotope`, `groupoidAutotopySubgroup`), parastrophes, quasigroup isotopes and isostrophes, Belousov's conjugation theorem (`Theorem 1`), A-nuclei, $\sigma$-A-nuclei, component sets, and Remark 1 (Section 2).
- [`InversesAndProducts.lean`](Papers/arxiv_2205_00234/InversesAndProducts.lean): Inverse sets (`Theorem 2`, `Table 3`), product characterizations (`Theorem 3`, `Table 4`), and Table 4 line 589/591 repairs and counterexamples (Section 3).
- [`IsostrophyAndParastrophe.lean`](Papers/arxiv_2205_00234/IsostrophyAndParastrophe.lean): Isostrophy conjugation (`Theorem 4` with sharp `iff` repair, `Table 2`, `Table 5`), subgroup/set-bijection `Corollary`, and parastrophe laws (`Theorem 5`, `Table 6`) (Sections 2–3).
- [`InverseQuasigroups.lean`](Papers/arxiv_2205_00234/InverseQuasigroups.lean): Full formalization of Section 4 on $(\alpha,\beta,\gamma)$-, WIP, CI, $(r,s,t)$-, $m$-, $\lambda$-, LIP, $\rho$-, RIP, IP, WCIP (including an elementary proof of $J^2 = 1$), and $\mu$-inverse quasigroups.
- [`WitnessesAndErrata.lean`](Papers/arxiv_2205_00234/WitnessesAndErrata.lean): Intended-domain non-vacuity witnesses on the non-quasigroup groupoid `(ZMod 4, *)`, the affine T-quasigroup `(ZMod 5, 2x + 3y)`, `(Fin 3, +)`, `(Fin 3, -x - y)`, and an asymmetric order-4 quasigroup, together with formal counterexamples for every item in `## Formalization Notes`.
