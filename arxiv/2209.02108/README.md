# Regularity results for degenerate wave equations in a neighborhood of the boundary

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Bruno S. V. Araújo, Reginaldo Demarque, Luiz Viana, *Regularity results for degenerate wave equations in a neighborhood of the boundary*, `arXiv:2209.02108` (`2-2021_boundary-degenerate.tex`).

Both items below are minor, repairable discrepancies in the preprint. Every main theorem of the paper (Theorems A.3, A.4, and A.6) and all downstream arguments hold without weakening.

### 1. Proposition B.3, Eq. (B.3) (`2-2021_boundary-degenerate.tex:566`)

- **Compiled statement**: Eq. (B.3) states
  $$\sup_{t \in [0, T]} \left( \|z(t)\|_{L^2(0, 1)}^2 + \|z_t(t)\|_{H_\alpha^{-1}} \right) \le C_{T, \alpha} \left( \|g\|_{L^1(0, T; L^2(0, 1))}^2 + \|z^1\|_{H_\alpha^{-1}}^2 + \|z^0\|_{L^2(0, 1)}^2 \right),$$
  omitting the exponent $2$ on $\|z_t(t)\|_{H_\alpha^{-1}}$.
- **Why the literal statement fails**: Taking $g = 0$, $z^0 = 0$, $t = 0$, and $z^1 = c w$ with $\|w\|_{H_\alpha^{-1}} = 1$ and $c = (2 C)^{-1} > 0$, the left-hand side equals $c$, whereas the right-hand side equals $C c^2 = c / 2 < c$.
- **Formal counterexample**: `Papers.arxiv_2209_02108.prop_well_pos_trans_literal_false` (`Papers/arxiv-2209.02108/VeryWeakLifting.lean`), proved for all $\alpha \in (0, 2)$, $T > 0$, and $C > 0$ under standard Lean axioms.
- **Formalization**: Squaring the velocity term to $\|z_t(t)\|_{H_\alpha^{-1}}^2$ yields the sharp quadratic energy bound, proved in `Papers.arxiv_2209_02108.veryWeakSol_norm_sq_add_deriv_sq_le` and `Papers.arxiv_2209_02108.prop_well_pos_trans`.

### 2. Appendix Lemma A.2, Eq. (A.2) (`2-2021_boundary-degenerate.tex:1104-1110`)

- **Compiled statement**: The second appendix lemma states that for every $a \in (0, 1)$ and $u \in H_\alpha^1$,
  $$\|u\|_{C^{0, 1/2}([a, 1])} \le C_{\alpha, a} \|u\|_{H_\alpha^1}, \qquad C_{\alpha, a} := \max\!\left\{(1 - a)^{-1/2}, \frac{(1 - a)^{1/2}}{a^{\alpha / 2}}\right\}.$$
- **Why the literal statement fails**: The proof bounds the Hölder seminorm by $[u]_{C^{0, 1/2}([a, 1])} \le a^{-\alpha / 2} \|u\|_{H_\alpha^1}$ (line 1121) and then bounds $|u(y)|$ separately (lines 1123–1136), omitting the seminorm constant $a^{-\alpha / 2}$ from $C_{\alpha, a}$. Whenever $a^\alpha < 1 - a$ (for instance $a = 1/4$ with $\alpha = 1$ or $\alpha = 1/2$), we have $\max\{(1 - a)^{-1/2}, (1 - a)^{1/2} / a^{\alpha/2}\} < a^{-\alpha / 2}$, and functions whose weighted derivative concentrates near $x = a$ strictly violate the literal bound even for the $1/2$-Hölder seminorm alone (and hence under both the sum norm $\|u\|_\infty + [u]_{C^{0,1/2}}$ and the max norm $\max(\|u\|_\infty, [u]_{C^{0,1/2}})$).
- **Formal counterexamples**: `Papers.arxiv_2209_02108.lemma_ineq_holder_literal_false_sdc` ($\alpha = 1, a = 1/4$) and `Papers.arxiv_2209_02108.lemma_ineq_holder_literal_false_wdc` ($\alpha = 1/2, a = 1/4$) in `Papers/arxiv-2209.02108/Embeddings.lean`, proved under standard Lean axioms.
- **Formalization**:
  - For the sum norm $\|u\|_{C^{0, 1/2}([a, 1])} = \|u\|_\infty + [u]_{C^{0, 1/2}([a, 1])}$, the sharp constant is $(1 + (1 - a)^{1/2}) / a^{\alpha / 2}$, proved in `Papers.arxiv_2209_02108.lemma_ineq_holder_repaired`.
  - For the seminorm $[u]_{C^{0, 1/2}([a, 1])}$ and the max norm $\max(\|u\|_\infty, [u]_{C^{0, 1/2}([a, 1])})$, the sharp constant is $1 / a^{\alpha / 2}$, proved in `Papers.arxiv_2209_02108.holderSeminorm_toHolderSpace_le` and `Papers.arxiv_2209_02108.lemma_ineq_holder_max_norm`.
  - For the supremum bound alone (the only form actually used in the proof of Theorem A.4, line 821), the paper's constant holds and is proved directly in `Papers.arxiv_2209_02108.rep_abs_le_paper_const`.

## Source & Attribution

- **Title**: *Regularity results for degenerate wave equations in a neighborhood of the boundary*
- **Author(s)**: Bruno S. V. Araújo, Reginaldo Demarque, Luiz Viana
- **Copyright**: Copyright © 2022 Bruno S. V. Araújo, Reginaldo Demarque, Luiz Viana (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.02108 (`arXiv:2209.02108v2`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, propositions, theorems, and appendix lemmas of Araújo, Demarque, and Viana (`arXiv:2209.02108`) on the boundary-layer regularity of weak and very weak solutions of the one-dimensional degenerate wave equation

$$u_{tt} - (x^\alpha u_x)_x = f \quad \text{in } Q = (0, T) \times (0, 1), \quad \alpha \in (0, 2),$$

covering both the weakly degenerate case ($\alpha \in (0, 1)$, Dirichlet condition $u(t, 0) = 0$) and the strongly degenerate case ($\alpha \in [1, 2)$, Neumann flux condition $(x^\alpha u_x)(t, 0) = 0$), with $u(t, 1) = 0$ at the non-degenerate boundary.

All results are proved under standard Lean axioms with zero `sorry`s and zero megatheorems. Two minor discrepancies in the preprint (a missing square in Proposition B.3 and an underestimated constant in Appendix Lemma A.2) are documented in `## Formalization Notes`, together with formal counterexamples to the literal statements and proofs of the sharp amended inequalities.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2209.02108/WeightedSobolev.lean` | Definition A.1(I)–(II) (`WeightedH1`, `IsWeightedH1Rep`), canonical absolutely continuous representative `WeightedH1.rep`, Hardy–Poincaré inequality, completeness, nontriviality |
| `Papers/arxiv-2209.02108/DualSpaces.lean` | Energy form `energyBilin`, equivalent Hilbert space `EnergyH1`, Lax–Milgram dual space `WeightedHNeg1` ($H_\alpha^{-1}$), Definition A.1(III) (`IsWeightedH2`, `weightedH2Norm`) |
| `Papers/arxiv-2209.02108/Embeddings.lean` | Appendix Lemma A.1 (`toW1p`, `lemma_im_ha_h1`), Appendix Lemma A.2 (`toHolderSpace`, `lemma_ineq_holder_repaired`, `lemma_ineq_holder_max_norm`, `rep_abs_le_paper_const`, and counterexamples `lemma_ineq_holder_literal_false_{sdc,wdc}`) |
| `Papers/arxiv-2209.02108/WaveSemigroup.lean` | Degenerate elliptic operator $A = -(x^\alpha u_x)_x$ (`opDomain`, `opApply`, `opInv`), flux representation `fluxRep`, classical boundary normal derivative `boundaryDeriv` (identified with `derivWithin` at $x = 1$), Lumer–Phillips semigroups (`waveSemigroup`, `backwardWaveSemigroup`), Duhamel formula (`waveDuhamel`) |
| `Papers/arxiv-2209.02108/WeakSolutions.lean` | Definition A.2 (`IsWeakTestFun`, `IsWeakSolution`), energy functional `waveEnergy`, density of classical data, uniqueness (`isWeakSolution_unique`), and Proposition B.1 (`prop_well_pos`) |
| `Papers/arxiv-2209.02108/MultiplierIdentities.lean` | Multiplier `rhoKappa`, pointwise energy-layer estimate `(2.12)`, and classical multiplier identities `(2.9)`–`(2.11)` |
| `Papers/arxiv-2209.02108/ClassicalRegularity.lean` | Classical hidden regularity (`classical_boundaryDeriv_L2_le`) and classical boundary-layer gradient bound (`classical_thm2_3`) |
| `Papers/arxiv-2209.02108/MultiplierRegularity.lean` | Continuous extension `weakBoundaryDeriv`, Proposition B.2 (`prop_trace`), Theorem A.4 (`thm_2_3`, `thm_2_3_deriv_rep`), and Theorem A.3 (`thm_2_1`) |
| `Papers/arxiv-2209.02108/VeryWeakBase.lean` | Definition A.5 (`IsVeryWeakSolution`, `transpositionTestSol`), uniqueness, operator $B$ on $Y = L^2(0, 1) \times H_\alpha^{-1}$ (`veryWeakOpB`, `inner_veryWeakOpB_self`, `isMDissipative_neg_veryWeakOpB`), and single-lifted weak solution |
| `Papers/arxiv-2209.02108/VeryWeakLifting.lean` | Existence of very weak solutions (`veryWeakSol_isVeryWeakSolution`), Proposition B.3 (`prop_well_pos_trans` and counterexample `prop_well_pos_trans_literal_false`), double time-integration lifting, and weak-* convergence (`veryWeakSol_weakStar_tendsto`) |
| `Papers/arxiv-2209.02108/VeryWeakSolutions.lean` | Distributional boundary derivative `veryWeakBoundaryPairing` and `HasL2BoundaryDeriv`, Theorem A.6 (`thm_3_1`), and joint WDC/SDC non-vacuity witnesses (`joint_nonvacuity_wdc`, `joint_nonvacuity_sdc`) |

## Main Results Correspondence

| Paper Item (`2-2021_boundary-degenerate.tex`) | Lean Declaration (`Papers.arxiv_2209_02108.*`) |
|:--- |:--- |
| Definition A.1(I)–(II): $H_\alpha^1$ (L356–376) | `WeightedH1`, `IsWeightedH1Rep`, `WeightedH1.completeSpace` |
| Definition A.1(III): $H_\alpha^2$ (L378–384) | `IsWeightedH2`, `weightedH2Norm`, `weightedH2Norm_eq` |
| Dual space $H_\alpha^{-1} = (H_\alpha^1)'$ (L387–389) | `WeightedHNeg1`, `rieszLaxMilgram`, `WeightedHNeg1.instInnerProductSpace` |
| Definition A.2 (L394–407) | `IsWeakTestFun`, `IsWeakSolution` |
| Theorem A.3 (L411–417, 839–849) | `thm_2_1` |
| Theorem A.4 (L420–426, 642–837) | `thm_2_3`, `thm_2_3_deriv_rep` |
| Definition A.5 (L449–469) | `IsVeryWeakSolution`, `transpositionTestSol` |
| Weak-* convergence (L484) | `veryWeakSol_weakStar_tendsto` |
| Theorem A.6 (L487–497, 879–1065) | `thm_3_1`, `HasL2BoundaryDeriv` |
| Proposition B.1 (L533–539) | `prop_well_pos`, `waveEnergy`, `waveEnergy_le` |
| Proposition B.2 (L549–557) | `prop_trace`, `weakBoundaryDeriv`, `weakBoundaryDerivL` |
| Operator $B$ on $Y = L^2(0, 1) \times H_\alpha^{-1}$ (L559–562) | `veryWeakOpB`, `inner_veryWeakOpB_self`, `isMDissipative_neg_veryWeakOpB` |
| Proposition B.3 (L563–569) | `prop_well_pos_trans` (repaired Eq. (B.3)), `prop_well_pos_trans_literal_false` |
| Multiplier $\rho_\kappa$ & identities `(2.9)`–`(2.11)` (L584–724) | `rhoKappa`, `classical_multiplier_identity_2_9`, `classical_multiplier_identity_2_10`, `classical_multiplier_identity_2_11` |
| Appendix Lemma A.1 (L1079–1092) | `toW1p`, `lemma_im_ha_h1` |
| Appendix Lemma A.2 (Eq. (A.2), L1104–1138) | `toHolderSpace`, `lemma_ineq_holder_repaired`, `lemma_ineq_holder_max_norm`, `holderSeminorm_toHolderSpace_le`, `rep_abs_le_paper_const`, `lemma_ineq_holder_literal_false_sdc`, `lemma_ineq_holder_literal_false_wdc` |
| Joint non-vacuity (WDC & SDC) | `joint_nonvacuity_wdc`, `joint_nonvacuity_sdc` |
