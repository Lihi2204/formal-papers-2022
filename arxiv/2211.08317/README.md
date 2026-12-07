# The Logic of Quantum Mechanics Incorporating Time Dimension (`arXiv:2211.08317`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Ivan Chajda and Helmut Länger, *"The logic of quantum mechanics incorporating time dimension"* (`arXiv:2211.08317`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

Source: Ivan Chajda and Helmut Länger, *"The logic of quantum mechanics incorporating time dimension"* (`arXiv:2211.08317`, `main.tex`).

### 1. Missing Seriality and Reflexivity Hypotheses in Remark 5.5 (`main.tex:577-579`)

- **Source location**: Section 5, Remark 5.5 (`main.tex:577-579`; see also the parallel observation at `main.tex:497`).
- **Source claim**: For arbitrary tense operators $P, F, H, G$ on a complete orthomodular lattice $\mathbf{L}$ with induced relation $R = R_{P,F,H,G}$ and induced operators $P^*, F^*, H^*, G^*$, Remark 5.5 states unconditionally that $(\mathbf{L}, P^*, F^*, H^*, G^*)$ forms a dynamic algebra and satisfies Theorems 4.3 and 4.4.
- **Note**: Without additional hypotheses on $P, F, H, G$ (or $R$), neither conclusion holds in general:
  1. **Dynamic-algebra failure without bidirectional seriality**: Taking $T = \{0, 1\}$, $\mathbf{L} = L_{10}$ (Example 2.1), and $P, F, H, G$ induced by the non-empty relation $R_0 = \{(0, 1)\}$, Theorem 5.6 yields $R = R_0$ and $P^* = P$. Since $0$ has no $R$-predecessor, $P^*(\top)(0) = \bot \ne \top$, violating the dynamic-algebra axioms.
  2. **Mixed Sasaki-tense inequality failure without reflexivity**: Even when $R$ is bidirectionally serial so that $(\mathbf{L}, P^*, F^*, H^*, G^*)$ *does* form a dynamic algebra—for example on $T = \{0, 1, 2\}$ and $\mathbf{L} = L_{10}$ with the cyclic successor relation $R_0 = \{(0, 1), (1, 2), (2, 0)\}$, where $R = R_0$—Theorem 4.4(i) ($p \le q \to P^*(P^*(p) \odot q)$) fails for $p = (\top, \bot, \bot)$ and $q = (\top, \top, \top)$ because $R$ is irreflexive.
- **Formalization repair & counterexample**:
  - `Papers.arxiv_2211_08317.remark5_5_unconditional_counterexample` (`TimeFrameConstruction.lean`) provides a formal counterexample to both parts of the unguarded claim on $\mathbf{L} = L_{10}$.
  - `Papers.arxiv_2211_08317.induced_tense_dynamic_and_sasaki_remark5_5` (`TimeFrameConstruction.lean`) formalizes the amended statement under the sandwich hypothesis $H(q) \le q \le P(q)$ and $G(q) \le q \le F(q)$ for all $q \in L^T$ (which is equivalent to reflexivity of $R$, and hence implies bidirectional seriality, matching Example 5.4).

### 2. Standing Conventions

1. **Bidirectional seriality (`main.tex:85`)**: The paper defines a relation $R$ on $T$ to be *serial* if for every $s \in T$ there exist **both** a predecessor $t \in T$ with $t \mathrel{R} s$ and a successor $u \in T$ with $s \mathrel{R} u$, formalized distinctly from forward-only seriality (`SetRel.IsSerial`) as `SetRel.IsBidirectionalSerial`.
2. **Nontriviality standing assumption (`main.tex:106`, Theorem 5.6)**: Section 2 fixes $\mathbf{L}$ to be a *non-trivial* complete (orthomodular) lattice throughout the paper. Theorem 5.6 (`inducedRel_of_tense_eq_thm4`) and Remark 5.7 (`tense_induced_iff_fixed_point_remark5_7`) carry the explicit `[Nontrivial L]` typeclass binder.

## Source & Attribution

- **Title**: *The logic of quantum mechanics incorporating time dimension*
- **Author(s)**: Ivan Chajda, Helmut Länger
- **Copyright**: Copyright © 2022 Ivan Chajda, Helmut Länger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.08317 (`arXiv:2211.08317v1`); arXiv math.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All declarations for this paper live in `namespace Papers.arxiv_2211_08317` and build on canonical `Mathlib` and `PaperLib` carriers (`CompleteLattice`, `SetRel`, `Ortholattice.sasakiProj`, `Ortholattice.sasakiHook`, and `PaperLib.Logic.NonClassical.TenseDynamicAlgebra`):

- **`PaperLib/Logic/NonClassical/TenseDynamicAlgebra.lean`** (shared prerequisites):
  - Diamond-free `QuantumLogic.CompleteOrtholattice` and `QuantumLogic.CompleteOrthomodularLattice` hierarchy with `CompleteBooleanAlgebra`, `ClosedSubmodule` (Hilbert closed subspaces), and `Pi` (`T → L`) instances;
  - Complete De Morgan laws (`compl_sSup`, `compl_sInf`, `compl_iSup`, `compl_iInf`) and Sasaki identities (`sasakiProj_sasakiHook_eq_inf`, `le_sasakiHook_sasakiProj`);
  - Bidirectionally serial relations `SetRel.IsBidirectionalSerial`, induced tense operators `SetRel.tenseP`, `tenseF`, `tenseH`, `tenseG`, dynamic pairs `TenseAlgebra.IsDynamicPair`, dynamic algebras `TenseAlgebra.IsDynamicAlgebra`, and induced relations `TenseAlgebra.inducedRelPF`, `inducedRelHG`, `inducedRel`.
- **`Papers/arxiv-2211.08317/ExampleLattice.lean`**:
  - Concrete 10-element non-distributive orthomodular lattice `L10` (Figure 1, Example 2.1);
  - Exact evaluation tables for Example 2.1 (`P, F, H, G` on `(Fin 5, ≤)`), Section 3 (`PG(p) < p < GP(p)`, `PG(q) < q < GP(q)`), and Example 5.4 (`ex2` separation `P* < P`, `F* < F` and explicit `R = {1}² ∪ {2}² ∪ {3,4,5}²`).
- **`Papers/arxiv-2211.08317/DynamicPairs.lean`**:
  - Section 2 De Morgan laws (`tense_demorgan_H`, `tense_demorgan_G`);
  - Section 3 theorems: Theorem 3.1 (`tense_dynamic_algebra_thm1`, `tense_isDynamicAlgebra`), Theorem 3.3 (`tense_le_comparison_thm2`), and Theorem 3.4 (`tense_composition_thm3_4`);
  - Section 4 Sasaki connections: Proposition 4.1 (`sasaki_basic_prop1`), Lemma 4.2 (`sasaki_identity_lem1`), Theorem 4.3 (`tense_sasaki_equiv_thm6`), and all eight parts of Theorem 4.4 (`tense_sasaki_mixed_thm7`).
- **`Papers/arxiv-2211.08317/TimeFrameConstruction.lean`**:
  - Section 5 time-frame reconstruction theorems: Theorems 5.1–5.2 (`induced_tensePF_le_thm8`, `le_induced_tenseHG_thm9`), Corollary 5.3 (`induced_tense_bounds_cor1`), Remark 5.5 (`induced_tense_dynamic_and_sasaki_remark5_5` under the sandwich/reflexivity hypothesis, together with `remark5_5_unconditional_counterexample`; see `## Formalization Notes`), Theorem 5.6 (`inducedRel_of_tense_eq_thm4`), Remark 5.7 (`tense_induced_iff_fixed_point_remark5_7`), Theorem 5.8 (`extended_frame_PF_thm3`), dual Theorem 5.9 (`extended_frame_HG_thm5_9`), and the 15-column Example 5.10 verification (`ex5_10_barR_restrict_eq`, `ex5_10_extend_ex1P_eq`, `ex5_10_barP_eq`, `ex5_10_barF_eq`).
