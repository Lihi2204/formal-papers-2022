# Partial impulse observability of linear descriptor systems (`arXiv:2201.07575v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Partial impulse observability of linear descriptor systems*
- **Author(s)**: Juhi Jaiswal, Thomas Berger, Nutan Kumar Tomar
- **Copyright**: Copyright © 2022 Juhi Jaiswal, Thomas Berger, Nutan Kumar Tomar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.07575 (`arXiv:2201.07575v1`); DOI: https://doi.org/10.1016/j.sysconle.2022.105352; *Systems & Control Letters*, Volume 168, October 2022, 105352
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization proves all mathematical results of Jaiswal, Berger, and Tomar (`arXiv:2201.07575v1`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions. In particular, the Kronecker Canonical Form for arbitrary rectangular matrix pencils over algebraically closed fields (Lemma 1, Eq. (4)) is proved in full under standard Lean axioms in `PaperLib.LinearAlgebra.Matrix.KroneckerCanonicalForm` and `PaperLib.LinearAlgebra.Matrix.KroneckerPencilReduction`. Prose-only implementation and numerical-conditioning commentary (Remark 2, the MATLAB implementation note in Remark 6, and Section 6 conclusion prose) are non-formal remarks.

## Formalization Notes

1. **Definition 3 (Section 2, `arXiv:2201.07575v1`) — Transposed recurrence for the second Wong sequence.**
   - *Printed statement*: $\mathcal{W}^0_{[E,A]} := \{0\}$, $\mathcal{W}^{i+1}_{[E,A]} := A^{-1}(E \mathcal{W}^i_{[E,A]})$.
   - *Mathematical note*: The roles of $E$ and $A$ are swapped relative to the standard second Wong sequence $\mathcal{W}^{i+1}_{[E,A]} := E^{-1}(A \mathcal{W}^i_{[E,A]})$ (for which $\mathcal{W}^1_{[E,A]} = \ker E$) used in the paper's own proof of Theorem 3 (Section 4) and in Berger–Ilchmann–Trenn (2012). On the Section 3 system ($E = \begin{bmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 0 & 0 & 0 \end{bmatrix}$, $A = I_3$, $C = \begin{bmatrix} 0 & 0 & 1 \end{bmatrix}$, $L = \begin{bmatrix} 0 & 1 & 0 \end{bmatrix}$), the literal printed recurrence yields $\mathcal{W}^{*,\mathrm{lit}}_{[\bar{E},\bar{A}]} = \{0\}$, so the literal condition of Theorem 3(d) holds even though the system is not partially impulse observable with respect to $L$.
   - *Formal disproof*: `Papers.arxiv_2201_07575.exists_counterexample_wongSeqLiteral` in `Papers/arxiv_2201_07575/WongSequence.lean`.
   - *Sharp repair*: `Papers.arxiv_2201_07575.wongSeq` implements the intended second Wong sequence $\mathcal{W}^{i+1}_{[E,A]} := E^{-1}(A \mathcal{W}^i_{[E,A]})$, under which Theorem 3 (`Papers.arxiv_2201_07575.theorem2`) and Lemma 4 (`Papers.arxiv_2201_07575.lemma4_isImpulseObservable_iff_wong`) hold.

2. **Remark 6 (Section 4, `arXiv:2201.07575v1`) — Off-by-one block count $s$ vs. $s + 1$.**
   - *Printed statement*: If $s$ is the least positive integer such that $\mathcal{W}^{s+1}_{[\bar{E},\bar{A}]} = \mathcal{W}^s_{[\bar{E},\bar{A}]}$, then the number $(n + 1)$ in Theorem 3(c) can be replaced by $s$.
   - *Mathematical note*: The rank condition $\mathrm{rank}\,\mathcal{F}_s = \mathrm{rank}\,\mathcal{F}_{s,L}$ only tests vectors in $\mathcal{W}^{s-1}_{[\bar{E},\bar{A}]} \cap \bar{A}^{-1}(\mathrm{im}\,\bar{E})$, which may omit vectors in $\mathcal{W}^s_{[\bar{E},\bar{A}]} \cap \bar{A}^{-1}(\mathrm{im}\,\bar{E})$. For $E = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$, $A = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}$, $C = \begin{bmatrix} 0 & 0 \end{bmatrix}$, $L = \begin{bmatrix} 0 & 1 \end{bmatrix}$, the least positive stabilization index is $s = 2$ and $\mathrm{rank}\,\mathcal{F}_2 = \mathrm{rank}\,\mathcal{F}_{2,L}$, yet the system is not partially impulse observable with respect to $L$.
   - *Formal disproof*: `Papers.arxiv_2201_07575.not_rem7_literal` in `Papers/arxiv_2201_07575/WongSequence.lean`.
   - *Sharp repair*: Replacing $(n + 1)$ by $s + 1$ blocks is necessary and sufficient whenever $\mathcal{W}^{s+1}_{[\bar{E},\bar{A}]} = \mathcal{W}^s_{[\bar{E},\bar{A}]}$, proved in `Papers.arxiv_2201_07575.wongCondition_iff_rank_blockMatF_of_wongSeq_eq` (`Papers/arxiv_2201_07575/WongSequence.lean`).

3. **Block-entry typographical misprints in Theorem 2 (Eq. (15)) and Section 4 (Eqs. (26) and (27)).**
   - *Printed statement*: In Eq. (15) of Theorem 2, the $(2,3)$ block of the $L$-matrix prints $C_1 A_2$ in place of $L_1 A_2$ (which appears in Eq. (19) in the proof of Theorem 2); in Eq. (26) (row 5, column 1) and Eq. (27) (row 2, column 1 of the right-hand matrix), the block prints $C_\sigma J_\sigma^2$ in place of $L_\sigma J_\sigma^2$ (matching $L_\sigma J_\sigma^2$ in the general formula Eq. (28)).
   - *Formalization*: `Papers.arxiv_2201_07575.thm1Mat` (`Papers/arxiv_2201_07575/MainResults.lean`) and `Papers.arxiv_2201_07575.kcfRedUpper` (`Papers/arxiv_2201_07575/KCFReduction.lean`) formalize the intended uniform $L$-block formulas.

## Module Map

- `Papers/arxiv_2201_07575.lean`: Top-level umbrella re-exporting all seven modules below.
- `Papers/arxiv_2201_07575/Defs.lean`: Real and complex piecewise-smooth distributions (`PwSmoothDist`, `PwSmoothDistC`), distributional derivatives, Dirac delta impulses, Heaviside distribution, convolution identity Eq. (16), descriptor system Eq. (1), ITP-behavior $\mathscr{B}$, Definitions 1–2 (`IsPartiallyImpulseObservable`), and impulse observability (`IsImpulseObservable`).
- `Papers/arxiv_2201_07575/WongSequence.lean`: Lemma 2, Lemma 3, Definition 3 (second Wong sequence `wongSeq` / `wongLimit` plus literal-typo witness `exists_counterexample_wongSeqLiteral`), augmented matrices $\bar{E}, \bar{A}, \bar{E}_1, \bar{A}_1$, block-bidiagonal matrices $\mathcal{F}_l$ and $\mathcal{F}_{l,L}$, Eq. (29) (kernel characterization of $\mathrm{rank}\,\mathcal{F}_l = \mathrm{rank}\,\mathcal{F}_{l,L}$), Theorem 3 algebraic equivalences `(b) ↔ (c) ↔ (d)`, Remark 5, and Remark 6 (sharp $(s+1)$-block characterization `wongCondition_iff_rank_blockMatF_of_wongSeq_eq` and literal $s$-block counterexample `not_rem7_literal`).
- `Papers/arxiv_2201_07575/DistSolutions.lean`: Remark 4, equivalence of real and complex partial impulse observability, invariance under strict pencil equivalence, KCF block solution analysis S1–S4 (Eqs. (6)–(9)), and Remark 3 (`kcf_impulses_only_eps_sigma`).
- `Papers/arxiv_2201_07575/KCFReduction.lean`: Strict-equivalence invariance of $\mathrm{rank}\,\mathcal{F}_l$ and $\mathrm{rank}\,\mathcal{F}_{l,L}$, recall of Lemma 1 (KCF, Eq. (4)) and Remark 1, split Kronecker canonical form (`exists_split_kroneckerCanonicalForm`), and reduced KCF block matrices (`kcfRedUpper`, `kcfRedC`, `kcfRedCL`).
- `Papers/arxiv_2201_07575/KCFRankFormula.lean`: Kernel equivalence and general KCF rank reductions (Section 4, Eqs. (21)–(28)).
- `Papers/arxiv_2201_07575/MainResults.lean`: Theorem 2 (Eq. (15), `theorem1`, plus `theorem1_exists` and `theorem1_nonvacuity`), Theorem 3 (`theorem2`, full four-way equivalence of (a), (b), (c), and (d), plus `theorem2_tfae`), Lemma 4 (`lemma4_isImpulseObservable_iff_wong`), and the I-observability rank criterion Eq. (10) (`isImpulseObservable_iff_rank_criterion`).
- `Papers/arxiv_2201_07575/Examples.lean`: Section 3 counterexample (Eq. (11)) and disproof of Theorem 1 / Darouach's criterion Eq. (2) (`DarouachCondition`, `not_darouach_theorem`), together with Examples 1–3 (Section 5).

## Reusable Library Modules Added

- `PaperLib.LinearAlgebra.Matrix.KroneckerCanonicalForm`: Kronecker singular blocks ($\epsilon$- and $\eta$-blocks), regular matrix pencils, strict equivalence, Weierstrass canonical form (`Matrix.exists_weierstrassCanonicalForm`), and $\epsilon$-block splitting (`Matrix.exists_unit_kroneckerEpsPencil_split`).
- `PaperLib.LinearAlgebra.Matrix.KroneckerPencilReduction`: Full Kronecker Canonical Form (`Matrix.exists_kroneckerCanonicalForm`) for arbitrary rectangular matrix pencils over an algebraically closed field and characterization of pencil regularity by absence of singular blocks (`Matrix.isRegularRectPencil_iff_kronecker_no_singular_blocks`, corresponding to Lemma 1 and Remark 1).
