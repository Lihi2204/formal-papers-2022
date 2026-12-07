# The $\mathcal{X}$-series of a $p$-group and complements of abelian subgroups (`arXiv:2212.02217v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All declarations and proofs in this formalization are checked against `main.tex` (`arXiv:2212.02217v1`, *Results in Mathematics* 78, 161, 2023). Everything is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Degree-Indexed Condition in Definition 3.7(iv) and Theorem 3.8

- **Source location**: Section 3, Definition 3.7 (`main.tex:1099-1111`), Examples (1)–(3) (`main.tex:1114-1119`), and Theorem 3.8 (`main.tex:1123-1131`).
- **Source statement**:
  1. The introductory prose (`main.tex:1104`) mentions "the following three conditions" before listing four conditions (i)–(iv).
  2. Condition (iv) (`main.tex:1109`) states literally:
     > If $C$ is a cyclic group, then $\Omega_1(C) \leq \mathcal{B}_1(C)$ (and thus $\Omega_1(C) \leq \mathcal{W}_1(C)$ as well).
- **Discrepancy and formal counterexamples**:
  1. Under the literal condition $\Omega_1(C) \le \mathcal{B}_1(C)$ (`Papers.arxiv_2212_02217.IsLiteralGoodBackingSeries`), the conclusion of Theorem 3.8 does not hold. Defining `cutoffOneBackingSeries K i` to be `⊤` for `i ≤ 1` and `⊥` for `i ≥ 2`, `cutoffOneBackingSeries` satisfies all four conditions of `IsLiteralGoodBackingSeries` (`Papers.arxiv_2212_02217.isLiteralGoodBackingSeries_cutoffOneBackingSeries`), yet for $G = C_8 \times C_2$ (`Multiplicative (ZMod 8 × ZMod 2)`) and $A = \langle (2, 1) \rangle \le G$, one has $A \cap \mathcal{W}_i(G) = \mathcal{W}_i(A)$ for every $i \ge 1$ (`Papers.arxiv_2212_02217.inf_top_goodSeries_cutoffOneBackingSeries_zpowers_two_one`) while $A$ has no complement in $G$ (`Papers.arxiv_2212_02217.not_exists_isComplement'_zpowers_two_one_zmod_eight_prod_zmod_two`). This counterexample is packaged in `Papers.arxiv_2212_02217.exists_not_isComplement'_of_literalGoodBackingSeries_eq` (`Papers/arxiv_2212_02217/GoodSeriesComplements.lean`).
  2. Furthermore, for $\mathcal{B}_i(K) = \mho_{i-1}(K)$ (Example (2), `main.tex:1117`), condition (iv) is needed at the degree index $n$ rather than only at $i = 1$: at $|C| = p^n$ ($n \ge 1$), $\mathcal{B}_1(C) = \mho_0(C) = C$ trivially contains $\Omega_1(C)$, whereas the proof of Theorem 3.8 requires $\Omega_1(C) \le \mathcal{B}_n(C)$ so that $\Omega_1(C) \le \mathcal{W}_n(C)$ for every cyclic subgroup $C$ of order $p^n$.
  3. Finally, the parenthetical claim "(and thus $\Omega_1(C) \le \mathcal{W}_1(C)$ as well)" at `main.tex:1109` fails already for cyclic groups $C = C_p$ of prime order and the trivial backing series $\mathcal{B}_i(K) = K$ (`topBackingSeries`), since $\Omega_1(C_p) = C_p$ while $\mathcal{W}_1(C_p) = \mathcal{X}_1(C_p) = \Phi(C_p) = 1$. This is witnessed in `Papers.arxiv_2212_02217.not_top_ohm_one_le_top_goodSeries_multiplicative_zmod` (`Papers/arxiv_2212_02217/FrattiniComplements.lean`).
- **Adjusted formulation formalized**:
  - `Papers.arxiv_2212_02217.IsGoodBackingSeries` (`Papers/arxiv_2212_02217/Defs.lean`) strengthens condition (iv) to require $\Omega_1(C) \le \mathcal{B}_n(C)$ for every finite cyclic $p$-group $C$ of order $p^n$ ($n \ge 1$).
  - Under `IsGoodBackingSeries`, all concrete series from the paper — `topBackingSeries` ($\mathcal{B}_i(K) = K$), `ohmOneBackingSeries` ($\mathcal{B}_i(K) = \Omega_1(K)$), `agemoPredBackingSeries` ($\mathcal{B}_i(K) = \mho_{i-1}(K)$), and `agemoPredInfOhmOneBackingSeries` ($\mathcal{B}_i(K) = \mho_{i-1}(K) \cap \Omega_1(K)$) — satisfy `IsGoodBackingSeries` (`Papers/arxiv_2212_02217/FrattiniComplements.lean`), and Theorem 3.8 together with its bounded-exponent refinement are proved in full (`Papers.arxiv_2212_02217.isPGroup_exists_isComplement'_of_goodSeries_eq` and `Papers.arxiv_2212_02217.isPGroup_exists_isComplement'_of_goodSeries_eq_le_exponent` in `Papers/arxiv_2212_02217/GoodSeriesComplements.lean`).

## Source & Attribution

- **Title**: *The $\mathcal{X}$-series of a $p$-group and complements of abelian subgroups*
- **Author(s)**: Stefanos Aivazidis, Maria Loukaki
- **Copyright**: Copyright © 2022 Stefanos Aivazidis, Maria Loukaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.02217 (`arXiv:2212.02217v1`); DOI: https://doi.org/10.1007/s00025-023-01927-1; Results in Mathematics 78, 161 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of Stefanos Aivazidis and Maria Loukaki, *The $\mathcal{X}$-series of a $p$-group and complements of abelian subgroups* (`arXiv:2212.02217v1`, *Results in Mathematics* 78, 161, 2023), checked against `main.tex`.

Every theorem and definition is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms. In particular, Kaloujnine's 1946 theorem on the lower central series and nilpotency class of iterated cyclic wreath products and Sylow $p$-subgroups of symmetric groups (Kaloujnine 1946, used in Proposition 2.11 and Corollary 2.12) is proved from first principles under standard Lean axioms in `PaperLib/GroupTheory/PermutationWreathProduct/Kaloujnine.lean`.

See [Formalization Notes](#formalization-notes) for the degree-indexing refinement of Definition 3.7(iv) and Theorem 3.8, together with formal counterexamples to the literal formulation and the verified adjusted formulation proving all downstream results.

## Module Map

- **`Papers/arxiv_2212_02217.lean`** (`Papers.arxiv_2212_02217`): top-level export importing all six paper modules below.
- **`Papers/arxiv_2212_02217/Defs.lean`**:
  - Gaschütz's complementation theorem and Sylow Reduktionssatz (Section 1).
  - Definitions of `indexPowSet`, `xSeries`, and `frattiniSeries`, characteristicity, and Lemma 2.2 (i)–(vi).
  - Order-8 quaternion stabilization $\mathcal{X}_1(Q_8) = \mathcal{X}_2(Q_8) \neq 1$, $\mathcal{X}_1(G/N) = \mathcal{X}_1(G)N/N$, and the order-16 counterexample $\mathcal{G} = C_4 \rtimes C_4$ with $N = \langle a^2 b^2 \rangle$ (Remark 2.3).
  - Section 3 good-backing-series predicates `IsGoodBackingSeries`, `IsLiteralGoodBackingSeries`, and `goodSeries`.
- **`Papers/arxiv_2212_02217/XSeriesProperties.lean`**:
  - Theorem 1.3, Proposition 2.4, Lemma 2.5, Theorem 2.6, and Corollary 2.7.
  - Direct-product and finite-indexed-product laws (Theorem 2.8), abelian identification $\mathcal{X}_i = \Phi_i = \mho_i$ (Proposition 2.9), and cyclic complementation criteria (Proposition 2.10).
  - Lower central containment $\gamma_{p^{i-1}+1}(G) \le \mathcal{X}_i(G)$ and optimality on iterated cyclic wreath products (Proposition 2.11), plus the $2$-group bound $[G, \Phi(G)] \le \mathcal{X}_2(G)$ (Corollary 2.12) and odd-prime counterexample on $C_p \wr C_p$.
- **`Papers/arxiv_2212_02217/PureSubgroups.lean`**:
  - Definition 3.1 (`IsPure`), lattice/tower/isomorphism API, power-image identity $(\dagger)$, and agemo characterization $(\ddag)$ for finite abelian $p$-groups.
  - Prüfer's complementation theorem (Theorem 3.2) and concrete sharpness witnesses on $C_4 \times C_2$, $C_4$, and $C_8 \times C_2$.
- **`Papers/arxiv_2212_02217/FrattiniComplements.lean`**:
  - Four-way pure-complementation equivalences linking complementation, purity, $(\dagger)$, and $(\ddag)$.
  - Odd-prime non-abelian exponent-$p$ Heisenberg counterexample to literal $\mho_i$-intersection complementation (Remark 3.5).
  - Direct-product formulas for $\mho$ and $\Omega_1$, intersection closure, verification of `IsGoodBackingSeries` for Examples (1)–(3) of Definition 3.7, and the prime-order cyclic witness $\Omega_1(C_p) \not\le \mathcal{W}_1(C_p)$.
  - Proposition 3.11 and its finite nilpotent generalization: normal subgroups avoiding the Frattini subgroup admit normal direct-factor complements.
- **`Papers/arxiv_2212_02217/GoodSeriesComplements.lean`**:
  - Corollary 3.3 characterizing complemented subgroups of finite abelian $p$-groups via the $\mathcal{X}$-series.
  - Structural API for `goodSeries` and full proofs of Theorem 3.8 and its bounded-exponent refinement under `IsGoodBackingSeries`.
  - Formal counterexample separating `IsLiteralGoodBackingSeries` from `IsGoodBackingSeries` via `cutoffOneBackingSeries` on $C_8 \times C_2$.
- **`Papers/arxiv_2212_02217/AbelianComplements.lean`**:
  - Theorem 1.2 and its bounded-exponent refinement.
  - Remark 3.4(1): hereditary normal-cyclic complement generalization `HasHereditaryNormalCyclicComplement` and dihedral witnesses $D_{2^n}$ ($n \ge 3$).
  - Remark 3.4(2): order-64 counterexample $\mathcal{H} = C_4 \times (C_4 \rtimes C_4)$ with a maximal subgroup $M$ satisfying $M \cap \mathcal{X}_i(\mathcal{H}) = \mathcal{X}_i(M)$ for all $i \ge 0$ that is not complemented.
  - Corollary 3.6, Proposition 3.9 (local and `subgroupOf` complements of $A \cap \mathcal{X}_i(G)$ in $\mathcal{X}_i(G)$ without normality), and Corollary 3.10.
  - Elementary abelian characterization $A \cap \mathcal{X}_i(G) = \mathcal{X}_i(A) \iff A \cap \Phi(G) = 1$ and the $D_8$ witnesses (`dihedralFourMaxElemA`, `dihedralFourMaxElemB`).
- **Supporting library module**:
  - `PaperLib/GroupTheory/PermutationWreathProduct/Kaloujnine.lean`: Kaloujnine's 1946 lower central series and nilpotency class theorem for iterated cyclic wreath products and Sylow $p$-subgroups of symmetric groups.
