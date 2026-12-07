# Larger Greedy Sums for Reverse Partially Greedy Bases (`arXiv:2208.13291v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Hùng Việt Chu, *Larger greedy sums for reverse partially greedy bases* (`arXiv:2208.13291v3`), verified with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Larger Greedy Sums for Reverse Partially Greedy Bases*
- **Author(s)**: Hung Viet Chu
- **Copyright**: Copyright © 2022 Hung Viet Chu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.13291v3 (`arXiv:2208.13291v3`); arXiv math.FA (2022; v3 updated 2023-08-30)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled definitions, propositions, theorems, corollaries, and claims of `arXiv:2208.13291v3` are formalized on semi-normalized biorthogonal bases (`GreedyBasis.BiorthogonalBasis`) in Banach spaces over `𝕜 ∈ {ℝ, ℂ}` (without assuming totality of the coordinate functionals):

1. **Interval characterizations of RPG and PG bases (Sections 1–2)**:
   - Reverse and forward interval approximation errors $\widecheck{\sigma}^A_m(x)$ and $\widehat{\sigma}^A_m(x)$ over contiguous intervals $I \subset \mathbb{N}$ satisfying $A \le \max I$ or $\min I \le A$.
   - **Theorem 1.1**: equivalence between reverse partial greediness and $\|x - P_\Lambda(x)\| \le C \widecheck{\sigma}^\Lambda_m(x)$ for $\Lambda \in G(x, m)$.
   - **Theorem 1.2**: equivalence between partial greediness and $\|x - P_\Lambda(x)\| \le C \widehat{\sigma}^\Lambda_m(x)$ for $\Lambda \in G(x, m)$.
2. **Enlarged reverse partially greedy bases of type II (Section 3)**:
   - Definitions of $\lambda$-RPG2 (Definition 1.3), surrounding (Definition 3.1), $\lambda$-RPSLC (Definition 3.2), and $\lambda$-reverse conservative of type 2 (Definition 3.7) for $\lambda \ge 1$.
   - **Proposition 3.4**: reformulation of $C$-$(\lambda, \mathrm{RPSLC})$ via $\|x\| \le C \|x - P_A(x) + 1_{\varepsilon B}\|$.
   - **Theorem 3.6**: quantitative constant bounds between $(\lambda, \mathrm{RPGII})$ and $(\lambda, \mathrm{RPSLC})$ for $\lambda = 1$ and general $\lambda \ge 1$, together with their optimal-constant corollaries.
   - **Theorem 3.5**, **Proposition 3.8**, and **Theorem 3.9**: three-way equivalence among $(\lambda, \mathrm{RPGII})$, quasi-greedy $+ (\lambda, \mathrm{RPSLC})$, and quasi-greedy $+ (\lambda, \text{reverse conservative of type II})$.
   - **Theorem 3.10**, **Theorem 3.11**, **Corollary 3.12**, and **Corollary 1.5**: isometric constant-$1$ characterizations via one-coordinate addition and swap inequalities (including a self-contained proof of Theorem 3.4 of Dilworth–Khurana [DK, 2019]).
3. **Separation between $(\lambda, \mathrm{RPGII})$ ($\lambda > 1$) and RPG bases (Section 4)**:
   - Construction and completeness of the Lorentz-type sequence Banach space `SeparationSpace 𝕜` partitioned by $D = \{2^n : n \in \mathbb{N}\}$ with weights $u_k = 1/\sqrt{k+1}$ on $D$ and $v_k = 1/(k+1)$ off $D$, together with its $1$-unconditional normalized canonical basis.
   - **Claim 4.1**: the canonical basis is not reverse conservative and hence not reverse partially greedy.
   - **Claim 4.2** (with nested **Claim 4.3**): for every $\lambda > 1$, the canonical basis is $(\lambda, \text{reverse conservative of type II})$ and hence $(\lambda, \mathrm{RPGII})$.
   - **Theorem 1.4**: every RPG basis is $(\lambda, \mathrm{RPGII})$ for $\lambda > 1$, while `SeparationSpace 𝕜` ($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$) provides an explicit $1$-unconditional normalized basis that is $(\lambda, \mathrm{RPGII})$ but not RPG.

## Module Architecture

- [`Papers/arxiv_2208_13291.lean`](Papers/arxiv_2208_13291/): root export module importing all paper submodules.
- [`Papers/arxiv_2208_13291/Defs.lean`](Papers/arxiv_2208_13291/Defs.lean): interval predicates, interval errors $\widecheck{\sigma}^A_m$ and $\widehat{\sigma}^A_m$, $(\lambda, \mathrm{RPGII})$, surrounding, $(\lambda, \mathrm{RPSLC})$, $(\lambda, \text{reverse conservative of type II})$, and isometric constant-$1$ conditions.
- [`Papers/arxiv_2208_13291/IntervalCharacterizations.lean`](Papers/arxiv_2208_13291/IntervalCharacterizations.lean): Theorems 1.1 and 1.2.
- [`Papers/arxiv_2208_13291/EnlargedRPG.lean`](Papers/arxiv_2208_13291/EnlargedRPG.lean): Proposition 3.4, Theorem 3.5, Theorem 3.6, Proposition 3.8, and Theorem 3.9.
- [`Papers/arxiv_2208_13291/OneRPGII.lean`](Papers/arxiv_2208_13291/OneRPGII.lean): Theorems 3.10 and 3.11, Dilworth–Khurana [DK, Theorem 3.4], and Corollaries 1.5 and 3.12.
- [`Papers/arxiv_2208_13291/LorentzNorm.lean`](Papers/arxiv_2208_13291/LorentzNorm.lean): dyadic/harmonic weights, Lorentz extended norms, indicator norm formulas, and tail convergence.
- [`Papers/arxiv_2208_13291/SeparationSpace.lean`](Papers/arxiv_2208_13291/SeparationSpace.lean): Banach sequence space `SeparationSpace 𝕜` (`CompleteSpace`), normalized `1`-unconditional basis, and exact indicator norm formulas.
- [`Papers/arxiv_2208_13291/SeparationTheorems.lean`](Papers/arxiv_2208_13291/SeparationTheorems.lean): Section 4 Claims 4.1–4.3 and Theorem 1.4.

Shared background infrastructure in `PaperLib/Analysis/GreedyBasis/`:
- [`PaperLib/Analysis/GreedyBasis/Biorthogonal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/GreedyBasis/Biorthogonal.lean): semi-normalized biorthogonal bases without totality, UL inequalities, level truncation, and enlarged quasi-greediness.
- [`PaperLib/Analysis/GreedyBasis/ReverseGreedy.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/GreedyBasis/ReverseGreedy.lean): conservative, reverse conservative, partially greedy, and reverse partially greedy bases and the Dilworth–Khurana characterizations.
