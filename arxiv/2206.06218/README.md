# Formalization of `arXiv:2206.06218`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of Hongliang Lu and Xuechun Zhang, *"A proof of Frankl-Kupavskii's conjecture on edge-union condition"* (`arXiv:2206.06218v2`, `main.tex`).

## Source & Attribution

- **Title**: *A proof of Frankl–Kupavskii's conjecture on edge‐union condition*
- **Author(s)**: Hongliang Lu, Xuechun Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2206.06218 (`arXiv:2206.06218v2`); DOI: https://doi.org/10.1002/jgt.23073; Journal of Graph Theory
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

A $3$-uniform hypergraph ($3$-graph) $\mathcal{F}$ on $[n]$ satisfies the union condition $U(s, 2s + 1)$ (`Finset.HasUnionProperty s (2 * s + 1) ℱ`) if every $s$ edges $e_1, \dots, e_s \in \mathcal{F}$ satisfy $|e_1 \cup \dots \cup e_s| \le 2s + 1$. Frankl and Kupavskii (2021) conjectured that for all $s \ge 2$ and $n$, any $3$-graph $\mathcal{F}$ on $[n]$ satisfying $U(s, 2s + 1)$ satisfies
$$
|\mathcal{F}| \le \max\left\{\binom{n-1}{2},\; \binom{s+1}{2}(n - s - 1) + \binom{s+1}{3},\; \binom{2s+1}{3}\right\},
$$
attained respectively by $\mathcal{F}_1 = \mathcal{A}(1, 1, n, 3)$, $\mathcal{F}_2 = \mathcal{A}(s+1, 2, n, 3)$, and $\mathcal{F}_3 = \mathcal{A}(2s+1, 3, n, 3)$.

This formalization covers all definitions, technical lemmas, case analyses, and main theorems of `main.tex` (`arXiv:2206.06218v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Main Theorem (`Papers.arxiv_2206_06218.theorem_frankl_kupavskii_union`)**: confirms Theorem 1.2 for all $s \ge 2$ and $n \ge 2s + 2$.
- **Full Conjecture Confirmation (`Papers.arxiv_2206_06218.franklKupavskiiUnionConjectureAt_of_two_le`)**: confirms Conjecture 1.1 for all $n \in \mathbb{N}$ and $s \ge 2$ (including $n \le 2s + 1$, where $\mathcal{F} \subseteq \mathcal{F}_3$).
- **Three-Regime Sharpness (`Papers.arxiv_2206_06218.exists_sharp_extremal_regimes`)**: verifies $U(3, 7)$ membership and exact equality with `extremalBound n 3` for $\mathcal{F}_3$ at $n = 8$, $\mathcal{F}_2$ at $n = 11$, and $\mathcal{F}_1$ at $n = 20$.

## Module Structure

- **`Papers/arxiv_2206_06218.lean`**: top-level export module importing all paper modules.
- **`Papers/arxiv_2206_06218/Defs.lean`** (Sections 1–3, –, , , , , , ): hitting families $\mathcal{A}(p, r, n, k)$, the extremal $3$-graphs $\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3$, exact binomial and rational polynomial cardinalities, $U(s, 2s+1)$ sharpness, vertex links $N_{\mathcal{F}}(v)$, Section 2 shifted graph structure and matching recalls (`lemma_shifted_subgraph`, `lemma_shifted_matching`) and left-compression reduction (`exists_isLeftCompressed_hasUnionProperty_fin`), Erdős–Ko–Rado and $s = 2$ base reductions, and the `Fin 6` three-pair transversal bound.
- **`Papers/arxiv_2206_06218/LargeAndSmallShadow.lean`** (Section 3,  & ): Lemma 3.2 (`lemma_large_shadow`, $\nu(\partial \mathcal{F}) \ge s + 2$) and Lemma 3.3 (`lemma_small_shadow`, $\nu(\partial \mathcal{F}) \le s$).
- **`Papers/arxiv_2206_06218/CriticalShadowCases.lean`** (Section 3, , Cases 1 & 2): shared transversal/pair counting helpers and Cases 1 ($3 \le r \le s + 1$) and 2 ($r = 0$) of Lemma 3.5.
- **`Papers/arxiv_2206_06218/CriticalShadow.lean`** (Section 3, , Cases 3 & 4): Cases 3 ($r = 1$) and 4 ($r = 2$) and the complete critical-shadow bound Lemma 3.5 (`lemma_critical_shadow`, $\nu(\partial \mathcal{F}) = s + 1$).
- **`Papers/arxiv_2206_06218/Main.lean`** (Sections 1 & 3,  & ): proof of Theorem 1.2 (`theorem_frankl_kupavskii_union`), full confirmation of Conjecture 1.1 (`franklKupavskiiUnionConjectureAt_of_two_le`), and three-regime sharpness witnesses (`exists_sharp_extremal_regimes`).

Supporting general set-family, shifted-graph matching, and Erdős–Ko–Rado theory is imported from `PaperLib/Combinatorics/SetFamily/UnionCondition.lean`, `PaperLib/Combinatorics/SetFamily/ShiftedGraphMatching.lean`, and `PaperLib/Combinatorics/FormalizedPaper/ErdosKoRado.lean`.

## Formalization Notes

None.
