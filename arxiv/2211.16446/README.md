# A Note on Large Cycles in Graphs Around Conjectures of Bondy and Jung (`arXiv:2211.16446v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below refer to the compiled source `Bondy-Jung_ArXiv.tex` of `arXiv:2211.16446v1`.

### 1. Conjectures 7–10 (Section 3, lines 207–221): Omitted $1 \le \lambda \le \delta$ Hypothesis and Non-Duality of Degree-Sum Indices $\sigma_{\lambda + 1}, \sigma_\lambda$

#### Statement discrepancies in `arXiv:2211.16446v1`

Section 3 formulates Conjectures 7–10 by replacing $\delta \ge \frac{n + 2}{\lambda + 1} + \lambda - 2$ and $\lambda(\delta - \lambda + 2)$ in Theorems 7 and 8 with $\sigma_{\lambda + 1} \ge n + \lambda(\lambda - 1)$ and $\sigma_\lambda - \lambda(\lambda - 2)$, while dropping the $1 \le \lambda \le \delta$ hypothesis that appears in Theorems 1–8 and Conjectures 1–6:

1. **Boundary omission ($\lambda > \delta$)**:
   - In Conjectures 7 and 9, for $G = K_2$ ($n = 2$, $\delta = 1$, $\kappa = 1$) and $\lambda = 2 > \delta$, we have $\kappa \ge \min\{2, 1 - 2 + 1\} = 0$ and $\sigma_3 = +\infty \ge 2 + 2 \cdot 1$, whereas $\overline{c} = \overline{p} = 0 > \min\{1, -1\} = -1$ (over $\mathbb{Z}$).
   - In Conjectures 8 and 10, for $G = K_3$ ($n = 3$, $\delta = 2$, $\kappa = 2$) and $\lambda = 3 > \delta$, we have $\kappa \ge \min\{3, 2 - 3 + 2\} = 1$ and $\overline{c} = \overline{p} = 0 \ge \min\{2, 0\} = 0$, whereas $\alpha(K_3) = 1 < 3$ gives $\sigma_3 = +\infty$, so $c = 3$ fails $c \ge \sigma_3 - 3(3 - 2) = +\infty$.
2. **Failure even with $1 \le \lambda \le \delta$ and finite $\sigma_{\lambda + 1}$ / $\sigma_\lambda$**:
   Unlike the minimum-degree bound $\delta \ge \frac{n + 2}{\lambda + 1} + \lambda - 2$ and reverse bound $\lambda(\delta - \lambda + 2)$ — which are symmetric under the Section 4 duality $\lambda \leftrightarrow \delta - \lambda + 1$ (resp. $\delta - \lambda + 2$) — the degree-sum conditions $\sigma_{\lambda + 1} \ge n + \lambda(\lambda - 1)$ and $\sigma_\lambda - \lambda(\lambda - 2)$ are **not** invariant under $\lambda \leftrightarrow \mu$. Consequently, Conjectures 7–10 are false even when $1 \le \lambda \le \delta$ and the independent-set degree sum $\sigma$ is finite:
   - **Conjectures 7 and 9 (`splitCutGraph11` on `Fin 11` at $\lambda = 3$)**: Let $G$ consist of a single cut-vertex $0$ completely joined to a $7$-vertex split graph $B_1 = \{1, 2, 3\} \cup \{4, 5, 6, 7\}$ ($\{1, 2, 3\}$ independent, $\{4, 5, 6, 7\}$ a $K_4$ completely joined to $\{1, 2, 3\}$) and a triangle $B_2 = \{8, 9, 10\} \cong K_3$. Here $n = 11$, $\delta = 3$ (attained on $\{8, 9, 10\}$), $\kappa = 1 = \min\{3, 3 - 3 + 1\}$, $1 \le \lambda = 3 \le \delta = 3$, and the unique minimum $4$-independent degree sum comes from $\{1, 2, 3\} \cup \{v\}$ ($v \in B_2$), giving finite $\sigma_4 = 3 \cdot 5 + 3 = 18 \ge 11 + 3(3 - 1) = 17$. Every longest cycle lies in $\{0\} \cup B_1$ of order $8$, leaving $B_2 \cong K_3$ in $G - C$, so $\overline{p} \ge \overline{c} \ge 3 > 2 = \lambda - 1 > 0 = \min\{\lambda - 1, \delta - \lambda\}$.
   - **Conjectures 8 and 10 (`fourCliquesOverK2` on `Fin 17` at $\lambda = 4$)**: Let $G$ be the join of $K_2 = \{0, 1\}$ with three disjoint copies of $K_4$ and one copy of $K_3$ ($n = 17$). Here $\delta = 4$ (attained on the $K_3$), $\kappa = 2 = \min\{4, 4 - 4 + 2\}$, $1 \le \lambda = 4 \le \delta = 4$, and $\alpha(G) = 4$ with unique degree sum $\sigma_4 = 5 + 5 + 5 + 4 = 19 < \infty$. Every cycle visits at most two blocks besides $K_2$, so every longest cycle $C$ has order $c = 10$ and misses a $K_4$ block in $G - C$, giving $\overline{p} \ge \overline{c} \ge 4 \ge 3 = \lambda - 1 \ge 1 = \min\{\lambda - 1, \delta - \lambda + 1\}$, while $c = 10 < 11 = 19 - 4(4 - 2) = \sigma_4 - \lambda(\lambda - 2)$.

#### Formalized counterexamples and adjusted formulation

In [Papers/arxiv_2211_16446/Conjectures.lean](Papers/arxiv_2211_16446/Conjectures.lean):
- `VerbatimConjecture7`–`VerbatimConjecture10` formalize the verbatim Section 3 statements and are refuted under standard Lean axioms (`not_verbatimConjecture7`–`not_verbatimConjecture10`), alongside explicit witness theorems `refutation_conjecture7_even_guarded`, `refutation_conjecture9_even_guarded`, `refutation_conjecture8_even_guarded`, `refutation_conjecture10_even_guarded`, `boundary_refutation_lambda_gt_delta_7_and_9`, and `boundary_refutation_lambda_gt_delta_8_and_10`.
- `RepairedConjecture7`–`RepairedConjecture10` restore $1 \le \lambda \le \delta$ and replace $\lambda$ in the degree-sum term by the effective connectivity $\mu = \min\{\lambda, \delta - \lambda + 1\}$ (Conjectures 7 and 9: $\sigma_{\mu + 1} \ge n + \mu(\mu - 1)$) or $\mu = \min\{\lambda, \delta - \lambda + 2\}$ (Conjectures 8 and 10: $c \ge \sigma_\mu - \mu(\mu - 2)$). These dual-index formulations recover Theorems 7 and 8 when specialized to $\delta$ and are proved unconditionally implied by Conjectures 5, 6, 1, and 2 (`repairedConjecture7_of_conjecture5`, `repairedConjecture8_of_conjecture6`, `repairedConjecture9_of_conjecture1`, `repairedConjecture10_of_conjecture2`, `repairedConjecture9_10_imply_7_8`).

## Source & Attribution

- **Title**: *A Note on Large Cycles in Graphs Around Conjectures of Bondy and Jung*
- **Author(s)**: Zhora Nikoghosyan
- **Copyright**: Copyright © 2022 Zhora Nikoghosyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16446 (`arXiv:2211.16446v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every** definition, conjecture, theorem, special case, and proof in Zhora Nikoghosyan's *A Note on Large Cycles in Graphs Around Conjectures of Bondy and Jung* (`arXiv:2211.16446v1`, compiled source `Bondy-Jung_ArXiv.tex`).

- **Open and refuted conjectures**: Because Conjectures 1–6 and the amended versions of Conjectures 7–10 remain open in graph theory, they are stated as explicit `Prop` predicates in `Papers.arxiv_2211_16446.Conjectures`, with implications from Conjectures 5, 6, 1, 2 to repaired Conjectures 7–10 proved unconditionally. The verbatim Section 3 Conjectures 7–10 are formally **disproved** (`not_verbatimConjecture7`–`not_verbatimConjecture10`), with amended statements documented in `## Formalization Notes`. In `Papers.arxiv_2211_16446.DualityAndBounds`, Section 4 derives Theorems 3–8 from Theorems 1–2 (`PaperLib.Combinatorics.ExtremalGraphTheory.CycleDomination`, Nikoghosyan 2009) via arithmetic duality, alongside strict $\kappa < \lambda$ witness constructions.
- **Scope note on partial Section 1 literature citations**: Named Section 1 special cases `(b)` Nash-Williams 1971, `(c)` Fan 1987, `(e)` Dirac 1952 ($\lambda = 2$), `(f)` Voss–Zuluaga 1977, `(g)` Jung 1990, `(i)` Bondy 1980, `(j)` Zou 1987, `(l)` Bondy/Bermond/Linial 1971–1976, `(m)` Fraisse–Jung 1989, and `(n)` Chiba–Tsugaki–Yamashita 2014 are cited in the introduction solely as historical partial progress toward open Conjectures 1–4 and are not standalone claims of `arXiv:2211.16446v1`; the $\lambda = 1$ cases `(a)`, `(d)`, `(h)`, `(k)` (Dirac 1952 and Ore 1960) are explicitly proved.

## Axioms

All declarations across `Papers.arxiv_2211_16446` depend solely on standard Lean foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) plus a single registered `PaperLib` `@[megatheorem]`:

- `PaperLib.SimpleGraph.ExtCycle.IsLongest.mul_le_order_of_isVertexConnected` (Nikoghosyan 2009, Theorem 2; in `PaperLib.Combinatorics.ExtremalGraphTheory.CycleDomination`).

Nikoghosyan (2009) Theorem 1 (`PaperLib.SimpleGraph.ExtCycle.IsLongest.extCircumference_delete_le_of_isVertexConnected`) is derived in `PaperLib` as a `@[megatheorem_corollary]` of Theorem 2. All results in `Papers.arxiv_2211_16446.Conjectures` (including the base cases, verbatim refutations, and repaired dual-index implications) and the strict $\kappa < \lambda$ witnesses in `Papers.arxiv_2211_16446.DualityAndBounds` use standard Lean axioms only.

## Module Map

- [Papers/arxiv_2211_16446/DualityAndBounds.lean](Papers/arxiv_2211_16446/DualityAndBounds.lean): Section 4 floor/minimum equivalences (`min_add_one_*`, `min_add_two_*`, `degree_bound_equation2_iff_equation3`), Equations (1)–(9), Nikoghosyan (2009) Theorems 1–2 (`theorem1_nikoghosyan`, `theorem2_nikoghosyan`), full proofs of Theorems 7, 5, 8, and 6 (`theorem7_cbar_kappa_improvement`, `theorem5_kappa_improvement`, `theorem8_reverse_cbar_kappa_improvement`, `theorem6_reverse_kappa_improvement` and `vertexConnectivity` / `IsCDCycle` variants), deductions of Theorems 3–4 (`theorem3_cbar_improvement`, `theorem4_reverse_cbar_improvement`), and joint non-vacuity witnesses (`strictImprovementWitnessThm5And7`, `strictImprovementWitnessThm6And8`) strictly in the $\kappa < \lambda$ regime.
- [Papers/arxiv_2211_16446/Conjectures.lean](Papers/arxiv_2211_16446/Conjectures.lean): Conjectures 1–6 (`Conjecture1`–`Conjecture6`, implication hierarchy, and $\lambda = 1$ proofs `(a)`, `(d)`, `(h)`, `(k)`), verbatim Section 3 Conjectures 7–10 (`VerbatimConjecture7`–`VerbatimConjecture10`), boundary and `1 ≤ λ ≤ δ` non-duality counterexamples (`splitCutGraph11`, `fourCliquesOverK2`, `not_verbatimConjecture7`–`not_verbatimConjecture10`, `boundary_refutation_lambda_gt_delta_*`), and repaired dual-index Conjectures 7–10 (`RepairedConjecture7`–`RepairedConjecture10`) proved implied by Conjectures 5, 6, 1, and 2.

## Reusable `PaperLib` Modules

- `PaperLib.Combinatorics.ExtremalGraphTheory.ExtendedCycle`: extended cycles (`ExtCycle` of order $1$, $2$, or $\ge 3$), longest path order, extended circumference, independent-set degree sums $\sigma_k$ (`indepDegreeSum`), $D_\lambda$ / $\mathrm{PD}_\lambda$ / $\mathrm{CD}_\lambda$-cycle predicates, and Dirac's theorem under standard Lean axioms.
- `PaperLib.Combinatorics.ExtremalGraphTheory.BondyJungConjectures`: canonical open-conjecture definitions for Bondy (1980), Jung (2001), and Nikoghosyan, isomorphism invariance on $G - C$, the implication hierarchy, and $\lambda = 1$ Dirac/Ore base cases under standard Lean axioms.
- `PaperLib.Combinatorics.ExtremalGraphTheory.CycleDomination`: connectivity/minimum-degree inequalities (`IsVertexConnected.le_minDegree`, `minDegree_duality_iff`), $\lambda = 1$ base cases and sharpness witnesses under standard Lean axioms, the registered published `megatheorem` for Nikoghosyan (2009) Theorem 2 (`ExtCycle.IsLongest.mul_le_order_of_isVertexConnected`), and its derived `@[megatheorem_corollary]` for Theorem 1 (`ExtCycle.IsLongest.extCircumference_delete_le_of_isVertexConnected`).
