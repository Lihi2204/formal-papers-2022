# Shearing Maps and a Runge Map of the Unit Ball Not Embedding into a Loewner Chain with Range $\mathbb{C}^n$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Filippo Bracci and Pavel Gumenyuk**, *"Shearing maps and a Runge map of the unit ball which does not embed into a Loewner chain with range $\mathbb{C}^n$"* (`arXiv:2202.00483v1`).

## Source & Attribution

- **Title**: *Shearing maps and a Runge map of the unit ball which does not embed into a Loewner chain with range $\mathbb C^n$*
- **Author(s)**: Filippo Bracci, Pavel Gumenyuk
- **Copyright**: Copyright © 2022 Filippo Bracci, Pavel Gumenyuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.00483 (`arXiv:2202.00483v1`); arXiv math.CV (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, theorem, corollary, proof argument, higher-dimensional generalization, and open-question equivalence in `arXiv:2202.00483v1` is formalized inside `namespace Papers.arxiv_2202_00483` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero open-conjecture hypotheses.

Note on compiled numbering in `main.tex`: because `\newtheorem{question}[theorem]{Question}` shares the `[section]` theorem counter, the compiled items in Section 1 are numbered Question 1.1, Definition 1.2, Theorem 1.3, Question 1.4, Theorem 1.5, Proposition 1.6, and Question 1.7.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2202_00483/Osgood.lean` | Osgood's biholomorphism theorem on `EuclideanSpace ℂ (Fin n)`, global holomorphic automorphism characterization, quantitative local covering, Hurwitz univalence persistence, vector-valued Montel theorem, and multivariate polynomial approximation on closed Euclidean balls. |
| `Papers/arxiv_2202_00483/Defs.lean` | Euclidean unit ball `unitBall n`, space $H(\mathbb{B}^n)$ (`HolomorphicBallMap n`) with the compact-open topology, `IsNormalFamily`, `IsNormalized`, `classS`, `classU0`, `classA0`, `entireCompSet`, `IsLoewnerChain` (Definition 1.2), `IsNormalLoewnerChain`, `loewnerRange`, `EmbedsIntoLoewnerChain`, `classS0`, `classS1`, `IsRungeDomain`, `classSR`, `classSStar`, `IsHolomorphicAutomorphism`, `IsStarshapelikeDomain` (Definition 2.5), `IsStarshapelikeMap`, and Section 1 structural identities ($A_0(\mathbb{C}^n) \circ S(\mathbb{B}^n) = S(\mathbb{B}^n)$, $A_0(\mathbb{C}) = U_0(\mathbb{C}) = \{\mathrm{Id}\}$, non-compactness of $S(\mathbb{B}^n)$ for $n \ge 2$, $S^*(\mathbb{B}^n) \subseteq S^0(\mathbb{B}^n)$). |
| `Papers/arxiv_2202_00483/LoewnerChain.lean` | Group structure of $A_0(\mathbb{C}^n)$, transition mappings $v_{s, t} = f_t^{-1} \circ f_s$, one-step Schwarz–Pick bounds, Pfaltzgraff distortion, uniform step continuity, growth theorem on $S^0(\mathbb{B}^n)$, Kobayashi–Schwarz–Pick operator-norm inequality, and Proposition 1.6 (: $\|df(z)\| \le (1 + \sqrt{r})^2 / (1 - r)^3$ on $\|z\| \le r$ for $f \in S^0(\mathbb{B}^n)$). |
| `Papers/arxiv_2202_00483/LoewnerRange.lean` | Exhaustion of $\mathbb{C}^n$ by normal Loewner chains, Graham–Kohr–Pfaltzgraff decomposition and Theorem 1.3 (: $S^1(\mathbb{B}^n) = U_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n)$), characterization of Loewner chains with range $\mathbb{C}^n$ as $A_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n)$, Question 1.7 equivalence, and Runge-image theorems ($S^0(\mathbb{B}^n) \subseteq S_R(\mathbb{B}^n)$ and $A_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n) \subseteq S_R(\mathbb{B}^n)$). |
| `Papers/arxiv_2202_00483/ShearingMaps.lean` | Shearing maps $(z_1, z_2) \mapsto (z_1 + g(z_2), z_2)$ on $\mathbb{B}^2$, Proposition 2.1 (: $f \in S_R(\mathbb{B}^2)$), Proposition 2.2 (: Loewner embedding with range $\mathbb{C}^2$ under $\sum_{k \ge 2} k|a_k| < \infty$), Proposition 2.3 (: starlikeness under $\sum_{k \ge 2} (k - 1)|a_k| \le \frac{3\sqrt{3}}{2}$ and sharpness), Proposition 2.4 & Equation (2.1) (, : radial starlikeness inequality and boundedness of $g$), and Proposition 2.6 (: starshapelike property). |
| `Papers/arxiv_2202_00483/CounterexampleMap.lean` | Counterexample shearing profile $g(\zeta) = \zeta^2 \exp(i / (1 - \zeta)^3)$, Equation (3.3), differential decomposition and operator-norm lower bounds along $(0, r)$, $f \in S_R(\mathbb{B}^2) \setminus (A_0(\mathbb{C}^2) \circ S^0(\mathbb{B}^2))$, and higher-dimensional shearing extensions for $n \ge 2$. |
| `Papers/arxiv_2202_00483/MainTheorem.lean` | Theorem 1.5, higher-dimensional strict inclusion $A_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n) \subsetneq S_R(\mathbb{B}^n)$ for all $n \ge 2$ (negatively resolving Question 1.4), one-dimensional rigidity contrasts, and non-degenerate witness separations. |
| `Papers/arxiv_2202_00483.lean` | Top-level umbrella module exporting the formalization. |
