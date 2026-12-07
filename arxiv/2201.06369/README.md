# Path-Connectedness of the Hyperspace of Compact Subsets of $\mathbb{R}^n$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Every theorem, lemma, proposition, and example statement in Bryant Rosado Silva and Rodney Josué Biezuner, *Path-Connectedness of the Hyperspace of Compact Subsets of $\mathbb{R}^n$* (`arXiv:2201.06369v1`, `main.tex`), holds as stated and is proved in Lean 4 under standard Lean axioms. Two intermediate arguments in the proofs of Lemmas 2.3.2 and 2.3.4 contain minor mathematical discrepancies that require adjusted arguments in formalization:

### 1. Index-set partition in the proof of Lemma 2.3.2 (`main.tex` lines 629–659)

- **Source passage**: Given nested axis-aligned rectangles $A = \prod_{i=1}^n [a^i, b^i] \subsetneq \prod_{i=1}^n [c^i, d^i] = C$, the proof selects $y \in C \setminus A$ and defines index sets $J_1, J_2 \subseteq \{1, \dots, n\}$ by $c^j < y^j \le a^j$ for $j \in J_1$ and $b^k < y^k \le d^k$ for $k \in J_2$ (line 629 also writes $d(c, A) = 0$ in place of $d(y, A) = 0$ when $y \in C \cap A$). Line 656 then asserts that to maximize $d(y, A)$ over $y \in C \setminus A$, one may choose $y$ so that $\{1, \dots, n\} = J_1 \cup J_2$.
- **Note**: Whenever $c^i = a^i$ and $b^i = d^i$ in at least one coordinate $i$ (so that $A$ and $C$ have identical extent along coordinate $i$), every $y \in C$ satisfies $a^i = c^i \le y^i \le d^i = b^i$, so neither $c^i < y^i \le a^i$ nor $b^i < y^i \le d^i$ can hold (even if the first inequality is read as $c^j \le y^j < a^j$). Hence no $y \in C \setminus A$ can satisfy $\{1, \dots, n\} = J_1 \cup J_2$.
- **Lean witness**: `Papers.arxiv_2201_06369.dlem_proof_partition_counterexample` in `Papers/arxiv_2201_06369/Rectangles.lean` constructs $A = [0, 1]^2 \subsetneq [0, 2] \times [0, 1] = C$ in $\mathbb{R}^2$ and proves that no $y \in C \setminus A$ satisfies either inequality in the second coordinate.
- **Resolution**: Lemma 2.3.2 itself (`Papers.arxiv_2201_06369.exists_isRectVertex_hausdorffMetric_eq`, derived from `exists_isRectVertex_hausdorffMetric_eq_coord`) holds unconditionally without strictness by choosing, in each coordinate $i$, the endpoint $y^i \in \{c^i, d^i\}$ realizing $\max(a^i - c^i, d^i - b^i)$ and the corresponding vertex coordinate $x^i \in \{a^i, b^i\}$.

### 2. Disjoint rectangles and inner box $w_n$ in Step 1 of Lemma 2.3.4 (`main.tex` lines 800 and 840–885)

- **Source passage**: In Step 1 of the proof that $f_{A, m, M}(t) = \bigcup_{a \in A} f_{a, m, M}(t)$ is closed for each $t \in [0, 1]$, given $x \notin f_a(t)$ and an open ball $B(x, \delta) \subseteq \mathbb{R}^n \setminus f_a(t)$, the proof chooses $N \in \mathbb{N}$ such that $d(a_n, a) < \varepsilon = \delta / (2(1 - t))$ for $n \ge N$, defines $q_n^i = \max\{(m^i - a_n^i)t + a_n^i, (m^i - a^i)t + a^i\}$ and $r_n^i = \min\{(M^i - a_n^i)t + a_n^i, (M^i - a^i)t + a^i\}$, and forms the rectangle $w_n = \prod_{i=1}^n [q_n^i, r_n^i]$, claiming $w_n \subset f_a(t) \cap f_{a_n}(t)$ and $h(f_a(t), f_{a_n}(t)) \le h(w_n, W_n)$. (Additionally, line 800 states that $f_A(0)$ is compact "since it is a rectangle", whereas $f_A(0) = A$ is compact by assumption on $A$.)
- **Note**: For fixed $t \in (0, 1)$ and $\delta > 0$, the threshold $\varepsilon = \delta / (2(1 - t))$ does not shrink with $t$ (in fact it grows as $t \to 1^-$ and remains positive for small $t$), so the condition $d(a_n, a) < \varepsilon$ does not prevent $f_a(t)$ and $f_{a_n}(t)$ from being disjoint. Whenever $f_a(t) \cap f_{a_n}(t) = \emptyset$, there is a coordinate $i$ with $q_n^i > r_n^i$, so the coordinate product $\prod_{i=1}^n [q_n^i, r_n^i]$ is empty; furthermore, even if $w_n$ is interpreted as the unordered rectangle spanned by $q_n$ and $r_n$, the inclusion $w_n \subseteq f_a(t) \cap f_{a_n}(t)$ fails and the inequality $h(f_a(t), f_{a_n}(t)) \le h(w_n, W_n)$ is reversed.
- **Lean witnesses**: `Papers.arxiv_2201_06369.ctr_proof_wn_empty_witness` and `Papers.arxiv_2201_06369.ctr_proof_wn_empty_ball_witness` in `Papers/arxiv_2201_06369/PathConnected.lean` construct explicit configurations in $\mathbb{R}^1$ ($m = 0$, $M = 1$, $t = 1/100$, $a = 1/10$) satisfying every hypothesis of Step 1 ($m \ne M$, $A \subseteq [m, M]$, $t \in (0, 1)$, $x \in \overline{f_A(t)} \setminus f_a(t)$, $B(x, \delta) \cap f_a(t) = \emptyset$, and $d(a_n, a) < \delta / (2(1 - t))$) in which $r_n^0 < q_n^0$, $f_a(t) \cap f_{a_n}(t) = \emptyset$, and $h(\mathrm{rect}(q_n, r_n), W_n) < h(f_a(t), f_{a_n}(t))$.
- **Resolution**: The bound $h(f_a(t), f_{a'}(t)) \le (1 - t) d(a, a')$ (`Papers.arxiv_2201_06369.hausdorffMetric_growPointFun_base_le`) holds unconditionally for all $a, a' \in \mathbb{R}^n$ and $t \in [0, 1]$ without requiring $f_a(t) \cap f_{a'}(t) \ne \emptyset$, because $f_{a'}(t) = f_a(t) + (1 - t)(a' - a)$ (`growPointFun_translate`). Moreover, $f_{A, m, M}(t)$ is the continuous image of the compact product $A \times \mathrm{rect}(m, M)$ under $(a, r) \mapsto (1 - t)a + t r$ (`growCompactSet_eq_image`), giving compactness (`isCompact_growCompactSet`) directly for all $t \in [0, 1]$.

*(Minor typographical note: in the proof of the main theorem on line 926 of `main.tex`, the third reparametrization map $\gamma_0 : [2, 3] \to [0, 1]$ is written $\gamma(t) = 3 - t$; this is formalized as $\gamma_0(t) = 3 - t$ in `Papers.arxiv_2201_06369.threePathConcat`.)*

## Source & Attribution

- **Title**: *Path-Connectedness of the Hyperspace of Compact Subsets of $\mathbb{R}^n$*
- **Author(s)**: Bryant Rosado Silva, Rodney Josué Biezuner
- **Copyright**: Copyright © 2022 Bryant Rosado Silva, Rodney Josué Biezuner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.06369v1 (`arXiv:2201.06369v1`); arXiv math.GN (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This directory contains a Lean 4 formalization of Bryant Rosado Silva and Rodney Josué Biezuner's elementary proof that the hyperspace $\mathcal{H}(\mathbb{R}^n)$ of nonempty compact subsets of $\mathbb{R}^n$, equipped with the Hausdorff metric, is path-connected for every $n \in \mathbb{N}$.

All definitions, examples, lemmas, propositions, and theorems in the paper are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without external megatheorems or unproven conjecture hypotheses. All declarations are isolated inside `namespace Papers.arxiv_2201_06369` and stated on canonical Mathlib carriers (`TopologicalSpace.NonemptyCompacts`, `EuclideanSpace ℝ (Fin n)`, `unitInterval`, `Path`, `PathConnectedSpace`).

## Module Structure

| File | Source Sections | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2201_06369.lean` | Umbrella re-export | Re-exports all four modules below |
| `Papers/arxiv_2201_06369/HausdorffMetric.lean` | Section 1 (Defs. 1.0.1–1.0.2, Ex. 1.0.4, Prop. 1.0.5, Ex. 1.0.6) | Point-to-set distance `pointSetDist`, directed Hausdorff distance `directedHausdorffDist`, Hausdorff metric `hausdorffMetric`, metric axioms, and exact planar distances for segments and rectangular curves |
| `Papers/arxiv_2201_06369/PathExamples.lean` | Section 2 intro & Section 2.1 (Def. 2.0.1, Ex. 2.1.1, Figs. 6–7) | Pathwise connectedness on `NonemptyCompacts X`, $\varepsilon$-$\delta$ Hausdorff continuity, affine singleton-to-rectangle path, and the three planar paths in Figure 7 |
| `Papers/arxiv_2201_06369/Rectangles.lean` | Section 2.2 & Lemmas 2.3.1–2.3.2 | Axis-aligned rectangles `rect`, vertex predicate `IsRectVertex`, translations `translate`, existence of translated bounding rectangles, Lipschitz translation path `translationPath`, and nested-rectangle Hausdorff distance realization (`exists_isRectVertex_hausdorffMetric_eq`) |
| `Papers/arxiv_2201_06369/PathConnected.lean` | Lemmas 2.3.3–2.3.4 & Main Theorem | Affine point-to-rectangle path `growPointPath`, compact union expansion path `growCompactPath`, three-piece path concatenation `threePathConcat`, and `PathConnectedSpace (NonemptyCompacts (EuclideanSpace ℝ (Fin n)))` |
