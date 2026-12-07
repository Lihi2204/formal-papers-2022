# Formalization of `arXiv:2203.14366`: *Weighted Tutte-Grothendieck polynomials of graphs*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Weighted Tutte-Grothendieck polynomials of graphs*
- **Author(s)**: Himadri Shekhar Chakraborty, Tsuyoshi Miezaki, Chong Zheng
- **Copyright**: Copyright © 2023 Himadri Shekhar Chakraborty, Tsuyoshi Miezaki, Chong Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.14366 (`arXiv:2203.14366v2`); DOI: https://doi.org/10.1007/s00373-023-02702-3; *Graphs and Combinatorics* (published 2023-08-22)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of the entire mathematical content of `arXiv:2203.14366` (Sections 1–7, including all definitions, propositions, theorems, corollaries, concrete graph and matroid examples, Problem 6.1, Conjecture 6.1, and both categorification constructions) in `namespace Papers.arxiv_2203_14366`, exported via `Papers/arxiv_2203_14366.lean`.

- **Canonical carriers**: Finite multigraphs are modeled on `Graph α β` (`Mathlib.Combinatorics.Graph.Basic`, `TauCeti.Combinatorics.Graph.*`, `PaperLib.Combinatorics.Graph.{Tree,CycleMatroid}`, `PaperLib.Combinatorics.SimpleGraph.DeletionChromaticSum`), matroids on `Matroid β` (`Mathlib.Combinatorics.Matroid.Basic`, `PaperLib.Combinatorics.Matroid.{Rank,TuttePolynomial,Representable}`), discrete homogeneous and harmonic spaces on `Johnson.{Slice,Space,inclOp,inclOpAdj,harmonicSubspace}` (`PaperLib.Combinatorics.SetFamily.JohnsonSpace`), log-concavity on `IsLogConcaveFin` (`PaperLib.Combinatorics.MatroidHodge.LogConcave`), and categorification complexes on `CochainComplex (ModuleCat ℤ) ℤ` with `CochainComplex.eulerChar_eq_homologyEulerChar` (`TauCeti.Algebra.Homology.EulerCharacteristic.Finite`).
- **Source discrepancies**: Five repairable discrepancies in the source preprint were identified, refuted by explicit counterexamples under standard Lean axioms, and repaired with full proofs of the sharp statements and all downstream results. See `## Formalization Notes` below for full details.

## Module Map

| Module | Sections / Items | Summary |
| --- | --- | --- |
| `Papers/arxiv_2203_14366.lean` | Umbrella | Re-exports all 13 paper modules. |
| `Papers/arxiv_2203_14366/Harmonic.lean` | §2 (Preliminaries), Lemma 2.1, Remarks 2.1–2.3 | Discrete homogeneous spaces $\mathrm{Hom}_d(\Omega)$, harmonic spaces $\mathrm{Harm}_d(\Omega)$, upward extension $\widetilde{f}$, deletion/contraction shifts $f^e, f_e$, complement sign identity $\widetilde{f}(\Omega \setminus A) = (-1)^d \widetilde{f}(A)$, and Reynolds projection. |
| `Papers/arxiv_2203_14366/SubsetUnionAlgebra.lean` | §2–§5 | Subset-union algebra $\mathbb{R}[2^\Omega]$, universal deletion–contraction framework, and algebraic transport of weight evaluations. |
| `Papers/arxiv_2203_14366/Defs.lean` | §3–§6 | Core definitions of weighted chromatic, Tutte, and Tutte–Grothendieck polynomials and their permutation-averaged invariants (`weightedChromaticPoly`, `weightedTuttePoly`, `weightedTGPoly`, `weightedHarmDualPoly`, and `*Inv` counterparts). |
| `Papers/arxiv_2203_14366/WeightedChromatic.lean` | §3 (Remark 3.1, Propositions 3.1–3.2, Example 3.1, Figure 1) | Empty-graph formulas, deletion–contraction recursions for weighted chromatic polynomials (both general and harmonic weights), and full Example 3.1 calculation on $G_{4,4}$. |
| `Papers/arxiv_2203_14366/WeightedTutte.lean` | §4 (Remark 4.1, Proposition 4.1, Theorem 4.1, Example 4.1) | Cycle-matroid rank/component identities, weighted Tutte deletion–contraction, chromatic–Tutte specialization, and Example 4.1 on $G_{4,4}$ (including Note #1 witness and repair). |
| `Papers/arxiv_2203_14366/TutteGrothendieck.lean` | §5 (Definition 5.1, Remark 5.1, Theorem 5.1, Example 5.1) | Weighted Tutte–Grothendieck polynomials, dual-weight polynomials $\widehat{P}_f$, harmonic recipe theorem, chromatic specialization, and Note #2 bridge-clause counterexamples and repair. |
| `Papers/arxiv_2203_14366/WeightedInvariants.lean` | §6 (Theorems 6.1–6.3, Problem 6.1, Corollary 6.1, Conjecture 6.1) | Isomorphism invariance of weighted TG, Tutte, and chromatic invariants; negative resolution of Problem 6.1 (`no_pair_same_tuttePoly_ne_weightedTutteInv`); Note #3 counterexamples and sharp repairs for Theorem 6.3 and Corollary 6.1; formal statement of Conjecture 6.1 (`SymmetricWeightedChromaticLogConcaveConjecture`) via `IsLogConcaveFin`. |
| `Papers/arxiv_2203_14366/InvariantExamples.lean` | §6 (Classical specialization remarks, Examples 6.1–6.2, Figure 2) | Specialization at $d=0, f \equiv 1$ to classical invariants; Example 6.1 non-isomorphic binary vs. ternary matroids $M_1 \not\cong M_2$ (via $U_{2,4}$ minor) with equal classical and weighted Tutte invariants; Example 6.2 non-isomorphic 6-vertex, 10-edge graphs $G_1$ ($W_5$) and $G_2$ with equal classical chromatic polynomials and distinct weighted chromatic invariants at $d=4$. |
| `Papers/arxiv_2203_14366/ChromaticCategorification.lean` | §7.1 (Definitions 7.3–7.4, Lemma 7.1) | Graded $\mathbb{Z}$-modules, $M = \mathbb{Z}[x]/(x^2)$, rational rank, `gradedQDim`, `gradedFQDim`, additivity Lemma 7.1, and $(1+q)^m$ graded dimension of $M^{\otimes m}$. |
| `Papers/arxiv_2203_14366/ChromaticCategorificationHomology.lean` | §7.1 (Definitions 7.1–7.2, 7.5–7.6, Lemma 7.2, Theorem 7.1) | Chromatic cochain groups $C^q(G)$, edge-merge differentials $d^q$ with $d^{q+1} \circ d^q = 0$, cohomology $H^q(G)$ in `ModuleCat ℤ`, Euler–Poincaré identity, and repaired Theorem 7.1 (`weightedChromaticPoly_eq_chromCochainFQDim`, `weightedChromaticInv_eq_sum_chromCochainFQDim`). |
| `Papers/arxiv_2203_14366/ChromaticCategorificationExamples.lean` | §7.1 (Theorem 7.1 notes, Example 7.1, Figure 3) | Note #4 counterexamples at $d=0$ (`deg0BridgeGraph`) and $d=2$ (`doubleTriangleGraph`), full Example 7.1 computation on `ex71Graph`, record of the minor $(1+q)^4$ typo at $i=4$, and harmonic specialization. |
| `Papers/arxiv_2203_14366/TutteCategorification.lean` | §7.2 (Bigraded modules and rings $A, B$) | Bigraded $\mathbb{Z}$-modules, $A = \mathbb{Z}[x]/(x^2)$ and $B = \mathbb{Z}[y]/(y^2)$, `bigradedQDim`, `bigradedFQDim`, direct-sum additivity, and $(1+x)^m (1+y)^n$ bigraded dimension of $A^{\otimes m} \otimes B^{\otimes n}$. |
| `Papers/arxiv_2203_14366/TutteCategorificationHomology.lean` | §7.2 (Definitions 7.7–7.8, Lemma 7.3, Theorem 7.2) | Edge-addition bridge/cycle dichotomy, Tutte cochain groups $TC^q(G)$, bigraded differentials $td^q$ with $td^{q+1} \circ td^q = 0$ (Lemma 7.3), cohomology $TH^q(G)$ in `ModuleCat ℤ`, bigraded Euler–Poincaré identity, repaired Theorem 7.2 (`weightedTuttePoly_eq_aeval_tutteCochainFQDim`, `weightedTutteInv_eq_sum_aeval_tutteCochainFQDim`), and Note #5 counterexamples on $G_{4,4}$. |
| `PaperLib/Combinatorics/SimpleGraph/DeletionChromaticSum.lean` | Companion library | Paper-independent multigraph chromatic polynomial `Graph.chromaticPolynomial` and deletion-chromatic sums `Graph.deletionChromaticSum`: Whitney rank-generating / deletion–contraction recursion, bridge/loop/empty-edge formulas, isomorphism invariance, cycle-matroid Tutte specialization, and log-concavity conjecture. |

## Notable Mathematical Outcomes

- **Problem 6.1** (`WeightedInvariants.lean`): Summing over all bijective labelings $s : E(M) \simeq \Omega$ averages the weight $f$ into its $S_\Omega$-invariant Reynolds projection, which is a constant multiple of the degree-$0$ constant function on each cardinality slice. Consequently, any two finite matroids with the same classical Tutte polynomial necessarily have the same weighted Tutte invariant for every $d$ and every $f \in \mathrm{Hom}_d(\Omega)$ (`tuttePoly_eq_implies_weightedTutteInv_eq`, `no_pair_same_tuttePoly_ne_weightedTutteInv`). Thus Problem 6.1 has a negative answer.
- **Conjecture 6.1** (`WeightedInvariants.lean`): Formalized as the named proposition `SymmetricWeightedChromaticLogConcaveConjecture` (equivalent to `Graph.DeletionChromaticSumLogConcaveConjecture`, without assuming either as an axiom) using `PaperLib.Combinatorics.MatroidHodge.LogConcave.IsLogConcaveFin`.
- **Example 6.1 & Example 6.2** (`InvariantExamples.lean`): Both examples are verified directly from the explicit matrix/graph data in `main.tex` (including Figure 2), with full non-isomorphism proofs (`ex61Matroid1_not_isIso_ex61Matroid2` via binary vs. non-binary with an explicit $U_{2,4}$ minor; `ex62Graph1_not_iso_ex62Graph2` via vertex degrees) and polynomial equality/inequality proofs.

## Formalization Notes

During formalization of the source preprint (`arXiv:2203.14366`, DOI `10.1007/s00373-023-02702-3`), five minor repairable discrepancies were identified. For each item below, the formalization provides a standard-Lean-axioms counterexample to the literal printed formula together with a full proof of the sharp repaired statement and all downstream results.

### 1. Missing $A = E$ term in Example 4.1 (`main.tex:771–789`)

- **Literal statement**: For the 4-vertex, 4-edge graph $G_{4,4}$ (Figure 1) and a linear weight $f \in \mathrm{Hom}_1(\{1,2,3,4\})$ with $f(\{i\}) = a_i$, `main.tex:774–788` writes
  $$T_f(M_G(s); x, y) = (a_1 + a_2 + a_3 + a_4)(x - 1)^2 + (a_2 + a_3 + a_4)(x - 1)(y - 1) + 3(a_1 + a_2 + a_3 + a_4)(x - 1) + 2(a_1 + a_2 + a_3 + a_4) + a_1.$$
- **Note**: In the rank-generating expansion $\sum_{A \subseteq E} \widetilde{f}(A)(x-1)^{\rho(E)-\rho(A)}(y-1)^{|A|-\rho(A)}$, the full edge subset $A = E$ has $\rho(E) = 3$, $|E| = 4$, and contributes $\widetilde{f}(E)(y-1) = (a_1+a_2+a_3+a_4)(y-1)$, which is omitted from the displayed expression. At $a_1 = 1, a_2 = a_3 = a_4 = 0$ and $(x, y) = (1, 2)$, the true weighted Tutte polynomial evaluates to $4$, whereas the displayed expression evaluates to $3$. When $f \in \mathrm{Harm}_1(\{1,2,3,4\})$, i.e., $a_1+a_2+a_3+a_4 = 0$, the omitted term vanishes and the harmonic specialization reduces to $(a_2+a_3+a_4)(x-1)(y-1) + a_1$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2203_14366.exampleGraphG44_weightedTuttePoly_ne_displayed_of_sum_ne_zero` and `Papers.arxiv_2203_14366.exampleGraphG44_weightedTuttePoly_counterexample` (`WeightedTutte.lean`).
  - Repaired formula & harmonic specialization: `Papers.arxiv_2203_14366.weightedTuttePoly_exampleGraphG44` and `Papers.arxiv_2203_14366.weightedTuttePoly_exampleGraphG44_of_mem_harmonicSpace` (`WeightedTutte.lean`).

### 2. Extraneous $Y'$ factor in the bridge clause of Definition 5.1 (`main.tex:1220–1236`) and Remark 5.1 (`main.tex:1284–1301`)

- **Literal statement**: Item (c) of Definition 5.1 (`main.tex:1220–1236`) states that for a bridge $e$ of $G$,
  $$\Phi_f(G(s)) = X' Y' \widetilde{f}(s(e)) \circ \Phi_f(G(s) \setminus e) + \beta Y' \Phi_f(G(s) \setminus e), \qquad X' = X - \beta,\quad Y' := \frac{Y - \alpha}{\alpha},$$
  and item (c) of Remark 5.1 (`main.tex:1284–1301`) analogously states
  $$P_f(G(s)) = X' Y' P_f(G(s) \setminus e) + \beta Y' \widetilde{f}(s(e)) \circ P_f(G(s) \setminus e), \qquad X' = X - \beta,\quad Y' = \frac{Y - \alpha}{\alpha}.$$
- **Note**: The factor $Y' = (Y - \alpha)/\alpha$ on both bridge terms is extraneous. For the single-bridge graph $G = K_2$ (`singleBridgeGraph`) with constant weight $f \equiv 1 \in \mathrm{Harm}_0(\Omega)$ ($d = 0$) and $(X, Y, \alpha, \beta) = (1, 3, 1, 1)$, the literal bridge clause gives $(1 - 1) \cdot 2 \cdot 1 + 1 \cdot 2 \cdot 1 = 2$, contradicting the harmonic recipe theorem (Theorem 5.1, `main.tex:1321–1333`), which gives $1$. Likewise, at $(X, Y, \alpha, \beta) = (\lambda - 1, 0, 1, -1)$ with $\lambda = 2$, the literal bridge clause evaluates to $-1$, contradicting the chromatic-polynomial specialization (Example 5.1, `main.tex:1439–1445`), where $\chi_f(K_2; 2)/2^{k(K_2)} = (2^2 - 2)/2 = 1$. Removing $Y'$ gives the correct bridge recursion $\Phi_f(G(s)) = (X - \beta)\widetilde{f}(s(e)) \circ \Phi_f(G(s) \setminus e) + \beta \Phi_f(G(s) \setminus e)$ (and $P_f(G(s)) = (X - \beta) P_f(G(s) \setminus e) + \beta \widetilde{f}(s(e)) \circ P_f(G(s) \setminus e)$).
- **Formalization**:
  - Counterexamples: `Papers.arxiv_2203_14366.literalBridgeClauseTG_ne_harmonicRecipe` and `Papers.arxiv_2203_14366.literalBridgeClauseTG_ne_weightedChromaticPoly_div` (`TutteGrothendieck.lean`).
  - Repaired definition & downstream theorems: `Papers.arxiv_2203_14366.weightedTGPoly`, `Papers.arxiv_2203_14366.weightedTGPoly_of_isBridge`, `Papers.arxiv_2203_14366.weightedTGPoly_eq_harmonic_recipe`, and `Papers.arxiv_2203_14366.weightedTGPoly_eq_eval_weightedChromaticPoly_div` (`TutteGrothendieck.lean`).

### 3. Missing harmonicity / degree-zero and nonzero-parameter hypotheses in Theorem 6.3 (`main.tex:1611–1626`) and Corollary 6.1 (`main.tex:1661–1670`)

- **Literal statement**: Theorem 6.3 (`main.tex:1611–1626`) states for arbitrary $f \in \mathrm{Hom}_d(n)$ (without requiring $f \in \mathrm{Harm}_d(n)$, $d = 0$, or $\alpha, \beta \neq 0$) that
  $$\widehat{\Phi}_f(G) = \alpha^{|E| - |V| + k(G)} \beta^{|V| - k(G)} \widehat{T}_f\!\left(M_G; \frac{X}{\beta}, \frac{Y}{\alpha}\right),$$
  and Corollary 6.1 (`main.tex:1661–1670`) states
  $$\widehat{\chi}_f(G; \lambda) = (-1)^{\rho(E)} \lambda^{k(G)} \widehat{T}_f(M_G; 1 - \lambda, 0).$$
- **Note**: In the proof of Theorem 6.3 (`main.tex:1634`), the source asserts $\sum_{s \in S(M_G)} \widetilde{f}(s(A)) = \sum_{s \in S(M_G)} \widetilde{f}(s(E \setminus A))$ for every $A \subseteq E$. For general $f \in \mathrm{Hom}_d(\Omega)$ with $d \ge 1$, this fails whenever $|A| \ne |E \setminus A|$ and $\sum_{|T| = d} f(T) \ne 0$, because the two sums are proportional to $\binom{|A|}{d}$ and $\binom{|E| - |A|}{d}$ respectively. Consequently, the right-hand side of Theorem 6.3 equals the dual-weight invariant $\widehat{P}_f(G; X, Y, \alpha, \beta)$ (for $\alpha, \beta \neq 0$, which are also required for $X/\beta$ and $Y/\alpha$), not $\widehat{\Phi}_f(G; X, Y, \alpha, \beta)$. When $f \in \mathrm{Harm}_d(\Omega)$ (where both sides vanish for $d \ge 1$) or $d = 0$, the identity holds (with $\alpha, \beta \neq 0$). On `singleBridgeGraph` ($K_2$) with $d = 1$ and $f = \mathrm{constSlice}(\mathrm{Unit}, 1) \notin \mathrm{Harm}_1(\mathrm{Unit})$, at $(X, Y, \alpha, \beta) = (1, 0, 1, 1)$ we obtain $\widehat{\Phi}_f(K_2) = 0 \ne 1$, and for Corollary 6.1 we obtain $\widehat{\chi}_f(K_2; \lambda) = \lambda^2 \ne -\lambda$.
- **Formalization**:
  - Counterexamples: `Papers.arxiv_2203_14366.genHarmRecipe_counterexample` and `Papers.arxiv_2203_14366.weightedChromaticInv_recipe_counterexample` (`WeightedInvariants.lean`).
  - Repaired statements: `Papers.arxiv_2203_14366.weightedHarmDualInv_eq_weightedTutteInv_eval` (for arbitrary $f \in \mathrm{Hom}_d(\Omega)$, $\alpha, \beta \neq 0$), `Papers.arxiv_2203_14366.weightedTGInv_eq_harmonic_recipe`, `Papers.arxiv_2203_14366.weightedTGInv_zero_deg_eq_recipe`, `Papers.arxiv_2203_14366.weightedChromaticInv_eq_weightedTutteInv_aeval`, and `Papers.arxiv_2203_14366.weightedChromaticInv_zero_deg_eq_weightedTutteInv_aeval` (`WeightedInvariants.lean`).

### 4. Sign and variable substitution in Theorem 7.1 (`main.tex:2098–2108`) and exponent typo in Example 7.1 (`main.tex:2157`)

- **Literal statement**: Theorem 7.1 writes
  $$\chi_f(G(s)) = \sum_i (-1)^{i+1} \cdot fq\mathrm{dim}(C^i(G(s))), \qquad \widehat{\chi}_f(G) = \sum_s \sum_i (-1)^{i+1} \cdot fq\mathrm{dim}(C^i(G(s))).$$
  In Example 7.1 (`main.tex:2157`), the $i=4$ term is printed as $fq\mathrm{dim}(C^4) = (a_1+a_2+a_3+a_4)(1+q)^4 = 0$.
- **Note**:
  1. In Theorem 7.1, the graded dimension $fq\mathrm{dim}(C^i(G(s)))$ is a polynomial in $q$ with summands $(1+q)^{k(G_S)}$, so recovering $\chi_f(G(s); \lambda)$ requires substituting $q = \lambda - 1$. Moreover, because the complement sign is $\widetilde{f}(\Omega \setminus S) = (-1)^d \widetilde{f}(S)$, the overall sign is $(-1)^d (-1)^i$, not $(-1)^{i+1}$ (which only agrees with $(-1)^d (-1)^i$ when $d$ is odd, such as $d = 1$ in Example 7.1). Both the un-substituted and $(\lambda-1)$-substituted forms with $(-1)^{i+1}$ fail for even $d$ (e.g., $d = 0$ on $K_2$ and $d = 2$ on the 3-vertex, 4-edge doubled-triangle graph).
  2. In Example 7.1 (`main.tex:2157`), the unique 4-edge subgraph $G_E = G$ is connected ($k(G_E) = 1$), so $fq\mathrm{dim}(C^4(G(s))) = (a_1+a_2+a_3+a_4)(1+q)$, not $(a_1+a_2+a_3+a_4)(1+q)^4$. Both expressions vanish when $f \in \mathrm{Harm}_1(\{1,2,3,4\})$ ($a_1+a_2+a_3+a_4 = 0$), leaving the harmonic specialization unaffected.
- **Formalization**:
  - Counterexamples: `Papers.arxiv_2203_14366.chromaticCate_counterexample_deg0`, `Papers.arxiv_2203_14366.chromaticCate_counterexample_inv_deg0`, `Papers.arxiv_2203_14366.chromaticCate_counterexample_deg2`, and `Papers.arxiv_2203_14366.chromCochainFQDim_ex71Graph_four_ne_pow_four` (`ChromaticCategorificationExamples.lean`).
  - Repaired theorems & Example 7.1: `Papers.arxiv_2203_14366.weightedChromaticPoly_eq_chromCochainFQDim`, `Papers.arxiv_2203_14366.weightedChromaticPoly_eq_neg_one_pow_mul_chromWeightedEulerChar_comp`, `Papers.arxiv_2203_14366.weightedChromaticInv_eq_sum_chromCochainFQDim` (`ChromaticCategorificationHomology.lean`), and `Papers.arxiv_2203_14366.chromCochainFQDim_ex71Graph_all`, `Papers.arxiv_2203_14366.chromWeightedEulerChar_ex71Graph_harmonic` (`ChromaticCategorificationExamples.lean`).

### 5. Missing sign change and prefactor in Theorem 7.2 (`main.tex:2369–2378`)

- **Literal statement**: Theorem 7.2 (`main.tex:2369–2378`) states (denoting the Section 7.2 Tutte cochain group by $C^i(G(s))$, written `tutteCochainGroup` / $TC^i(G(s))$ in Lean to distinguish it from Section 7.1)
  $$T_f(M_G(s); x, y) = \sum_i (-1)^{i+1} \cdot fq\mathrm{dim}(C^i(G(s))), \qquad \widehat{T}_f(M_G; x, y) = \sum_s \sum_i (-1)^{i+1} \cdot fq\mathrm{dim}(C^i(G(s))),$$
  where $fq\mathrm{dim}(C^i(G(s))) = \sum_{|S|=i} \widetilde{f}(s(S)) (1+x)^{k(G_S)} (1+y)^{\beta_1(G_S)}$.
- **Note**: In the bigraded dimension $(1+x)^{k(G_S)}(1+y)^{\beta_1(G_S)}$, substituting $(x, y) \mapsto (-x, -y)$ turns $(1+x)$ into $(1-x) = -(x-1)$ and $(1+y)$ into $(1-y) = -(y-1)$. Using $k(G_S) = k(G) + (\rho(E) - \rho(S))$ and $|S| = \rho(S) + \beta_1(G_S)$, the exact identity is
  $$(1 - x)^{k(G)} T_f(M_G(s); x, y) = (-1)^{\rho(E(G))} \sum_{i=0}^{|E(G)|} (-1)^i \left. fq\mathrm{dim}(C^i(G(s))) \right|_{(x,y) \mapsto (-x,-y)}.$$
  The literal formula omits both the variable sign change $(x, y) \mapsto (-x, -y)$ and the factor $(-1)^{\rho(E(G))} / (1-x)^{k(G)}$, and prints $(-1)^{i+1}$ instead of $(-1)^i$. Evaluating both sides at $(x, y) = (2, 3)$ on $G_{4,4}$ gives $-1 \neq -33$ for the degree-$1$ harmonic weight $f = (1, -1, 0, 0)$ (polynomial form) and $432 \neq 144$ for the degree-$0$ constant weight $f \equiv 1$ (invariant form).
- **Formalization**:
  - Counterexamples: `Papers.arxiv_2203_14366.exampleGraphG44_tutteCate_counterexample` and `Papers.arxiv_2203_14366.exampleGraphG44_tutteCate_inv_counterexample` (`TutteCategorificationHomology.lean`).
  - Repaired theorems: `Papers.arxiv_2203_14366.sum_neg_one_pow_tutteCochainFQDim`, `Papers.arxiv_2203_14366.weightedTuttePoly_eq_aeval_tutteCochainFQDim`, `Papers.arxiv_2203_14366.eval_weightedTuttePoly_eq_eval_tutteCochainFQDim`, and `Papers.arxiv_2203_14366.weightedTutteInv_eq_sum_aeval_tutteCochainFQDim` (`TutteCategorificationHomology.lean`).
