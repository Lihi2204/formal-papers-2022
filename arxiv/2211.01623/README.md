# Convex-Cyclic Weighted Translations On Locally Compact Groups (`arXiv:2211.01623v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Convex-Cyclic Weighted Translations On Locally Compact Groups*
- **Author(s)**: M. R. Azimi, I. Akbarbaglu, M. Asadipour
- **Copyright**: Copyright © 2022 M. R. Azimi, I. Akbarbaglu, M. Asadipour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.01623 (`arXiv:2211.01623`, version `arXiv:2211.01623v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, background criteria, lemmas, theorems, remarks, and examples in `main.tex` (`arXiv:2211.01623v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. All paper declarations live inside `namespace Papers.arxiv_2211_01623` and are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

Where the literal TeX wording of `arXiv:2211.01623v1` admits counterexamples (notably the omitted compact-subset restriction in Theorem A and the reversed quantifier order in Lemma 2.2), the formalization proves both explicit disproofs of the literal formulations and complete proofs of the intended mathematical statements; see [Formalization Notes](#formalization-notes).

## Shared Mathematical Prerequisites (`PaperLib/`)

- `PaperLib.Dynamics.LinearDynamics.ConvexCyclicity`: convex polynomials (`Dynamics.IsConvexPolynomial`), geometric and Cesàro convex polynomials, convex orbits, convex-cyclic vectors (`Dynamics.IsConvexCyclicVector`), convex-cyclic and convex-transitive operators (`Dynamics.IsConvexCyclic`, `Dynamics.IsConvexTransitive`), the Hahn–Banach dual characterization, density of convex-cyclic vectors when the dual point spectrum is empty, and non-convex-cyclicity of contractions.
- `PaperLib.MeasureTheory.Group.WeightedTranslation`: compact and aperiodic group elements (`MeasureTheory.IsCompactElement`, `MeasureTheory.IsAperiodicElement`), right Haar measures (`MeasureTheory.Measure.rightHaar`), weighted translation operators `MeasureTheory.weightedTranslationLp` on $L^p(G, \vartheta)$ ($1 \le p < \infty$), forward/backward cocycle products, localized right-inverse operators, density of $C_c(G)$ in $L^p(G, \vartheta)$, and aperiodicity in $\mathbb{R}$ and $\mathbb{Z}$.

## Module Map (`Papers/arxiv_2211_01623/`)

- `Papers/arxiv_2211_01623/Defs.lean`: paper notation ($\mathfrak{Cp}$, $\mathfrak{AP}(G)$, $\Psi(G)$, $f * \delta_g$, $T_{g, w}$, forward/backward cocycle products), equivalence of periodic and torsion elements in discrete groups (`isCompactElement_iff_isOfFinOrder_of_discrete`, `notMem_aperiodicElements_iff_isOfFinOrder_of_discrete`), and `liminf` subsequence equivalences.
- `Papers/arxiv_2211_01623/Criteria.lean`: Hahn–Banach characterization (`hahnBanach_convexCyclic`), Rezaei's convex-transitivity criterion (`convexTransitive_criterion`), Lemma 2.2 (`exists_convexPolynomial_deg_gt_norm_sub_lt` and literal-quantifier disproofs `not_exists_convexPolynomial_forall_norm_sub_lt`, `not_exists_convexPolynomial_deg_gt_forall_norm_sub_lt` for all $\varepsilon > 0$), shifted convex polynomial approximation (`exists_convexPolynomial_shifted_norm_sub_lt`), empty dual point spectrum density equivalences (`dense_convexCyclicVectors_of_empty_dual_pointSpectrum`, `isConvexTransitive_iff_isConvexCyclic_of_empty_dual_pointSpectrum`), aperiodic compact escape (`aperiodic_compact_disjoint_pow`), and diagonal compact-support $L^\infty$-decay selection (`exists_seq_dense_compactSupport_tendsto`).
- `Papers/arxiv_2211_01623/TheoremA.lean`: disproof of the literal global-$L^\infty$ hypotheses of Theorem 2.1 (`theoremA_global_lInf_vacuous`), empty dual point spectrum of hypercyclic operators (`empty_dual_pointSpectrum_of_isHypercyclic`), subsequence and full hypercyclicity under compact-restricted decay (`exists_subseq_hypercyclic_weightedTranslation_of_compactDecay`, `hypercyclic_weightedTranslation_of_compactDecay`), and Theorem 2.1 / Theorem A (`theoremA_gt_one`, `theoremA_eq_one`, `theoremA`).
- `Papers/arxiv_2211_01623/TheoremB.lean`: unguarded empty-set diagnostic (`theoremB_unguarded_empty_trivial`), Theorem 2.3 / Theorem B (`theoremB`, `theoremB_inv_tendsto_zero`, with $N_0 \ge 1$), and Remark 2.4 showing that unweighted translations $T_{g, 1}$ are never convex-cyclic (`not_isConvexCyclic_translation`) and have $1 \in \sigma_p(T_{g, 1}^*)$ at $p = 1$ (`one_mem_dualPointSpectrum_translation_L1`).
- `Papers/arxiv_2211_01623/Example1.lean`: Example 2.5 (Example 1) on $G = \mathbb{R}$, proving that $T_{g, w}$ for $g < 0$ and the piecewise weight with parameters $1 < s < t$ is convex-transitive and convex-cyclic (`example1_isConvexTransitive_and_isConvexCyclic`) while failing to be hypercyclic or topologically transitive (`example1_not_isHypercyclic`, `example1_not_isTopologicallyTransitive`).
- `Papers/arxiv_2211_01623/Example2.lean`: Example 2.6 (Example 2) on $G = \mathbb{Z}$, proving convex-transitivity and convex-cyclicity of $T_{-1, w * \delta_{-1}}$ (`example2_isConvexTransitive_and_isConvexCyclic`), emptiness of the dual point spectrum $\sigma_p(T_{-1, w * \delta_{-1}}^*) = \emptyset$ (`example2_empty_dual_pointSpectrum`), unconditional existence of approximating vectors and convex polynomials with vanishing exceptional sets $A, B, C, D$ (`example2_exists_approx_and_forwardProduct_gt`), cocycle asymptotics on $\mathbb{Z}$ (`example2_forwardProduct_tendsto_atTop`, `example2_forwardProduct_convex_sum_gt_of_approx`, `example2_shifted_backwardProduct_convex_sum_eq_one`, `example2_shifted_backwardProduct_convex_sum_tendsto_one`), and a concrete non-degenerate instantiation of Theorem 2.3 (`example2_satisfies_theoremB`).

## Formalization Notes

This document records mathematical discrepancies and local repairs identified during the formalization of M. R. Azimi, I. Akbarbaglu, and M. Asadipour, *Convex-Cyclic Weighted Translations On Locally Compact Groups* (`main.tex`, `arXiv:2211.01623v1`), together with the corresponding counterexamples and repaired formalizations.

### 1. Omitted Compact-Subset Restriction and Hypothesis/Conclusion Refinements in Theorem 2.1 (Theorem A, `main.tex:301-318`)

- **Source statement**: Theorem 2.1 (Theorem A) states that $T_{g, w}$ on $L^p(G)$ is convex-cyclic whenever $g \in \mathfrak{AP}(G)$, $w \in \Psi(G)$, and there exists $\beta \ge 1$ such that the global $L^\infty(G, \vartheta)$ norms satisfy
  $$\liminf_{k \to \infty} \left\Vert \beta^{-k} \prod_{i=1}^k w * \delta_{g^{-i}} \right\Vert_\infty = 0 \quad \text{and} \quad \liminf_{k \to \infty} \left\Vert \beta^k \left(\prod_{i=0}^{k-1} w * \delta_{g^i}\right)^{-1} \right\Vert_\infty = 0$$
  for $\beta > 1$ (and with $k^{-1}, k$ in place of $\beta^{-k}, \beta^k$ for $\beta = 1$), without restricting the $L^\infty$ norms to measurable subsets $B_k \subseteq K$ of compact sets $K \subseteq G$.
- **Mathematical discrepancy**: On any topological group $G$ equipped with a nonzero right-invariant Borel measure $\vartheta$, the second global-$L^\infty$ `liminf = 0` condition yields a single index $k_1 \ge 1$ where the forward cocycle $\prod_{i=0}^{k_1-1} w * \delta_{g^i}$ is bounded below $\vartheta$-almost everywhere by $2 \beta^{k_1}$ (or $k_1 \ge 2$ when $\beta = 1$). Combined with the global upper bound $w \le M$ and right-invariance of $\vartheta$, this forces a uniform positive essential lower bound $w \ge c_0 > 0$ a.e. and hence, by cocycle submultiplicativity and right-invariance equating the $L^\infty$ norms of $\prod_{i=1}^m w * \delta_{g^{-i}}$ and $\prod_{i=0}^{m-1} w * \delta_{g^i}$, drives the first global-$L^\infty$ norm to $+\infty$ as $m \to \infty$. Consequently, for every $\beta \ge 1$ and every $w \in \Psi(G)$, the two global-$L^\infty$ `liminf = 0` conditions cannot hold simultaneously—even along separate subsequences. (In addition, the proof on `main.tex:356-369` applies the two decay estimates along a common subsequence $n_k \to \infty$ rather than separate `liminf` subsequences.)
- **Formal disproof and repair (`Papers/arxiv_2211_01623/TheoremA.lean`)**:
  - `theoremA_global_lInf_vacuous_gt_one`, `theoremA_global_lInf_vacuous_eq_one`, and `theoremA_global_lInf_vacuous` prove that no $\beta \ge 1$ and $w \in \Psi(G)$ can satisfy the global-$L^\infty$ hypotheses whenever $\vartheta \ne 0$.
  - `theoremA_gt_one`, `theoremA_eq_one`, and `theoremA` formalize the intended compact-restricted common-subsequence formulation: for every compact $K \subseteq G$ with $\vartheta(K) > 0$, there exist a strictly increasing sequence $(n_k)$ and measurable subsets $B_k \subseteq K$ with $\vartheta(K \setminus B_k) \to 0$ on which both restricted $L^\infty$ norms converge to $0$.
  - Furthermore, the formalization drops the unused aperiodicity hypothesis $g \in \mathfrak{AP}(G)$ (`main.tex:302`) and states the stronger conclusion `Dynamics.IsConvexTransitive ∧ Dynamics.IsConvexCyclic` established by the convex-transitivity criterion in the proof (`main.tex:370`).

### 2. Sign Error in Case (ii) of the Proof of Theorem 2.1 (`main.tex:375,410`)

- **Source statement**: For $\beta = 1$ and $P_k(t) = k^{-1}(1 + t + \cdots + t^{k-1})$, the proof defines $S_k := k(I - T_{g, w}) S_{g, w}^k$ (`main.tex:375`) and states on `main.tex:410` that $\Vert P_k(T_{g, w}) S_k(f) - f \Vert_p = \Vert S_{g, w}^k(f) \Vert_p$.
- **Mathematical discrepancy**: Since $P_k(t)(1 - t) = k^{-1}(1 - t^k)$ and $T_{g, w}^k S_{g, w}^k(f) = f$, we have
  $$P_k(T_{g, w}) \bigl(k(I - T_{g, w}) S_{g, w}^k(f)\bigr) = (I - T_{g, w}^k) S_{g, w}^k(f) = S_{g, w}^k(f) - f \to -f$$
  rather than $f$.
- **Formal repair (`Papers/arxiv_2211_01623/TheoremA.lean`)**: `theoremA_eq_one` defines $S_k := -k(I - T_{g, w}) S_{g, w}^k$, yielding $P_k(T_{g, w}) S_k(f) = f - S_{g, w}^k(f) \to f$.

### 3. Subsequence Extraction in Case (i) of the Proof of Theorem 2.1 (`main.tex:352-355`)

- **Source statement**: For a hypercyclic vector $f_0$ of $T_{g, \beta^{-1} w}$, `main.tex:352-355` asserts $\Vert P_k(T_{g, w})(\beta I - T_{g, w})(f_0)\Vert_p \to 0$ as $k \to \infty$.
- **Mathematical discrepancy**: By definition of hypercyclicity, $T_{g, \beta^{-1} w}^k(f_0)$ accumulates at $f_0$ along a subsequence rather than converging to $f_0$ along the full sequence $k \to \infty$ (in fact, $T_{g, \beta^{-1} w}^k(f_0)$ cannot converge to $f_0$ along the full sequence since its orbit is dense in the infinite-dimensional space $L^p(G, \vartheta)$).
- **Formal repair (`Papers/arxiv_2211_01623/TheoremA.lean`)**: `theoremA_gt_one` extracts a subsequence $(k_j)$ along the compact-decay subsequence $\varphi$ such that $T_{g, \beta^{-1} w}^{\varphi(k_j)}(f_0) \to f_0$, establishing $\Vert P_{\varphi(k_j)}(T_{g, w}) y \Vert_p \to 0$.

### 4. Reversed Quantifier Order in Lemma 2.2 (`main.tex:417-423`)

- **Source statement**: Lemma 2.2 states: *"Let $x_0 \in X$ be a convex-cyclic vector for an operator $T$ on $X$, $\varepsilon > 0$ and $N_0 \in \mathbb{N}$. Then there is a convex polynomial $P_k(t) := a_0 + a_1 t + \cdots + a_k t^k$, $a_k > 0$ such that $k > N_0$ and $\Vert P_k(T)(x_0) - x \Vert < \varepsilon$ for every $x \in X$."*
- **Mathematical discrepancy**: A single vector $P_k(T)(x_0)$ cannot simultaneously approximate every $x \in X$ within $\varepsilon$: on any nontrivial complex normed space $X$, taking $x$ with $\Vert x \Vert = 2\varepsilon + 1$ contradicts the simultaneous bounds $\Vert P_k(T)(x_0) \Vert < \varepsilon$ and $\Vert P_k(T)(x_0) - x \Vert < \varepsilon$ for every $\varepsilon > 0$. In the proof (`main.tex:431-443`), $x \in X$ is fixed first and $Q_m$ (hence $P_k$) depends on $x$.
- **Formal disproof and repair (`Papers/arxiv_2211_01623/Criteria.lean`)**:
  - `not_exists_convexPolynomial_forall_norm_sub_lt` and `not_exists_convexPolynomial_deg_gt_forall_norm_sub_lt` disprove the literal $\exists P_k,\, \forall x \in X$ quantifier order on every nontrivial complex normed space for every $\varepsilon > 0$.
  - `exists_convexPolynomial_deg_gt_norm_sub_lt` proves the intended $\forall x \in X,\, \exists P_k$ statement (and, like `hahnBanach_convexCyclic` for `main.tex:164-169`, holds on arbitrary complex normed spaces without requiring completeness).

### 5. Non-Degeneracy Guards and Reciprocal Formulation in Theorem 2.3 (Theorem B, `main.tex:446-461`)

- **Source statement**: Theorem 2.3 (Theorem B) asserts the existence of $N_0 \in \mathbb{N}$, Borel sets $(E_n) \subseteq K$, and coefficients $(a_n) \subseteq [0, 1]$ with $\sum_{i=0}^\infty a_i = 1$ such that
  $$1 / \liminf_{n \to \infty} \left\Vert \left(a_0 \prod_{i=0}^{N_0-1} w * \delta_{g^i} + \cdots + a_n \prod_{i=0}^{N_0+n-1} w * \delta_{g^i}\right)\Big|_{E_n} \right\Vert_\infty = 0.$$
- **Formalization details (`Papers/arxiv_2211_01623/TheoremB.lean`)**:
  - In `theoremB` and `theoremB_inv_tendsto_zero`, the existential conclusion explicitly includes $1 \le N_0$ (matching the positive-integer choice in `main.tex:465`), measurable sets $E_n \subseteq K$ with $0 < \vartheta(E_n)$, and $\vartheta(K \setminus E_n) \to 0$. These non-degeneracy guards prevent Lean's totalized real division $(0 : \mathbb{R})^{-1} = 0$ from making the reciprocal limit hold vacuously via $E_n = \emptyset$ (`theoremB_unguarded_empty_trivial`).
  - `theoremB` states the `ENNReal` divergence $\liminf_{n \to \infty} \Vert \cdot \Vert_\infty = \infty$, while `theoremB_inv_tendsto_zero` proves the real-valued reciprocal convergence $\Vert \cdot \Vert_\infty^{-1} \to 0$. Neither requires `SecondCountableTopology G`.

### 6. Shift Typo in Set $D$ and Interval Generality in Example 2.6 (Example 2, `main.tex:578-638`)

- **Source statement**: In `main.tex:621-625`, the middle ($j = 1$) summand in the definition of the exceptional set $D$ is written $a_1 \prod_{i=1}^{N_0+1} w(x + i - n) h(x + N_0 + 1)$, omitting the $- n$ shift present in the $j = 0$ term $h(x + N_0 - n)$ and the $j = n$ term $h(x + N_0) = h(x + N_0 + n - n)$.
- **Formal repair (`Papers/arxiv_2211_01623/Example2.lean`)**:
  - `example2_exists_approx_and_forwardProduct_gt` uses the uniform shifted argument $h(x + N_0 + j - n)$ for every $0 \le j \le n$, matching $(P_n(T)h)(x - n)$ and proving $A = B = C = D = \emptyset$ for arbitrary $m \in \mathbb{Z}$, $N_0 \ge 1$, and $0 < \theta < 1$.
  - `example2_shifted_backwardProduct_convex_sum_eq_one` formalizes the exact identity $= 1$ under the negative-interval condition $m + N_0 \le -N_0$ (`main.tex:604`), while `example2_shifted_backwardProduct_convex_sum_tendsto_one` proves the general $n \to \infty$ limit $= 1$ for any $x \in \mathbb{Z}$ and any fixed infinite convex sequence $(a_j)$ with $\sum_{j=0}^\infty a_j = 1$.
