# On compact pseudoconcave sets (`arXiv:2211.05887v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zbigniew Slodkowski, *On compact pseudoconcave sets* (`arXiv:2211.05887v1`,
2022-11-10), covering Sections 0–2 (Conventions 0.1, Definitions 1.1 and 1.3, Propositions 1.2,
1.4–1.6, and 1.8, Corollary 1.7, Theorem 2.1, Corollary 2.2, and Example 2.3).

## Formalization Notes

Statement and proof discrepancies noted against Zbigniew Slodkowski, *On compact pseudoconcave sets*
(`arXiv:2211.05887v1`, 2022-11-10, `main.tex`), together with the
compiling counterexamples and repaired Lean formulations.

### 1. Definition 1.3 and Proposition 1.4: Omitted Nontriviality Hypothesis

- **Source location**: `main.tex:290-300` (`Definition 1.3`
  and `Proposition 1.4`).
- **Issue**: Definition 1.3 defines a closed set $X \subseteq M$ to be a *Liouville set* by
  requiring every smooth plurisubharmonic function $u$ on a neighborhood of $X$ that is bounded above
  on $X$ to be constant on $X$, without explicitly excluding singletons ($X$ having at least two
  points). Without nontriviality, every singleton $X = \{p\}$ vacuously satisfies this condition,
  rendering Proposition 1.4(a) ("Every Liouville set is pseudoconcave") and the equality $c(L) = L$
  in Proposition 1.4(b) false. The paper itself relies on nontriviality in the proof of Proposition
  1.4(b) (`main.tex:304`, "$X \setminus V \neq \emptyset$"), in Theorem 2.1(b) (`main.tex:384`,
  "If $Y$ is not a singleton, then $Y$ is a (compact) Liouville set"), and in Example 2.3
  (`main.tex:478-479`).
- **Lean counterexample**: `Papers.arxiv_2211_05887.exists_singleton_const_psh_not_pseudoconcave`
  in [`Pseudoconcave.lean`](Papers/arxiv_2211_05887/Pseudoconcave.lean) exhibits $X = \{0\} \subset \mathbb{C}$, showing
  that every $C^k$ plurisubharmonic function on a neighborhood of $X$ is constant on $X$ for every
  $k \in \mathbb{N} \cup \{\infty\}$, yet $X$ is not pseudoconcave and $c^k(X) = \emptyset \neq X$.
- **Formalization**: `IsLiouvilleSet` in [`Defs.lean`](Papers/arxiv_2211_05887/Defs.lean) includes `X.Nontrivial` (at least two
  distinct points), matching `[HST20]`.

### 2. Proposition 1.4(b): Missing Inclusion $L \subseteq K$

- **Source location**: `main.tex:297-298`
  (`Proposition 1.4(b)`).
- **Issue**: The compiled statement reads *"If $K \subset M$ is compact, and $L$ is a compact
  Liouvile subset of $M$, then $L \subset c(K)$."* Because $c(K) \subseteq K$, the conclusion
  $L \subseteq c(K)$ requires $L \subseteq K$.
- **Lean counterexample**: `Papers.arxiv_2211_05887.exists_liouville_not_subset_pshCore_of_not_subset`
  in [`Pseudoconcave.lean`](Papers/arxiv_2211_05887/Pseudoconcave.lean) constructs the disjoint compact $C^k$-Liouville sets
  $K = \overline{\mathbb{C}} \times \{0\}$ and $L = \overline{\mathbb{C}} \times \{1\}$ in
  $\overline{\mathbb{C}} \times \mathbb{C}$, for which $L \nsubseteq c^k(K)$.
- **Formalization**: `IsLiouvilleSet.subset_pshCore` in [`Pseudoconcave.lean`](Papers/arxiv_2211_05887/Pseudoconcave.lean) adds
  the hypothesis `L ⊆ K`.

### 3. Proof of Theorem 2.1: Missing Factor of $2$ in $1 + 2\varepsilon m_0 > 0$

- **Source location**: `main.tex:411-412` (proof of
  `Theorem 2.1`).
- **Issue**: For $v_\varepsilon(t_1, \dots, t_n) = \sum_{i=1}^n t_i + \varepsilon \sum_{i=1}^n t_i^2$
  with $\varepsilon > 0$ and $\min_i t_i \ge m_0$, `main.tex:411-412` selects $\varepsilon > 0$ with
  $1 + \varepsilon m_0 > 0$ and claims $\partial v_\varepsilon / \partial t_i(t) > 0$ when
  $\min(t_1, \dots, t_n) > m_0$. Since $\partial v_\varepsilon / \partial t_i(t) = 1 + 2\varepsilon t_i$,
  the condition $1 + \varepsilon m_0 > 0$ is insufficient when $m_0 < 0$: $1 + 2\varepsilon t_i$ can
  be negative on $(m_0, 0)$, so $v_\varepsilon$ need not be coordinatewise nondecreasing on
  $[m_0, \infty)^n$.
- **Lean counterexample**: `Papers.arxiv_2211_05887.quadratic_perturbation_not_monotone_of_one_plus_eps_m0`
  in [`FiberConclusion.lean`](Papers/arxiv_2211_05887/FiberConclusion.lean) exhibits $m_0 = -1$, $\varepsilon = 2/3$
  ($1 + \varepsilon m_0 = 1/3 > 0$), and $m_0 < t_1 = -9/10 < t_2 = -4/5$ where
  $\frac{d}{dx}(x + \varepsilon x^2)\big|_{t_1} = -1/5 < 0$ and
  $t_2 + \varepsilon t_2^2 < t_1 + \varepsilon t_1^2$.
- **Formalization**: `thm_2_1_conclusion` in [`FiberConclusion.lean`](Papers/arxiv_2211_05887/FiberConclusion.lean) chooses
  $\varepsilon = \frac{1}{4(|m_0| + 1)}$, ensuring $1 + 2\varepsilon m_0 \ge 1/2 > 0$, matching
  `Complex.isManifoldPlurisubharmonicOn_sum_add_mul_sum_sq`.

## Source & Attribution

- **Title**: *Compact pseudoconcave sets*
- **Author(s)**: Zbigniew Slodkowski
- **Copyright**: Copyright © 2022 Zbigniew Slodkowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.05887 (`arXiv:2211.05887v1`); arXiv math.CV (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem and counterexample in `Papers/arxiv_2211_05887/` is proved strictly under
  **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero
  custom axioms, and no external axiomatized pillars.
- **Geometric setting**: Ambient manifolds `M` are finite-dimensional boundaryless Hausdorff complex
  manifolds modelled on `(I : ModelWithCorners ℂ E H)` with `[IsManifold I ω M]` and
  `[T2Space M]`. Real smoothness is expressed over `I.restrictScalars ℝ` for any smoothness class
  `k : ℕ∞` (`0 ≤ k ≤ ∞`), with Richberg-style strict/strong plurisubharmonicity modelled via
  `Complex.IsManifoldStrictlyPlurisubharmonicNear` and `Complex.IsManifoldStrictlyPlurisubharmonicOn`
  on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.
- **Repaired source discrepancies**: Three minor omissions/inequality slips in Definition 1.3,
  Proposition 1.4(b), and the proof of Theorem 2.1 are documented with compiling Lean
  counterexamples in `## Formalization Notes`.

## Module Map

| File | Contents |
|:--- |:--- |
| [`../arxiv-2211.05887.lean`](Papers/arxiv_2211_05887/) | Top-level umbrella importing all five modules |
| [`Defs.lean`](Papers/arxiv_2211_05887/Defs.lean) | Conventions 0.1, Def 1.1, Prop 1.2(a),(b), Def 1.3, Prop 1.8, empty-core criterion |
| [`Pseudoconcave.lean`](Papers/arxiv_2211_05887/Pseudoconcave.lean) | Boundary max principle (`[Sl86, Prop 2.3(ii)]`), nucleus `IsGreatest`, Prop 1.4–1.7, Prop 1.4 counterexamples |
| [`FiberConclusion.lean`](Papers/arxiv_2211_05887/FiberConclusion.lean) | `pshFiber`, `isClosed_pshCore`, Thm 2.1 Conclusion, Thm 2.1(a), quadratic-perturbation counterexample |
| [`CoreDecomposition.lean`](Papers/arxiv_2211_05887/CoreDecomposition.lean) | Thm 2.1(b), pairwise-disjoint Liouville fiber decomposition of `pshCore`, `pshCore_isPseudoconcaveSet`, Cor 2.2 |
| [`Example.lean`](Papers/arxiv_2211_05887/Example.lean) | Example 2.3 on `OnePoint ℂ × ℂ`: `pshCore`, `pshNucleus`, and strict inclusion `pshCore ⊂ pshNucleus` |

## Source Correspondence

| Paper Reference | Main Lean Declaration(s) |
|:--- |:--- |
| Conventions 0.1 | `relBoundary`, `IsSmoothPshOn`, `IsSmoothPshOnSet`, `IsSmoothStrictlyPshNear`, `IsSmoothStrictlyPshOnSet`, `pshCore` |
| Definition 1.1 | `IsLocalMaximumSet`, `IsPseudoconcaveSet`, `pshNucleus`, `isPseudoconcaveSet_pshNucleus`, `isGreatest_pshNucleus` |
| Proposition 1.2(a),(b) | `isPseudoconcaveSet_sUnion`, `IsLocalMaximumSet.sdiff_of_relClosed`, `IsLocalMaximumSet.sdiff_of_isClosed` |
| Definition 1.3 | `IsLiouvilleSet` (with `X.Nontrivial`; see `## Formalization Notes`) |
| Proposition 1.4(a),(b) | `IsLiouvilleSet.isPseudoconcaveSet`, `IsLiouvilleSet.subset_pshCore`, `IsLiouvilleSet.pshCore_eq` |
| Proposition 1.5 | `exists_minimalPseudoconcaveSet_subset` |
| Proposition 1.6 | `isPseudoconcaveSet_argmax_of_isManifoldPlurisubharmonicOn` |
| Corollary 1.7 | `IsMinimalPseudoconcaveSet.eq_on_of_isManifoldPlurisubharmonicOn`, `IsMinimalPseudoconcaveSet.isLiouvilleSet` |
| Proposition 1.8 | `exists_smooth_convex_regMax` |
| Theorem 2.1 Conclusion & (a) | `pshFiber`, `thm_2_1_conclusion`, `thm_2_1_a` |
| Theorem 2.1(b) & Core Decomposition | `thm_2_1_b`, `pshCore_eq_biUnion_pshFiber`, `pshFiber_pairwiseDisjoint`, `pshCore_fiber_decomposition`, `pshCore_isPseudoconcaveSet` |
| Corollary 2.2 (Shcherbina) | `exists_isSmoothStrictlyPshOnSet_iff_not_exists_pseudoconcave` |
| Example 2.3 | `exampleSet`, `pshCore_exampleSet`, `pshNucleus_exampleSet`, `pshCore_ssubset_pshNucleus_exampleSet`, `example_2_3` |
