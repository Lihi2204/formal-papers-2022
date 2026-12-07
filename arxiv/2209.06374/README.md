# Algorithmic (Semi-)Conjugacy via Koopman Operator Theory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the dynamical systems framework, Koopman spectral preservation theorems,
and analytical algorithmic equivalence results in:

> William T. Redman, Maria Fonoberova, Ryan Mohr, Ioannis G. Kevrekidis, and Igor Mezić,
> *"Algorithmic (Semi-)Conjugacy via Koopman Operator Theory"*,
> `arXiv:2209.06374v1` (2022).

## Formalization Notes

In Section 2.3 (, `main.tex:157` of
`arXiv:2209.06374v1`), the paper claims that for any semi-conjugacy $h$, $h(x^*)$ is a fixed
point of $S$ if and only if $x^*$ is a fixed point of $T$. While the forward direction holds
for every semi-conjugacy (`Papers.arxiv_2209_06374.IsDynamicalSemiconj.isFixedPt_map`) and the
full equivalence holds for conjugacies (`Papers.arxiv_2209_06374.IsDynamicalConj.isFixedPt_map_iff`),
the converse fails in general for non-injective semi-conjugacies, as proved by the explicit
counterexample `Papers.arxiv_2209_06374.erratum_algo3_algo4_fixedPt_converse`. See
`## Formalization Notes` for details.

### 1. Fixed-Point Converse for Non-Injective Semi-Conjugacies (Section 2.3)

- **Source location**: `main.tex:157`, Section 2.3
  ( of `arXiv:2209.06374v1`).
- **Source statement**: *"Clearly, if $T$ and $S$ are semi-conjugate, then $h(x^*)$ is a fixed
  point of $S$ if and only if $x^*$ is a fixed point of $T$."*
- **Note**: When $h : M \to N$ satisfies $h \circ T = S \circ h$, the forward implication
  $T(x^*) = x^* \implies S(h(x^*)) = h(T(x^*)) = h(x^*)$ holds unconditionally, and the full
  equivalence holds whenever $h$ is injective (in particular, when $T$ and $S$ are conjugate).
  For a non-injective semi-conjugacy ($n < m$), $S(h(x^*)) = h(x^*)$ only implies
  $h(T(x^*)) = h(x^*)$, which does not force $T(x^*) = x^*$.
- **Lean counterexample**: `Papers.arxiv_2209_06374.erratum_algo3_algo4_fixedPt_converse` in
  `Papers/arxiv_2209_06374/EmbeddedAndNonlinear.lean`, using Algorithms 3 and 4 from Section 3.2
  with $f(x) = x^2$ ($\nabla f(x) = 2x$) and the smooth linear semi-conjugacy
  $h(x_1, x_2) = -x_1 + 2x_2$: at $x^* = (2, 1) \in \mathbb{R}^2$, $h(2, 1) = 0$ is a fixed
  point of Algorithm 4, whereas Algorithm 3 maps $(2, 1)$ to $(4, 2) \neq (2, 1)$.
- **Amended formalization**:
  - `Papers.arxiv_2209_06374.IsDynamicalSemiconj.isFixedPt_map`: for any semi-conjugacy
    $h \circ T = S \circ h$, `Function.IsFixedPt T xStar → Function.IsFixedPt S (h xStar)`.
  - `Papers.arxiv_2209_06374.IsDynamicalConj.isFixedPt_map_iff`: for any conjugacy
    $h : M \simeq N$ with $h \circ T = S \circ h$,
    `Function.IsFixedPt S (h xStar) ↔ Function.IsFixedPt T xStar`.

## Source & Attribution

- **Title**: *Algorithmic (Semi-)Conjugacy via Koopman Operator Theory*
- **Author(s)**: William T. Redman, Maria Fonoberova, Ryan Mohr, Ioannis G. Kevrekidis, and Igor Mezić
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2209.06374 (`arXiv:2209.06374v1`); arXiv cs.DS (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

The formalization covers the mathematical definitions, spectral preservation results, and
analytical equivalence analyses in Sections 2 and 3 of `arXiv:2209.06374v1`:

- **Section 2 (`Papers/arxiv_2209_06374/KoopmanDynamics.lean`)**: discrete-time iterative
  algorithms as dynamical systems, finite-time $\varepsilon$-convergence and asymptotic basin
  stability, the Koopman composition operator on unrestricted and invariant observable spaces,
  one-step and $k$-step Koopman mode decompositions, finite-mode truncation decay bounds,
  monomial generation of eigenvalues from principal eigenpairs, algebraic, topological, and
  subset/global smooth (semi-)conjugacies (Definition 1), fixed-point and basin-stability
  preservation under (semi-)conjugacy, and Koopman eigenvalue inclusion and spectral equivalence
  under (semi-)conjugacy (Lemma 1).
- **Section 3.1 (`Papers/arxiv_2209_06374/LinearConjugacy.lean`)**: invertible linear conjugacy
  between Algorithms 1 and 2 for an arbitrary gradient oracle $g = \nabla f$, complex spectrum
  $\lambda_\pm = \frac{4}{5} \pm \frac{2}{5}i$, unique fixed point $(0, 0)$, and global
  exponential convergence to $(0, 0)$ for $f(x) = x^2$, and multiple equilibria, unbounded
  linear-growth trajectories, and local basin stability for $f(x) = -\cos(x)$.
- **Sections 3.2–3.3 (`Papers/arxiv_2209_06374/EmbeddedAndNonlinear.lean`)**: surjective
  non-injective linear semi-conjugacy from Algorithm 3 to Algorithm 4, decaying ($\lambda_1 = 3/5$)
  versus exponentially growing ($\lambda_2 = 2$) Koopman eigenmodes for $f(x) = x^2$, a
  counterexample to the fixed-point converse for non-injective semi-conjugacies, and smooth
  nonlinear conjugacy $x = \exp(\xi)$ between Algorithm 4 on $\mathbb{R}$ and Algorithm 5 on
  $(0, \infty)$ with monomial eigenfunctions $(\log x)^k$.
- **Section 3.4 (`Papers/arxiv_2209_06374/ShiftEquivalence.lean`)**: global shift semi-conjugacy
  between Algorithms 6 and 7, componentwise trajectory shift identities $\xi_1^k = x_3^k$ and
  $\xi_2^k = x_1^{k+1}$, surjective semi-conjugacy onto Algorithm 7's invariant set
  $N_{\mathrm{inv}} = \{(\xi_1, \xi_2) \mid \xi_2 = \mathrm{prox}_f(\xi_1)\}$, Koopman eigenvalue
  preservation, and specialization to Moreau–Yosida proximal operators and Douglas–Rachford
  resolvent splitting.

Empirical numerical experiments in Section 3 (DMD/Extended-DMD trajectory approximations,
Wasserstein spectral distance heatmaps in Figure 2, and UNLocBoX numerical simulations in
Figure 5) are outside the scope of this formalization.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2209_06374.lean` | Root export | Re-exports all paper modules under `Papers.arxiv_2209_06374` |
| `Papers/arxiv_2209_06374/KoopmanDynamics.lean` | Section 2 | `koopmanOp`, `koopmanSubOp`, `IsKoopmanEigenpair`, `IsKoopmanModeExpansionOn`, `hasSum_koopmanOp_mode`, `hasSum_iterate_koopmanMode`, `norm_sub_finset_koopmanMode_le`, `isKoopmanEigenpair_prod_pow`, `IsDynamicalSemiconj`, `IsDynamicalConj`, `IsSmoothSemiconj`, `IsSmoothSemiconjOn`, `IsSmoothConj`, `IsSmoothConjOn`, `hasEigenvalue_koopmanOp_of_semiconj`, `hasEigenvalue_koopmanOp_iff_of_conj`, `eigenspaceLinearEquivOfConj` |
| `Papers/arxiv_2209_06374/LinearConjugacy.lean` | Section 3.1 | `algo1Step`, `algo2Step`, `conj12LinearEquiv`, `conj12ContinuousLinearEquiv`, `semiconj_conj12_algo1_algo2`, `isSmoothConj_algo1_algo2`, `hasEigenvalue_koopmanOp_algo1_iff_algo2`, `quadEigPlus`, `quadEigMinus`, `isKoopmanEigenpair_algo1_quad`, `hasEigenvalue_koopmanOp_algo1_quad`, `tendsto_algo1_quad_zero`, `tendsto_algo2_quad_zero`, `iterate_algo1_sin_linear_growth`, `tendsto_algo1_sin_zero_of_lyapunov_le` |
| `Papers/arxiv_2209_06374/EmbeddedAndNonlinear.lean` | Sections 3.2–3.3 | `algo3Step`, `algo4Step`, `semiconj34LinearMap`, `semiconj_semiconj34_algo3_algo4`, `hasEigenvalue_koopmanOp_algo4_imp_algo3`, `isKoopmanEigenpair_algo4_quad`, `isKoopmanEigenpair_algo3_quad_decay`, `isKoopmanEigenpair_algo3_quad_growth`, `erratum_algo3_algo4_fixedPt_converse`, `algo5Step`, `algo5StepPos`, `expPosEquiv`, `isSmoothConjOn_algo4_algo5`, `isDynamicalConj_algo4_algo5Pos`, `hasEigenvalue_koopmanOp_algo4_iff_algo5Pos`, `isKoopmanEigenpair_algo5Pos_quad_pow` |
| `Papers/arxiv_2209_06374/ShiftEquivalence.lean` | Section 3.4 | `algo6Step`, `algo7Step`, `shift67`, `semiconj_shift67_algo6_algo7`, `iterate_algo7_shift67_eq`, `algo6ImageSet`, `algo7InvariantSet`, `iterate_algo6_mem_imageSet`, `iterate_algo7_mem_invariantSet`, `mapsTo_algo6_imageSet`, `mapsTo_algo7_invariantSet`, `surjOn_shift67_invariantSet`, `semiconj_shift67_algo7InvariantSet`, `hasEigenvalue_koopmanOp_algo7InvariantSet_imp_algo6`, `algo6Step_snd_snd_eq_drOperator`, `semiconj_shift67_proximalOp`, `iterate_algo7_shift67_proximalOp_eq` |
