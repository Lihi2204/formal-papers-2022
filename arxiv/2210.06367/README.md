# Quadratic Minimization: From Conjugate Gradient to an Adaptive Heavy-Ball Method with Polyak Step-Sizes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, and theorems in Baptiste Goujaud, Adrien Taylor, and Aymeric Dieuleveut, *Quadratic minimization: from conjugate gradient to an adaptive Heavy-ball method with Polyak step-sizes* (`arXiv:2210.06367v1`).

## Formalization Notes

Source paper: Baptiste Goujaud, Adrien Taylor, Aymeric Dieuleveut, *Quadratic minimization: from conjugate gradient to an adaptive Heavy-ball method with Polyak step-sizes*, `arXiv:2210.06367v1` (`main.tex`).

None.

## Source & Attribution

- **Title**: *Quadratic minimization: from conjugate gradient to an adaptive Heavy-ball method with Polyak step-sizes*
- **Author(s)**: Baptiste Goujaud, Adrien Taylor, Aymeric Dieuleveut
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2210.06367 (`arXiv:2210.06367v1`); arXiv math.OC (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: Every compiled mathematical definition, algorithm specification, lemma, theorem, corollary, and remark in `main.tex` (`arXiv:2210.06367v1`) is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), inside `namespace Papers.arxiv_2210_06367`.
- **Non-theorem content**: Empirical benchmark figures (`fig:quad_short`, `fig:quad_long`) and numerical experiment plots in Section 4 (`Numerical experiments`) are not mathematical theorems and are not formalized.

## Module Map

- [`Papers/arxiv_2210_06367.lean`](Papers/arxiv_2210_06367/): Top-level module re-exporting all submodules.
- [`Papers/arxiv_2210_06367/Defs.lean`](Papers/arxiv_2210_06367/Defs.lean): Convex quadratic objective $f(x) = \frac{1}{2}\langle x - x_\star, H(x - x_\star)\rangle + f_\star$, gradient map $\nabla f(x) = H(x - x_\star)$, first-order gradient span predicate, stepwise-degree-bounded residual polynomial sequences, general $Q$-weighted error and $Q$-minimization recursion, general $Q$-adaptive Heavy-ball recursion, and the Polyak-step adaptive Heavy-ball algorithm (Algorithm 1).
- [`Papers/arxiv_2210_06367/KrylovPolynomials.lean`](Papers/arxiv_2210_06367/KrylovPolynomials.lean): Equivalence between first-order iterate spans and stepwise-degree-bounded residual polynomial sequences, plus Krylov subspace characterizations.
- [`Papers/arxiv_2210_06367/SpectralInnerProducts.lean`](Papers/arxiv_2210_06367/SpectralInnerProducts.lean): Spectral decomposition of weighted polynomial inner products $\langle \cdot, \cdot \rangle_Q$ and $\langle \cdot, \cdot \rangle_{XQ}$, active spectrum $\mathrm{Sp}_{e_0}(H)$, root-counting non-degeneracy, and finite-step annihilating polynomials.
- [`Papers/arxiv_2210_06367/OrthogonalPolynomials.lean`](Papers/arxiv_2210_06367/OrthogonalPolynomials.lean): Orthogonal residual polynomials for $\langle \cdot, \cdot \rangle_{XQ}$, three-term recurrence, and finite-step annihilation.
- [`Papers/arxiv_2210_06367/MainTheorem.lean`](Papers/arxiv_2210_06367/MainTheorem.lean): Main equivalence between $Q$-minimization and the adaptive Heavy-ball recursion, specialization to $Q(X) = 1$ (Algorithm 1, ) and $Q(X) = X$ (conjugate gradient).
- [`Papers/arxiv_2210_06367/ConvergenceProperties.lean`](Papers/arxiv_2210_06367/ConvergenceProperties.lean): Canonical bridges (`TauCeti.polyakStepsize`, `Matrix.cgIterate`) and Properties (i)–(ii) (finite-time convergence and instance optimality).
- [`Papers/arxiv_2210_06367/ChebyshevAndWitness.lean`](Papers/arxiv_2210_06367/ChebyshevAndWitness.lean): Property (iii) (worst-case Chebyshev convergence rate on $\mu I \preceq H \preceq L I$), single-step Polyak descent, Remark 3.1 (`Step-size parametrization.`), and a concrete two-dimensional witness.

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Mathematical Content | Lean 4 Declaration(s) |
|:--- |:--- |:--- |
| Eq. (1) | Convex quadratic objective $f(x) = \frac{1}{2}\langle x - x_\star, H(x - x_\star)\rangle + f_\star$ and $\nabla f(x) = H(x - x_\star)$ | `quadMinObj`, `quadMinGrad`, `quadMinObj_eq_linear_form`, `hasGradientAt_quadMinObj`, `gradient_quadMinObj` |
| Section 2.1 (`\eqref{eq:polyak_steps}`) | Single-step Polyak step-size progress and canonical `TauCeti.polyakStepsize 2` identification | `polyakHeavyBallStepSize_eq_tauCeti`, `polyak_single_step_descent` |
| Eqs. (3)–(4) & Algorithm 1 | Adaptive Heavy-ball method with Polyak-type step-sizes $h_t$ and momentum $m_t$ | `polyakHeavyBallStepSize`, `polyakHeavyBallMomentum`, `polyakHeavyBallPair`, `polyakHeavyBallSeq` |
| Theorem 1.1 | Equivalence of Euclidean-projection recursion (`\eqref{eq:CG_like}`) and Algorithm 1 | `qHeavyBallSeq_one_eq_polyakHeavyBallSeq`, `thm_main_polyak_heavyBall` |
| Properties (i)–(iii) (Section 1) | Finite-time convergence, instance optimality, and worst-case Chebyshev rate | `polyakHeavyBallSeq_grad_eq_zero_of_rank_le`, `polyakHeavyBallSeq_obj_eq_fStar_of_card_le`, `polyakHeavyBallSeq_eq_xStar_of_posDef`, `polyakHeavyBallSeq_instance_optimal`, `polyakHeavyBallSeq_chebyshev_rate` |
| Lemma (, Eqs. (5)–(6)) | Equivalence of first-order gradient span condition and stepwise-degree-bounded residual polynomials | `IsFirstOrderIterateSeq`, `IsStepwiseResidualPolySeq`, `isFirstOrderIterateSeq_iff_exists_polySeq` |
| Eq. (7) ( / ) | General $Q$-weighted quadratic minimization over the first-order span | `qWeightedSqError`, `IsQMinIterateSeq` |
| Main Theorem (Section 3, ) | Unique solution to $Q$-minimization is given by the $Q$-adaptive Heavy-ball recursion | `qHeavyBallStepSize`, `qHeavyBallBeta`, `qHeavyBallMomentum`, `qHeavyBallSeq`, `qHeavyBallSeq_isQMinIterateSeq`, `eq_qHeavyBallSeq_of_isQMinIterateSeq`, `existsUnique_isQMinIterateSeq` |
| Three-term recurrence (Section 3, Eqs. (16)–(23)) | Orthogonal polynomials for $\langle \cdot, \cdot \rangle_{XQ}$ and three-term recurrence | `polyInnerQ`, `polyInnerXQ`, `orthoResidualPoly`, `orthoResidualPoly_orthog`, `orthoResidualPoly_recurrence` |
| Conjugate gradient equivalence (Section 3) | Specialization $Q(X) = X$ minimizing excess loss $f(x) - f_\star$ and matching `Matrix.cgIterate` | `cg_special_case_isQMinIterateSeq`, `qHeavyBallSeq_X_eq_cgIterate` |
| Remark (Section 3, `Step-size parametrization.`) | Relation $\gamma_t = (1 + m_t) h_t$ and stationary/Chebyshev identity $\gamma / (1 + m) = 2 / (L + \mu)$ | `remark_stepsize_parametrization`, `exists_nondegenerate_polyakHeavyBall_witness` |
