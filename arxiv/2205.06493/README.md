# Regularization Theory of the Analytic Deep Prior Approach (`arXiv:2205.06493v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Clemens Arndt, *Regularization Theory of the Analytic Deep Prior Approach*, `arXiv:2205.06493v2` (DOI: `10.1088/1361-6420/ac9011`, *Inverse Problems* 38 115005 (2022)).

## Formalization Notes

The items below document minor hypothesis omissions in `main_v2.tex` (`arXiv:2205.06493v2`) where the literal printed statement requires an explicit standing hypothesis from Assumption 2.1 or the surrounding text. Every item is accompanied by a compiling Lean counterexample on genuine carriers and an amended theorem proving the intended conclusion under sharp hypotheses.

### 1. Positivity of $\alpha$ in Continuity of $B \mapsto x(B)$ (Theorem 2.3)

- **Source location**: `main_v2.tex`, Theorem 2.3 (lines 169–175) and Appendix A.1 (lines 621–656).
- **Note**: Theorem 2.3 omits the hypothesis $\alpha > 0$ (as well as properness $R \not\equiv \infty$ from Assumption 2.1). When $\alpha = 0$, the penalty term $\alpha R(x)$ vanishes identically, so $x(B)$ need neither be unique at $B = 0$ nor depend continuously on $B$ even when $R$ is strongly convex, coercive, nonnegative, proper, and weakly lower semicontinuous.
- **Counterexample**: On $X = Y = \mathbb{R}$ with $R(x) = \frac{1}{2}(x - 1)^2$ (strongly convex with modulus $m = 1$), $y^\delta = 1$, and $\alpha = 0$, the operators $B_n = \frac{1}{n + 1}\mathrm{Id}$ converge to $0$ in operator norm, each $B_n$ admits the unique inner minimizer $x(B_n) = n + 1 \to \infty$, and at the limit $B = 0$ the inner objective is identically $\frac{1}{2}$ so every $x \in \mathbb{R}$ is a global minimizer. Formalized in `Papers.arxiv_2205_06493.not_unique_or_tendsto_innerMinimizer_alpha_zero` (`Errata.lean`).
- **Formalization**: Assuming $0 < \alpha$ and properness $R \not\equiv \infty$, norm continuity of $B \mapsto x(B)$ is proved in `Papers.arxiv_2205_06493.continuous_adpInnerMinimizer` (`Basic.lean`).

### 2. Properness $R \not\equiv \infty$ in Necessity of the Dual Side Constraint (Lemma 3.2)

- **Source location**: `main_v2.tex`, Lemma 3.2 (lines 217–226) and Appendix A.3 (lines 733–758).
- **Note**: Lemma 3.2 states that $R \colon X \to [0, \infty]$ is convex, coercive, and weakly lower semicontinuous, omitting the properness condition $R \not\equiv \infty$ from Assumption 2.1 (line 121). If $R \equiv \infty$, then $\partial R(\hat{x}) = \emptyset$, so the universal condition $\forall v \in \partial R(\hat{x}),\, \alpha \langle v, \hat{x}\rangle > \|y^\delta\|^2 / 4$ holds vacuously while $B = 0$ realizes every $\hat{x} \in X$ as a global minimizer.
- **Counterexample**: For $R \equiv \top$ on $\mathbb{R}$ with $y^\delta = 1$ and $\alpha = 1$, $R$ is convex, coercive, and weakly lower semicontinuous, $0 \in U_{\alpha R}$ via $B = 0$, yet $0 \notin \mathrm{adpDualConstraintSet}$. Formalized in `Papers.arxiv_2205_06493.not_adpCandidateSet_subset_adpDualConstraintSet_without_dom` (`Equivalence.lean`).
- **Formalization**: Assuming properness ($\forall z,\, R(z) \neq \bot$ and $\exists x_1,\, R(x_1) \neq \top$), necessity is proved in `Papers.arxiv_2205_06493.not_exists_op_isMinOn_erealTikhonovFunctional` and `Papers.arxiv_2205_06493.adpCandidateSet_subset_adpDualConstraintSet` (`Equivalence.lean`).

### 3. Non-vanishing $A^* y^\delta \neq 0$ in the Parameter Comparison Inequality (Lemma 3.6)

- **Source location**: `main_v2.tex`, Lemma 3.6 (lines 313–316) and Appendix A.4 (lines 764–804).
- **Note**: Lemma 3.6 asserts $\tilde{\alpha} \le \alpha_{\mathrm{ADP}}$ unconditionally whenever the quadratic-penalty ADP solution and classical Tikhonov solution coincide, introducing $A^* y^\delta \neq 0$ only in the appendix proof (line 785) for the equality analysis. When $A^* y^\delta = 0$, the unique Tikhonov minimizer is $x = 0$ for every $\tilde{\alpha} > 0$, while $x = 0$ is also an ADP solution for any $\alpha_{\mathrm{ADP}} > 0$, so $\tilde{\alpha} \le \alpha_{\mathrm{ADP}}$ need not hold.
- **Counterexample**: On $X = Y = \mathbb{R}$ with $A = 0$, $y^\delta = 1$, $\alpha_{\mathrm{ADP}} = 1$, and $\tilde{\alpha} = 2$, $x = 0$ is both an ADP solution and the Tikhonov minimizer while $\tilde{\alpha} = 2 > 1 = \alpha_{\mathrm{ADP}}$. Formalized in `Papers.arxiv_2205_06493.not_tikhonov_param_le_without_adjoint_ne_zero` (`PropertiesADP.lean`).
- **Formalization**: Under $A^* y^\delta \neq 0$, both $\tilde{\alpha} \le \alpha_{\mathrm{ADP}}$ and the singular-vector characterization at $\tilde{\alpha} = \alpha_{\mathrm{ADP}}$ are proved in `Papers.arxiv_2205_06493.tikhonov_param_le_and_singular_of_isADPSolution` (`PropertiesADP.lean`).

### 4. Finiteness at the Origin $R(0) < \infty$ in Coercivity of $\tilde{R}$ (Section 3.3, Equation (3.17))

- **Source location**: `main_v2.tex`, Section 3.3, Equation (3.17) and line 370.
- **Note**: Line 370 states that coercivity of $R$ implies coercivity of $\tilde{R}(x) = \inf_{v \in \partial R(x)} \langle v, x \rangle$ (Equation (3.17)) via $\langle v, x \rangle = R(x) + R^*(v)$. Bounding $R^*(v) = \sup_{z} (\langle v, z \rangle - R(z))$ from below by $-R(0)$ requires $0 \in \mathrm{dom}(R)$ ($R(0) < \infty$). If $0 \notin \mathrm{dom}(R)$, normal-cone directions along a boundary face can drive $\langle v, x \rangle$ to $-\infty$ along an unbounded sequence.
- **Counterexample**: On $\mathbb{R}^2$, the penalty $R(x_1, x_2) = \|x\|^2$ for $x_1 \ge 1$ and $\infty$ otherwise is convex, nonnegative, proper, sequentially weakly lower semicontinuous, and norm-coercive, yet for every $k \in \mathbb{N}$ and $m \in \mathbb{N}$ the vector $(-m, 2k)$ lies in $\partial R(1, k)$ with inner product $2k^2 - m$, so $\tilde{R}(1, k) = -\infty$ and $\tilde{R}$ fails to be norm-coercive. Formalized in `Papers.arxiv_2205_06493.not_isNormCoercive_adpDualFunctional_without_dom_zero` (`PropertiesADP.lean`).
- **Formalization**: Assuming $R(0) \neq \top$, norm coercivity of $\tilde{R}$ is proved in `Papers.arxiv_2205_06493.isNormCoercive_adpDualFunctional` (`PropertiesADP.lean`).

### 5. Domain Regularity, Reflexive Exponent $1 < p < \infty$, and $\beta > 0$ in Parametrized $\mathrm{ADP}\text{-}\beta$ (Remark 3.10 and Theorem 3.11)

- **Source location**: `main_v2.tex`, Section 3.4, Equation (3.21), Remark 3.10, and Theorem 3.11 (lines 410, 416, and 427–436).
- **Note**: Section 3.4 takes $\Omega \subset \mathbb{R}^n$ and $p \in [1, \infty)$ without specifying boundedness and Lipschitz boundary regularity of $\Omega$ (required for the compact Rellich–Kondrachov embedding $W^{1,p}(\Omega) \hookrightarrow L^p(\Omega)$) and asserts existence (Remark 3.10) and stability (Theorem 3.11) of minimizers of Equation (3.21) for all $p \in [1, \infty)$ (respectively $p = 2$) without stating $\beta > 0$ (or $\alpha > 0$). For $p = 1$, $W^{1,1}(\Omega)$ is non-reflexive so bounded minimizing sequences need not have weakly convergent subsequences in $W^{1,1}(\Omega)$; for $\beta = 0$, the outer objective lacks coercivity and need not attain its infimum even on a bounded Lipschitz domain at $p = 2$.
- **Counterexample**: On the bounded open square $\Omega = (-1, 1)^2 \subset \mathbb{R}^2$ at $p = 2$, $\alpha = 1$, $\beta = 0$, $y^\delta = 0$, $f \equiv 1$, $R(x) = \frac{1}{2}\|x - x_1\|^2$, and $T(g)(x) = \langle g, x_1 \rangle x$, every $g \in W^{1,2}(\Omega)$ yields strictly positive outer objective $\frac{1}{2}(a_0 / (\langle g, x_1 \rangle^2 + 1))^2 > 0$, whereas $g_n = n f$ drives the objective to $0$, so no minimizer exists. Formalized in `Papers.arxiv_2205_06493.not_exists_isParamADPBetaSolution_beta_zero` (`Errata.lean`).
- **Formalization**: On bounded Lipschitz domains $\Omega$, weak-to-strong continuity of the outer forward operator holds for all $1 \le p \le \infty$ (`Papers.arxiv_2205_06493.tendsto_paramADPBetaForwardOp_of_tendsto_toWeakSpace`), existence of $W^{1,p}(\Omega)$ minimizers is proved for $1 < p < \infty$ and $0 < \beta$ (`Papers.arxiv_2205_06493.exists_isParamADPBetaSolution`), and strong subsequence stability in $W^{1,2}(\Omega)$ (Theorem 3.11) is proved under explicit bounded Lipschitz regularity of $\Omega$ and $0 < \alpha, 0 < \beta, 0 < m$ (`Papers.arxiv_2205_06493.stability_isParamADPBetaSolution`, all in `PropertiesADPBeta.lean`).

## Source & Attribution

- **Title**: *Regularization Theory of the Analytic Deep Prior Approach*
- **Author(s)**: Clemens Arndt
- **Copyright**: Copyright © 2022 Clemens Arndt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.06493 (`arXiv:2205.06493v2`); DOI: https://doi.org/10.1088/1361-6420/ac9011; Inverse Problems 38 115005 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical definitions, assumptions, lemmas, theorems, remarks, and appendix proofs in Sections 2, 3, and Appendix A of `main_v2.tex` (`arXiv:2205.06493v2`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Scope boundary (Section 4 numerical experiments)**: Section 4 (*Numerical Computations*, `main_v2.tex` lines 459–580) presents heuristic gradient-descent pseudocode (Algorithms 1–2) and empirical reconstruction plots on discretized 1D integration and Gaussian deconvolution examples (`Figures 2–4`) rather than formal mathematical propositions or theorems; those numerical experiments are outside the formal theorem scope.
- **Formalization notes**: Five minor hypothesis omissions in the source statements are documented with compiling counterexamples and sharp amended hypotheses in `## Formalization Notes`.

## Module Map

- **Reusable library module**:
  - [`PaperLib/Analysis/InnerProductSpace/ERealTikhonov.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InnerProductSpace/ERealTikhonov.lean): extended-real Hilbert-space Tikhonov functional, elementary Fermat subdifferential rule, strong convexity and Looney minimizing-sequence convergence, joint continuity of the unique inner minimizer, scalar Ivanov–Tikhonov equivalence (Vasin's theorem), and set-valued extended-real Bregman distance bounds under adjoint source conditions.
- **Paper formalization (`Papers.arxiv_2205_06493`)**:
  - [`Papers/arxiv_2205_06493.lean`](Papers/arxiv_2205_06493/): top-level umbrella importing all paper modules.
  - [`Papers/arxiv_2205_06493/Basic.lean`](Papers/arxiv_2205_06493/Basic.lean): dual constraint functional $\tilde{R}(x) = \inf_{v \in \partial R(x)} \langle v, x \rangle$, candidate set $U_{\alpha R}$, side-constraint set, bilevel ADP (`IsADPSolution`) and regularized `ADP-β` (`IsADPBetaSolution`) predicates, and operator-norm continuity of $B \mapsto x(B)$ (Theorem 2.3).
  - [`Papers/arxiv_2205_06493/Equivalence.lean`](Papers/arxiv_2205_06493/Equivalence.lean): constructive rank-one operator realization (Lemma 3.1), necessary subdifferential side constraint (Lemma 3.2), equivalence of ADP with constrained variational regularization (Theorem 3.3), specialization to $R(x) = \frac{1}{2}\|x\|^2$ via Ivanov and Vasin–Tikhonov equivalences (Remark 3.4), and the two-dimensional non-convex feasible-set counterexample (Remark 3.5).
  - [`Papers/arxiv_2205_06493/PropertiesADP.lean`](Papers/arxiv_2205_06493/PropertiesADP.lean): comparison $\tilde{\alpha} \le \alpha_{\mathrm{ADP}}$ and singular-vector characterization at equality (Lemma 3.6), norm coercivity and sublevel characterization of $\tilde{R}$, existence of ADP solutions (Remark 3.7), strong norm stability via reflexivity and Kadec–Klee (Theorem 3.8), and $\tilde{R}$-Tikhonov/Bregman convergence (Remark 3.9).
  - [`Papers/arxiv_2205_06493/PropertiesADPBeta.lean`](Papers/arxiv_2205_06493/PropertiesADPBeta.lean): $W^{1,p}(\Omega)$-parametrized `ADP-β` formulation, weak-to-strong continuity of the outer forward operator via Rellich–Kondrachov compactness and Dunford–Pettis, existence of parametrized `ADP-β` solutions for $1 < p < \infty$ and $\beta > 0$ (Remark 3.10), strong subsequence stability in $W^{1,2}(\Omega)$ via Kadec–Klee (Theorem 3.11), and linear $O(\delta)$ Bregman convergence rate under the adjoint source condition $A^* w \in \partial R(x^\dagger)$ (Theorem 3.12).
  - [`Papers/arxiv_2205_06493/Errata.lean`](Papers/arxiv_2205_06493/Errata.lean): compiling genuine-carrier counterexamples illustrating the additional standing hypotheses documented in `## Formalization Notes`.
