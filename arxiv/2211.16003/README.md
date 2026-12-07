# Formalization of `arXiv:2211.16003`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Weili Meng and Chao Zhang, *Asymptotic mean value properties for the elliptic and parabolic double phase equations* (`arXiv:2211.16003`, NoDEA 2023, DOI `10.1007/s00030-023-00884-6`).

## Source & Attribution

- **Title**: *Asymptotic mean value properties for the elliptic and parabolic double phase equations*
- **Author(s)**: Weili Meng, Chao Zhang
- **Copyright**: Copyright © 2023 Weili Meng, Chao Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16003 (`arXiv:2211.16003v1`); DOI: https://doi.org/10.1007/s00030-023-00884-6; NoDEA Nonlinear Differential Equations and Applications (Rank #174)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, theorems, corollaries, non-vacuity witnesses, and parabolic boundary-case analyses from `main.tex` (`arXiv:2211.16003`) are formalized strictly inside `namespace Papers.arxiv_2211_16003` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Results build directly on canonical `EuclideanSpace ℝ (Fin N)`, `TauCeti.PDE.StrictTouchesFromBelowOn`/`StrictTouchesFromAboveOn` semijets, `TauCeti.hessianOperator`, `InnerProductSpace.laplacian`, `EllipticPDE.normalizedInfinityLaplacian`, `TauCeti.PDE.pLaplaceVec`, `TauCeti.PDE.symmMinEigenvalue`/`symmMaxEigenvalue`, spherical/ball averages (`TauCeti.ballAverage`) in `TauCeti`, and measurable selection in `PaperLib`.

No new `PaperLib` modules or megatheorems were needed. The narrative remarks on $p = \infty$ (`main.tex:431-433`, `main.tex:682-684`, citing Manfredi–Parviainen–Rossi) are historical commentary without proof claims in `main.tex` and are noted in docstring correspondence.

## Formalization Notes

Two minor mathematical refinements in Section 4 of `main.tex` (`arXiv:2211.16003`) are analyzed with explicit planar counterexamples in [ParabolicCounterexamples.lean](Papers/arxiv_2211_16003/ParabolicCounterexamples.lean) and sharp paired repairs in [Defs.lean](Papers/arxiv_2211_16003/Defs.lean), [ParabolicReduction.lean](Papers/arxiv_2211_16003/ParabolicReduction.lean), and [ParabolicMain.lean](Papers/arxiv_2211_16003/ParabolicMain.lean):

1. **Equal exponents $p = q$ with $a(x, t) > 0$** (`main.tex:148-168`, ; `main.tex:507-520`, ; `main.tex:524-542`, ; `main.tex:645`):
   - *Source formulation*: Definition 4.1, Lemma 4.2, and Theorem 1.4 are stated for $1 < p \le q < \infty$ with the $\nabla_x \phi(x, t) = 0$ branch written as $\phi_t \ge \lambda_{\min}((p - 2) D^2_x \phi) + \Delta_x \phi$ (and reversed with $\lambda_{\max}$), without the factor $(1 + a(x, t))$, and line 645 assumes $M_\phi(x, t) = 0$ and $A_\phi(x, t) = N + p$ when $\nabla_x \phi = 0, D^2_x \phi = 0$. When $p = q$ and $a(x, t) > 0$, $|\nabla_x \phi|^{q - p} = 1$ does not vanish as $\nabla_x \phi \to 0$, so the $\nabla_x \phi \neq 0$ operator approaches $(1 + a(x, t))(\lambda_{\min/\max}((p - 2) D^2_x \phi) + \Delta_x \phi)$.
   - *Counterexample*: `Papers.arxiv_2211_16003.parabolic_equalExponents_counterexample` ([ParabolicCounterexamples.lean](Papers/arxiv_2211_16003/ParabolicCounterexamples.lean)) verifies under all standing hypotheses ($N = 2$, open connected bounded $\Omega = B_1(0) \subset \mathbb{R}^2$, $T = 2$, $p = q = 2$, $a \equiv 1$, smooth $u(x, t) = \|x\|^2 + 8t$) that $u$ satisfies the reduced viscosity formulation `IsReducedParabolicDoublePhaseViscositySolution`, the $(1 + a)$-repaired viscosity formulation `IsRepairedParabolicDoublePhaseViscositySolution`, and `SatisfiesParabolicAMVP`, while failing the literal `IsParabolicDoublePhaseViscositySolution` at $(0, 1)$ against $\phi(y, s) = \|y\|^2 + 8s + \|y\|^4 + (s - 1)^2$ ($\phi_t(0, 1) = 8 \not\le 4$).
   - *Sharp domain and paired repair*: `isParabolicDoublePhaseViscositySolution_iff_reduced_of_pq_or_zero` ([ParabolicReduction.lean](Papers/arxiv_2211_16003/ParabolicReduction.lean)) and `isParabolicDoublePhaseViscositySolution_iff_amvp_of_pq_or_zero` ([ParabolicMain.lean](Papers/arxiv_2211_16003/ParabolicMain.lean)) prove literal Lemma 4.2 and Theorem 1.4 under the sharp condition $p < q \lor (\forall z \in \Omega_T, a(z) = 0)$ (plus strict-$p < q$ versions `isParabolicDoublePhaseViscositySolution_iff_reduced` and `isParabolicDoublePhaseViscositySolution_iff_amvp`). On the full intended range $1 < p \le q$ and $a \ge 0$, `isReducedParabolicDoublePhaseViscositySolution_iff_amvp` proves the reduced characterization, and `IsRepairedParabolicDoublePhaseViscositySolution` ([Defs.lean](Papers/arxiv_2211_16003/Defs.lean)) restores the $(1 + a(x, t))$ factor at $\nabla_x \phi = 0$ when $p = q$, yielding full-domain `isRepairedParabolicDoublePhaseViscositySolution_iff_reduced` and `isRepairedParabolicDoublePhaseViscositySolution_iff_amvp`.

2. **Stationary points in the parabolic asymptotic mean value formulation** (`main.tex:544`, `main.tex:645`):
   - *Source formulation*: `main.tex:544` omits an explicit parabolic mean value definition and states that $\nabla_x \phi(x, t) = 0$ is allowed, whereas the proof (`main.tex:645`, following Manfredi–Parviainen–Rossi) restricts stationary test functions to $\nabla_x \phi(x, t) = 0 \land D^2_x \phi(x, t) = 0$.
   - *Counterexample*: `Papers.arxiv_2211_16003.parabolic_unreducedAMVP_counterexample` ([ParabolicCounterexamples.lean](Papers/arxiv_2211_16003/ParabolicCounterexamples.lean)) shows for $N = 2$, $\Omega = B_1(0)$, $T = 2$, $p = 4$ (with both $q = 4$ and $q = 5$), $a \equiv 0$, and $u(x, t) = x_0^2 + 6t$ that $u$ satisfies the viscosity solution equations and reduced AMVP characterizations, while `SatisfiesUnreducedParabolicAMVP` fails at $(0, 1)$ against $\phi(y, s) = y_0^2 + 6s + \|y\|^4 + (s - 1)^2$.
   - *Resolution*: `SatisfiesParabolicAMVP` ([Defs.lean](Papers/arxiv_2211_16003/Defs.lean)) and `SatisfiesNormalizedParabolicPLaplaceAMVP` ([ParabolicMain.lean](Papers/arxiv_2211_16003/ParabolicMain.lean)) enforce $\nabla_x \phi = 0 \land D^2_x \phi = 0$ at stationary points, matching Lemma 4.2 and `main.tex:645`.

## Module Map

| File | Contents | Paper Correspondence |
| :--- | :--- | :--- |
| [../arxiv-2211.16003.lean](Papers/arxiv_2211_16003/) | Root export module importing all paper submodules | — |
| [Defs.lean](Papers/arxiv_2211_16003/Defs.lean) | Operators, flux operators, weights, viscosity notions, AMVP predicates | Sections 1–4 (, , , `\eqref{1-1}`–`\eqref{1-8}`) |
| [DivergenceExpansion.lean](Papers/arxiv_2211_16003/DivergenceExpansion.lean) | Algebraic/calculus expansions linking flux and second-order operators | Sections 2–3 (`\eqref{2-3}`, `\eqref{3-1}`, , , ) |
| [EllipticExtrema.lean](Papers/arxiv_2211_16003/EllipticExtrema.lean) | Closed-ball extrema bounds and asymptotic extremum direction | Section 2 (Lemmas 2.3–2.4) |
| [EllipticAsymptotics.lean](Papers/arxiv_2211_16003/EllipticAsymptotics.lean) | Ball mean and symmetric shift-difference expansions | Section 2 (Lemmas 2.5–2.6) |
| [EllipticMain.lean](Papers/arxiv_2211_16003/EllipticMain.lean) | Elliptic double phase, $p$-Laplace, variable-coefficient/exponent equivalences + planar non-vacuity | Sections 1, 3 (Theorem 1.1, Corollary 3.1, Corollary 3.3, Remark 3.4, Theorem 3.5) |
| [ParabolicOperators.lean](Papers/arxiv_2211_16003/ParabolicOperators.lean) | Negation symmetries, Rayleigh eigenvalue bounds, continuity, quartic penalization | Section 4 (operator prerequisites) |
| [ParabolicSelection.lean](Papers/arxiv_2211_16003/ParabolicSelection.lean) | Uniform parabolic Taylor remainder and measurable extremum selection | Section 4 (prerequisites for Lemmas 4.3–4.4) |
| [ParabolicAsymptotics.lean](Papers/arxiv_2211_16003/ParabolicAsymptotics.lean) | Parabolic extremum, space-time ball average, and shift-difference expansions | Section 4 (Lemmas 4.3–4.6) |
| [ParabolicReduction.lean](Papers/arxiv_2211_16003/ParabolicReduction.lean) | Stationary-Hessian reduction for $\nabla_x \phi = 0$ (literal sharp domain and $(1 + a)$-repaired full domain) | Section 4 (Lemma 4.2 under $C^{1,0}$ regularity) |
| [ParabolicMain.lean](Papers/arxiv_2211_16003/ParabolicMain.lean) | Parabolic lag existence, double phase (sharp & repaired), normalized $p$-Laplace equivalences + planar non-vacuity | Sections 1, 4 (Theorem 1.4, Corollary 4.7) |
| [ParabolicCounterexamples.lean](Papers/arxiv_2211_16003/ParabolicCounterexamples.lean) | Explicit planar counterexamples for equal exponents and unreduced parabolic AMVP | Sections 1, 4 (, , , lines 544, 645) |
