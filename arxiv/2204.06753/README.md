# Rationality of Meromorphic Functions Between Real Algebraic Sets in the Plane

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of every compiled definition, lemma, proposition, theorem, corollary,
and example in Tuen-Wai Ng and Xiao Yao, *Rationality of meromorphic functions between real
algebraic sets in the plane*, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms or megatheorems.

## Formalization Notes

Source: Tuen-Wai Ng and Xiao Yao, *Rationality of meromorphic functions between real algebraic
sets in the plane*, `arXiv:2204.06753` (`arxiv_version.tex`,
compiled lines 1–451).

### Formalization notes

None. Every compiled theorem, proposition, lemma, corollary, and example in `arxiv_version.tex`
holds as stated under the paper's explicit standing irreducibility convention for planar real
algebraic curves (Section 1, line 98: *"we shall always assume that $A$ is irreducible"*).

### Proof-Level Formalization Notes

The following minor proof-step details in Section 2 of `arxiv_version.tex` were tightened during
formalization without modifying any theorem statement:

1. **Theorem 1.1, Blaschke quotient step (lines 216–217)**: From $z = b_1 \circ q$ where $b_1$ is
   a quotient of finite Blaschke products and $q$ is a Möbius transformation preserving
   $\mathbb{S}^1$, either $q$ itself is a degree-1 finite Blaschke product (preserving the open
   unit disc $\mathbb{D}$) or $1/q$ is a degree-1 finite Blaschke product (swapping $\mathbb{D}$
   and $\widehat{\mathbb{C}} \setminus \overline{\mathbb{D}}$, e.g. $q(z) = 1/z$, $b_1(w) = 1/w$).
   In both cases precomposing a quotient of finite Blaschke products $b_2$ with $q$ yields a
   quotient of finite Blaschke products (`Complex.isBlaschkeQuotientRatFunc_comp_of_unitCircle_mobius`).

2. **Theorem 1.3, branch transfer and exterior Puiseux domain (lines 258–272)**:
   - On an irreducible real algebraic curve $\mathcal{C}$ of degree $\ge 2$ in $\overline{z}$, a
     local Schwarz branch $S_A$ along $A$ and the global branch $S_{\mathcal{C}}$ satisfying
     condition (1.1) on $\mathbb{C} \setminus \gamma$ can lie on different sheets over
     $\mathbb{C} \setminus \gamma$. Connectedness of the smooth complex algebraic curve
     `Complex.isConnected_smoothAlgebraicCurve` (proved via symmetric polynomials, polynomial root
     bounds, and Gauss's lemma) transfers the Davis–Pollak algebraic relation across all sheets by
     monodromy (`Complex.algebraic_relation_on_branch_of_local`).
   - Passing to the exterior Puiseux uniformization $H(\zeta)$ on the full punctured neighborhood
     $\{\zeta \in \mathbb{C} : R < \|\zeta\|\}$ (`Complex.exists_puiseux_exterior_of_algebraic_branch`)
     avoids excluding $F(\gamma)$ (written for $f(\gamma)$ on line 263) when applying the Little
     Picard theorem.
   - In the regular-point case at $\overline{c}$ (line 272), the linear factor
     $v - \overline{f(\overline{c})}$ dividing irreducible $Q(u, v)$ may have constant cofactor
     $Q'$; this is ruled out directly because $G(\zeta) \equiv \overline{f(\overline{c})}$ on an
     exterior disc forces $f$ to be constant via the open mapping theorem applied to non-constant
     $H$.

3. **Theorem 1.6, translation-invariant half-plane (lines 294–320)**:
   - Rather than shifting an arbitrary slit $\gamma$ by $n_1 \omega_1$ and $n_2 \omega_1$, the
     formalization constructs an analytic branch $S_A$ on a branch-free open half-plane
     $H = \{z \in \mathbb{C} : \mathrm{Im}(z / \omega_1) < M\}$ invariant under translation
     by $\mathbb{Z}\omega_1$ (`Complex.exists_algebraic_branch_on_halfPlane`). Once the counting
     argument yields $S_A(z + T) = S_A(z) + c$ on $H$, evaluating $Q(z_1 + t T, S_A(z_1) + t c) = 0$
     at all $t \in \mathbb{N}$ directly implies $(w - a z - b) \mid Q(z, w)$ and hence
     $S_A(z) = a z + b$ on $\mathbb{C}$.

## Source & Attribution

- **Title**: *Rationality of meromorphic functions between real algebraic sets in the plane*
- **Author(s)**: Tuen-Wai Ng, Xiao Yao
- **Copyright**: Copyright © 2022 Tuen-Wai Ng, Xiao Yao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.06753 (`arXiv:2204.06753v1`); DOI: https://doi.org/10.1090/proc/16109; Proceedings of the American Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: Compiled TeX from `arxiv_version.tex`
  (`arXiv:2204.06753`, stopping at `\end{document}` on line 451; journal publication in
  *Proceedings of the American Mathematical Society*, DOI `10.1090/proc/16109`).

## Paper-to-Lean Correspondence

All paper declarations live inside `namespace Papers.arxiv_2204_06753` and are re-exported via
`Papers/arxiv_2204_06753.lean`.

| Compiled Source Item (`arxiv_version.tex`) | Module | Lean Declaration(s) |
|:--- |:--- |:--- |
| Definition of Schwarz function (L117–121) | `Defs.lean` | `IsSchwarzFunctionOn`, `exists_local_schwarzFunctionOn`, `eqOn_of_isSchwarzFunctionOn` |
| Condition (1.1) (`\label{condition a}`, L146–149) | `Defs.lean` | `HasFiniteSchwarzLimitAtInfty` |
| Class $W$ definition (L168–171) | `Defs.lean` | `IsEllipticFunction`, `IsRationalOfExp`, `IsInClassW`, `IsTranscendentalMeromorphic` |
| Theorem 1.1 (`\label{thm-circle-case}`, L105–107) | `CircleCase.lean` | `thm_circle_case_rational`, `thm_circle_case_blaschke`, `thm_circle_case` |
| Example 1.2 (`\label{C-0}`, L111–113) | `Examples.lean` | `exampleF1`, `exampleF2`, `example_C0` |
| Explicit circle & line Schwarz functions (L123–124) | `Examples.lean` | `circlePoly`, `circleSchwarz`, `isSchwarzFunctionOn_circleSchwarz`, `hasFiniteSchwarzLimitAtInfty_circlePoly`, `isSchwarzFunctionOn_lineThroughSchwarz` |
| Theorem 1.3 (`\label{general curve}`, L144–151) | `GeneralCurve.lean` | `thm_general_curve` |
| Example 1.4: Rose curves $R_{2m}$ (L152–159) | `Examples.lean` | `roseCurvePoly`, `mem_realPolyZeroLocus_roseCurvePoly_polar`, `eval_complexifyRealPoly_roseCurvePoly_of_root`, `hasFiniteSchwarzLimitAtInfty_roseCurvePoly`, `irreducible_roseCurvePoly_one` |
| Example 1.5 (`\label{exp}`, L164–166) | `Examples.lean` | `not_hasFiniteSchwarzLimitAtInfty_realAxisPoly`, `example_exp_realAxis`, `weierstrassP_conj_of_real_invariants`, `weierstrassP_maps_realAxis_of_real_invariants`, `example_weierstrassP_realAxis` |
| Theorem 1.6 (`\label{T3}`, L175–177) | `ClassW.lean` | `thm_class_W` |
| Unit-circle corollary of Theorem 1.6 (L179) | `ClassW.lean` | `not_mapsTo_realAlgebraicCurve_of_classW_unitCircle` |
| Lemma 2.1 (`\label{lemma-key}`, L196–198) | `CircleCase.lean` | `lemma_key_polynomial_root_bound` |
| Lemma 2.2 (`\cite{PS-2020}`, L210–214) | `CircleCase.lean` | `lemma_pakovich_shparlinski` |
| Proposition 1 (`\label{prop-classification}`, L223–225) | `GeneralCurve.lean` | `prop_classification_algebraic`, `prop_classification_coincidence_on_domain`, `prop_classification_coincidence` |

## Supporting Reusable Library Modules

The paper formalization relies on reusable complex-analysis foundations under
`PaperLib/Analysis/Complex/`:

- `PaperLib.Analysis.Complex.PolynomialRootBounds`: Cauchy–Fujiwara / Rahman–Schmeisser root
  bounds and meromorphy-at-infinity rationality criteria.
- `PaperLib.Analysis.Complex.PicardTheorem.{ModularCover,Basic}`: Little and Great Picard
  theorems via the modular $j$-invariant covering of $\mathbb{C} \setminus \{0, 1728\}$.
- `PaperLib.Analysis.Complex.AlgebraicSchwarzFunction.{Basic,SlitContinuation,DavisPollak,PuiseuxAtInfinity,Monodromy}`:
  Wirtinger complexification of planar real algebraic curves, local Schwarz functions and the
  Davis–Pollak reflection law, slit continuation, exterior Puiseux uniformization at infinity, and
  monodromy connectedness of smooth complex algebraic curves.
- `PaperLib.Analysis.Complex.UnimodularLevelCurves.{BlaschkeQuotient,PakovichShparlinski}`:
  characterization of quotients of finite Blaschke products, Möbius classification of rational
  Schwarz functions, and Pakovich–Shparlinski's theorem on unimodular level curves.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2204_06753'
```
