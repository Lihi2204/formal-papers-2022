# Formalization of `arXiv:2206.12003v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nina Smeenk's thesis *Geometry of the discrete time Euler top and related
3-dimensional birational maps* (`arXiv:2206.12003v1`, compiled source:
`Masterarbeit.tex`).

## Source & Attribution

- **Title**: *Geometry of the discrete time Euler top and related 3-dimensional birational maps*
- **Author(s)**: Nina Smeenk
- **Copyright**: Copyright © 2022 Nina Smeenk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.12003 (`arXiv:2206.12003v1`); arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

- **Formalized scope**: All compiled definitions, constructions, lemmas, propositions, theorems,
  and corollaries in Sections 2, 3, and 4 of `Masterarbeit.tex`
  (`arXiv:2206.12003v1`), including the geometric hyperboloid–cylinder involutions, complex
  elliptic curve involutions and coplanarity, real involution factorizations, the square-root map
  of the Hirota–Kimura discrete time Euler top, and all four rational/birational specializations.
  (Commented-out draft blocks and visual Blender/`pyddglab` rendering descriptions or Mathematica
  calculation remarks are excluded from the compiled mathematical statements; all algebraic
  identities verified numerically/symbolically in the thesis are proved symbolically in Lean 4.)
- **Canonical carriers**: $\mathbb{R}^3$ and $\mathbb{C}^3$ are modeled as `Fin 3 → ℝ` and
  `Fin 3 → ℂ` (with `Matrix.crossProduct`, `Matrix.det`, and `LinearMap.BilinForm ℝ (Fin 4 → ℝ)`),
  and real Jacobi elliptic functions and complete elliptic integrals reuse
  `TauCeti.Real.{jacobiSn,jacobiCn,jacobiDn,legendreF,legendreK}` from
  `TauCeti.Analysis.SpecialFunctions.JacobiElliptic.{Basic,Addition}`.
- **Non-vacuity**: Concrete non-degenerate parameter and phase-space witnesses jointly satisfying
  all standing and local hypotheses in both Case (a) (`F_2 > 1`) and Case (b) (`F_2 < 1`) are
  established in `nonvacuity_case_a_and_b` (`PencilRulings.lean`) and
  `nonvacuity_thm_real_involution` (`RealInvolutions.lean`).

## Supporting Modules (`PaperLib/`)

Three reusable paper-independent modules were added to `PaperLib` to extend `TauCeti`'s real
Jacobi elliptic API and develop the complex theory via Jacobi's imaginary transformation:

| Module | Namespace | Mathematical Contents |
| --- | --- | --- |
| `PaperLib/Analysis/SpecialFunctions/JacobiElliptic/Identities.lean` | `JacobiElliptic` | Quarter-period shifts (`±K`), subtraction and symmetric bilinear identities, double/half-argument formulas, zeros, signs, monotonicity, period injectivity, and two-term linear shift characterization (`jacobi_linear_shift_iff_of_all`). |
| `PaperLib/Analysis/SpecialFunctions/JacobiElliptic/ImaginaryTransformExt.lean` | `JacobiElliptic` | Complex `complexSn`, `complexCn`, `complexDn` via Jacobi's imaginary transformation (`complexDen`, `IsComplexPole`), real restriction, parity, pole lattice `2 m K + (2 n + 1) K' i`, double periodicity, reflection shifts, complex Pythagorean relations, and holomorphy / complex ODE system (`hasDerivAt_complex{Sn,Cn,Dn}`). |
| `PaperLib/Analysis/SpecialFunctions/JacobiElliptic/ComplexAddition.lean` | `Complex`, `JacobiElliptic` | Identity principle from `ℝ` off closed countable sets (`Complex.eq_zero_of_differentiableOn_compl_countable_of_real`), complex addition theorems (`complex{Sn,Cn,Dn}_add`), period-lattice injectivity (`complexSn_cn_dn_eq_iff`), and 4-point coplanarity determinant (`det_complex_four_point_eq_zero`). |

## Paper Modules (`Papers/arxiv-2206.12003/`)

All declarations live strictly in `namespace Papers.arxiv_2206_12003` and are re-exported from
`Papers/arxiv-2206.12003.lean`.

| Module | Source Section | Key Declarations & Results |
| --- | --- | --- |
| `DiscreteEulerTop.lean` | §2 preamble | `continuousEulerTopRHS`, `deltaParam`, `IsDETStep`, `detDenom`, `detFactor`, `discreteEulerTop`, conserved quantities `conservedF{1,2,3}`, cylinders `cylinder{1,2,3}`, `quadric`, `homogLift`, `quadricBilin`, pencil `pencil{A,B,C,D}`, `pencilQuadric`, `HasStandardSigns`, `conservedF_bounds_of_standardSigns`. |
| `EllipticSolutions.lean` | §2.1 (`Sec:case_a`) | `amp{A,B}{1,2,3}`, `mod{A,B}`, `param{A,B}`, `IsParam{A,B}Sq`, surjectivity onto `C_1 ∩ C_3`, sampling periodicity (`param{A,B}_sampling_periodic_iff`), `ellipticStep{A,B}` (`Prop:nu`), `halfStep_identities_{a,b}`, `discreteEulerTop_{,iterate_}param{A,B}`, reversed orientation (`param{A,B}_neg_not_and_discreteEulerTop`), and `printed_sampling_periodic_counterexample`. |
| `PencilRulings.lean` | §2.2 (`Sec:geometric_maps`) | `lambda{A,B}`, `tau{A,B}`, tangent-plane orthogonality, `thm_lamda_i_{a,b}` (`Thm:lamda_i`), `pencil_degenerate_cases`, `HasOppositeSigns`, `pencil_signs_{a,b}` (`lemma:signs`), `pencilS`, `nonvacuity_case_a_and_b`, and `printed_{lamdaeq_sign,linear_shift}_counterexample`. |
| `ComplexInvolutions.lean` | §3 (`Sec:complex`) | `fundamentalDomain`, `ofRealVec`, `complexParam{A,B}`, `complexCurve{A,B}`, `complexInv{A,B}`, involutivity on `ℭ`, real slices, `complexInv{A,B}_comp_eq_discreteEulerTop`, `det_complexParam{A,B}_four_point_eq_zero`, repaired real coplanarity `det_param{A,B}_four_point_coplanar_eq_zero`, and `printed_coplanarity_counterexample`. |
| `HyperboloidInvolution.lean` | §4.1 (`Sec:geo_background`) | `IsGeneratingDir`, `dirVec`, `dirVec1`, `dirVec2`, `hypDir`, `genCylinder`, `stepParam`, `hypCylInvolution`, `hypCylInvolution1`, `hypCylInvolution2`, involutivity, and `dirVec_vanishes_on_hyperboloid_example`. |
| `RealInvolutions.lean` | §4.2 (`Sec:real_inv`) | `realInvA`, `realInvB` (using `dirVec1` in Case (b)), invariance and involutivity on `H_i ∩ C_2`, coincidence with `τ^σ_{±ν_i}`, `thm_real_involution_{a,b}_param`, `thm_real_involution_{a,b}` (`Thm:real_involution`), and `nonvacuity_thm_real_involution`. |
| `SquareRootMap.lean` | §4.3 (`Sec:sqrt`) | Collinearity characterization of `hypCylInvolution{,1}`, `lamHalfA`, repaired `lamHalfB`, `sqrtDET` (`φ(·, δ)`), `invHalfA`, `invHalfB`, conservation of `F_1, F_2, F_3`, involutivity, `sqrtDET_comp_self`, `invHalf{A_neg_comp,B_comp_neg}`, and `printed_lamHalfB_counterexample`. |
| `SquareRootHyperboloid.lean` | §4.3 (`Sec:sqrt`) | Hyperboloid–cylinder identifications `hypCylInvolution_lamHalfA_{pos,neg}` and `hypCylInvolution1_lamHalfB_{pos,neg}`. |
| `BirationalZeroNu.lean` | §4.4.1–4.4.2 | `invZero{A,B}`, `lamNu{A,B}`, `invNuA`, repaired `invNuB`, hyperboloid/cylinder generator identifications, factorizations of `discreteEulerTop`, and `printed_invNuB_counterexample`. |
| `BirationalTwoK.lean` | §4.4.3–4.4.4 | `lamTwoK`, `invTwoK`, `lamNuSubTwoK`, `invNuSubTwoK{A,B}`, cone/hyperboloid identifications, and factorizations of `discreteEulerTop`. |

## Formalization Notes

Seven localized formula or hypothesis discrepancies in `arXiv:2206.12003v1`
(`Masterarbeit.tex`) were identified, verified with explicit
counterexamples on genuine canonical parameters and phase-space points under standard Lean axioms,
and resolved with sharp repairs so that all downstream theorems of the thesis remain intact:

1. **Uniform sampling periodicity condition (§2.1, `Masterarbeit.tex:328`, `arXiv:2206.12003v1`)**:
   Following the uniformly sampled sequences $n \mapsto v^\sigma_\pm(u_0 + n\nu)$, line 328 states:
   *"Note that this becomes periodic iff $N \nu = 4K_\sigma - u_0$ for some $N \in \mathbb{Z}$."*
   Because $v^\sigma_\pm$ is $4K_\sigma$-periodic and injective on $[0, 4K_\sigma)$,
   $v^\sigma_\pm(u_0 + (n + N)\nu) = v^\sigma_\pm(u_0 + n\nu)$ holds for all $n \in \mathbb{Z}$ iff
   $N\nu = 4mK_\sigma$ for some $m \in \mathbb{Z}$, independent of $u_0$. Setting
   $N\nu = 4K_\sigma - u_0$ is neither sufficient (e.g., $u_0 = (4 - \sqrt{2})K_a$,
   $\nu = \sqrt{2}K_a$, $N = 1$) nor necessary (e.g., $u_0 = \sqrt{2}K_a$, $\nu = 4K_a$, $N = 1$).
   Verified by `Papers.arxiv_2206_12003.printed_sampling_periodic_counterexample` and repaired in
   `Papers.arxiv_2206_12003.paramA_sampling_periodic_iff` and
   `Papers.arxiv_2206_12003.paramB_sampling_periodic_iff` (`EllipticSolutions.lean`).

2. **Sign of $\mathrm{sn}(u_0)\mathrm{sn}(-u_0 - \nu_i)$ in the tangent-plane equations (§2.2, `Masterarbeit.tex:446, 451`, `arXiv:2206.12003v1`)**:
   Equations (14) (`Masterarbeit.tex:446`) and (15)
   (`Masterarbeit.tex:451`) print a plus sign in front of $\mathrm{sn}(u_0)\mathrm{sn}(-u_0 - \nu_i)$:
   $(1 - F_3^{-1} - \lambda_i(F_3 - 1))\mathrm{sn}(u_0)\mathrm{sn}(-u_0 - \nu_i)$ in Case (a) and
   $((1 - F_1) - \lambda_i F_3(1 - F_1))\mathrm{sn}(u_0)\mathrm{sn}(-u_0 - \nu_i)$ in Case (b).
   Because $v^\sigma_\pm$ and $v^\sigma_\mp$ carry opposite signs on their $\mathrm{sn}$ coordinates,
   evaluating $\langle (v^\sigma_\pm(u_0), 1)^{\mathsf{T}}, (v^\sigma_\mp(-u_0 - \nu_i), 1)^{\mathsf{T}} \rangle_{\mathcal{C}_1 + \lambda_i \mathcal{C}_3}$
   gives a minus sign in front of $\mathrm{sn}(u_0)\mathrm{sn}(-u_0 - \nu_i)$ (equivalently, a plus
   sign with $\mathrm{sn}(u_0)\mathrm{sn}(u_0 + \nu_i)$ via oddness of $\mathrm{sn}$). Verified by
   `Papers.arxiv_2206_12003.printed_lamdaeq_sign_counterexample` and repaired in
   `Papers.arxiv_2206_12003.quadricBilin_pencil_paramA_{expand,sub}` and
   `Papers.arxiv_2206_12003.quadricBilin_pencil_paramB_{expand,sub}` (`PencilRulings.lean`).

3. **Coefficient condition in the linear shift equivalence (§2.2, `Masterarbeit.tex:453`, `arXiv:2206.12003v1`)**:
   Citing Bobenko–Fair–Suris (2020, Lemma 8.4), line 453 asserts that for fixed $v$,
   $c_c \mathrm{cn}(u)\mathrm{cn}(u + v) + c_s \mathrm{sn}(u)\mathrm{sn}(u + v) + c_d \mathrm{dn}(u)\mathrm{dn}(u + v) + c_1 = 0$
   is equivalent to $c_c \mathrm{cn}(v) + c_d \mathrm{dn}(v) + c_1 = 0$ *"for
   $c_c, c_s, c_d, c_1 \in \mathbb{R}$"*, omitting the constraint on $c_s$ (e.g., $v = K(1/2)$,
   $c_c = 1$, $c_s = c_d = c_1 = 0$). Universal vanishing for all $u \in \mathbb{R}$ is equivalent
   to $c_c \mathrm{cn}(v) + c_d \mathrm{dn}(v) + c_1 = 0$ together with
   $c_s = c_c \mathrm{dn}(v) + c_d k^2 \mathrm{cn}(v)$ (which holds for the signed equations in Item 2).
   Verified by `Papers.arxiv_2206_12003.printed_linear_shift_counterexample` (`PencilRulings.lean`)
   and repaired in `JacobiElliptic.jacobi_linear_shift_iff_of_all`
   (`PaperLib/Analysis/SpecialFunctions/JacobiElliptic/Identities.lean`).

4. **Real four-point coplanarity quadruple (§3, Remark, `Masterarbeit.tex:690`, `arXiv:2206.12003v1`)**:
   Following $\det(\mathrm{cn}(z_j), \mathrm{sn}(z_j), \mathrm{dn}(z_j), 1)_{j=1}^4 = 0$ for
   $z_1 + z_2 + z_3 + z_4 = 0$, line 690 concludes that
   $v_+(u_0), v_-(u_0 + \nu_i), v_-(\tilde{u}_0), v_+(\tilde{u}_0 + \nu_i)$ are coplanar. Under
   $\varphi(u) = v^\sigma_+(u)$ and $\varphi(2iK'_\sigma - (u + 2K_\sigma)) = v^\sigma_-(-u)$, the
   complex preimages of the printed quadruple do not sum to zero modulo
   $4K_\sigma\mathbb{Z} + 4iK'_\sigma\mathbb{Z}$; at $u_0 = \tilde{u}_0 = 0$, $\nu_i = K_\sigma$,
   its $4 \times 4$ affine determinant is $4A_1 A_2 A_3 \neq 0$ in Case (a) and
   $-4B_1 B_2 B_3 \neq 0$ in Case (b). Verified by
   `Papers.arxiv_2206_12003.printed_coplanarity_counterexample`,
   `Papers.arxiv_2206_12003.det_printed_quadruple_paramA_eq`, and
   `Papers.arxiv_2206_12003.det_printed_quadruple_paramB_eq`; repaired for
   $(v^\sigma_{c_1}(u_0), v^\sigma_{\neg c_1}(-u_0 - \nu_i), v^\sigma_{c_2}(\tilde{u}_0), v^\sigma_{\neg c_2}(-\tilde{u}_0 + \nu_i))$
   in `Papers.arxiv_2206_12003.det_paramA_four_point_coplanar_eq_zero` and
   `Papers.arxiv_2206_12003.det_paramB_four_point_coplanar_eq_zero` (`ComplexInvolutions.lean`).

5. **Vanishing locus of the primary generating vector $d_\pm(X)$ (§4.1, `Masterarbeit.tex:713–736, 789–805`, `arXiv:2206.12003v1`)**:
   Propositions 4.1, 4.2, and 4.3 formulate the
   generating lines $v \mapsto X + v d_\pm(X)$ and involutions $\iota^\pm_{\mathcal{H},\mathcal{C}}$
   solely in terms of $d_\pm(X)$, whose third entry is $-AB(AX_1^2 + BX_2^2)$, stating the cyclic
   forms $d^{(1)}_\pm(X)$ and $d^{(2)}_\pm(X)$ only in a Remark (`Masterarbeit.tex:737–752`). When
   $AB < 0$ (which holds throughout Case (b)), points on $\mathcal{H}$ with $CX_3^2 + D = 0$
   satisfy $AX_1^2 + BX_2^2 = 0$ and $d_\pm(X) = 0$ for one root choice $S$, whereas $d^{(1)}_\pm(X)$
   is globally non-vanishing whenever $BC > 0$ and $AD > 0$ (which holds throughout Case (b)) and
   is collinear with $d_\pm(X)$ wherever both are nonzero. Verified by
   `Papers.arxiv_2206_12003.dirVec_vanishes_on_hyperboloid_example`
   (`HyperboloidInvolution.lean`) and resolved globally in Case (b) via `dirVec1` and
   `hypCylInvolution1` (`realInvB` in `RealInvolutions.lean`, plus `SquareRootHyperboloid.lean`,
   `BirationalZeroNu.lean`, and `BirationalTwoK.lean`).

6. **Sign in Case (b) pencil parameter $\lambda$ and hyperboloid coefficients at $\nu_i = \nu / 2$ (§4.3, `Masterarbeit.tex:1122, 1134–1135`, `arXiv:2206.12003v1`)**:
   Line 1122 prints $\lambda = \frac{1 - F_1}{1 - F_3}\frac{\sqrt{F_3^{-1}} - 1}{\sqrt{F_1} + 1} = \frac{1 + \sqrt{F_1}}{\sqrt{F_3}(1 + \sqrt{F_3})}$
   in Case (b), and lines 1134–1135 carry the corresponding signs in $\mathcal{A}, \mathcal{B}, \mathcal{D}$.
   Canceling $1 + \sqrt{F_1}$ against $1 - F_1 = (1 - \sqrt{F_1})(1 + \sqrt{F_1})$ yields
   $\lambda = \frac{1 - \sqrt{F_1}}{\sqrt{F_3}(1 + \sqrt{F_3})}$,
   $\mathcal{A} = \frac{1 - \sqrt{F_1}}{\sqrt{F_3}(1 + \sqrt{F_3})}\delta_2\delta_3$,
   $\mathcal{B} = \frac{1 + \sqrt{F_2}}{\sqrt{F_2}(1 + \sqrt{F_3})}\delta_1\delta_3 > 0$,
   $\mathcal{C} = -F_1\delta_1\delta_2$, and
   $\mathcal{D} = -\sqrt{F_1}(1 - \sqrt{F_1})(1 + \sqrt{F_2}) < 0$. Verified by
   `Papers.arxiv_2206_12003.printed_lamHalfB_counterexample` and repaired in
   `Papers.arxiv_2206_12003.lamHalfB`, `Papers.arxiv_2206_12003.pencil_lamHalfB_coeffs`, and
   `Papers.arxiv_2206_12003.sqrt_prod_lamHalfB` (`SquareRootMap.lean`).

7. **Sign of $\delta$ in Case (b) $\iota^b_{(\nu, \pm\delta)}$ and subscript misprint (§4.4.2, `Masterarbeit.tex:1269–1276`, `arXiv:2206.12003v1`)**:
   Lines 1269–1274 define $\iota^b_{(\nu, \pm\delta)}(x) = (-f(x, \pm\delta)_1, f(x, \pm\delta)_2, f(x, \pm\delta)_3)$,
   and line 1276 prints $\iota^b_{(\nu, \delta)} \circ \iota^b_{(0, \pm\delta)} = \iota^b_{(\nu \pm \delta,)} \circ \iota^b_{(\nu, -\delta)} = f(\cdot, \delta)$.
   Evaluating the Case (b) hyperboloid–cylinder involution at $\nu_i = \nu$ with
   $+\sqrt{\mathcal{A}\mathcal{B}\mathcal{C}\mathcal{D}}$ gives
   $\iota^b_{(\nu, \pm\delta)}(x) = (-f(x, \mp\delta)_1, f(x, \mp\delta)_2, f(x, \mp\delta)_3)$
   (with $\mp\delta$ on the right-hand side), and line 1276 has a subscript misprint
   $\iota^b_{(\nu \pm \delta,)}$ for $\iota^b_{(0, \pm\delta)}$. Verified by
   `Papers.arxiv_2206_12003.printed_invNuB_counterexample` and repaired in
   `Papers.arxiv_2206_12003.invNuB`, `Papers.arxiv_2206_12003.invNuB_comp_invZeroB`, and
   `Papers.arxiv_2206_12003.invZeroB_comp_invNuB_neg` (`BirationalZeroNu.lean`).
