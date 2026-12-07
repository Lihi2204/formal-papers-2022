# Approximate Solutions for Dorodnitzyn's Gaseous Boundary Layer Limit Formula

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Carla V. Valencia-Negrete, *Approximate solutions for Dorodnitzyn's gaseous boundary layer limit formula* (`arXiv:2201.00282v1`).

## Formalization Notes

Source: Carla V. Valencia-Negrete, *Approximate solutions for Dorodnitzyn's gaseous boundary layer limit formula*, `arXiv:2201.00282v1` (`template.tex`).

The notes below record two mathematical statement discrepancies encountered while formalizing `arXiv:2201.00282v1`, together with their Lean counterexamples and amended statements. Routine physical domain hypotheses implicit in compressible boundary-layer theory (such as positive smooth density $\rho > 0$ and sub-maximum-enthalpy speed $u^2 < 2 i_0$ ensuring real positive $(1 - u^2 / (2 i_0))^{-6/25}$) are made explicit directly in theorem signatures without being treated as formalization notes.

---

### 1. Quartic Coefficient and Remainder Order in Lemma 2 (Eq. 3)

- **Source location**: `arXiv:2201.00282v1`, Section 3, Lemma 2 (Eq. 3, `template.tex:230-262`; compare also Section 1, `template.tex:117-119`).
- **Source statement**: For $|u| \ll 1$ and $i_0 > 0$, Eq. (3) writes
  $$\left[1 - \left(u^2 / 2 i_0\right)\right]^{-6/25} = 1 + \frac{6}{25}\cdot\frac{u^2}{2 i_0} + \frac{6}{25}\cdot\frac{u^4}{2(2 i_0)^2} + \frac{1}{2}\cdot\frac{6}{25}\cdot\frac{u^4}{(2 i_0)^2} + o(u^6).$$
- **Mathematical note**: Writing $\theta = -\frac{6}{25}\ln(1 - \frac{u^2}{2 i_0}) = \frac{6}{25}\frac{u^2}{2 i_0} + \frac{6}{25}\frac{u^4}{2(2 i_0)^2} + O(u^6)$ and expanding $\exp(\theta) = 1 + \theta + \frac{1}{2}\theta^2 + \cdots$, the quartic contribution from $\frac{1}{2}\theta^2$ carries the squared factor $\frac{1}{2}\left(\frac{6}{25}\right)^2 \frac{u^4}{(2 i_0)^2}$ rather than $\frac{1}{2}\cdot\frac{6}{25}\cdot\frac{u^4}{(2 i_0)^2}$. Consequently, the combined coefficient of $\frac{u^4}{(2 i_0)^2}$ is the binomial coefficient $\binom{6/25 + 1}{2} = \frac{6}{50} + \frac{18}{625} = \frac{93}{625}$ rather than $\frac{6}{25} = \frac{150}{625}$, leaving a nonzero fourth-order difference of $-\frac{57}{625 (2 i_0)^2} u^4$ as $u \to 0$. In addition, because the sixth-order Maclaurin term $\binom{6/25 + 2}{3}\frac{u^6}{(2 i_0)^3} = \frac{1736}{15625}\frac{u^6}{(2 i_0)^3}$ is nonzero, the fourth-degree Taylor polynomial has remainder $O(u^6) = o(u^5)$ as $u \to 0$, and $o(u^6)$ accuracy requires retaining the sixth-degree term (similarly, the second-degree truncation in Section 1 has remainder $O(u^4) = o(u^3)$).
- **Lean counterexamples** (`Papers/arxiv_2201_00282/Series.lean`):
  - `Papers.arxiv_2201_00282.tendsto_enthalpyFactor_sub_literalEq3Approx_div_pow_four`: for every $i_0 > 0$, the difference between $(1 - u^2 / (2 i_0))^{-6/25}$ and the literal polynomial in Eq. (3), divided by $u^4$, converges to $-\frac{57}{625} / (2 i_0)^2 \neq 0$ as $u \to 0$ (`u ≠ 0`).
  - `Papers.arxiv_2201_00282.not_isLittleO_enthalpyFactor_sub_literalEq3Approx_pow_four` and `Papers.arxiv_2201_00282.not_isLittleO_enthalpyFactor_sub_literalEq3Approx_pow_six`: refutes both $o(u^4)$ and $o(u^6)$ for the literal Eq. (3) expression for every $i_0 > 0$.
  - `Papers.arxiv_2201_00282.not_isLittleO_enthalpyFactor_sub_quarticApprox_pow_six`: shows that the exact fourth-degree Maclaurin polynomial does not have $o(u^6)$ remainder for any $i_0 > 0$.
- **Amended Lean statements** (`Papers/arxiv_2201_00282/Series.lean`):
  - `Papers.arxiv_2201_00282.hasSum_enthalpyFactor` and `Papers.arxiv_2201_00282.hasSum_enthalpyFactor_of_abs_lt_sqrt`: convergent binomial power-series expansion on $|u| < \sqrt{2 i_0}$.
  - `Papers.arxiv_2201_00282.isBigO_enthalpyFactor_sub_quarticApprox` and `Papers.arxiv_2201_00282.isLittleO_enthalpyFactor_sub_quarticApprox`: fourth-degree Maclaurin polynomial with coefficient $\frac{6}{25}\cdot\frac{1}{2} + \frac{1}{2}\left(\frac{6}{25}\right)^2 = \frac{93}{625}$ achieving $O(u^6)$ and $o(u^5)$ remainder as $u \to 0$.
  - `Papers.arxiv_2201_00282.isBigO_enthalpyFactor_sub_sexticApprox` and `Papers.arxiv_2201_00282.isLittleO_enthalpyFactor_sub_sexticApprox_pow_six`: sixth-degree Maclaurin polynomial achieving $O(u^8)$ and $o(u^6)$ remainder as $u \to 0$.

---

### 2. Sub-Enthalpy Existence Threshold and Asymptotic Expansion in Theorem 1

- **Source location**: `arXiv:2201.00282v1`, Section 3, Theorem 1 (`template.tex:282-317`; see also Abstract, `template.tex:79-80`).
- **Source statement**: Under the conditions of Lemma 1, Theorem 1 states that Eq. (2) ($\frac{\partial u}{\partial s} = c [1 - (u^2 / 2 i_0)]^{-6/25}$, i.e. $u'(z) = \delta c (1 - u(z)^2 / (2 i_0))^{-6/25}$ with $u(0) = 0$ for normalized height $z = s / \delta \in [0, 1]$) has a unique solution satisfying
  $$u(z) = \delta c \left[z + \frac{6}{25}\cdot\frac{1}{2 i_0}\cdot\frac{4 U^2}{3} z^4\right] + o(z^5).$$
- **Mathematical note**: Two refinements are needed for exactness on $z \in [0, 1]$:
  1. *Sharp small-velocity existence threshold on $[0, 1]$*: Separating variables gives $\Phi_{i_0}(u(z)) = \delta c z$, where $\Phi_{i_0}(u) = \int_0^u (1 - v^2 / (2 i_0))^{6/25}\,dv$ maps $[0, \sqrt{2 i_0})$ strictly monotonically onto $[0, M(i_0))$ with finite capacity $M(i_0) = \Phi_{i_0}(\sqrt{2 i_0}) > 0$. Thus a classical sub-enthalpy solution ($u(z)^2 < 2 i_0$) exists across all of $[0, 1]$ if and only if $\delta c < M(i_0)$ (formalizing the small-velocity regime $|u| \ll 1$; when $\delta c \ge M(i_0)$, $u$ reaches $\sqrt{2 i_0}$ at $z_* = M(i_0) / (\delta c) \le 1$ where $(1 - u^2 / (2 i_0))^{-6/25}$ diverges).
  2. *Degree and leading slope in the asymptotic expansion*: In the proof (`template.tex:304-315`), substituting Pohlhausen's incompressible profile $u_0(\tau) = 2 U \tau - 2 U \tau^3 + U \tau^4$ into $1 + \frac{6}{25}\frac{u_0(\tau)^2}{2 i_0} + O(\tau^4) = 1 + \frac{6}{25}\frac{4 U^2}{2 i_0}\tau^2 + O(\tau^4)$ and integrating from $0$ to $z$ yields the cubic term $\frac{4 U^2}{3} z^3$ (`Papers.arxiv_2201_00282.isLittleO_pohlhausen_picard_integral`), whereas `template.tex:286, 314` records the exponent as $z^4$. Furthermore, for the exact ODE solution of $u'(z) = \delta c (1 - u(z)^2 / (2 i_0))^{-6/25}$ with $u(0) = 0$, the initial slope is $u'(0) = \delta c$ (rather than $2 U$), so $u(\tau)^2 = (\delta c)^2 \tau^2 + O(\tau^4)$ and the true Maclaurin expansion around $z = 0$ is odd:
     $$u(z) = \delta c \left[z + \frac{6}{25}\cdot\frac{1}{2 i_0}\cdot\frac{(\delta c)^2}{3} z^3 + \frac{117}{3125}\cdot\frac{(\delta c)^4}{(2 i_0)^2} z^5\right] + O(z^7).$$
     Subtracting the printed quartic expression from the unique ODE solution leaves leading cubic term $\frac{(\delta c)^3}{25 i_0} z^3 \neq 0$ for all $i_0, \delta, c > 0$ and any $U \in \mathbb{R}$.
- **Lean counterexamples** (`Papers/arxiv_2201_00282/LimitSolution.lean`):
  - `Papers.arxiv_2201_00282.not_exists_isNormalizedLimitODESolution_of_le`: proves no classical sub-enthalpy solution exists on $[0, 1]$ when $\Phi_{i_0}(\sqrt{2 i_0}) \le \delta c$.
  - `Papers.arxiv_2201_00282.tendsto_sub_literalTheo1Approx_div_pow_three`, `Papers.arxiv_2201_00282.not_isLittleO_sub_literalTheo1Approx_pow_three`, and `Papers.arxiv_2201_00282.not_isLittleO_sub_literalTheo1Approx_pow_five`: proves for all $i_0, \delta, c > 0$ and $U \in \mathbb{R}$ that $(u(z) - u_{\mathrm{lit}}(z)) / z^3 \to (\delta c)^3 / (25 i_0) > 0$ as $z \to 0^+$, giving a counterexample to both $o(z^3)$ and $o(z^5)$ on $[0, 1]$.
  - `Papers.arxiv_2201_00282.exists_convex_parabolic_dorodnitzyn_boundary_layer_witness`: instantiates a concrete 2D compressible boundary layer on a nonempty bounded open convex parabolic domain $D$ ($L = 10$, $\delta_0 = 1/20$, $H = 1/10$) with smooth positive stratified density $\rho(x, y) = 1 + y$, $i_0 = c_1 = c = 1$, and positive sub-enthalpy free-stream speed $U = u_{\mathrm{norm}}(L/2, 1)$, satisfying all standing hypotheses of Definitions 1–2 and Lemma 1 while giving a counterexample to `Papers.arxiv_2201_00282.literalTheo1Approx` on every vertical fiber $x \in (0, L)$.
- **Amended Lean statements** (`Papers/arxiv_2201_00282/LimitSolution.lean` and `Series.lean`):
  - `Papers.arxiv_2201_00282.eqOn_of_isNormalizedLimitODESolution` and `Papers.arxiv_2201_00282.exists_isNormalizedLimitODESolution_iff`: global uniqueness on $[0, 1]$ and sharp existence equivalence $\delta c < \mathrm{enthalpyCapacity}\;i_0$.
  - `Papers.arxiv_2201_00282.isLittleO_sub_limitCubicApprox_nhdsWithin` ($o(z^4)$) and `Papers.arxiv_2201_00282.isLittleO_sub_limitQuinticApprox_nhdsWithin` / `Papers.arxiv_2201_00282.isLittleO_normalizedLimitSolution_sub_limitQuinticApprox` ($o(z^5)$, with $O(z^7)$ bound `Papers.arxiv_2201_00282.isBigO_sub_limitQuinticApprox_nhdsWithin`).
  - `Papers.arxiv_2201_00282.isLittleO_pohlhausen_picard_integral`: exact $o(z^4)$ / $O(z^5)$ cubic evaluation of the Picard integral applied to Pohlhausen's quartic profile.

## Source & Attribution

- **Title**: Approximate solutions for Dorodnitzyn's gaseous boundary layer limit formula
- **Author**: Carla V. Valencia-Negrete (Department of Physics and Mathematics, Universidad Iberoamericana Ciudad de México)
- **Source**: [arXiv:2201.00282v1](https://arxiv.org/abs/2201.00282v1) (`arXiv:2201.00282v1`, submitted 2022-01-01)
- **Copyright**: Copyright © 2022 Carla V. Valencia-Negrete. Retained under the source license.
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: Pursuant to Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0, the source work is provided "as-is" and "as-available" without warranties of any kind.
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2201.00282/` (together with `Papers/arxiv-2201.00282.lean`, and `README.md`) constitute an AI-generated formalization adapted from `arXiv:2201.00282v1`, including mathematical statement repairs documented in `## Formalization Notes`.
- **Non-Endorsement**: Nothing in this formalization implies that the original author or licensor endorses this adaptation or any use made of it.

## Mathematical Scope

Every definition, lemma, remark, and theorem of `arXiv:2201.00282v1` is formalized in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses:

- **Geometric boundary-layer setup and Dorodnitzyn's coordinate diffeomorphism** (Section 2, Definitions 1–2; Section 3, Remark 2): models the planar domain $D = \{(x, y) \in \mathbb{R}^2 \mid 0 < x < L,\; 0 < y < h(x)\}$ as the horizontal slice $\tilde{D} \cap \mathbb{R}^2$ of a bounded open slab $\tilde{D} \subset \mathbb{R}^3$, characterizes convexity of $D$ by concavity of the $C^2$ unimodal upper boundary $h$, constructs Dorodnitzyn's coordinate transformation $\mathbf{s}(x, \hat{y}) = (\ell(x, \hat{y}), \int_0^{\hat{y}} \rho(x, y)\,dy)$ as a genuine $C^n$ `OpenPartialHomeomorph` diffeomorphism onto $\mathbf{s}(D)$ with $C^n$ inverse, and establishes the normalized height chain rule $\partial u / \partial z = \delta (\partial u / \partial s)$ for $z = s / \delta \in [0, 1]$.
- **Power-law viscosity binomial series and Pohlhausen quartic profile** (Section 1; Section 3, Lemma 2 & Remark 1): formalizes the empirical viscosity exponent $19/25 - 1 = -6/25$, proves the convergent binomial power series of $(1 - u^2 / (2 i_0))^{-6/25}$ on $|u| < \sqrt{2 i_0}$, establishes its sharp Taylor remainders around $u = 0$, and proves unique algebraic determination of Pohlhausen's fourth-degree velocity profile $A z + B z^2 + C z^3 + D z^4$.
- **First-order ODE reduction, separation-of-variables solution, and asymptotic expansion** (Section 2, Lemma 1; Section 3, Theorem 1): proves the equivalence between $f \frac{\partial^2 u}{\partial s^2} = \frac{\partial f}{\partial s}\frac{\partial u}{\partial s}$ and $\frac{\partial u}{\partial s} = c (1 - u^2 / (2 i_0))^{-6/25}$ under the no-slip boundary condition $u|_{s=0} = 0$, characterizes global existence on $z \in [0, 1]$ by the sharp enthalpy-capacity bound $\delta c < \int_0^{\sqrt{2 i_0}} (1 - v^2 / (2 i_0))^{6/25}\,dv$, constructs the unique $C^\infty$ solution by inverting the enthalpy separation integral, and proves its third- and fifth-order Taylor expansions around $z = 0$, instantiated jointly on an explicit convex parabolic domain with smooth positive stratified density.
- **Documented statement repairs**: two algebraic/asymptotic discrepancies in Eq. (3) of Lemma 2 and in Theorem 1 are documented with compiling Lean counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Mapping

| Paper Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2201_00282.lean` | Re-exports `Domain`, `Series`, and `LimitSolution` |
| Sec. 2, Def. 1: planar region $D$, 3D slab $\tilde{D}$, unimodal $C^2$ boundary $h$, convexity | `Papers/arxiv_2201_00282/Domain.lean` | `Papers.arxiv_2201_00282.planarDomain`, `Papers.arxiv_2201_00282.ambientSlab3D`, `Papers.arxiv_2201_00282.IsUpperBoundaryProfile`, `Papers.arxiv_2201_00282.convex_planarDomain_iff_concaveOn`, `Papers.arxiv_2201_00282.parabolicUpperProfile` |
| Sec. 2, Def. 2: Dorodnitzyn coordinates $(\ell, s)$, upper boundary $\delta$, $C^n$ diffeomorphism | `Papers/arxiv_2201_00282/Domain.lean` | `Papers.arxiv_2201_00282.dorodnitzynMap`, `Papers.arxiv_2201_00282.dorodnitzynUpperBoundary`, `Papers.arxiv_2201_00282.dorodnitzynImageDomain`, `Papers.arxiv_2201_00282.dorodnitzynDiffeomorph`, `Papers.arxiv_2201_00282.contDiffOn_dorodnitzynDiffeomorph_symm` |
| Sec. 3, Remark 2: normalized height $z = s / \delta$ and chain rule $\partial u / \partial z = \delta (\partial u / \partial s)$ | `Papers/arxiv_2201_00282/Domain.lean` | `Papers.arxiv_2201_00282.normalizedHeight`, `Papers.arxiv_2201_00282.normalizedHeight_mem_Icc`, `Papers.arxiv_2201_00282.deriv_comp_normalizedHeight` |
| Sec. 1 & Sec. 3, Lemma 2 (Eq. 3): viscosity exponent, enthalpy factor, binomial `HasSum`, repaired Taylor asymptotics & Eq. 3 counterexample | `Papers/arxiv_2201_00282/Series.lean` | `Papers.arxiv_2201_00282.viscosityExponent_eq`, `Papers.arxiv_2201_00282.enthalpyFactor`, `Papers.arxiv_2201_00282.hasSum_enthalpyFactor`, `Papers.arxiv_2201_00282.isLittleO_enthalpyFactor_sub_quarticApprox`, `Papers.arxiv_2201_00282.isLittleO_enthalpyFactor_sub_sexticApprox_pow_six`, `Papers.arxiv_2201_00282.not_isLittleO_enthalpyFactor_sub_literalEq3Approx_pow_six` |
| Sec. 3, Remark 1: Pohlhausen quartic profile & Picard integral | `Papers/arxiv_2201_00282/Series.lean` | `Papers.arxiv_2201_00282.pohlhausenLambda`, `Papers.arxiv_2201_00282.pohlhausenProfile`, `Papers.arxiv_2201_00282.pohlhausenQuartic_boundary_iff`, `Papers.arxiv_2201_00282.pohlhausenProfile_zero_lam`, `Papers.arxiv_2201_00282.isLittleO_pohlhausen_picard_integral` |
| Sec. 2, Lemma 1 (Eqs. 1–2): 1D slice and 2D Dorodnitzyn-domain equivalence | `Papers/arxiv_2201_00282/LimitSolution.lean` | `Papers.arxiv_2201_00282.satisfiesSecondOrderSliceRelation_iff_firstOrderSliceODE`, `Papers.arxiv_2201_00282.satisfiesSecondOrderRelation2D_iff_firstOrderODE2D` |
| Sec. 3, Theorem 1 (Eq. 4): separation potential, sharp threshold, uniqueness, smooth solution, repaired asymptotics, joint witness & counterexample | `Papers/arxiv_2201_00282/LimitSolution.lean` | `Papers.arxiv_2201_00282.enthalpyPotential`, `Papers.arxiv_2201_00282.enthalpyCapacity`, `Papers.arxiv_2201_00282.eqOn_of_isNormalizedLimitODESolution`, `Papers.arxiv_2201_00282.exists_isNormalizedLimitODESolution_iff`, `Papers.arxiv_2201_00282.normalizedLimitSolution`, `Papers.arxiv_2201_00282.isLittleO_sub_limitQuinticApprox_nhdsWithin`, `Papers.arxiv_2201_00282.not_isLittleO_sub_literalTheo1Approx_pow_five`, `Papers.arxiv_2201_00282.exists_convex_parabolic_dorodnitzyn_boundary_layer_witness` |
