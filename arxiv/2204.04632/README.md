# Michael Selections and Castaing Representations with Càdlàg Functions (`arXiv:2204.04632v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ari-Pekka Perkkiö and Erick Treviño-Aguilar, *Michael selections and Castaing representations with càdlàg functions*, `arXiv:2204.04632v1`.

## Formalization Notes

The notes below record four mathematical discrepancies identified while formalizing the compiled manuscript `MichaelSelections_11feb2022.tex` (`arXiv:2204.04632v1`), together with compiling Lean counterexamples on genuine carriers and sharp amended theorems under standard Lean axioms.

### 1. Proposition 3 and Necessity Direction of Theorem 2 (Sections 2 and 3)

- **Compiled source location (`arXiv:2204.04632v1`)**:
  - Theorem 2 (`\label{lab:maintheorem1}`, Section 2, p. 3, lines 156–169)
  - Proposition 3 (`\label{labprop:neccesaryA}`, Section 3, p. 4, lines 175–187)
- **Note**:
  Proposition 3 claims that if a closed convex-valued mapping $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ has full domain and admits a càdlàg representation, then $\Gamma$ satisfies Assumption 1 (`\thlabel{ass}` / `IsNonOscillatingFromLeft`), i.e., for every bounded open set $O \subseteq \mathbb{R}^d$, the implication
  $$
  t \in \operatorname{int}_{\tau_l}(\Gamma^{-1}(O)) \implies \vec{\Gamma}(t) \cap \overline{O} \neq \emptyset
  $$
  holds (equivalently, $\vec{\Gamma}(t) \cap O \neq \emptyset$ whenever $\Gamma(s) \cap O \neq \emptyset$ on $(t - \delta, t)$). While the sufficiency direction of Theorem 2 holds in every dimension $d$ (`hasCadlagRepresentation_of_isNonOscillatingFromLeft`), the unrestricted necessity claim in Proposition 3 fails in every dimension $d \ge 1$ — even for convex bounded open balls when $d \ge 2$, and for disconnected bounded open sets when $d = 1$: a continuous or càdlàg selection can oscillate between separated regions of $O$ as $s \nearrow t$ while converging at $t$ to a point outside $\overline{O}$.
- **Counterexamples (`Papers/arxiv_2204_04632/Counterexamples.lean`)**:
  - In $d = 2$ on $[0, 1]$ (`counterexampleProp3Dim2`): on each dyadic interval $[1 - 2^{-n}, 1 - 2^{-(n+1)})$ ($n \ge 0$), $\Gamma(t)$ is the closed line segment joining $(0, 2)$ to $(1/2, 0)$ for even $n$ and joining $(0, 2)$ to $(-1/2, 0)$ for odd $n$, with $\Gamma(1) = \{(0, 2)\}$, tested against the bounded open unit ball $O = \operatorname{ball}(0, 1) \subseteq \mathbb{R}^2$. Here $\Gamma$ is nonempty compact convex-valued, $\tau_r$-isc, has $\vec{\Gamma}(1) = \{(0, 2)\}$ of full domain, and admits a countable càdlàg representation (`hasCadlagRepresentation_counterexampleProp3Dim2`), yet fails `IsNonOscillatingFromLeftBalls` and `IsNonOscillatingFromLeft` (`not_isNonOscillatingFromLeftBalls_counterexampleProp3Dim2`, `not_isNonOscillatingFromLeft_counterexampleProp3Dim2`).
  - In $d = 1$ on $[0, 1]$ (`counterexampleProp3Dim1`): on each dyadic interval $[1 - 2^{-n}, 1 - 2^{-(n+1)})$ ($n \ge 0$), $\Gamma(t) = [0, 3/2]$ for even $n$ and $\Gamma(t) = [-3/2, 0]$ for odd $n$, with $\Gamma(1) = \{0\}$, tested against the disconnected bounded open set $O = (-2, -1) \cup (1, 2)$. Again $\Gamma$ satisfies all standing assumptions and admits a càdlàg representation (`hasCadlagRepresentation_counterexampleProp3Dim1`), yet $\vec{\Gamma}(1) = \{0\}$ is disjoint from $\overline{O}$ (`not_isNonOscillatingFromLeft_counterexampleProp3Dim1`).
- **Amended Theorem (`Papers/arxiv_2204_04632/RepairedNecessity.lean`, `Papers/arxiv_2204_04632/Representation.lean`)**:
  Restricting Assumption 1 to **convex open** sets $O$ (`IsNonOscillatingFromLeftOnConvex`, or equivalently open balls `IsNonOscillatingFromLeftBalls`) restores necessity in dimension $d = 1$ (`isNonOscillatingFromLeftOnConvex_of_hasCadlagRepresentation_dim1`, `necessity_of_hasCadlagRepresentation_dim1`) while remaining sufficient in every dimension $d$, yielding the exact characterization `hasCadlagRepresentation_dim1_iff` in $d = 1$.

### 2. Unbounded Values and Empty Left Limits in Proposition 11 (Section 6)

- **Compiled source location (`arXiv:2204.04632v1`)**:
  - Proposition 11 (`\label{thm:cadlagGamma}`, Section 6, p. 10, lines 352–369)
- **Note**:
  Proposition 11 states that if $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ is $\cadlag$ with nonempty closed convex values, then every metric-projection path $y_x(t) = \operatorname{argmin}_{x' \in \Gamma_t} d(x, x')$ belongs to $\mathcal{D}(\Gamma)$, $\Gamma$ admits a càdlàg representation, and $\vec{\Gamma}$ is $\caglad$ nonempty convex-valued with $\vec{\Gamma}_t = \overline{\{y(t-) \mid y \in \mathcal{D}(\Gamma)\}}$. While $\caglad$ regularity of $\vec{\Gamma}$ holds unconditionally on all of $[0, T]$ (`leftLimitSetMap_isCaglad`, since $\{0\}$ is open in the relative $\tau_l$ topology and $\lim_{s \downarrow 0} \vec{\Gamma}(s) = \Gamma(0)$ exists via `leftLimitSetMap_hasSetRightLimits`), when $\Gamma$ has unbounded values $\vec{\Gamma}(t)$ can be empty on $(0, T]$ unless $\operatorname{dom} \vec{\Gamma} = [0, T]$ is assumed, causing $y_x$ to blow up from the left and $\mathcal{D}(\Gamma) = \emptyset$.
- **Counterexample (`Papers/arxiv_2204_04632/SetCadlag.lean`)**:
  On $[0, 1]$ in $d = 1$, define $\Gamma_t := [1 / (1 - t), \infty)$ for $t \in [0, 1)$ and $\Gamma_1 := [0, \infty)$ (`counterexampleProp11`). Then $\Gamma$ is $\cadlag$ (`isCadlagSetMap_counterexampleProp11`) with nonempty closed convex fibers (`hasFullDomain_counterexampleProp11`, `isClosed_counterexampleProp11`, `convex_counterexampleProp11`), yet $\vec{\Gamma}_1 = \emptyset$ (`leftLimitSetMap_counterexampleProp11_one`), giving a counterexample to `HasFullDomain (leftLimitSetMap counterexampleProp11)` (`not_hasFullDomain_leftLimitSetMap_counterexampleProp11`), `HasCadlagRepresentation counterexampleProp11` (`not_hasCadlagRepresentation_counterexampleProp11`), and `IsCadlag` for the metric projection of $0$ (`metricProj_counterexampleProp11_zero_of_lt_one`, `not_isCadlag_metricProj_counterexampleProp11_zero`).
- **Amended Theorem (`Papers/arxiv_2204_04632/SetCadlag.lean`)**:
  For every $\cadlag$ correspondence $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$, $\vec{\Gamma}$ is $\caglad$ on $[0, T]$ (`leftLimitSetMap_isCaglad`) and has closed convex values whenever $\Gamma$ is convex-valued (`isClosed_leftLimitSetMap`, `convex_leftLimitSetMap`). Under `HasFullDomain (leftLimitSetMap Γ)`, every metric-projection path $y_x$ belongs to $\mathcal{D}(\Gamma)$ (`metricProj_isCadlag`, `metricProj_mem_cadlagSelections`), satisfies $y_x(t-) = \operatorname{argmin}_{x' \in \vec{\Gamma}(t)} \|x - x'\|$ for all $t \in [0, T]$ (`cadlagLeftLim_metricProj`), and establishes both `HasCadlagRepresentation Γ` (`hasCadlagRepresentation_of_isCadlagSetMap`) and $\vec{\Gamma}(t) = \overline{\{y(t-) \mid y \in \mathcal{D}(\Gamma)\}}$ for all $t \in [0, T]$ (`leftLimitSetMap_eq_closure_cadlagLeftLim_of_isCadlagSetMap`, `leftLimitSetMap_eq_closure_range_metricProj`).

### 3. Left-Endpoint Solidness of $\vec{\Gamma}$ in Proposition 12 (Section 6)

- **Compiled source location (`arXiv:2204.04632v1`)**:
  - Proposition 12 (`\label{thm:solidGamma}`, Section 6, p. 10, lines 387–392)
- **Note**:
  Proposition 12 assumes that $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ is closed convex-valued, $\tau_r$-isc, and solid ($\Gamma(t) = \overline{\operatorname{int} \Gamma(t)}$ for all $t \in [0, T]$), and also assumes $\vec{\Gamma}$ is solid on $[0, T]$. Because $\vec{\Gamma}(0) := \{0\}$ (`leftLimitSetMap_zero`) is a singleton, $\operatorname{int} \vec{\Gamma}(0) = \emptyset$ whenever $d \ge 1$, so $\vec{\Gamma}(0)$ cannot be solid ($\{0\} \neq \overline{\operatorname{int} \{0\}} = \emptyset$).
- **Amended Theorem (`Papers/arxiv_2204_04632/SolidAndIntervals.lean`)**:
  Assuming solidness of $\vec{\Gamma}(t)$ on $(0, T]$ (`∀ t : Set.Icc (0 : ℝ) T, 0 < t.1 → leftLimitSetMap Γ t = closure (interior (leftLimitSetMap Γ t))`), both conclusions of Proposition 12 hold in every dimension $d \ge 1$: $\Gamma$ admits a càdlàg representation (`hasCadlagRepresentation_of_solid`) and $\vec{\Gamma}(t) = \overline{\{y(t-) \mid y \in \mathcal{D}(\Gamma)\}}$ for all $t \in [0, T]$ (`leftLimitSetMap_eq_closure_cadlagLeftLim_of_solid`).

### 4. Disconnected Open Sets in Proposition 14 (Section 6)

- **Compiled source location (`arXiv:2204.04632v1`)**:
  - Proposition 14 (Section 6, p. 11, lines 424–435)
- **Note**:
  Proposition 14 claims that for any two $\cadlag$ functions $f, g : [0, T] \to \mathbb{R}$ with $g \le f$, the interval correspondence $\Gamma_t := [g(t), f(t)]$ satisfies Assumption 1 (`\thlabel{ass}` / `IsNonOscillatingFromLeft`) for all open sets $O \subseteq \mathbb{R}$. When $O$ is disconnected, $\Gamma_s \cap O$ can jump repeatedly between components of $O$ as $s \nearrow t$ while $\vec{\Gamma}(t) \cap \overline{O} = \emptyset$.
- **Counterexample (`Papers/arxiv_2204_04632/SolidAndIntervals.lean`)**:
  On $[0, 1]$, partition $[0, 1)$ into harmonic intervals $[1 - 1/n, 1 - 1/(n+1))$ ($n \ge 1$) and define $\Gamma_t = [g(t), f(t)]$ by $\Gamma_t = [-1 - 1/n, 1]$ for even $n$, $\Gamma_t = [-1, 1 + 1/n]$ for odd $n$, and $\Gamma_1 = [-1, 1]$ (`counterexampleProp15G`, `counterexampleProp15F`, `counterexampleProp15Phi`). Both $g$ and $f$ are càdlàg (`counterexampleProp15G_isCadlag`, `counterexampleProp15F_isCadlag`) with $g \le f$ (`counterexampleProp15G_le_F`), and for the disconnected open set $O = (-2, -1) \cup (1, 2)$ we have $\Gamma_s \cap O \neq \emptyset$ for all $s \in [0, 1)$, yet $\vec{\Gamma}(1) = [-1, 1]$ is disjoint from $O$ and $\overrightarrow{(\Gamma \cap O)}_1 = \emptyset$, giving a counterexample to `IsNonOscillatingFromLeft` (`not_isNonOscillatingFromLeft_counterexampleProp15`).
- **Amended Theorem (`Papers/arxiv_2204_04632/SolidAndIntervals.lean`)**:
  For every pair of $\cadlag$ functions $g \le f$ on $[0, T]$, $\Gamma_t = [g(t), f(t)]$ satisfies the restricted left-oscillation condition `IsNonOscillatingFromLeftOnConvex` for all convex open sets $O \subseteq \mathbb{R}$ (`isNonOscillatingFromLeftOnConvex_Icc_cadlag`), which suffices for $\Gamma$ to admit a càdlàg representation via `hasCadlagRepresentation_dim1_iff`.

## Source & Attribution

- **Title**: *Michael selections and Castaing representations with càdlàg functions*
- **Authors**: Ari-Pekka Perkkiö, Erick Treviño-Aguilar
- **Source**: `arXiv:2204.04632v1` (2022-04-10), <https://arxiv.org/abs/2204.04632> (`MichaelSelections_11feb2022.tex`)
- **Original Copyright**: Copyright (c) 2022 Ari-Pekka Perkkiö and Erick Treviño-Aguilar
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranty Disclaimer**: Adapted and provided without warranties (see `CC BY 4.0` Section 5).
- **Modifications**: AI-generated Lean 4 formalization translating and formalizing the definitions, proofs, counterexamples, and repaired statements in `namespace Papers.arxiv_2204_04632`.
- **Non-Endorsement**: The original authors do not endorse this adapted work.

## Overview & Scope

All theorems and counterexamples in this formalization are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2204_04632` and re-exported from `Papers/arxiv_2204_04632.lean`.

The formalization covers Sections 1–8 of `arXiv:2204.04632v1`:
- Effective domains, Minkowski open-ball fattenings $S + \varepsilon \mathbb{B}$, and the relativized Sorgenfrey ($\tau_r$) lower-limit topology on $[0, T]$ (Section 2 and Section 8 Appendix, Lemma 16).
- Càdlàg paths, left-limit correspondences $\vec{\Gamma}(t) = \liminf_{s \nearrow t} \Gamma(s)$, Example 1, Lemma 1, Assumption 1 (`IsNonOscillatingFromLeft`), and Remark 1 (Section 2).
- Necessity analysis, counterexamples in $d = 2$ and $d = 1$ to unrestricted necessity (Proposition 3), and the sharp repaired characterization in dimension $d = 1$ via convex open test sets `IsNonOscillatingFromLeftOnConvex` (Sections 1–3; see `## Formalization Notes`).
- Hereditary Lindelöfness of the Sorgenfrey topology and countability of discontinuity and left-limit excess sets: Lemma 4, Lemma 5, and Corollary 6 (Section 4).
- Sufficient conditions for càdlàg selections and Castaing-type representations: Lemma 7, Lemma 8, Theorem 9, Proposition 10, and Theorem 2 (Sections 1, 2, and 5).
- Set-valued $\cad$, $\cag$, $\lag$, $\lad$, $\cadlag$, and $\caglad$ correspondences, metric-projection selections, solid correspondences, and interval correspondences: Propositions 11, 12, 13, and 14 (Section 6; see `## Formalization Notes` for unbounded-fiber, boundary-solidness, and disconnected-open-set refinements and counterexamples).
- Epigraphical Castaing representations of normal integrands, extended-real integral functionals $K(y) = \int_{[0, T]} h(t, y(t)) \, \mu(dt)$, Assumption 2, and the interchange rule Theorem 15 (Section 7).

## Module & Section Map

| Source Location (`arXiv:2204.04632v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, Section 8 Appendix Lemma 16 | `Papers/arxiv_2204_04632/Foundations.lean` | `HasFullDomain`, `fattening`, `sorgenfreySubtype`, `IsTauROpen`, `IsTauRIsc`, `isTauRIsc_inter_fattening` |
| Section 2 | `Papers/arxiv_2204_04632/CadlagPaths.lean` | `IsCadlagSelection`, `cadlagSelections`, `cadlagLeftLim`, `isCadlag_ite_Ico`, `isCadlag_of_tendstoUniformly`, `HasCadlagRepresentation`, `HasCountableCadlagRepresentation` |
| Section 2: Example 1, Lemma 1, Assumption 1 (`\thlabel{ass}`) | `Papers/arxiv_2204_04632/LeftLimits.lean` | `leftLimitSetMap`, `cadlagLeftLim_mem_leftLimitSetMap`, `hasFullDomain_leftLimitSetMap_of_hasCadlagRepresentation`, `exists_Ioo_subset_preimage_of_mem_leftLimitSetMap`, `IsNonOscillatingFromLeft`, `exampleOnePhi`, `not_hasCadlagRepresentation_exampleOnePhi` |
| Section 2 Remark 1, Section 2 Theorem 2 necessity | `Papers/arxiv_2204_04632/RepairedNecessity.lean` | `remarkOnePhi`, `IsNonOscillatingFromLeftOnConvex`, `IsNonOscillatingFromLeftBalls`, `nonempty_leftLimitSetMap_inter_of_exists_cadlagSelection`, `isNonOscillatingFromLeftOnConvex_of_hasCadlagRepresentation_dim1`, `necessity_of_hasCadlagRepresentation_dim1` |
| Section 3 Proposition 3 | `Papers/arxiv_2204_04632/Counterexamples.lean` | `counterexampleProp3Dim2`, `not_isNonOscillatingFromLeft_counterexampleProp3Dim2`, `counterexampleProp3Dim1`, `not_isNonOscillatingFromLeft_counterexampleProp3Dim1`, `nonempty_interior_intendedDomainWitness`, `intendedDomainWitness_joint_properties` |
| Section 4: Lemma 4, Lemma 5, Corollary 6 | `Papers/arxiv_2204_04632/CountableDiscontinuities.lean` | `isLindelof_sorgenfreyLine`, `exists_countable_subcover_tauROpen`, `discontinuitySet`, `countable_discontinuitySet`, `leftLimitExcessSet`, `countable_leftLimitExcessSet`, `countable_leftLimitSetMap_ne` |
| Section 5: Lemma 7, Lemma 8, Theorem 9 | `Papers/arxiv_2204_04632/Sufficiency.lean` | `exists_cadlagSelection_of_local_convex`, `exists_cadlagSelection_fattening`, `exists_Ico_mem_inter_fattening`, `exists_cadlagSelection_closure` |
| Section 5 Proposition 10, Section 2 Theorem 2 | `Papers/arxiv_2204_04632/Representation.lean` | `exists_cadlagSelection_on_Icc_ball`, `exists_countable_cadlagSelections_dense_of_onConvex`, `exists_countable_cadlagSelections_dense`, `hasCadlagRepresentation_of_isNonOscillatingFromLeft`, `hasCadlagRepresentation_dim1_iff` |
| Section 6: Proposition 11 | `Papers/arxiv_2204_04632/SetCadlag.lean` | `IsCadSetMap`, `IsCagSetMap`, `IsCadlagSetMap`, `IsCagladSetMap`, `metricProj`, `metricProj_isCadlag`, `cadlagLeftLim_metricProj`, `hasCadlagRepresentation_of_isCadlagSetMap`, `leftLimitSetMap_eq_closure_cadlagLeftLim_of_isCadlagSetMap`, `leftLimitSetMap_isCaglad`, `counterexampleProp11`, `not_hasFullDomain_leftLimitSetMap_counterexampleProp11`, `not_isCadlag_metricProj_counterexampleProp11_zero` |
| Section 6: Propositions 12, 13, and 14 | `Papers/arxiv_2204_04632/SolidAndIntervals.lean` | `IsSolidSetMap`, `hasCadlagRepresentation_of_solid`, `leftLimitSetMap_eq_closure_cadlagLeftLim_of_solid`, `isNonOscillatingFromLeft_Icc_zero_of_pos`, `counterexampleProp15Phi`, `not_isNonOscillatingFromLeft_counterexampleProp15`, `isNonOscillatingFromLeftOnConvex_Icc_cadlag` |
| Section 7: normal integrands, $K(y)$, Assumption 2 (`\thlabel{ass:clS}`) | `Papers/arxiv_2204_04632/NormalIntegrands.lean` | `epiMap`, `IsNormalIntegrand`, `IsConvexNormalIntegrand`, `domAt`, `domainImageClosure`, `extendedIntegral`, `functionalK`, `AssumptionTwo`, `exists_castaing_epiMap`, `IsNormalIntegrand.measurable_uncurry`, `IsNormalIntegrand.measurable_iInf`, `iInf_extendedIntegral_le_sInf_functionalK` |
| Section 7: relative-interior pointwise infimum approximation | `Papers/arxiv_2204_04632/ConvexInfimum.lean` | `iInf_countable_dense_le_iInf` |
| Section 7: Theorem 15 | `Papers/arxiv_2204_04632/InterchangeRule.lean` | `exists_countable_domFunctionalK_dense`, `ite_Ico_mem_domFunctionalK_inter`, `ite_eq_top_mem_domFunctionalK_inter`, `interchange_inf_extendedIntegral`, `interchange_inf_extendedIntegral_of_radon` |
| Root re-export barrel | `Papers/arxiv_2204_04632.lean` | Re-exports all modules above |
