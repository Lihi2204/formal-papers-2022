# Existence of Solutions for a Singularly Perturbed Nonlinear Non-Autonomous Transmission Problem

This directory contains a complete, `sorry`-free Lean 4 formalization of Riccardo Molinarolo,
*Existence of solutions for a singularly perturbed nonlinear non-autonomous transmission problem*
(`arXiv:2211.12533v1`; published in *Electronic Journal of Differential Equations*, Vol. 2019
(2019), No. 53, pp. 1–29). Every definition, lemma, proposition, remark, and theorem of Sections
1–9 of the paper is formalized on canonical Euclidean, Hölder, harmonic, and Banach-space carriers
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
external axioms or megatheorems (all thirteen classical Schauder, Green-identity, and harmonic
layer-potential theorems in `PaperLib.Analysis.PDE.HarmonicLayerPotential.SchauderTheory` are
proved from first principles in `PaperLib.Analysis.PDE.SchauderLayerFoundation`).
In addition, an omitted spatial-regularity hypothesis in Theorem 6.2 (label `limsysthm`) and the
associated well-typedness requirement for Proposition 7.1 (label `Me=0`) are documented in
`## Formalization Notes` together with an unconditional 3D concentric-ball counterexample to the
limiting transmission problem (`LP`), alongside the sharp repaired existence-and-uniqueness theorem;
from Lemma 7.4 through Theorem 8.3, the standing Nemytskii real-analyticity hypothesis
(`realanalhp`) supplies this regularity automatically, so all main results of the paper hold
unchanged.

## Formalization Notes

The notes below record four collegial formalization observations regarding Riccardo Molinarolo,
*Existence of solutions for a singularly perturbed nonlinear non-autonomous transmission problem*
(`arXiv:2211.12533v1`; *Electron. J. Differential Equations*, Vol. 2019 (2019), No. 53, pp. 1–29):
(1) an omitted spatial-regularity hypothesis in Theorem 6.2; (2) the corresponding spatial
regularity hypothesis (`HasRealAnalyticNemytskii`) needed to state Proposition 7.1 into the
Hölder target spaces; (3) a minor sign slip inside the internal proof ansatz of Lemma 6.1; and
(4) the single-hole / single-component domain specialization used in the Section 3 background
export of Theorem 3.6. None of these points weakens any main result of Sections 7–8.

---

### 1. Theorem 6.2 (label `limsysthm`, `main.tex` lines 619–643): Spatial Boundary Regularity at $\epsilon = 0$

#### Statement in the Source Paper

Theorem 6.2 asserts that under assumptions (`zetaicond`) and (`F1`) alone:
1. the limiting boundary integral system (`limsys`) for $(\phi^o, \phi^i, \zeta, \psi^i) \in
   C^{1,\alpha}(\partial\Omega^o) \times C^{1,\alpha}_0(\partial\Omega^i) \times \mathbb{R} \times
   C^{1,\alpha}(\partial\Omega^i)$ has a unique solution $(\phi^o_0, \phi^i_0, \zeta_0, \psi^i_0)$;
   and
2. the limiting transmission problem (`LP`) for $(v^-, v^+) \in
   C^{1,\alpha}_{\mathrm{loc}}(\mathbb{R}^n \setminus \Omega^i) \times
   C^{1,\alpha}(\overline{\Omega^i})$ has a unique solution, given by the layer-potential formulas
   associated with $(\phi^o_0, \phi^i_0, \zeta_0, \psi^i_0)$.

#### Mathematical Issue

Assumptions (`zetaicond`) ($F(0, t, \zeta^i) = u^o(0)$ and $(\partial_\zeta F)(0, t, \zeta^i)
= c > 0$ for all $t \in \partial\Omega^i$) and (`F1`) ($(\epsilon, \zeta) \mapsto
F(\epsilon, t, \zeta)$ is $C^2$ on $(-\epsilon_0, \epsilon_0) \times \mathbb{R}$ pointwise for each
fixed $t \in \partial\Omega^i$) impose no regularity in the spatial variable $t \in
\partial\Omega^i$ on either $t \mapsto (\partial_\epsilon F)(0, t, \zeta^i)$ or $t \mapsto
G(0, t, \zeta^i)$ (in fact, (`zetaicond`) and (`F1`) do not mention $G$ at all).

In the proof of Theorem 6.2 (`main.tex` lines 632–641), Lemma 6.1 (label `limsyslem`) is invoked
with boundary data

$$f_1(t) := (\partial_\epsilon F)(0, t, \zeta^i) - t \cdot \nabla u^o(0), \qquad
f_2(t) := G(0, t, \zeta^i) - \nu_{\Omega^i}(t) \cdot \nabla u^o(0),$$

which requires $f_1 \in C^{1,\alpha}(\partial\Omega^i)$ and $f_2 \in
C^{0,\alpha}(\partial\Omega^i)$. Conversely, for any solution $(v^-, v^+) \in
C^{1,\alpha}_{\mathrm{loc}}(\mathbb{R}^n \setminus \Omega^i) \times
C^{1,\alpha}(\overline{\Omega^i})$ of (`LP`), the boundary jump conditions force
$t \mapsto (\partial_\epsilon F)(0, t, \zeta^i)$ to belong to $C^{1,\alpha}(\partial\Omega^i)$ and
$t \mapsto G(0, t, \zeta^i)$ to belong to $C^{0,\alpha}(\partial\Omega^i)$ (in particular, to be
continuous on $\partial\Omega^i$).

#### Formal Counterexamples and Amended Theorems in `LimitingSystem.lean`

* **Equivalence and Uniqueness Hold Without Extra Hypotheses**: Under (`zetaicond`) and
  (`F1`) alone, equivalence between (`limsys`) and (`LP`) and uniqueness of
  solutions to both problems hold verbatim:
  * `Papers.arxiv_2211_12533.isLimitingSystemSol_iff`
  * `Papers.arxiv_2211_12533.limitingTransmissionSol_unique`
  * `Papers.arxiv_2211_12533.limitingSystemSol_unique`
* **Unconditional 3D Concentric-Ball Counterexamples to Unamended Existence**: On
  $\Omega^o = B(0, 2)$ and $\Omega^i = B(0, 1)$ in $\mathbb{R}^3$ with $\alpha = 1/2$, $f^o = 0$,
  $\zeta^i = 0$, $F(\epsilon, t, \zeta) = \zeta$, and $G(\epsilon, t, \zeta) =
  \mathbf{1}_{\{t = e_0\}}$, all domain assumptions together with (`zetaicond`) and
  (`F1`) hold, yet neither (`LP`) nor (`limsys`) admits a solution:
  * `Papers.arxiv_2211_12533.exists_limitingTransmission_unsolvable_without_spatial_regularity`
    (proved directly from boundary continuity under standard Lean axioms)
  * `Papers.arxiv_2211_12533.exists_limitingSystem_unsolvable_without_spatial_regularity`
* **Sharp Repaired Existence and Uniqueness**: Adding the minimal necessary and sufficient spatial
  boundary regularity hypotheses $\exists f_1 \in C^{1,\alpha}(\partial\Omega^i),\ \forall t \in
  \partial\Omega^i,\ f_1(t) = (\partial_\epsilon F)(0, t, \zeta^i)$ and $\exists g_0 \in
  C^{0,\alpha}(\partial\Omega^i),\ \forall t \in \partial\Omega^i,\ g_0(t) = G(0, t, \zeta^i)$
  yields unique solvability of both (`LP`) and (`limsys`):
  * `Papers.arxiv_2211_12533.existsUnique_limitingTransmissionSol`
  * `Papers.arxiv_2211_12533.existsUnique_limitingSystemSol`

#### Impact on Downstream Results

In Section 7, the standing Nemytskii real-analyticity assumption (`realanalhp`;
`Papers.arxiv_2211_12533.HasRealAnalyticNemytskii`) is introduced at `main.tex` lines 703–713
(immediately after Proposition 7.1, Definition 7.2, and Remark 7.3). It assumes real analyticity
of the superposition operators $\mathcal{N}_F: (-\epsilon_0, \epsilon_0) \times
C^{1,\alpha}(\partial\Omega^i) \to C^{1,\alpha}(\partial\Omega^i)$ and
$\mathcal{N}_G: (-\epsilon_0, \epsilon_0) \times C^{1,\alpha}(\partial\Omega^i) \to
C^{0,\alpha}(\partial\Omega^i)$. Under (`realanalhp`):
* $(\partial_\epsilon \mathcal{N}_F)(0, \zeta^i)(t) = (\partial_\epsilon F)(0, t, \zeta^i)$ defines
  an element of $C^{1,\alpha}(\partial\Omega^i)$
  (`Papers.arxiv_2211_12533.partialEpsZeroBoundaryOp`); and
* $\mathcal{N}_G(0, \zeta^i)(t) = G(0, t, \zeta^i)$ defines an element of
  $C^{0,\alpha}(\partial\Omega^i)$ (`Papers.arxiv_2211_12533.nemytskiiOpG`).

Consequently, Lemma 7.4 (`analyticOnNhd_taylorRemFOp`), Proposition 7.5
(`analyticOnNhd_integralSystemMap`), Proposition 7.6 (`integralSystemMap_zero_iff_and_existsUnique`),
Lemma 7.7 (`partialFDerivIntegralSystemMapZeroCLE`), Theorem 7.8
(`exists_analyticOnNhd_implicitDensities`), Theorem 8.2 (`isTransmissionSolution_standardSol`),
and Theorem 8.3 (i)–(iii) (`analytic_representation_standardInnerSol`,
`analytic_representation_standardOuterSol_macroscopic`,
`analytic_representation_standardOuterSol_microscopic`) hold verbatim as stated in the paper with
no added hypotheses.

---

### 2. Proposition 7.1 (label `Me=0`, `main.tex` lines 658–684): Spatial Regularity for Well-Typedness of $M$

In `main.tex`, the nonlinear operator $M = (M_1, M_2, M_3)$ is declared at lines 660–677 with
codomain $C^{1,\alpha}(\partial\Omega^o) \times C^{1,\alpha}(\partial\Omega^i) \times
C^{0,\alpha}(\partial\Omega^i)$, and Proposition 7.1 (lines 679–684) is stated assuming only
(`zetaicond`) and (`F1`), before the Nemytskii real-analyticity assumption (`realanalhp`) is
introduced at lines 703–713. Without spatial regularity in $t \in \partial\Omega^i$ on $F$ and $G$,
the terms $(\partial_\epsilon F)(0, \cdot, \zeta^i)$ and $\tilde{F}(\epsilon, \cdot, \zeta^i,
(\frac{1}{2} I + W_{\partial\Omega^i})[\psi^i](\cdot))$ in $M_2$ need not lie in
$C^{1,\alpha}(\partial\Omega^i)$, and $G(\epsilon, \cdot, \epsilon(\frac{1}{2} I +
W_{\partial\Omega^i})[\psi^i](\cdot) + \zeta^i)$ in $M_3$ need not lie in
$C^{0,\alpha}(\partial\Omega^i)$.

To type $M$ directly into the Banach target space `IntegralSystemTarget α Ωo Ωi`,
`Papers.arxiv_2211_12533.integralSystemMap` and
`Papers.arxiv_2211_12533.integralSystemMap_eq_zero_iff` (`ImplicitFunctionAnalysis.lean`) include
`HasRealAnalyticNemytskii` (`realanalhp`), and establish equivalence of $M[\epsilon, q] = 0$ with
`IsIntegralSystemSol` on all of $(-\epsilon_0, \epsilon_0)$ (in particular $(0, \epsilon_0)$).
Because every subsequent result in Sections 7–8 (Lemma 7.4 through Theorem 8.3) already assumes
(`realanalhp`), this well-typedness requirement has no downstream impact.

---

### 3. Minor Proof Note on Lemma 6.1 (label `limsyslem`, `main.tex` lines 599–605)

In the proof of Lemma 6.1, the statement itself (the auxiliary transmission problem `aux`,
`main.tex` lines 572–583) is completely valid as written. In the internal proof ansatz
(`main.tex` lines 599–604), writing $u^+ = v^+_{\Omega^i}[\phi + \mu]$ with
$V_{\Omega^i}[\mu] = \lambda^{-1} f_1$ yields on $\partial\Omega^i$ the trace jump
$u^- - \lambda u^+ = v^-_{\Omega^i}[\phi] - \lambda v^+_{\Omega^i}[\phi] - \lambda V_{\Omega^i}[\mu]
= -f_1$ rather than $+f_1$. Using $u^+ := v^+_{\Omega^i}[\phi - \mu]$ with
$V_{\Omega^i}[\mu] = \lambda^{-1} f_1$ and
$(\frac{1}{2} I + \frac{\lambda - 1}{\lambda + 1} W^*_{\partial\Omega^i})[\phi] = \frac{1}{\lambda +
1}(f_2 - (-\frac{1}{2} I + W^*_{\partial\Omega^i})[\mu])$ gives the stated boundary conditions
directly; this sign choice is used in `Papers.arxiv_2211_12533.existsUnique_exteriorAuxTransmission`
(`ExteriorTransmission.lean`).

---

### 4. Background Potential-Theory Specialization in Theorem 3.6 (label `fredalt`, `main.tex` lines 253–262)

In Section 3 (`main.tex` lines 253–262), Theorem 3.6 characterizes the null-spaces
$\mathrm{Ker}(\pm \frac{1}{2} I + W_{\partial\Omega})$ for a general bounded $C^{1,\alpha}$ domain
$\Omega$ with $N$ bounded connected interior components $\Omega_1, \dots, \Omega_N$ and $M$
bounded connected exterior components $\Omega^-_1, \dots, \Omega^-_M$ plus one unbounded exterior
component $\Omega^-_0$. In `Defs.lean`, `Papers.arxiv_2211_12533.doubleLayerHalfAdd_ker_perforated_domain`
and `Papers.arxiv_2211_12533.doubleLayerHalfSub_ker_connected` formalize the exact `↔` kernel
characterizations specialized to the two domain topologies used in the paper: (i) a single-hole
perforated domain $\Omega = \Omega^o \setminus \overline{\Omega^h}$ with connected $\Omega^h$ and
connected exterior $\mathbb{R}^n \setminus \overline{\Omega^o}$, and (ii) a single connected bounded
$C^{1,\alpha}$ domain $\Omega$. This covers every invocation of Theorem 3.6 in Sections 4–7.

## Source & Attribution

- **Title**: *Existence of solutions for a singularly perturbed nonlinear non-autonomous transmission problem*
- **Author(s)**: Riccardo Molinarolo
- **Copyright**: Copyright © 2022 Riccardo Molinarolo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.12533 (`arXiv:2211.12533`; journal publication: *Electron. J. Differential Equations*, Vol. 2019 (2019), No. 53, pp. 1–29)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Let $n \ge 3$, $\alpha \in (0, 1)$, and let $\Omega^o, \Omega^i \subseteq \mathbb{R}^n$ be bounded
open connected domains of class $C^{1,\alpha}$ with connected exteriors and $0 \in \Omega^o \cap
\Omega^i$. Fix $\epsilon_0 > 0$ such that $\epsilon \overline{\Omega^i} \subseteq \Omega^o$ for all
$\epsilon \in (-\epsilon_0, \epsilon_0)$, and denote the perforated domain by
$\Omega(\epsilon) := \Omega^o \setminus \epsilon \overline{\Omega^i}$. Given Dirichlet boundary
datum $f^o \in C^{1,\alpha}(\partial\Omega^o)$ and nonlinear non-autonomous interface functions
$F, G : (-\epsilon_0, \epsilon_0) \times \partial\Omega^i \times \mathbb{R} \to \mathbb{R}$, the
paper studies the singularly perturbed Laplace transmission problem (`princeq`):

$$\begin{cases}
\Delta u^o = 0 & \text{in } \Omega(\epsilon), \\
\Delta u^i = 0 & \text{in } \epsilon\Omega^i, \\
u^o(x) = f^o(x) & \forall x \in \partial\Omega^o, \\
u^o(x) = F(\epsilon, x/\epsilon, u^i(x)) & \forall x \in \epsilon\partial\Omega^i, \\
\nu_{\epsilon\Omega^i}(x) \cdot \nabla u^o(x) - \nu_{\epsilon\Omega^i}(x) \cdot \nabla u^i(x) = G(\epsilon, x/\epsilon, u^i(x)) & \forall x \in \epsilon\partial\Omega^i,
\end{cases}$$

for small $\epsilon > 0$, via the Functional Analytic Approach of Lanza de Cristoforis:

1. **Layer-Potential Isomorphisms & Integral Formulation (Sections 4–5)**: Harmonic pairs
   $(u^o, u^i) \in C^{1,\alpha}_{\mathrm{harm}}(\overline{\Omega(\epsilon)}) \times
   C^{1,\alpha}_{\mathrm{harm}}(\overline{\epsilon\Omega^i})$ are parameterized bijectively by
   rescaled boundary densities $(\phi^o, \phi^i, \zeta, \psi^i) \in C^{1,\alpha}(\partial\Omega^o)
   \times C^{1,\alpha}_0(\partial\Omega^i) \times \mathbb{R} \times C^{1,\alpha}(\partial\Omega^i)$,
   reducing (`princeq`) via second-order integral Taylor remainders to a non-singular
   nonlinear boundary integral system $M[\epsilon, \phi^o, \phi^i, \zeta, \psi^i] = 0$.
2. **Limiting Transmission Problem at $\epsilon = 0$ (Section 6)**: At $\epsilon = 0$, the integral
   system decouples into $\phi^o_0 = 0$ and a linear exterior-interior transmission problem in
   $(\mathbb{R}^n \setminus \overline{\Omega^i}) \times \Omega^i$ with jump parameter
   $\lambda = (\partial_\zeta F)(0, t, \zeta^i) > 0$.
3. **Real-Analytic Implicit Function Theorem & Asymptotic Continuation (Sections 7–8)**: Under real
   analyticity of the superposition (Nemytskii) operators $\mathcal{N}_F$ and $\mathcal{N}_G$, $M$
   is real analytic around $(0, q_0)$ with invertible partial Fréchet differential
   $\partial_{(\phi^o, \phi^i, \zeta, \psi^i)} M[0, q_0]$. Applying the Banach-space real-analytic
   Implicit Function Theorem yields a real-analytic density family
   $\epsilon \mapsto (\Phi^o[\epsilon], \Phi^i[\epsilon], Z[\epsilon], \Psi^i[\epsilon])$ on
   $(-\epsilon', \epsilon')$ generating a solution family $(u^o_\epsilon, u^i_\epsilon)$ for
   $\epsilon \in (0, \epsilon')$ admitting real-analytic macroscopic and microscopic representations
   across $\epsilon = 0$.

## Module Layout

| Module | LOC | Contents |
|:--- | ---: |:--- |
| [`Defs.lean`](Papers/arxiv_2211_12533/Defs.lean) | 1,202 | Sections 1–3, 5, 7, 9: domain setup, problem (`princeq`), standing hypotheses, classical potential-theory exports, and Appendix exports |
| [`PreliminaryIsomorphisms.lean`](Papers/arxiv_2211_12533/PreliminaryIsomorphisms.lean) | 1,330 | Section 4: harmonic perforated-domain and exterior-boundary layer-potential isomorphisms (Lemmas 4.1–4.2) |
| [`IntegralFormulation.lean`](Papers/arxiv_2211_12533/IntegralFormulation.lean) | 1,319 | Section 5: ansatz bijection (Proposition 5.1), integral Taylor expansions (Lemmas 5.2–5.3), integral system equivalence (Proposition 5.4) |
| [`ExteriorTransmission.lean`](Papers/arxiv_2211_12533/ExteriorTransmission.lean) | 1,102 | Section 6 Part I: `ExteriorC1Holder` carrier, exterior layer representation, and linear auxiliary transmission problem (Lemma 6.1) |
| [`LimitingSystem.lean`](Papers/arxiv_2211_12533/LimitingSystem.lean) | 700 | Section 6 Part II: limiting system (`limsys`) & (`LP`), equivalence, uniqueness, amended Theorem 6.2, and 3D counterexamples |
| [`ImplicitFunctionAnalysis.lean`](Papers/arxiv_2211_12533/ImplicitFunctionAnalysis.lean) | 1,405 | Section 7: operator $M$ (Proposition 7.1), Nemytskii differentials (Remark 7.3), analyticity of $\tilde{F}$ and $M$ (Lemma 7.4, Proposition 7.5), limiting zero-set (Proposition 7.6), linearized isomorphism (Lemma 7.7), real-analytic IFT branch (Theorem 7.8) |
| [`AnalyticRepresentation.lean`](Papers/arxiv_2211_12533/AnalyticRepresentation.lean) | 631 | Section 8: standard solution family (Definition 8.1), existence theorem (Theorem 8.2), macroscopic & microscopic real-analytic representations (Theorem 8.3 (i)–(iii)), and 3D nonlinear witness |

## Paper-to-Lean Correspondence (`namespace Papers.arxiv_2211_12533`)

| Paper Item (`main.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1 domain geometry, $\epsilon_0$, $\Omega(\epsilon)$ (`princeq` setup) | `IsTransmissionDomainPair`, `criticalRadius`, `perforatedDomain` | `Defs.lean` |
| Problem (`princeq`) | `IsTransmissionSolution` | `Defs.lean` |
| Interior Dirichlet solution $u^o$ (Section 5) | `outerDirichletSol`, `boundaryTraceCLM_outerDirichletSol`, `outerDirichletSol_eq_of_boundaryTrace` | `Defs.lean` |
| Zero-order matching (`zetaicond`) and regularity (`F1`) | `HasZeroOrderMatch`, `zeroOrderMatchConst`, `HasC2BoundaryData` | `Defs.lean` |
| Theorem 3.4 (i)–(iv) (`sdp`, single-layer properties) | `singleAndDoubleLayer_properties_singleLayer` | `Defs.lean` |
| Theorem 3.4 (v)–(viii) (`sdp`, double-layer & Green formula) | `singleAndDoubleLayer_properties_doubleLayerAndGreen` | `Defs.lean` |
| Theorem 3.5 (`Schaudercompact`, compactness of $W_{\partial\Omega}$) | `doubleLayerBoundary_isCompact` | `Defs.lean` |
| Theorem 3.6 (i)–(ii) (`fredalt`, kernels of $\pm \frac{1}{2} I + W_{\partial\Omega}$, specialized to single-hole/connected domains) | `doubleLayerHalfAdd_ker_perforated_domain`, `doubleLayerHalfSub_ker_connected` | `Defs.lean` |
| Theorem 3.7 (i)–(ii) (`frediso`, Fredholm index $0$ & $\frac{1}{2}I + \tau W^*_{\partial\Omega}$ isomorphism) | `doubleLayerHalfId_isFredholm_index_zero`, `adjointDoubleLayerPerturbCLE` | `Defs.lean` |
| Negativity identity (`Sn<0`, $\int_{\partial\Omega^h} S_n\,d\sigma < 0$) | `integral_laplaceFundamentalSolution_frontier_neg` | `PreliminaryIsomorphisms.lean` |
| Lemma 4.1 (`isolem`, perforated harmonic representation isomorphism) | `perforatedHarmonicRepCLM`, `perforatedHarmonicRepCLE` | `PreliminaryIsomorphisms.lean` |
| Lemma 4.2 (`isolem2`, inner boundary representation isomorphism) | `innerBoundaryRepCLM`, `innerBoundaryRepCLE` | `PreliminaryIsomorphisms.lean` |
| Ansatz operators $(U^o_\epsilon, U^i_\epsilon)$ (`rappsol`) & Proposition 5.1 (`rappresentsol`) | `outerAnsatzOp`, `innerAnsatzOp`, `bijective_ansatzPair` | `IntegralFormulation.lean` |
| Lemma 5.2 (`Taylem`, `Taylem.eq1`, Taylor expansion of $F$) | `taylorRemF`, `taylor_expansion_F` | `IntegralFormulation.lean` |
| Lemma 5.3 (`tayuo`, `tayuo.eq1`–`tayuo.eq2`, Taylor expansion & analyticity of $\tilde{u}^o$) | `taylorRemOuterSolOp`, `taylor_expansion_outerDirichletSol`, `taylorRemOuterSolOp_eq_coord_sum`, `analyticOnNhd_taylorRemOuterSolOp` | `IntegralFormulation.lean` |
| Proposition 5.4 (`equivsol`, `equivsol3`–`equivsol2`) & $\zeta$ integral formula | `IsIntegralSystemSol`, `isTransmissionSolution_ansatz_iff`, `integralSystemSol_zeta_eq_integral` | `IntegralFormulation.lean` |
| Lemma 6.1 (`limsyslem`, equation `aux`, linear exterior auxiliary transmission problem) | `ExteriorC1Holder`, `IsExteriorAuxTransmissionSol`, `exteriorAuxTransmission_unique`, `existsUnique_exteriorAuxTransmission` | `ExteriorTransmission.lean` |
| Limiting integral system (`limsys`) and limiting PDE (`LP`) | `IsLimitingSystemSol`, `IsLimitingTransmissionSol` | `LimitingSystem.lean` |
| Theorem 6.2 (`limsysthm`: equivalence, uniqueness, sharp repaired existence, & 3D counterexamples) | `isLimitingSystemSol_iff`, `limitingTransmissionSol_unique`, `limitingSystemSol_unique`, `existsUnique_limitingTransmissionSol`, `existsUnique_limitingSystemSol`, `exists_limitingTransmission_unsolvable_without_spatial_regularity`, `exists_limitingSystem_unsolvable_without_spatial_regularity` | `LimitingSystem.lean` |
| Proposition 7.1 (`Me=0`, nonlinear operator $M = 0$ equivalence) | `integralSystemMap`, `integralSystemMap_eq_zero_iff` | `ImplicitFunctionAnalysis.lean` |
| Definition 7.2 (Nemytskii operator $\mathcal{N}_H$) & standing hypothesis (`realanalhp`) | `nemytskiiFun`, `HasC1HolderNemytskii`, `HasHolderNemytskii`, `HasRealAnalyticNemytskii`, `nemytskiiOpF`, `nemytskiiOpG` | `Defs.lean` |
| Remark 7.3 (`differenzialeN_H`, `d_vN_Hformula`, partial differential of $\mathcal{N}_H$) | `fderiv_snd_nemytskiiC1HolderOp_apply`, `fderiv_snd_nemytskiiHolderOnHolder_apply` | `ImplicitFunctionAnalysis.lean` |
| Lemma 7.4 (`Fana`, real analyticity of $\tilde{F}$ operator) | `taylorRemFOp`, `analyticOnNhd_taylorRemFOp`, `taylorRemFOp_apply` | `ImplicitFunctionAnalysis.lean` |
| Proposition 7.5 (`Mana`, real analyticity of $M$) | `analyticOnNhd_integralSystemMap` | `ImplicitFunctionAnalysis.lean` |
| Proposition 7.6 (`M0=0`, solvability of $M[0, \cdot] = 0$) | `integralSystemMap_zero_iff_and_existsUnique`, `limitingDensityQuadruple` | `ImplicitFunctionAnalysis.lean` |
| Lemma 7.7 (`dMiso`, partial differential isomorphism $\partial_q M[0, q_0]$) | `partialZeroLinearOp`, `partialFDeriv_integralSystemMap_zero_eq`, `partialFDerivIntegralSystemMapZeroCLE` | `ImplicitFunctionAnalysis.lean` |
| Theorem 7.8 (`ThmM`, real-analytic implicit density family $(\Phi^o, \Phi^i, Z, \Psi^i)$) | `exists_analyticOnNhd_implicitDensities`, `implicitRadius`, `implicitDensities`, `analyticOnNhd_implicitDensities` | `ImplicitFunctionAnalysis.lean` |
| Definition 8.1 (`defstandardsolution`, standard solution pair $(u^o_\epsilon, u^i_\epsilon)$) | `standardOuterSol`, `standardInnerSol` | `AnalyticRepresentation.lean` |
| Theorem 8.2 (`uesol`, $(u^o_\epsilon, u^i_\epsilon)$ solves `princeq` for $\epsilon \in (0, \epsilon')$) | `isTransmissionSolution_standardSol` | `AnalyticRepresentation.lean` |
| Theorem 8.3 (i)–(iii) (`uanal`, microscopic & macroscopic real-analytic continuation representations) | `analytic_representation_standardInnerSol`, `analytic_representation_standardOuterSol_macroscopic`, `analytic_representation_standardOuterSol_microscopic` | `AnalyticRepresentation.lean` |
| Unconditional 3D nonlinear transmission witness ($F = \zeta + \zeta^2$, $G = 1 + \zeta^2$) | `exists_nonlinear_transmission_problem_witness` | `AnalyticRepresentation.lean` |
| Appendix Definitions 9.1–9.2 & Theorem 9.3 (`anal`, `Pettisint`, `Sf(w)A(tw)`) | `realAnalytic_iff_multilinear_series`, `hasIntervalPettisIntegral_iff_dual`, `pettisIntegral_starShaped_analytic` | `Defs.lean` |

## Companion `PaperLib` Infrastructure

The paper formalization builds upon seventeen paper-independent infrastructure modules across
`PaperLib/MeasureTheory/Integral/PettisDunford.lean`,
`PaperLib/Analysis/Analytic/{IsometricDescent,StarShapedIntegral}.lean`,
`PaperLib/Analysis/Harmonic/KelvinTransform.lean`,
`PaperLib/Analysis/Holder/{CkDomainNormal,DomainOperations,ClosureC1Holder,C1HolderPullback,HarmonicC1Holder,BoundaryC1Holder,BoundaryTrace,BoundaryRescaling,TwoBoundaryGluing}.lean`,
and `PaperLib/Analysis/PDE/HarmonicLayerPotential/{Defs,NonSingularOps,NonSingularAnalytic,SchauderTheory}.lean`,
together with `TauCeti.Analysis.Calculus.JointImplicitFunction` for the Banach-space real-analytic
Implicit Function Theorem.
