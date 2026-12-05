# Hilbert's Energy-Momentum Tensor Extended (`arXiv:2211.03092v1`)

Lean 4 formalization of Yakov Itin, *Hilbert's energy-momentum tensor extended* (`arXiv:2211.03092v1`, `main.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Hilbert's energy-momentum tensor extended*
- **Author(s)**: Yakov Itin
- **Copyright**: Copyright © 2022 Yakov Itin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.03092 (`arXiv:2211.03092v1`); arXiv gr-qc (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

This formalization covers all definitions, propositions, variational derivations, corollaries, and physical field-theory models in Sections 1–4 of `arXiv:2211.03092v1` on an arbitrary boundaryless $n$-dimensional $C^\infty$ manifold $M$:

- **Orientation-twisted differential forms** (`PaperLib.Geometry.Manifold.TwistedForm`): To formalize odd/twisted differential forms ($\Omega^k_{\mathrm{tw}}(M)$) without assuming global orientability of $M$, twisted $k$-forms are defined intrinsically via deck-anti-equivariant smooth $k$-forms on the double orientation cover $\widehat{M} = \mathrm{OrientationCover}(M)$, equipped with exterior derivative $d$, interior product $X \mathbin{\lrcorner} \omega$, bilateral wedge products (`wedgeLeft`, `wedgeRight`), and compactly supported top-form integration $\int_M \omega$ over non-orientable and orientable smooth manifolds alike.
- **Coframe calculus and constitutive maps** (Sections 2.1–2.2): Smooth coframes $\vartheta^\alpha \in \Omega^1(M)$ and dual vector-field frames $e_\alpha \in \mathfrak{X}(M)$ (`SmoothCoframe`), nonvanishing twisted volume elements $\mathrm{vol} \in \Omega^n_{\mathrm{tw}}(M)$ (`IsVolumeElement`, `SmoothCoframe.canonicalVolumeForm`), Proposition 1, multi-index basis and volume-contraction expansions, general local linear constitutive maps $\diamond : \Omega^p(M) \to \Omega^{n-p}_{\mathrm{tw}}(M)$ (`ConstitutiveMap`, Definition 1), Hodge-type self-adjoint constitutive maps (`HodgeTypeMap`, Definition 2), and the metric/coframe Hodge star (`SmoothCoframe.coframeHodgeDual`, `SmoothCoframe.coframeHodgeTypeMap`).
- **Variational calculus on differential forms** (Sections 2.3–2.4): Smooth one-parameter variations $\delta$ on functions, untwisted forms, and twisted forms (`HasFunVariation`, `HasUntwistedVariation`, `HasTwistedVariation`, Definition 3), coframe-component variation decomposition (Proposition 2), non-dynamical constitutive map coframe variation, and the commutator formula for $\diamond(\delta A) - \delta(\diamond A)$ (Proposition 3 and Consequences (1)–(4)).
- **Generalized Maxwell-type Lagrangians and Hilbert energy-momentum currents** (Section 3): Generalized quadratic Lagrangian $L = -\frac{1}{2} F \wedge \diamond F$, generalized Hilbert energy-momentum $(n-1)$-form $\Sigma_\alpha = \frac{1}{2}\bigl((-1)^p F \wedge (e_\alpha \mathbin{\lrcorner} \diamond F) - (e_\alpha \mathbin{\lrcorner} F) \wedge \diamond F\bigr)$, vacuum and sourced Euler–Lagrange variational equivalences via compactly supported smooth bump test perturbations, mixed energy-momentum tensor $\Theta_\alpha{}^\beta$, equivalence with Hilbert's metric energy-momentum tensor $T^{\alpha\beta}$ under symmetric metric variations (Proposition 4), trace identity $\vartheta^\alpha \wedge \Sigma_\alpha = \frac{1}{2}(n - 2p) F \wedge \diamond F$ (Proposition 5), and antisymmetric energy-momentum $(n-2)$-form $W = \eta^{\alpha\beta} e_\alpha \mathbin{\lrcorner} \Sigma_\beta$ symmetry criteria (Propositions 6 and 7).
- **Physical field theories** (Sections 4.1–4.4):
  - *Section 4.1*: Complex massive scalar field $\varphi : M \to \mathbb{C}$, scalar Lagrangian density, Klein–Gordon equation $d * d\bar{\varphi} = m^2 *\bar{\varphi}$, kinetic and mass energy-momentum $(n-1)$-forms, and trace identities.
  - *Section 4.2*: Vacuum Maxwell electromagnetism ($p = 2$, $n = 4$), inhomogeneous Maxwell equation $d * F = J$, tracelessness in $4\mathrm{D}$, explicit mixed tensor $\Theta_\alpha{}^\beta$, and symmetry $W = 0$ for the metric Hodge star.
  - *Section 4.3*: Premetric electromagnetism in $4\mathrm{D}$, including the complete linear-algebraic Hehl–Obukhov $36 = 20 + 15 + 1$ irreducible decomposition into principal ($20$), skewon ($15$), and axion ($1$) constitutive subspaces, vanishing of the skewon Maxwell Lagrangian, vanishing of the axion Hilbert energy-momentum current, field equations, and tracelessness.
  - *Section 4.4*: Premetric teleparallel gravity, coframe field strength $F^\alpha = d\vartheta^\alpha$, Bianchi identity $dF^\alpha = 0$, skew-symmetric excitation $H_\alpha = \frac{1}{2} H_\alpha{}^{\mu\nu} (e_\mu \mathbin{\lrcorner} e_\nu \mathbin{\lrcorner} \mathrm{vol})$, gravitational energy-momentum current ${}^{(\mathrm{gr})}\Sigma_\alpha$, variational identity, and matter-coupled teleparallel field equation $dH_\alpha - {}^{(\mathrm{gr})}\Sigma_\alpha = {}^{(\mathrm{mat})}\Sigma_\alpha$.

Minor typographical and sign-convention discrepancies noted during formalization (none of which obstruct the paper's core propositions) are documented collegially in [Formalization Notes](#formalization-notes), alongside machine-checked counterexamples and exact repaired statements.

## Module Overview

- [`Papers/arxiv_2211_03092.lean`](Papers/arxiv_2211_03092/): Umbrella module re-exporting all eight submodules.
- [`CoframeBasis.lean`](Papers/arxiv_2211_03092/CoframeBasis.lean): Smooth coframes, volume elements, Proposition 1, and untwisted/twisted basis expansions (Section 2.1).
- [`ConstitutiveMap.lean`](Papers/arxiv_2211_03092/ConstitutiveMap.lean): Volume-contraction expansion, `ConstitutiveMap` (Definition 1), `HodgeTypeMap` (Definition 2), and coframe Hodge star (Section 2.2).
- [`FormVariation.lean`](Papers/arxiv_2211_03092/FormVariation.lean): Smooth one-parameter form variations (Definition 3) and Proposition 2 (Section 2.3).
- [`VariationIdentity.lean`](Papers/arxiv_2211_03092/VariationIdentity.lean): Non-dynamical coframe variation, Proposition 3, and Consequences (1)–(4) (Section 2.4).
- [`MaxwellTensor.lean`](Papers/arxiv_2211_03092/MaxwellTensor.lean): Generalized Maxwell Lagrangian, Hilbert energy-momentum current, Euler–Lagrange equations, and Propositions 4–7 (Section 3).
- [`ScalarField.lean`](Papers/arxiv_2211_03092/ScalarField.lean): Canonical coframe volume forms, Euclidean and $4\mathrm{D}$ Minkowski witnesses, and the complex massive scalar field (Section 4.1).
- [`VacuumElectromagnetism.lean`](Papers/arxiv_2211_03092/VacuumElectromagnetism.lean): Vacuum Maxwell electromagnetism, mixed energy-momentum tensor, and symmetry $W = 0$ (Section 4.2).
- [`PremetricModels.lean`](Papers/arxiv_2211_03092/PremetricModels.lean): Premetric electromagnetism ($36 = 20 + 15 + 1$ decomposition) and premetric teleparallel gravity (Sections 4.3–4.4).
- [`PaperLib/Geometry/Manifold/TwistedForm.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Manifold/TwistedForm.lean): Reusable foundation for orientation-twisted differential forms and integration on smooth manifolds.

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Mathematical Statement | Lean Declaration (`Papers.arxiv_2211_03092`) |
| :--- | :--- | :--- |
| Sec. 2.1, Eqs. (8)–(13) | Coframe $\vartheta^\alpha$, frame $e_\alpha$, interior-wedge Leibniz rules | `SmoothCoframe`, `SmoothCoframe.interior_coframe`, `interior_wedge_oneForm_untwisted`, `interior_wedge_oneForm_twisted` |
| Sec. 2.1, **Proposition 1**, Eq. (17) (first identity) | $\sum_\alpha \vartheta^\alpha \wedge (e_\alpha \mathbin{\lrcorner} \Phi) = k\,\Phi$ | `SmoothCoframe.sum_coframe_wedge_interior_untwisted`, `SmoothCoframe.sum_coframe_wedge_interior_twisted` |
| Sec. 2.1, **Proposition 1**, Eq. (17) (second identity) | $\sum_\alpha e_\alpha \mathbin{\lrcorner} (\vartheta^\alpha \wedge \Phi) = (n - k)\,\Phi$ | `SmoothCoframe.sum_interior_coframe_wedge_untwisted`, `SmoothCoframe.sum_interior_coframe_wedge_twisted` |
| Sec. 2.1, Eq. (19) | $\vartheta^\alpha \wedge (e_\beta \mathbin{\lrcorner} \Phi) = \delta^\alpha_\beta \Phi$ for $n$-forms $\Phi$ | `SmoothCoframe.coframe_wedge_interior_top_untwisted`, `SmoothCoframe.coframe_wedge_interior_top_twisted` |
| Sec. 2.1, Eq. (14) | Strictly increasing multi-index basis expansion of $k$-forms | `SmoothCoframe.untwistedExpansion`, `SmoothCoframe.twistedExpansion` |
| Sec. 2.1, Eq. (15) | Volume-contraction expansion $\Phi = \sum_I \widetilde{\Phi}^I (e_{i_m} \mathbin{\lrcorner} \cdots e_{i_1} \mathbin{\lrcorner} \mathrm{vol})$ ($m = n - k$) | `SmoothCoframe.volumeContractionExpansion` |
| Sec. 2.2, **Definition 1**, Eqs. (20)–(21) | Local $C^\infty(M)$-linear constitutive map $\diamond : \Omega^p(M) \to \Omega^q_{\mathrm{tw}}(M)$ | `ConstitutiveMap`, `UntwistedConstitutiveMap`, `TwistedConstitutiveMap` |
| Sec. 2.2, **Definition 2**, Eq. (27) | Hodge-type map $\diamond : \Omega^p(M) \to \Omega^{n-p}_{\mathrm{tw}}(M)$ with $\Phi \wedge \diamond\Psi = \Psi \wedge \diamond\Phi$ | `HodgeTypeMap`, `HodgeTypeMap.wedge_selfAdjoint`, `SmoothCoframe.coframeHodgeTypeMap` |
| Sec. 2.3, **Definition 3**, Eqs. (28)–(32) | Smooth variation $\delta$, $\mathbb{R}$-linearity, graded Leibniz rule, $\delta d = d\delta$ | `HasFunVariation`, `HasUntwistedVariation`, `HasTwistedVariation`, `HasUntwistedVariation.wedge`, `hasUntwistedVariation_extDeriv_affine` |
| Sec. 2.3, **Proposition 2**, Eq. (33) | $\delta A = \frac{1}{p!}\delta A_{\alpha_1\dots\alpha_p}\vartheta^{\alpha_1\dots\alpha_p} + \delta\vartheta^\alpha \wedge (e_\alpha \mathbin{\lrcorner} A)$ | `SmoothCoframe.untwisted_variation_expansion`, `SmoothCoframe.oneForm_variation_expansion` |
| Sec. 2.4, Eqs. (37)–(38) | Coframe variation of non-dynamical constitutive map on basis forms | `IsNonDynamicalTwistedMap`, `nonDynamical_coframe_variation_twisted`, `SmoothCoframe.isNonDynamicalTwistedMap_coframeHodgeDual` |
| Sec. 2.4, **Proposition 3**, Eqs. (39), (42) | $\diamond(\delta A) - \delta(\diamond A) = \diamond(\delta\vartheta^\alpha \wedge (e_\alpha \mathbin{\lrcorner} A)) - \delta\vartheta^\alpha \wedge (e_\alpha \mathbin{\lrcorner} \diamond A)$ | `variation_commutator_twisted`, `variation_mapped_twisted`, `variation_commutator_untwisted` |
| Sec. 2.4, Consequences (1)–(4), Eqs. (43)–(47) | Degree $0$ / $n$ specializations, matrix coframe variation $\delta\vartheta^\alpha = \varepsilon^\alpha_\beta \vartheta^\beta$, scalar scaling $\varepsilon\,\vartheta^\alpha$ | `variation_mapped_zero_source_twisted`, `variation_mapped_zero_target_twisted`, `variation_mapped_matrix_coframe_twisted`, `variation_commutator_scalar_coframe_twisted`, `variation_commutes_scalar_coframe_of_deg_eq_twisted` |
| Sec. 3.1, Eqs. (48), (59), (61)–(62) | Maxwell-type Lagrangian $L = -\frac{1}{2}F \wedge \diamond F$ and Hilbert current $\Sigma_\alpha$ | `maxwellLagrangianForm`, `hilbertCurrent`, `hilbertCurrent_eq_interior_lagrangian_add`, `hilbertCurrent_eq_neg_interior_lagrangian_sub` |
| Sec. 3.1, Eqs. (52), (57), (65) | Variational formula for $\delta L$, vacuum ($d\diamond F = 0$) and sourced ($d\diamond F = (-1)^{p-1} J$) Euler–Lagrange equivalences | `maxwellLagrangian_variation`, `euler_lagrange_vacuum_iff`, `euler_lagrange_sourced_iff` |
| Sec. 3.2, Eqs. (68)–(69) | Mixed energy-momentum tensor $\vartheta^\beta \wedge \Sigma_\alpha = \Theta_\alpha{}^\beta\,\mathrm{vol}$ | `energyMomentumMixedTensor`, `coframe_wedge_current_eq_mixedTensor`, `current_eq_sum_mixedTensor_interior_vol` |
| Sec. 3.2, **Proposition 4**, Eq. (73) | Equivalence $T^{\alpha\beta} = \frac{1}{2}(\eta^{\alpha\mu}\Theta_\mu{}^\beta + \eta^{\beta\mu}\Theta_\mu{}^\alpha)$ under metric variation $\delta g_{\alpha\beta}$ | `hilbert_tensor_eq_current_symmetrization` |
| Sec. 3.3, **Proposition 5**, Eq. (87) | Trace identity $\sum_\alpha \vartheta^\alpha \wedge \Sigma_\alpha = \frac{1}{2}(n - 2p)\,F \wedge \diamond F$ and tracelessness iff $n = 2p$ or $L = 0$ | `sum_coframe_wedge_hilbertCurrent`, `hilbertCurrent_traceless_iff` |
| Sec. 3.4, **Proposition 6** | $W = \sum_{\alpha,\beta} \eta^{\alpha\beta} e_\alpha \mathbin{\lrcorner} \Sigma_\beta = 0 \iff \Theta^{\alpha\beta} = \Theta^{\beta\alpha}$ | `skewCurrentForm`, `energyMomentumRaisedTensor`, `skewCurrentForm_eq_zero_iff_raisedTensor_symm` |
| Sec. 3.4, **Proposition 7**, Eq. (94) | Explicit $W$ formula for generalized Maxwell-type models | `skewCurrentForm_hilbertCurrent` |
| Sec. 4.1, Eqs. (97)–(104) | Complex massive scalar field Lagrangian, Klein–Gordon equation, kinetic/mass currents, and trace | `complexScalarLagrangian_eq_scalar_vol`, `complexScalar_fieldEquation_iff_re_im`, `complexScalarKineticCurrent_eq_components`, `scalarMassCurrent_canonical`, `scalarMassCurrent_positiveDual`, `complexScalar_trace_canonical`, `complexScalar_trace_positiveDual` |
| Sec. 4.2, Eqs. (105)–(110) | Vacuum electromagnetism ($p = 2$, $n = 4$): field equation, Hilbert current, trace, mixed tensor, and $W = 0$ | `vacuumEM_eulerLagrange_iff`, `vacuumEM_minusCoupling_eulerLagrange_iff`, `vacuumEM_hilbertCurrent_eq`, `vacuumEM_hilbertCurrent_traceless`, `twoForm_mixedTensor_eq`, `skewCurrentForm_coframeHodgeDual_twoForm_eq_zero` |
| Sec. 4.3, Eqs. (111)–(121) | Premetric electromagnetism: Hehl–Obukhov $36 = 20 + 15 + 1$ decomposition, skewon/axion vanishing, field equation, current, trace | `hehl_obukhov_decomposition`, `finrank_premetricEMSubmodule`, `finrank_principalSubmodule`, `finrank_skewonSubmodule`, `finrank_axionSubmodule`, `skewon_lagrangian_eq_zero`, `axion_hilbertCurrent_eq_zero`, `premetricEM_eulerLagrange_iff`, `premetricEM_hilbertCurrent_eq`, `premetricEM_hilbertCurrent_traceless` |
| Sec. 4.4, Eqs. (122)–(131) | Premetric teleparallel gravity: $dF^\alpha = 0$, excitation $H_\alpha$, current ${}^{(\mathrm{gr})}\Sigma_\alpha$, variation, and field equation $dH_\alpha - {}^{(\mathrm{gr})}\Sigma_\alpha = {}^{(\mathrm{mat})}\Sigma_\alpha$ | `gravFieldStrength`, `extDeriv_gravFieldStrength`, `gravExcitationForm`, `gravLagrangianForm`, `gravEnergyMomentumCurrent_eq`, `premetricGravity_lagrangian_variation`, `premetricGravity_fieldEquation_iff` |

## Verification

All modules compile without warnings (`-DwarningAsError=true`), depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and pass static, module-system, and linter checks.

## Formalization Notes

During the Lean 4 formalization of Yakov Itin, *Hilbert's energy-momentum tensor extended* (`arXiv:2211.03092v1`, `main.tex`), several minor typographical, index-placement, and sign-convention discrepancies were identified. None of these affect the validity of the paper's seven propositions or main variational framework; each item is repaired in the formalization and, where a literal reading would fail on concrete inputs, accompanied by an explicit counterexample under standard Lean axioms.

### 1. Graded Commutativity Exponent in Eq. (9) (`main.tex`, line 142)

- **Source location**: `arXiv:2211.03092v1`, Section 2.1, Eq. (9) (`main.tex:142`).
- **Discrepancy**: Eq. (9) prints $\Phi \wedge \Psi = (-1)^{k + \ell} \Psi \wedge \Phi$ for a $k$-form $\Phi$ and an $\ell$-form $\Psi$, whereas graded commutativity of the exterior product carries the product exponent $(-1)^{k\ell}$ (for instance, when $k = 2$ and $\ell = 1$, $(-1)^{2+1} = -1$ whereas $\Phi \wedge \Psi = +\Psi \wedge \Phi$).
- **Resolution**: Formalized with the standard graded sign $(-1)^{k\ell}$ in [`Papers.arxiv_2211_03092.wedge_comm_castUntwisted`](Papers/arxiv_2211_03092/CoframeBasis.lean) (building on `SmoothForm.wedge_comm` and `TwistedForm.wedgeLeft_comm_wedgeRight`).

### 2. Number of Interior Contractions in Eq. (15) (`main.tex`, line 169)

- **Source location**: `arXiv:2211.03092v1`, Section 2.1, Eq. (15) (`main.tex:169`).
- **Discrepancy**: For a $k$-form $\Phi$ on an $n$-manifold, Eq. (15) writes $k$ interior contractions $e_{i_1} \mathbin{\lrcorner} \cdots \mathbin{\lrcorner} e_{i_k} \mathbin{\lrcorner} \mathrm{vol}$, which has form degree $n - k$ rather than $k$.
- **Resolution**: [`Papers.arxiv_2211_03092.SmoothCoframe.volumeContractionExpansion`](Papers/arxiv_2211_03092/ConstitutiveMap.lean) indexes the expansion over strictly increasing tuples of complementary length $m = n - k$ (with $n = k + m$), yielding an identity of $k$-forms:
  $$\Phi = \sum_{i_1 < \dots < i_m} \widetilde{\Phi}^{i_1 \dots i_m} (e_{i_m} \mathbin{\lrcorner} \cdots \mathbin{\lrcorner} e_{i_1} \mathbin{\lrcorner} \mathrm{vol}).$$

### 3. Dummy- vs. Free-Index Placement in Eq. (37) (`main.tex`, line 315)

- **Source location**: `arXiv:2211.03092v1`, Section 2.4, Eq. (37) (`main.tex:315`).
- **Discrepancy**: For a single basis $1$-form $\vartheta^\alpha$, Eq. (37) writes $\delta(\diamond\vartheta^\alpha) = \delta\vartheta^\alpha \wedge (e_\mu \mathbin{\lrcorner} \diamond\vartheta^\mu)$, leaving $\alpha$ uncontracted on $\delta\vartheta^\alpha$ and contracting $\mu$ inside $e_\mu \mathbin{\lrcorner} \diamond\vartheta^\mu$. Applying Proposition 2 (Eq. (33)) to the $(n-1)$-form $\diamond\vartheta^\alpha$ with $\delta(\diamond\vartheta^\alpha)_{i_1\dots i_{n-1}} = 0$ instead sums $\mu$ across the wedge factor and keeps $\alpha$ inside $\diamond\vartheta^\alpha$:
  $$\delta(\diamond\vartheta^\alpha) = \sum_\mu \delta\vartheta^\mu \wedge (e_\mu \mathbin{\lrcorner} \diamond\vartheta^\alpha).$$
  Notice that the subsequent multi-index Eq. (38) (`main.tex:321`) and Proposition 3 (Eq. (39)) already use the summed index $\delta\vartheta^\mu \wedge (e_\mu \mathbin{\lrcorner} \diamond\vartheta^{\alpha_1\dots\alpha_p})$.
- **Resolution**: Formalized accurately as $\sum_\mu \delta\vartheta^\mu \wedge (e_\mu \mathbin{\lrcorner} \diamond(\text{basisForm}\;I))$ in [`Papers.arxiv_2211_03092.IsNonDynamicalTwistedMap`](Papers/arxiv_2211_03092/VariationIdentity.lean) and specialized to $p = 1$ in [`Papers.arxiv_2211_03092.nonDynamical_coframe_variation_twisted`](Papers/arxiv_2211_03092/VariationIdentity.lean).

### 4. Scalar Coframe Variation Commutator in Consequence (4), Eq. (47) (`main.tex`, lines 371–373)

- **Source location**: `arXiv:2211.03092v1`, Section 2.4, Consequence (4), Eq. (47) (`main.tex:371–373`).
- **Discrepancy**: Under a conformal/scalar coframe variation $\delta\vartheta^\alpha = \varepsilon\,\vartheta^\alpha$ for a constitutive map $\diamond : \Omega^p(M) \to \Omega^q_{\mathrm{tw}}(M)$ (typically $q = n - p$), Proposition 1 (Eq. (17)) gives $\sum_\alpha \vartheta^\alpha \wedge (e_\alpha \mathbin{\lrcorner} A) = p\,A$ and $\sum_\alpha \vartheta^\alpha \wedge (e_\alpha \mathbin{\lrcorner} \diamond A) = q\,\diamond A$. Substituting these into Eq. (46) yields
  $$\diamond(\delta A) - \delta(\diamond A) = (p - q)\,\varepsilon\,\diamond A,$$
  which vanishes identically when $p = q$ (e.g. middle degree $p = n/2$, such as $p = 2$ in $n = 4$ electromagnetism), rather than for arbitrary degrees $p \neq q$.
- **Counterexamples**:
  - [`Papers.arxiv_2211_03092.not_variation_commutes_scalar_coframe_untwisted`](Papers/arxiv_2211_03092/VariationIdentity.lean) shows that on any nonempty smooth manifold $M$ of dimension $n > 0$ with $p = 1$, $q = 0$, $D_s(\theta) = e_{\alpha_0}(s) \mathbin{\lrcorner} \theta$, and $\varepsilon \equiv 1$, $\diamond(\delta A) \neq \delta(\diamond A)$.
  - [`Papers.arxiv_2211_03092.not_variation_commutes_scalar_coframe_minkowskiHodge`](Papers/arxiv_2211_03092/ScalarField.lean) shows that for the $4\mathrm{D}$ Minkowski Hodge star $* : \Omega^0(\mathbb{R}^4) \to \Omega^4_{\mathrm{tw}}(\mathbb{R}^4)$ ($p = 0 \neq 4 = q$) with constant scalar $A \equiv 1$ and $\varepsilon \equiv 1$, $*\delta A \neq \delta(*A)$.
- **Repairs**: [`Papers.arxiv_2211_03092.variation_commutator_scalar_coframe_twisted`](Papers/arxiv_2211_03092/VariationIdentity.lean) and [`Papers.arxiv_2211_03092.variation_commutator_scalar_coframe_untwisted`](Papers/arxiv_2211_03092/VariationIdentity.lean) prove the exact $(p - q)\,\varepsilon\,\diamond A$ identity for all degrees $p, q$, and [`Papers.arxiv_2211_03092.variation_commutes_scalar_coframe_of_deg_eq_twisted`](Papers/arxiv_2211_03092/VariationIdentity.lean) proves exact commutativity $\diamond(\delta A) = \delta(\diamond A)$ whenever $p = q$.

### 5. Parity Sign $(-1)^n$ When Reordering $\delta\vartheta^\alpha \wedge \Sigma_\alpha$ (Eqs. (52) and (67))

- **Source location**: `arXiv:2211.03092v1`, Section 3.1, Eq. (52) (`main.tex:407`) and Section 3.2, Eq. (67) (`main.tex:487`).
- **Discrepancy**: In Eq. (52), the coframe variation term of $\delta L$ is $-\sum_\alpha \delta\vartheta^\alpha \wedge \Sigma_\alpha$. Since $\delta\vartheta^\alpha$ is a $1$-form and $\Sigma_\alpha$ is an $(n-1)$-form, graded commutativity gives $\delta\vartheta^\alpha \wedge \Sigma_\alpha = (-1)^{n-1} \Sigma_\alpha \wedge \delta\vartheta^\alpha$, so $-\delta\vartheta^\alpha \wedge \Sigma_\alpha = (-1)^n \Sigma_\alpha \wedge \delta\vartheta^\alpha$. This equals $+\Sigma_\alpha \wedge \delta\vartheta^\alpha$ (as written in Eq. (67)) in even dimension $n$ (in particular $n = 4$), and carries a minus sign in odd dimension $n$.
- **Resolution**: [`Papers.arxiv_2211_03092.maxwellLagrangian_variation`](Papers/arxiv_2211_03092/MaxwellTensor.lean) proves Eq. (52) with $-\sum_\alpha \delta\vartheta^\alpha \wedge \Sigma_\alpha$ in all dimensions $n$, and [`Papers.arxiv_2211_03092.coframe_variation_wedgeRight_hilbertCurrent`](Papers/arxiv_2211_03092/MaxwellTensor.lean) records the exact identity $-\delta\vartheta^\alpha \wedge \Sigma_\alpha = (-1)^n \Sigma_\alpha \wedge \delta\vartheta^\alpha$.

### 6. Typographical Factor $F$ vs. $\diamond F$ in Proof Step Eq. (90) (`main.tex`, line 614)

- **Source location**: `arXiv:2211.03092v1`, Section 3.3, proof of Proposition 5, Eq. (90) (`main.tex:614`).
- **Discrepancy**: Intermediate display Eq. (90) prints $\vartheta^\alpha \wedge (e_\alpha \mathbin{\lrcorner} \diamond F) = (n - p) F$ instead of $(n - p)\,\diamond F$. The next line (Eq. (91)) accurately substitutes $(n - p)\,\diamond F$ to obtain Proposition 5 (Eq. (87)).
- **Resolution**: Proposition 5 (Eq. (87)) holds without modification and is proved in [`Papers.arxiv_2211_03092.sum_coframe_wedge_hilbertCurrent`](Papers/arxiv_2211_03092/MaxwellTensor.lean).

### 7. Mass-Term Constitutive Sign in Section 4.1 (Eqs. (97), (103), and (104))

- **Source location**: `arXiv:2211.03092v1`, Section 4.1, Eq. (97) (`main.tex:671`), Eq. (103) (`main.tex:709–713`), and Eq. (104) (`main.tex:721–722`).
- **Discrepancy**: In Eq. (97), the complex massive scalar Lagrangian is written $L = +\frac{1}{2} d\varphi \wedge *d\bar{\varphi} + \frac{1}{2} m^2 \varphi *\bar{\varphi} = {}^{(1)}L + {}^{(2)}L$ with ${}^{(2)}L = +\frac{1}{2}m^2 \varphi *\bar{\varphi}$ (which yields the Klein–Gordon equation $d * d\bar{\varphi} = m^2 *\bar{\varphi}$ in Eq. (100)). Matching ${}^{(2)}L$ to the canonical template $-\frac{1}{2}\varphi \wedge \diamond\varphi$ requires $\diamond\varphi = -m^2 *\bar{\varphi}$, giving ${}^{(2)}\Sigma_\alpha = -\frac{1}{2}m^2 |\varphi|^2 (e_\alpha \mathbin{\lrcorner} \mathrm{vol})$, total current $\Sigma_\alpha = {}^{(1)}\Sigma_\alpha + {}^{(2)}\Sigma_\alpha$ with $-\frac{1}{2}m^2 |\varphi|^2$, and trace $\vartheta^\alpha \wedge \Sigma_\alpha = \bigl(-\frac{n-2}{2} g^{\alpha\beta}\varphi_{,\alpha}\bar{\varphi}_{,\beta} - \frac{n}{2}m^2 |\varphi|^2\bigr)\,\mathrm{vol}$. On line 709, the text sets $\diamond\varphi = +m^2 *\bar{\varphi}$ (corresponding to $-\frac{1}{2}m^2 \varphi *\bar{\varphi}$), which flips the mass sign in Eq. (103) and Eq. (104).
- **Resolution**: Both sign conventions are formalized explicitly: [`Papers.arxiv_2211_03092.scalarMassCurrent_canonical`](Papers/arxiv_2211_03092/ScalarField.lean) and [`Papers.arxiv_2211_03092.complexScalar_trace_canonical`](Papers/arxiv_2211_03092/ScalarField.lean) treat the canonical sign matching Eq. (97), while [`Papers.arxiv_2211_03092.scalarMassCurrent_positiveDual`](Papers/arxiv_2211_03092/ScalarField.lean) and [`Papers.arxiv_2211_03092.complexScalar_trace_positiveDual`](Papers/arxiv_2211_03092/ScalarField.lean) verify the $+\diamond\varphi$ formulas printed in Eqs. (103) and (104). Meanwhile, [`Papers.arxiv_2211_03092.complexScalar_fieldEquation_iff_re_im`](Papers/arxiv_2211_03092/ScalarField.lean) proves the exact Klein–Gordon equation Eq. (100) directly from Eq. (97).

### 8. Source Coupling Sign and Mixed-Tensor Prefactor in Section 4.2 (Eqs. (106)–(107) and (110))

- **Source location**: `arXiv:2211.03092v1`, Section 4.2, Eqs. (106), (107), and (110) (`main.tex:740, 745, 761–764`).
- **Discrepancies**:
  1. Eq. (106) (`main.tex:740`) writes $L = -\frac{1}{2} F \wedge *F - A \wedge J$ while Eq. (107) (`main.tex:745`) writes $d * F = J$. Since $p = 2$ gives $(-1)^{p-1} = -1$ in Eq. (65), $-A \wedge J$ yields $d * F = -J$, whereas $+A \wedge J$ yields $d * F = J$.
  2. Eq. (110) (`main.tex:763`, marked `%{\color{red}@@@@@}` in `main.tex:761`) writes $T_\alpha{}^\beta = \mathcal{L}\,\delta_\alpha^\beta - \frac{1}{2} F_{\alpha\mu} H^{\mu\beta}$. With $\vartheta^\beta \wedge \Sigma_\alpha = \Theta_\alpha{}^\beta\,\mathrm{vol}$ (Eq. (69)), $\Sigma_\alpha = \frac{1}{2}\bigl((e_\alpha \mathbin{\lrcorner} H) \wedge F - (e_\alpha \mathbin{\lrcorner} F) \wedge H\bigr)$ (Eq. (108) up to overall current sign), and $L = \mathcal{L}\,\mathrm{vol}$ where $\mathcal{L} = -\frac{1}{4} F_{\mu\nu} H^{\mu\nu}$, both terms in $\Sigma_\alpha$ contribute $-\frac{1}{2}\sum_\mu F_{\alpha\mu} H^{\mu\beta}$ plus the trace piece, combining to $-1$ rather than $-\frac{1}{2}$:
     $$\Theta_\alpha{}^\beta = -\mathcal{L}\,\delta_\alpha^\beta - \sum_\mu F_{\alpha\mu} H^{\mu\beta} = \frac{1}{4}\delta_\alpha^\beta \sum_{\mu,\nu} F_{\mu\nu} H^{\mu\nu} - \sum_\mu F_{\alpha\mu} H^{\mu\beta}$$
     (whose $4\mathrm{D}$ trace is $\sum_\alpha \Theta_\alpha{}^\alpha = \frac{4}{4}\sum_{\mu,\nu} F_{\mu\nu} H^{\mu\nu} - \sum_{\alpha,\mu} F_{\alpha\mu} H^{\mu\alpha} = 0$, matching Section 4.2 (`main.tex:752`), whereas $-\frac{1}{2}$ fails to be traceless).
- **Counterexample**: [`Papers.arxiv_2211_03092.not_em_mixedTensor_half_factor_minkowski`](Papers/arxiv_2211_03092/VacuumElectromagnetism.lean) constructs an explicit constant magnetic $2$-form $F = dx^1 \wedge dx^2$ on $4\mathrm{D}$ Minkowski space $\mathbb{R}^{1,3}$ for which neither $\mathcal{L}\delta_\alpha^\beta - \frac{1}{2}\sum_\mu F_{\alpha\mu} H^{\mu\beta}$ nor $-\mathcal{L}\delta_\alpha^\beta - \frac{1}{2}\sum_\mu F_{\alpha\mu} H^{\mu\beta}$ equals $\Theta_\alpha{}^\beta$.
- **Repairs**: [`Papers.arxiv_2211_03092.vacuumEM_eulerLagrange_iff`](Papers/arxiv_2211_03092/VacuumElectromagnetism.lean) ($+A \wedge J \iff d * F = J$) and [`Papers.arxiv_2211_03092.vacuumEM_minusCoupling_eulerLagrange_iff`](Papers/arxiv_2211_03092/VacuumElectromagnetism.lean) ($-A \wedge J \iff d * F = -J$) cover both source couplings, and [`Papers.arxiv_2211_03092.twoForm_mixedTensor_eq`](Papers/arxiv_2211_03092/VacuumElectromagnetism.lean) proves the exact mixed-tensor identity $\Theta_\alpha{}^\beta = -\mathcal{L}\,\delta_\alpha^\beta - \sum_\mu F_{\alpha\mu} H^{\mu\beta}$ for any $2$-form $F$ and $(n-2)$-form $H = \diamond F$.
