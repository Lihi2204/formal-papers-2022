# PDM Klein–Gordon Particles in Gödel-Type Som–Raychaudhuri Cosmic String Spacetime Background (`arXiv:2204.13298v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of O. Mustafa's paper studying spin-0 Klein–Gordon (KG) oscillators and position-dependent mass (PDM) Klein–Gordon particles with Lorentz 4-vector, Lorentz scalar, and magnetic interactions in Som–Raychaudhuri (SR) and pseudo-Gödel cosmic string spacetimes.

All definitions, intermediate derivations, separation theorems, eigenfunction solutions, spectral branches, limiting cases, and seven source statement discrepancies (with compiling counterexamples and sharp repairs) across Sections 1–5 (`main.tex`, `arXiv:2204.13298v1`) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no open-conjecture assumptions.

## Source & Attribution

- **Title**: *PDM Klein-Gordon particles in Gödel-type Som-Raychaudhuri cosmic string spacetime background*
- **Author(s)**: O. Mustafa
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2204.13298 (`arXiv:2204.13298v1`); DOI: https://doi.org/10.1140/epjp/s13360-022-03630-6; Eur. Phys. J. Plus 138 (2023) 21
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2204.13298v1` (compiled `main.tex`, lines 1–1034).
- **Namespace**: All declarations live in `namespace Papers.arxiv_2204_13298`, re-exported via [`Papers/arxiv_2204_13298.lean`](Papers/arxiv_2204_13298/).
- **Normalizability & statement repairs**: Seven discrepancies identified in `arXiv:2204.13298v1` (background Eq. (1) cross-term limit, KG-oscillator and PDM negative-energy frequency sign branches, covariant PDM operator ordering in Eq. (23), Coulombic linear `+B̃` sign in §§4.1 & 4.3, Whittaker/Kummer exponential sign and argument factor in §4.2, centrifugal sign in Eq. (52), and missing `√(Ω² + ξ²)` in Eq. (56)) are disproved by explicit Lean counterexamples and replaced with repaired theorems; see [Formalization Notes](#formalization-notes).

## Section-to-Module Map

| Source section (`main.tex`) | Module | Formalized content |
| :--- | :--- | :--- |
| §1 (Eqs. (1)–(3)), §3 geometry (Eqs. (12)–(16)) | [`Papers/arxiv_2204_13298/Spacetime.lean`](Papers/arxiv_2204_13298/Spacetime.lean) | Coordinate chart `srOpen = {x \| 0 < x 1}`; SR metric `srMetric`, inverse, determinant `-α² r²`, `(3,1)` Lorentzian structure (`srContMetric`, `isLorentzianMetric_srContMetric`), closed timelike circles for `1 < Ω² r²`; pseudo-Gödel metric `pseudoSrMetric`, pullback identity `pseudoSr_pullback_eq`; Fréchet partials `coordPartial` and covariant KG operator `kleinGordonOp`; Eq. (1) cross-term limit counterexample and repair. |
| §2 (Eqs. (4)–(11)), §3 isospectrality (Eqs. (17)–(19)) | [`Papers/arxiv_2204_13298/KGOscillator.lean`](Papers/arxiv_2204_13298/KGOscillator.lean) | Separation `kleinGordonOp_srMetric_eq_m2_iff_radialODE`; Laguerre–Sturm radial eigenfunctions `srOscRadialEigenfun` (`ODE.laguerreSturmFunction`), `L²` unit norm, decay at `0⁺` and `∞`; sharp spectrum `srOscEnergySharp` (`ω̃ = \|Ω E\| > 0`), charge-conjugation symmetry, zero-vorticity rest limit, negative-energy normalizability counterexample; pseudo-Gödel invariance and isospectrality `pseudoSr_isospectrality_radODE`, `pseudoSr_isospectrality_eigenfun`. |
| §4 intro (Eqs. (20)–(27)), `M(r)` examples (Eqs. (28)–(29), (50)–(51)) | [`Papers/arxiv_2204_13298/PDMGeneral.lean`](Papers/arxiv_2204_13298/PDMGeneral.lean) | Gauge-covariant `gaugeCovariantDeriv` and PDM-covariant `pdmCovariantDeriv`; Eq. (23) vs. Eq. (24) operator-ordering counterexample `pdmKleinGordonOp_literal_ne_general` and symmetric ordering identity `pdmKleinGordonOp_srMetric_repaired_eq_general`; effective potential `pdmEffPotential`, separation `pdmKleinGordon_sep_iff_radialEq`, and `M(r)` for `exp(4 β r)` and `exp(2 ξ E r²)`. |
| §4.1 (Eqs. (28)–(36)), §4.3 (Eqs. (44)–(49)), §5 Remarks 1 & 3 | [`Papers/arxiv_2204_13298/BiconfluentHeunCoulomb.lean`](Papers/arxiv_2204_13298/BiconfluentHeunCoulomb.lean) | Coulombic PDM–KG separation `pdmKleinGordon_coulombFourPot_iff_radialODE`, Coulombic linear-term sign and discriminant disproofs; Ronveaux biconfluent Heun (`ODE.IsBiconfluentHeunODESolOn`) and Fernández ODE bridges; polynomial degree constraint `isBiconfluentHeunODESolOn_poly_gamma'_eq`, `nr = 0` CES iff `isBiconfluentHeunODESolOn_const_one_ces_iff`, 4D `L²` ground-state witness `pdmKleinGordon_coulomb_ces_zero_witness`; zero-vorticity non-collapse, KG-oscillator limit, and equally mixed `V = S = β₀ / r` §4.3 case. |
| §4.2 (Eqs. (37)–(43)), §4.4 (Eqs. (50)–(56)), §5 Remarks 2 & 4 | [`Papers/arxiv_2204_13298/ZeroVorticityCoulomb.lean`](Papers/arxiv_2204_13298/ZeroVorticityCoulomb.lean) | Zero-vorticity (`Ω = 0`) Coulombic separation; `zeroVortCoulombRadialEigenfun` bridged to `Real.whittakerM`, `Complex.kummerM`, and `Polynomial.genLaguerre`; `L²` normalizability iff `Λ > 0`, Eqs. (38) and (40) exponential-sign and argument-factor disproof `zeroVortCoulomb_literal_eq38_and_eq40_disproof`, exact energy roots and magnetic degeneracy lift; quasi-free PDM oscillator separation, Eqs. (52) and (56) centrifugal-sign and spectrum disproofs, repaired unit-`L²` spectrum `quasiFreeEnergySharp`, `ξ = 0` collapse, and `Ω = 0, ξ ≠ 0` bound states. |

## Upstream Carrier & Library Foundations

The formalization states its geometric and analytic objects directly on shared structures from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Lorentzian geometry**: `TauCeti.Manifold.ContMDiffNondegenerateMetric`, `TauCeti.Manifold.IsLorentzianMetric` (`PaperLib.Geometry.Lorentzian.Basic`).
- **Sturm–Liouville & orthogonal polynomials**: `ODE.laguerreSturmFunction` (`PaperLib.Analysis.ODE.LaguerreSturmLiouville`) and `Polynomial.genLaguerre` (`PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre`).
- **Differential equations & special functions**: `ODE.IsBiconfluentHeunODESolOn`, `ODE.IsSecondOrderLinearODESolOn` (`PaperLib.Analysis.QDifference.HeunODE`), `Real.whittakerM`, `Complex.whittakerM` (`PaperLib.Analysis.SpecialFunctions.Whittaker`), `Complex.kummerM`, and `Polynomial.genLaguerre_eval_eq_mul_kummerM` (`PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSpecial`).
- **Measure theory & integration**: `MeasureTheory.IntegrableOn` and `Real.GammaIntegral_convergent` (`Mathlib.Analysis.SpecialFunctions.Gamma.Basic`).

## Formalization Notes

All entries below apply to the compiled LaTeX source of O. Mustafa, *"PDM Klein-Gordon particles in Gödel-type Som-Raychaudhuri cosmic string spacetime background"*, `arXiv:2204.13298v1` (`main.tex`, lines 1–1034). Each discrepancy is accompanied by a compiling Lean 4 counterexample on genuine mathematical objects satisfying the paper's standing assumptions and by the repaired formal result under standard Lean axioms.

---

### 1. Rebouças–Tiomno Metric Cross-Term Power (Section 1, Eq. (1))

- **Source location**: Section 1, Eq. (1) (`main.tex`, lines 103–108; limit discussion at lines 115–118).
- **Discrepancy**: Eq. (1) writes the off-diagonal metric term as
  $$dt + \alpha \Omega \frac{\sinh(\tilde{\mu}\, r)}{\tilde{\mu}^2}\, d\varphi$$
  without squaring the numerator $\sinh(\tilde{\mu}\, r)$, whereas the angular term adjacent to it has $\sinh(2\tilde{\mu}\, r)^2 / (4\tilde{\mu}^2)$. Under the literal un-squared formula, the cross-term diverges as $\tilde{\mu} \to 0^+$ rather than reducing to the Som–Raychaudhuri cross-term $\alpha \Omega r^2\, d\varphi$ of Eq. (2).
- **Counterexample (`Papers/arxiv_2204_13298/Spacetime.lean`)**: `Papers.arxiv_2204_13298.tendsto_godelCrossLiteral_atTop_nhdsWithin_Ioi` proves $\mathrm{godelCrossLiteral}\ \mu\ 1 = \sinh(\mu)/\mu^2 \to +\infty$ as $\mu \to 0^+$.
- **Repair (`Papers/arxiv_2204_13298/Spacetime.lean`)**: Using $\sinh(\tilde{\mu} r)^2 / \tilde{\mu}^2$ (`godelCrossRepaired`), `tendsto_godelCrossRepaired_and_angCoeff` proves both `godelCrossRepaired μ r → r^2` and `godelAngCoeff μ r → r^2` as $\mu \to 0$.

---

### 2. Negative-Energy Normalizability and Charge-Conjugation Asymmetry in KG Oscillator Spectrum (Section 2, Eq. (11))

- **Source location**: Section 2, Eqs. (9)–(11) (`main.tex`, lines 260 and 265–283).
- **Discrepancy**: Eq. (11) substitutes $\tilde{\omega} = +\Omega E$ into Eq. (9) across both $\pm$ branches. For $\Omega > 0$ and the $-$ branch (or $\Omega < 0$ and the $+$ branch), $E$ has opposite sign to $\Omega$, yielding $\tilde{\omega} = \Omega E < 0$, for which the Gaussian factor $\exp(-\tilde{\omega} r^2 / 2)$ in Eq. (10) grows super-exponentially and fails $L^2((0, \infty))$ normalizability. Moreover, replacing $\tilde{\omega}$ by $\Omega E$ yields the term $\Omega(|\tilde{\ell}| + \tilde{\ell})$ in both branches, breaking charge-conjugation symmetry $E_-(\ell) = -E_+(-\ell)$.
- **Counterexample (`Papers/arxiv_2204_13298/KGOscillator.lean`)**: `Papers.arxiv_2204_13298.not_integrableOn_exp_pos_r_sq_Ioi` proves non-integrability for every $\omega < 0$, and `srOscEnergyLiteral_neg_nonnormalizable_counterexample` shows at $n_r = 0, \ell = 0, \alpha = 1, \Omega = 1, m = 1, k_z = 0, s = -1$ that literal Eq. (11) produces $E_{\text{lit}} = 1 - \sqrt{2} < 0$ with $\omega = \Omega E_{\text{lit}} < 0$ and a non-$L^2$ radial mode.
- **Repair (`Papers/arxiv_2204_13298/KGOscillator.lean`)**: Selecting the normalizable frequency $\tilde{\omega} = |\Omega E| > 0$ yields `srOscEnergySharp`, which satisfies `srOscEnergySharp_quantization`, unit-$L^2$ covariant 4D PDE solvability (`srOscRadialEigenfun_srOscEnergySharp_solves_and_norm`), and exact symmetry $E_-(-\ell) = -E_+(\ell)$ (`srOscEnergySharp_charge_conjugation_symm`).

---

### 3. Covariant PDM-KG Operator Ordering Consistency (Section 4, Eq. (23) vs. Eq. (24))

- **Source location**: Section 4, Eqs. (23)–(24) (`main.tex`, lines 432–443).
- **Discrepancy**: Eq. (23) writes $\frac{1}{\sqrt{-g}}\tilde{D}_\mu(\sqrt{-g} g^{\mu\nu}\tilde{D}_\nu \Psi) = (m + S(r))^2 \Psi$ using the same operator $\tilde{D}_\mu = \partial_\mu + \mathcal{F}_\mu - i e A_\mu$ both outside and inside. However, the expanded Eq. (24) applies $\mathcal{F}_r$ with opposite sign inside the inner radial derivative ($D_r - \mathcal{F}_r$ inside and $D_r + \mathcal{F}_r$ outside), corresponding to the symmetric Mustafa–Mazharimousavi ordering $\tilde{D}_\mu^{(+)} = \partial_\mu + \mathcal{F}_\mu - i e A_\mu$ outside and $\tilde{D}_\nu^{(-)} = \partial_\nu - \mathcal{F}_\nu - i e A_\nu$ inside.
- **Counterexample (`Papers/arxiv_2204_13298/PDMGeneral.lean`)**: `Papers.arxiv_2204_13298.pdmKleinGordonOp_literal_ne_general` evaluates both operators on the Som–Raychaudhuri metric ($\alpha \neq 0$) at $x = (0, 1, 0, 0) \in \mathrm{srOpen}$ with $A = 0$, $f(r) = \exp(4 r)$, and $\Psi(t, r, \varphi, z) = r$: the literal $(+1, +1)$ ordering of Eq. (23) returns $5$, whereas Eq. (24) (`srGeneralPDMKGOp`) returns $-1$.
- **Repair (`Papers/arxiv_2204_13298/PDMGeneral.lean`)**: With symmetric $(+1, -1)$ ordering, `pdmKleinGordonOp_srMetric_repaired_eq` and `pdmKleinGordonOp_srMetric_repaired_eq_general` prove exact equivalence between the covariant PDM operator and Eq. (24).

---

### 4. Sign Error on $\tilde{B}$ in Coulombic Linear Term and Downstream Biconfluent Heun Parameters and Spectra (Sections 4.1 & 4.3, Eqs. (30), (33)–(35), (44), (47)–(49))

- **Source location**: Section 4.1, Eqs. (30) and (33)–(35) (`main.tex`, lines 498–543), and Section 4.3, Eqs. (44) and (47)–(49) (`main.tex`, lines 653–696).
- **Discrepancy**:
  1. Expanding $-(\Omega r (E + \beta_1 / r) + (\ell - e B_\circ r / 2)/(\alpha r))^2$ in Eq. (26) produces a linear term $-2 E \Omega (\Omega \beta_1 - \tilde{B}) r$ (where $\tilde{B} = e B_\circ / (2\alpha)$), whereas Eq. (30) and Eq. (44) write $-2 E \Omega (\Omega \beta_1 + \tilde{B}) r$ with a plus sign on $\tilde{B}$.
  2. Propagating $\sigma_{\text{lit}} = \Omega \beta_1 + \tilde{B}$ instead of $\pm(\Omega \beta_1 - \tilde{B})$ into the exponential gauge and $\gamma' = (\tilde{\lambda} + \sigma^2)/\tilde{\omega}$ introduces a spurious $+4\Omega \beta_1 \tilde{B}$ difference against the $-\Omega^2 \beta_1^2 - \tilde{B}^2 + 2\Omega\tilde{B}\beta_1 = -(\Omega \beta_1 - \tilde{B})^2$ terms already present in Eq. (31)/(45), producing $-4\Omega \beta_1 \tilde{B}$ (respectively $-4\Omega \beta_\circ \tilde{B}$) inside the square root of Eqs. (35) and (49). This radicand can become strictly negative even for normalizable solutions. In addition, Eqs. (35) and (49) use $\tilde{\omega} = \Omega E$ rather than $|\Omega E| > 0$ on negative-energy branches.
- **Counterexamples (`Papers/arxiv_2204_13298/BiconfluentHeunCoulomb.lean`)**:
  - `pdmCoulomb_literal_linear_ne_exact` proves both the general discrepancy for $E, \Omega, \tilde{B}, r \neq 0$ and a concrete 4D covariant PDM-KG solution $R \equiv 1$ at $x = (0, 1, 0, 0)$ ($\alpha = \Omega = E = \beta_1 = m = 1, e = 2, B_\circ = 1, k_z = 3/2, \beta = \beta_2 = \ell = 0$) where literal Eq. (30) evaluates to $-4 \neq 0$.
  - `pdmCoulombEnergyLit_neg_discriminant_counterexample` and `pdmMixedCoulombEnergyLit_neg_discriminant_counterexample` show at $n_r = 0, \ell = 0, \alpha = \Omega = m = 1, k_z = \beta = 0, \beta_1 = \beta_2 = \beta_\circ = \tilde{B} = 1$ that the literal radicand in Eqs. (35) and (49) equals $-2 < 0$, causing `pdmCoulombEnergyLit` to fail the quantization identity.
  - `pdmCoulombEnergyLit_neg_nonnormalizable_counterexample` proves non-$L^2$ integrability for the literal $s = -1$ branch at $\tilde{B} = 0$.
- **Repair (`Papers/arxiv_2204_13298/BiconfluentHeunCoulomb.lean`)**: `pdmKleinGordon_coulombFourPot_iff_radialODE` and `pdmKleinGordon_mixedCoulomb_iff_radialODE` establish the exact separated radial ODE with $\Omega \beta_1 - \tilde{B}$; `pdmCoulombEnergySharp` and `pdmMixedCoulombEnergySharp` eliminate the spurious $-4\Omega\beta_1\tilde{B}$ term, satisfy `pdmCoulombEnergySharp_quantization` and `pdmCoulombEnergySharp_freq_pos`, and yield genuine 4D $L^2$ solutions (`pdmKleinGordon_coulomb_ces_zero_eigenfun`, `pdmKleinGordon_coulomb_ces_zero_witness`).

---

### 5. Zero-Vorticity Whittaker/Kummer Exponential Sign and Argument Factor (Section 4.2, Eqs. (38) and (40))

- **Source location**: Section 4.2, Eqs. (38) and (40) (`main.tex`, lines 585–614).
- **Discrepancy**:
  1. Whittaker's function $M_{\kappa,\mu}(z) = e^{-z/2} z^{\mu+1/2} {}_1F_1(\mu + 1/2 - \kappa; 2\mu+1; z)$ with $z = 2 i \sqrt{\tilde{\lambda}}\, r$ has exponential factor $\exp(-i\sqrt{\tilde{\lambda}}\, r)$, whereas Eq. (38) writes $\exp(+i\sqrt{\tilde{\lambda}}\, r)$.
  2. Carrying this sign error together with $\sqrt{\tilde{\lambda}} = -i\Lambda$ (Eq. (39)) into Eq. (40) gives $\exp(+\Lambda r)$ instead of $\exp(-\Lambda r)$, which diverges at $+\infty$ for $\Lambda > 0$ and fails the radial Coulomb ODE. Moreover, Eq. (40) writes ${}_1F_1(-n_r; 1 + 2|\mathcal{L}|; \Lambda r)$, omitting the factor of $2$ from $z = 2 i \sqrt{\tilde{\lambda}}\, r = 2\Lambda r$.
- **Counterexample (`Papers/arxiv_2204_13298/ZeroVorticityCoulomb.lean`)**: `Papers.arxiv_2204_13298.zeroVortCoulomb_literal_eq38_and_eq40_disproof` proves the exact Whittaker exponential sign (`exp(-I * zSqrt * r)` vs `exp(+I * zSqrt * r)`), shows that literal Eq. (40) at $n_r = 0, |\mathcal{L}| = 0, \Lambda = 1$ fails the ODE with residual $(2/r) R_{\text{lit}}(r) \neq 0$ and is non-$L^2$, and shows that at $n_r = 1, |\mathcal{L}| = 0, \Lambda = 1$ even with $\exp(-\Lambda r)$ replacing $2\Lambda r$ by $\Lambda r$ fails the ODE with residual $r^{-1/2}\exp(-r) \neq 0$. (In addition, `zeroVortCoulombEnergy_bound_state_iff` and `zeroVortCoulombEnergy_neg_branch_witness` characterize normalizability of Eq. (42) roots as $\Lambda_2 + 2\beta_1 E > 0$.)
- **Repair (`Papers/arxiv_2204_13298/ZeroVorticityCoulomb.lean`)**: `zeroVortCoulombRadialEigenfun` uses $\exp(-\Lambda r)$ and $2\Lambda r$, matches `Real.whittakerM` and `Polynomial.genLaguerre`, solves the 4D covariant PDM-KG PDE (`kleinGordonOp_zeroVortCoulomb_eigenfun`), and is $L^2((0, \infty))$-integrable (`integrableOn_zeroVortCoulombRadialEigenfun_sq`) for all $\Lambda > 0, |\mathcal{L}| \ge 0$.

---

### 6. Centrifugal Term Sign in Quasi-Free PDM Oscillator Radial ODE (Section 4.4, Eq. (52))

- **Source location**: Section 4.4, Eq. (52) (`main.tex`, lines 720–724).
- **Discrepancy**: Eq. (52) prints $+\frac{(\tilde{\ell}^2 - 1/4)}{r^2}$ instead of $-\frac{(\tilde{\ell}^2 - 1/4)}{r^2}$ when substituting Eq. (51) into Eq. (26).
- **Counterexample (`Papers/arxiv_2204_13298/ZeroVorticityCoulomb.lean`)**: `Papers.arxiv_2204_13298.quasiFreeOsc_literal_centrifugal_sign_disproof` establishes the exact residual difference $2(\tilde{\ell}^2 - 1/4)/r^2 \cdot R(r)$ and exhibits a concrete ground-state solution ($\ell = 0, \alpha = 1, \Omega = 1, \xi = 0, m = 1, k_z = 0, E = 1 + \sqrt{2}$) of the 4D covariant PDM-KG PDE whose literal Eq. (52) LHS equals $-\frac{1}{2} R(1) \neq 0$ at $r = 1$.
- **Repair (`Papers/arxiv_2204_13298/ZeroVorticityCoulomb.lean`)**: `pdmKleinGordon_quasiFreeOsc_iff_radialODE` proves the exact equivalence with $-\frac{(\tilde{\ell}^2 - 1/4)}{r^2}$.

---

### 7. Missing Square Root and Normalizability Branch in Quasi-Free PDM Oscillator Spectrum (Section 4.4, Eq. (56))

- **Source location**: Section 4.4, Eq. (56) (`main.tex`, lines 747–752).
- **Discrepancy**: From $\tilde{\varepsilon} = 2\tilde{\Omega}(2n_r + |\tilde{\ell}| + 1)$ (Eq. (54)) with $\tilde{\Omega}^2 = E^2(\Omega^2 + \xi^2)$ (Eq. (53)), taking the positive normalizable frequency $\tilde{\Omega} = |E|\sqrt{\Omega^2 + \xi^2}$ yields the factor $\sqrt{\Omega^2 + \xi^2}$ multiplying $(2n_r + |\tilde{\ell}| + 1)$ in $\tilde{\gamma}$. Literal Eq. (56) omits the square root, writing $(\Omega^2 + \xi^2)(2n_r + |\tilde{\ell}| + 1)$ (which also fails to reduce to Section 2's $|\Omega|(2n_r + |\tilde{\ell}| + 1)$ when $\xi = 0$), and implicitly uses signed $\tilde{\Omega} = +E\sqrt{\Omega^2 + \xi^2}$ across both branches so that negative-energy solutions fail $L^2$ normalizability.
- **Counterexample (`Papers/arxiv_2204_13298/ZeroVorticityCoulomb.lean`)**: `Papers.arxiv_2204_13298.quasiFreeEnergyLit_fails_quantization_disproof` verifies at $n_r = 0, \ell = 0, \alpha = 1, \Omega = 2, \xi = 0, m = 1, k_z = 0$ that literal Eq. (56) returns $4 \pm \sqrt{17}$, failing Eq. (54) on both branches, and yields $\tilde{\Omega} = 2(4 - \sqrt{17}) < 0$ (non-$L^2$) on $s = -1$.
- **Repair (`Papers/arxiv_2204_13298/ZeroVorticityCoulomb.lean`)**: `quasiFreeGammaSharp` and `quasiFreeEnergySharp` restore $\sqrt{\Omega^2 + \xi^2}$ and $\tilde{\Omega} = |E|\sqrt{\Omega^2 + \xi^2} > 0$, satisfy `quasiFreeEnergySharp_quantization` and 4D unit-$L^2$ PDE solvability (`quasiFreeEnergySharp_solves_and_norm`), collapse identically to `srOscEnergySharp` at $\xi = 0$ (`quasiFreeEnergySharp_zero_xi`), and confirm genuine bound states at $\Omega = 0, \xi \neq 0$ (`quasiFreeEnergySharp_zero_vorticity_bound_state`).
