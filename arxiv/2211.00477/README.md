# Light Propagation in (2+1)-Dimensional Nonlinear Electrodynamics (`arXiv:2211.00477v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (inside `namespace Papers.arxiv_2211_00477`, proved strictly under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of Eduardo Bittencourt, Elliton O. S. Brandão, and Érico Goulart, *Light propagation in (2+1)-dimensional electrodynamics: the case of nonlinear constitutive laws*.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Eduardo Bittencourt, Elliton O. S. Brandão, and Érico Goulart, *Light propagation in (2+1)-dimensional electrodynamics: the case of nonlinear constitutive laws* (`main.tex`, `arXiv:2211.00477v1`, 2023 *J. Phys. A: Math. Theor.* 56 245701). Each entry is accompanied by a formal counterexample and a amended statement proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Sign of the Current Projection in the Ampère–Maxwell Law (`eq:2`)

- **Source location**: `main.tex:155` (`eq:2`, Section II.A, `arXiv:2211.00477v1`).
- **Source statement**: Projecting $P^{ab}{}_{,b} = J^a$ (`max_eqs`, line 150) onto the rest space of an inertial observer $t^a$ via $h^a{}_b = \delta^a_b + t^a t_b$ is printed as
  $$h^a{}_b \dot{D}^b - \epsilon^{ab}{}_c t^c H_{,b} = h^a{}_b J^b.$$
- **Discrepancy and repair**: With $P_{ab} = t_a D_b - t_b D_a + H \epsilon_{abc} t^c$ (`decomp_pol_ten`, line 137) and $\epsilon_{012} = +1$ ($\epsilon^{012} = -1$), the covariant projection theorem `maxwell_2plus1_decomposition` in [MinkowskiFields.lean](Papers/arxiv_2211_00477/MinkowskiFields.lean) proves
  $$h^a{}_d P^{db}{}_{,b} = -h^a{}_b \dot{D}^b + \epsilon^{ab}{}_c t^c H_{,b} = h^a{}_b J^b,$$
  so the left-hand side of `eq:2` equals $-h^a{}_b J^b$ rather than $+h^a{}_b J^b$. Both signs agree identically in the source-free geometric optics limit $J^a = 0$ used throughout Sections II.B–V.
- **Formal counterexample**: [`Papers.arxiv_2211_00477.erratum_eq2_ampere_sign_of_maxwell`](Papers/arxiv_2211_00477/MagnetoElectricMedia.lean) (in [MagnetoElectricMedia.lean](Papers/arxiv_2211_00477/MagnetoElectricMedia.lean)) evaluates $t = (1, 0, 0)$, $D(y) = (0, y^0, 0)$, $H = 0$, $J = P^{ab}{}_{,b}$, proving $(h \cdot J)^1 = -(h \cdot \dot{D})^1$ while $\partial_t D^1 = 1$.

---

### 2. Missing Denominator Sign Hypothesis in the One-Way Angular Window

- **Source location**: `main.tex:392–394` (Section V.C, `arXiv:2211.00477v1`).
- **Source statement**: Under $\Delta > 0$ and $(1 + \tilde{E})^3 < \tilde{B}^2 (1 + r^2)$ (line 384), the one-way propagation angular window is stated as $\tan\phi^-_c < \tan\phi < \tan\phi^+_c$ (line 394), with roots $\tan\phi^\pm_c$ given at line 392.
- **Discrepancy and repair**: The quadratic polynomial $\Delta(\phi) > 0$ is equivalent (for $\cos\phi \neq 0$) to
  $$\bigl(r^2 \tilde{B}^2 - (1 + \tilde{E})^3\bigr)(\tan\phi - \tan\phi^-_c)(\tan\phi - \tan\phi^+_c) < 0.$$
  Consequently, $\Delta(\phi) > 0$ matches the open interval $\tan\phi^-_c < \tan\phi < \tan\phi^+_c$ if and only if $r^2 \tilde{B}^2 > (1 + \tilde{E})^3$ (as well as $1 + \tilde{E} > 0$, required for the real square root at line 392 and the sign equivalence in `secVC_oneWayCondition_iff`). When $r^2 \tilde{B}^2 < (1 + \tilde{E})^3$, the leading coefficient is negative, $\tan\phi^+_c < \tan\phi^-_c$, and the inequality reverses to the exterior region ($\tan\phi < \tan\phi^+_c$ or $\tan\phi > \tan\phi^-_c$). For Figure 4 ($r = 1/2, \tilde{B} = 1, \tilde{E} = -1/2$), $r^2 \tilde{B}^2 = 1/4 > 1/8 = (1 + \tilde{E})^3$, so the repaired equivalence applies directly.
- **Formal repair and counterexample**: [`Papers.arxiv_2211_00477.secVC_angular_window_iff`](Papers/arxiv_2211_00477/MagnetoElectricMedia.lean) proves the sharp equivalence under $0 < 1 + \tilde{E}$ and $(1 + \tilde{E})^3 < r^2 \tilde{B}^2$; [`Papers.arxiv_2211_00477.erratum_secVC_angular_window_sign`](Papers/arxiv_2211_00477/MagnetoElectricMedia.lean) witnesses $r = 0$, $\tilde{E} = -1/2$, $\tilde{B} = 1$, where $0 < 1 + \tilde{E}$, $(1 + \tilde{E})^3 < \tilde{B}^2 (1 + r^2)$, and $\Delta(5\pi/12) > 0$ hold, yet $\tan\phi^+_c < \tan\phi^-_c$ leaves $(\tan\phi^-_c, \tan\phi^+_c)$ empty.

---

### 3. Missing $\tilde{\mathfrak{D}}^{-1} = \mu(1 + \tilde{E})$ Factor in the Polarization Ratio

- **Source location**: `main.tex:398` (Section V.C, `arXiv:2211.00477v1`).
- **Source statement**: Equation (398) writes the Gauss-law polarization amplitude relation as
  $$a_1 = -\frac{(1 + \tilde{E})^3}{\varepsilon \Delta} \left(\frac{\tilde{B}_a \hat{q}^a}{v_\varphi^\pm} - \tilde{B}_a \hat{q}^a \tilde{B}_b \hat{p}^b\right) a_2,$$
  where $\tilde{B}_a$ stands for the effective magnetic permittivity vector $\tilde{\mathfrak{B}}_a$.
- **Discrepancy and repair**: From Eq. (`tildeA`) and line 372, $\tilde{\mathfrak{A}}_{ab} = \mathfrak{A}_{ab} - B^2 \mathfrak{D}^3 \chi^{(2)}_a \chi^{(2)}_b$ and $\tilde{\mathfrak{B}}_a = B \mathfrak{D}^2 \chi^{(2)}_a$, so
  $$\tilde{\mathfrak{A}}_{ab}\hat{q}^a\hat{p}^b = -\mathfrak{D}^{-1}(\tilde{\mathfrak{B}}_a\hat{q}^a)(\tilde{\mathfrak{B}}_b\hat{p}^b) = -\mu(1 + \tilde{E})(\tilde{\mathfrak{B}}_a\hat{q}^a)(\tilde{\mathfrak{B}}_b\hat{p}^b).$$
  Substituting into Eq. (`polar_coef_relat`, line 266) introduces the missing factor $\tilde{\mathfrak{D}}^{-1} = \mu(1 + \tilde{E})$ in the second term:
  $$a_1 = -\frac{(1 + \tilde{E})^3}{\varepsilon \Delta}\left(\frac{\tilde{\mathfrak{B}}_a\hat{q}^a}{v_\varphi^\pm} - \mu(1 + \tilde{E})(\tilde{\mathfrak{B}}_a\hat{q}^a)(\tilde{\mathfrak{B}}_b\hat{p}^b)\right) a_2.$$
  Including $\mu(1 + \tilde{E})$ makes the two terms dimensionally consistent and causes $\varepsilon$ and $\mu$ to cancel completely in terms of $\bar{v}_\varphi^\pm = \sqrt{\mu\varepsilon}\,v_\varphi^\pm$, recovering the dimensionless ratio `secVCPolarRatio` plotted in Figure 6 (`polarization.eps`, line 416).
- **Formal repair and counterexamples**: [`Papers.arxiv_2211_00477.secVC_polar_coef_relat_repaired`](Papers/arxiv_2211_00477/MagnetoElectricMedia.lean), [`Papers.arxiv_2211_00477.secVC_polar_ratio_dimensionless`](Papers/arxiv_2211_00477/MagnetoElectricMedia.lean), and [`Papers.arxiv_2211_00477.erratum_secVC_polar_ratio_missing_invD`](Papers/arxiv_2211_00477/MagnetoElectricMedia.lean) (which exhibits $\varepsilon_0 = 1$, $\chi^{(1)} = 0$, $\mu_0 = 1$, $\tilde{\chi}^{(1)} = 0$, $\chi_1 = 1$, $\chi_2 = 0$, $E_x = 1$, $B = 1$, $\phi = \pi/4$, where the repaired ratio solves Gauss's law for $v_\varphi^+ > 0$ while the literal expression fails it).

---

### 4. Omitted Addition Sign in Expanded Magnetic Induction (`B_fnc_H`)

- **Source location**: `main.tex:487` (`B_fnc_H`, Appendix A, `arXiv:2211.00477v1`).
- **Source statement**: The line break between the two terms of $B = \mu_0(H + M)$ omits the `+` operator between $\mu_0(1 + \bar{\chi}^{(1)} + \bar{\chi}^{(2)}H + \mu_0^{-1}\beta^{(2)}_a E^a) H$ and $(\alpha^{(1)}_a + \frac{1}{2}\alpha^{(2)}_{ab}E^b)E^a$.
- **Discrepancy and repair**: Restoring `+` gives the exact expansion derived from $\mathcal{F}(E^a, H; T)$ when $M^{(s)} = 0$.
- **Formal repair and counterexample**: [`Papers.arxiv_2211_00477.thermoMagneticInduction_eq_B_fnc_H_repaired`](Papers/arxiv_2211_00477/ThermodynamicPotentials.lean) and [`Papers.arxiv_2211_00477.erratum_B_fnc_H_missing_plus`](Papers/arxiv_2211_00477/ThermodynamicPotentials.lean) (in [ThermodynamicPotentials.lean](Papers/arxiv_2211_00477/ThermodynamicPotentials.lean)).

---

### 5. Omitted Spontaneous Polarization and Magnetization Terms (`D_fnc_E`, `B_fnc_H`)

- **Source location**: `main.tex:479–480, 487` (`D_fnc_E` and `B_fnc_H`, Appendix A, `arXiv:2211.00477v1`).
- **Source statement**: While the free-energy expansion (line 452) and derivatives $P^a$ (line 462) and $\mu_0 M$ (line 469) include spontaneous terms $P^{(s)}_a$ and $M^{(s)}$, both terms are omitted in the expanded excitation formulas `D_fnc_E` and `B_fnc_H`.
- **Discrepancy and repair**: Those formulas hold under the vanishing-spontaneous hypothesis $P^{(s)}_a = 0$ and $M^{(s)} = 0$ (which holds in Section V.C, where only $\chi^{(1)}_{ab}$, $\tilde{\chi}^{(1)}$, and $\chi^{(2)}_a$ are nonzero), or more generally upon adding $+ P^{(s)}_a$ to `D_fnc_E` and $+ M^{(s)}$ to `B_fnc_H`.
- **Formal counterexamples**: [`Papers.arxiv_2211_00477.erratum_D_fnc_E_spontaneous`](Papers/arxiv_2211_00477/ThermodynamicPotentials.lean) and [`Papers.arxiv_2211_00477.erratum_B_fnc_H_spontaneous`](Papers/arxiv_2211_00477/ThermodynamicPotentials.lean) (in [ThermodynamicPotentials.lean](Papers/arxiv_2211_00477/ThermodynamicPotentials.lean)).

## Source & Attribution

- **Title**: *Light propagation in (2+1)-dimensional electrodynamics: the case of nonlinear constitutive laws*
- **Author(s)**: Eduardo Bittencourt, Elliton O. S. Brandão, Érico Goulart
- **Copyright**: Copyright © 2022 Eduardo Bittencourt, Elliton O. S. Brandão, Érico Goulart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.00477 (`arXiv:2211.00477v1`); DOI: https://doi.org/10.1088/1751-8121/acd48a; 2023 J. Phys. A: Math. Theor. 56 245701
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalization Notes

- **Axiom footprint**: Every theorem across all modules builds with zero `sorry`s and depends solely on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Source repairs**: Five minor statement discrepancies in `main.tex` (`arXiv:2211.00477v1`) are documented in `## Formalization Notes`, each paired with a formal counterexample theorem and a repaired/sharp theorem covering all downstream arguments (`eq:2` sign of $h^a{}_b J^b$ in the forced Ampère–Maxwell law, vanishing identically in the source-free geometric optics regime; sign hypothesis $r^2 \tilde{B}^2 > (1 + \tilde{E})^3$ for the one-way propagation window at line 394; missing $\tilde{\mathfrak{D}}^{-1} = \mu(1 + \tilde{E})$ factor in the polarization amplitude ratio at line 398; missing `+` operator in `B_fnc_H` at line 487; and omitted spontaneous $P^{(s)}_a, M^{(s)}$ terms in expanded `D_fnc_E` and `B_fnc_H` at lines 479–480 and 487).
- **Figure and notation remarks**:
  - **Figure 1 (`pure_mag.eps`, line 304)**: The plotted circle radii ($\sqrt{1/2}$ and $\sqrt{3/2}$) correspond to $B = 1/4$, whereas the caption text lists $B = 1/2$ (where $\bar{\chi}^{(2)} = -1$ sits on the zero-speed boundary $\tilde{\mathfrak{D}} = 0$); `pureMag_fig1_witness` records both values.
  - **Figure 3 (`chi_pockel.eps`, `chi_kerr.eps`, lines 339–345)**: The plotted curves and the "minimum / large-field quadratic growth" discussion refer to the second-order truncated Taylor expansions `pockelPoly` ($1 - \frac{1}{2}t + \frac{3}{8}t^2$) and `kerrPoly` ($1 - \frac{1}{2}t^2$) of $(1 + t)^{-1/2}$ and $(1 + t^2)^{-1/2}$ (with caption $\tilde{E}$ carrying an extra $\varepsilon_0$ factor relative to Eqs. (336)–(337)); `anisDielectric_powerLaw` formalizes both the Taylor-truncated curves and the exact rational monotonicity.
  - **Equation (356)**: The printed expression writes $(E\,\varepsilon_x)'$ as shorthand for $(\|E\|\,\varepsilon_x)'$ (matching `eq_v_ph_anis` at line 324); formalized in `anisDielectric_polarization_mode`.
  - **Section VI (line 434)**: Prose remark noting that replacing the linear constitutive tetrad by the nonlinear effective tetrad (`effectivePermittivity`–`effectiveInvPermeability`) yields the corresponding effective optical metric from earlier work on linear (2+1)D electrodynamics.

## Module Map

| Module | Source Coverage | Key Formalized Results |
|:--- |:--- |:--- |
| [Papers/arxiv_2211_00477.lean](Papers/arxiv_2211_00477/) | Umbrella export | Re-exports all five formalization modules |
| [MinkowskiFields.lean](Papers/arxiv_2211_00477/MinkowskiFields.lean) | Section II.A (lines 100–172) | `minkowskiMetric`, `faraday_restFrame`, `dualFaraday_eq_half_hodge`, `faraday_mulVec_observer`, `dualFaraday_dot_observer`, `maxwell_2plus1_decomposition`, `effectivePermittivity`–`effectiveInvPermeability`, `constitutive_chain_rule_at`, `constitutive_chain_rule` |
| [DispersionAndPolarization.lean](Papers/arxiv_2211_00477/DispersionAndPolarization.lean) | Sections II.B–IV (lines 174–284) | `hadamard_faraday_jump`, `hadamard_gauss_eq`, `hadamard_pre_fresnel`, `gauss_of_fresnel`, `fresnelMatrix_rank_le_two`, `rank_le_one_iff_secondInvariant_eq_zero`, `fresnel_quartic_factorization`, `phaseSpeed_roots_iff`, `phaseSpeed_spatialInversion`, `linearIsotropic_dispersion_iff`, `oneWayCondition_iff_same_strict_sign`, `polar_coef_relat`, `transverse_wave_iff`, `pol_lin_iso_diel`, `longitudinal_wave_cond`, `non_degenerate_magneto_electric_witness` |
| [ThermodynamicPotentials.lean](Papers/arxiv_2211_00477/ThermodynamicPotentials.lean) | Appendix A & Sec. V.C reduction (lines 360–369, 439–491) | `helmholtzFreeEnergy`, `neg_fderiv_helmholtzFreeEnergy_E`, `neg_fderiv_helmholtzFreeEnergy_H`, `thermoElectricDisplacement_eq_D_fnc_E`, `thermoMagneticInduction_eq_B_fnc_H_repaired`, `erratum_B_fnc_H_missing_plus`, `erratum_D_fnc_E_spontaneous`, `erratum_B_fnc_H_spontaneous`, `secVC_solve_constitutiveH`, `secVC_constitutiveD` |
| [SpecialMedia.lean](Papers/arxiv_2211_00477/SpecialMedia.lean) | Sections V.A–V.B (lines 285–358) | `pureMag_constitutiveTetrad`, `pureMag_chain_rule_at`, `pureMag_phaseSpeed_roots`, `pureMag_phaseSpeed_isotropic`, `pureMag_taylor_susceptibility_comparison`, `pureMag_fig1_witness`, `pureMag_polarization_transverse`, `anisDielectric_constitutiveTetrad`, `anisDielectric_chain_rule_at`, `anisDielectric_phaseSpeed`, `anisDielectric_fig2_witness`, `anisDielectric_powerLaw`, `anisDielectric_polarization_mode` |
| [MagnetoElectricMedia.lean](Papers/arxiv_2211_00477/MagnetoElectricMedia.lean) | Section V.C & `eq:2` (lines 155, 359–418) | `secVC_constitutiveH_eq_thermo`, `secVC_constitutiveD_eq_thermo`, `secVC_constitutiveTetrad_fderiv`, `secVC_constitutive_chain_rule`, `secVC_phaseSpeed_plus`, `secVC_phaseSpeed_minus`, `secVC_phaseSpeed_shift_pi`, `secVC_oneWayCondition_iff`, `secVC_angular_window_iff`, `erratum_secVC_angular_window_sign`, `secVC_fig4_oneWay_witness`, `secVC_fig5_allDir_witness`, `secVC_polar_coef_relat_repaired`, `secVC_polar_ratio_dimensionless`, `secVC_polar_ratio_shift_pi`, `erratum_secVC_polar_ratio_missing_invD`, `erratum_eq2_ampere_sign_of_maxwell` |
