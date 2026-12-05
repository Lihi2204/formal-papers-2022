# Nonlinear Stefan Problem for One-Phase Generalized Heat Equation with Heat Flux and Convective Boundary Condition

Lean 4 formalization of T. A. Nauryz, *Nonlinear Stefan Problem for one-phase generalized heat equation with heat flux and convective boundary condition* (`arXiv:2207.09104v1`, submitted `2022-07-19`), verified under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) and zero `sorry`s.

## Formalization Notes

Notes on statement discrepancies identified during formalization of T. A. Nauryz, *Nonlinear Stefan Problem for one-phase generalized heat equation with heat flux and convective boundary condition* (`arXiv:2207.09104v1`, submitted `2022-07-19`). Every entry below cites the exact location in the paper, provides a compiling Lean 4 counterexample on genuine physical parameters, and links the corresponding amended theorem.

### 1. Vapour-Zone Quadratic Signs (eq. (8))

- **Source location**: Section 1, eq. (8).
- **Note**: The preprint writes $\alpha_0^2 + D \alpha_0 + E = 0$ with $D = P_0 / (2 l_b \gamma_b \sqrt{\pi})$ and $E = \lambda (\theta_b - \theta_{im}) / (l_b \gamma_b)$. Substituting the parabolic vapour temperature eq. (7) and boiling boundary eq. (5) into the flux balance eq. (4) yields
  $$-\lambda \frac{\theta_b - \theta_{im}}{\alpha_0 \sqrt{t}} = \frac{P_0}{2\sqrt{\pi t}} - l_b \gamma_b \frac{\alpha_0}{\sqrt{t}},$$
  which rearranges to $\alpha_0^2 - D \alpha_0 - E = 0$.
- **Lean counterexample & witness**: `Papers.arxiv_2207_09104.not_vapourTemp_flux_balance_of_paper_eq9` and `Papers.arxiv_2207_09104.vapourTemp_flux_balance_repaired_witness` (`Papers/arxiv_2207_09104/Counterexamples.lean`), showing that the positive root $\alpha_0 = \sqrt{2} - 1$ of eq. (8) violates eq. (4) while $\alpha_0 = 1$ solves the repaired quadratic and satisfies eq. (4).
- **Amended declarations**: `Papers.arxiv_2207_09104.vapourTemp_flux_balance_iff`, `Papers.arxiv_2207_09104.exists_pos_vapourParam`, `Papers.arxiv_2207_09104.exists_pos_vapourParam_lt` (`Papers/arxiv_2207_09104/Defs.lean`).

### 2. Heat-Flux Similarity Constants $q^*$, $M$, and eq. (32)

- **Source location**: Section 2.1, eq. (27) and eq. (32).
- **Note**: After eq. (27), the preprint prints $q^* = P_0 e^{-\alpha_0^2} / (\alpha_0 \theta_m \sqrt{\pi})$ and $M = 2 l_m \gamma_m / (\lambda_0 \theta_m \lambda(\theta_m))$, writes eq. (27) as $u_2'(\xi) = -M \xi$, and prints the denominator of eq. (32) as $M \lambda(\theta_m)$. Reducing the dimensionless PDE conditions eq. (17) and eq. (19) via $T_2(z, t) = u_2(z / (2\sqrt{t}))$ gives $L^*(u_2(\alpha_0)) u_2'(\alpha_0) = -q^*$ with $q^* = P_0 e^{-\alpha_0^2} / (\lambda_0 \theta_m \sqrt{\pi})$ (replacing $\alpha_0$ by $\lambda_0$) and $L^*(0) u_2'(\xi) = -M L^*(0) \xi$ with $M = 2 l_m \gamma_m / (\theta_m \lambda(\theta_m))$, so the denominator in eq. (32) is $M L^*(0) = M \lambda(\theta_m) / \lambda_0$ rather than $M \lambda(\theta_m)$.
- **Lean counterexamples**: `Papers.arxiv_2207_09104.not_heatFlux_paper_qStar_M_matches_pde`, `Papers.arxiv_2207_09104.exists_heatFlux_paper_qStar_M_ode_not_pde`, and `Papers.arxiv_2207_09104.not_heatFlux_paper_eq30_with_lam_theta_m` (`Papers/arxiv_2207_09104/Counterexamples.lean`), showing for constant physical conductivity $\lambda \equiv \lambda_0 = 2$ that the printed $q^*$ fails to match the PDE flux condition eq. (10) and the printed eq. (32) denominator differs from $M L^*(0)$.
- **Amended declarations**: `Papers.arxiv_2207_09104.isHeatFluxStefanSol_of_odeBVP`, `Papers.arxiv_2207_09104.isHeatFluxODEBVP_iff_integral` (`Papers/arxiv_2207_09104/SimilarityReduction.lean`), and `Papers.arxiv_2207_09104.exists_isHeatFluxStefanSol` (`Papers/arxiv_2207_09104/HeatFluxExistence.lean`).

### 3. Convective Stefan Number Sign, Integral Equation (43), and Melting Equation (44)

- **Source location**: Section 1 (after eq. (14)) and Section 2.2 (after eq. (38), eq. (43), eq. (44)).
- **Note**:
  1. Section 1 assumes $\theta^* > \theta_2(\alpha(t), t)$, while Section 2.2 defines $\mathrm{Ste} = (\theta_m - \theta^*) c_0 / l_m > 0$. In the melting regime where the hot boundary reference exceeds the melting temperature ($\theta^* > \theta_m$), that expression is strictly negative (`convective_paper_ste_neg_of_theta_star_gt`). Carrying out the dimensionless substitution eq. (33) in eq. (12) gives $\bar{L}(1) \partial_z T_2(\beta(t), t) = l_m \gamma_m \beta'(t) / (\lambda_0 (\theta^* - \theta_m)) = \beta'(t) / (a \mathrm{Ste})$, i.e. $\mathrm{Ste} = (\theta^* - \theta_m) c_0 \rho_0 / (l_m \gamma_m) > 0$ when $\theta^* > \theta_m$ (`isConvectiveStefanSol_iff_dimless`).
  2. Equations (43) and (44) (and eq. (62) in Section 3.2) insert an extra $\alpha_0^\nu$ factor in front of $\Phi$ even though $\alpha_0^\nu$ is already included in the definition eq. (30) of $\Phi$, and eqs. (44) and (62) omit $p^*$ in the numerator of $\phi^c(\xi)$.
- **Lean counterexamples**: `Papers.arxiv_2207_09104.convective_paper_ste_neg_of_theta_star_gt`, `Papers.arxiv_2207_09104.not_convective_paper_eq_e10_solves_odeBVP`, `Papers.arxiv_2207_09104.exists_convective_paper_eq_e10_not_odeBVP`, `Papers.arxiv_2207_09104.not_convective_paper_eq_e11_matches_odeBVP`, and `Papers.arxiv_2207_09104.exists_convective_paper_eq_e11_ode_not_matches` (`Papers/arxiv_2207_09104/Counterexamples.lean`).
- **Amended declarations**: `Papers.arxiv_2207_09104.isConvectiveStefanSol_iff_dimless`, `Papers.arxiv_2207_09104.isConvectiveODEBVP_iff_integral` (`Papers/arxiv_2207_09104/SimilarityReduction.lean`), and `Papers.arxiv_2207_09104.exists_isConvectiveStefanSol` (`Papers/arxiv_2207_09104/ConvectiveExistence.lean`).

### 4. Tirskii Kernel Upper and Lower Bounds (Lemma 3.2)

- **Source location**: Section 3.1, Lemma 3.2.
- **Note**: The printed upper and lower bounds omit the $\alpha_0^\nu$ prefactor from eq. (30) and keep $a$ inside the square root without the exponent $(\nu - 1)/2$, writing $\sqrt{N_m^{\nu - 1} / (a L_M^{\nu - 1})}$ (which yields $a^{-1/2}$) instead of $(N_m / (a L_M))^{(\nu - 1)/2}$ (which yields $a^{(1 - \nu)/2}$).
- **Lean counterexamples**: `Papers.arxiv_2207_09104.not_paper_lem2_upper_bound` ($\alpha_0 = 4, \nu = 1/2, a = 1$) and `Papers.arxiv_2207_09104.not_paper_lem2_a_exponent` ($a = 4, \nu = 1/2, \alpha_0 = 1$) (`Papers/arxiv_2207_09104/Counterexamples.lean`).
- **Amended declarations**: `Papers.arxiv_2207_09104.le_tirskiiPhi` and `Papers.arxiv_2207_09104.tirskiiPhi_le` (`Papers/arxiv_2207_09104/KernelBounds.lean`).

### 5. Convective Contraction Factor eq. (61) and Threshold Uniqueness (Theorem 3.11)

- **Source location**: Section 3.2, Theorem 3.11 and eq. (61).
- **Note**: The printed contraction factor $\widehat{\varepsilon}(\alpha_0, z)$ omits $2 p^*$ in the numerator, uses the wrong-side parameter triple $(L_m, N_m, L_M)$ instead of $(L_M, N_M, L_m)$ in the denominator lower bound (along with the missing $\alpha_0^\nu$ / $a$-exponent discrepancy from Lemma 3.2), and claims uniqueness of $\xi_c^*$ from monotonicity of $\widehat{\varepsilon}$ without proving that the ratio defining $\widehat{\varepsilon}$ is monotone.
- **Lean counterexample**: `Papers.arxiv_2207_09104.not_paper_epsHat_lt_one_implies_contraction` (`Papers/arxiv_2207_09104/Counterexamples.lean`), constructing clamped-linear conductivity $L^*(y) = 1 + 10 \min(\max(y, 0), 1)$ with $p^* = 50$ and $\xi = (101/100)^2$ where the printed $\widehat{\varepsilon}^{\mathrm{paper}} < 1$ while `convectiveOp` strictly expands the distance between two continuous profiles.
- **Amended declarations**: `Papers.arxiv_2207_09104.epsConvective` (`Papers/arxiv_2207_09104/Defs.lean`), `Papers.arxiv_2207_09104.exists_xiStar_convective` (`Papers/arxiv_2207_09104/KernelBounds.lean`, taking the first threshold via `sInf`), and `Papers.arxiv_2207_09104.contractingWith_convectiveOp`, `Papers.arxiv_2207_09104.existsUnique_convective_integralSol` (`Papers/arxiv_2207_09104/ConvectiveExistence.lean`).

### 6. Envelope Functions and Bounds (Lemma 3.6, Lemma 3.12, eqs. (54)–(55), eq. (63))

- **Source location**: Section 3.1 (Lemma 3.6, eqs. (53)–(55)) and Section 3.2 (Lemma 3.12, eq. (63)).
- **Note**:
  1. Equation (54) writes linear exponents in $\xi - \alpha_0$ and adds a constant shift $(N_m / (a L_M))(\xi^* - \alpha_0)$ in $\phi_2(\xi)$, which makes $\phi_2(\alpha_0) \neq C_0$ (contradicting eq. (55)) and causes both envelope inequalities in eq. (53) to fail. Integrating eq. (50) directly gives quadratic exponents in $\xi^2 - \alpha_0^2$ with no shift.
  2. Lemma 3.12 (eq. (63)) bounds $\phi^c(\xi)$ above by $\phi_2(\xi)$ citing eq. (54) (which carries the heat-flux prefactor $q^* \alpha_0^\nu / (M \lambda(\theta_m))$ rather than the convective prefactor $a \alpha_0^\nu p^* \mathrm{Ste} / 2$).
- **Lean counterexamples**: `Papers.arxiv_2207_09104.not_paper_phi2_at_alpha0`, `Papers.arxiv_2207_09104.not_paper_phi_le_phi2_and_phi1_le_phi`, and `Papers.arxiv_2207_09104.not_paper_lem7_heatFlux_envelope` (`Papers/arxiv_2207_09104/EnvelopeCounterexamples.lean`).
- **Amended declarations**: `Papers.arxiv_2207_09104.phiLower`, `Papers.arxiv_2207_09104.phiUpper` (`Papers/arxiv_2207_09104/Defs.lean`), `Papers.arxiv_2207_09104.phiLower_le_heatFluxPhiMap`, `Papers.arxiv_2207_09104.heatFluxPhiMap_le_phiUpper` (`Papers/arxiv_2207_09104/HeatFluxExistence.lean`), and `Papers.arxiv_2207_09104.convectivePhiMap_le_phiUpper`, `Papers.arxiv_2207_09104.convectivePhiMap_lt_phiUpper` (`Papers/arxiv_2207_09104/ConvectiveExistence.lean`).

### 7. Melting-Front Root Hypotheses and Monotonicity (Lemma 3.7, Theorems 3.9, 3.13, 3.14, Section 4.1)

- **Source location**: Section 3.1 (Lemma 3.7, eq. (56), Remark 3.8 / eq. (59), Theorems 3.9 and 3.10), Section 3.2 (Theorems 3.13 and 3.14), and Section 4.1 (eqs. (66)–(69)).
- **Note**:
  1. Equation (56) (and the equivalent Remark 3.8, eq. (59)) writes $\phi_2(\xi^*) < \xi^*$ rather than $\phi_2(\xi^*) < (\xi^*)^{\nu + 1}$, which fails to ensure a sign change of $\phi_2(\xi) - \xi^{\nu + 1}$ when $\xi^* < 1$.
  2. Lemma 3.7, Theorems 3.9, 3.13, 3.14, and Section 4.1 omit the lower-endpoint hypothesis $\alpha_0^{\nu + 1} < \phi_1(\alpha_0) = C_0$ (or $\alpha_0^{\nu + 1} < C_c$); without it, no root $\xi > \alpha_0$ exists.
  3. Lemma 3.7 and Theorem 3.9 write strict inequalities $\xi_1 < \xi_2$ and $\bar{\xi} \in (\xi_1, \xi_2)$, which collapse to equalities $\xi_1 = \bar{\xi} = \xi_2$ when $L_m = L_M$ and $N_m = N_M$.
  4. Theorems 3.9 and 3.13 assume $\phi$ and $\phi^c$ are decreasing (and Theorem 3.13 states uniqueness of $\widetilde{\xi}_c^*$) without proof; Theorem 3.9 and the convective theorem are formalized via parametric continuity and IVT on $[\xi_1, \xi_2]$ and $(\alpha_0, \xi_2)$, yielding existence without requiring unproven monotonicity of $\phi$ or $\phi^c$.
- **Lean counterexamples**: `Papers.arxiv_2207_09104.not_paper_lem6_without_rpow`, `Papers.arxiv_2207_09104.not_paper_lem6_without_lower_bound`, `Papers.arxiv_2207_09104.no_root_gt_alpha0_heatFlux_const_when_small`, and `Papers.arxiv_2207_09104.no_root_gt_alpha0_convective_const_when_small` (`Papers/arxiv_2207_09104/EnvelopeCounterexamples.lean`).
- **Amended declarations**: `Papers.arxiv_2207_09104.existsUnique_root_phiLower`, `Papers.arxiv_2207_09104.existsUnique_root_phiUpper`, `Papers.arxiv_2207_09104.root_phiLower_le_root_phiUpper`, `Papers.arxiv_2207_09104.exists_roots_phiLower_phiUpper` (`Papers/arxiv_2207_09104/KernelBounds.lean`), `Papers.arxiv_2207_09104.exists_heatFlux_meltingRoot`, `Papers.arxiv_2207_09104.exists_heatFlux_meltingRoot_of_contraction` (`Papers/arxiv_2207_09104/HeatFluxExistence.lean`), `Papers.arxiv_2207_09104.exists_convective_meltingRoot`, `Papers.arxiv_2207_09104.exists_isConvectiveStefanSol` (`Papers/arxiv_2207_09104/ConvectiveExistence.lean`), and `Papers.arxiv_2207_09104.existsUnique_heatFlux_const_root`, `Papers.arxiv_2207_09104.existsUnique_convective_const_root` (`Papers/arxiv_2207_09104/ParticularCases.lean`).

### 8. Constant- and Linear-Coefficient Explicit Formulas (Section 4)

- **Source location**: Section 4.1 (eqs. (65)–(69) and the unnumbered profile displays) and Section 4.2 (eqs. (71)–(73) and the unnumbered profile and $\widetilde{\phi}_c$ displays).
- **Note**:
  1. In Section 4.1, eq. (65) and the heat-flux profile display omit $\alpha_0^\nu$, eq. (67) omits $\theta_m$ in the numerator, and the convective profile display and eq. (69) print $\alpha_0^\nu p^* / a$ in the denominator instead of $\alpha_0^\nu p^* / 2$ (and eq. (69) omits $p^*$ in the numerator).
  2. In Section 4.2, for $L^*(u_2) = 1 + \beta u_2$ and $N^*(u_2) = 1 + \alpha u_2$, the preprint substitutes $\alpha_0 = 1, \xi = 2$ as if those were the range endpoints of $u_2$ (whereas $0 < u_2 \le 1$), treats $N^*(u_2) / L^*(u_2)$ as the constant $(1 + \alpha) / (1 + \beta)$ inside $E$ (eq. (71)), and places $1 + 2\beta$ inside the incomplete-gamma arguments of $\Phi$ (eq. (72) and the subsequent profile display). When $\alpha \neq \beta$, eq. (71) disagrees with `tirskiiE` and the closed-form profile fails the convective integral equation.
- **Lean counterexamples**: `Papers.arxiv_2207_09104.not_paper_e30_eq_tirskiiE` and `Papers.arxiv_2207_09104.not_paper_e32_solves_integral` (`Papers/arxiv_2207_09104/EnvelopeCounterexamples.lean`), together with `not_paper_lem2_upper_bound`, `not_convective_paper_eq_e11_matches_odeBVP`, `no_root_gt_alpha0_heatFlux_const_when_small`, and `no_root_gt_alpha0_convective_const_when_small`.
- **Amended declarations**: `Papers.arxiv_2207_09104.tirskiiPhi_const_one`, `Papers.arxiv_2207_09104.constHeatFluxProfile`, `Papers.arxiv_2207_09104.constConvectiveProfile`, `Papers.arxiv_2207_09104.existsUnique_heatFlux_const_stefanSol`, `Papers.arxiv_2207_09104.existsUnique_convective_const_stefanSol`, `Papers.arxiv_2207_09104.tirskiiE_linear_matched`, and `Papers.arxiv_2207_09104.exists_convective_linear_stefanSol` (`Papers/arxiv_2207_09104/ParticularCases.lean`).

## Source & Attribution

- **Title**: *Nonlinear Stefan Problem for one-phase generalized heat equation with heat flux and convective boundary condition*
- **Author**: T. A. Nauryz
- **Original Copyright Notice**: Copyright © 2022 T. A. Nauryz (retained by the original author under the terms of the Creative Commons Attribution 4.0 International License)
- **Source**: [arXiv:2207.09104v1](https://arxiv.org/abs/2207.09104v1) (submitted `2022-07-19`)
- **Source Paper License**: CC BY 4.0 — Creative Commons Attribution 4.0 International ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/); legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original source paper is licensed under CC BY 4.0 and provided without warranties (see Section 5 of the CC BY 4.0 license at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2207_09104.lean`, `Papers/arxiv_2207_09104/*.lean`, and `Papers/arxiv_2207_09104/README.md`) is an AI-generated adaptation and translation of the mathematical definitions, statements, and proofs of `arXiv:2207.09104v1` into Lean 4 (with formalization additions licensed under Apache-2.0). Statement discrepancies between printed formulas in the source preprint and the mathematically sound repaired statements are explicitly marked and documented in `## Formalization Notes`. No endorsement by or affiliation with the original author is implied.

## Scope & Formalization Overview

- **Axiomatic basis**: All theorems compile in Lean 4 (`v4.36.0`) using only the standard axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`s.
- **PDE, ODE, and integral carriers**: Rather than introducing abstract surrogates, solutions are modeled directly as genuine real functions `θ₂ : ℝ → ℝ → ℝ` and free boundaries `β : ℝ → ℝ` satisfying pointwise spatial/temporal differentiability, the nonlinear generalized heat PDE (`HasDerivAt` flux divergence), and boundary/Stefan conditions (`IsHeatFluxStefanSol`, `IsConvectiveStefanSol`), connected rigorously via similarity coordinates to nonlinear ODE boundary value problems (`IsHeatFluxODEBVP`, `IsConvectiveODEBVP`) and Tirskii integral equations (`tirskiiE`, `tirskiiPhi`).
- **Existence vs. uniqueness scope for the melting front**: For general temperature-dependent coefficients (`IsCoeffBoundedLipschitz`), the fixed-point problem for the temperature profile `u₂` at fixed melting-front parameter `ξ` is uniquely solved via Banach contraction (`heatFluxSol`, `convectiveSol`), and existence of at least one melting-front root `ξ` is proved via parametric continuity (`ContractingWith.fixedPoint_lipschitz_in_map`) and the intermediate value theorem (`exists_heatFlux_meltingRoot`, `exists_convective_meltingRoot`). In Section 3.2, Theorem 3.13 claims uniqueness of $\widetilde{\xi}_c^*$ without proving monotonicity of $\phi^c$; our formalization establishes existence $\exists \xi_c \in (\alpha_0, \xi_2)$ (matching Theorem 3.14, which itself states "at least one solution"), while full existence and uniqueness of the melting front is proved in Section 4.1 for constant thermal coefficients (`existsUnique_heatFlux_const_root`, `existsUnique_convective_const_root`).
- **Discrepancies & repairs**: Several equations and hypotheses in the preprint require corrections to hold as stated (see `## Formalization Notes`). Every amended theorem is proved in the main development modules, and every statement discrepancy is accompanied by a compiling Lean counterexample on genuine physical parameters in `Counterexamples.lean` and `EnvelopeCounterexamples.lean`. Routine notation clarifications (such as unifying dummy variable names $s$/$v$ in eq. (30), replacing $\alpha(t)$ with $\alpha_0$ in eq. (40), replacing $p^*$ with $q^*$ in eq. (52), replacing $C^0[\alpha_0, \mu]$ with $C^0[\alpha_0, \xi]$ in Theorem 3.5, and replacing $\Phi(\eta, \cdot)$ with $\Phi(\xi, \cdot)$ in the derivative display of Section 3.2) are incorporated directly into the definitions and statements.
- **Joint non-vacuity witnesses**: `ParticularCases.lean` supplies explicit non-constant physical parameter tuples (`heatFlux_nondegenerate_witness`, `convective_linear_nondegenerate_witness`) verifying that all hypotheses of `exists_isHeatFluxStefanSol` and `exists_convective_linear_stefanSol` are simultaneously satisfiable away from the constant-coefficient case.

## Module & Source Mapping

| Source Section / Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root umbrella (`arXiv:2207.09104v1`) | `Papers/arxiv_2207_09104.lean` | Public re-export of all submodules |
| Sec. 1 (eqs. (1)–(14)), Sec. 2 (eqs. (15), (21), (28), (33)), Sec. 3 (eqs. (30)–(31), (46)–(52), (54), (61)) | `Papers/arxiv_2207_09104/Defs.lean` | `vapourBoundary`, `vapourTemp`, `vapourTemp_flux_balance_iff`, `exists_pos_vapourParam`, `similarityVar`, `IsHeatFluxStefanSol`, `IsConvectiveStefanSol`, `IsHeatFluxODEBVP`, `IsConvectiveODEBVP`, `IsCoeffBoundedLipschitz`, `tirskiiE`, `tirskiiPhi`, `phiTilde`, `epsHeatFlux`, `epsConvective`, `phiLower`, `phiUpper` |
| Sec. 3 (Lemmas 3.1–3.4, Lemma 3.7, eqs. (50)–(51), (56)–(58)) | `Papers/arxiv_2207_09104/KernelBounds.lean` | `clampExtend`, `integral_exp_neg_mul_sq_div_rpow`, `le_tirskiiE`, `tirskiiE_le`, `le_tirskiiPhi`, `tirskiiPhi_le`, `abs_tirskiiE_sub_le`, `abs_tirskiiPhi_sub_le`, `phiTilde_mono`, `existsUnique_xiStar_heatFlux`, `exists_xiStar_convective`, `existsUnique_root_phiLower`, `existsUnique_root_phiUpper`, `exists_roots_phiLower_phiUpper` |
| Sec. 2 (eqs. (15)–(44) and temperature displays), Sec. 3.2 (derivative display) | `Papers/arxiv_2207_09104/SimilarityReduction.lean` | `isHeatFluxStefanSol_iff_dimless`, `isConvectiveStefanSol_iff_dimless`, `isHeatFluxODEBVP_iff_dimlessStefanSol`, `isHeatFluxStefanSol_of_odeBVP`, `isConvectiveODEBVP_iff_dimlessStefanSol`, `isConvectiveStefanSol_of_odeBVP`, `isHeatFluxODEBVP_iff_integral`, `hasDerivWithinAt_convective_integralSol`, `isConvectiveODEBVP_iff_integral` |
| Sec. 3.1 (eq. (45), Theorem 3.5, Lemma 3.6, Theorems 3.9–3.10, eq. (53)) | `Papers/arxiv_2207_09104/HeatFluxExistence.lean` | `heatFluxOp`, `contractingWith_heatFluxOp`, `heatFluxSol`, `existsUnique_heatFlux_integralSol`, `heatFluxFamilySol`, `continuousOn_heatFluxFamilySol`, `heatFluxPhiMap`, `continuousOn_heatFluxPhiMap`, `phiLower_le_heatFluxPhiMap`, `heatFluxPhiMap_le_phiUpper`, `exists_heatFlux_meltingRoot`, `exists_heatFlux_meltingRoot_of_contraction`, `exists_isHeatFluxStefanSol`, `exists_isHeatFluxStefanSol_of_contraction` |
| Sec. 3.2 (eq. (60), Theorem 3.11, Lemma 3.12, Theorems 3.13–3.14, eqs. (62)–(63)) | `Papers/arxiv_2207_09104/ConvectiveExistence.lean` | `convectiveOp`, `contractingWith_convectiveOp`, `convectiveSol`, `existsUnique_convective_integralSol`, `convectiveSol_pos`, `convectiveSol_le_one`, `convectiveFamilySol`, `continuousOn_convectiveFamilySol`, `convectivePhiMap`, `continuousOn_convectivePhiMap`, `convectivePhiMap_le_phiUpper`, `convectivePhiMap_lt_phiUpper`, `exists_convective_meltingRoot`, `exists_convective_meltingRoot_of_xiStar`, `exists_isConvectiveStefanSol` |
| Sec. 4.1 (eqs. (64)–(69)), Sec. 4.2 (eqs. (70)–(73)), non-vacuity | `Papers/arxiv_2207_09104/ParticularCases.lean` | `tirskiiE_const_one`, `tirskiiPhi_const_one`, `constHeatFluxProfile`, `existsUnique_heatFlux_const_stefanSol`, `constConvectiveProfile`, `existsUnique_convective_const_stefanSol`, `linSpecHeat`, `linThermalCond`, `constDensity`, `tirskiiE_linear_matched`, `exists_convective_linear_stefanSol`, `heatFlux_nondegenerate_witness`, `convective_linear_nondegenerate_witness` |
| Sec. 1–3 discrepancies | `Papers/arxiv_2207_09104/Counterexamples.lean` | `not_vapourTemp_flux_balance_of_paper_eq9`, `not_heatFlux_paper_qStar_M_matches_pde`, `not_heatFlux_paper_eq30_with_lam_theta_m`, `not_convective_paper_eq_e10_solves_odeBVP`, `not_convective_paper_eq_e11_matches_odeBVP`, `convective_paper_ste_neg_of_theta_star_gt`, `not_paper_lem2_upper_bound`, `not_paper_lem2_a_exponent`, `not_paper_epsHat_lt_one_implies_contraction` |
| Sec. 3–4 envelope & particular-case discrepancies | `Papers/arxiv_2207_09104/EnvelopeCounterexamples.lean` | `not_paper_phi2_at_alpha0`, `not_paper_phi_le_phi2_and_phi1_le_phi`, `not_paper_lem6_without_rpow`, `not_paper_lem6_without_lower_bound`, `not_paper_lem7_heatFlux_envelope`, `no_root_gt_alpha0_heatFlux_const_when_small`, `no_root_gt_alpha0_convective_const_when_small`, `not_paper_e30_eq_tirskiiE`, `not_paper_e32_solves_integral` |

## Verification

Build and check the full paper target and inspect standard axioms from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2207_09104
```
