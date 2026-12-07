# Formalization of `arXiv:2210.14217v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Jacobo Ayensa-Jiménez, Mohamed H. Doweidar, Manuel Doblaré, and Eamonn A. Gaffney,  
> *Cell dynamics in microfluidic devices under heterogeneous chemotaxis and growth conditions: a mathematical study*,  
> [`arXiv:2210.14217v2`](https://arxiv.org/abs/2210.14217) (`math.AP`, 2022; compiled source `template_v1.2.tex`).

## Source & Attribution

- **Title**: *Cell dynamics in microfluidic devices under heterogeneous chemotaxis and growth conditions: a mathematical study*
- **Author(s)**: Jacobo Ayensa-Jiménez, Mohamed H. Doweidar, Manuel Doblaré, Eamonn A. Gaffney
- **Copyright**: Copyright © 2022 Jacobo Ayensa-Jiménez, Mohamed H. Doweidar, Manuel Doblaré, Eamonn A. Gaffney (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.14217 (`arXiv:2210.14217v2`); arXiv math.AP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Modules

The source paper develops an analytical and asymptotic study of chemotactic cell migration and logistic proliferation in heterogeneous environments and microfluidic oxygen-gradient devices across Sections 2–4 and Appendices A–B (no numbered theorem environments; mathematical claims are derivations, exact characteristic formulas, asymptotic expansions, and PDE/ODE reductions). All 16 Lean modules compile with zero `sorry`s under standard Lean axioms inside `namespace Papers.arxiv_2210_14217` (`Papers/arxiv_2210_14217.lean`).

| Module | Paper Scope | Main Formalized Content |
|---|---|---|
| `Model.lean` | Sec. 2.1, 2.2.1, 3.1 | Dimensional & dimensionless microfluidic PDEs (`IsDimMicrofluidicSol`, `IsDimensionlessMicrofluidicSol`), `piOne`–`piFour`, non-dimensionalization, parabolic/hyperbolic PDEs, characteristic families (`IsFirstFamilyCharSol`, `IsSecondFamilyCharSol`), Grönwall uniqueness |
| `Characteristics.lean` | Sec. 2.2.1 | Linear & separable characteristic maps (`linearCharMap`, `linearCharInv`, `separableCharCond`), time-reversal symmetry, reciprocal ODE (`IsReciprocalCharODE`), `charDensitySol` |
| `OuterVerification.lean` | Sec. 2.2.1 | Multivariable PDE verification `isOuterHyperbolicSol_charDensitySol`, `O(u₀²)` leading-order reduction `charDensitySol_separable_small_u0_isBigO` |
| `InnerComposite.lean` | Sec. 2.2.2–2.2.3 | Moving-frame heat reduction (`outerFromInner_heat_error_le_of_pde`), `innerHeatSol` with Heaviside limit, `compositeSol`, `specialCompositeSol` front continuity |
| `FastTransient.lean` | App. B | Rescaled chemoattractant PDE (`IsTransientChemoPDESol`), `IsOuterChemoODESol` (`outerLinearSol`, `outerQuadSol`, `outerHyperbolicSol`, `outerSinhSol`, `outerCoshSol`), Fourier sine modal ODE & completeness (`abs_compositeTransientSol_sub_vOut_le_of_pde`) |
| `LinearExpCases.lean` | Sec. 2.3.1, 2.3.3 | Linear (`linCharF`/`G`/`Front`, `linConstOuterSol`), oscillatory linear (`oscCharF`/`G`/`Front`), and exponential (`expCharF`/`G`/`Front`, `expPart*`) chemotaxis solutions |
| `QuadraticCases.lean` | Sec. 2.3.2 | Quadratic chemotaxis for `Δ = 0` (`quadZero*`) and `Δ < 0` (`quadNeg*`) plus small-time `O(t³)`/`O(t²)`/`O(u₀²)` asymptotic proofs |
| `QuadraticPosCase.lean` | Sec. 2.3.2 | Quadratic chemotaxis for `Δ > 0` (`gammaPlus`, `gammaMinus`, `quadPos*`, `quadPosSmallTimeProfile`) plus small-time asymptotic proofs |
| `OscillatoryAsymptotics.lean` | App. A | Slow WKB (`oscSlowApprox`), fast multiple-scales (`oscFastApprox`), dominant chemotaxis (`oscDomChemoApprox`), and dominant growth (`oscDomGrowthApprox`) asymptotic error bounds |
| `MicrofluidicHighO2.lean` | Sec. 3.1.2 | High-O₂ exact (`highO2CharF`/`G`/`Front`, `highO2Profile`) and paper-printed (`*Paper`) formulas, `highO2ExactC1`, `highO2ExactC0` |
| `HighO2Asymptotics.lean` | Sec. 3.1.2, Sec. 4 | Small-`λ` `O(λ² t²)` expansions (`highO2PaperH1`/`H2`, `highO2ExactC0`) and `λ`-sensitivity of the high-O₂ front speed |
| `MicrofluidicLowO2.lean` | Sec. 3.1.2, Sec. 4 | Low-O₂ gradient (`lowO2Grad*`) & symmetric (`lowO2Symm*`) solutions, repaired (`*Profile`) vs. printed `equfin` (`*ProfilePaper`) profiles, sharp `x*(t) ≤ 1 ↔ S(t) ≤ tanh(√λ / 2)` bound, unnormalized `lowO2GradFrontSpeed` monotonicity in `λ` |
| `LowO2Verification.lean` | Sec. 3.1.2, Sec. 4 | Outer hyperbolic PDE verification (`isOuterHyperbolicSol_lowO2GradProfile`, `isOuterHyperbolicSol_lowO2SymmProfile`), boundary-normalized amplitude `lowO2GradNormalizedAmp` (`v(t, 1) = ψ₂(t)`), and `λ`-monotonicity reversal (`strictAntiOn_lowO2GradNormalizedFrontSpeed_lam_zero`, `eventually_lt_lowO2GradNormalizedFrontSpeed_nhds_zero`) |
| `MicrofluidicWeakCons.lean` | Sec. 3.1.1, Sec. 3.1.2 | Weak-consumption characteristics (`weakCons*`), `michaelisMenten` & `hillLangmuir` kinetics, PDE bridges (`isTransientChemoPDESol_of_{zero,const,linear}_consumption`) |
| `Discrepancies.lean` | Sec. 2–4, App. A.4 | Formal standard-Lean-axioms counterexamples and sharp comparisons for every typographical/analytical discrepancy in `template_v1.2.tex` |
| `Witnesses.lean` | Sec. 2–4, App. A–B | Unconditional non-degenerate joint witnesses and Figures 3, 5–7, 10, 11 regime instantiations |

*Note on non-mathematical figures:* Analytical vs. finite-difference comparison figures (`figures/lin.png`, `osc.png`, `omega_*.png`, `beta_small.png`, `A_small.png`, `poly_*.png`, `exp.png`, `transition_*.png`, `profile_*.png`) display numerical PDE simulations (`D = 10⁻³`/`10⁻⁴`) and are outside the scope of symbolic formalization, whereas the geometric/schematic content of `Config_1.png`, `Config_2.png`, `fig:cplane`, `high_O2.png`, and `low_O2.png` is captured in the domain, BC, and characteristic-plane definitions (`Model.lean`, `Characteristics.lean`, `MicrofluidicHighO2.lean`, `MicrofluidicLowO2.lean`).

## Formalization Notes

Every repairable discrepancy observed in the compiled source `template_v1.2.tex` (`arXiv:2210.14217v2`) is preserved alongside its repaired formulation, and each divergence is proved as a zero-`sorry`, standard-Lean-axioms theorem in `Papers.arxiv_2210_14217`:

1. **Sec. 2.2.2 (`template_v1.2.tex:298`, moving-frame PDE)**: The transformed equation omits the factor $U$ on $-\alpha_x$ and writes $u_{XX}$ for $U_{XX}$ (`inner_chemotaxis_term_ne_of_ne_one`, `inner_pde_rhs_and_second_deriv_discrepancy` in `Discrepancies.lean`).
2. **Sec. 2.3.2 (`template_v1.2.tex:519`, `eq:app1`, $\Delta < 0$)**: For the Figure 6b parameters $a = b = c = 2$ at $t = 1/4$, $\frac{1}{3}(t\sqrt{-\Delta}/2)^2 = \frac{1}{16} = 0.0625 > 0.06$ (`quadNeg_app1_at_quarter` in `Discrepancies.lean`).
3. **Sec. 2.3.2 (`template_v1.2.tex:546-551`, $\Delta > 0$)**: Three occurrences write $t\sqrt{-\Delta}/2$ where $\Delta > 0$ requires $t\sqrt{\Delta}/2$, and the small-time density equation omits the $\mathcal{O}(t^2)$ remainder relative to $u_0 e^t f(G(t;x))/f(x)$ (`quadPos_neg_disc_sqrt_discrepancy`, `quadPosSmallTimeProfile_discrepancy_at_tenth` in `Discrepancies.lean`; sharp remainder proved in `QuadraticPosCase.lean`).
4. **Sec. 2.3.3 (`template_v1.2.tex:596`, exponential chemotaxis)**: The rightmost expression $\sqrt{ab}\,\mathcal{T}(\tau)$ omits the factor $\lambda$ present in $\sqrt{ab}\,\lambda\mathcal{T}(\tau)$ (`expChar_integral_factor_counterexample` in `Discrepancies.lean`).
5. **Sec. 3.1 (`template_v1.2.tex:651-652, 681, 690, 698-699`)**:
   - `eq:Pi_4` (`template_v1.2.tex:690`) prints $\Pi_4 = \frac{\alpha_B c_{\mathrm{sat}}}{\alpha_n B^*}$ (`piFourPaper`) with a spurious factor $c_{\mathrm{sat}}$ relative to the dimensional equation (`piFour`, proved distinct when $c_{\mathrm{sat}} \neq 1$ in `piFourPaper_ne_piFour`, `piFourPaper_counterexample`).
   - `eq:governing_b_d` (`template_v1.2.tex:681`) prints $+\Pi_4 w(v,u)$ whereas `eq:governing_dimensionless_1b` (`template_v1.2.tex:710`) uses $-\Pi_4 w(v,u)$ (`microfluidic_chemoattractant_sign_discrepancy`).
   - `eq:boundary` (`template_v1.2.tex:651-652`) and `eq:boundary_d` (`template_v1.2.tex:698-699`) write $\partial f_n/\partial x|_{x=0,1} = 0$ instead of zero flux $f_n|_{x=0,1} = 0$ (`deriv_flux_zero_not_hasZeroFluxBC`).
6. **Sec. 2.2.3 (`template_v1.2.tex:334-341`, special composite approximation)**: The prefactor $u_{\mathrm{an}}(x^*(t), t) = u_0(0) e^t f(0)/f(x^*(t))$ evaluates $f$ at $x^*(t)$ rather than $x$ (`specialOuterApprox_front_ne_source_rhs`, `specialCompositeSol_ne_sourceSpecialCompositeSol` in `InnerComposite.lean`).
7. **Sec. 3.1.2 (`template_v1.2.tex:862-864, 875, 882`, high-O₂ case)**:
   - `eq:ex2_1` and `eq:ex2_3` omit $e^{k\lambda t}$ before $k\int_0^t \Delta\psi(\eta)e^{-k\lambda\eta}\,d\eta$, while `eq:ex2_2` includes an extraneous $e^{-k\lambda t}$ before the integral (`highO2FrontPaper_fails_charODE` in `MicrofluidicHighO2.lean`; `highO2Paper_formulas_discrepancy` in `Discrepancies.lean`).
   - `template_v1.2.tex:875` omits $\lambda$ in $\frac{1}{2}X^2$ (`highO2GrowthKPaper` vs. `highO2GrowthK`).
   - `template_v1.2.tex:882` prints $\frac{1-e^{-2\lambda t}}{4\lambda}$ for the quadratic exponent coefficient (the exact integral evaluates to $\frac{1-e^{-2\lambda t}}{4}$) and scales $h_1$ by $1/3$ while defining $h_1$ and $h_2$ with `highO2FrontPaper` (`highO2_L882_quad_coeff_and_C0_discrepancy` in `Discrepancies.lean`).
8. **Sec. 3.1.2 (`template_v1.2.tex:922, 925, 942, 949, 953, 956-957, 961-962, 968, 973`, low-O₂ cases)**:
   - `template_v1.2.tex:922` defines the gradient and symmetric boundary problems with $v(x=0,t)=0, v(x=1,t)=\psi(t)$ and $v(x=0,t)=v(x=1,t)=\psi(t)$, whereas `vout3` (`L925`) and `vout4` (`L956`) omit the normalizing factors $1/\sinh(\sqrt{\lambda})$ and $1/\cosh(\sqrt{\lambda})$, and `L957` prints $\beta(t,x)=1$ before using $\beta=m(v)$ at `L970` (`lowO2_boundary_normalization_discrepancies` in `Discrepancies.lean`; exact normalized solution `outerHyperbolicSol_zero_eq_outerSinhSol` in `LowO2Verification.lean`).
   - `equfin` (`template_v1.2.tex:942`, reused at `L968`) places $K = m(v) - k v_{xx}$ in both the exponential `p` slot and the logistic denominator `q` slot of `eq:u_sol`, whereas `eq:governing_dimensionless_4a` requires $q = \beta = m(v)$ (`lowO2GradProfile`, `lowO2SymmProfile`, and `isOuterHyperbolicSol_lowO2{Grad,Symm}Profile` in `LowO2Verification.lean`; printed `q = K` formulas preserved as `lowO2GradProfilePaper`, `lowO2SymmProfilePaper`, and proved distinct from the PDE solution in `lowO2_equfin_L942_L968_discrepancy` in `Discrepancies.lean`).
   - `template_v1.2.tex:949` and `953` print the reciprocal of the exact $\cosh$ ratio (`lowO2GradSmallU0Profile_L953_discrepancy`), and `template_v1.2.tex:953` claims $x^*(t) \le 1 \implies \mathcal{T} \le \tanh(1/2)$, whereas the sharp criterion is $\mathcal{S}(t) \le \tanh(\sqrt{\lambda}/2)$ (`lowO2GradFront_le_one_iff` in `MicrofluidicLowO2.lean`; bidirectional counterexample `lowO2GradFront_le_one_not_iff_calT_le_tanh_half` in `Discrepancies.lean`).
   - `eq:ex3b_1`–`eq:ex3b_2` (`template_v1.2.tex:961-962`) print $\arctan$ instead of $\operatorname{artanh}$ (`lowO2SymmGPaper_lowO2SymmFPaper_ne` in `MicrofluidicLowO2.lean`). Compiled `template_v1.2.tex:973` itself prints the exact $\sinh$ ratio `lowO2SymmSmallU0Profile`, diverging when evaluated with `eq:ex3b_2`'s printed $\arctan$ map `lowO2SymmGPaper` (`lowO2SymmSmallU0Profile_L973_discrepancy` in `Discrepancies.lean`).
9. **Sec. 4 (`template_v1.2.tex:1002, 1019-1021`, discussion)**:
   - `template_v1.2.tex:1002` prints $(\alpha(t,x) u_x)_x$ instead of $(\alpha(t,x) u)_x$ (`discussion_L1002_chemotaxis_pde_discrepancy`).
   - `template_v1.2.tex:1020-1021` uses the high-O₂ front derivative from `eq:ex2_3` to conclude that increasing $\lambda$ always slows a right-moving front; using the exact `highO2Front`, for the Figure 10b parameters $k = 1, \psi_2 \equiv 1, \lambda = 1/10, t = 2/3$, the wave is right-moving ($dx^*/dt > 0$) yet $\partial/\partial\lambda\,(dx^*/dt) > 0$ (`highO2Front_const_speed_lam_sign_flip` in `HighO2Asymptotics.lean`; `highO2Front_right_moving_and_speed_increases_with_lam` in `Discrepancies.lean`).
   - `template_v1.2.tex:1019, 1021` specifies fixed right boundary data $v(t,1)=\psi_2(t)$ ($\psi_1(t)=0$), differentiates `eq:ex3a_3` while omitting $k$ in the numerator (`lowO2GradFrontSpeed_L1021_discrepancy`), and concludes that increasing $\lambda$ always speeds up a right-moving low-O₂ front. While the unnormalized `vout3` ansatz at fixed $\psi$ satisfies `strictMonoOn_lowO2GradFrontSpeed_lam` (`MicrofluidicLowO2.lean`), enforcing the boundary normalization $\psi(t)=\psi_2(t)/\sinh(\sqrt{\lambda})$ gives $dx^*/dt|_{t=0} = k\sqrt{\lambda}\,\psi_2(0)/\sinh(\sqrt{\lambda})$, which **strictly decreases** with $\lambda$ at $t=0$ and for small $t > 0$ (`strictAntiOn_lowO2GradNormalizedFrontSpeed_lam_zero` and `eventually_lt_lowO2GradNormalizedFrontSpeed_nhds_zero` in `LowO2Verification.lean`; `lowO2_boundary_normalization_discrepancies` in `Discrepancies.lean`).
10. **Appendix A.4 (`template_v1.2.tex:1220`, dominant growth)**: Prints $-A$ and $\gamma^2 r^* - \gamma$ in the first-order oscillatory correction where exact integration of the ODE gives $+a$ and $\gamma^2 (r^* - 1)$ (`oscDomGrowthApprox_L1220_discrepancy` in `Discrepancies.lean`).
