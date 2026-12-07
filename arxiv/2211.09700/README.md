# Granular $F$-Transform and Its Application (`arXiv:2211.09700v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Granular F-transform and its application* by Abha Tripathi, S. P. Tiwari,
and J. Kavikumar (`arXiv:2211.09700v1`, 2022).

## Formalization Notes

The notes below record compiled-source statement discrepancies encountered while formalizing
`arXiv:2211.09700v1` (*Granular F-transform and its application* by Abha Tripathi, S. P. Tiwari,
and J. Kavikumar, `abb.tex`), together with the corresponding
Lean 4 counterexamples and amended theorems in `namespace Papers.arxiv_2211_09700`.

1. **Section 2, Remark 2.1(iii) (`abb.tex:75-76`) — Nonlinear single-variable HMF products**:
   - *Compiled statement*: Writes $\mathbb{K}(\widehat{a}_1 * \widehat{a}_2) = a_1^{\mathrm{gr}}(\alpha, \mu_{a_1}) * a_2^{\mathrm{gr}}(\alpha, \mu_{a_2})$ for $* \in \{+, -, \cdot, /\}$. When two factors share a single RDM variable $\mu \in [0, 1]$, pointwise multiplication produces expressions quadratic in $\mu$ that are not horizontal membership functions of any fuzzy number in $E^1$ (whose HMFs are affine in $\mu$ at each fixed $\alpha$).
   - *Counterexample & repair*: `erratum_rem2_1_iii_hmf_product_not_closed` (`GranularPreliminaries.lean`) proves that for the positive triangular fuzzy number $\widehat{a} = (1, 2, 3)$, no fuzzy number in $E^1$ has HMF equal to $(a^{\mathrm{gr}}(\alpha, \mu))^2$ on $[0, 1]^2$. Multivariable HMF evaluation over independent factor RDM coordinates $\mu \in [0, 1]^m$ is formalized via `hmfComp` (`Defs.lean`), and coupled-RDM distributivity at the HMF level is proved in `hmf_add_mul_distrib`.

2. **Section 2, Remark 2.1(iv) (`abb.tex:78`) — Sign in subtraction antisymmetry**:
   - *Compiled statement*: Displays $\widehat{a}_1 - \widehat{a}_2 = -(\widehat{a}_1 + \widehat{a}_2)$.
   - *Counterexample & repair*: `erratum_rem2_1_iv_sub_sign` (`GranularPreliminaries.lean`) refutes the printed sign on positive triangular fuzzy numbers $\widehat{a}_1 = \widehat{a}_2 = (1, 2, 3)$, and `hmf_sub_anticomm` proves the intended antisymmetry identity $a_1^{\mathrm{gr}}(\alpha, \mu) - a_2^{\mathrm{gr}}(\alpha, \mu) = -(a_2^{\mathrm{gr}}(\alpha, \mu) - a_1^{\mathrm{gr}}(\alpha, \mu))$.

3. **Section 2, Definition 2.3 (`abb.tex:88-91`) — Coupled vs. independent RDM variables in $d^{\mathrm{gr}}$**:
   - *Compiled statement*: Writes $d^{\mathrm{gr}}(\widehat{a}_1, \widehat{a}_2) = \sup_{\alpha \in [0, 1]} \max_{\mu_{a_1}, \mu_{a_2} \in [0, 1]} |a_1^{\mathrm{gr}}(\alpha, \mu_{a_1}) - a_2^{\mathrm{gr}}(\alpha, \mu_{a_2})|$ with two independent RDM variables $\mu_{a_1}, \mu_{a_2}$.
   - *Counterexample & repair*: `erratum_def2_3_decoupled_metric` (`GranularPreliminaries.lean`) shows that maximizing over independent $\mu_1, \mu_2 \in [0, 1]$ yields `decoupledGrDist a a = a.upper 0 - a.lower 0 > 0` for every non-crisp fuzzy number (counterexample to metric reflexivity $d^{\mathrm{gr}}(\widehat{a}, \widehat{a}) = 0$ and granular continuity of constant non-crisp maps). Coupling $\mu_{a_1} = \mu_{a_2} = \mu \in [0, 1]$ gives the metric `FuzzyNumber.grDist` (`grDist_coupled_self_zero`).

4. **Section 2, Proposition 2.1 (`abb.tex:100-103`) — Converse of HMF differentiability**:
   - *Compiled statement*: States that $\widehat{g} : [a_1, a_2] \to E^1$ is granular differentiable at $u$ if and only if $g^{\mathrm{gr}}(u, \alpha, \mu_g)$ is differentiable with respect to $u$.
   - *Counterexample & repair*: `erratum_prop2_1_converse` (`GranularPreliminaries.lean`) shows that `prop21Counterexample` ($\widehat{g}(u) = (0, 2u^2, u)$ on $[0, 1/2]$) has two-sided differentiable HMF slices at the interior point $u = 3/8$ with derivative $\frac{3}{2}\alpha + (1 - \alpha)\mu$ (decreasing from $3/2$ at $\alpha = 1$ to $1$ at $\alpha = 0, \mu = 1$), so no fuzzy number in $E^1$ can represent its granular derivative. The forward implication is proved in `hasDerivAt_hmf_and_deriv_eq_of_hasGrDerivAt`, and the exact uniform HMF characterization toward a valid `FuzzyNumber` derivative is proved in `exists_hasGrDerivAt_iff_uniform_hmf`.

5. **Section 2, Proposition 2.2 (`abb.tex:104-109`) — Converse of HMF partial differentiability**:
   - *Compiled statement*: States that $\widehat{g}(\widehat{p}_1(u), \dots, \widehat{p}_m(u))$ is granular partial differentiable with respect to $\widehat{p}_i(u)$ if and only if its horizontal membership function is differentiable with respect to $\mathbb{K}(\widehat{p}_i)$.
   - *Counterexample & repair*: For $m = 1$, $G(z) = -z_0^2$, and positive non-crisp $\widehat{p}_0(u) = (1, 2, 3)$, `erratum_prop2_2_converse` (`GranularPreliminaries.lean`) shows that every HMF partial slice $z \mapsto -z^2$ is differentiable with derivative $-2\,p_0^{\mathrm{gr}}(\alpha, \mu_0)$, yet at $\alpha = 0$ the derivative increases from $-2 \cdot 3 = -6$ ($\mu = 1$) to $-2 \cdot 1 = -2$ ($\mu = 0$), violating endpoint ordering `dG.lower 0 ≤ dG.upper 0` so no `dG : FuzzyNumber` exists. Forward HMF slice differentiation is proved in `hasDerivAt_hmfPartialSlice_and_deriv_eq_of_hasGrPartialDerivAt`, and the exact uniform HMF characterization toward a valid `FuzzyNumber` partial derivative is proved in `exists_hasGrPartialDerivAt_iff_uniform_hmf`.

6. **Section 3, Proposition 3.2 (`abb.tex:189-192`) — Order-interval restriction $S$ in least-squares minimization**:
   - *Compiled statement*: States that $F_i^{\mathrm{gr}}[\widehat{g}]$ minimizes $\Phi(\widehat{a}) = \oint_{a_1}^{a_2} (\widehat{g}(u) - \widehat{a})^2 P_i(u)\,du$ in the order interval $S = \{\widehat{a} \in E^1 : \widehat{g}(a_1) \le \widehat{a} \le \widehat{g}(a_2)\}$.
   - *Counterexample & repair*: For a non-monotone smooth fuzzy function such as $\widehat{g}(u) = \mathrm{ofReal}(u(2 - u))$ on $[0, 2]$, `erratum_prop3_2_nonmonotone_outside_S` (`GranularTransform.lean`) proves that $S = \{0\}$ while $F_1^{\mathrm{gr}}[\widehat{g}] = \mathrm{ofReal}(5/6) \notin S$. Global optimality and uniqueness over all of $E^1$ are proved unconditionally in `grSqErrorFunctional_min` and `grSqErrorFunctional_eq_min_iff`, and membership $F_i^{\mathrm{gr}}[\widehat{g}] \in S$ under endpoint bounds $\widehat{g}(a_1) \le \widehat{g}(u) \le \widehat{g}(a_2)$ is proved in `grFTransformComp_mem_endpoint_order_interval`.

7. **Section 3, Proposition 3.4 (`abb.tex:226-232`) — Dependence of mean-value cutoffs on $(\alpha, \mu)$**:
   - *Compiled statement*: Quantifies a single pair of cutoffs $c_1, c_2$ giving a fuzzy-number identity $F_i^{\mathrm{gr}}[\widehat{g}] = \frac{1}{h} \oint_{c_1}^{c_2} \widehat{g}(u)\,du$ across all $(\alpha, \mu) \in [0, 1]^2$.
   - *Counterexample & repair*: `erratum_prop3_4_no_uniform_cutoff` (`GranularTransform.lean`) exhibits the continuous triangular fuzzy function $\widehat{g}(u) = (u, u + u^2, u + 2u^2)$ on $[0, 2]$ for which no $(\alpha, \mu)$-independent cutoff $c \in [0, 1]$ satisfies $F_0^{\mathrm{gr}}[\widehat{g}] = \frac{2}{h} \oint_0^c \widehat{g}(u)\,du$ simultaneously at $(0, 0)$ ($c^2 = 1/3$) and $(1, 0)$ ($c^2 + \frac{2}{3}c^3 = 1/2$). The $(\alpha, \mu)$-dependent second mean-value integral representations are proved in `grFTransformComp_hmf_exists_Icc_interior`, `grFTransformComp_hmf_exists_Icc_zero`, and `grFTransformComp_hmf_exists_Icc_last`.

8. **Section 3, Proposition 3.5 (`abb.tex:248-266`) — Boundary vs. interior nodal approximation rate**:
   - *Compiled statement*: Claims $F_i^{\mathrm{gr}}[\widehat{g}] = \widehat{g}(u_i) + O(h^2)$ for all $i = 1, \dots, m$, including the boundary indices $i = 1$ and $i = m$.
   - *Counterexample & repair*: At boundary nodes $i \in \{1, m\}$, the basis function is supported on a single subinterval of length $h$ with integral $h/2$, producing a non-vanishing $O(h)$ first-order term whenever $\widehat{g}'$ is nonzero at the endpoint: for $\widehat{g}(u) = \mathrm{ofReal}(u)$ on $[0, 1]$, `erratum_prop3_5_boundary_not_O_h_sq` (`GranularTransform.lean`) proves $d^{\mathrm{gr}}(F_0^{\mathrm{gr}}[\widehat{g}], \widehat{g}(0)) = h/3$, which is not $O(h^2)$ as $m \to \infty$. Second-order $O(h^2)$ accuracy at interior nodes is proved in `grDist_grFTransformComp_node_interior_le`, general $O(h)$ boundary bounds in `grDist_grFTransformComp_node_zero_le` and `grDist_grFTransformComp_node_last_le`, and $O(h^2)$ boundary bounds under vanishing boundary derivative in `grDist_grFTransformComp_node_zero_le_of_deriv_zero` and `grDist_grFTransformComp_node_last_le_of_deriv_zero`.

9. **Section 3, Remark 3.3(ii) (`abb.tex:279`) — Subinterval localization of component proximity**:
   - *Compiled statement*: States that for all $u \in [a_1, a_2]$ and $i = 1, \dots, m - 1$, $d^{\mathrm{gr}}(\widehat{g}(u), F_i^{\mathrm{gr}}[\widehat{g}]) \le \varepsilon$ and $d^{\mathrm{gr}}(\widehat{g}(u), F_{i+1}^{\mathrm{gr}}[\widehat{g}]) \le \varepsilon$, omitting the subinterval restriction $u \in [u_i, u_{i+1}]$ and mesh condition $2h < \delta$.
   - *Counterexample & repair*: `erratum_rem3_2_ii_global_u_false` (`GranularInverseTransform.lean`) shows that for $\widehat{g}(u) = \mathrm{ofReal}(u)$ on $[0, 2]$ and every uniform fuzzy partition with $m \ge 3$, $d^{\mathrm{gr}}(\widehat{g}(2), F_0^{\mathrm{gr}}[\widehat{g}]) \ge 1 > 1/2$. The localized subinterval bound for $u \in [u_i, u_{i+1}]$ with $2h < \delta$ is proved in `grDist_grFTransformComp_adj_le_of_step_lt` and used to establish Proposition 3.6 (`exists_fuzzyPartition_grDist_invGrFTransform_le`).

10. **Section 4.2, Equilibrium $E_7$ positivity inequalities (`abb.tex:429-432`) — Swapped ratio inside square roots**:
    - *Compiled statement*: Lists existence/positivity inequalities for $E_7$ using $\sqrt{a_1 / a_2}$ in place of $\sqrt{a_2 / a_1}$ (and vice versa) relative to the equilibrium formula in `abb.tex:428`.
    - *Counterexample & repair*: `erratum_eqE7_positivity_swapped_ratios` (`PreyPredatorEquilibria.lean`) exhibits positive crisp parameters $(a_1, a_2, a_3, a_4, a_5) = (1, 16, 1, 1/4, 10)$ satisfying all three printed inequalities while giving $p_{e_7} = -14/11 < 0$. The exact necessary and sufficient positivity criterion for $E_7$ is proved in `eqE7_pos_iff`.

11. **Section 4.2, Theorem 4.1 (`abb.tex:475-481`) — Converse lift of crisp Lyapunov functions to $E^1$**:
    - *Compiled statement*: States that a fuzzy equilibrium point $\widehat{p}_e$ is globally asymptotically fuzzy stable if and only if $\mathbb{K}(\widehat{p}_e)$ is globally asymptotically stable, lifting a crisp Lyapunov function $V$ via $\mathbb{K}(\widehat{U}(\widehat{p})) = V(\mathbb{K}(\widehat{p}))$ (`abb.tex:480`).
    - *Counterexample & repair*: For any equilibrium $x_e \in \mathbb{R}^3$ and any positive-definite crisp Lyapunov function $V$ ($V(x_e) = 0$ and $V(x) > 0$ for $x \neq x_e$), `erratum_thm4_1_fuzzyLyapunov_converse_false` (`PreyPredatorEquilibria.lean`) evaluates $V$ on the symmetric non-crisp triangular fuzzy state $\widehat{p}_c = (x_{e,c} - 1, x_{e,c}, x_{e,c} + 1)$, obtaining $V(p^{\mathrm{gr}}(0, 1/2)) = 0$ while $V(p^{\mathrm{gr}}(0, 0)) > 0$ and $V(p^{\mathrm{gr}}(0, 1)) > 0$, which cannot equal the HMF of any `u : FuzzyNumber` (which is affine in $\mu$). The forward implication from `IsFuzzyLyapunovFunctionOn` to parameterized HMF Lyapunov stability and strict orbital descent is proved in `IsFuzzyLyapunovFunctionOn.isParameterizedLyapunovStableOn`, and the exact linear/local dynamical equivalences are proved in `isFuzzyMatrixStable_iff_isUniformlyAsymptoticallyStable` and `IsLocallyAsymptoticallyFuzzyStable.isDynamicallyLocallyAsymptoticallyStable` (`PreyPredatorStability.lean`).

12. **Section 4.2, Item (viii) & Example 4.4 (`abb.tex:685-733`) — Routh–Hurwitz criterion for $E_7$ and upper-cut behavior**:
    - *Compiled statement*: Item (viii) (`abb.tex:686-696`) states that $E_7$ is locally asymptotically stable if $a_3 \sqrt{a_1 a_2} < a_4 + a_5$, $a_2 \ge a_1$, and $a_1 a_3 \ge 1$; Example 4.4 (`abb.tex:698-733`) concludes fuzzy stability of $\widehat{E}_7$ across all $(\alpha, \mu) \in [0, 1]^2$ for $\widehat{a}_1 = (1, 2, 3)$, $\widehat{a}_2 = (2, 4, 6)$, $\widehat{a}_3 = (1, 2, 3)$, $\widehat{a}_4 = (3, 4, 5)$, $\widehat{a}_5 = (1, 2, 3)$.
    - *Counterexamples & repairs*: `erratum_eqE7_hurwitz_a1a3_counterexample` (`PreyPredatorStability.lean`) exhibits positive parameters $(a_1, a_2, a_3, a_4, a_5) = (578, 648, 1/400, 24, 1)$ (giving $r_{e_7} = 612$, $\sqrt{a_2/a_1} = 18/17$, $E_7 = (1327/22450, 5001/44900, 612) > 0$, $a_3 \sqrt{a_1 a_2} = 153/100 < 25 = a_4 + a_5$, $a_1 \le a_2$, and $a_1 a_3 = 289/200 \ge 1$) for which the Routh–Hurwitz inequality $\mathrm{tr}(J) \cdot \Sigma_2 < \det(J)$ fails (`¬ J.IsHurwitzStable`). The exact Routh–Hurwitz characterization is proved in `isHurwitzStable_jacobian_eqE7_iff`, the repaired sufficient condition $a_3 \ge 1$ (with $a_1 \le a_2$ and $a_3 \sqrt{a_1 a_2} < a_4 + a_5$) is proved in `isHurwitzStable_jacobian_eqE7_of_ge_one` and `isLocallyAsymptoticallyFuzzyStable_eqE7_of_ge_one`, and a genuine non-crisp positive fuzzy witness `stableEqE7Coeff` is verified in `stableEqE7Coeff_isPositive_and_fuzzyStable`. In Example 4.4, `erratum_example4_4_unstable_at_upper_cut` shows that at $(\alpha, \mu) = (0, 1)$ one has $(a_1, a_2, a_3, a_4, a_5) = (3, 6, 3, 5, 3)$, so $a_4 + a_5 = 8 < 3\sqrt{18} = a_3 \sqrt{a_1 a_2}$, $\det J(E_7) > 0$, and $E_7$ is unstable (`¬ IsLocallyAsymptoticallyFuzzyStable`), while `example4_4_hurwitzStable_core_and_lower` verifies Hurwitz stability at the core $\alpha = 1$ and lower cut $(\alpha, \mu) = (0, 0)$.

13. **Section 4.2, Theorem 4.2 (`abb.tex:754-790`) — Goh–Volterra orbital derivative and global vs. local stability of $E_7$**:
    - *Compiled statement*: Claims global asymptotic fuzzy stability of $\widehat{E}_7$ on $(0, \infty)^3$ under parameter inequalities (`abb.tex:789`) by expanding the orbital derivative of the Goh–Volterra function $V$ (`abb.tex:783-787`) without the mutual-assistance cross terms $2 r (p - p_e)(q - q_e) + q_e (p - p_e)(r - r_e) + p_e (q - q_e)(r - r_e)$.
    - *Counterexamples & repairs*: First, whenever $a_3 \sqrt{a_1 a_2} \ne a_4 + a_5$, the coexistence equilibrium $E_6 = (1, 1, (a_4 + a_5)/a_3)$ is a distinct strictly positive constant solution in $(0, \infty)^3$ that never converges to $E_7$ (`erratum_thm4_2_coexistence_equilibrium_blocks_global`, `PreyPredatorLyapunov.lean`) and refutes global parameterized Lyapunov stability `IsParameterizedLyapunovStableOn` on `(0, ∞)³` (`erratum_thm4_2_not_global_parameterizedLyapunovStable`). Second, the exact orbital derivative identity `gohVolterra_orbitalDeriv_eq` is used in `erratum_thm4_2_gohVolterra_deriv_vanishes_and_pos` to prove both that $\dot{V}$ vanishes along $(p_e + \varepsilon\sqrt{a_2}, q_e + \varepsilon\sqrt{a_1}, r_e) \ne E_7$ for every $\varepsilon > 0$ and that $\dot{V} = 180 > 0$ at $(10, 10, 2)$ under all hypotheses of `abb.tex:789`. Local quadratic Lyapunov stability, positive-orthant ball invariance, and exponential decay around any Hurwitz-stable positive $E_7$ are proved in crisp form in `exists_ball_lyapunov_and_expDecay_eqE7` and lifted to fuzzy parameter families `a : Fin 5 → FuzzyNumber` in `exists_ball_isParameterizedLyapunovStableOn_eqE7` (instantiated jointly with global-stability refutation on the non-crisp positive tuple `stableEqE7Coeff` in `stableEqE7Coeff_parameterizedLyapunovStable_and_not_global`).

14. **Section 4.2 & Example 5.1 (`abb.tex:379-386, 460-790, 974-1001`) — Coupled vs. decoupled RDM coordinates**:
    - *Compiled convention*: Equation (3) (`abb.tex:379-386`) introduces independent parameter RDM coordinates $\mu_{a_1}, \dots, \mu_{a_5} \in [0, 1]$ and initial state RDM coordinates $\mu_{p_0}, \mu_{q_0}, \mu_{r_0}$, whereas Remark 2.1(ii) and Examples 4.1–4.4 couple all RDM coordinates to a single $\mu \in [0, 1]$. Coupled and decoupled fuzzy stability differ genuinely for general fuzzy matrices (`coupledVsDecoupledStableMatrix_separates`, `PreyPredatorEquilibria.lean`).
    - *Formalization*: Both conventions are formalized side by side. The coupled-RDM predicates (`IsFuzzyMatrixStable`, `IsLocallyAsymptoticallyFuzzyStable`, `IsFuzzyUnstable`, `IsParameterizedLyapunovStableOn`) and coupled theorems/examples are accompanied by full decoupled-RDM counterparts (`IsDecoupledFuzzyMatrixStable`, `IsDecoupledLocallyAsymptoticallyFuzzyStable`, `IsDecoupledFuzzyUnstable`, `IsDecoupledParameterizedLyapunovStableOn`, decoupled $E_4$–$E_7$ criteria, decoupled Examples 4.1–4.3, `decoupledStableEqE7Coeff`, decoupled Theorem 4.2, and `ex5_initial_slope_signs_decoupled`).

## Source & Attribution

- **Title**: *Granular F-transform and its application*
- **Author(s)**: Abha Tripathi, S. P. Tiwari, J. Kavikumar
- **Copyright**: Copyright © 2022 Abha Tripathi, S. P. Tiwari, J. Kavikumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.09700 (`arXiv:2211.09700v1`, `arXiv:2211.09700`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, analytical examples, statement
repairs, and counterexamples are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture
hypotheses.

- **Shared carriers (`PaperLib/NumericalAnalysis/`)**:
  - `PaperLib/NumericalAnalysis/IntervalArithmetic/FuzzyNumber.lean`: Fuzzy numbers via
    $\alpha$-level cut endpoint functions, horizontal membership functions (HMFs), level-cut
    inversion, the granular metric `grDist` and `MetricSpace` instance, partial order, and
    positivity.
  - `PaperLib/NumericalAnalysis/IntervalArithmetic/GranularCalculus.lean`: Granular continuity,
    modulus of continuity `grModulus`, granular differentiability, and granular interval
    integration `grIntegral`.
  - `PaperLib/NumericalAnalysis/Approximation/FuzzyPartition.lean`: Fuzzy partitions,
    $h$-uniform fuzzy partitions, support-restricted integral reductions, and exact boundary
    ($h/2$) and interior ($h$) basis integrals.
  - `PaperLib/NumericalAnalysis/Approximation/FuzzyTransform.lean`: Canonical triangular hat
    uniform partitions and classical direct and inverse $F$-transform operators.
- **Graphical plots and floating-point trajectory tables**: The figure `.eps` files referenced in
  Figures 1–7 (`abb.tex:333-351, 552-570, 609-628, 666-684, 734-752, 986-1001`) are absent from the
  arXiv source archive and depict HMF/level-set plots and numerical trajectory curves; Tables 5–8
  (`abb.tex:1002-1155`) report 4-decimal floating-point trajectory tabulations at step $h = 0.01$
  for a nonlinear ODE without a closed-form solution (with Table 8 repeating identical entries
  across $\mu$ at $\alpha = 0.5$). All underlying mathematical definitions, exact rational
  equilibrium tables (Examples 4.1–4.4), Example 3.1 HMF/level-set evaluations, the FT-Euler
  midpoint discretization, $(D')^{-1}$ matrix inversion, $O(h^2)$ central-difference consistency,
  RMS error properties, and Example 5.1 initial dynamics (coupled and decoupled in RDM) are
  formalized symbolically.
- **Statement discrepancies**: Where compiled statements in `arXiv:2211.09700v1` require localized
  hypotheses or corrected algebraic signs/ratios, both a concrete counterexample to the literal
  printed statement and the repaired mathematical theorem are proved; see `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2211_09700/Defs.lean`: Multivariable HMF evaluation (`hmfComp`), granular fuzzy
  polynomials and root predicates (`grFuzzyPolyAt`, `grFuzzyPolyEval`, `IsFuzzyRoot`), direct and
  inverse granular $F$-transforms (`grFTransformComp`, `grFTransform`, `invGrFTransform`) with HMF
  commutation and crisp specialization, and the three-species fuzzy prey-predator vector field,
  eight equilibria $E_0$–$E_7$, and Jacobian matrix.
- `Papers/arxiv_2211_09700/GranularPreliminaries.lean`: Section 2 (`abb.tex:63-157`) — HMF
  level-cut recovery, coupled-RDM arithmetic, granular differentiability and partial
  differentiability, granular integration, fuzzy polynomial roots, uniform partition subinterval
  integrals, and Section 2 counterexamples.
- `Papers/arxiv_2211_09700/GranularTransform.lean`: Section 3 (`abb.tex:159-266`) — Direct
  granular $F$-transform constancy, uniform-partition formulas, fuzzy-scalar HMF and cone
  linearity, monotonicity, least-squares variational optimality, modulus-of-continuity bounds,
  second mean-value integral representations, $O(h^2)$ interior / $O(h)$ boundary nodal rates, and
  Section 3 counterexamples.
- `Papers/arxiv_2211_09700/GranularInverseTransform.lean`: Section 3 (`abb.tex:267-352`) —
  Granular inverse $F$-transform linearity, monotonicity, two-term subinterval reduction, uniform
  granular continuity, modulus-of-continuity uniform approximation, `TendstoUniformlyOn`
  convergence across uniform partition families, partition-comparison estimate, Example 3.1 on
  $[0, 3]$, and Remark 3.3(ii) counterexample.
- `Papers/arxiv_2211_09700/PreyPredatorEquilibria.lean`: Section 4.1 and Section 4.2(a)
  (`abb.tex:353-481`) — Granular vs. HMF initial-value problem equivalence, fuzzy equilibrium
  characterizations, equilibria $E_0$–$E_7$ with exact positivity criteria and $E_7$ swapped-ratio
  counterexample, coupled and decoupled fuzzy matrix / Lyapunov stability definitions and
  separation (`coupledVsDecoupledStableMatrix_separates`), and Theorem 4.1 equivalences.
- `Papers/arxiv_2211_09700/PreyPredatorStability.lean`: Section 4.2(b) (`abb.tex:482-753`) — Exact
  Fréchet derivative, coupled and decoupled dynamical Theorem 4.1 equivalences, local instability
  of $E_0$–$E_3$, exact coupled and decoupled Routh–Hurwitz criteria for $E_4$–$E_7$, Examples
  4.1–4.4, decoupled non-crisp $\widehat{E}_7$ witness, and $E_7$ counterexamples.
- `Papers/arxiv_2211_09700/PreyPredatorLyapunov.lean`: Section 4.2(b), Theorem 4.2
  (`abb.tex:754-790`) — Goh–Volterra orbital derivative identity, coupled and decoupled
  global-stability and global parameterized-Lyapunov counterexamples, and repaired crisp and
  coupled/decoupled fuzzy-parameterized local quadratic Lyapunov and exponential stability of
  $E_7$.
- `Papers/arxiv_2211_09700/NumericalMethod.lean`: Section 5 (`abb.tex:792-1156`) — Granular and
  classical $F$-transform ODE equations, central-difference matrices $D, D'$ and explicit
  parity-checkerboard inverse $(D')^{-1}$ for even and odd $m$, FT-Euler midpoint recurrence and
  granular equivalence, $O(h^2)$ central-difference truncation bound, RMS error functional, and
  Example 5.1 analytical properties (coupled and decoupled in RDM).
