# Nonstandard Null Lagrangians and Gauge Functions and Dissipative Forces in Dynamics

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

> **A. L. Segovia, L. C. Vestal, and Z. E. Musielak**  
> *Nonstandard Null Lagrangians and Gauge Functions and Dissipative Forces in Dynamics*  
> Physics Letters A **453** (2022), 128457 (DOI: `10.1016/j.physleta.2022.128457`)  
> `arXiv:2202.02447v2`

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using mathlib calculus, real analysis, and `TauCeti` variational calculus
(`TauCeti.lagrangianAction`, `TauCeti.IsActionStationary`).

## Formalization Notes

Mathematical adjustments and clarifications recorded during the Lean 4 formalization of A. L.
Segovia, L. C. Vestal, and Z. E. Musielak, *Nonstandard Null Lagrangians and Gauge Functions and
Dissipative Forces in Dynamics*, *Physics Letters A* **453** (2022), 128457 (`arXiv:2202.02447v2`).
Each entry below cites the section and equation in the source paper, describes the adjustment and
its amended form, and identifies a verified Lean counterexample satisfying all standing hypotheses
of the paper.

### 1. Generalized Null Lagrangian Formula (Section 3, Eq. (6))

* **Source location**: Section 3, Eq. (6) (and the prose immediately following Eq. (5)).
* **Note**: In the first fraction of $L_{gn}(\dot{x}, x, t)$, the term $\dot{h}_4(t)$ is
  written outside the factor $h_1(t)$:
  $$\frac{h_1(t)[h_2(t)\dot{x} + \dot{h}_2(t)x] + \dot{h}_4(t)}{h_2(t)[h_2(t)x + h_4]}\ .$$
  In addition, the prose following Eq. (5) lists $h_1(t)$, $h_2(t)$, and $h_3(t)$ instead of
  $h_1(t)$, $h_2(t)$, and $h_4(t)$.
* **Formalized statement**: Differentiating $\Phi_{gn}(t, q) = \frac{h_1(t)}{h_2(t)}
  \ln\lvert h_2(t) q + h_4(t) \rvert$ along a trajectory places $\dot{h}_4(t)$ inside the factor
  $h_1(t)$, yielding numerator $h_1(t)[h_2(t)\dot{x} + \dot{h}_2(t)x + \dot{h}_4(t)]$. The repaired
  definition `generalizedNullLagrangian` satisfies `totalTimeDeriv_generalizedGauge`,
  `eulerLagrange_generalizedNullLagrangian`, and `isActionStationary_generalizedNullLagrangian`
  (`GaugeAndNullLagrangians.lean`).
* **Lean counterexample**: `writtenGeneralizedNullLagrangian_erratum`
  (`GaugeAndNullLagrangians.lean`) exhibits smooth $h_1(t) = 2$, $h_2(t) = 1$, $h_4(t) = t$,
  $x(t) = 1$ (with $h_2 \neq 0$ everywhere and $h_2(1)x(1) + h_4(1) = 2 \neq 0$) where
  `writtenGeneralizedNullLagrangian` differs from `totalTimeDeriv (generalizedGauge h₁ h₂ h₄)` at
  $t = 1$ and fails the Euler–Lagrange equation at $t = 1$.

### 2. Generalized Energy Function Formula (Section 3, Eq. (8))

* **Source location**: Section 3, Eq. (8).
* **Note**: The printed formula for $E_{gn}(\dot{x}, x, t) = -\partial \Phi_{gn}/\partial t$
  includes $h_2(t)\dot{x}$ in the second numerator:
  $$-\left[\frac{\dot{h}_1(t)}{h_1(t)} - \frac{\dot{h}_2(t)}{h_2(t)}\right]\Phi_{gn}(x, t) -
  \left[\frac{h_1(t)}{h_2(t)}\right]\frac{h_2(t)\dot{x} + \dot{h}_2(t)x + \dot{h}_4(t)}
  {h_2(t)x + h_4(t)}\ ,$$
  and writes logarithmic derivatives with $h_1(t)$ in the denominator without assuming $h_1(t) \neq 0$.
* **Formalized statement**: In $-\partial_t \Phi_{gn}(t, q)$, position $q$ is held fixed while
  differentiating in $t$, so no $h_2(t)\dot{x}$ term occurs. Writing the logarithmic coefficient over
  $h_2(t)$ as $\dot{h}_1(t)/h_2(t) - h_1(t)\dot{h}_2(t)/h_2(t)^2$ also avoids dividing by $h_1(t)$.
  Wherever $h_1(t), h_2(t), h_2(t)q + h_4(t) \neq 0$, the printed expression instead evaluates to
  $-L_{gn}$ (`writtenGeneralizedGaugeEnergy_eq_neg_null`), while the amended definition
  `generalizedGaugeEnergy` equals the Jacobi energy function of `generalizedNullLagrangian` and
  $-\partial_t \Phi_{gn}$ (`energyFunction_generalizedNullLagrangian`,
  `energyFunction_generalizedNull_eq_neg_gaugeTimeDeriv`).
* **Lean counterexample**: `writtenGeneralizedGaugeEnergy_erratum` (`GaugeAndNullLagrangians.lean`)
  exhibits smooth $h_1(t) = 1$, $h_2(t) = 1$, $h_4(t) = 0$, $x(t) = t$ at $t = 1$ (with all
  denominators nonzero), where `writtenGeneralizedGaugeEnergy` equals $-1$ while
  `energyFunction (generalizedNullLagrangian h₁ h₂ h₄)` equals $0$.

### 3. Exponent of $\dot{x}$ in Eq. (13) and $F_2$ (Section 4)

* **Source location**: Section 4, Eq. (13), and the subsequent prose defining $F_2(\dot{x}, x, t)$
  following Eq. (14).
* **Note**: From $L_{ns}^{(2)}(\dot{x}) = (C_3 \dot{x})^{-1}$, Eq. (13) prints
  $\frac{2\ddot{x}}{C_3 \dot{x}^2} = F(\dot{x}, x, t)$, and the following prose gives
  $F_2(\dot{x}, x, t) = F(\dot{x}, x, t) C_3 \dot{x}^2 / 2$.
* **Formalized statement**: Since $\partial_v(1/(C_3 v)) = -1/(C_3 v^2)$, differentiating with
  respect to $t$ yields $+2\ddot{x}/(C_3 \dot{x}^3)$. The exact Euler–Lagrange equation of
  `modifiedSecondLagrangian` is $2\ddot{x}/(C_3 \dot{x}^3) = F(t, x)$
  (`eulerLagrange_modifiedSecondLagrangian_eq_zero_iff_eq`), giving acceleration-form force
  $F_2(t, q, v) = \frac{1}{2} F(t, q) C_3 v^3$ (`modifiedSecondForce`,
  `eulerLagrange_modifiedSecondLagrangian_eq_zero_iff_force`).
* **Lean counterexample**: `writtenSecondEL_erratum` (`DissipativeForces.lean`) exhibits the exact
  smooth stationary-action solution $x(t) = e^t$ on $[1, 2]$ with $C_3 = 2$, $h_1(t) = e^{-t}$,
  $h_2(t) = 1$, $h_4(t) = 0$ (satisfying `eulerLagrange = 0` and `TauCeti.IsActionStationary ∞`),
  at $t = 1$ where `writtenSecondELLHS` evaluates to $e^{-1} \neq e^{-2} = F(1, x(1))$ and
  `writtenModifiedSecondForce` evaluates to $1 \neq e = \ddot{x}(1)$.

### 4. Missing Factor $1/2$ in Printed Formula for $F_1$ (Section 4)

* **Source location**: Section 4, definition of $F_1(\dot{x}, x, t)$ following Eq. (14).
* **Note**: Rewriting Eq. (12), $\frac{2\ddot{x}}{C_1 [f(t)\dot{x} - a_o x + C_2]^3}
  = F(\dot{x}, x, t)$, as $\ddot{x} = F_1(\dot{x}, x, t)$, the printed prose writes
  $F_1(\dot{x}, x, t) = F(\dot{x}, x, t) C_1 [f(t)\dot{x} - a_o x + C_2]^3$, omitting the factor
  $1/2$ from solving $2\ddot{x}/(\cdots) = F$.
* **Formalized statement**: The amended definition `modifiedFirstForce` includes the factor
  $1/2$, making `eulerLagrange (modifiedFirstLagrangian ...) x t = 0` equivalent to
  $\ddot{x}(t) = F_1(t, x(t), \dot{x}(t))$ (`eulerLagrange_modifiedFirstLagrangian_eq_zero_iff_force`).
* **Lean counterexample**: `writtenModifiedFirstForce_erratum` (`DissipativeForces.lean`) exhibits
  the smooth stationary-action solution $x(t) = t^2 + 1$ on $[1, 2]$ with $C_1 = 2$, $C_2 = 1$,
  $a_0 = 1$, $v_0 = 0$, $h_1(t) = \frac{2}{3} t^{-3} + \frac{2}{5} t^{-5}$, $h_2(t) = 1$,
  $h_4(t) = 0$ (all denominators and parameters nonzero on $[1, 2]$, `eulerLagrange = 0`, and
  `TauCeti.IsActionStationary ∞`), where `writtenModifiedFirstForce` evaluates to $4 \neq 2 =
  \ddot{x}(1)$ at $t = 1$.

### 5. Forcing Formula (Eq. (15)) and Zero-Forcing / Constant Cases (Section 5)

* **Source location**: Section 5, Eq. (15) and the following paragraph.
* **Note**: Eq. (15) prints a velocity-dependent forcing expression containing
  $h_1(t)h_2(t)\dot{x}/[h_2(t)x + h_4(t)]^2$ (inherited from Eq. (8)) and reverses the sign
  of the $h_4$-Wronskian bracket ($-$ instead of $+$ before $h_1(t)h_4(t)(\dot{h}_4/h_4 -
  \dot{h}_1/h_1)$). Following Eq. (15), the prose asserts that $F = 0$ requires $h_1 = 0$
  or $h_1 = h_2 = 0$, and that constant $h_1 = c_1, h_2 = c_2, h_4 = 0$ (resp. $h_4 = c_4$) produce
  $-c_1\dot{x}/x$ (resp. $-c_1 c_2 \dot{x}/(c_2 x + c_4)$).
* **Formalized statement**: By Eq. (14), $F = -\partial_q(\partial_t \Phi_{gn}) =
  -\partial_t(\partial_q \Phi_{gn})$ is independent of $\dot{x}$ (`generalizedForcing_eq`):
  $$F(t, q) = \frac{(h_1 \dot{h}_2 - \dot{h}_1 h_2)(t)\, q + (h_1 \dot{h}_4 - \dot{h}_1 h_4)(t)}
  {(h_2(t) q + h_4(t))^2}\ .$$
  Hence $F$ vanishes for all nonzero constant $h_1, h_2, h_4$ (`generalizedForcing_const`), and
  vanishes at two distinct positions iff both Wronskians vanish
  (`generalizedForcing_forall_eq_zero_iff`). The physical conclusion of Section 5—that $F_1$ and
  $F_2$ are velocity-dependent dissipative forces—nevertheless holds through the nonstandard
  kinetic factors (`modifiedFirstForce_injective_vel`, `modifiedSecondForce_injective_vel`).
* **Lean counterexample**: `writtenGeneralizedForcing_erratum` (`DissipativeForces.lean`) gives (i)
  constant nonzero functions $h_1 = h_2 = h_4 = 1$ at $t = q = v = 1$, where
  `generalizedForcing = 0` while `writtenGeneralizedForcing ≠ 0`, and (ii) $h_1 = h_2 = 1$,
  $h_4(t) = t + 1$ at $v = 0$, where `writtenGeneralizedForcing ≠ generalizedForcing` due to the
  reversed sign on the $h_4$-Wronskian term.

### 6. Galilean Shift Constant in Eq. (17) and Condition (iii) (Section 6)

* **Source location**: Section 6, Eq. (17) and condition (iii) in the following paragraph.
* **Note**: Under the Galilean boost $x' = x - V_0 t$, $t' = t$, Eq. (17) writes
  the linear factor of $L'_{ns}$ as $f'(t')\dot{x}'(t) - a'_o x'(t') + C'_2 + v'_o V_0$, while
  condition (iii) is stated as $C'_2 + v_o V_0 = C_2$. (Eq. (17) also prints
  $\dot{x}'(t)$ instead of $\dot{x}'(t')$, though $t' = t$.)
* **Formalized statement**: Substituting $x = x' + V_0 t$ and $\dot{x} = \dot{x}' + V_0$ into
  Eq. (16) gives $f(t)\dot{x} - a_0 x + C_2 = f(t)\dot{x}' - a_0 x' + (C_2 + v_0 V_0)$.
  Accordingly, exact form invariance
  `firstNSL C₁' C₂' a₀' v₀' t (q', v') = firstNSL C₁ C₂ a₀ v₀ t (q, v)` (with $C'_1 = C_1$,
  $a'_0 = a_0$, $v'_0 = v_0$) requires **$C'_2 = C_2 + v_0 V_0$** (`firstNSL_galileanBoost_eq`,
  `firstNSL_galileanBoost_sameForm_iff`), agreeing with the subsequent paragraph ("adding another
  constant $v_o V_0$ to it as compared to $C_2$"). Imposing $C'_2 + v_0 V_0 = C_2$ in Eq. (17)
  instead collapses `writtenTransformedFirstNSL` to the unshifted `firstNSL` evaluated at $(q', v')$
  (`writtenTransformedFirstNSL_eq_firstNSL`).
* **Lean counterexample**: `writtenTransformedFirstNSL_erratum` (`GalileanInvariance.lean`) gives
  $C_1 = C_2 = a_0 = v_0 = V_0 = C'_1 = a'_0 = v'_0 = 1$, $C'_2 = 0$, $t = 1$, $q = 0$, $v = 1$,
  satisfying $C'_2 + v_0 V_0 = C_2$ with positive denominators $12$ and $8$, where
  `writtenTransformedFirstNSL` evaluates to $1/8 \neq 1/12 =$ `firstNSL`.

### Routine Domain and Normalization Conditions

The paper leaves several standard regularity, nonvanishing, and normalization conditions tacit:
1. **Nonvanishing domains**: denominators and logarithm arguments ($C_1, C_3, f(t), f(t)v - a_0 q +
   C_2, v, a_2, a_2 q + a_4, h_2(t), h_2(t)q + h_4(t)$) are required to be nonzero wherever divided
   or differentiated; Section 5's mention of $h_2(t) = 0$ falls outside the domain
   $h_2 \neq 0$ of $\Phi_{gn}$ (Section 3, following Eq. (5)).
2. **Smoothness and mixed partials**: Sections 2–5 require `ContDiffAt ℝ 2` (and `ContDiffAt ℝ 3`
   on $h_1, h_2, h_4$ when applying `TauCeti.isActionStationary_iff_eulerLagrange` to the modified
   Lagrangians) to ensure symmetry of mixed second partial derivatives and continuity of second
   variations.
3. **Scaling symmetry of `firstNSL` across boosts**: pointwise equality of
   `firstNSL C₁' C₂' a₀' v₀'` at $(q', v')$ with `firstNSL C₁ C₂ a₀ v₀` at $(q, v)$ determines
   $(a'_0, v'_0, C'_1, C'_2)$ up to the one-parameter rescaling $(r a_0, r v_0, C_1 / r^3,
   r(C_2 + v_0 V_0))$ for $r \neq 0$ (`firstNSL_galileanBoost_scaling_eq`,
   `firstNSL_galileanBoost_params_iff`, `firstNSL_galileanBoost_params_nonunique`). Fixing
   $C'_1 = C_1$ or $a'_0 = a_0$ forces $r = 1$ (`firstNSL_galileanBoost_params_of_C₁_eq_iff`,
   `firstNSL_galileanBoost_params_of_a₀_eq_iff`).

## Source & Attribution

- **Title**: *Nonstandard Null Lagrangians and Gauge Functions and Dissipative Forces in Dynamics*
- **Author(s)**: A. L. Segovia, L. C. Vestal, Z. E. Musielak
- **Copyright**: Copyright © 2022 A. L. Segovia, L. C. Vestal, Z. E. Musielak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.02447 (`arXiv:2202.02447v2`); DOI: https://doi.org/10.1016/j.physleta.2022.128457; Physics Letters A, 453, 128457 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Source Version

- **Source version**: `arXiv:2202.02447v2` (updated `2022-10-07`), published as *Physics Letters A* **453** (2022), 128457.
- **Scope**: formalizes all definitions, equations, and variational/Galilean arguments in
  Sections 1–6. Brief concluding outlook remarks in Section 6 mentioning future extensions
  to stochastic processes and classical/quantum field theory are outside the scope of the paper's
  proved results and are not formalized.
- **Repaired source statements**: six printed formula/prose discrepancies in Sections 3–6 are
  proved in amended form alongside Lean counterexamples to the verbatim printed formulas; see
  `## Formalization Notes`.

## Module Overview

Exported via the umbrella module `Papers.arxiv_2202_02447`, in namespace `Papers.arxiv_2202_02447`:

| Module | Sections | Key Contents |
|:--- |:--- |:--- |
| [`VariationalFoundations.lean`](Papers/arxiv_2202_02447/VariationalFoundations.lean) | Sec. 1–4 (Eq. (7)) | Partial derivatives (`momentumDeriv`, `posDeriv`, `timeDeriv`), Jacobi `energyFunction`, `eulerLagrange`, bridge to `TauCeti.IsActionStationary`, energy balance, Schwarz-symmetry null-Lagrangian theorem for `totalTimeDeriv`, and potential subtraction |
| [`InertiaLagrangians.lean`](Papers/arxiv_2202_02447/InertiaLagrangians.lean) | Sec. 2, 4 (Eqs. (1)–(2), (10)–(11)) | Standard Lagrangian `standardInertiaLagrangian`, general nonstandard Lagrangian `generalNSL` and energy `generalNSLEnergy`, first and second inertia families `firstNSL` and `secondNSL`, Euler–Lagrange equivalence to $\ddot{x} = 0$, energy-balance equivalence, and distinct-energy stationary witness |
| [`GaugeAndNullLagrangians.lean`](Papers/arxiv_2202_02447/GaugeAndNullLagrangians.lean) | Sec. 3 (Eqs. (3)–(8)) | Autonomous `autonomousNullLagrangian` / `autonomousGauge`, time-dependent `generalizedGauge`, repaired `generalizedNullLagrangian` and `generalizedGaugeEnergy`, action stationarity, and counterexamples for Eqs. (6) and (8) |
| [`DissipativeForces.lean`](Papers/arxiv_2202_02447/DissipativeForces.lean) | Sec. 4–5 (Eqs. (9)–(15)) | Modified Lagrangians `modifiedFirstLagrangian` and `modifiedSecondLagrangian`, `generalizedForcing` identities and zero-forcing Wronskian criteria, non-nullness of `generalizedGaugeEnergy`, repaired `modifiedFirstForce` and `modifiedSecondForce`, velocity injectivity, stationary-action trajectory witnesses, and counterexamples for Eq. (13), $F_1$, $F_2$, and Eq. (15) |
| [`GalileanInvariance.lean`](Papers/arxiv_2202_02447/GalileanInvariance.lean) | Sec. 6 (Eqs. (16)–(17)) | Boosts (`galileanBoostPos`, `galileanBoostVel`, `galileanBoostTrajectory`), invariance of $\ddot{x} = 0$, gauge shift `galileanStandardGauge`, invariance and scaling classification of `firstNSL`, non-invariance of `secondNSL` and dissipative forces $F_1, F_2$, counterexample for Eq. (17), and integrated non-vacuity witness |

## Verification

- All modules opt into the Lean `module` system and depend exclusively on `propext`,
  `Classical.choice`, and `Quot.sound`.
- Concrete non-vacuity witnesses accompany each main construction, including exact analytical
  stationary-action solutions $x(t) = t^2 + 1$ on $[1, 2]$ for `modifiedFirstLagrangian` and
  $x(t) = e^t$ on $[1, 2]$ for `modifiedSecondLagrangian`, non-nullness of
  `generalizedGaugeEnergy` along $x(t) = e^t$, and integrated Galilean invariance/breaking
  witnesses.
