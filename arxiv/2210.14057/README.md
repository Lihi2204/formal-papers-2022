# Time-Varying Capacitors as Lossless Two-Port Devices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dimitri Jeltsema, *Time-Varying Capacitors as Lossless Two-Port Devices* (`arXiv:2210.14057v1`).

## Formalization Notes

Source: Dimitri Jeltsema, *Time-Varying Capacitors as Lossless Two-Port Devices*, `arXiv:2210.14057v1` (`Jeltsema_TV_caps_V10.tex`).

### 1. Normalization Factor in Section 4.3 Cycle Energy Estimate

- **Compiled Location**: Section 4.3 (*An apparent 'energy harvesting' device*), unnumbered display equation following Eq. (20) (`Jeltsema_TV_caps_V10.tex`, lines 203–206).
- **Statement in Preprint**: For the rotating-plate capacitor $C(t) = 2 + \sin(\omega t)$ (Eq. (19)) with $\omega = 1/2$, period $T = 4\pi$, initial charge $Q(0) = 0$, and the zero-mean multi-harmonic current profile $I(t)$ of Eq. (20), the unnumbered display equation following Eq. (20) reports the unnormalized one-cycle supplied electrical energy as
  $$\oint_0^T V(t)I(t)\,dt \approx -0.7\text{ [joules]}.$$
- **Mathematical Clarification**: Evaluating the exact integral over $[0, 4\pi]$ yields
  $$\int_0^{4\pi} V(t)I(t)\,dt = \left(\frac{53515}{6} - \frac{46360}{3\sqrt{3}}\right)\pi \approx -8.8577\text{ [J]} < -8\text{ [J]},$$
  whereas the reported value $-0.7049\text{ [W]} \approx -0.7$ is the **cycle-averaged supplied power** $\frac{1}{T}\int_0^T V(t)I(t)\,dt$ (dividing the cycle energy by $T = 4\pi$). Because both the cycle energy and the cycle-averaged power are strictly negative, the paper's physical and mathematical conclusion regarding net electrical energy extraction over a cycle remains valid.
- **Formal Verification (`Papers/arxiv_2210_14057/CyclicEnergyHarvesting.lean`)**:
  - `Papers.arxiv_2210_14057.integral_suppliedEnergy_harvestingCurrent_exact` proves the exact closed form $\int_0^{4\pi} V(t)I(t)\,dt = \bigl(\frac{53515}{6} - \frac{46360}{3\sqrt{3}}\bigr)\pi$.
  - `Papers.arxiv_2210_14057.integral_suppliedEnergy_harvestingCurrent_lt_neg_eight` proves $\int_0^{4\pi} V(t)I(t)\,dt < -8$.
  - `Papers.arxiv_2210_14057.cycleAveragePower_harvestingCurrent_bounds` proves $\frac{1}{4\pi}\int_0^{4\pi} V(t)I(t)\,dt \in (-3/4, -7/10)$, confirming that $\approx -0.7049$ is the cycle-averaged power.

### 2. Capacitance-Rate Normalization in Section 6 Eq. (27)

- **Compiled Location**: Section 6 (*A two capacitor--like 'paradox'*), Eq. (27) (`Jeltsema_TV_caps_V10.tex`).
- **Statement in Preprint**: For a capacitor with conserved charge $Q$ whose capacitance ramps linearly from $C_0$ at $t_1 = 0$ to $2C_0$ at $t_2 = T$, Eq. (27) writes the external rate input as $U(t) = 1/T$ on $[0, T)$ (and $0$ otherwise), followed by Eqs. (28)–(31) giving $S(C(t_1)) = \frac{1}{2C_0}Q^2$, $S(C(t_2)) = \frac{1}{4C_0}Q^2$, and $\int_{t_1}^{t_2} F(t)U(t)\,dt = -\frac{1}{4C_0}Q^2$.
- **Mathematical Clarification**: Integrating $\dot{C}(t) = U(t)$ with $U(t) = 1/T$ on $[0, T)$ increases the capacitance from $C_0$ to $C_0 + 1$ (matching $2C_0$ when $C_0 = 1$), yielding mechanical work $\int_0^T F(t)U(t)\,dt = \frac{Q^2}{2(C_0 + 1)} - \frac{Q^2}{2C_0}$. For an arbitrary initial capacitance $C_0 > 0$ to double linearly from $C_0$ to $2C_0$ over $[0, T)$, the capacitance-rate input scales by $C_0$ as $U(t) = C_0 / T$ on $[0, T)$ (with distributional limit $C_0\,\delta(t)$ as $T \to 0^+$), yielding $\int_0^T F(t)U(t)\,dt = -\frac{Q^2}{4C_0}$ for all $C_0 > 0$.
- **Formal Verification (`Papers/arxiv_2210_14057/TwoPortCompleteness.lean`)**:
  - `Papers.arxiv_2210_14057.twoCapacitorParadox_mechanical_work` and `Papers.arxiv_2210_14057.tendsto_twoCapacitorParadox_mechanical_work` prove the general $C_0 \to 2C_0$ transition with rate $U(t) = C_0/T$ and its $T \to 0^+$ limit $-\frac{Q^2}{4C_0}$.
  - `Papers.arxiv_2210_14057.integral_twoPortCapForce_unitStep` proves the literal unit-step $U(t) = 1/T$ ($C_0 \to C_0 + 1$) integral.
  - `Papers.arxiv_2210_14057.integral_twoPortCapForce_unitStep_eq_paradox_iff` proves that the literal $U(t) = 1/T$ mechanical work equals $-\frac{Q^2}{4C_0}$ if and only if $C_0 = 1$.

## Source & Attribution

- **Title**: *Time-Varying Capacitors as Lossless Two-Port Devices*
- **Author(s)**: Dimitri Jeltsema
- **Copyright**: Copyright © 2022 Dimitri Jeltsema (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.14057 (`arXiv:2210.14057v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, equation, example, energy balance, passivity/losslessness analysis, and proof in Sections 1 through 7 and the Appendix of `arXiv:2210.14057v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Section 2 is a narrative section outline with no separate mathematical statements, and Figures 1–5 are illustrative circuit/waveform sketches whose mathematical content is captured directly by the corresponding equations and theorems. Two minor normalization clarifications—the Section 4.3 cycle-averaged power vs. one-cycle energy following Eq. (20), and the Section 6 Eq. (27) capacitance-rate scaling $U(t) = 1/T$ vs. $C_0/T$ for $C_0 \to 2C_0$—are formalized in both versions and documented in `## Formalization Notes`.

## Module Map

### `PaperLib` Dissipative Dynamical Systems Library (`namespace Dynamics`)

- `PaperLib/Dynamics/DissipativeSystem/Basic.lean`: Behavioral dissipativity, losslessness, cyclo-dissipativity, cyclo-losslessness, storage functions, and differential dissipation criteria (Appendix).
- `PaperLib/Dynamics/DissipativeSystem/AvailableStorage.lean`: Stationary behavioral systems, available storage $S_a(x_0)$, and Willems' characterization of dissipativity via finiteness of available storage (Appendix).
- `PaperLib/Dynamics/DissipativeSystem/Passivity.lean`: Power-conjugate inner-product passivity on Euclidean spaces, grounded non-negative energy supply, parallel interconnection, gyrators, and negative conductances (Appendix).

### Paper Formalization (`namespace Papers.arxiv_2210_14057`)

- `Papers/arxiv_2210_14057.lean`: Top-level module exporting all four paper submodules.
- `Papers/arxiv_2210_14057/OnePortODE.lean`: Sections 1 and 3 — constitutive charge $Q(t) = C(t)V(t)$, causal convolution $C * \dot{V}$, current-voltage ODE $I = C\dot{V} + \dot{C}V$, integrating-factor general solution, linear-ramp capacitance specialization, charge accumulation and step-voltage causality obstruction, and gauge invariance.
- `Papers/arxiv_2210_14057/OnePortPassivity.lean`: Sections 4.1 and 4.2 — stored electrostatic energy $S(V, t) = \frac{1}{2}C(t)V^2$, power balance $\frac{d}{dt}S = VI - \frac{1}{2}\dot{C}V^2$, passivity criterion $\dot{C}(t) \ge 0$, behavioral one-port losslessness for constant $C_0 > 0$, cyclic energy integral identity, existence of periodic energy extraction for any non-constant periodic $C(t) > 0$, and breakdown of one-port cyclo-passivity.
- `Papers/arxiv_2210_14057/CyclicEnergyHarvesting.lean`: Section 4.3 — rotating-plate sinusoidal capacitor $C(t) = 2 + \sin(\omega t)$ ($\omega = 1/2$, $T = 4\pi$), zero cyclic energy for $I(t) = \cos(2\omega t)$, zero-mean $4\pi$-periodicity and exact closed-form cycle energy $\bigl(\frac{53515}{6} - \frac{46360}{3\sqrt{3}}\bigr)\pi < -8$ [J] and cycle-averaged power $\in (-3/4, -7/10)$ [W] for the multi-harmonic current profile of Eq. (20), and linear multi-cycle energy scaling.
- `Papers/arxiv_2210_14057/TwoPortCompleteness.lean`: Sections 5, 6, and 7 — two-port capacitor state function $S(Q, C) = \frac{1}{2C}Q^2$ with conjugated outputs $(V, F)$, lossless passivity of the two-port capacitor behavior, electromechanical transducer energy balance, step-ramp mechanical work, Dirac-impulse limit, the two-capacitor paradox limit, and dual two-port lossless passivity for time-varying inductors $S(\Phi, L) = \frac{1}{2L}\Phi^2$.

## Theorem Correspondence

| Paper Reference | Description | Lean Declaration (`Papers.arxiv_2210_14057.*`) |
|:--- |:--- |:--- |
| Sec. 1, Eqs. (1)–(6) | Charge $Q(t) = C(t)V(t)$ vs. causal convolution $C * \dot{V}$ and ramp initial current | `capCharge`, `causalVoltageDerivConv`, `causalVoltageDerivConv_const_cap_ne_capCharge`, `capCurrent_linearRampCap_zero` |
| Sec. 3, Eq. (7) | Current-voltage ODE $\dot{V} + \frac{\dot{C}}{C}V = f$ and integrating-factor complete solution | `capCurrent`, `capCurrent_eq_iff_voltage_ode`, `integratingFactorVoltage`, `voltage_ode_ivp_iff_integratingFactorVoltage`, `voltage_ode_iff_integratingFactorVoltage` |
| Sec. 3.1, Eqs. (8)–(9) | Linear ramp $C(t) = C_0 + \phi t$ particular and complete voltage solution | `linearRampCap`, `rampCompleteVoltage_solves_voltage_ode_iff`, `capCurrent_rampCompleteVoltage_zero` |
| Sec. 3.2, Eq. (10) | Charge accumulation $Q(t) = Q(0) + \int_0^t I(\tau)\,d\tau$ and step-voltage obstruction | `voltage_ode_iff_charge_integral_div_cap`, `charge_eq_initial_add_integral`, `not_exists_locallyIntegrable_current_of_stepVoltage` |
| Sec. 3.3, Eq. (11) | Gauge symmetry $V \mapsto V + \Psi$ | `gauge_invariant_capCharge_iff_const` |
| Sec. 4 & Sec. 4.1, Eqs. (12)–(17) | One-port energy $S = \frac{1}{2}CV^2$, dissipation $\frac{1}{2}\dot{C}V^2$, and constant-$C$ lossless behavior | `onePortCapEnergy`, `hasDerivAt_onePortCapEnergy_eq_power_sub_dissipation`, `deriv_onePortCapEnergy_le_power_iff`, `constCap_onePort_lossless`, `isLosslessPassiveBehavior_onePortCapBehavior_const` |
| Sec. 4.2, Eq. (18) | Cyclic energy integral, periodic extraction, and failure of one-port cyclo-passivity | `cyclic_supplied_energy_eq_integral_half_derivCap`, `exists_cyclic_energy_extraction_of_nonconst_periodic`, `not_isCycloPassiveBehavior_onePortCapBehavior_of_nonconst_periodic` |
| Sec. 4.3, Eq. (19) | Sinusoidal capacitor $C(t) = 2 + \sin(\omega t)$ and zero-energy test | `sinusoidalCap`, `integral_suppliedEnergy_sinusoidalTestCurrent` |
| Sec. 4.3, Eq. (20) & unnumbered display | Multi-harmonic apparent energy harvesting and multi-cycle gain | `harvestingCurrent`, `harvestingCurrent_periodic`, `integral_harvestingCurrent_zero`, `integral_suppliedEnergy_harvestingCurrent_exact`, `integral_suppliedEnergy_harvestingCurrent_lt_neg_eight`, `cycleAveragePower_harvestingCurrent_bounds`, `multiCycle_suppliedEnergy_harvestingCurrent` |
| Sec. 5.1, Eqs. (21)–(24) | Two-port capacitor state function $S(Q,C) = \frac{Q^2}{2C}$ and lossless passivity | `twoPortCapEnergy`, `hasDerivAt_twoPortCapEnergy`, `isLosslessPassiveBehavior_twoPortCapBehavior` |
| Sec. 5.2, Eq. (25) | Electromechanical coupling $S(Q, \Theta) = \frac{Q^2}{2C(\Theta)}$ | `electromechEnergy`, `hasDerivAt_electromechEnergy`, `hasDerivAt_electromechEnergy_zero_torque` |
| Sec. 6, Eqs. (26)–(32) | Step-ramp mechanical work, Dirac-delta limit, unit-step comparison, and two-capacitor paradox limit | `integral_twoPortCapForce_stepRamp`, `twoCapacitorParadox_mechanical_work`, `tendsto_twoCapacitorParadox_mechanical_work`, `integral_twoPortCapForce_unitStep`, `integral_twoPortCapForce_unitStep_eq_paradox_iff`, `tendsto_integral_unitStepInput_mul` |
| Sec. 7, Eq. (33) | Time-varying inductor $S(\Phi, L) = \frac{\Phi^2}{2L}$ two-port energy balance and lossless passivity | `twoPortInductorEnergy`, `hasDerivAt_twoPortInductorEnergy`, `isLosslessPassiveBehavior_twoPortInductorBehavior` |
| Appendix, Eqs. (34)–(37) | Behavioral dissipativity, losslessness, and available storage | `Dynamics.IsDissipativeBehavior`, `Dynamics.IsLosslessBehavior`, `Dynamics.availableStorage`, `Dynamics.isDissipativeBehavior_iff_availableStorage_ne_top` |
