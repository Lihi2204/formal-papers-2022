# Neuron Growth Output-Feedback Control by PDE Backstepping

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cenk Demir, Shumon Koga, and Miroslav Krstic, *"Neuron Growth Output-Feedback Control by PDE Backstepping"*, `arXiv:2203.16733v1` (`BIB_CDC21.tex`).

All definitions, backstepping kernel constructions, Volterra resolvents, Lyapunov functionals, stability theorems, and source-discrepancy counterexamples in `Papers.arxiv_2203_16733` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero new `megatheorem`s. Where `BIB_CDC21.tex` contains minor typographical or sign discrepancies, the formalization proves the repaired statements and all downstream stability results alongside concrete counterexamples in [`Errata.lean`](Papers/arxiv_2203_16733/Errata.lean), documented below under `## Formalization Notes`.

## Source & Attribution

- **Title**: *Neuron Growth Output-Feedback Control by PDE Backstepping*
- **Author(s)**: Cenk Demir, Shumon Koga, Miroslav Krstic
- **Copyright**: Copyright © 2022 Cenk Demir, Shumon Koga, Miroslav Krstic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.16733 (`arXiv:2203.16733`, version `arXiv:2203.16733v1`, submitted 2022-03-30); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Theoretical scope**: Every compiled mathematical model, assumption, kernel PDE/ODE construction, backstepping transformation, Lyapunov inequality (Lemma 1, Lemma 2), and exponential stability theorem (Theorem 1, Theorem 2) from Sections 2–4 and Table 1 (`Section 5`) is formalized in `Papers.arxiv_2203_16733`. Both Theorem 1 (`observer_exponential_stability`) and Theorem 2 (`closedLoop_exponential_stability`) have explicit joint non-vacuity witnesses on the Table 1 parameters `biologicalParams` (`exists_observer_stability_witness`, `exists_closedLoop_stability_witness`), each exhibiting a genuinely non-zero trajectory (`0 < observerErrorMeasure ... 0` and `0 < closedLoopMeasure ... 0`).
- **Repaired source equations and explicit theorem hypotheses**: Theorem 1 and Theorem 2 use the sign- and coefficient-repaired equations documented under `## Formalization Notes` (specifically: `p₁ = -D P` in the observer PDE injection, `+a P_y` in eq. (23), `a / D ≤ γ₁` for the observer Robin boundary parameter, `-(1/D) B Hᵀ` in the bottom-right block of `N₁` in eq. (81), `0 < \underline{M}` and `0 < \underline{N}` for the lower norm-equivalence constants, and exact moving-boundary / observer-injection reaction terms in the target PDEs). In Theorem 1 (`observer_exponential_stability`), the growth-speed upper bound `hv_bar : v_bar ≤ min (p.D / (8 * l_bar)) ((p.g + lam) / (2 * gamma₁))` from Lemma 1 (eq. (66), `BIB_CDC21.tex:469`) and continuity `ContinuousOn l' (Set.Ici 0)` (supporting Riemann/interval integrability in moving-domain energy differentiation) are passed explicitly (see item 10 of `## Formalization Notes` and `lemma1_hv_bar_bound_gap` in [`Errata.lean`](Papers/arxiv_2203_16733/Errata.lean)). In Theorem 2 (`closedLoop_exponential_stability`), eq. (8) (`∀ t ≥ 0, l t = p.l_s + X t 1`) and `0 ≤ l 0` are assumed directly and a dynamic Bernoulli barrier bootstrap (`bernoulli_closedLoop_bootstrap`) proves global positivity `0 < l t`, the upper length bound `l t ≤ (3 / 2) * p.l_s`, and the growth-speed bound along the closed-loop trajectory without assuming `HasBoundedAxonLength` or `HasBoundedGrowthSpeed` a priori.
- **Non-theorem content**: Section 5's numerical simulation plots (Figures 3–4, `oblt` and `obsc`) and Section 6's qualitative conclusions are empirical/expository remarks outside the formal theorem scope, while Table 1 (`biologicalParams`) and the Section 5 ODE gains (`k₁ = -0.1`, `k₂ = 10¹³`, `l₁ = 1`, `l₂ = 0.1`) are formalized and analyzed in `Model.lean`, `ClosedLoopWitness.lean`, and `Errata.lean`.

## Formalization Notes

The following typographical, sign, and hypothesis discrepancies in `BIB_CDC21.tex` (`arXiv:2203.16733v1`) were identified during formalization. Items 1–10 and the Lemma 1 growth-speed bound gap have formal standard-Lean-axioms counterexamples in [`Errata.lean`](Papers/arxiv_2203_16733/Errata.lean), while item 11 catalogs minor proof-body typography repaired directly in the corresponding proof modules:

1. **Observer injection gain sign (eq. (19) vs eq. (28), `BIB_CDC21.tex:250, 257, 287–288`, `arXiv:2203.16733v1`)**:
   Subtracting eq. (19) (`+p₁(x, l(t))(u_x(l(t), t) - \hat{u}_x(l(t), t))` with `p₁ = D P`) from eq. (10) yields `-p₁(x, l(t)) \tilde{u}_x(l(t), t)` (`isObserverErrorSol_sub`), whereas eq. (28) writes `+p₁ \tilde{u}_x(l)`. Setting `p₁(x, y) = -D P(x, y)` in the observer PDE aligns subtraction with eq. (28) and cancels the boundary term in `isObserverTargetSol_guarded`. Verified in `Papers.arxiv_2203_16733.observer_subtraction_injection_sign_ne` and `Papers.arxiv_2203_16733.observerGainP1_biological_nonzero`.

2. **Observer inverse kernel PDE sign (eq. (23), `BIB_CDC21.tex:260–261`, `arXiv:2203.16733v1`)**:
   The printed PDE writes `-a P_y(x, y)`, whereas `P(x, y) = e^{(a / (2 D))(x - y)} G(y + x, y - x)` with `P(x, x) = (\lambda / (2 D)) x + \gamma₁` and `P_x(0, y) = 0` satisfies `D P_{yy} - D P_{xx} + a P_x + a P_y = \lambda P` (`observerKernelP_pde`). At `(0, 0)`, the `-a P_y` and `+a P_y` expressions differ by `a \lambda / D ≠ 0` when `\lambda ≠ 0`. Verified in `Papers.arxiv_2203_16733.partialSnd_eq_of_diag_of_bc0`, `Papers.arxiv_2203_16733.observerKernelP_paper_pde_ne`, and `Papers.arxiv_2203_16733.observerKernelP_biological_paper_pde_ne`.

3. **Observer Robin gain lower bound (Theorem 1 and eq. (76), `BIB_CDC21.tex:266, 530`, `arXiv:2203.16733v1`)**:
   Theorem 1 prints `D / a ≤ \gamma₁`. The boundary term `-d₁ (D \gamma₁ - a / 2) \tilde{w}(0, t)^2` in eq. (68) requires `D \gamma₁ > a / 2` (sharpened to `a / D ≤ \gamma₁`, matching `\gamma₂ ≥ a / D` in Theorem 2). On `biologicalParams`, `D / a = 10³ > a / D = 10⁻³`, whereas whenever `D < a`, taking `\gamma₁ = D / a` makes `D \gamma₁ - a / 2 < 0`. Verified in `Papers.arxiv_2203_16733.gamma1_lower_bound_counterexample`.

4. **Observer target PDE moving-boundary reaction (eq. (33), `BIB_CDC21.tex:352–353`, `arXiv:2203.16733v1`)**:
   Differentiating `\tilde{w}(x, t) = \tilde{u}(x, t) - \int_x^{l(t)} Q(x, y) \tilde{u}(y, t)\,dy` gives the moving-boundary reaction coefficient `(D Q_y(x, l(t)) + (a - \dot{l}(t)) Q(x, l(t)))` (`IsObserverTargetSol`, `isObserverTargetSol_guarded`) rather than `\dot{l}(t)(Q(x, l(t)) - P(x, l(t)))`. At `(0, 0)` with `\dot{l}(t) = 0`, the printed term vanishes while the exact coefficient is `\lambda / 2 - D \gamma₁^2 + a \gamma₁ ≠ 0`. Verified in `Papers.arxiv_2203_16733.observerTarget_moving_reaction_at_zero_ne` and `Papers.arxiv_2203_16733.observerTarget_moving_reaction_biological_ne`.

5. **Characteristic Goursat PDE coefficient and diagonal sign (eqs. (45)–(47), `BIB_CDC21.tex:368–371, 393–395`, `arXiv:2203.16733v1`)**:
   Under `(\xi, \eta) = (y + x, y - x)` for `P(x, y) = e^{(a / (2 D))(x - y)} G(y + x, y - x)`, the exact Goursat PDE is `G_{\xi\eta} = \frac{\lambda}{4 D} G` (printed `\frac{\lambda}{8 D} G`) and the `x = 0` (`\xi = \eta`) condition is `G_\xi(\eta, \eta) - G_\eta(\eta, \eta) = -\frac{a}{2 D} G(\eta, \eta)` (printed `+\frac{a}{2 D}`). Verified in `Papers.arxiv_2203_16733.goursatKernel_paper_pde_ne`, `Papers.arxiv_2203_16733.goursatKernel_paper_diag_ne`, and `Papers.arxiv_2203_16733.goursatKernel_biological_paper_counterexample`.

6. **Direct observer kernel `Q` boundary conditions (eqs. (56)–(57), `BIB_CDC21.tex:421–423`, `arXiv:2203.16733v1`)**:
   The Volterra resolvent identity `P(x, y) - Q(x, y) = \int_x^y P(x, \sigma) Q(\sigma, y)\,d\sigma` forces `Q(x, x) = P(x, x) = \frac{\lambda}{2 D} x + \gamma₁` (printed `-\frac{\lambda}{2 D} x + \gamma₁`) and `Q_x(0, y) = \gamma₁ Q(0, y)` (printed `Q_x(0, y) = 0`). Verified in `Papers.arxiv_2203_16733.volterra_resolvent_diag_ne`, `Papers.arxiv_2203_16733.volterra_resolvent_bc0_ne`, and `Papers.arxiv_2203_16733.observerKernelQ_biological_paper_counterexample`.

7. **Companion matrix `N₁` bottom-right block sign (eq. (81), `BIB_CDC21.tex:566`, `arXiv:2203.16733v1`)**:
   Cancelling the boundary terms in `controllerPhiCorrected_ode` requires `-\frac{1}{D} B H^\top` in the bottom-right `2 × 2` block of `N₁` (`controllerMatN1Corrected`, `controllerPhiCorrected`) rather than `+\frac{1}{D} B H^\top`. Verified in `Papers.arxiv_2203_16733.controllerPhi_paper_ode_ne` and `Papers.arxiv_2203_16733.controllerPhi_biological_paper_ode_ne`.

8. **Controller target PDE injection terms and indexing (eq. (85), `BIB_CDC21.tex:464, 590–599`, `arXiv:2203.16733v1`)**:
   Eq. (85) omits `-\phi(x - l(t))^\top (B \tilde{u}_x(l(t), t) + L C \tilde{X}(t))` arising from differentiating `-\phi(x - l(t))^\top \hat{X}(t)` (verified at `(0, 0)` on `biologicalParams` in `Papers.arxiv_2203_16733.controllerTarget_omitted_injection_biological_ne`), and `E(x, \hat{X}(t))` / `F(x, \tilde{X}(t))` print `\hat{X}(t) + l_{\rm s}` and `\tilde{X}(t) + l_{\rm s}` in place of `l(t)`. Both are incorporated in `IsControllerTargetSol` (`Model.lean`) and proved in `isControllerTargetSol_of_isObserverSol` (`ControllerBackstepping.lean`).

9. **Closed-loop norm-equivalence lower constants (`\underline{M}`, `\underline{N}`, eqs. (101)–(104), `BIB_CDC21.tex:656, 665`, `arXiv:2203.16733v1`)**:
   The Theorem 2 proof prints `\underline{M} < 0` and `\underline{N} < 0` before dividing without reversing inequalities; positive lower equivalence constants `0 < \underline{M}` and `0 < \underline{N}` hold and are proved in `closedLoopLyapunov_sandwich` and `closedLoopMeasure_equiv`. Verified in `Papers.arxiv_2203_16733.lower_norm_equiv_neg_reverses_div`, `Papers.arxiv_2203_16733.lower_norm_equiv_neg_decay_false`, and `Papers.arxiv_2203_16733.lower_norm_equiv_pos_decay`.

10. **Section 5 controller gain `k₁ = -0.1` and Theorem 1 Lemma 1 growth-speed bound (`BIB_CDC21.tex:238–273, 469, 568, 686`, `arXiv:2203.16733v1`)**:
    Section 5 chooses `k₁ = -0.1` and `k₂ = 10¹³` for numerical simulation, whereas on `biologicalParams`, `\tilde{a} = -10354475 / 100000000` and `\beta = 5 / 2`, so `\tilde{a} / \beta = -414179 / 10000000 = -0.0414179 > -0.1`, violating Theorem 2's Routh–Hurwitz requirement `k₁ > \tilde{a} / \beta` (`k₁ = 0`, `k₂ = 10¹³` satisfies it, as do `l₁ = 1, l₂ = 0.1` for Theorem 1). Verified in `Papers.arxiv_2203_16733.biologicalParams_a_tilde_div_beta_gt`, `Papers.arxiv_2203_16733.not_isHurwitzStable_closedLoopMat_biological_paper_gain`, `Papers.arxiv_2203_16733.isHurwitzStable_closedLoopMat_biological_of_gt`, `Papers.arxiv_2203_16733.isHurwitzStable_closedLoopMat_biological_zero`, and `Papers.arxiv_2203_16733.isHurwitzStable_observerErrorMat_biological_paper_gain`. In addition, Theorem 1 (`BIB_CDC21.tex:238–273`) invokes Lemma 1 without restating Lemma 1's growth-speed upper bound `\bar v ≤ \min\{D / (8 \bar l), (g + \lambda) / (2 \gamma₁)\}` (eq. (66), `BIB_CDC21.tex:469`); `observer_exponential_stability` makes this hypothesis explicit, and `Papers.arxiv_2203_16733.lemma1_hv_bar_bound_gap` / `Papers.arxiv_2203_16733.biologicalParams_lemma1_growth_speed_exceeds_bound` verify the gap when `\bar v` exceeds the Lemma 1 threshold.

11. **Minor proof typography (`BIB_CDC21.tex:472, 495, 503, 519–520, 541, 556, 644`, `arXiv:2203.16733v1`, repaired directly in proof modules without separate counterexamples in `Errata.lean`)**:
    Outer parentheses are missing around `(\phi'(-l(t))^\top - \gamma₂ \phi(-l(t))^\top) \hat{X}(t)` in eq. (79) (`outputFeedbackControl` / `outputFeedbackControlCorrected` include them); in the Lemma 1 proof, eq. (71) prints `d₁ \bar{l}(t) / 2` for `d₁ \bar{v} / 2`, eqs. (72) and (74) print `-\gamma₁ \tilde{w}(0, t)\tilde{w}_t(0, t)` instead of `+\gamma₁ \tilde{w}(0, t)\tilde{w}_t(0, t)`, eq. (74) prints `\bar{v}²` instead of `|\tilde{X}(t)|²` in two `L₂, L₃` terms, and `\alpha₁` / eq. (78) print `d₁(D + 2\lambda)` in place of `d₁ D + 2(g + \lambda)`; and in eq. (98), `\beta` prints a row vector `e₁^\top` and omits the `\tilde{V}₂` bound on `|\dot{l}(t)|` (`closedLoop_lyapunov_bernoulli` constructs explicit positive scalar `\alpha, \beta`).

## Module Map

- [`Papers/arxiv_2203_16733.lean`](Papers/arxiv_2203_16733/): top-level module importing all 15 submodules.
- [`Model.lean`](Papers/arxiv_2203_16733/Model.lean): `AxonParams`, `biologicalParams` (Table 1), `plantA`, `plantB`, `plantH`, `measC`, `observerGainVec`, `controllerGainVec`, `observerErrorMat`, `closedLoopMat`, Routh–Hurwitz iff criteria, exact `2 × 2` continuous Lyapunov solver (`exists_posDef_lyapunov_finTwo`), Rayleigh–Ritz spectral bounds (`rayleigh_bounds`), moving-domain `C¹` calculus (`IsMovingDomainReg`, asymmetric Schwarz symmetry), `HasBoundedAxonLength`, `HasBoundedGrowthSpeed`, PDE-ODE solution predicates (`IsNonlinearPlantSol`, `IsLinearizedPlantSol`, `IsObserverSol`, `IsObserverErrorSol`, `IsObserverTargetSol`, `IsControllerTargetSol`), and spatial `H¹` norms (`spatialH1NormSq`, `spatialH1Norm`).
- [`ObserverKernel.lean`](Papers/arxiv_2203_16733/ObserverKernel.lean): global four-parameter Goursat solver via a Bielecki-weighted Neumann series (`goursatKernel`, `contDiff_goursatKernel`, `goursatKernel_pde`, `goursatKernel_axis`, `goursatKernel_diag_deriv`, `goursatKernel_unique`).
- [`ObserverResolvent.lean`](Papers/arxiv_2203_16733/ObserverResolvent.lean): observer inverse kernel `observerKernelP`, observer gain `observerGainP1`, direct kernel `observerKernelQ`, global `C²` regularity, kernel PDEs, boundary data, two-sided Volterra resolvent identities (`observerKernel_resolvent_PQ`, `observerKernel_resolvent_QP`), and compact box bounds (`observerKernel_box_bounds`).
- [`ObserverBackstepping.lean`](Papers/arxiv_2203_16733/ObserverBackstepping.lean): direct/inverse observer backstepping transforms (`observerBkstFwd`, `observerBkstInv`), mutual invertibility, two-sided spatial `H¹` norm equivalence (`observer_spatialH1NormSq_equiv`), and moving-domain slice/Volterra regularity tools.
- [`ObserverStability.lean`](Papers/arxiv_2203_16733/ObserverStability.lean): guarded and unguarded derivation of the observer target system (`isObserverTargetSol_guarded`, `isObserverTargetSol_of_isObserverErrorSol`), plus explicit non-zero plant and observer-error mode witnesses (`stationary_linearizedPlantSol_witness`, `decaying_observerError_mode`).
- [`ObserverExponentialStability.lean`](Papers/arxiv_2203_16733/ObserverExponentialStability.lean): observer Lyapunov functional `observerLyapunov`, moving-domain energy differentiation, Lemma 1 (`observer_lyapunov_decay`), Theorem 1 (`observer_exponential_stability`), and non-zero witness `exists_observer_stability_witness`.
- [`ControllerKernel.lean`](Papers/arxiv_2203_16733/ControllerKernel.lean): companion-matrix exponential controller kernels `controllerPhi`, `controllerKernelK`, `outputFeedbackControl`, and sign-corrected `controllerPhiCorrected`, `controllerKernelKCorrected`, `outputFeedbackControlCorrected`.
- [`ControllerResolvent.lean`](Papers/arxiv_2203_16733/ControllerResolvent.lean): 1D Volterra Picard resolvent solver, inverse kernels `controllerKernelQ` and `controllerVarphi`, two-sided resolvents, and compact box bounds (`controllerKernel_box_bounds`).
- [`ControllerBackstepping.lean`](Papers/arxiv_2203_16733/ControllerBackstepping.lean): direct/inverse controller backstepping transforms (`controllerBkstFwd`, `controllerBkstInv`), mutual invertibility, target PDE-ODE derivation (`isControllerTargetSol_of_isObserverSol`), and `H¹` plus Euclidean norm equivalence (`controller_spatialH1NormSq_equiv`).
- [`ClosedLoopEnergy.lean`](Papers/arxiv_2203_16733/ClosedLoopEnergy.lean): composite closed-loop Lyapunov functional `closedLoopLyapunov`, tip-derivative and moving-interface estimates, and `L²` slice bounds.
- [`ClosedLoopStability.lean`](Papers/arxiv_2203_16733/ClosedLoopStability.lean): Lemma 2 (`closedLoop_lyapunov_bernoulli`).
- [`ClosedLoopBernoulli.lean`](Papers/arxiv_2203_16733/ClosedLoopBernoulli.lean): pointwise-guarded Lemma 2 estimate (`closedLoop_lyapunov_bernoulli_at`) used in the dynamic barrier bootstrap.
- [`ClosedLoopExponentialStability.lean`](Papers/arxiv_2203_16733/ClosedLoopExponentialStability.lean): `closedLoopMeasure`, `closedLoopTargetMeasure`, `bernoulli_barrier_decay`, `bernoulli_closedLoop_bootstrap`, `closedLoopLyapunov_sandwich`, `closedLoopMeasure_equiv`, and Theorem 2 (`closedLoop_exponential_stability`).
- [`ClosedLoopWitness.lean`](Papers/arxiv_2203_16733/ClosedLoopWitness.lean): non-zero joint non-vacuity witness `exists_closedLoop_stability_witness` for Theorem 2 on `biologicalParams`.
- [`Errata.lean`](Papers/arxiv_2203_16733/Errata.lean): formal counterexamples on `AxonParams`, `biologicalParams`, and `ℝ × ℝ` verifying items 1–10 and the Lemma 1 growth-speed bound gap under `## Formalization Notes`.

## Source-to-Lean Correspondence

| Paper item (`BIB_CDC21.tex`) | Lean declaration (`Papers.arxiv_2203_16733.*`) | Module |
| :--- | :--- | :--- |
| Plant eqs. (1)–(5) | `IsNonlinearPlantSol` | `Model.lean` |
| Error variables eqs. (6)–(9) | `refErrorPDE`, `refErrorState`, `refErrorInput` | `Model.lean` |
| Linearized plant eqs. (10)–(15) | `IsLinearizedPlantSol`, `plantA`, `plantB`, `plantH` | `Model.lean` |
| Assumption 1 (eq. (16)) | `HasBoundedAxonLength` | `Model.lean` |
| Assumption 2 (eq. (17)) | `HasBoundedGrowthSpeed` | `Model.lean` |
| Spatial `H¹` norm | `spatialH1Norm`, `spatialH1NormSq` | `Model.lean` |
| Observer eqs. (19)–(22) | `IsObserverSol`, `measC`, `observerGainVec` | `Model.lean` |
| Observer error system eqs. (28)–(31) | `IsObserverErrorSol`, `isObserverErrorSol_sub` | `Model.lean` |
| Routh–Hurwitz for `A - L C` & `A + B K` | `isHurwitzStable_observerErrorMat_iff`, `isHurwitzStable_closedLoopMat_iff` | `Model.lean` |
| Observer kernels `P, p₁, Q` (eqs. (23)–(25), (55)–(57)) | `observerKernelP`, `observerGainP1`, `observerKernelQ` | `ObserverResolvent.lean` |
| Observer backstepping eqs. (32), (54) | `observerBkstInv`, `observerBkstFwd`, `observer_spatialH1NormSq_equiv` | `ObserverBackstepping.lean` |
| Observer target system eqs. (33)–(36) | `IsObserverTargetSol`, `isObserverTargetSol_of_isObserverErrorSol` | `ObserverStability.lean` |
| Observer Lyapunov eqs. (61)–(64) | `observerLyapunov`, `observerLyapunov_sandwich` | `ObserverExponentialStability.lean` |
| Lemma 1 (eqs. (66)–(67)) | `observer_lyapunov_decay` | `ObserverExponentialStability.lean` |
| Theorem 1 (eqs. (18)–(26)) | `observer_exponential_stability`, `exists_observer_stability_witness` | `ObserverExponentialStability.lean` |
| Controller eqs. (79)–(81), `\phi`, `K`, `N₁` | `outputFeedbackControlCorrected`, `controllerPhiCorrected`, `controllerKernelKCorrected` | `ControllerKernel.lean` |
| Inverse controller kernels eq. (84) | `controllerKernelQ`, `controllerVarphi`, `controllerKernel_box_bounds` | `ControllerResolvent.lean` |
| Controller backstepping eqs. (83)–(87) | `controllerBkstFwd`, `controllerBkstInv`, `isControllerTargetSol_of_isObserverSol`, `controller_spatialH1NormSq_equiv` | `ControllerBackstepping.lean` |
| Closed-loop Lyapunov eqs. (89)–(93) | `closedLoopLyapunov` | `ClosedLoopEnergy.lean` |
| Lemma 2 (eqs. (94)–(95)) | `closedLoop_lyapunov_bernoulli`, `closedLoop_lyapunov_bernoulli_at` | `ClosedLoopStability.lean`, `ClosedLoopBernoulli.lean` |
| Theorem 2 (eqs. (79)–(82)) | `closedLoop_exponential_stability`, `closedLoopMeasure`, `bernoulli_barrier_decay`, `bernoulli_closedLoop_bootstrap` | `ClosedLoopExponentialStability.lean` |
| Theorem 2 witness on Table 1 | `exists_closedLoop_stability_witness` | `ClosedLoopWitness.lean` |
| Table 1 | `biologicalParams` | `Model.lean` |
