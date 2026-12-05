# Formalization of *Stability analysis of mean field type control system with major agent* (`arXiv:2212.05736v1`)

## Formalization Notes

The notes below record three quantitative statement discrepancies identified while formalizing `averboukh-stability_DI_ab.tex` (Yurii Averboukh, *Stability analysis of mean field type control system with major agent*, `arXiv:2212.05736v1`), together with compiling counterexamples on canonical carriers in `Papers/arxiv_2212_05736/ErrataCounterexamples.lean`, the sharp amended statements proved in the formalization, and minor definition/notational clarifications.

---

### 1. Growth exponent ($2 c_3 T$ vs. $3 c_3 T$) in Equation `(6)` (Section 4, line 186)

1. **Source location**: `averboukh-stability_DI_ab.tex`, Section 4, Equation `(6)` (line 186), used as the ball threshold $c > \mathscr{G}(\|y_0\|, \varsigma_p(m_0), A)$ in Theorem 4.3 (line 197).
2. **Mathematical explanation**: Equation `(6)` defines
   $$\mathscr{G}(c_1, c_2, c_3) \triangleq (1 + c_1 + c_2) e^{2 c_3 T},$$
   with exponential rate $2 c_3 T$. However, under the sublinear growth bounds $\|f_I\| + \|f_{II}\| \le A(1 + \|x\| + \varsigma_p(m) + \|y\|)$ (`IsSLLL0 A f`) and $\|g\| \le A(1 + \|y\| + \varsigma_p(m))$ (`IsSLLL0Major A g`), coupling the minor-agent $p$-th moment $\varsigma_p(m(t))$ (which contributes $2 A \varsigma_p(m(t)) + A \|y(t)\|$) with the major-agent state $\|y(t)\|$ (which contributes $A \|y(t)\| + A \varsigma_p(m(t))$) yields the coupled differential inequality
   $$\frac{d}{dt}\bigl(\|y(t)\| + \varsigma_p(m(t))\bigr) \le 2A + 2A\|y(t)\| + 3A\varsigma_p(m(t)) \le 2A + 3A\bigl(\|y(t)\| + \varsigma_p(m(t))\bigr),$$
   whose Gronwall envelope grows with exponential rate $3 A t$ rather than $2 A t$. For $d = d' = 1$, $p = 1$, $A = 1$, $T = 5$, $x_0 = y_0 = 1$, $m_0 = \delta_1$, and linear drifts
   $$f_I(t, x, m, y, u) = 1 + x + \int_{\mathbb{R}} z\,dm(z), \quad f_{II}(t, x, m, y, v) = y, \quad g(t, y, m, v) = 1 + y + \int_{\mathbb{R}} z\,dm(z),$$
   we have $f \in \mathrm{SLLL}_0[1]$ and $g \in \mathrm{SLLL}^0[1]$, while the exact motion satisfies $y(t) + \varsigma_1(m(t)) = \lambda_1 e^{\lambda_1 t} + \lambda_2 e^{\lambda_2 t} - 1$ with dominant eigenvalue $\lambda_1 = (3 + \sqrt{5})/2 \approx 2.618 > 2$. At $t = 5$, $\|y(5)\| + \varsigma_1(m(5)) > 3 e^{10} = \mathscr{G}(\|y_0\|, \varsigma_1(m_0), 1)$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2212_05736/ErrataCounterexamples.lean`):
   - `Papers.arxiv_2212_05736.counterexample_paperGrowthBound`: constructs `erratum1MinorDyn` (`IsSLLL0 1`), `erratum1MajorDyn` (`IsSLLL0Major 1`), and the exact motion `(erratum1MinorDistCurve, erratum1MajorCurve)` (`isMotion_erratum1`), proving `paperGrowthBound ‖vec1 1‖ (momentNorm 1 (diracWass 1 (vec1 1))) 1 5 < ‖erratum1MajorCurve 5‖ + momentNorm 1 (erratum1MinorDistCurve 5)`.
4. **Sharp amended definition and theorems** (`Papers/arxiv_2212_05736/Defs.lean`, `Papers/arxiv_2212_05736/Trajectories.lean`, `Papers/arxiv_2212_05736/Stability.lean`):
   - `Papers.arxiv_2212_05736.growthBound c₁ c₂ c₃ T := (1 + c₁ + c₂) * Real.exp (3 * c₃ * T)` uses the sharp exponent $3 c_3 T$, under which `norm_major_add_momentNorm_le_growthBound` (`Trajectories.lean`) and `tendsto_motion_of_tendsto_data` (`Stability.lean`, Theorem 4.3) hold unconditionally.

---

### 2. First-step prefactor ($t$ vs. $2At$) and exponent ($2At$ vs. $3At$) in Lemma 5.1 (Equation `(10)`) and $At$ factor in Lemma 5.2 (Section 5, lines 212–245)

1. **Source location**: `averboukh-stability_DI_ab.tex`, Section 5, Lemma 5.1 (Equation `(10)`, lines 212–234), and its consequence Lemma 5.2 (line 240).
2. **Mathematical explanation**: Equation `(10)` in Lemma 5.1 states that the Euler-delay approximation $(\hat{y}^N, \hat{m}^N)$ satisfies
   $$\|\hat{y}^N(t)\| + \varsigma_p(\hat{m}^N(t)) \le (t + \|y_0\| + 2\varsigma_p(m_0)) e^{2At}.$$
   In the proof on lines 220–223, the first-step bounds on $[0, T/N]$ yield $\|\hat{y}^N(t)\| \le \|y_0\| + A(1 + \|y_0\| + \varsigma_p(m_0))t$ and $\varsigma_p(\hat{m}^N(t)) \le 2\varsigma_p(m_0) + A(1 + \|y_0\| + 2\varsigma_p(m_0))t$; summing both contributes $2At$ (rather than $t$, which omits the factor $2A$), and the inductive step across $[t_k^N, t_{k+1}^N]$ carries exponential rate $3At$ (as in Section 1 above). For $d = d' = 1$, $p = 1$, $T = 1$, $N = 1$, $A = 1$, $y_0 = 0$, $m_0 = \delta_0$, and constant drifts $f_I = 1$, $f_{II} = 0$, $g = 1$ (which belong to $\mathrm{SLLL}_0[1]$ and $\mathrm{SLLL}^0[1]$), the first Euler step gives $\|\hat{y}^1(t)\| + \varsigma_1(\hat{m}^1(t)) = 2t$, which exceeds $(t + \|y_0\| + 2\varsigma_1(m_0)) e^{2At} = t e^{2t}$ for every $t \in (0, \tfrac{1}{2}\ln 2)$ (in particular at $t = 1/4$). Similarly, Lemma 5.2 writes $(\|x_0\| + t) e^{At} + (t + \|y_0\| + 2\varsigma_p(m_0)) e^{2At}$, omitting the factor $A$ in the $At$ term and inheriting the Lemma 5.1 prefactor and exponent.
3. **Compiling Lean counterexample** (`Papers/arxiv_2212_05736/ErrataCounterexamples.lean`):
   - `Papers.arxiv_2212_05736.counterexample_lemma51_first_step`: constructs `erratum2MinorDyn` (`IsSLLL0 1`) and `erratum2MajorDyn` (`IsSLLL0Major 1`) on $[0, 1]$ and proves `(t.1 + ‖0‖ + 2 * momentNorm 1 (diracWass 1 0)) * Real.exp (2 * 1 * t.1) < ‖eulerFirstMajor ζ t‖ + momentNorm 1 (diracWass 1 (eulerFirstMinorState ξ ζ 0 t))` for all $t \in (0, \tfrac{1}{2}\ln 2)$ and explicitly at $t = 1/4$.
4. **Sharp amended theorems** (`Papers/arxiv_2212_05736/EulerBounds.lean`):
   - `Papers.arxiv_2212_05736.norm_eulerApproxMajor_add_momentNorm_le` (Lemma 5.1) establishes the sharp uniform bound $\|\hat{y}^N(t)\| + \varsigma_p(\hat{m}^N(t)) \le (2 A t + \|y_0\| + \varsigma_p(m_0)) e^{3 A t}$, and `Papers.arxiv_2212_05736.norm_eulerApproxMinor_le` (Lemma 5.2) establishes $\|\hat{x}^N(t, x_0, \xi)\| \le (\|x_0\| + A t) e^{A t} + (2 A t + \|y_0\| + \varsigma_p(m_0)) e^{3 A t}$.

---

### 3. Pointwise vs. running supremum $\sup_{s \in [0, t]}$ and structural repairs in Lemma 6.1 (Equations `(18)`, `(21)`, `(23)`, Section 6.1, lines 338–361)

1. **Source location**: `averboukh-stability_DI_ab.tex`, Section 6.1, Equations `(18)`, `(21)`, `(23)` (lines 338–353) and Lemma 6.1 (lines 356–361).
2. **Mathematical explanation**: Equations `(18)`, `(21)`, `(23)` define $\tilde{a}(t)$, $\hat{a}(t, \dots)$, and $\bar{a}(t)$ pointwise at time $t$, and Lemma 6.1 bounds $W_p(m(t), m'(t)) + \|y(t) - y'(t)\|$ linearly in $\tilde{a}(t)$, $\bar{a}(t)$, and $\int \hat{a}(t, \dots)\,d\pi$. In the proof (lines 379–398), applying Gronwall's inequality on $[0, t]$ requires bounding the inhomogeneous forcing terms uniformly for all $\tau \in [0, t]$, i.e., replacing $\tilde{a}(t)$, $\hat{a}(t, \dots)$, and $\bar{a}(t)$ by their running suprema $\sup_{s \in [0, t]} \|\tilde{a}(s)\|$, $\sup_{s \in [0, t]} \hat{a}(s, \dots)$, and $\sup_{s \in [0, t]} \bar{a}(s)$. Pointwise at a fixed $t$, an oscillatory control difference can integrate to zero at $s = t$ while accumulating nonzero state separation at earlier times $s < t$. Specifically, on $d = d' = 1$, $p = 1$, $T = 2$, $V = \mathrm{Bool}$, $y_0 = 0$, and $g(t, y, m, v) = y + u(v)$ with $u(\mathrm{true}) = 1$ and $u(\mathrm{false}) = -1$ (`IsSLLL0Major 2`), taking bang-bang controls $\zeta$ (`true` on $[0, 1]$, `false` on $(1, 2]$) and $\zeta'$ (`false` on $[0, 1]$, `true` on $(1, 2]$) gives exact trajectories $y(t) = -y'(t)$ with $y(t) = e^t - 1$ on $[0, 1]$ and $y(t) = e^t - 2e^{t-1} + 1$ on $[1, 2]$. Because $\psi(\tau, v) = y(\tau) + u(v)$ is additive and both $\zeta, \zeta'$ share the Lebesgue time-marginal on $[0, 2]$, the $v$-independent term $y(\tau)$ cancels additively in $\tilde{a}(2)$, leaving $\tilde{a}(2) = \int_0^1 2\,d\tau + \int_1^2 (-2)\,d\tau = 0$, whereas $\|y(2) - y'(2)\| = 2(e - 1)^2 > 0$.
3. **Additional structural repairs in Lemma 6.1**:
   - **Norm bars on $\tilde{a}$**: Equation `(18)` defines $\tilde{a}(t) \in \mathbb{R}^{d'}$ as a vector; the inequality uses $\sup_{s \in [0, t]} \|\tilde{a}(s)\|$.
   - **Unaveraged minor-agent discrepancy `barAMinor`**: When $f_{II}(t, x, m, y, v)$ depends on the individual minor-agent state $x$, the $\alpha$-averaged functional $\bar{a}(t)$ in Equation `(23)` does not bound individual trajectory differences; `key_estimate_isMotion` uses the unaveraged trajectory discrepancy `barAMinor`, while `key_estimate_isMotion_indep_fII` recovers the source's averaged $\bar{a}$ whenever $f_{II}$ is independent of $x$.
   - **$L^p(\pi)$ coupling norms**: Bounding the $p$-Wasserstein distance $W_p(m(t), m'(t))$ via Minkowski's inequality requires $L^p(\pi)$ norms of the coupling discrepancy terms (`hatA` and `barAMinor`) rather than $L^1(\pi)$ integrals.
   - **Unprimed `growthBound` and constant dependencies**: Controlling both motions on the common ball of radius $c$ requires $\mathscr{G}(\|y_0\|, \varsigma_p(m_0), A) \le c$ in addition to $\mathscr{G}(\|y_0'\|, \varsigma_p(m_0'), A) \le c$, and the Gronwall constants $C_0, \dots, C_4$ depend on $(f, g, c, T)$ (via the ball-local Lipschitz constants on radius $c$ and the horizon $T$) rather than only on $\|y_0\|, \|y_0'\|, \varsigma_p(m_0), \varsigma_p(m_0')$.
4. **Compiling Lean counterexample** (`Papers/arxiv_2212_05736/ErrataCounterexamples.lean`):
   - `Papers.arxiv_2212_05736.counterexample_lemma61_pointwise_tildeA`: constructs `erratum3MajorDyn` (`IsSLLL0Major 2`) and bang-bang relaxed controls `zetaSwitch1`, `zetaSwitch2` on $[0, 2]$, proving that for every $m \in C([0, 2], \mathcal{P}^1(\mathbb{R}))$, `ySwitch1` and `ySwitch2` are exact major trajectories (`IsMajorTraj`) whose terminal action difference at $t = 2$ equals $0$ while `‖ySwitch1 2 - ySwitch2 2‖ = 2 * (Real.exp 1 - 1) ^ 2 ≠ 0`.
5. **Sharp amended theorems** (`Papers/arxiv_2212_05736/StabilityEstimate.lean`):
   - `Papers.arxiv_2212_05736.key_estimate_isMotion` (Lemma 6.1) and `Papers.arxiv_2212_05736.key_estimate_isMotion_indep_fII` state the repaired stability inequalities using the running suprema $\sup_{s \in [0, t]}$ over `subTimeInterval T t` and $L^p(\pi)$ coupling norms, from which uniqueness (`isMotion_unique`) and stability (`tendsto_motion_of_tendsto_data`) follow directly.

---

### 4. Minor Definition and Notational Clarifications (`Defs.lean`, `Appendix.lean`)

- **Supremum in $\mathbb{R}_{\ge 0}^\infty$ for `edistMinor` / `edistMajor` (`Papers/arxiv_2212_05736/Defs.lean`)**: In Definition 4.2, $\operatorname{dist}_c(f, f')$ is written as a maximum over $x \in \mathbb{R}^d$, where the domain is unbounded and the maximum need not be attained or finite in general. The formalization defines `edistMinor` (and `edistMajor`) as a supremum in $\mathbb{R}_{\ge 0}^\infty$ (`ENNReal`), with dynamics convergence $\operatorname{dist}_c(f^k, f) \to 0$ stated in `ENNReal`.
- **Appendix A variable-name typos (`Papers/arxiv_2212_05736/Appendix.lean`)**: In Appendix A (Proposition A.1, lines 613–614), Equation `(A.1)` writes $\hat{\phi}_l(x) \triangleq \min\{\phi(z) + l d_X(w, z) : z \in X\}$ (using $x$ and $X$ in place of $w$ and $W$), and the displayed error estimate writes $|\phi(w) - \hat{\phi}_l(z)| \le 2\omega(2C'/l)$ (using $z$ in place of $w$). Both `Metric.abs_sub_lipschitzApprox_le_modulus` (sharp factor $1$) and `Metric.abs_sub_lipschitzApprox_le` (source factor $2$) formalize the pointwise bound $|\phi(w) - \hat{\phi}_l(w)|$ at $w \in W$, with $0 < l$ made explicit.

## Source & Attribution

- **Title**: *Stability analysis of mean field type control system with major agent*
- **Author(s)**: Yurii Averboukh
- **Copyright**: Copyright © 2022 Yurii Averboukh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.05736 (`arXiv:2212.05736v1`, `averboukh-stability_DI_ab.tex`; arXiv math.OC, 2022-12-12)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2212_05736.lean` and `Papers/arxiv_2212_05736/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, constructions, intermediate lemmas, propositions, theorems, corollaries, and appendix results in Yurii Averboukh, *"Stability analysis of mean field type control system with major agent"* (`arXiv:2212.05736v1`), proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or conditional hypotheses:

1. **Preliminaries, Relaxed Controls, Dynamics, and Motion Definition (Sections 2–4)**:
   - Euclidean state spaces $\mathbb{R}^d$ (`StateSpace d = EuclideanSpace ℝ (Fin d)`), continuous path spaces $\Gamma_T = C([0, T]; \mathbb{R}^d)$ (`CurveSpace T d`) with evaluation maps $e_t$ (`evalAt`), finite $p$-moment Wasserstein spaces $\mathcal{P}^p(\mathbb{R}^d)$ (`WassSpace p d = TauCeti.WassersteinSpace p (StateSpace d)`), $p$-th moment norms $\varsigma_p(m)$ (`momentNorm`), and closed state/moment balls (`stateBall`, `wassersteinBall`).
   - Marginal measure sets $\Lambda(X, m, Y)$ (`MarginalSet`), relaxed controls $\mathcal{U} = \Lambda([0, T], \lambda, U)$ and $\mathcal{V} = \Lambda([0, T], \lambda, V)$ (`RelaxedControl`), compactness and metrizability on compact metric control spaces (`instCompactSpaceRelaxedControl`, `instMetricSpaceRelaxedControl`), and minor-agent control distributions $\mathcal{A}[m_0] = \Lambda(\mathbb{R}^d, m_0, \mathcal{U})$ (`MinorControlDist`).
   - Sublinear-growth, ball-locally Lipschitz dynamics classes $\mathrm{SLLL}_0[A]$ (`IsSLLL0`) and $\mathrm{SLLL}^0[A]$ (`IsSLLL0Major`), integral trajectory equations $\mathscr{T}_0$ (`IsMinorTraj`) and $\mathscr{T}^0$ (`IsMajorTraj`), motion definition (Definition 3.1, `IsMotion`), restricted dynamics distances (Definition 4.2, `edistMinor`, `edistMajor`, `distMajor`), and the sharp growth bound $\mathscr{G}(c_1, c_2, c_3) = (1 + c_1 + c_2) e^{3 c_3 T}$ (`growthBound`).
2. **Existence of Motions via Euler-Delay Approximations (Section 5 & Theorem 4.1)**:
   - Stepwise Euler-delay approximations $\hat{x}^N, \hat{y}^N, \hat{m}^N, \hat{\chi}^N$ (`eulerApproxMinor`, `eulerApproxMajor`, `eulerApproxMeasure`, `eulerApproxWass`), uniform moment and state bounds (Lemmas 5.1–5.2), uniform Lipschitz continuity in time (Corollaries 5.3–5.4 and Lemma 5.5), tightness and $p$-Wasserstein precompactness (Lemma 5.6, `isCompact_closure_eulerApproxWass`), Picard trajectory operators (`minorTrajOp`), and existence of motions (Theorem 4.1, `exists_isMotion`).
3. **Uniqueness and Stability of Motions (Section 6, Theorem 4.1 Uniqueness, & Theorem 4.3)**:
   - Auxiliary discrepancy functionals $\tilde{a}, \hat{a}, \bar{a}$ (`tildeA`, `hatA`, `barA`, `barAMinor`), key stability estimate (Lemma 6.1, `key_estimate_isMotion`), uniqueness of motions (Theorem 4.1, `isMotion_unique`), convergence of minor-agent coupling integrals (Proposition 6.2, `tendsto_integral_minor_coupling`), uniform time-integral convergence under narrow convergence (Proposition 6.3, `tendsto_setIntegral_major_narrow`), $W_p$ convergence of minor-agent control distributions from narrow convergence plus marginal $W_p$ convergence (Lemma 6.4, `tendsto_wasserstein_of_tendsto_narrow_minorControlDist`), and stability of motions under perturbations of dynamics, initial data, and controls (Theorem 4.3, `tendsto_motion_of_tendsto_data`).
4. **Application to Stackelberg Games (Section 7)**:
   - Terminal payoffs $\Sigma_L, \Sigma_F$ (`leaderPayoff`, `followerPayoff`), follower best-response correspondence $\mathscr{O}[\zeta]$ (`followerBestResponse`) with nonemptiness, compactness, and upper hemicontinuity via Berge's Maximum Theorem (`followerBestResponse_properties`), upper semicontinuity of the leader's induced value (`upperSemicontinuous_leaderValue`), and existence of Stackelberg equilibria (Definition 7.1 `IsStackelbergSolution`, Theorem 7.2 `exists_stackelbergSolution` and `exists_stackelbergSolution_of_SLLL0`).
5. **Lipschitz Approximation and Narrow-Convergence Metric (Appendices A & B)**:
   - Pasch–Hausdorff Lipschitz approximation on compact metric spaces (Proposition A.1, `lipschitzApprox`, `abs_sub_lipschitzApprox_le_modulus`) and the countable-net narrow-convergence metric on finite Borel measures over compact metric spaces (Proposition B.1, `MeasureTheory.narrowDist`, `MeasureTheory.tendsto_narrowDist_iff_tendsto`).
6. **Formalization Notes & Counterexamples (`## Formalization Notes`)**:
   - Three quantitative statement discrepancies in `arXiv:2212.05736v1` (Equation `(6)`, Lemma 5.1 / Equation `(10)`, and Lemma 6.1 / Equations `(18)`, `(21)`, `(23)`) are documented in `## Formalization Notes` with compiling counterexamples in `Papers/arxiv_2212_05736/ErrataCounterexamples.lean` and sharp amended theorems.

## Module Structure & Source Correspondence

| Module | Source Location (`averboukh-stability_DI_ab.tex`) | Principal Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2212_05736/Appendix.lean` | Appendices A & B (Propositions A.1, B.1; Eqs. (A.1), (B.1); lines 600–661) | `lipschitzApprox`, `abs_sub_lipschitzApprox_le_modulus`, `UnitLipschitzNet`, `MeasureTheory.narrowDist`, `MeasureTheory.tendsto_narrowDist_iff_tendsto` |
| `Papers/arxiv_2212_05736/Defs.lean` | §2–§4 (Definition 3.1, Definition 4.2, Eq. (6); lines 64–199) | `StateSpace`, `CurveSpace`, `WassSpace`, `momentNorm`, `MarginalSet`, `RelaxedControl`, `MinorControlDist`, `IsSLLL0`, `IsSLLL0Major`, `IsMinorTraj`, `IsMajorTraj`, `IsMotion`, `edistMinor`, `edistMajor`, `growthBound`, `paperGrowthBound` |
| `Papers/arxiv_2212_05736/Trajectories.lean` | §2–§5 trajectory & moment helpers (lines 76–139, 212–319) | `setIntegral_relaxedControl_fst`, `isMinorTraj_const`, `isMajorTraj_const`, `momentNorm_pushforward_le`, `tendsto_evalAt_wass` |
| `Papers/arxiv_2212_05736/EulerApprox.lean` | §5 Euler-delay recursion (Eqs. (7)–(9); lines 201–211) | `eulerApproxMinor`, `eulerApproxMajor`, `eulerApproxCurve`, `eulerApproxMeasure`, `eulerApproxWass` |
| `Papers/arxiv_2212_05736/EulerBounds.lean` | §5 Lemmas 5.1–5.2 (Eq. (10)), Corollaries 5.3–5.4, Lemma 5.5 (lines 212–268) | `norm_eulerApproxMajor_add_momentNorm_le`, `norm_eulerApproxMinor_le`, `lipschitzWith_eulerApproxMajor`, `lipschitzWith_eulerApproxMeasure`, `lipschitzWith_eulerApproxMinor_of_norm_le` |
| `Papers/arxiv_2212_05736/PicardTrajectories.lean` | §5 Lemma 5.6 (lines 273–282) & Picard trajectory operators (lines 294–318) | `isTightMeasureSet_eulerApproxLaw`, `isCompact_closure_eulerApproxWass`, `exists_isMinorTraj`, `isMinorTraj_unique`, `minorTrajOp`, `continuous_minorTrajOp` |
| `Papers/arxiv_2212_05736/Discrepancy.lean` | §6.1 discrepancy functionals Eqs. (18)–(23) (lines 337–353) & measurability/continuity bounds | `psiMajor`, `tildeA`, `phiMinor`, `hatA`, `etaMajor`, `barA`, `barAMinor`, `norm_isMinorTraj_le`, `continuous_etaMajor` |
| `Papers/arxiv_2212_05736/StabilityEstimate.lean` | §6.1 Lemma 6.1 (lines 356–399) & §6.2 Theorem 4.1 Uniqueness (lines 401–405) | `key_estimate_isMotion`, `key_estimate_isMotion_indep_fII`, `isMotion_unique` |
| `Papers/arxiv_2212_05736/MajorStability.lean` | §6.3 Proposition 6.3 (lines 490–514) & minor-trajectory continuity | `timeRamp`, `tendsto_setIntegral_major_narrow`, `continuous_minorTraj_family` |
| `Papers/arxiv_2212_05736/MinorStability.lean` | §6.2 Proposition 6.2 (lines 407–488) | `tendsto_integral_minor_coupling` |
| `Papers/arxiv_2212_05736/Stability.lean` | §6.4 Lemma 6.4 (lines 518–532) & Theorem 4.3 (lines 189–199, 536–563) | `tendsto_wasserstein_of_tendsto_narrow_minorControlDist`, `tendsto_motion_of_tendsto_data` |
| `Papers/arxiv_2212_05736/Stackelberg.lean` | §7 Definition 7.1 & Theorem 7.2 (lines 565–595) | `leaderPayoff`, `followerPayoff`, `followerBestResponse`, `IsStackelbergSolution`, `followerBestResponse_properties`, `upperSemicontinuous_leaderValue`, `exists_stackelbergSolution` |
| `Papers/arxiv_2212_05736/Existence.lean` | §4–§5 Theorem 4.1 Existence (lines 170–171, 284–319) & §7 unconditional Theorem 7.2 (lines 587–595) | `exists_isMotion`, `motionPair`, `isMotion_motionPair`, `exists_stackelbergSolution_of_SLLL0` |
| `Papers/arxiv_2212_05736/ErrataCounterexamples.lean` | Counterexamples to Equation (6), Lemma 5.1 (Eq. (10)), and Lemma 6.1 (Eqs. (18), (21), (23)) | `counterexample_paperGrowthBound`, `counterexample_lemma51_first_step`, `counterexample_lemma61_pointwise_tildeA` |
| `Papers/arxiv_2212_05736.lean` | Paper umbrella re-exporting all modules | Re-exports all modules above |
