# Asymptotically Stable Non-Falling Solutions of the Kapitza-Whitney Pendulum (`arXiv:2205.12057v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ivan Polekhin's preprint *"Asymptotically Stable Non-Falling Solutions of the Kapitza-Whitney Pendulum"* (`main.tex`, `arXiv:2205.12057v2`).

## Formalization Notes

This section records verified mathematical typos, sign discrepancies, and missing hypotheses in Ivan Polekhin's preprint *"Asymptotically Stable Non-Falling Solutions of the Kapitza-Whitney Pendulum"* (`arXiv:2205.12057v2`, `main.tex`), together with the corresponding machine-checked counterexamples and repaired formal statements in `Papers.arxiv_2205_12057`.

1. **Kinetic Energy Formula (`main.tex:100`, `arXiv:2205.12057v2`)**
   - *Source text*: displays $T = \frac{m}{2}(m l^2 \dot\varphi^2 + 2 \dot h \dot\varphi l \sin\varphi)$, which includes an extra mass factor $m$ on $l^2 \dot\varphi^2$ and omits $\dot h^2$.
   - *Exact formula*: differentiating $(x, y) = (l \sin\varphi, h(t) - l \cos\varphi)$ gives
     $T = \frac{m}{2}(l^2 \dot\varphi^2 + 2 \dot h \dot\varphi l \sin\varphi + \dot h^2)$,
     which yields the Euler–Lagrange equation displayed at `main.tex:104`.
   - *Formalization*: `Papers.arxiv_2205_12057.pendulumKineticEnergy`, `pendulumKineticEnergy_eq_half_m_vel_sq`, and `eulerLagrange_pendulumLagrangian` in `EquationsOfMotion.lean`.

2. **Proof of Proposition 1 (`main.tex:175, 180, 182`, `arXiv:2205.12057v2`)**
   - *Source text*: writes the linearized variational equation around the upward equilibrium $(\pi, 0)$ as $\dot p = -\varphi(1 + a^2/2) - \mu p$ (`line 175`) with $H = \frac{p^2}{2} + (1 + \frac{a^2}{2})\frac{\varphi^2}{2}$ (`line 180`), and writes strict inequality $\dot H = -\mu p^2 < 0$ almost everywhere (`line 182`).
   - *Exact formula*: linearizing Eq. (3) at $\varphi = \pi$ gives stiffness $a^2/2 - 1 > 0$ (since $\cos\pi + \frac{a^2}{2}\cos(2\pi) = \frac{a^2}{2} - 1$), i.e., $\dot p = -(a^2/2 - 1)\varphi - \mu p$ and $H = \frac{p^2}{2} + (a^2/2 - 1)\frac{\varphi^2}{2}$, with $\dot H = -\mu p^2 \le 0$ everywhere and $p \equiv 0 \implies \varphi \equiv 0$ on periodic solutions.
   - *Formalization*: `Papers.arxiv_2205_12057.proposition_one_variational_energy_decay` and `proposition_one_averaged_small_forcing` in `AveragedSmallForcing.lean` (Proposition 1's statement holds as printed).

3. **Theorem 1 (`main.tex:191-212`, `arXiv:2205.12057v2`)**
   - *Missing second-order nonresonance assumption*: Theorem 1 assumes only $\lambda \notin \mathbb{Z}$. For half-integer $\lambda \in \mathbb{Z} + \frac{1}{2}$ (e.g. $\lambda = 1/2$), parametric resonance in the $O(\mu)$ periodic terms can destabilize the origin even when the averaged divergence is strictly negative. At $\lambda = 1/2$, $S \equiv 0$, $F_x(t, (x, y), \mu) = (-1 + 2\cos t)x + (2\sin t)y$, $F_y(t, (x, y), \mu) = (2\sin t)x + (-1 - 2\cos t)y$, every printed hypothesis holds with $\mu \int_0^{2\pi} (\partial_x F_x + \partial_y F_y)\,dt = -4\pi\mu < 0$, yet $(0, 0)$ is not Lyapunov stable for any $\mu > 0$.
   - *Integrand typo (`line 209`)*: prints $\left(\frac{\partial f}{\partial x} + \frac{\partial F}{\partial y}\right)|_{x=y=\mu=0}$ instead of $\left(\frac{\partial F_x}{\partial x} + \frac{\partial F_y}{\partial y}\right)|_{x=y=\mu=0}$.
   - *Formalization*: disproof theorem `Papers.arxiv_2205_12057.theorem_one_half_integer_resonance_counterexample` (`ErrataCounterexamples.lean`, standard Lean axioms) and amended Theorem 1 `Papers.arxiv_2205_12057.repaired_theorem_one_lyapunov_system` (`AveragedSmallForcing.lean`) under $\forall n \in \mathbb{Z},\; 2\lambda \ne n$.

4. **Proof of Proposition 2 (`main.tex:215-232`, `arXiv:2205.12057v2`)**
   - *Normal-form damping typo (`line 223`)*: prints $-\mu y$ in the $\dot x$ equation instead of $-\mu x$.
   - *Half-integer resonance gap*: Proposition 2 invokes Theorem 1 under only $(1 + a^2/2)^{1/2} \notin \mathbb{Z}$, omitting separate treatment of $(1 + a^2/2)^{1/2} \in \mathbb{Z} + \frac{1}{2}$ where $2\lambda \in \mathbb{Z}$. For Eq. (3), Proposition 2 nevertheless holds unconditionally for all $\lambda \notin \mathbb{Z}$ (including $2\lambda \in \mathbb{Z}$) via direct monodromy perturbation around $-e^{-\pi\mu} I$.
   - *Formalization*: `Papers.arxiv_2205_12057.proposition_two_downward` and `proposition_two_upward_nonfalling` in `AveragedSmallForcingBranches.lean`.

5. **Theorem 2 (`main.tex:255-261`, `arXiv:2205.12057v2`)**
   - *Reversed boundary signs (`line 256`)*: assumes $\alpha > \beta$ with $g(t, \alpha) < 0$ and $g(t, \beta) > 0$. With $c = 1$, $\alpha = 1 > \beta = -1$, $g(t, x) = -x$, and $f(t) = 1/10$, all hypotheses hold (including $f \in \Omega_{\infty, 1}$ and $\partial_x g \le f$), yet the only bounded solution in $(-1, 1)$ is $x \equiv 0$ and it is unstable. The correct ordering is $g(t, \alpha) > 0$ and $g(t, \beta) < 0$ for $\alpha > \beta$.
   - *Missing variational non-degeneracy hypothesis*: Torres's theorem requires non-degeneracy of the linearized Poincaré map ($1 \notin \mathrm{spec}(M)$, or positive-measure nonnegativity $\partial_x g \succ 0$ along the extremal periodic solution).
   - *Formalization*: disproof theorem `Papers.arxiv_2205_12057.theorem_two_reversed_sign_counterexample` (`ErrataCounterexamples.lean`, standard Lean axioms) and amended Theorem 2 `Papers.arxiv_2205_12057.repaired_theorem_two_duffing` (`AveragedDuffing.lean`).

6. **Critical Points Description of $\Phi(\varphi)$ (`main.tex:267`, `arXiv:2205.12057v2`)**
   - *Source text*: writes that for $a^2 > 2$, $\Phi$ has two local maxima and two local minima inside $(\pi/2, 3\pi/2)$ (and writes $f < 0$ for $\Phi < 0$). Actually on $(0, 2\pi)$ there are four critical points ($\varphi_{\min}^1, \varphi_{\max}^2, \varphi_{\min}^2, \varphi_{\max}^1$), of which precisely two ($\varphi_{\max}^2 < \pi < \varphi_{\min}^2$) lie in $(\pi/2, 3\pi/2)$.
   - *Formalization*: `phiMinOne_mem_Ioo`, `phiMaxTwo_mem_Ioo`, `phiMinTwo_mem_Ioo`, and `phiMaxOne_mem_Ioo` in `EquationsOfMotion.lean`.

7. **Proposition 3 and Its Proof (`main.tex:282-300`, `arXiv:2205.12057v2`)**
   - *Invalid slope sign inequality (`line 297`)*: claims $\cos\varphi + \frac{a^2}{2}\cos(2\varphi) \le 0$ for all $\varphi \in [\varphi_{\max}^2, \varphi_{\min}^2]$, whereas $\pi \in [\varphi_{\max}^2, \varphi_{\min}^2]$ and $\cos\pi + \frac{a^2}{2}\cos(2\pi) = \frac{a^2}{2} - 1 > 0$ for all $a^2 > 2$.
   - *Incorrect constant at `k = +\infty` (`lines 283, 299`)*: sets $f(t) = 2/\pi$ with $k = +\infty$ (matching $K(\infty)$ rather than $K(2) = 1/4$ for $2k/(k-1)|_{k=\infty} = 2$, where the sharp $L^\infty$ bound in `ODE.dampedTorresBound ⊤ μ` is $(1 + \mu^2)/4$). For $a = 3, \mu = 1$, $\frac{a^2}{2} - 1 = \frac{7}{2}$ exceeds both $2/\pi$ and $(1 + \mu^2)/4 = 1/2$, so Proposition 3's hypothesis $|F(t)| \le 2/\pi$ does not confine $\partial_\varphi g$ below the Torres threshold across all of $[\varphi_{\max}^2, \varphi_{\min}^2]$ (when restricted to a small subinterval around $\pi$ where $a^2/2 - 1 < (1 + \mu^2)/4$, the conclusion holds).
   - *Formalization*: disproof theorem `Papers.arxiv_2205_12057.proposition_three_proof_sign_counterexample` (`ErrataCounterexamples.lean`, standard Lean axioms), repaired `Papers.arxiv_2205_12057.repaired_proposition_three_averaged_duffing`, and explicit unconditional real-analytic witness `Papers.arxiv_2205_12057.proposition_three_explicit_analytic_witness` (`AveragedDuffing.lean`, for $a = 3/2, \mu = 1, F(t) = \frac{1}{200}\cos t$).

## Source & Attribution

- **Title**: *Asymptotically Stable Non-Falling Solutions of the Kapitza-Whitney Pendulum*
- **Author(s)**: Ivan Polekhin
- **Copyright**: Copyright © 2022 Ivan Polekhin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.12057 (`arXiv:2205.12057v2`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage & formalization notes**: All equations, definitions, lemmas, propositions, theorems, and lifting arguments from Sections 2–4 of `main.tex` are formalized in `Papers.arxiv_2205_12057` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. Statements with verified typos, sign reversals, or omitted resonance/non-degeneracy hypotheses (Theorem 1, Theorem 2, Proposition 3's proof, kinetic energy `T`, Proposition 1's variational matrix, Proposition 2's normal-form sign and `2λ ∈ ℤ` case, and critical-point description of `Φ(φ)`) have both formal counterexamples under standard Lean axioms (`ErrataCounterexamples.lean`) and faithful amended formulations documented in `## Formalization Notes`.
- **Numerical figures & open problems**: Section 4's numerical plots (Figures 2–5: stability regions computed by continuation and bisection) and Section 5's open problems are non-theorem numerical/discussion sections; the analytical foundations used by Section 4 (Lemma 1 `inverseForcing`, Polekhin's family `φ₁(t) = π - A cos t`, the `a > √2` upward-equilibrium baseline, the Poincaré displacement norm `Φ(φ₀, p₀)`, and Lemma 2's momentum rectangle `averagedMomentumBound`) are fully proved in `EquationsOfMotion.lean` and `OriginalSystemAndBounds.lean`.

## Module Map

### Paper Modules (`Papers.arxiv_2205_12057`)

- `Papers/arxiv_2205_12057.lean`: root re-export module for all six paper modules.
- `Papers/arxiv_2205_12057/EquationsOfMotion.lean`: Section 2.1 kinematics, corrected kinetic energy `pendulumKineticEnergy`, Euler–Lagrange identity, Eqs. `(1)–(3)` (`IsPendulumForcedSol`, `originalField`, `averagedField`, `averagedField3D`), fast-pivot Fourier decomposition and averaging identity; Section 3.1 critical points and asymptotic limits of `Φ(φ)`; Section 4.1 Lemma 1 (`inverseForcing`, `polekhinCosineSol`); Section 4.2 Lemma 2 (`averagedMomentumBound`).
- `Papers/arxiv_2205_12057/ErrataCounterexamples.lean`: machine-checked counterexamples under standard Lean axioms for Theorem 1 without `2λ ∉ ℤ` (`λ = 1/2`), Theorem 2 with reversed boundary signs (`g(t, x) = -x`), and Proposition 3's proof bound (`cos φ + (a^2/2) cos(2φ) ≤ 0` and `2/π`).
- `Papers/arxiv_2205_12057/AveragedSmallForcing.lean`: Section 3.1 Proposition 1 (`proposition_one_variational_energy_decay`, `proposition_one_averaged_small_forcing`) and amended Theorem 1 (`repaired_theorem_one_lyapunov_system`, `repaired_theorem_one_lyapunov_system_schurCohn`).
- `Papers/arxiv_2205_12057/AveragedSmallForcingBranches.lean`: Section 3.1 Proposition 2 downward branch (`proposition_two_downward_branch`, `proposition_two_downward`) and upward non-falling branch (`proposition_two_upward_nonfalling_branch`, `proposition_two_upward_nonfalling`, `proposition_two_upward_nonfalling_monodromy`), covering both `2λ ∉ ℤ` and half-integer resonances `2λ ∈ ℤ`.
- `Papers/arxiv_2205_12057/AveragedDuffing.lean`: Section 3.1 amended Theorem 2 (`repaired_theorem_two_duffing`), amended Proposition 3 (`repaired_proposition_three_averaged_duffing`), and the unconditional explicit real-analytic witness `proposition_three_explicit_analytic_witness` (`a = 3/2`, `μ = 1`, `F(t) = (1/200) cos t`).
- `Papers/arxiv_2205_12057/OriginalSystemAndBounds.lean`: Section 3.2 standard averaging form and time-rescaling equivalence, Bogolyubov commensurable persistence and asymptotic stability in Eqs. `(2)` and `(1)` (`originalSystem_periodic_asymptoticallyStable_of_averaged`, `originalSystem_strictNonFalling_periodic_asymptoticallyStable_of_averaged`, `originalSystem_commensurable_periodic_asymptoticallyStable_of_averaged`), lifted analytical cases (`upwardEquilibrium_asymptoticallyStable_of_gt_sqrt_two`, `originalSystem_zeroForcing_upward_periodic_asymptoticallyStable`, `originalSystem_prop1_smallForcing_nonFalling_asymptoticallyStable`, `originalSystem_prop2_upward_nonFalling_asymptoticallyStable`, `originalSystem_prop3_duffing_nonFalling_asymptoticallyStable`, `originalSystem_prop3_explicit_witness`, `originalSystem_inverseForcing_of_schurCohn`), and Section 4.2 Poincaré displacement norm `poincareDisplacementNorm` (`continuous_poincareDisplacementNorm`, `poincareDisplacementNorm_eq_zero_iff_exists_periodic`).

### Supporting Reusable Library Modules (`PaperLib.Analysis.ODE.PeriodicStability.*`)

- `PaperLib/Analysis/ODE/PeriodicStability/Sobolev.lean`: 1D Nagy–Talenti Sobolev constants and damped Torres sets `ODE.MemDampedTorresSet`.
- `PaperLib/Analysis/ODE/PeriodicStability/Disconjugacy.lean`: damped Hill disconjugacy, companion matrix `ODE.dampedHillCompanion`, and Schur–Cohn monodromy bounds.
- `PaperLib/Analysis/ODE/PeriodicStability/AntiMaximum.lean`: damped Hill anti-maximum principle.
- `PaperLib/Analysis/ODE/PeriodicStability/AnalyticFlow.lean`: real-analytic Picard flow and monodromy dependence.
- `PaperLib/Analysis/ODE/PeriodicStability/PeriodicContinuation.lean`: real-analytic Poincaré periodic continuation.
- `PaperLib/Analysis/ODE/PeriodicStability/NonautStability.lean`: nonautonomous Lyapunov/asymptotic stability and Schur–Cohn Lyapunov matrix.
- `PaperLib/Analysis/ODE/PeriodicStability/PoincareStability.lean`: nonlinear planar Poincaré orbital asymptotic stability and instability.
- `PaperLib/Analysis/ODE/PeriodicStability/PoincareBranchStability.lean`: asymptotic stability persistence along analytic periodic branches.
- `PaperLib/Analysis/ODE/PeriodicStability/LyapunovSystem.lean`: Malkin–Lyapunov theorem (`2λ ∉ ℤ`) for nonautonomous perturbed planar Hamiltonian systems.
- `PaperLib/Analysis/ODE/PeriodicStability/DuffingStability.lean`: Torres–Njoku–Omari damped Duffing periodic-solution existence and stability theorem.
- `PaperLib/Analysis/ODE/PeriodicStability/FastAveraging.lean`: commensurable Bogolyubov near-identity corrector and `O(1/k)` derivative bounds.
- `PaperLib/Analysis/ODE/PeriodicStability/PeriodicTubeFlow.lean`: Hurwitz Schur–Cohn criteria, matrix Dyson Grönwall bounds, smooth periodic tube cutoff, and variational flow derivatives.
- `PaperLib/Analysis/ODE/PeriodicStability/BogolyubovRectification.lean`: Bogolyubov rectification vector field and quantitative `O(1/k)` estimates.
- `PaperLib/Analysis/ODE/PeriodicStability/BogolyubovAveraging.lean`: commensurable Bogolyubov averaging persistence and asymptotic stability theorem (`ODE.exists_asymptoticallyStable_periodic_sol_of_fastOscAveraging`).
