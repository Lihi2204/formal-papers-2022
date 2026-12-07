# Observer Design for the State Estimation of Epidemic Processes (`arXiv:2207.11977v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Muhammad Umar B. Niazi and Karl Henrik Johansson's paper on nonlinear observer design for deterministic compartmental and networked epidemic models.

## Formalization Notes

Six statement discrepancies observed during formalization of `arXiv:2207.11977v1` are recorded in `## Formalization Notes` together with compiling Lean counterexamples and amended statements.

The following discrepancies were identified while formalizing the compiled source `arXiv-CDC22-25Jul22.tex` (*Observer Design for the State Estimation of Epidemic Processes*, `arXiv:2207.11977v1`, `v1` dated 2022-07-25) in Lean 4. Every entry below cites active compiled TeX strictly prior to `\end{document}`, provides a compiling Lean counterexample satisfying the paper's standing assumptions, and gives the sharp amended statement proved in Lean.

---

### 1. Lipschitz Constant Formula Differentiating with Respect to `x` Rather Than `z = H x`

- **Source location**: `arXiv:2207.11977v1`, Section 2.1, eqs. (2)–(3) (`\label{eq:lipschitz}`, `arXiv-CDC22-25Jul22.tex`, lines 154–160).
- **Note**: Eq. (2) states the Lipschitz bound
  $$\|f(Hx) - f(H\hat{x})\| \le \ell \|H(x - \hat{x})\| \quad \forall x, \hat{x} \in \mathcal{X},$$
  while eq. (3) writes the formula
  $$\ell = \sup_{x \in \mathcal{X}} \sigma_{\max}\!\left(\frac{\partial f}{\partial x}(Hx)\right).$$
  Differentiating the composite map $x \mapsto f(Hx)$ with respect to $x$ (instead of differentiating $z \mapsto f(z)$ with respect to $z = Hx$, and assuming convexity of $H(\mathcal{X})$) yields $\mathbf{D}_x(f(Hx)) = \mathbf{D}f(Hx) H$, which scales the norm by $H$ and can strictly underestimate the Lipschitz constant $\ell$ required by eq. (2).
- **Lean counterexample**:
  - `erratum_lipschitz_compute_jacobian_wrt_x_counterexample` (`Papers/arxiv_2207_11977/SystemObservability.lean`) and its compact-convex strengthening `erratum_lipschitz_compute_jacobian_wrt_x_bounded_counterexample` (`Papers/arxiv_2207_11977/SidartheV.lean`) take $X = [-1, 1]^2$, $H = \frac{1}{2} I_2$, and the polynomial (linear) map $f(z) = 2z$. Then $\mathbf{D}_x(f(Hx)) = I_2$ has $\sup_{x \in X} \sigma_{\max}(\mathbf{D}_x(f(Hx))) = 1$, yet $\|f(Hx) - f(H\hat{x})\| = 2\|H(x - \hat{x})\|$, violating eq. (2) at $\ell = 1$.
- **Amended formalization**: `isLipschitzOn_of_jacobian_bound` (`SystemObservability.lean`) proves eq. (2) with $\ell = \sup_{z \in H(\mathcal{X})} \|\mathbf{D}f(z)\|$ whenever $H(\mathcal{X})$ is convex and $z \mapsto f(z)$ is differentiable with bounded Fréchet derivative on $H(\mathcal{X})$.

---

### 2. Non-Innovation Local and Generalized Lipschitz Hypotheses in Sections 4.2 and 5.2

- **Source location**: `arXiv:2207.11977v1`, Section 4.2, eqs. (2)→(13) (`\label{eq:lipschitz}`, `arXiv-CDC22-25Jul22.tex`, lines 372–375), and Section 5.2, Theorem 3, eq. (22) (`\label{eq:ari2}`, lines 590–603), referencing eq. (21) (`\label{eq:genLipschitz}`, lines 565–567) and Lemma 2 (`\label{lemma_genLip}`, lines 570–586).
- **Note**: In Section 4.2 (lines 372–375), the text derives the innovation-shifted Lipschitz bound eq. (13) from the local Lipschitz condition eq. (2) on $\mathcal{X}$; similarly, whereas Theorem 1 explicitly assumes eq. (13), Theorem 3 assumes only the non-innovation generalized Lipschitz condition eq. (21),
  $$\|f(Hx) - f(H\hat{x})\|_V \le \|H(x - \hat{x})\|_W \quad \forall x, \hat{x} \in \mathcal{X},$$
  and invokes Lemma 2 directly inside the Lyapunov derivative eq. (18). However, both the Arcak–Kokotović observer eq. (12) and the proposed observer eq. (14) / error ODE eq. (16) evaluate $f$ at $v = H\hat{x} + K(y - C\hat{x}) = H\hat{x} + KC(x - \hat{x})$ rather than at $H\hat{x}$, which can leave $H(\mathcal{X})$ even when both $x(t)$ and $\hat{x}(t)$ remain inside a compact domain $\mathcal{X}$ where eq. (2) and eq. (21) hold.
- **Lean counterexamples**:
  - `erratum_lipschitz_not_innovation_lipschitz` (`Papers/arxiv_2207_11977/ObserverArchitectures.lean`) takes $\mathcal{X} = [-1, 1]^2$, $H = I_2$, $C = [1 \; 0]$, $K = [0, -9]^\top$, and $f(z) = [0.01\, z_2^3]$. Then `IsLipschitzOn H f X (3 / 100)` holds on $\mathcal{X}$, yet at $x = (0, 0) \in \mathcal{X}$ and $\hat{x} = (1, 1) \in \mathcal{X}$ (with $v = (1, 10)$), $\|f(Hx) - f(v)\| = 10 > \frac{3}{100}\sqrt{101} = \frac{3}{100}\|(H - KC)(x - \hat{x})\|$, violating eq. (13) (`IsInnovationLipschitz`).
  - `erratum_thm3_local_genLipschitz_counterexample` (`Papers/arxiv_2207_11977/RiccatiLMI.lean`), paired with `erratum_thm3_counterexample_isGloballyObservable` (`Papers/arxiv_2207_11977/SidartheV.lean`), embeds the same $(H, C, K, f)$ into
    $$A = \begin{bmatrix} -1 & 1 \\ 0 & -10 \end{bmatrix}, \quad G = \begin{bmatrix} 0 \\ 1 \end{bmatrix}, \quad V = 1, \quad W = 0.01\, I_2, \quad P = \mathrm{diag}(10, 1), \quad J = L = 0.$$
    This polynomial system is globally observable (`IsGloballyObservable`), trajectory detectable (`IsTrajectoryDetectable`), Hurwitz stable ($A$ is Hurwitz), satisfies `IsGeneralizedLipschitzOn H f X V W` on $\mathcal{X}$, and satisfies the strict generalized ARI eq. (22). Yet the constant trajectories $x(t) \equiv (0, 0) \in \mathcal{X}$ and $\hat{x}(t) \equiv (1, 1) \in \mathcal{X}$ satisfy the plant and proposed-observer equations while $\|x(t) - \hat{x}(t)\| = \sqrt{2} \not\to 0$.
- **Amended formalization**: Assuming global Lipschitzness on $\mathbb{R}^k$ (`isInnovationLipschitz_of_global_lipschitz` in `ObserverArchitectures.lean`) or directly assuming the innovation-shifted bounds `IsInnovationLipschitz` / `IsInnovationGeneralizedLipschitz` yields uniform exponential error decay (`ari1_exp_decay`, `ari2_exp_decay`) and asymptotic convergence (`ari1_tendsto_zero`, `ari2_tendsto_zero`) in `RiccatiLMI.lean`.

---

### 3. PBH Detectability Vector Domain and Singular-Filter Assignability of `M = A - L C A - J C`

- **Source location**: `arXiv:2207.11977v1`, Section 3 (`\label{sec_problem}`, line 241) and Section 5 (`\label{sec_observer}`, line 404).
- **Statement discrepancies**:
  - *(a) Singular filter $I - LC$*: Section 5 states that $J$ can always be chosen so that $M = A - LCA - JC = (I - LC)A - JC$ is Hurwitz whenever $(A, C)$ is a detectable pair. That requires $I - LC$ to be invertible; if $I - LC$ is singular, $(A, C)$ can be observable and detectable while $(I - LC)A - JC$ fails to be Hurwitz for every gain matrix $J$.
  - *(b) Real vs. complex eigenvectors*: Section 3 defines detectability of $(A, C)$ by quantifying only over real vectors $v \in \mathbb{R}^{n_x}$ satisfying $Av = \lambda v$ and $Cv = 0$ for $\lambda \in \mathbb{C}$. When $A$ has complex-conjugate eigenvalues with $\mathrm{Re}(\lambda) \ge 0$, no real nonzero vector satisfies $Av = \lambda v$, so the real-vector test can hold vacuously on an undetectable pair.
- **Lean counterexamples**:
  - `erratum_assignability_singular_filter_counterexample` (`Papers/arxiv_2207_11977/SystemObservability.lean`): for $A = \bigl[\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\bigr]$, $C = [1 \; 0]$, $L = [1 \; 0]^\top$, the pair $(A, C)$ is observable and detectable, yet $I - LC$ is singular and $(I - LC)A - JC$ has eigenvalue $0$ for every $J$.
  - `erratum_real_eigenvector_detectability_counterexample` (`Papers/arxiv_2207_11977/SystemObservability.lean`): for $A = \bigl[\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr]$ and $C = 0$, the real-vector PBH condition holds vacuously for all $\lambda \in \mathbb{C}$ and $v \in \mathbb{R}^2 \setminus \{0\}$, yet $(A, C)$ fails complex PBH detectability (eigenvalue $\lambda = i$) and $A - JC$ is not Hurwitz for any $J$.
- **Amended formalization**: `IsHurwitzDetectable` quantifies over complex eigenvectors $v \in \mathbb{C}^{\iota_x} \setminus \{0\}$, and `isHurwitzDetectable_one_sub_mul_of_isUnit` (`SystemObservability.lean`) proves that detectability of $(A, C)$ is preserved for $((I - LC)A, C)$ whenever $I - LC$ is invertible (equivalently, $I - CL$ is invertible by `isUnit_one_sub_mul_iff`).

---

### 4. Jacobian Matrix Entry in the Vector-Valued Mean Value Theorem Counterexample

- **Source location**: `arXiv:2207.11977v1`, Section 4.1.2 (`arXiv-CDC22-25Jul22.tex`, lines 330–333).
- **Note**: For $f(Hx) = [\cos(x_1), \sin(x_1)]^\top$ (with $H = I_2$), the text writes the Jacobian as
  $$\mathbf{D}f(Hc) = \begin{bmatrix} -\sin(c_1) & 0 \\ 0 & \cos(c_1) \end{bmatrix},$$
  placing $\cos(c_1) = \frac{\partial}{\partial x_1}\sin(x_1)$ in entry $(2, 2)$ rather than entry $(2, 1)$. With that printed matrix, at $x = (2\pi, 0)$ and $\hat{x} = (0, 0)$ one obtains $\mathbf{D}f_{\text{printed}}(Hc)(Hx - H\hat{x}) = [-2\pi \sin(c_1), 0]^\top$, which vanishes at $c_1 = 0$, contradicting the paper's claim that the right-hand side is nonzero for every $c \in \mathbb{R}^2$. The intended true Jacobian $\bigl[\begin{smallmatrix} -\sin(c_1) & 0 \\ \cos(c_1) & 0 \end{smallmatrix}\bigr]$ does give $[-2\pi\sin(c_1), 2\pi\cos(c_1)]^\top \neq 0$ for all $c \in \mathbb{R}^2$.
- **Counterexample and formalization**:
  - `erratum_mvt_printed_jacobian_vanishes` (`Papers/arxiv_2207_11977/ObserverArchitectures.lean`) proves `mvtPrintedJacobian 0 *ᵥ ![2 * Real.pi, 0] = 0` and `mvtPrintedJacobian 0 ≠ mvtTrueJacobian 0`.
  - `hasFDerivAt_mvtTestF` and `mvt_extended_counterexample` (`ObserverArchitectures.lean`) verify the true Fréchet derivative `mvtTrueJacobian` and confirm that the intended extended-MVT counterexample holds for all $c \in \mathbb{R}^2$.

---

### 5. Lipschitz Constant of the SIDARTHE-V Nonlinearity on `[0, 1]⁹`

- **Source location**: `arXiv:2207.11977v1`, Section 6 (`\label{sec_simulation}`, `arXiv-CDC22-25Jul22.tex`, lines 768 and 791).
- **Note**: Section 6 specifies the state space as $\mathcal{X} = [0, 1]^9$ and states that the Lipschitz constant eq. (3) of $f(Hx) = [\mathtt{SI}, \mathtt{SD}, \mathtt{SA}, \mathtt{SR}]^\top$ with $H = [I_5 \;\; 0_{5\times 4}]$ is $\ell = 1$. On the hypercube $[0, 1]^9$, $\ell = 1$ does not hold: its sharp Lipschitz constant is $\ell = \sqrt{5}$. (The bound $\ell = 1$ does hold on the positively invariant probability simplex $\Delta^9 = \{x \in [0, 1]^9 : \sum_{i=1}^9 x_i = 1\}$.)
- **Lean counterexample**:
  - `erratum_sidartheVF_not_lipschitzOne_on_boxCube` (`Papers/arxiv_2207_11977/SidartheVConstruction.lean`) and `sidartheV_not_isLipschitzOn_boxCube_one` (`Papers/arxiv_2207_11977/SidartheV.lean`) exhibit $x = (1, 1, 1, 1, 1, 0, 0, 0, 0) \in [0, 1]^9$ and $\hat{x} = (0, 1, 1, 1, 1, 0, 0, 0, 0) \in [0, 1]^9$, giving $\|f(Hx) - f(H\hat{x})\| = 2 > 1 = \|H(x - \hat{x})\|$.
- **Amended formalization**:
  - `sidartheVF_lipschitzOn_massSimplex` proves $\ell = 1$ on $\Delta^9$, and `sidartheVRhs_mem_massSimplex_of_sol` proves that $\Delta^9$ is positively invariant under the SIDARTHE-V ODE.
  - `sidartheVF_lipschitzOn_boxCube` proves the sharp bound $\ell = \sqrt{5}$ on $[0, 1]^9$.
  - `neg_sidartheVAriMatrix_five_posDef` (`SidartheVConstruction.lean`) and `sidartheV_standardAri_sqrt5_posDef` / `sidartheV_standardLmi_sqrt5_feasible` (`SidartheV.lean`) certify that the paper's published matrices $(J, L, K)$ remain strictly feasible for the standard ARI and LMIs even at the larger constant $\ell = \sqrt{5}$ (with diagonal Lyapunov weight $P_5 = \mathrm{diag}(2,2,2,2,2,2,1,2,2)$).

---

### 6. Quantifier Order in the Tunable-Observer Observability Claim

- **Source location**: `arXiv:2207.11977v1`, Section 2.3 (`\label{subsec_obsdet}`, `arXiv-CDC22-25Jul22.tex`, lines 218–221).
- **Note**: Section 2.3 states that observability of eq. (1) is a necessary condition for the existence of a *tunable observer*, defining an observer eq. (5) to be tunable if $\phi, \psi$ can be designed such that for any $\varepsilon > 0$ there exists $T > 0$ ensuring $\|x(t) - \hat{x}(t)\| \le \varepsilon$ for all $t \ge T$. Under that quantifier order (`IsTunableObserver`), every asymptotic observer is tunable (`isTunableObserver_of_isAsymptoticObserver`), and even allowing $(\phi, \psi)$ and a trajectory-uniform $T(\varepsilon) > 0$ to depend on $\varepsilon$ still only requires detectability rather than observability. Necessity of observability holds under *prescribed-time* tunability (`HasPrescribedTimeTunableObserver`), where both the convergence time $T > 0$ and the tolerance $\varepsilon > 0$ are quantified before the choice of $(\phi, \psi)$.
- **Lean counterexample**:
  - `erratum_tunable_observer_not_observable_counterexample` (`Papers/arxiv_2207_11977/SystemObservability.lean`) exhibits the 1-dimensional Hurwitz-stable, trajectory-detectable, linear system $A = [-1]$, $G = 0$, $H = 0$, $C = [0]$, $f = 0$ on $\mathcal{X} = [-1, 1]$. The observers $(\phi_1(z, y) = -z, \psi_1(z, y) = z)$ and $(\phi_0(z, y) = 0, \psi_0(z, y) = 0)$ both satisfy `IsAsymptoticObserver` and `IsTunableObserver` (and $(\phi_0, \psi_0)$ gives a trajectory-uniform time $T(\varepsilon) > 0$ for each $\varepsilon > 0$), yet the system violates both `IsGloballyObservable` and `IsLocallyObservable`.
- **Amended formalization**: `HasPrescribedTimeTunableObserver` and `isGloballyObservable_of_hasPrescribedTimeTunableObserver` (`SystemObservability.lean`) prove that prescribed-time tunability ($\forall T > 0, \forall \varepsilon > 0, \exists \iota_z, \phi, \psi, \dots$) implies `IsGloballyObservable`, and `hasPrescribedTimeTunableObserver_fullOutput_nonvacuity` verifies inhabitation on the full-output system $C = I_1$.

## Source & Attribution

- **Title**: *Observer Design for the State Estimation of Epidemic Processes*
- **Author(s)**: Muhammad Umar B. Niazi, Karl Henrik Johansson
- **Copyright**: Copyright © 2022 Muhammad Umar B. Niazi, Karl Henrik Johansson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.11977 (`arXiv:2207.11977v1`, `v1` submitted 2022-07-25); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: Formalized against active compiled LaTeX in `arXiv-CDC22-25Jul22.tex` (`arXiv:2207.11977v1`, strictly prior to `\end{document}` and excluding commented-out draft passages).
- **General Hurwitz assignability (Sections 3 & 5)**: Detectability preservation under an invertible filter matrix `I - L C` (`isHurwitzDetectable_one_sub_mul_of_isUnit`) and Lyapunov dissipation sufficiency (`isHurwitzStable_of_lyapunov_dissipation`) are formalized in full generality, and Hurwitz stability of `M = A - L C A - J C` is explicitly certified on the SIDARTHE-V model (`sidartheVM_isHurwitzStable`), rather than constructing a general pole-placement algorithm for arbitrary detectable pairs `(A, C)`. Moreover, when `I - L C` is singular, detectability of `(A, C)` alone does not guarantee that `M` can be made Hurwitz (`erratum_assignability_singular_filter_counterexample`).
- **SIDARTHE-V Lipschitz constant & convergence domain (Section 6)**: On the unit probability simplex `Δ⁹` (`ODE.massSimplex (Fin 9) 1`), the bilinear map `f(H x) = [S·I, S·D, S·A, S·R]ᵀ` has Lipschitz constant `1`, whereas on `[0, 1]⁹` its sharp Lipschitz constant is `√5`. Because the un-clamped quadratic map does not satisfy global innovation-Lipschitz bounds over arbitrary `xhat ∈ ℝ⁹`, noise-free observer convergence is formalized in three complementary ways:
  1. **Unconditional local basin on the simplex**: exponential error decay for any initial estimation error `‖x(0) - x̂(0)‖ ≤ 1/2` (`sidartheV_observer_exp_decay_on_simplex_ball`, `sidartheV_observer_tendsto_zero_on_simplex_ball`), with a concrete nontrivial joint witness (`sidartheV_joint_observer_nonvacuity`);
  2. **Innovation-trajectory bounds**: exponential decay on `Δ⁹` whenever `‖v(t)‖ ≤ 1` (`sidartheV_observer_exp_decay_of_norm_v_le_one`) and on `[0, 1]⁹` whenever `v(t) ∈ [-1, 1]⁵` (`sidartheV_observer_exp_decay_of_v_mem_boxCube`);
  3. **Globally Lipschitz clamped realization**: `sidartheVFClamped`, which agrees with `sidartheVF` everywhere on `[0, 1]⁹` and satisfies global `IsInnovationLipschitz` at `ℓ = √5` (`sidartheVFClamped_isInnovationLipschitz`, `sidartheV_clamped_ari1_joint_nonvacuity`).
- **Omitted empirical plots (Section 6, Figures 1–2)**: The simulated noisy-measurement plots (`sidarthe-v_estimation.eps`, `sidarthe-v_error.eps`, absent from the staged source directory) are empirical illustrations rather than formal theorems and are omitted.

## Section-to-Module Map

| Source Section | Key Equations / Results | Lean Module | Main Declarations |
|:--- |:--- |:--- |:--- |
| Section 2.1 | Nonlinear plant eqs. (1)–(3), networked SIS | `SystemObservability.lean` | `plantRhs`, `IsPlantTrajectory`, `IsLipschitzOn`, `isLipschitzOn_of_jacobian_bound`, `networkedSisA`, `networkedSisF`, `plantRhs_networkedSis_eq` |
| Sections 2.2–2.3, 3 | Identifiability, observability, detectability, general observers eqs. (4)–(6), prescribed-time tunability | `SystemObservability.lean` | `IsParameterIdentifiable`, `IsGloballyObservable`, `IsLocallyObservable`, `IsTrajectoryDetectable`, `IsAsymptoticObserver`, `IsTunableObserver`, `HasPrescribedTimeTunableObserver`, `isTrajectoryDetectable_of_exists_asymptoticObserver`, `isTunableObserver_of_isAsymptoticObserver`, `isGloballyObservable_of_hasPrescribedTimeTunableObserver`, `IsHurwitzDetectable`, `isHurwitzDetectable_one_sub_mul_of_isUnit`, `isHurwitzStable_of_lyapunov_dissipation` |
| Section 4 | Luenberger-like observer, MVT counterexample, OSL/QIB, Arcak–Kokotović eqs. (7)–(13) | `ObserverArchitectures.lean` | `IsLuenbergerObserverTrajectory`, `hasDerivWithinAt_luenberger_error`, `mvtTestF`, `mvt_extended_counterexample`, `IsOneSidedLipschitz`, `IsQuadraticallyInnerBounded`, `isOneSidedLipschitz_of_isLipschitz`, `isQuadraticallyInnerBounded_of_isLipschitz`, `IsArcakKokotovicObserverTrajectory`, `hasDerivWithinAt_arcakKokotovic_error`, `innovation_lipschitz_of_global_lipschitz`, `erratum_lipschitz_not_innovation_lipschitz` |
| Section 5 (intro) | Proposed observer and error ODE eqs. (14)–(16) | `ObserverArchitectures.lean` | `proposedM`, `proposedN`, `IsProposedObserverTrajectory`, `hasDerivWithinAt_proposed_error`, `IsInnovationLipschitz`, `isInnovationLipschitz_of_global_lipschitz` |
| Section 5.1 | Theorem 1 ARI eq. (17), Corollary 1.1 LMIs eqs. (19a)–(19b) | `RiccatiLMI.lean` | `standardAriMatrix`, `standardLmiBlock₁`, `standardLmiBlock₂`, `ari1_exp_decay`, `ari1_tendsto_zero`, `standardAri_of_standardLmi`, `standardAri_iff_standardLmi` |
| Section 5.2 | Generalized Lipschitz eq. (21), Lemma 2, Theorem 3 ARI eq. (22), Corollary 3.1 LMIs eqs. (23a)–(23b) | `RiccatiLMI.lean` | `IsGeneralizedLipschitzOn`, `IsInnovationGeneralizedLipschitz`, `lemma_genLip`, `genAriMatrix`, `genLmiBlock₁`, `genLmiBlock₂`, `ari2_exp_decay`, `ari2_tendsto_zero`, `genAri_of_genLmi`, `genAri_iff_genLmi`, `genAriMatrix_one_sq_eq_standardAriMatrix` |
| Section 6 (model & certificates) | SIDARTHE-V ODE eq. (24), parameters, gains `(J, L, K)`, simplex invariance, ARI certificates | `SidartheVConstruction.lean` | `sidartheVA`, `sidartheVG`, `sidartheVH`, `sidartheVC`, `sidartheVJ`, `sidartheVL`, `sidartheVK`, `sidartheVF`, `sidartheVRhs`, `sidartheVRhs_mem_massSimplex_of_sol`, `existsUnique_sidartheV_simplex_sol_on_Icc`, `sidartheVF_lipschitzOn_massSimplex`, `sidartheVF_lipschitzOn_boxCube`, `neg_sidartheVAriMatrix_one_posDef`, `neg_sidartheVAriMatrix_five_posDef` |
| Section 6 (integration) | Observability, Hurwitz stability, LMI feasibility, SIDARTHE-V convergence & non-vacuity | `SidartheV.lean` | `sidartheVA_sidartheVC_isObservable`, `sidartheVA_sidartheVC_isHurwitzDetectable`, `sidartheVM_isHurwitzStable`, `sidartheV_standardLmi_one_feasible`, `sidartheV_standardLmi_sqrt5_feasible`, `sidartheV_observer_exp_decay_on_simplex_ball`, `sidartheV_joint_observer_nonvacuity`, `sidartheVFClamped`, `sidartheV_clamped_ari1_joint_nonvacuity` |
