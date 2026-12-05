# Linear Quantum Systems: A Tutorial (`arXiv:2205.04080v1`)

Lean 4 formalization of Guofeng Zhang and Zhiyuan Dong, *"Linear quantum systems: a tutorial"*,
`arXiv:2205.04080v1`, exported via `Papers/arxiv-2205.04080.lean` inside
`namespace Papers.arxiv_2205_04080` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source
`ZD22_ARC_may25.tex` of Guofeng Zhang and Zhiyuan Dong, *"Linear quantum systems: a tutorial"*,
`arXiv:2205.04080v1` (https://arxiv.org/abs/2205.04080), together with the corresponding Lean 4
counterexamples and amended theorems in `namespace Papers.arxiv_2205_04080`.

---

### 1. Scattering-Matrix Factor $S^\#$ in the Impulse Response Block Form

- **Source location**: Section 2, Eq. `(eq:impulse)` (`ZD22_ARC_may25.tex`, line 902,
  `arXiv:2205.04080v1`), relative to Eqs. `(eq:gg)` (line 872) and `(eq:io)` (lines 880–898).
- **Note**: Eq. `(eq:gg)` defines the regular part ($t \ge 0$) of the impulse response as
  $g_G(t) = \mathcal{C} e^{\mathcal{A} t} \mathcal{B} = -\mathcal{C} e^{\mathcal{A} t}
  \mathcal{C}^\flat \mathcal{D}$ with $\mathcal{D} = \Delta(S, 0) = \mathrm{diag}(S, S^\#)$.
  In Eq. `(eq:io)`, the $(1,1)$ kernel $g_{G^-}(t)$ includes right-multiplication by $S$, whereas
  the $(1,2)$ kernel $g_{G^+}(t)$ omits right-multiplication by $S^\#$. Consequently, for a general
  unitary scattering matrix $S$, $g_G(t) = \Delta(g_{G^-}(t), g_{G^+}(t) S^\#)$, which differs from
  Eq. `(eq:impulse)`, $g_G(t) = \Delta(g_{G^-}(t), g_{G^+}(t))$, whenever $g_{G^+}(t) S^\# \neq
  g_{G^+}(t)$.
- **Lean counterexample and repair** (`Papers/arxiv-2205.04080/LinearQuantumSystem.lean`):
  - Counterexample: `exists_impulseResponseReg_ne_doubledUp_impulseResponsePlus` constructs a
    Hurwitz-stable 1-mode, 2-channel `BosonicSLH` system with $S = -I_2$ where at $t = 1 > 0$,
    `impulseResponseReg P 1 ≠ doubledUp (impulseResponseMinus P 1) (impulseResponsePlus P 1)`.
  - Amended statements: `impulseResponseReg_eq_doubledUp_gen` proves
    $g_G(t) = \Delta(g_{G^-}(t), g_{G^+}(t) S^\#)$ for arbitrary unitary $S$, and
    `impulseResponseReg_eq_doubledUp` establishes $g_G(t) = \Delta(g_{G^-}(t), g_{G^+}(t))$ under
    $S = I_\kappa$.

---

### 2. Sign of the State-Space Term in the Quadrature Transfer Matrix

- **Source location**: Section 3, Eq. `(tf_uy)` (`ZD22_ARC_may25.tex`, line 1214,
  `arXiv:2205.04080v1`).
- **Note**: Conjugating $\Xi_G[s] = \mathcal{C}(s I - \mathcal{A})^{-1}\mathcal{B} +
  \mathcal{D}$ by the quadrature unitary $V_\kappa$ gives
  $V_\kappa \Xi_G[s] V_\kappa^\dagger = \mathbb{D} + \mathbb{C}(s I - \mathbb{A})^{-1}\mathbb{B} =
  (I - \mathbb{C}(s I - \mathbb{A})^{-1}\mathbb{C}^\sharp)\mathbb{D}$ (since
  $\mathbb{B} = -\mathbb{C}^\sharp \mathbb{D}$). Eq. `(tf_uy)` writes
  $\Xi_{\mathbf{u} \to \mathbf{y}}[s] = \mathbb{D} - \mathbb{C}(s I - \mathbb{A})^{-1}\mathbb{B}$,
  repeating the minus sign already absorbed into $\mathbb{B}$.
- **Lean counterexample and repair** (`Papers/arxiv-2205.04080/ControlConcepts.lean`):
  - Counterexample: `quadTransferMatrix_ne_sub_formula` exhibits a Hurwitz-stable 1-mode passive
    `BosonicSLH` cavity ($\Omega_- = 0, C_- = 1, S = 1$) at $s = 1$ where
    $V_1 \Xi_G[1] V_1^\dagger = \frac{1}{3} I_2 \neq \frac{5}{3} I_2 = \mathbb{D} -
    \mathbb{C}(I_2 - \mathbb{A})^{-1}\mathbb{B}$.
  - Amended statements: `quadratureUnitary_transferMatrix_conjTranspose` proves
    $V_\kappa \Xi_G[s] V_\kappa^\dagger = \mathbb{C}(s I - \mathbb{A})^{-1}\mathbb{B} + \mathbb{D}$,
    and `quadTransferMatrix_realSys_eq_sub_sharpAdjoint` proves its equivalent form
    $\mathbb{D} - \mathbb{C}(s I - \mathbb{A})^{-1}\mathbb{C}^\sharp \mathbb{D}$.

---

### 3. Symplectic Conjugation, Sign, and Normalization in Gaussian Characteristic & Wigner Functions

- **Source location**: Subsection 4.1, Eqs. `(eq:gaussian_chara)`, `(eq:gaussian_chara2)`, and
  `(eq:wigner function)` (`ZD22_ARC_may25.tex`, lines 1274, 1295, and 1309, `arXiv:2205.04080v1`),
  relative to Eqs. `(eq:chara)` (line 1261) and `(eq:wigner function_Gauss)` (line 1313).
- **Discrepancies**:
  1. *Symplectic conjugation*: Under $\chi_\rho(\beta) = \mathrm{Tr}[\rho \exp(\imath \mathbf{x}^\top
     \mathbb{J}_n \beta)]$ and covariance $\mathbb{V}$ of $\mathbf{x}$, the variance of the
     Hermitian generator $\mathbf{x}^\top \mathbb{J}_n \beta = -(\mathbb{J}_n \beta)^\top
     \mathbf{x}$ is $(\mathbb{J}_n \beta)^\top \mathbb{V} (\mathbb{J}_n \beta) = \beta^\top
     (\mathbb{J}_n^\top \mathbb{V} \mathbb{J}_n) \beta$. Eqs. `(eq:gaussian_chara)` and
     `(eq:gaussian_chara2)` write $\beta^\top \mathbb{V} \beta$ and $\breve{\alpha}^\dagger \Pi
     \breve{\alpha}$, which agree with the symplectically conjugated forms on isotropic states
     ($\mathbb{V} = \frac{1}{2} I_{2n}$) but differ on anisotropic squeezed Gaussian states.
  2. *Mean-term phase sign*: Eq. `(eq:gaussian_chara)` (line 1274) writes
     $-\imath\mu^\top\mathbb{J}_n\beta$ instead of $+\imath\mu^\top\mathbb{J}_n\beta$ in the linear
     phase factor, opposite to $\mathrm{Tr}[\rho \exp(\imath\mathbf{x}^\top\mathbb{J}_n\beta)]$
     and shifting the inverse symplectic Fourier Wigner peak from $+\mu$ to $-\mu$.
  3. *Wigner Fourier normalization*: Eq. `(eq:wigner function)` (line 1309) writes the prefactor
     $1/\sqrt{(2\pi)^{2n}} = (2\pi)^{-n}$ instead of $(2\pi)^{-2n}$, yielding $2\pi \cdot
     W_\rho(w)$ ($2$ instead of $1/\pi$ at the single-mode vacuum).
- **Lean counterexamples and repairs** (`Papers/arxiv-2205.04080/GaussianStates.lean`):
  - Counterexamples: `squeezedCovFin1_quadForm_ne_symplecticConj` constructs the pure single-mode
    squeezed covariance $\mathbb{V} = \mathrm{diag}(2, 1/8)$ (`IsGaussianCov squeezedCovFin1`,
    $\det \mathbb{V} = 1/4$) and $\beta = [0, 1]^\top$, showing
    $\beta^\top \mathbb{V} \beta = 1/8 \neq 2 = (\mathbb{J}_1 \beta)^\top \mathbb{V} (\mathbb{J}_1
    \beta)$; `fockPureChar_coherentState_ne_gaussianCharPaper_fin1` refutes the
    $-\imath\mu^\top\mathbb{J}_1\beta$ sign on the Fock coherent state $|1\rangle$;
    `wignerIntegralRep_gaussianCharPhasePaper_ne_gaussianWigner` shows the sign flip shifts the
    Wigner peak from $+\mu$ to $-\mu$; and `wignerIntegralRepPaper_vacuum_ne_gaussianWigner` shows
    the $(2\pi)^{-n}$ prefactor evaluates to $2 \neq 1/\pi$ at vacuum.
  - Amended statements: `gaussianCharPaper_eq_gaussianCharComplex`,
    `fockPureChar_coherentState_eq_gaussianChar`, `wignerIntegralRep_gaussianChar_eq_gaussianWigner`,
    and `inner_vacuum_modeDisplacement`.

---

### 4. Exponent Factor in the Single-Mode Vacuum Wigner Function (Example 4.1)

- **Source location**: Subsection 4.1, Example 4.1 (`ZD22_ARC_may25.tex`, line 1354,
  `arXiv:2205.04080v1`).
- **Note**: Substituting $n = 1$, $\mu = 0$, and $\mathbb{V} = \frac{1}{2} I_2$
  ($\det \mathbb{V} = 1/4$, $\mathbb{V}^{-1} = 2 I_2$) into Eq. `(eq:wigner function_Gauss)` (line
  1313) yields $W_\rho(w) = \frac{1}{\pi}\exp(-\frac{1}{2} w^\top (2 I_2) w) = \frac{1}{\pi}
  \exp(-w^\top w)$, whereas line 1354 omits the factor of $2$ from $\mathbb{V}^{-1}$ and writes
  $\frac{1}{\pi}\exp(-\frac{1}{2} w^\top w)$.
- **Lean counterexample and repair** (`Papers/arxiv-2205.04080/GaussianStates.lean`):
  - Counterexample: `gaussianWigner_vacuum_fin1_ne_half_exp` shows at $w = [1, 0]^\top$ that
    `gaussianWigner 0 (vacuumCov (Fin 1)) w ≠ (1 / Real.pi) * Real.exp (-(1 / 2) * (w ⬝ᵥ w))`.
  - Amended statement: `gaussianWigner_vacuum_fin1` proves
    `gaussianWigner 0 (vacuumCov (Fin 1)) w = (1 / Real.pi) * Real.exp (-(w ⬝ᵥ w))` for all
    $w \in \mathbb{R}^2$.

---

### 5. Hermitian Matrix Ordering for the Alternative Vacuum Covariance $\Sigma$

- **Source location**: Subsection 4.1 (`ZD22_ARC_may25.tex`, lines 1432 and 1436,
  `arXiv:2205.04080v1`).
- **Note**: For the vacuum state $\Sigma_{\mathrm{vac}} = \mathrm{diag}(I_n, 0_n)$, lines
  1432 and 1436 write $\frac{1}{2}\Sigma \ge \frac{\imath}{2} J_n$ and state that
  $\frac{1}{2}\Sigma \ge -\frac{\imath}{2} J_n$ fails. Because $J_n = \mathrm{diag}(I_n, -I_n)$ is
  real diagonal, $\pm \frac{\imath}{2} J_n$ is skew-Hermitian rather than Hermitian (unlike
  $\pm \frac{\imath}{2}\mathbb{J}_n$ in the real quadrature domain); against the Hermitian complex
  uncertainty bound $\pm \frac{1}{2} J_n$ of Eq. `(eq:apr20_temp1)` (line 1304),
  $\frac{1}{2}\Sigma_{\mathrm{vac}} - \frac{1}{2} J_n = \mathrm{diag}(0_n, \frac{1}{2} I_n) \succeq
  0$ holds while $\frac{1}{2}\Sigma_{\mathrm{vac}} + \frac{1}{2} J_n = \mathrm{diag}(I_n,
  -\frac{1}{2} I_n) \not\succeq 0$ fails.
- **Lean counterexamples and repair** (`Papers/arxiv-2205.04080/GaussianStates.lean`):
  - Counterexamples: `not_isHermitian_half_I_jDiag_fin1` proves $\frac{\imath}{2} J_1$ is not
    Hermitian, and `not_posSemidef_half_altBosonicCov_vacuum_add_fin1` proves
    $\frac{1}{2}\Sigma_{\mathrm{vac}} + \frac{1}{2} J_1$ is not positive semidefinite.
  - Amended statement: `posSemidef_half_altBosonicCov_vacuum_sub` proves
    $\frac{1}{2}\Sigma_{\mathrm{vac}} - \frac{1}{2} J_\iota \succeq 0$ in arbitrary finite mode
    dimension.

---

### 6. Quadrature $\sqrt{2}$ Normalization, Single-Mode Filter Drift, and Initial Covariance (Section 5)

- **Source location**: Subsections 5.1–5.3, Theorem 5.1
  (`ZD22_ARC_may25.tex`, lines 1617, 1692, 1705, 1795, and 1864–1895), Eqs. `(eq:ex_q_c)` and
  `(eq:ex_p_c)` (lines 1929–1938), Eqs. `(eq:Ex_V1)`–`(eq:Ex_V3)` (lines 1948–1954), and the vacuum
  initial covariance statement (lines 1925 and 1958), `arXiv:2205.04080v1`.
- **Discrepancies**:
  1. *Quadrature $\sqrt{2}$ normalization in the Kalman gain and Riccati equation*: With
     $\mathbf{Q}_{\mathrm{out}} = (\mathbf{B}_{\mathrm{out}} + \mathbf{B}_{\mathrm{out}}^\#) /
     \sqrt{2}$, the quadratic variation is $d\mathbf{Q}_{\mathrm{out}} d\mathbf{Q}_{\mathrm{out}}^\top
     = \frac{1}{2} I_m\,dt$, so the unit-variance innovation is $d\tilde{\nu} = \sqrt{2}\,d\nu_q$.
     Moreover, from $\mathbb{C}_1 = [I_m\; 0_m] V_m [\Lambda; \Lambda^\#] = \frac{1}{\sqrt{2}}
     (\Lambda + \Lambda^\#)$ one has $\Lambda^\top + \Lambda^\dagger = \sqrt{2}\,\mathbb{C}_1^\top$,
     while $M = \frac{1}{\sqrt{2}}\mathbb{B}[I_m; 0_m]$ retains the $\frac{1}{\sqrt{2}}$ factor.
     Omitting the $\sqrt{2}$ factor on $V_t \mathbb{C}_1^\top$ in Eq. `(dec19-17)` and Theorem 5.1
     produces the Riccati quadratic term $-(V_t \mathbb{C}_1^\top + M)(V_t \mathbb{C}_1^\top + M)^\top$,
     under which the vacuum covariance $V_{\mathrm{vac}} = \frac{1}{2} I_2$ is not stationary for a
     passive undriven vacuum cavity.
  2. *Single-mode conditional mean SDEs (`eq:ex_q_c`, `eq:ex_p_c`)*: Lines 1929 and 1935 write
     $-\frac{\sqrt{\kappa}}{2}$ instead of $-\frac{\kappa}{2}$ in the drift terms of $d\pi_t(\mathbf{q})$
     and $d\pi_t(\mathbf{p})$ (while line 1938 switches to $-\frac{\kappa}{2}$ for $\pi_t(\mathbf{p})$,
     creating an internal discrepancy with line 1935), and substituting $d\nu(t) =
     d\mathbf{Q}_{\mathrm{out}}(t) - \sqrt{\kappa}\pi_t(\mathbf{q})\,dt$ in lines 1932 and 1938
     omits the factor $2$ from both $2\sqrt{\kappa}(V_1 - \frac{1}{2})$ and $2\sqrt{\kappa}\,V_2$
     (and omits the extra $2$ in $-\kappa V_1$ vs. $-2\kappa V_1$ and $-\sqrt{\kappa}V_2$ vs.
     $-2\kappa V_2$).
  3. *Single-mode Riccati equations (`eq:Ex_V1`–`eq:Ex_V3`)*: Lines 1948–1954 match the entries of
     the unscaled Riccati formula `paperKalmanRiccatiRHS`, omitting the factor $2$ in the quadratic
     terms ($-2\kappa V_1^2, -2\kappa V_1 V_2, -2\kappa V_2^2$) and altering the linear coefficients
     from $\kappa V_1$ and $0 \cdot V_2$ to $(\sqrt{2} - 1)\kappa V_1$ and $-\kappa(1 - \frac{\sqrt{2}}{2})V_2$.
  4. *Vacuum initial covariance*: Lines 1925 and 1958 initialize the system in the Fock vacuum
     $|0\rangle$ with $V_1(0) = V_3(0) = 1$, whereas under $[\mathbf{q}, \mathbf{p}] = \imath$ the
     vacuum state $|0\rangle$ has quadrature variances $\frac{1}{2}$ ($V_1(0) = V_3(0) = \frac{1}{2}$).
- **Lean counterexamples and repairs** (`Papers/arxiv-2205.04080/KalmanFilter.lean`,
  `Papers/arxiv-2205.04080/SingleModeKalmanFilter.lean`):
  - Counterexamples: `paperKalmanRiccatiRHS_vacuum_ne_zero` (`SingleModeKalmanFilter.lean`,
    using `paperKalmanRiccatiRHS` defined in `KalmanFilter.lean`) shows `paperKalmanRiccatiRHS`
    evaluates to $-(3/4 - \sqrt{2}/2) I_2 \neq 0$ at $\frac{1}{2} I_2$;
    `singleMode_ex_qp_drift_ne_sqrt` (evaluating `paperSingleModeQIncr`,
    `paperSingleModeQExpanded`, `paperSingleModePIncr`, and `paperSingleModePExpanded` at
    $\kappa = 4$) refutes Eqs. `(eq:ex_q_c)`–`(eq:ex_p_c)`;
    `paperKalmanRiccatiRHS_singleMode_entries` and `singleMode_ex_V_riccati_coeffs_ne` verify
    that `(eq:Ex_V1)`–`(eq:Ex_V3)` match `paperKalmanRiccatiRHS` and differ in all three entries
    from `kalmanRiccatiRHS` on the physical squeezed covariance `singleModeCov 1 (1 / 2) 1`; and
    `singleMode_vacuum_init_cov_ne_one` proves on `ModeFock (Fin 1)` that
    `‖modePosOp 0 vac_s‖ ^ 2 = 1 / 2 ≠ 1` and `‖modeMomOp 0 vac_s‖ ^ 2 = 1 / 2 ≠ 1` while both
    `kalmanRiccatiRHS` and `paperKalmanRiccatiRHS` are nonzero at `singleModeCov 1 0 1` ($\kappa > 0$).
  - Amended statements: `belavkin_quadrature_gain_eq_kalmanC1_kalmanM`,
    `errorCov_symmetrized_drift_eq_kalmanRiccatiRHS`, and `sqrt_two_smul_kalmanGain`
    (`KalmanFilter.lean`); `singleModeFilterMeanDiff`, `kalmanFilterMeanDiff_singleModeOscSLH_eq`,
    `kalmanRiccatiRHS_singleMode_entries`, `kalmanRiccatiRHS_singleMode_vacuum_eq_zero`, and
    `singleModeRiccatiIVP_vacuum_const` (`SingleModeKalmanFilter.lean`).

---

### 7. Imaginary-Axis Pole Condition in Proposition 6.1(iv)

- **Source location**: Section 6, Proposition 6.1(iv) (`ZD22_ARC_may25.tex`,
  lines 2015–2016, `arXiv:2205.04080v1`).
- **Note**: Proposition 6.1(iv) states that every uncontrollable/unobservable eigenvalue of
  $\mathbb{A}$ lies on the imaginary axis. On the unobservable subspace $\mathbb{C} v = 0$,
  $\mathbb{A} v = \mathbb{J}_n \mathbb{H} v$; for indefinite symmetric $\mathbb{H}$ (such as a
  decoupled degenerate parametric amplifier), the Hamiltonian matrix $\mathbb{J}_n \mathbb{H}$ has
  quadri-symmetric spectrum (`aeval_neg_charpoly_realJSymp_mul_H_iff`) and can possess nonzero real
  eigenvalues.
- **Lean counterexample and repair** (`Papers/arxiv-2205.04080/ControlConcepts.lean`):
  - Counterexample: `exists_active_uncontrollable_unobservable_real_pole_ne_zero` exhibits a
    decoupled 1-mode `BosonicSLH` system ($\Omega_- = 0, \Omega_+ = \imath, C_- = C_+ = 0$) with an
    uncontrollable/unobservable eigenvector of $\mathbb{A}$ whose eigenvalue has nonzero real part.
  - Amended statements: `re_eq_zero_of_unobservable_eigenpair_of_posSemidef` proves $\mathrm{Re}
    \lambda = 0$ whenever $\mathbb{H} \succeq 0$, and
    `re_eq_zero_of_passive_unobservable_eigenpair` proves $\mathrm{Re}\,\lambda = 0$ for all passive
    `BosonicSLH` systems (without sign assumptions on $\Omega_-$).

---

### 8. Simultaneous Orthogonality and Blockwise Symplecticity in Theorem 6.1

- **Source location**: Subsection 6.1, Theorem 6.1 (`ZD22_ARC_may25.tex`,
  lines 2029–2040, `arXiv:2205.04080v1`).
- **Note**: Theorem 6.1 asserts that every linear quantum system admits a coordinate matrix
  $\mathbb{T}$ that is simultaneously real orthogonal ($\mathbb{T}^\top \mathbb{T} = I_{2n}$) and
  blockwise symplectic, placing $(\mathbb{A}, \mathbb{B}, \mathbb{C})$ into the four-block quantum
  Kalman canonical form. Because $\mathscr{U} = \mathscr{R}^{\perp_\omega}$ is the symplectic
  orthogonal complement of $\mathscr{R}$, when both $n_1 > 0$ and $n_2 > 0$ the reachable and
  unobservable symplectic subblocks need not be Euclidean-orthogonal, preventing any Euclidean-
  orthogonal transformation from achieving the canonical zero-block pattern.
- **Lean counterexample and repair** (`Papers/arxiv-2205.04080/KalmanCanonicalForm.lean`):
  - Counterexample: `kalmanNonOrthogonalSLH` and `not_exists_orthogonal_kalmanCanonicalForm`
    construct a 2-mode, 1-channel `BosonicSLH` system with $n_3 = 0, n_1 = 1, n_2 = 1$ for which no
    real orthogonal matrix $\mathbb{T}$ transforms $(\mathbb{A}, \mathbb{B}, \mathbb{C})$ into
    `IsKalmanForm`.
  - Amended statements: `exists_kalmanCanonicalForm` proves unconditionally that an invertible
    blockwise-symplectic $\mathbb{T}$ (`IsBlockwiseSymplectic T`) placing the system into
    `IsKalmanForm` always exists (and suffices for Theorems 6.2 and 6.3 in
    `KalmanBackActionEvasion.lean`), while `exists_orthogonal_kalmanCanonicalForm_of_dotOrthogonal`
    and `exists_orthogonal_kalmanCanonicalForm_of_le` prove that $\mathbb{T}$ can additionally be
    chosen Euclidean-orthogonal whenever the symplectic complements of $\mathscr{R} \cap
    \mathscr{U}$ in $\mathscr{R}$ and $\mathscr{U}$ are Euclidean-orthogonal (in particular when
    $n_1 = 0$ or $n_2 = 0$).

---

### 9. Coupling Phase Convention in the Opto-Mechanical Linearization (Subsection 6.2)

- **Source location**: Subsection 6.2 (`ZD22_ARC_may25.tex`, line 2304, `arXiv:2205.04080v1`),
  relative to Eqs. `(dec27-1)`–`(dec27-5)` (lines 2291–2346).
- **Note**: Line 2304 writes $G_{j\pm} \triangleq G e^{-\imath\theta_{j\pm}}$ with
  $\theta_{j\pm} \in \mathbb{C}$. Substituting $G_{j\pm} = G e^{-\imath\theta_{j\pm}}$ into Eq.
  `(dec27-1)` reverses the sign of $\theta_{j\pm}$ in the quadrature sine terms of Eqs. `(dec27-2)`–
  `(dec27-4)` (and breaks Hermiticity if $\theta_{j\pm} \notin \mathbb{R}$), whereas real phases
  $\theta_{j\pm} \in \mathbb{R}$ with $G_{j\pm} = G e^{+\imath\theta_{j\pm}}$ yield Eqs.
  `(dec27-2)`–`(dec27-5)` directly.
- **Lean counterexample and repair** (`Papers/arxiv-2205.04080/OptomechanicalExample.lean`):
  - Counterexample: `optoInteractionH_neg_phase_ne_quad` evaluates $G = 1, \theta_{1+} = \pi/2$
    (remaining phases $0$) to show that $G e^{-\imath\theta_{j\pm}}$ disagrees with Eq. `(dec27-2)`.
  - Amended statements: `optoInteractionH_eq_quad`, `optoInteractionH_eq_phi`, and
    `optoInteractionH_eq_zero_phi` establish Eqs. `(dec27-2)`–`(dec27-5)` for real phases under
    $G_{j\pm} = G e^{+\imath\theta_{j\pm}}$.

---

### 10. Multi-Channel Product Single-Photon Scattering in Theorem 7.1

- **Source location**: Subsection 7.2, Theorem 7.1 (`ZD22_ARC_may25.tex`,
  lines 2689–2694, `arXiv:2205.04080v1`).
- **Note**: Theorem 7.1 states that driving an $m$-channel Hurwitz-stable passive linear
  quantum system with the multi-channel product state $|\Psi_\mu\rangle = \bigotimes_{k=1}^m
  |1_{\mu_k}\rangle$ yields the factorized product state $|\Psi_\nu\rangle = \bigotimes_{k=1}^m
  |1_{\nu_k}\rangle$ with $\nu[\imath\omega] = \Xi_{G^-}[\imath\omega]\mu[\imath\omega]$. Under the
  second-quantized scattering unitary $\Gamma(\Xi_{G^-}^\dagger)$, each input channel creation
  operator maps to a linear combination of creation operators across all output channels, producing
  Hong–Ou–Mandel multi-photon bunching rather than a single-photon-per-channel tensor product when
  $m \ge 2$ and $\Xi_{G^-}$ couples channels (consistent with the general $m$-photon tensor
  formulation subsequently developed in Subsection 7.3 Theorem 7.3).
- **Lean counterexample and repair** (`Papers/arxiv-2205.04080/PhotonResponse.lean`):
  - Counterexample: `exists_passive_hurwitz_multiChannelProduct_ne` constructs a passive
    Hurwitz-stable 2-channel 50:50 beamsplitter driven by identical unit-norm wave packets
    $\mu_1 = \mu_2$, where the scattered output state has norm $1$ while $\nu = \Xi_{G^-}\mu$ has
    $\nu_2 = 0$, so $|\Psi_\nu\rangle = 0$.
  - Amended statements: `passiveFockScatter_singlePhotonState` proves exact wave-packet transfer
    $\nu[\imath\omega] = \Xi_{G^-}[\imath\omega]\mu[\imath\omega]$ on single-photon superpositions;
    `passiveFockScatter_multiChannelSinglePhotonProduct` gives the exact $m$-photon Fock output for
    general passive systems; and `passiveFockScatter_multiChannelProduct_of_isDiag` and
    `passiveFockScatter_multiChannelProduct_of_subsingleton` prove factorized product output when
    $\Xi_{G^-}$ is channel-diagonal or $m \le 1$.

---

### 11. Quadrature Scaling, Complex Drive, and Delay Elimination in the Spin–Laser–Membrane Loop (Subsection 8.2)

- **Source location**: Subsection 8.2, Eqs. `(apr3-3)`, `(apr3-6)`–`(apr3-9)`, `(apr3-122)`,
  `(apr3-16)`, and `(apr3-17)` (`ZD22_ARC_may25.tex`, lines 3184, 3241–3305, 3407–3408, and
  3448–3461, `arXiv:2205.04080v1`).
- **Discrepancies**:
  1. *Complex laser amplitude*: In Eq. `(apr3-3)` (line 3184), evaluating the series-product
     Hamiltonian for $\alpha \in \mathbb{C}$ contributes an additional linear term
     $+\mathrm{Im}(\alpha)\sqrt{2\Gamma_s}\,\mathbf{q}_s$ in `H_c` (giving drift
     $-2\,\mathrm{Im}(\alpha)\sqrt{2\Gamma_s}$ in $\mathbf{p}_s$), which vanishes when
     $\alpha \in \mathbb{R}$.
  2. *Cascade quadrature $\sqrt{2}$ scaling and entries*: Applying Eq. `(eq:real_sys_ABCD)`
     ($\mathbb{C} = V_\kappa[\Lambda; \Lambda^\#]$) to $\Lambda_c, \mathbb{H}_c$ in Eq. `(apr3-5)`
     (lines 3241–3305) yields $2\sqrt{\Gamma_s}$ rather than $2\sqrt{2\Gamma_s}$ in $\mathbb{C}_c$,
     $-2\sqrt{\Gamma_s}$ rather than $-2\sqrt{2\Gamma_s}$ in $\mathbb{B}_c$, entry $(1,0) = 0$
     (rather than $(1 - \sqrt{2})\sqrt{\kappa_{\mathrm{ext}}\Gamma_s}$) and entry $(2,3) =
     -2\sqrt{\kappa_{\mathrm{ext}}\Gamma_s}$ (rather than
     $-(1 + \sqrt{2})\sqrt{\kappa_{\mathrm{ext}}\Gamma_s}$) in $\mathbb{A}_c$, and output
     `2 √Γ_s q_s(t - τ)` rather than `2 √(2 Γ_s) q_s(t - τ)` in `(apr3-9)`.
  3. *Membrane and spin delayed-loop eliminations*: Eq. `(apr3-122)` (lines 3407–3408) inherits
     $-4\sqrt{2\Gamma_s\Gamma_m}$ instead of $-4\sqrt{\Gamma_s\Gamma_m}$ and writes
     $\mathbf{q}_{s,\zeta_2}(t)$ instead of $\mathbf{q}_{s,\zeta_1}(t-\tau)$; Eq. `(apr3-16)`
     (line 3449) inherits $2\sin\phi\sqrt{2\Gamma_s}$; and Eq. `(apr3-17)` (lines 3458–3461)
     inherits corresponding $\sqrt{2}$ factors, $-\kappa_{\mathrm{ext}}/2$ vs. $-2\sqrt{\kappa_{\mathrm{ext}}\Gamma_s}$
     scaling, factor-$8$ vs. factor-$4$ on $\sin\phi\,\Gamma_s\,\mathbf{q}_s(t-2\tau)$, and
     $\zeta_3(t)$ vs. $\zeta_1(t-2\tau)$ noise indexing (whereas Remark 8.2 at $\tau = 0$ matches
     the amended equations identically).
- **Lean counterexamples and repairs** (`Papers/arxiv-2205.04080/CoherentFeedback.lean`,
  `Papers/arxiv-2205.04080/HybridFeedbackExample.lean`):
  - Counterexamples: `cascadeBosonicSLH_apr3_6_counterexample` (`CoherentFeedback.lean`),
    `spinLaserCascade_H_alpha_I_ne`, `sec82_cascade_sqrt2_counterexample`,
    `sec82_apr3_122_counterexample`, and `sec82_apr3_17_counterexample`
    (`HybridFeedbackExample.lean`).
  - Amended statements: `spinLaserCascade_H_gen`, `spinLaserCascade_H`,
    `quadC_cascadeBosonicSLH`, `cascadeBosonicSLH_quadDB`, and `quadA_cascadeBosonicSLH`
    (`CoherentFeedback.lean`); `spinLaserCascade_lindbladDrifts_gen`,
    `spinLaserCascade_noise_quadrature_eq`, `sec82_apr3_9_repaired`, `sec82_apr3_122_repaired`,
    `sec82_apr3_16_repaired`, `sec82_apr3_17_elimination`, and
    `sec82_remark82_zeroDelay_consistency` (`HybridFeedbackExample.lean`).

## Source & Attribution

- **Title**: *Linear quantum systems: a tutorial*
- **Author(s)**: Guofeng Zhang, Zhiyuan Dong
- **Copyright**: Copyright © 2022 Guofeng Zhang, Zhiyuan Dong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.04080 (`arXiv:2205.04080v1`); arXiv quant-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All definitions, propositions, lemmas, theorems, remarks, and worked examples in Sections 1–8 of the
compiled source `ZD22_ARC_may25.tex` (`arXiv:2205.04080v1`) are formalized under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or imported
megatheorems:

- **Canonical carriers**: Multi-mode discrete bosonic oscillator modes are formalized on the
  symmetric Fock Hilbert space `SymmetricFock` over `EuclideanSpace ℂ ι` (`ModeFock ι`), with
  unbounded creation, annihilation, quadrature, and Weyl displacement operators; symplectic and
  Bogoliubov transformations interface with `Matrix.symplecticGroup`; stability, controllability,
  and observability reuse `Matrix.IsHurwitzStable`, `Matrix.IsControllable`,
  `Matrix.reachableSubmodule`, `Matrix.IsObservable`, `Matrix.unobservableSubmodule`, and
  `PaperLib.LinearAlgebra.KalmanObservability.Decomposition`; matrix square roots for skew
  information use `TauCeti.Analysis.Matrix.Sqrt`; continuous-mode single-photon and multi-photon
  field states in Section 7 are built on the Bochner $L^2(\mathbb{R})$ symmetric Fock space
  `FieldFock` and multi-photon $L^2(\mathbb{R}^m)$ tensor sectors `MultiPhotonSector`, with
  multilinear mode products `Matrix.seqModeProd`.
- **Quantum Itô and filtering representation**: Quantum Itô differentials (`Table 1`), Hudson–
  Parthasarathy unitarity, Evans–Hudson Heisenberg flows, output QSDEs, and the Belavkin quantum
  Kalman filter drift and gain algebra in Sections 2 and 5 are formalized via the noncommutative
  quantum Itô differential algebra `QuantumItoElem` over arbitrary complex $\ast$-algebras together
  with finite-dimensional density-matrix trace expectations and matrix differential equations.
- **Formalization notes**: Mathematical discrepancies identified in `arXiv:2205.04080v1` across Sections
  2, 3, 4.1, 5.1–5.3, 6.1–6.2, 7.2, and 8.2 (covering sign, $\sqrt{2}$ normalization, Gaussian
  phase/prefactor, symplectic-conjugation, orthogonality, indefinite-spectrum, single-mode filter,
  multi-channel Hong–Ou–Mandel bunching, and spin–laser–membrane cascade items) are documented in
  `## Formalization Notes` with compiling counterexamples and amended theorems.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Section 1 & Section 2 (`V_n`) | `Papers/arxiv-2205.04080/Defs.lean` | Entrywise conjugation `conjMat`, doubled-up vectors/matrices `doubledVec` / `doubledUp` / `IsDoubledUp`, $\flat$- and $\sharp$-adjoints `flatAdjoint` / `sharpAdjoint` / `realSharpAdjoint`, `BogoliubovMat`, quadrature unitary `quadratureUnitary`, and group isomorphism `bogoliubovMulEquivSymplecticGroup` onto `Matrix.symplecticGroup` |
| Section 2 (Fock CCRs & QSDEs) | `Papers/arxiv-2205.04080/QuantumIto.lean` | `ModeFock` number states and creation/annihilation/quadrature CCRs, `QuantumItoElem` realizing Table 1, `hpGenerator_unitarity_condition`, `itoHeisenbergDiff_eq`, `itoOutputAnnihil_eq`, `itoOutputGauge_eq`, Remark 2.1 (`modulatedDB_mul_star`, `inner_coherentState_annihilOp_ne_zero`), and `trace_mul_lindbladHeisenberg` |
| Section 2 (SLH & transfer matrices) | `Papers/arxiv-2205.04080/LinearQuantumSystem.lean` | `BosonicSLH` and `QuadratureSLH`, `IsPhysicallyRealizable`, equal-time and output CCR preservation (`exp_sysA_jDiag_add_integral_eq`), impulse response blocks (`impulseResponseReg_eq_doubledUp_gen`, `impulseResponseReg_eq_doubledUp`, and $S = -I_2$ counterexample), transfer matrix $\flat$-para-unitarity (`flatAdjoint_transferMatrix_neg_star_mul_transferMatrix`), unrestricted passive reduction (`transferMatrix_passive_eq_fromBlocks`, `passiveTransferMatrix_imagAxis_unitary`), and quadrature state-space formulas |
| Section 3 & Proposition 6.1 | `Papers/arxiv-2205.04080/ControlConcepts.lean` | Mean dynamics, `IsHurwitzStable`, `IsControllable`, `IsObservable`, `decoherenceFreeSubmodule` ($W_{\bar{c}\bar{o}}$), `uncontrollableUnobservableSubmodule`, `IsContinuousQND`, `IsQMFSFamily`, `IsBAEMeasurement`, open-system `openQuadCommKernel` equivalences, `quadTransferMatrix` (`tf_uy` counterexample), and Proposition 6.1 (`isControllable_iff_isObservable`, `isControllable_and_isObservable_of_isHurwitzStable`, `IsPassive.isHurwitzStable_iff_isControllable_and_isObservable`, imaginary-axis poles, and active indefinite counterexample) |
| Subsection 4.1 | `Papers/arxiv-2205.04080/GaussianStates.lean` | `modeDisplacement`, `realPhaseVec`, `complexMean`, `complexCov`, `IsGaussianCov`, corrected symplectic Gaussian characteristic functions (`gaussianChar`, `gaussianCharComplexCorrected`, `altGaussianChar`), Wigner Fourier inversion (`wignerIntegralRep_gaussianChar_eq_gaussianWigner`), Examples 4.1–4.2 (`vacuum_quadrature_moments`, `coherentState_pos_mom_variance_saturation`, `inner_vacuum_modeDisplacement`), and Subsection 4.1 formalization notes counterexamples |
| Subsection 4.3 (Matrix skew info) | `Papers/arxiv-2205.04080/GaussianSkewInformation.lean` | `wignerYanaseSkewInfo`, `quantumVariance`, `luoUncertainty`, `wignerYanaseSkewInfo_le_quantumVariance`, `luo_uncertainty_relation`, `heisenberg_density_uncertainty`, and unitary/translation invariance |
| Subsection 4.3 (Thermal Fock bridge) | `Papers/arxiv-2205.04080/GaussianSkewThermalBridge.lean` | Finite-cutoff thermal Fock Galerkin bridge (`thermalCutoffMat`, `truncPosMat`, `truncMomMat`), truncated variance/skew/commutator formulas, and convergence (`tendsto_luoUncertainty_and_comm_thermalCutoffMat`) |
| Subsection 4.3 (`[FLZ20]` saturation) | `Papers/arxiv-2205.04080/GaussianSkewSaturation.lean` | `thermalGaussian_luo_saturation_and_heisenberg_gap`, `luo_saturated_singleMode_thermal_vs_heisenberg` (unitary/displacement/squeezing invariance), and pure non-Gaussian $|1\rangle\langle 1|$ strict gap witness (`fockNumberState_luo_strict_gap_fin1`) |
| Subsection 4.2 | `Papers/arxiv-2205.04080/PureGaussianGeneration.lean` | Graph-form pure Gaussian symplectic/covariance matrices (`pureGraphSymplectic`, `pureGraphCov`, `symplecticEigenvalues_pureGraphCov`), `GeneratesGaussianCov`, Koga–Yamamoto equivalence (`koga_yamamoto_pure_gaussian_iff`), `kyBosonicSLH`, and squeezed-vacuum generator witness (`exists_squeezed_pure_gaussian_generator_fin1`) |
| Subsections 5.1 & 5.2 | `Papers/arxiv-2205.04080/KalmanFilter.lean` | Self-non-demolition and non-demolition (`outputQuadrature_self_nondemolition`, `heisenberg_output_nondemolition`), SME (`condDensityOpUpdate`, `sme_eq_multiLindbladMaster`), Belavkin SDE (`belavkin_filtering_trace_eq`), Theorem 5.1 quantum Kalman gain and Riccati drift (`kalmanGain`, `errorCov_symmetrized_drift_eq_kalmanRiccatiRHS`), time-dependent filter ODE/SDE, and passive vacuum counterexample |
| Subsection 5.3 | `Papers/arxiv-2205.04080/SingleModeKalmanFilter.lean` | Single-mode oscillator `singleModeOscSLH`, mean filtering SDE (`kalmanFilterMeanDiff_singleModeOscSLH_eq`), Riccati ODE/IVP (`singleModeRiccatiODE_zero_detuning_explicit`), back-action decoupling/generation (`singleMode_zero_detuning_decoupling`, `singleMode_nonzero_detuning_backaction`), and Subsection 5.3 formalization notes counterexamples |
| Subsection 6.1 (Theorem 6.1) | `Papers/arxiv-2205.04080/KalmanCanonicalForm.lean` | `KalmanIdx`, `IsBlockwiseSymplectic`, `IsKalmanForm`, `finrank_decoherenceFreeSubmodule_eq` ($= 2 n_2$), non-orthogonality counterexample (`kalmanNonOrthogonalSLH`, `not_exists_orthogonal_kalmanCanonicalForm`), general blockwise-symplectic Kalman canonical form (`exists_kalmanCanonicalForm`), orthogonal upgrades, and autonomous $\mathbf{p}_h$ QMFS |
| Subsection 6.1 (Theorems 6.2 & 6.3) | `Papers/arxiv-2205.04080/KalmanBackActionEvasion.lean` | Transformed Hamiltonian and coupling zero-block equivalence (`kalmanCanonicalForm_H_and_quadLambda`), Remark 6.1 block decompositions (`kalmanLambdaCo_eq_fromBlocks`, `kalmanLambdaH_eq_fromRows`), transfer-matrix reduction (`quadTransferMatrix_eq_co_of_kalmanCanonicalForm`), and BAE equivalences (`isBAEMeasurement_pIn_qOut_iff`, `isBAEMeasurement_qIn_pOut_iff`) |
| Subsection 6.2 (`optoMechSLH` & BAE) | `Papers/arxiv-2205.04080/OptomechanicalExample.lean` | Opto-mechanical interaction Hamiltonian (`optoInteractionH_eq_quad`, `optoInteractionH_neg_phase_ne_quad`), `optoMechSLH`, Bogoliubov/symplectic coordinate matrices (`optoBogoliubovTPerm_isBogoliubov`, `optoRealT_isBlockwiseSymplectic`), Kalman canonical reduction (`optoRealT_kalman_A_B_C`, `optoRealT_kalman_zero_damping`), QMFS (`isQuadratureQMFS_opto_qp_pm`), and BAE verification |
| Subsection 6.2 (Subspaces & DFS) | `Papers/arxiv-2205.04080/OptomechanicalSubspaces.lean` | Auxiliary observability matrix `optoAuxObsMat` (`dec29-4`), complex Kalman subspaces $R_{co}, R_{\bar{c}\bar{o}}, R_{c\bar{o}}, R_{\bar{c}o}$ (`dec29-5`), rank `4`, and real quadrature DFS dimensions for all $\omega \in \mathbb{R}$ |
| Subsections 7.1 & 7.2 | `Papers/arxiv-2205.04080/PhotonResponse.lean` | `WavePacket`, `FieldFock`, `singlePhotonState`, Plancherel/Fourier single-photon unitary (`fieldFourierUnitary_singlePhotonState`), Itô $O(dt^2)$ bound (`tendsto_norm_sq_setIntegral_Ioc_div_zero`), passive single-photon and multi-channel scattering (`passiveFockScatter_singlePhotonState`, `passiveFockScatter_multiChannelSinglePhotonProduct`, `passiveFockScatter_multiChannelProduct_of_isDiag`), and 50:50 beamsplitter HOM counterexample (`exists_passive_hurwitz_multiChannelProduct_ne`) |
| Subsections 7.2 & 7.3 (Frequency) | `Papers/arxiv-2205.04080/MultiPhotonResponse.lean` | Photon-Gaussian class $\mathcal{F}$ and Theorem 7.2 steady-state invariance (`IsPhotonGaussianState`, `IsPhotonGaussianState.steadyState_output`, `exists_active_photonGaussian_steadyState`), multi-way convolution and mode-product Fourier identity (`angFourierTensor_multiWayImpulseConv_eq_seqModeProd`), and frequency-domain class $\mathcal{F}_1$ Theorem 7.3 (`IsMultiPhotonState.passive_steadyState_output`, `exists_passive_multiPhoton_steadyState`) |
| Subsections 7.2 & 7.3 (Fock & Time) | `Papers/arxiv-2205.04080/MultiPhotonFockTransfer.lean` | Fock-space operator realization of $\mathcal{F}$ via the bosonic Wick theorem (`thm:main`, `eq:SS`), multi-channel multi-photon Fock normalization $N_{\ell_j}$ (`norm_sq_fockMultiChannelState`), and full time-domain $S\delta + g_{G^-}^{\mathrm{reg}}$ transfer (`thm:passive_multi_channel`) |
| Section 8 (Feedback & SLH calculus) | `Papers/arxiv-2205.04080/CoherentFeedback.lean` | Direct/field-mediated closed-loop feedback (`directHint`, `FeedbackPlant`, `CausalFeedbackController`, `closedLoop_inLoop_elimination`, `closedLoopQuadA_eq_intertwine`), Gough–James concatenation and series products (`concatSLH`, `seriesSLH`, `seriesSLH_assoc`), and spin-ensemble / optical-cavity / membrane cascade (`cascadeBosonicSLH`, `cascadeBosonicSLH_apr3_6_counterexample`, `membraneBosonicSLH`, `spinMembraneHeff_eq`) |
| Subsection 8.1 (Partitions & Perf) | `Papers/arxiv-2205.04080/CoherentFeedbackPartitions.lean` | `BosonicSLH` partition constructors (`toFeedbackPlant`, `toCausalFeedbackController`), Remark 8.1 loop-free elimination (`closedLoop_remark81_elimination`), concrete 2-cavity and Section 8.2 instantiations, closed-loop performance variables (`syn_performance`, `quadClosedLoopPerfVar_eq`), and `star_annihil_mul_annihil_eq_quadrature` |
| Subsection 8.2 (Delayed loop & formalization notes) | `Papers/arxiv-2205.04080/HybridFeedbackExample.lean` | General-$\alpha$ Heisenberg Lindblad drifts (`spinLaserCascade_lindbladDrifts_gen`, `spinLaserCascade_noise_quadrature_eq`), delayed spin–laser–membrane elimination (`sec82_apr3_9_repaired`, `sec82_apr3_122_repaired`, `sec82_apr3_16_repaired`, `sec82_apr3_17_elimination`), Remark 8.2 zero-delay consistency, and Subsection 8.2 formalization notes counterexamples |
