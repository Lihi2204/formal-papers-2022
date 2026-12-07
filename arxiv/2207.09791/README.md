# Schwarz Methods by Domain Truncation (`arXiv:2207.09791v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record five statement discrepancies identified in the compiled LaTeX source of Martin J. Gander and Hui Zhang, *Schwarz methods by domain truncation*, *Acta Numerica* 31 (2022), 1–135 (`arXiv:2207.09791v1`, `paper.tex`), together with compiling Lean 4 counterexamples in `Papers/arxiv_2207_09791/ErrataWitnesses.lean` and sharp amended statements in the corresponding section modules.

---

### 1. Optimized Screened-Laplace Convergence Rate (Section 2.1)

1. **Source location**: `paper.tex` (`arXiv:2207.09791v1`), Section 2.1, lines 1121–1139 (optimized Robin convergence-rate equation).
2. **Note**: Solving the equioscillation system
   $$\frac{2(2 C_p - C_k^2)}{C_k^2} = 0, \qquad \frac{C}{C_p} = 2\frac{C_k^2 + 2 C_p}{C_k}$$
   yields $C_k = (C / 2)^{1/3}$ and $C_p = \frac{1}{2}(C / 2)^{2/3}$ (the optimal Robin parameter formula in Section 2.1). Substituting $C_p$ back into $1 - (C / C_p) L^{1/3} + O(L^{2/3})$ (the low-frequency expansion in Section 2.1) gives
   $$\frac{C}{C_p} = \frac{C}{\frac{1}{2}(C / 2)^{2/3}} = 4 \left(\frac{C}{2}\right)^{1/3},$$
   whereas the optimized convergence-rate display in Section 2.1 prints $\rho^* \sim 1 - 2(2/C)^{2/3} L^{1/3}$. The printed coefficient agrees with $C / C_p$ only at $C = 1$ and decreases in $C$ rather than increasing.
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2207_09791.erratum1_optRho_true_coeff` and `Papers.arxiv_2207_09791.erratum1_optRho_ne_of_ne_one` (`ErrataWitnesses.lean`) prove `4 * (C / 2) ^ (1/3 : ℝ) ≠ 2 * (2 / C) ^ (2/3 : ℝ)` for every `C > 0` with `C ≠ 1`.
   - `Papers.arxiv_2207_09791.erratum1_optRho_counterexample` exhibits concrete counterexamples at `C = 2` (`4 ≠ 2`) and `C = 16` (`8 ≠ 1/2`), and `Papers.arxiv_2207_09791.slTwoSubdomain_witness_negative` (`ScreenedLaplaceAsymptotics.lean`) confirms the witness in Section 2.1.
4. **Formalized statement**: `Papers.arxiv_2207_09791.slOptRho_coeff_eq` and `Papers.arxiv_2207_09791.slOptRho_repaired_asymptotic` (`ScreenedLaplaceAsymptotics.lean`) establish $\rho^* = 1 - 4 (C / 2)^{1/3} L^{1/3} + O(L^{2/3})$ for all $C > 0$.

---

### 2. Overlap Width Sign in Section 2.1

1. **Source location**: `paper.tex` (`arXiv:2207.09791v1`), Section 2.1, line 1199 (immediately preceding the small-overlap Taylor-0 convergence-factor asymptotic).
2. **Note**: Line 1199 writes the overlap width as $L := X_2^l - X_1^r$ and substitutes $\sqrt{L}$ into the small-overlap Taylor-0 convergence-factor asymptotic (line 1203). For an overlapping two-subdomain decomposition $\Omega_1 = (0, X_1^r) \times (0, Y)$ and $\Omega_2 = (X_2^l, X) \times (0, Y)$ with $\Omega_1 \cap \Omega_2 \neq \emptyset$, one has $X_2^l < X_1^r$ and hence $X_2^l - X_1^r < 0$, which admits no real square root and reverses exponential overlap damping $e^{-2 L s}$ into growth, whereas lines 1010, 1040, 1367 and Appendix B `mapleTaylorEta.txt` line 31 (`X1r := X2l + L`) define $L := X_1^r - X_2^l > 0$.
3. **Compiling Lean counterexample**: `Papers.arxiv_2207_09791.erratum2_overlap_sign_of_nonempty` and `Papers.arxiv_2207_09791.erratum2_overlap_sign_counterexample` (`ErrataWitnesses.lean`) prove on any overlapping pair `(leftSubdomain X1r Y ∩ rightSubdomain X2l X Y).Nonempty` that `X2l - X1r < 0`, `¬ ∃ r : ℝ, r ^ 2 = X2l - X1r`, and `1 < Real.exp (-2 * (X2l - X1r) * s)` for every `s > 0`, instantiated on `(X2l, X1r) = (0.49, 0.51)` and `mapleTaylorEta.txt`'s `(1/3, 1/3 + 0.02)`.
4. **Formalized statement**: All two-subdomain small-overlap theorems in `ScreenedLaplaceAsymptotics.lean` (`slRho_taylor_asymptotic`, `slRho_taylor_opt_asymptotic`) use the positive overlap width `L = X1r - X2l > 0` (`X1r = X2l + L`).

---

### 3. Small-Overlap Helmholtz Taylor-0 Asymptotic (Section 2.2)

1. **Source location**: `paper.tex` (`arXiv:2207.09791v1`), Section 2.2, lines 1483–1525 (small-overlap Helmholtz Taylor-0 convergence-factor asymptotic).
2. **Note**: For the symmetric bounded two-subdomain Helmholtz problem with radiation outer boundary conditions $p^l = p^r = \mathrm{i}\omega$, Taylor-0 transmission $p_1^r = p_2^l = \mathrm{i}\omega$, $X_2^l = (1 - L)/2$, and $X_1^r = (1 + L)/2$, the small-overlap Helmholtz Taylor-0 asymptotic in Section 2.2 states
   $$\max_k \lvert\rho(k, \omega, L)\rvert = 1 - (8 - 4 \ln 2 - 4 \ln L) L + O(L^2).$$
   For any fixed $\omega > 0$ and evanescent mode $s = \sqrt{k^2 - \omega^2} > 0$, the exact modulus satisfies
   $$\lvert\rho(k, \omega, L)\rvert = \frac{k^4 \sinh^2\bigl(s(1-L)/2\bigr)}{k^4 \sinh^2\bigl(s(1+L)/2\bigr) + 4 s^2 \omega^2} = 1 - 2 s L - \frac{16 s^2 \omega^2}{(s^2 + \omega^2)^2} e^{-s} + \dots$$
   Minimizing $2 s L + 16 \omega^2 s^{-2} e^{-s}$ gives $s_* = \ln(1/L) - 2 \ln\ln(1/L) + \ln(8\omega^2) + o(1)$ and
   $$1 - \max_k \lvert\rho(k, \omega, L)\rvert = 2 L \bigl(\ln(1/L) - 2 \ln\ln(1/L) + 1 + \ln(8\omega^2) + o(1)\bigr).$$
   Consequently, the leading coefficient of $L \ln(1/L)$ is $2$ rather than $4$, and the $O(L \ln\ln(1/L))$ and $2 L \ln(8\omega^2)$ terms exceed $O(L^2)$ (consistent with the numerical ratios in Table 1).
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2207_09791.erratum3_tendsto_two` and `Papers.arxiv_2207_09791.erratum3_taylorRhoHelmholtz_counterexample` (`ErrataWitnesses.lean`) prove along `s(L) = log (1 / L)` that `(1 - ‖ρ‖) / (L * log (1 / L)) → 2` and refute an `O(L^2)` remainder around `1 - (8 - 4 ln 2 - 4 ln L) L` for every `ω : ℝ`.
   - `Papers.arxiv_2207_09791.not_taylorRhoHelmholtz_paper_asymptotic` (`HelmholtzAsymptotics.lean`) refutes `((fun L ↦ helmholtzTaylorSup ω L - (1 - (8 - 4 * log 2 - 4 * log L) * L)) =O[𝓝[>] 0] (fun L ↦ L ^ 2))` for every `ω > 0`.
4. **Formalized statement**: `Papers.arxiv_2207_09791.tendsto_helmholtzTaylorSup_leading` (`HelmholtzAsymptotics.lean`) proves `Tendsto (fun L ↦ (1 - helmholtzTaylorSup ω L) / (L * log (1 / L))) (𝓝[>] 0) (𝓝 2)` for every `ω > 0`, and `Papers.arxiv_2207_09791.tendsto_helmholtzTaylorRho_test_freq` establishes the second-order asymptotic along `s₀(L) = log (1 / L) - 2 log log (1 / L) + log (8 ω^2)`.

---

### 4. Reflection Coefficient Denominator Sign in Section 3

1. **Source location**: `paper.tex` (`arXiv:2207.09791v1`), line 2169 (unnumbered display for $R$).
2. **Note**: Line 2169 prints
   $$R = \frac{\sqrt{\eta} - \sqrt{\xi^2 + \eta}}{\sqrt{\eta} - \sqrt{\xi^2 + \eta}} = \frac{1 - \frac{\sqrt{\xi^2 + \eta}}{\sqrt{\eta}}}{1 + \frac{\sqrt{\xi^2 + \eta}}{\sqrt{\eta}}},$$
   with a minus sign instead of a plus sign in the denominator of the middle fraction, making the middle expression equal to $1$ for $\xi \neq 0$ while the right-hand side is strictly negative.
3. **Compiling Lean counterexample**: `Papers.arxiv_2207_09791.erratum4_reflection_denom_ne_of_pos` and `Papers.arxiv_2207_09791.erratum4_reflection_denom_counterexample` (`ErrataWitnesses.lean`) prove that the middle expression equals $1$ whereas the right-hand side is strictly negative for all $\eta > 0, \xi \neq 0$, instantiated at $\eta = 1, \xi = 1$.
4. **Formalized statement**: `Papers.arxiv_2207_09791.reflectionCoeff_rescaled` (`ManySubdomainStrip.lean`) proves the rescaled identity with $+$ in the denominator.

---

### 5. Després Time-Harmonic Wave Operator Sign in Section 4

1. **Source location**: `paper.tex` (`arXiv:2207.09791v1`), line 4217.
2. **Note**: Section 4 (line 4217) writes the time-harmonic wave equation for the method of Després as $(-\Delta + \omega^2) u = f$ alongside outgoing radiation transmission $(-\partial_x + \mathrm{i}\omega) u_{ij} = \dots$. The operator $-\Delta + \omega^2$ is the screened Laplace operator ($\eta = \omega^2 > 0$), whereas the time-harmonic Helmholtz operator matching outgoing plane waves $e^{\mathrm{i}\omega x}$ is $-\Delta - \omega^2$ (as printed in Table 5, line 2258).
3. **Compiling Lean counterexample**: `Papers.arxiv_2207_09791.erratum5_despres_sign_counterexample` (`ErrataWitnesses.lean`) proves for every $\omega \neq 0$ that $u(x, y) = e^{\mathrm{i}\omega x}$ satisfies $(-\Delta - \omega^2) u = 0$ and $(-\partial_x + \mathrm{i}\omega) u = 0$ while $(-\Delta + \omega^2) u = 2 \omega^2 u \neq 0$, whereas $v(x, y) = e^{\omega x}$ satisfies $(-\Delta + \omega^2) v = 0$ and fails $(-\Delta - \omega^2) v = 0$.
4. **Formalized statement**: `Basic.lean` (`helmholtzOp`) and `ManySubdomainStrip.lean` use $-\Delta - \omega^2$ ($\eta = -\omega^2$) consistently for time-harmonic wave problems.

## Source & Attribution

- **Title**: *Schwarz methods by domain truncation*
- **Author(s)**: Martin J. Gander, Hui Zhang
- **Copyright**: Copyright © 2022 Martin J. Gander, Hui Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.09791 (`arXiv:2207.09791v1`); DOI: https://doi.org/10.1017/s0962492922000034; *Acta Numerica* 31 (2022), 1–135
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the analytical definitions, PDE/ODE derivations, Fourier-mode convergence factors, small-overlap equioscillation and Taylor-0 asymptotics, substructured block Schwarz operators, Nataf–Nier algebra-norm estimates, bi-infinite Toeplitz limiting spectra, 1D perfectly matched layer (PML) reflection symbols, layered velocity models, $3 \times 3$ block LU sweep orderings (`example9dom.m`), cross-point checkerboard patch transmission lemmas (Lemma 4.1, inductive Lemmas 4.6 and 4.8, 2D elliptic patch uniqueness, Robin/Ventcell trace locality, and 9-direction superposition), and all five statement-discrepancy counterexamples and repairs from `arXiv:2207.09791v1`.

All declarations live inside `namespace Papers.arxiv_2207_09791` and are proved without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero open-conjecture hypotheses. Numerical finite-difference/finite-element plots across Sections 2–4 and the open research questions surveyed in Section 5 (Conclusions) lie outside the analytical theorem scope.

## Module Map

### Reusable `PaperLib` Foundations

| Module | Scope |
|:--- |:--- |
| `PaperLib/Analysis/Variational/WeierstrassCounterexample.lean` | Weierstrass's 1870 counterexample (`∫_{-1}^1 (x u')^2 dx` infimum `0` unattained for distinct boundary values), 1D Dirichlet integral minimization, and Euler–Lagrange first variation |
| `PaperLib/Analysis/ODE/RobinTransmission.lean` | 1D diffusive (`-u'' + s^2 u = 0`) and oscillatory (`u'' + μ^2 u = 0`) Robin BVP modes, bounded/unbounded DtN symbols, analytic continuation, and stretched-coordinate 1D PML DtN ODEs and reflection |
| `PaperLib/NumericalAnalysis/LinearAlgebra/SubstructuredSchwarz.lean` | Substructured $2 \times 2$ block Schwarz operators (`T_POSM`, `T_DOSM`, `T_COSM`), cross-sweep spectral equivalence, Nataf–Nier `[NN97]` algebra-norm estimates, and product-indexed block LU 1-double-sweep exactness and uniqueness |

### Paper Modules (`Papers/arxiv_2207_09791/`)

| Module | Source Sections | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2207_09791/Basic.lean` | Sec. 1–3 (Dirichlet problem, alternating Schwarz error system, Fourier decoupling, strip coverings) | `ellipticOp`, `dirichletEnergy2D`, `weierstrass_counterexample_section1`, `alternatingSchwarz_error_system`, `ellipticOp_cosineMode`, `ellipticOp_sineMode`, `iUnion_stripSubdomain_eq_Icc_prod` |
| `Papers/arxiv_2207_09791/SturmLiouvilleRescaling.lean` | Sec. 3 (Sturm–Liouville vertical PML rescaling and 2D elliptic rescaling) | `pmlExtProfile`, `pmlCoordY_top`, `pmlCosineMode_sturmLiouville`, `pmlSineMode_sturmLiouville`, `ellipticOp_rescale2D_rectDomain_iff` |
| `Papers/arxiv_2207_09791/ScreenedLaplaceTwoSubdomain.lean` | Sec. 2.1 (two-subdomain screened-Laplace Fourier solutions, DtN symbols, bounded/unbounded convergence factors) | `slRho1`, `slRho2`, `slRho`, `slRho_transparent`, `slDtNRight`, `slDtNLeft`, `tendsto_slRhoUnbounded_dirichlet`, `abs_slRhoUnbounded_lt_classical` |
| `Papers/arxiv_2207_09791/ScreenedLaplaceAsymptotics.lean` | Sec. 2.1 (small-overlap equioscillation and Taylor-0 asymptotics), App. B (`mapleTaylorEta.txt`) | `slGeomConst`, `slOptRobinParam`, `slOptRho_coeff_eq`, `slOptRho_repaired_asymptotic`, `slRho_taylor_asymptotic`, `slRho_taylor_opt_asymptotic` |
| `Papers/arxiv_2207_09791/HelmholtzTwoSubdomain.lean` | Sec. 2.2 (two-subdomain Helmholtz Fourier solutions, DtN symbols, Taylor-0 and unbounded convergence factors) | `helmholtzMu`, `helmholtzSign`, `helmholtzRho`, `helmholtzDtNRight`, `helmholtzDtNLeft`, `helmholtzTaylorRho`, `norm_helmholtzTaylorRho_evanescent`, `helmholtzDtNRight_zero_freq_radiation` |
| `Papers/arxiv_2207_09791/HelmholtzAsymptotics.lean` | Sec. 2.2 (small-overlap Helmholtz Taylor-0 asymptotic, Table 1) | `helmholtzTaylorEvanSup_lt_one`, `tendsto_helmholtzTaylorRho_test_freq`, `exists_max_helmholtzTaylorRho_evanescent`, `tendsto_helmholtzTaylorSup_leading`, `not_taylorRhoHelmholtz_paper_asymptotic` |
| `Papers/arxiv_2207_09791/ManySubdomainStrip.lean` | Sec. 3 (substructured strip Schwarz operators, Theorem 3.4 `[NN97]`, Toeplitz spectra, 1D PML reflection, layered velocity models) | `stripSubdiagA`–`stripDiagD`, `spectrum_stripCrossSweep_sq`, `norm_stripParallel_pow_le_nat`, `norm_stripParallel_pow_le_zpow`, `spectrum_toeplitzSymbolMatrix_symm`, `reflectionCoeff_rescaled`, `pmlDiffusionDirichlet_reflection`, `pmlWaveDirichlet_reflection` |
| `Papers/arxiv_2207_09791/CrossPointSchwarz.lean` | Sec. 1 & 4 (Lemmas 4.1, 4.6, 4.8; Remarks 4.5, 4.9; 9-direction superposition), App. A (`example9dom.m`) | `lexSweepPerm`, `lSweepPerm`, `dSweepPerm`, `ellipticOp_robin_outerDirichlet_eqOn`, `patchTransmission_left_eqOn`, `leftPatch_inductive_transmission`, `bottomLeftPatch_inductive_transmission`, `threeByThree_nineDirection_superposition_eqOn` |
| `Papers/arxiv_2207_09791/ErrataWitnesses.lean` | Statement discrepancies 1–5 (`paper.tex`, App. B) | `erratum1_optRho_counterexample` – `erratum5_despres_sign_counterexample` |
| `Papers/arxiv_2207_09791.lean` | Paper umbrella | Re-exports all nine modules under `Papers.arxiv_2207_09791` |
