# Formalization of Bourgeois–Tremblin–Kokh–Padioleau (`arXiv:2203.14596`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below refer to the staged revised e-print source `main.tex` (`arXiv:2203.14596`, initial arXiv submission dated 2022-03-28 in `SOURCE_LICENSE.txt`). Each entry pairs the compiled source statement with a compiling Lean counterexample on genuine canonical carriers satisfying the paper's standing assumptions and records the sharp amended Lean theorem.

---

### 1. Strict concavity of extensive entropy $S$ and conservative entropy $\eta$

- **Source location**: Section 2 (`main.tex` lines 287–288) and Appendix A, Lemma A.1(d) (`main.tex` lines 2494–2502).
- **Note**: Both $S(\mathscr{M}, \mathscr{V}, \mathscr{E})$ and $\eta(\rho, \rho\mathcal{T}, \rho u, \rho E)$ are stated to be *strictly concave*. Because $S$ and $\eta$ are positively homogeneous of degree $1$ (`WeylEOS.totalEntropy_posHom`, `entropyFunctional_posHom`), they are affine along every positive ray $\{\,c Z : c > 0\,\}$ and therefore cannot be strictly concave. (By contrast, the specific entropy $(\mathcal{T}, u, E) \mapsto s^{\mathrm{EOS}}(\mathcal{T}, E - u^2/2)$ in Lemma A.1(c) is genuinely strictly concave, proved in `strictConcaveOn_specificEntropyConservative`.)
- **Counterexamples** ([`EOS.lean`](Papers/arxiv_2203_14596/EOS.lean)): `not_strictConcaveOn_totalEntropy` and `not_strictConcaveOn_entropyFunctional` refute strict concavity for an ideal gas with $\gamma = 5/3$ along the ray through $(1, 1, 1)$ and $(1, 1, 0, 1)$.
- **Amended theorems** ([`EOS.lean`](Papers/arxiv_2203_14596/EOS.lean)): `WeylEOS.totalEntropy_concaveOn` and `concaveOn_entropyFunctional` establish concavity on $(0, \infty)^3$ and $\{\,\rho > 0,\ \rho\mathcal{T} > 0,\ \Lambda(\rho, \rho u, \rho E) > 0\,\}$, which suffices for all FSLP stability proofs.

---

### 2. Swapped interface indices in the advection and global FSLP CFL conditions

- **Source location**: Section 4 (Eq. (33), `main.tex` line 630), Section 5.4 (Eq. (46), `main.tex` line 880), and Section 8 (Eqs. (73)–(74), `main.tex` lines 1750, 1757).
- **Note**: The advection CFL condition is printed with swapped interface subscripts inside the cellwise maximum:
  $$\frac{1}{1-\alpha}\frac{\Delta t}{\Delta x}\max_{j\in\mathbb{Z}}\bigl((u^*_{j-1/2})^+ - (u^*_{j+1/2})^-\bigr) < 1.$$
  In the finite-volume update of cell $j$, outflow leaves through $j+1/2$ when $u^*_{j+1/2} \ge 0$ and through $j-1/2$ when $u^*_{j-1/2} < 0$, so the coefficient of $\mathbf{U}_j^n$ is $1 - \frac{1}{1-\alpha}\frac{\Delta t}{\Delta x}\bigl((u^*_{j+1/2})^+ - (u^*_{j-1/2})^-\bigr)$. With the printed index order, this coefficient can become negative and destroy positivity.
- **Counterexample** ([`StabilityWitnesses.lean`](Papers/arxiv_2203_14596/StabilityWitnesses.lean)): `not_advectionStep_pos_of_printed_cfl` constructs an admissible ideal-gas state ($\gamma = 5/3$, $\rho_0 = 1$, $\rho_j = 1/10$ for $j \neq 0$, $u_{-1} = -10$, $u_0 = 0$, $u_1 = 10$, $p \equiv 1$, $\phi \equiv 0$, $\alpha = 1/2$, $\Delta x = 1$, $\Delta t = 2/25$) that satisfies the printed CFL condition strictly at every $j \in \mathbb{Z}$ yet produces $\rho_0^A < 0$.
- **Amended theorems** ([`Stability.lean`](Papers/arxiv_2203_14596/Stability.lean)): `advectionStepState_eq_linearCombo`, `advectionStep_admissible`, `advectionStep_entropy_ineq`, and `fslp_stability` use $(u^*_{j+1/2})^+ - (u^*_{j-1/2})^-$.

---

### 3. Sufficiency of $a_{j+1/2} = K \max(\rho_j c_j, \rho_{j+1} c_{j+1})$ for pressure-step stability

- **Source location**: Section 5.3 (Proposition 5.1, `main.tex` line 856) and Section 5.5 (`main.tex` line 1050), referencing Eq. (17) (`main.tex` line 452).
- **Note**: Choosing $a_{j+1/2} = K \max(\rho_j^n c_j^n, \rho_{j+1}^n c_{j+1}^n)$ with $K > 1$ (e.g., $K = 1.1$), together with $\mathcal{T}_L^*, \mathcal{T}_R^* > 0$, low-Mach compatibility, and the pressure CFL bound, is stated to imply positivity of $e_j^P$ and the discrete entropy inequality. For a strong compression wave, $a_{j+1/2}$ evaluated only at the initial states can still violate the Whitham/subcharacteristic condition $-\partial_\tau p^{\mathrm{EOS}}(\tau, s_k) \le a_{j+1/2}^2$ along the compressed interval between $1/\rho_k$ and $\mathcal{T}_k^* < 1/\rho_k$, breaking the pressure-substep entropy inequality.
- **Counterexample** ([`StabilityWitnesses.lean`](Papers/arxiv_2203_14596/StabilityWitnesses.lean)): `not_pressureStep_entropy_without_subchar` constructs an admissible ideal-gas ($\gamma = 5/3$) compression profile ($u_j = 12/5$ for $j \le -1$, $u_0 = 0$, $u_j = -12/5$ for $j \ge 1$, $\rho \equiv 1$, $p \equiv 1$, $\phi \equiv 0$, $\theta \equiv 1$, $K = 11/10$, $\alpha = 1/2$, exact pressure CFL) satisfying Eq. (17), positive $\mathcal{T}_L^*, \mathcal{T}_R^*$, and low-Mach compatibility, for which the summed entropy production over $\{-1, 0, 1\}$ is strictly negative for every consistent entropy flux $q_\Delta$.
- **Amended theorems** ([`Stability.lean`](Papers/arxiv_2203_14596/Stability.lean)): `pressureStep_stability` and `fslp_stability` require the interval subcharacteristic condition $-\partial_\tau p^{\mathrm{EOS}}(\tau, s_k) \le a_{j+1/2}^2$ for all $\tau$ between $1/\rho_k$ and $\mathcal{T}_k^*$.

---

### 4. Missing square on $a$ in the $\mathcal{T}_k^*$ acoustic Riemann invariant

- **Source location**: Appendix B, Lemma B.1 (`main.tex` line 3257).
- **Note**: The second acoustic wave invariant is printed as $\mathcal{T}_k^* + \Pi_k^*/a = \mathcal{T}_k + \Pi_k/a$, omitting the exponent $2$ on $a$ (contrast Appendix D, `main.tex` line 3749, which writes $\mathcal{T}^P + \Pi^P/a^2$).
- **Counterexample** ([`PressureRiemann.lean`](Papers/arxiv_2203_14596/PressureRiemann.lean)): `not_rp_riemannInvariant_tau_linear_a` constructs an equilibrium ideal-gas ($\gamma = 5/3$) Riemann state ($a = 2$, $\rho_L = \rho_R = 1$, $u_L = 0$, $u_R = 1$, $p_L = p_R = 1$, $\phi_L = \phi_R = 0$) satisfying all standing, subcharacteristic, and $\mathcal{T}_k^* > 0$ hypotheses where both left and right linear-$1/a$ equalities fail.
- **Amended theorems** ([`PressureRiemann.lean`](Papers/arxiv_2203_14596/PressureRiemann.lean)): `rp_riemannInvariant_tau_left` and `rp_riemannInvariant_tau_right` prove $\mathcal{T}_k^* + \Pi_k^*/a^2 = 1/\rho_k + \Pi_k/a^2$.

---

### 5. Omitted gravitational work term in the low-Mach energy truncation equation

- **Source location**: Appendix B, Proposition B.3 (`main.tex` line 3466).
- **Note**: The non-dimensional energy truncation expansion for the pressure subsystem is printed as
  $$\partial_{\tilde{t}}(\tilde{\rho}\tilde{E}) + \partial_{\tilde{x}}(\tilde{p}\tilde{u}) = O(\Delta\tilde{t}) + O(\mathrm{Ma}\,\Delta\tilde{x}),$$
  omitting the non-dimensional gravitational work source term $+\tilde{\rho}\tilde{u}\widetilde{(\partial_x \phi)}$ on the left-hand side (which is present in the pressure subsystem Eq. (39) and Eq. (62)).
- **Counterexample** ([`LowMachTruncation.lean`](Papers/arxiv_2203_14596/LowMachTruncation.lean)): `not_pressureFVEnOp_eq_without_gravity_work` exhibits a steady uniform-velocity ideal-gas flow ($\gamma = 5/3$, $\tilde{\rho} \equiv 1$, $\tilde{u} \equiv 1$, $\tilde{p}(x) = 2 - x$, $\tilde{\phi}(x) = x$ on $[-1/2, 1/2]$ with $\Delta x \in (0, 1/2]$) satisfying exact low-Mach hydrostatic balance $\partial_{\tilde{x}}\tilde{p} + \tilde{\rho}\widetilde{(\partial_x\phi)} = 0$, for which `pressureFVEnOp = 0` identically whereas omitting $+\tilde{\rho}\tilde{u}\widetilde{(\partial_x\phi)}$ leaves a constant $O(1)$ discrepancy of $1$.
- **Amended theorems** ([`LowMachTruncation.lean`](Papers/arxiv_2203_14596/LowMachTruncation.lean)): `pressure_lowMach_truncation` and `pressure_lowMach_truncation_isBigO` prove the $O(\Delta t) + O(\mathrm{Ma}\,\Delta x)$ bound including `+ ρ x t * u x t * φ_x x`.

---

### 6. Sign inversion in the approximate Riemann solver entropy inequality

- **Source location**: Appendix C, Proposition C.2 (`main.tex` lines 3702–3705).
- **Note**: While the preceding bullet establishes $s_k^{*,\theta} \ge s_k$ for $k = L, R$, the displayed entropy inequality reverses the sign to $-a(s_L^{*,\theta} - s_L) + a(s_R - s_R^{*,\theta}) \ge 0$, which is non-positive whenever $a > 0$ and $s_k^{*,\theta} \ge s_k$.
- **Counterexample** ([`PressureRiemann.lean`](Papers/arxiv_2203_14596/PressureRiemann.lean)): `not_rp_printed_entropy_ineq` constructs an ideal-gas ($\gamma = 5/3$) Riemann problem ($\theta = 1$, $\rho_L = \rho_R = 1$, $u_L = u_R = 0$, $p_L = 1$, $p_R = 2$, $\phi_L = \phi_R = 0$, $a = 3$) satisfying every standing, subcharacteristic, $\mathcal{T}_k^* > 0$, and low-Mach compatibility hypothesis where $-a(s_L^{*,1} - s_L) + a(s_R - s_R^{*,1}) < 0$.
- **Amended theorem** ([`PressureRiemann.lean`](Papers/arxiv_2203_14596/PressureRiemann.lean)): `rp_modified_positivity_and_entropy` proves $e_k^{*,\theta} > 0$, $s_k^{*,\theta} \ge s_k$, and $a(s_L^{*,\theta} - s_L) + a(s_R^{*,\theta} - s_R) \ge 0$.

---

### 7. Sign inversion on the $y$-flux difference in the 2D FSLP scheme

- **Source location**: Section 6.3 (Eq. (68), `main.tex` lines 1388–1394, together with Eq. (69), lines 1404–1406, and the 2D source discretization Eq. (70), lines 1417–1419).
- **Note**: In Eq. (68), the $y$-direction finite-volume flux differences are printed with $+\frac{\Delta t}{\Delta y}(\dots)$ rather than $-\frac{\Delta t}{\Delta y}(\dots)$, and the $\Delta t$ factor is omitted on the discrete gravitational source terms (alongside typographical subscript and velocity slips such as $u^n_{i,j+1} - u^n_{i,j}$ in $\Pi^{*,\theta^y}_{i,j+1/2}$, $v^*_{i-1/2,j}\rho^n_{i-1/2,j}$, $\rho^n_{j+1}$, $\phi_{i+i,j}$, and $\phi_{i,j+i}$). Because of the $+\frac{\Delta t}{\Delta y}$ sign, the $y$-flux difference adds to the gravitational source instead of canceling it, violating 2D discrete hydrostatic equilibrium.
- **Counterexample** ([`SchemesExtensions.lean`](Papers/arxiv_2203_14596/SchemesExtensions.lean)): `not_printedFslpStep2D_hydrostatic_invariant` constructs an admissible ideal-gas ($\gamma = 5/3$) 2D discrete hydrostatic equilibrium ($\rho \equiv 1$, $u = v \equiv 0$, $p(i, j) = 2$ for $j \le 0$ and $1$ for $j > 0$, $\phi(i, j) = 0$ for $j \le 0$ and $1$ for $j > 0$) and proves that `printedFslpStep2D` (carrying the printed $+\Delta t / \Delta y$ sign) fails to preserve equilibrium at $(0, 0)$ for every $\Delta t \neq 0$, $\Delta y \neq 0$.
- **Amended theorem** ([`SchemesExtensions.lean`](Papers/arxiv_2203_14596/SchemesExtensions.lean)): `fslpStep2D_hydrostatic_invariant` uses $-\frac{\Delta t}{\Delta y}$ (together with the $\Delta t$ source factor and $v$-differences in $\Pi^{*,\theta^y}$) and preserves every 2D discrete hydrostatic equilibrium.

---

### 8. Non-diagonalizability at sonic resonance in the off-equilibrium relaxation system

- **Source location**: Section 7 (Proposition 7.1, `main.tex` lines 1728–1733) and Appendix D (`main.tex` lines 3915–3925).
- **Note**: The off-equilibrium ($\nu = 0$) relaxation system is stated unconditionally to be hyperbolic, with acoustic right eigenvectors $\mathbf{r}_{\pm}$ written with denominators $\rho^P u^P \mp a$ (or $\alpha \rho^P u^P \mp (1 - \alpha)a$ for general $\alpha \in (0, 1)$). When sonic resonance $\alpha \rho^P u^P = \pm(1 - \alpha)a$ occurs, the advection eigenvalue $u^P / (1 - \alpha)$ collides with an acoustic eigenvalue $\pm a / (\alpha \rho^P)$, raising the algebraic multiplicity to $5$ while the geometric multiplicity drops to $4$, so the matrix is not diagonalizable over $\mathbb{R}$.
- **Counterexample** ([`RelaxationEigenstructure.lean`](Papers/arxiv_2203_14596/RelaxationEigenstructure.lean)): `not_relaxationMatrix_diagonalizable_at_sonic_resonance` exhibits an admissible supersonic ideal-gas state ($\gamma = 5/3$, $\alpha = 1/2$, $\rho^P = \rho^A = 1$, $e^P = 3/5$, $p^P = 2/5$, $(c^P)^2 = 2/3 < 1 = a^2$, $u^P = 1$, satisfying $\alpha \rho^P u^P = (1 - \alpha)a$) at which every eigenvector of `relaxationMatrix` lies in the hyperplane $w_0 + w_1 + w_3 = 0$, ruling out any $11$ linearly independent or spanning eigenvectors.
- **Amended theorem** ([`RelaxationEigenstructure.lean`](Papers/arxiv_2203_14596/RelaxationEigenstructure.lean)): `relaxationMatrix_hyperbolic` proves hyperbolicity (a spanning basis of $11$ linearly independent real eigenvectors) under non-degeneracy ($\alpha \neq 0$, $1 - \alpha \neq 0$, $\rho^P \neq 0$, $a \neq 0$) and the non-resonance hypotheses $\alpha \rho^P u^P \neq \pm(1 - \alpha)a$.

---

### 9. Positivity of second-order MUSCL-FSLP under primitive-variable reconstruction and half-CFL

- **Source location**: Section 6.2 (Eqs. (64) and (66), `main.tex` lines 1300–1356).
- **Note**: Section 6.2 defines the second-order scheme Eq. (64) by reconstructing the primitive variables $\mathbf{V} = (\rho, u, p)$ in each cell with a slope limiter such as minmod and mapping to conservative interface traces via $\mathbf{U}_{j+1/2,-}^{n,HO} = H(\tilde{\mathbf{V}}_j^n(x_{j+1/2}))$ and $\mathbf{U}_{j-1/2,+}^{n,HO} = H(\tilde{\mathbf{V}}_{j-1}^n(x_{j-1/2}))$, and states (lines 1351–1356) that density and internal-energy positivity follow from first-order stability under the cell-centered half-CFL condition Eq. (66). Because $H(\rho, u, p) = (\rho, \rho u, \rho e^{\mathrm{EOS}}(1/\rho, p) + \frac{1}{2}\rho u^2)$ is nonlinear (strictly convex in $u$), primitive-variable reconstruction violates the conservative cell-average identity $\frac{1}{2}(\mathbf{U}_{j,-}^{HO} + \mathbf{U}_{j,+}^{HO}) = \mathbf{U}_j^n$ required by the Bouchut subcell-averaging decomposition, and can produce negative updated total and internal energy even when every standing admissibility, $\mathcal{T}_{L,R}^* > 0$, interval subcharacteristic, low-Mach compatibility, cell-centered half-CFL, and subgrid half-CFL hypothesis holds. Moreover, even when reconstructing conservative variables componentwise via minmod (`musclStateLeft`, `musclStateRight`), reconstructed interface traces need an explicit admissibility condition (`Uminus j ∈ admissibleSet`, `Uplus j ∈ admissibleSet`) on strong velocity gradients.
- **Counterexamples** ([`MUSCLWitnesses.lean`](Papers/arxiv_2203_14596/MUSCLWitnesses.lean)): `not_primMusclFslpStep_admissible_of_half_cfl` constructs an ideal-gas ($\gamma = 5/3$) rarefaction profile ($\rho \equiv 1$, $p \equiv 1/100$, $\phi \equiv 0$, $\theta \equiv 1$, $K = 11/10$, $u_j = -2$ for $j \le -1$, $u_0 = 0$, $u_j = 2$ for $j \ge 1$, $\Delta x = 1$, $\Delta t = 1/10$) for which `primMusclStateLeft` and `primMusclStateRight` satisfy every standing admissibility, $\mathcal{T}_{L,R}^* > 0$, interval subcharacteristic, low-Mach compatibility, and both cell-centered and subgrid half-CFL conditions yet `(musclFslpStep ... 0).2.2 < 0` and `musclFslpStep ... 0 ∉ admissibleSet`. Complementarily, `not_musclStateLeft_admissible_of_admissible` shows that componentwise conservative minmod reconstruction `musclStateLeft U 0` exits `admissibleSet` on admissible cell data with $u = -10, 0, 10$ and $e \equiv 3/200$.
- **Amended theorems** ([`Stability.lean`](Papers/arxiv_2203_14596/Stability.lean)): `musclFslpStep_admissible` proves admissibility preservation for any interface traces satisfying conservative cell-average preservation `(1/2) • Uminus j + (1/2) • Uplus j = U j`, trace admissibility `Uminus j, Uplus j ∈ admissibleSet`, and the subdivided-grid half-CFL and subcharacteristic conditions; `musclFslpStep_conservative_admissible` specializes this directly to conservative minmod reconstruction (`musclStateLeft`, `musclStateRight`).

## Source & Attribution

- **Title**: *Recasting an operator splitting solver into a standard finite volume flux-based algorithm. The case of a Lagrange-Projection-type method for gas dynamics*
- **Author(s)**: Rémi Bourgeois, Pascal Tremblin, Samuel Kokh, Thomas Padioleau
- **Copyright**: Copyright © 2022 Rémi Bourgeois, Pascal Tremblin, Samuel Kokh, Thomas Padioleau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.14596v3 (`arXiv:2203.14596v3`); arXiv math.NA (initial submission 2022-03-28 in `SOURCE_LICENSE.txt`; formalized from the staged revised e-print `main.tex`, updated 2023-10-27)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers every mathematical definition, construction, lemma, proposition, and theorem in `main.tex` (`arXiv:2203.14596`, initial submission 2022-03-28, revised e-print source), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Flow model, Weyl equation-of-state axioms, Callen extensive entropy, ideal-gas realization for adiabatic index $\gamma > 1$ (Section 8 EOS), admissibility of $(\rho, \rho u, \rho E) \in \Omega$, and Appendix A concavity/convexity theorems (Section 2, Section 8, Appendix A).
- 1D OSLP and FSLP finite-volume schemes, modified-transport recasting from two-step OSLP to FSLP, exact discrete mass conservation, discrete hydrostatic well-balancing, general $N$-part convex flux splitting and optimal CFL weights, equivalence between FSLP and the $\alpha$-convex combination of pressure and advection substeps, second-order MUSCL admissibility preservation, and 2D directional FSLP well-balancing (Sections 2–4, 5.1–5.2, 6.2–6.3).
- Well-balanced approximate Riemann solver for the pressure subsystem and its $\theta$-modified all-regime extension, Rankine–Hugoniot relations, integral consistency, acoustic Riemann invariants, positivity of $\mathcal{T}_k^*$, internal-energy lower bounds under the subcharacteristic condition, and discrete entropy stability (Sections 5.3–5.5, Appendices B and C).
- Non-dimensional low-Mach finite-volume truncation bounds ($O(\Delta t) + O(\Delta x / \mathrm{Ma})$ in momentum and $O(\Delta t) + O(\mathrm{Ma}\,\Delta x)$ in energy when $\Delta x \le \mathrm{Ma}^2$), both non-asymptotically and via `Asymptotics.IsBigO` (Section 6.1, Appendix B).
- Suliciu-type relaxation PDE combination identities, conservative-to-quasilinear off-equilibrium ($\nu = 0$) PDE reduction to $\partial_t \mathbf{W} + \mathbf{M}(\mathbf{W})\partial_x \mathbf{W} = 0$, and full $11 \times 11$ eigenstructure, characteristic polynomial, linear independence of eigenvectors, hyperbolicity, and linear degeneracy of all 11 fields (Section 7, Appendix D).
- Non-degenerate ideal-gas intended-domain witnesses and compiling counterexamples for statement discrepancies (`## Formalization Notes`).

Beyond the perfect-gas EOS (`idealGasEOS`), Section 8 of the source paper reports empirical 1D/2D/3D CFD test-case simulations (Sod, Einfeldt two-rarefaction, isentropic vortex, Gresho vortex, 2D Riemann configuration 3, hydrostatic atmosphere, Rayleigh–Taylor instability, gravitational vortex) and GPU performance benchmarks.

## Section-to-Module Mapping

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2, Appendix A | [`EOS.lean`](Papers/arxiv_2203_14596/EOS.lean) | `WeylEOS`, `idealGasEOS`, `internalEnergyDensity`, `admissibleSet`, `convex_admissibleSet`, `specificEntropyConservative`, `strictConcaveOn_specificEntropyConservative`, `entropyFunctional`, `concaveOn_entropyFunctional`, `not_strictConcaveOn_totalEntropy`, `not_strictConcaveOn_entropyFunctional` |
| Sections 2–4, 5.1–5.2 | [`Schemes.lean`](Papers/arxiv_2203_14596/Schemes.lean) | `oslpStep`, `oslpAcoustic_then_transport_eq_oslpStep`, `oslpModifiedTransportStep`, `oslpAcoustic_then_modifiedTransport_eq_fslpStep`, `oslpStep_hydrostatic_invariant`, `convexSplitUpdate`, `optimal_convex_split_cfl`, `fslpFlux`, `fslpStep`, `fslpStep_eq_conservativeUpdate`, `fslpStep_mass_conservation`, `fslpStep_hydrostatic_invariant`, `convex_comb_pressure_advection_eq_fslp` |
| Sections 6.2–6.3 | [`SchemesExtensions.lean`](Papers/arxiv_2203_14596/SchemesExtensions.lean) | `musclStateLeft`, `musclStateRight`, `musclStateLeft_midpoint_musclStateRight`, `conservativeFromPrim`, `primMusclStateLeft`, `primMusclStateRight`, `musclFslpStep`, `musclFslpStep_eq_midpoint`, `fslpFluxX2D`, `fslpFluxY2D`, `fslpStep2D`, `fslpStep2D_hydrostatic_invariant`, `printedFslpStep2D`, `not_printedFslpStep2D_hydrostatic_invariant` |
| Appendices B, C (Riemann solver) | [`PressureRiemann.lean`](Papers/arxiv_2203_14596/PressureRiemann.lean) | `rpUStar`, `rpPiStar`, `rpPiStarTheta`, `rpTauLStar`, `rpTauRStar`, `rp_rankineHugoniot_left`, `rp_integralConsistency`, `rp_integralConsistency_theta`, `rp_hydrostatic_invariance`, `rp_riemannInvariant_e_left`, `rp_riemannInvariant_tau_left`, `rp_tauStar_pos_iff`, `rp_energy_ineq_left`, `rp_energy_ineq_theta_left`, `rp_modified_positivity_and_entropy` |
| Section 6.1, Appendix B (low-Mach) | [`LowMachTruncation.lean`](Papers/arxiv_2203_14596/LowMachTruncation.lean) | `pressureFVMomOp`, `pressureFVEnOp`, `pressure_lowMach_truncation`, `pressure_lowMach_truncation_nonvacuity_witness`, `pressure_lowMach_truncation_isBigO`, `not_pressureFVEnOp_eq_without_gravity_work` |
| Sections 5.3–5.5, 6.2 | [`Stability.lean`](Papers/arxiv_2203_14596/Stability.lean) | `pressureStep_eq_convexCombo`, `pressureStep_stability`, `advectionStepState_eq_linearCombo`, `advectionStep_admissible`, `advection_specific_convexCombo`, `advectionStep_entropy_ineq`, `fslp_stability`, `musclFslpStep_admissible`, `musclFslpStep_conservative_admissible` |
| Sections 5.3–5.5 (witnesses) | [`StabilityWitnesses.lean`](Papers/arxiv_2203_14596/StabilityWitnesses.lean) | `not_pressureStep_entropy_without_subchar`, `not_advectionStep_pos_of_printed_cfl`, `fslp_stability_intended_domain_witness` |
| Section 6.2 (witnesses) | [`MUSCLWitnesses.lean`](Papers/arxiv_2203_14596/MUSCLWitnesses.lean) | `musclFslpStep_admissible_intended_domain_witness`, `not_primMusclFslpStep_admissible_of_half_cfl`, `not_musclStateLeft_admissible_of_admissible` |
| Section 7, Appendix D (PDE reduction) | [`Relaxation.lean`](Papers/arxiv_2203_14596/Relaxation.lean) | `relaxed_combined_mass`, `relaxed_combined_momentum`, `relaxed_combined_energy`, `relaxed_combined_pressure`, `relaxed_combined_tau`, `relaxed_offEq_internal_energy`, `relaxed_offEq_stationary_invariants`, `relaxed_offEq_advection_transport`, `relaxationState`, `relaxationMatrix`, `relaxed_offEq_quasilinear` |
| Section 7, Appendix D (eigenstructure) | [`RelaxationEigenstructure.lean`](Papers/arxiv_2203_14596/RelaxationEigenstructure.lean) | `relaxationEigenvectors`, `relaxationMatrix_charpoly`, `relaxationEigenvectors_linearIndependent`, `relaxationMatrix_hyperbolic`, `relaxation_nonvacuity_witness`, `not_relaxationMatrix_diagonalizable_at_sonic_resonance`, `relaxation_linearlyDegenerate` |
| Umbrella export | [`../arxiv-2203.14596.lean`](Papers/arxiv_2203_14596/) | Re-exports all ten modules under `Papers.arxiv_2203_14596` |

## Formalization Notes and Typographical Notes

Nine analytical statement discrepancies in `arXiv:2203.14596` are documented with compiling Lean counterexamples and sharp amended theorems in `## Formalization Notes` (strict concavity of homogeneous entropies, swapped advection CFL indices, sufficiency of $K = 1.1$ in place of the interval subcharacteristic bound, the missing square on $a$ in the $\mathcal{T}_k^*$ Riemann invariant, the omitted gravitational work term in the low-Mach energy truncation residual, sign inversion in the Appendix C Riemann solver entropy inequality, the $+\Delta t/\Delta y$ sign inversion in the 2D FSLP update, non-diagonalizability of the off-equilibrium relaxation matrix at sonic resonance, and failure of primitive-variable minmod MUSCL positivity under the half-CFL condition).

In addition, several typographical conventions in `main.tex` are normalized silently in the corresponding Lean definitions:
- Section 4 (`\label{sub updates}`, `\label{defupdate}`): `convexSplitUpdate` uses the standard positive-flux sign matching Section 5 and sums over $1 \le p \le N$ rather than starting at $p = 0$.
- Section 5.5 proof: `fslp_stability` defines cell-local $\alpha_j = \frac{1}{2}(1 + \frac{\Delta t}{\Delta x}(c_j - v_j)) \in (0, 1)$, handling $v_j = 0$ uniformly and combining $\mathbf{U}_j^P$ and $\mathbf{U}_j^A$ with weights $(\alpha_j, 1 - \alpha_j)$ rather than $1/2$.
- Section 6.2 (`main.tex` line 1344): `musclFslpStep` averages the left and right reconstructed interface densities $\frac{1}{2}(\rho_{j+1/2,-}^{n,HO} + \rho_{j+1/2,+}^{n,HO})$ (rather than repeating $\rho_{j+1/2,-}^{n,HO}$ twice) and uses the centered cell gravitational potential difference $\phi_{j+1} - \phi_j$ across interface $j + 1/2$ so that the Bouchut subcell-midpoint decomposition (`musclFslpStep_eq_midpoint`) holds identically.
- Section 6.3 (`\label{unsplit method 2D}`, `\label{u*p*2D}`): besides the $+\Delta t / \Delta y$ sign recorded in `## Formalization Notes`, `fslpStep2D` includes the $\Delta t$ factor on the 2D gravity source, evaluates $\Pi_{i,j+1/2}^{*,\theta^y}$ with $v$ instead of $u$, and normalizes stencil indices $(i, j \pm 1)$ so 2D discrete hydrostatic invariance holds.
- Appendix A (`\label{Omega is convex}`(a)): `internalEnergyDensity_convexCombo_sub` records the exact nonnegative remainder in the concavity proof for $\Lambda$ without the typographical $\sum_{k=1,2} \theta_k (\rho E)_k$ term or omitted $1/2$ factor.
- Appendix B (integral consistency) and Appendix C ($\theta$-modified flux identity): `rp_integralConsistency` uses $u_R - u_L$ on the left-hand side of the $\rho\Pi$ and $\rho\mathcal{T}$ rows (matching the $\theta$-modified integral form in Appendix C), and `rp_numericalFlux_theta` includes the $(1/2)$-averaging factor matching the pressure-system flux definition.
- Appendix D (`main.tex` line 3739): `relaxed_offEq_internal_energy` records the exact sign $\partial_t(\rho^P \Pi^P / a^2) = -\frac{1}{\alpha}\partial_x u^P$ (at $\alpha = 1/2$, $-2\partial_x u^P$, supplying the omitted minus sign in $2\partial_x u^P = \partial_t(\rho^P \Pi^P / a^2)$ that is used immediately in the stationary acoustic invariants of Appendix D).
