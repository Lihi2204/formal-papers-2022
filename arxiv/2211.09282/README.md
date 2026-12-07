# Boundary Ferromagnetism in Zigzag Edged Graphene

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gordon W. Semenoff, *Boundary ferromagnetism in zigzag edged graphene*, *Journal of Mathematical Physics* **64**, 072301 (2023) (`arXiv:2211.09282v1`).

## Formalization Notes

All items below concern compiled text and equations in `edge_zigzag.tex` (up to `\end{document}` at line 943) of Gordon W. Semenoff, *Boundary ferromagnetism in zigzag edged graphene*, *J. Math. Phys.* 64, 072301 (2023) (`arXiv:2211.09282v1`). Each discrepancy is documented with a compiling Lean 4 counterexample on the paper's actual mathematical objects satisfying all standing assumptions, together with the repaired Lean 4 statement and proof.

### 1. Transposed Structure-Factor Phases in $A$-Sublattice Bulk Wavefunctions

- **Source location**: `edge_zigzag.tex`, Section II, equations `(\ref{1/2+})` and `(\ref{1/2-})` (lines 198–199 and 204–206), compared with tight-binding difference equations `(\ref{se1})` and `(\ref{se2})` (lines 180–186) and Appendix B (line 814).
- **Note**: In `(\ref{1/2+})` and `(\ref{1/2-})`, the positive- and negative-frequency $A$-sublattice bulk wavefunctions $\phi^{(\pm)}(k; A)$ place $S^*(k)/|S(k)|$ on $e^{i k_1 A_1}$ and $S(k)/|S(k)|$ on $e^{-i k_1 A_1}$, transposed relative to the tight-binding difference equations `(\ref{se1})`–`(\ref{se2})` and relative to Appendix B (line 814), which places $S(k)/|S(k)|$ on $e^{i k_1 A_1}$ and $S^*(k)/|S(k)|$ on $e^{-i k_1 A_1}$.
- **Lean counterexample**: `Papers.arxiv_2211_09282.bulkWaveAPaperTypo`, `Papers.arxiv_2211_09282.sum_bulkWaveB_pi_div_three_ne_bulkWaveAPaperTypo`, and `Papers.arxiv_2211_09282.exists_mem_brillouinHalfZone_sum_bulkWaveB_ne_bulkWaveAPaperTypo` in `Papers/arxiv_2211_09282/Wavefunctions.lean` prove that at $k = (\pi / 3, 0) \in \Omega^+$ and site $A(0, 0)$, the literal expression in `(\ref{1/2+})` violates the tight-binding difference equation.
- **Amended formalization**: `bulkWavePosA` and `bulkWaveNegA` in `Papers/arxiv_2211_09282/Wavefunctions.lean` use the consistent Appendix B (line 814) phase assignment ($S(k)/\|S(k)\|$ on $e^{i k_1 A_1}$ and $S^*(k)/\|S(k)\|$ on $e^{-i k_1 A_1}$) and satisfy `sum_bulkWavePosB_neighbours_eq`, `sum_bulkWaveNegB_neighbours_eq`, `sum_bulkWavePosA_neighbours_eq`, `sum_bulkWaveNegA_neighbours_eq`, and all completeness and contraction identities (`completeness_A`, `completeness_AB`, `contraction_bulkWaveNegA`).

### 2. Spin Polarization and $\mathrm{SU}(2)$ Orbit of General States in the Spin-$j$ Multiplet

- **Source location**: `edge_zigzag.tex`, Section I (line 74) and Section IV (lines 668–672).
- **Note**: The prose states that every state in the irreducible spin-$j$ ($j = N / 2$) ground-state representation has spin expectation vector $\langle \vec{J} \rangle = \hat{e} \frac{N}{2}$ for some unit vector $\hat{e} \in S^2$ and can be obtained from the highest-weight state by an $\mathrm{SU}(2)$ rotation. For $N \ge 2$ ($j \ge 1$), the $(N + 1)$-dimensional spin-$j$ representation contains lower-weight Dicke states ($m \neq \pm j$) whose spin expectation vectors have norm $|m| < N / 2$ (vanishing identically when $m = 0$ for even $N$) and which therefore cannot lie in the $\mathrm{SU}(2)$ orbit of a highest-weight state.
- **Lean counterexample**: For circumference $L = 5$ (where $N = 2$ and $j = 1$), `Papers.arxiv_2211_09282.unpolarizedEdgeSingletFive` in `Papers/arxiv_2211_09282/SpinSinglet.lean` constructs the normalized $k = 1$ ($m = 0$) Dicke singlet in `suNSingletSubspace (EdgeMode 5)` and proves `spinExpectationVec_unpolarizedEdgeSingletFive` ($\langle \vec{J} \rangle = 0$), `unpolarizedEdgeSingletFive_not_polarized`, and `unpolarizedEdgeSingletFive_not_in_su2_orbit`.
- **Amended formalization**: `Papers/arxiv_2211_09282/SpinSinglet.lean` and `Papers/arxiv_2211_09282/Ferromagnetism.lean` prove the sharp spin-expectation norm bound $\|\langle \vec{J} \rangle\| \le N / 2$ for every normalized state in the ground-state multiplet (`norm_spinExpectationVec_le_of_mem_suNSingletSubspace`) and prove that the coherent $\mathrm{SU}(2)$ orbit of the highest-weight state achieves every spin polarization direction $\hat{e} \in S^2$ with $\langle \vec{J} \rangle = \hat{e} \frac{N}{2}$ (`exists_coherent_singlet_polarized`, `exists_polarized_groundState_of_norm_eq_one`, `exists_polarized_coulomb_groundState_five`).

### 3. Sublattice Shift $-\hat{\delta}_1$ in Dual-Lattice Periodicity and Plane-Wave Orthogonality on $A$

- **Source location**: `edge_zigzag.tex`, Appendix A, line 731 and equation `(\ref{completeness1})` (line 791).
- **Note**:
  1. Line 731 states $e^{i b_i \cdot A} = 1$ alongside $e^{i b_i \cdot B} = 1$. Because $A(m, n) = B(m, n) - \hat{\delta}_1$ includes the sublattice basis shift $-\hat{\delta}_1 = (1, 0)$, one has $e^{i b_i \cdot A(m, n)} = e^{-2\pi i / 3} \neq 1$.
  2. Equation `(\ref{completeness1})` (line 791) writes $\int_\Omega \frac{d^2 k}{(2\pi)^2} e^{i \vec{k} \cdot \vec{A}} = \delta_{\vec{A}, 0}$ for a single site vector $\vec{A} = A(m, n)$ rather than for a difference $\vec{A} - \vec{A}' = A(m, n) - A(m', n')$. At $\vec{A} = A(0, 0) = (1, 0) \neq 0$, the integral equals $2\pi \neq 0$.
- **Lean counterexamples**: `Papers.arxiv_2211_09282.not_forall_exp_inner_dualVec_siteA` and `Papers.arxiv_2211_09282.integral_exp_inner_siteA_zero_zero` in `Papers/arxiv_2211_09282/ReciprocalLattice.lean`.
- **Amended formalization**: `exp_inner_dualVec_siteA_sub` and `integral_exp_inner_siteA_sub` in `Papers/arxiv_2211_09282/ReciprocalLattice.lean` prove exact dual-lattice periodicity and Brillouin-zone Fourier orthogonality on sublattice differences $A(m, n) - A(m', n')$.

### 4. Signs and Normal-Ordering Offsets in Section III & IV Contractions and Constraints

#### 4a. Sign of the Edge-Mode Deficit in Continuum Bulk Contraction `(\ref{id2})`

- **Source location**: `edge_zigzag.tex`, Section III, equation `(\ref{id2})` (lines 447–448).
- **Note**: Rearranging the $A$-sublattice completeness relation `(\ref{c2})`, $2 \int_{\Omega^+} \frac{d^2 k}{(2\pi)^2} |\phi^{(-)}(k; A)|^2 + \int \frac{dk_2}{2\pi} |\phi^{(0)}(k_2; A)|^2 = 1$, gives $2 \int_{\Omega^+} \frac{d^2 k}{(2\pi)^2} |\phi^{(-)}(k; A)|^2 - 1 = -\int \frac{dk_2}{2\pi} |\phi^{(0)}(k_2; A)|^2$ (matching `(\ref{id4})` at $A' = A$). Equation `(\ref{id2})` is printed with a $+$ sign in front of $\int \frac{dk_2}{2\pi} |\phi^{(0)}(k_2; A)|^2$.
- **Lean counterexample**: `Papers.arxiv_2211_09282.contraction_bulkWaveNegA_zero_zero_ne_paper_sign` in `Papers/arxiv_2211_09282/Contractions.lean` proves that at $A(0, 0)$, the left-hand side equals $-(1 - e^{-4\pi/\sqrt{3}}) < 0$ whereas the unsigned right-hand side is strictly positive.
- **Amended formalization**: `contraction_bulkWaveNegA` in `Papers/arxiv_2211_09282/Contractions.lean` and `inner_gammaStateEmbed_bulkDensity_inl` in `Papers/arxiv_2211_09282/DegeneratePerturbation.lean` prove the identity with the negative sign $-P(a, a)$.

#### 4b. Normal-Ordering Offset $-1 \cdot \delta_{q,0}$ vs. $-N \delta_{q,0}$ in Fourier Edge Constraints (–)

- **Source location**: `edge_zigzag.tex`, Section IV, equations `(\ref{constraint001})`, `(\ref{constraint002})`, and `(\ref{constraint003})` (lines 570, 579, and 586; cf. line 565).
- **Note**: In the Fourier transform $\sum_p e^{-i q p} \rho^{(0)}(p) |\Psi\rangle = 0$ of the zero-density constraint (note line 565 prints $e^{+i \frac{2\pi}{\sqrt{3}L} q A_2(m,n)}$ while line 570 writes $c_\sigma^\dagger(\ell) c_\sigma(\ell + q)$, corresponding to $e^{-i \frac{2\pi}{\sqrt{3}L} q A_2(m,n)}$), the normal-ordering offset $P_{\mathrm{edge}}^{(L)}(p, p) = \sum_\ell |\phi_\ell^{(0)}(p)|^2$ contributes $1 \cdot \delta_{q, 0}$ per mode $\ell$ (and $2 \cdot \delta_{q, 0}$ per reflected pair $\ell \leftrightarrow L - \ell$, matching the $-2$ in `(\ref{constraint006})` at line 594), rather than $-N \delta_{q, 0}$ inside the $\ell$-sum.
- **Lean counterexample**: `Papers.arxiv_2211_09282.fourier_edge_constraint_paper_offset_ne_zero_five` in `Papers/arxiv_2211_09282/Ferromagnetism.lean` proves that at $L = 5$ ($N = 2$), $q = 0$, $n = 0$, the $-N \delta_{q, 0}$ sum is nonzero on `highestWeightSinglet` even though $\rho^{(0)}(p)$ annihilates every state in `suNSingletSubspace (EdgeMode 5)`.
- **Amended formalization**: `fourier_edge_constraint_repaired` and `fourier_edge_constraint_paired` in `Papers/arxiv_2211_09282/Ferromagnetism.lean` prove the exact Fourier constraints with $-1 \cdot \delta_{q, 0}$ and $-2 \cdot \delta_{q, 0}$ (with `sum_exp_neg_cylinderEdgeChargeDensity` and `sum_exp_pos_cylinderEdgeChargeDensity` covering both sign conventions of the Fourier exponent), completing the Vandermonde reduction to `(\ref{constraint004})`–`(\ref{constraint008})`.

#### 4c. Extraneous $+E_0 \delta_{\gamma,\gamma'}$ Term in Bulk–Bulk Matrix Element `(\ref{bb})`

- **Source location**: `edge_zigzag.tex`, Section III, equation `(\ref{bb})` (lines 427–429).
- **Note**: Equation `(\ref{bb})` writes an additional $+ E_0 \delta_{\gamma, \gamma'}$ term in the bulk–bulk interaction matrix element $\langle \gamma | H_{\mathrm{int}} | \gamma' \rangle_{\mathrm{bulk-bulk}}$, even though $E_0 \delta_{\gamma, \gamma'}$ is the non-interacting $H_0$ expectation value already separated in `(\ref{curlyH})` (line 389) and omitted in `(\ref{bb1})` (lines 500–505) and `(\ref{int3})` (lines 510–515).
- **Lean counterexample**: `Papers.arxiv_2211_09282.fockInteractionHam_zero_gamma_inner_ne_vacuumEnergyE0` in `Papers/arxiv_2211_09282/EffectiveEdgeHam.lean` proves that at $V = 0$ on `zigzagRibbonHopping 5 1 1`, `fockInteractionHam 0` vanishes identically on `gammaStateEmbed` whereas `vacuumEnergyE0` is strictly negative.
- **Amended formalization**: `bulkBulkInteractionInner`, `fockInteractionHam_gamma_inner_eq_sum`, `bulkBulkInteractionInner_eq`, `fockInteractionHam_gamma_inner`, and `totalTightBindingHam_gamma_inner` in `Papers/arxiv_2211_09282/EffectiveEdgeHam.lean` establish the exact three-sector decomposition of $H_{\mathrm{int}}$ and the total first-order effective matrix $\mathcal{H}_{\gamma\gamma'} = \langle \gamma | h_{\mathrm{int}} | \gamma' \rangle + (E_0 + E^{(1)}) \langle \gamma | \gamma' \rangle$.

### 5. On-Site Lower Bound Required for Positivity of the Unscreened 3D Coulomb Interaction

- **Source location**: `edge_zigzag.tex`, Section I, lines 107–110 (`\mathcal{V}_{\rm Coulomb}`) and Section IV, lines 681–685.
- **Note**: Section I (lines 107–110) states that the unscreened 3D Coulomb potential $\mathcal{V}_{\rm Coulomb}(X, Y)$ (equal to $U_0$ for $X = Y$ and $\frac{e^2}{4\pi\epsilon |X - Y|}$ for $X \neq Y$) is a positive interaction kernel assuming only $U_0 > 0$ (with $\kappa := \frac{e^2}{4\pi\epsilon} > 0$, without any lower bound on $U_0 / \kappa$). On the $A$-sublattice of the $L$-periodic zigzag-bearded cylinder (`ZigzagCylinderA L` for $L \ge 2$), nearest-neighbour $A$-sites are separated by distance $\sqrt{3}$, so evaluating the quadratic form on the two-site dipole test vector $g = \delta_{(0,0)} - \delta_{(1,0)}$ yields $2(U_0 - \kappa / \sqrt{3})$. Consequently, $\mathcal{V}_{\rm Coulomb}$ fails to be a positive interaction kernel whenever $U_0 \le \kappa / \sqrt{3}$ — including positive on-site Hubbard repulsion $0 < U_0 \le \kappa / \sqrt{3}$ (such as $U_0 = 1/2 > 0$, $\kappa = 1$ on $L = 5$).
- **Lean counterexample**: `Papers.arxiv_2211_09282.not_isPositiveInteractionKernel_coulomb_of_le` in `Papers/arxiv_2211_09282/InteractionKernel.lean` proves `¬ IsPositiveInteractionKernel (coulombKernel U₀ κ (cylinderAPos (L := L)))` for every $L \ge 2$ and every $U_0 \le \kappa / \sqrt{3}$ (in particular at $L = 5$, $U_0 = 1/2 > 0$, $\kappa = 1$).
- **Amended formalization**: `isPositiveInteractionKernel_coulomb_cylinderAPos` and `isPositiveInteractionKernel_screenedCoulomb_cylinderAPos_zero_mu` in `Papers/arxiv_2211_09282/InteractionKernel.lean`, together with `ker_cylinderEdgeInteractionHam_coulomb`, `finrank_ker_coulomb_five`, and `exists_polarized_coulomb_groundState_five` in `Papers/arxiv_2211_09282/Ferromagnetism.lean`, establish kernel positivity and boundary ferromagnetism for the unscreened 3D Coulomb interaction under the explicit regularization condition $0 \le \kappa$ and $2\kappa < U_0$ (verified non-vacuously at $U_0 = 3$, $\kappa = 1$ on $L = 5$).

## Source & Attribution

- **Title**: *Boundary ferromagnetism in zigzag edged graphene*
- **Author(s)**: Gordon W. Semenoff
- **Copyright**: Copyright © 2023 Gordon W. Semenoff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.09282 (`arXiv:2211.09282v1`); DOI: https://doi.org/10.1063/5.0135165; *Journal of Mathematical Physics* **64**, 072301 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source**: `edge_zigzag.tex` (compiled lines 1–943 up to `\end{document}` at line 943; figure `zigzag-bearded.pdf`).
- **Mathematical scope**: Every definition, construction, equation, intermediate reduction, and theorem in Sections I–IV and Appendices A–B of the compiled paper is formalized inside `namespace Papers.arxiv_2211_09282` and exported via `Papers/arxiv_2211_09282.lean`.
- **Formalization notes**: Seven compiled statement discrepancies identified during formalization (phase conventions in `(\ref{1/2+})`–`(\ref{1/2-})`, spin polarization of lower-weight Dicke states vs. the coherent $\mathrm{SU}(2)$ orbit, sublattice shift $-\hat{\delta}_1$ in Appendix A `(\ref{completeness1})`, sign of the edge deficit in `(\ref{id2})`, normal-ordering offset in `(\ref{constraint001})`–`(\ref{constraint003})`, an extraneous $+E_0\delta_{\gamma,\gamma'}$ in `(\ref{bb})`, and the on-site lower bound $U_0 > 2\kappa \ge 0$ required for 3D Coulomb kernel positivity vs. $U_0 \le \kappa / \sqrt{3}$) are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

| Module | Mathematical Content |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2211_09282/Defs.lean) | Spin-$1/2$ fermionic Fock space on `⋀[ℂ] (ι → ℂ)`, CAR operators, orthonormal occupation basis, unitary second quantization, hopping operators, shifted charge density $\rho(X)$, and $\mathrm{U}(1)$ charge $Q$. |
| [`Lattice.lean`](Papers/arxiv_2211_09282/Lattice.lean) | Honeycomb sublattices $A$ and $B$, $L$-periodic zigzag-bearded cylinders, finite $L \times W$ zigzag-bearded ribbons with injective $T^\dagger$, and flat-band edge modes (–). |
| [`ReciprocalLattice.lean`](Papers/arxiv_2211_09282/ReciprocalLattice.lean) | Dual vectors $\vec{b}_i$, structure factor $S(k)$, Dirac points $\vec{K}_1, \vec{K}_2$, Brillouin zone $\Omega$, and Fourier orthogonality. |
| [`Wavefunctions.lean`](Papers/arxiv_2211_09282/Wavefunctions.lean) | Bulk dispersion and wavefunctions (–), edge wavefunctions, $\ell^2$ cylinder edge-mode orthonormality, and edge projectors $P(a, a')$. |
| [`Completeness.lean`](Papers/arxiv_2211_09282/Completeness.lean) | Continuum Lebesgue completeness relations on $L^2(\Omega^+)$ and $L^2(\mathbb{R})$ (–) and Appendix B Cauchy residue evaluation. |
| [`Contractions.lean`](Papers/arxiv_2211_09282/Contractions.lean) | Continuum quadratic bulk contractions on the Dirac sea (–) and discrete cylinder projector idempotence and rank. |
| [`InteractionKernel.lean`](Papers/arxiv_2211_09282/InteractionKernel.lean) | Positive two-body interaction kernels, finite-site spectral eigenfunction decomposition, Hubbard on-site positivity ($U_0 > 0$), and unscreened 3D Coulomb positivity on `ZigzagCylinderA L` ($U_0 > 2\kappa \ge 0$, with disproof for $U_0 \le \kappa / \sqrt{3}$). |
| [`ShiftSinglet.lean`](Papers/arxiv_2211_09282/ShiftSinglet.lean) | Half-filled $\mathfrak{su}(N)$-singlet subspace, symmetric Dicke bases, exact dimension $N + 1$, and spin-ladder action. |
| [`SpinSymmetry.lean`](Papers/arxiv_2211_09282/SpinSymmetry.lean) | Spin $\mathfrak{su}(2)$ generators $J^1, J^2, J^3$, `LieModule ℂ (sl (Fin 2) ℂ)` representation, Casimir operator $\vec{J}^2$, unitary $\mathrm{SU}(2)$ action, and $\mathrm{SO}(3)$ spin-expectation covariance. |
| [`SpinSinglet.lean`](Papers/arxiv_2211_09282/SpinSinglet.lean) | `LieModuleEquiv` with the standard $(N + 1)$-dimensional $\mathfrak{sl}(2, \mathbb{C})$ module (`TauCeti.Sl2Std ℂ`), irreducibility, Casimir eigenvalue $j(j + 1)$ ($j = N / 2$), sharp spin-expectation bound, and coherent $\mathrm{SU}(2)$ polarization. |
| [`FockHamiltonian.lean`](Papers/arxiv_2211_09282/FockHamiltonian.lean) | Bipartite tight-binding Hamiltonian $H_0$, two-body interaction $H_{\mathrm{int}}$, Heisenberg equations of motion, canonical SVD chiral mode resolution (, –, ), and Dirac-sea energy $E_0$. |
| [`DegeneratePerturbation.lean`](Papers/arxiv_2211_09282/DegeneratePerturbation.lean) | Single-particle bulk projectors $P_\pm$, projected edge field operators, offset edge charge density $\rho^{(0)}(a)$, projected interaction $h_{\mathrm{int}}$, bulk shift $E^{(1)}$, and Dirac-sea Wick contractions. |
| [`EffectiveEdgeHam.lean`](Papers/arxiv_2211_09282/EffectiveEdgeHam.lean) | Exact three-sector decomposition, evaluations, first-order effective matrix $\mathcal{H}_{\gamma\gamma'}$, positivity of $h_{\mathrm{int}}$, and ground-state energy $E_0 + E^{(1)}$ on the singlet multiplet. |
| [`Ferromagnetism.lean`](Papers/arxiv_2211_09282/Ferromagnetism.lean) | Semi-infinite cylinder edge field and density, norm-convergent $h_{\mathrm{int}}$, positivity kernel theorem, Fourier–reflection–Vandermonde commutator reduction (–), main boundary ferromagnetism theorem, Hubbard and Coulomb specializations, and $L = 5$ ($N = 2, j = 1$) witnesses. |

## Key Formalized Results

- **Chiral Mode Resolution and Dirac-Sea Energy** (`FockHamiltonian.lean`): `bipartiteTightBindingHam_eq_modeSum` and `bipartiteTightBindingHam_gamma_inner` diagonalize $H_0$ for any bipartite hopping matrix $T$ with injective $T^\dagger$ (verified for finite $L \times W$ zigzag-bearded graphene ribbons in `zigzagRibbonHopping_conjTranspose_mulVecLin_injective`) and establish $H_0 |\gamma\rangle = E_0 |\gamma\rangle$ with $E_0 = -2\sum_k \omega(k)$.
- **First-Order Degenerate Perturbation Reduction** (`EffectiveEdgeHam.lean`): `totalTightBindingHam_gamma_inner` proves $\langle \gamma | H_0 + H_{\mathrm{int}} | \gamma' \rangle = \langle \gamma | h_{\mathrm{int}} | \gamma' \rangle + (E_0 + E^{(1)}) \langle \gamma | \gamma' \rangle$, and `suNSingletSubspace_le_ker_projectedEdgeInteractionHam` shows that every half-filled $\mathfrak{su}(N)$-singlet achieves the minimum first-order energy $E_0 + E^{(1)}$ for any positive interaction kernel $V$.
- **Uniqueness, Irreducibility, and Ferromagnetic Polarization of the Ground-State Multiplet** (`SpinSinglet.lean`, `Ferromagnetism.lean`): `boundary_ferromagnetism_main` proves that on the $L$-periodic zigzag-bearded cylinder ($L \ge 5$) with any positive interaction kernel $V$ (instantiated for the Hubbard interaction with $U_0 > 0$ in `ker_cylinderEdgeInteractionHam_hubbard` and for the unscreened 3D Coulomb interaction with $U_0 > 2\kappa \ge 0$ in `ker_cylinderEdgeInteractionHam_coulomb`), the zero-energy ground-state space $\ker h_{\mathrm{int}}$ coincides with `suNSingletSubspace (EdgeMode L)`, has dimension $N + 1$ (`edgeModeCount L + 1`), is an irreducible $\mathfrak{sl}(2, \mathbb{C})$ representation with Casimir eigenvalue $j(j + 1)$ ($j = N / 2$), and contains a coherent $\mathrm{SU}(2)$ orbit of ferromagnetic states polarized along any unit vector $\hat{e} \in S^2$ with $\langle \vec{J} \rangle = \hat{e} \frac{N}{2}$ (`exists_polarized_groundState_of_norm_eq_one`, `exists_polarized_coulomb_groundState_five`).
