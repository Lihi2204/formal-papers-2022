# A Block-Diagonal Form for Four-Component Operators Describing Graphene Quantum Dots

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2211.07568v1` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Formalization Notes

The following minor notational and indexing discrepancies were identified while formalizing the compiled source (`paper.tex`, `arXiv:2211.07568v1`):

1. **Spherical-angle parameterization convention for $\vec{\boldsymbol{\nu}}$ (`paper.tex:154, 186, 209, 496`)**:
   - In `paper.tex:154`, `186`, and `496`, the unit vector $\vec{\boldsymbol{\nu}}$ is parameterized using the latitude angle $\theta_\nu$ from the $(x, y)$-plane:
     $$\vec{\boldsymbol{\nu}}_{\mathrm{lat}}(\theta_\nu, \phi_\nu) = (\cos\phi_\nu \cos\theta_\nu,\; \sin\phi_\nu \cos\theta_\nu,\; \sin\theta_\nu)^\top.$$
   - In the proof of `Proposition 2.1` (`paper.tex:209`), $\vec{\boldsymbol{\sigma}}\cdot\vec{\boldsymbol{\nu}}$ is expanded as $\begin{pmatrix} \cos\theta_\nu & \sin\theta_\nu e^{-i\phi_\nu} \\ \sin\theta_\nu e^{i\phi_\nu} & -\cos\theta_\nu \end{pmatrix}$, which corresponds to the polar-angle parameterization $\vec{\boldsymbol{\nu}}_{\mathrm{pol}}(\theta_\nu, \phi_\nu) = (\cos\phi_\nu \sin\theta_\nu,\; \sin\phi_\nu \sin\theta_\nu,\; \cos\theta_\nu)^\top$, for which $U_{\vec{\boldsymbol{\nu}}} = (\exp(i\frac{\theta_\nu}{2}\sigma_2)\exp(i\frac{\phi_\nu}{2}\sigma_3)) \otimes \sigma_0$ (`paper.tex:187`) conjugates $\vec{\boldsymbol{\sigma}}\cdot\vec{\boldsymbol{\nu}}_{\mathrm{pol}}$ to $\sigma_3$. Under the latitude convention (`paper.tex:186`), replacing $\theta_\nu$ by $\frac{\pi}{2} - \theta_\nu$ yields $U'_{\vec{\boldsymbol{\nu}}} = (\exp(i(\frac{\pi}{4} - \frac{\theta_\nu}{2})\sigma_2)\exp(i\frac{\phi_\nu}{2}\sigma_3)) \otimes \sigma_0$.
   - **Formalization**: Both parameterizations and their respective block-diagonalizing unitaries are formalized in [`PauliKronecker.lean`](Papers/arxiv_2211_07568/PauliKronecker.lean) (`unitaryNuPolar`, `unitaryNuLat`), [`BoundaryMatrices.lean`](Papers/arxiv_2211_07568/BoundaryMatrices.lean) (`unitaryNuPolar_conj_boundaryMat4Polar`, `unitaryNuLat_conj_boundaryMat4Lat`), and [`DiracOperators.lean`](Papers/arxiv_2211_07568/DiracOperators.lean) (`unitaryConj_diracOp4Polar`, `unitaryConj_diracOp4Lat`).

2. **Sign in the valley-phase exponent for armchair boundary conditions (`paper.tex:319, 321, 324, 326`)**:
   - In `paper.tex:319`, the valley-cancellation condition at lattice site $\mathbf{r}_{nm} = n\mathbf{a}_1 + m\mathbf{a}_2$ is written $\Psi_X^+(\mathbf{r}_{nm}) = -e^{i(\mathbf{K}' - \mathbf{K})\cdot\mathbf{r}_{nm}} \Psi_X^-(\mathbf{r}_{nm})$ with $\mathbf{K} - \mathbf{K}' = \frac{2}{3}(\mathbf{b}_2 - \mathbf{b}_1)$ (`paper.tex:321`). Using $\mathbf{a}_i \cdot \mathbf{b}_j = 2\pi\delta_{ij}$, one obtains $(\mathbf{K}' - \mathbf{K})\cdot\mathbf{r}_{nm} = \frac{4\pi}{3}(n - m)$ (as in `paper.tex:326`), whereas `(5)` (`paper.tex:324`) and `paper.tex:348` write $e^{i\frac{4\pi}{3}(m - n)}$, which matches the phase ratios $\delta_A / \delta_B$ in the armchair edge table (`paper.tex:388-393`).
   - **Formalization**: The exact inner product $(\mathbf{K}' - \mathbf{K})\cdot\mathbf{r}_{nm} = \frac{4\pi}{3}(n - m)$ is proved in [`HoneycombTightBinding.lean`](Papers/arxiv_2211_07568/HoneycombTightBinding.lean) (`diracPointK'_sub_diracPointK_dot_unitCellCenter`), and the phase $\delta = -e^{i\frac{4\pi}{3}(m - n)}$ matching the armchair table is formalized in [`ArmchairWedges.lean`](Papers/arxiv_2211_07568/ArmchairWedges.lean) (`armchairPhase`, `armchairPhase_div_eq_ratio_of_isSameArmchairLine`).

3. **Transposed linear equations in the armchair edge table (`paper.tex:387-393`)**:
   - Under the primitive Bravais lattice vectors $\mathbf{a}_1 = \frac{a}{2}(\sqrt{3}, 1)^\top$ and $\mathbf{a}_2 = \frac{a}{2}(\sqrt{3}, -1)^\top$ (`paper.tex:538`), displacing by $2\mathbf{a}_1 - \mathbf{a}_2 = \frac{a}{2}(\sqrt{3}, 3)^\top$ traces an armchair edge at angle $60^\circ$ along which $n + 2m = c$ is constant, whereas displacing by $\mathbf{a}_1 - 2\mathbf{a}_2 = \frac{a}{2}(-\sqrt{3}, 3)^\top$ traces an armchair edge at angle $120^\circ$ along which $2n + m = c$ is constant. In `paper.tex:391-392`, the table prints $2n + m = c$ on the $60^\circ$ row and $2m + n = c$ on the $120^\circ$ row.
   - **Formalization**: [`ArmchairWedges.lean`](Papers/arxiv_2211_07568/ArmchairWedges.lean) (`armchairEdgeEq`, `isSameArmchairLine_iff_collinear`) proves the exact geometric collinearity equivalence for $n - m = c$ ($0^\circ$), $n + 2m = c$ ($60^\circ$), and $2n + m = c$ ($120^\circ$).

## Source & Attribution

- **Title**: *A Block-diagonal form for four-component operators describing Graphene Quantum Dots*
- **Author(s)**: Rafael D. Benguria, Edgardo Stockmeyer, Cristóbal Vallejos, Hanne Van Den Bosch
- **Copyright**: Copyright © 2022 Rafael D. Benguria, Edgardo Stockmeyer, Cristóbal Vallejos, Hanne Van Den Bosch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.07568 (`arXiv:2211.07568v1`); arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All substantive definitions, propositions, theorems, corollaries, figure constructions, and appendix derivations in `arXiv:2211.07568v1` (`paper.tex` and Figures 1–3) are formalized in `namespace Papers.arxiv_2211_07568`. The cited two-component background `Theorem*` in Section 1 (`paper.tex:137`, from Benguria–Fournais–Stockmeyer–Van Den Bosch 2017 and Schmidt 1995) is not reproved in Lean; instead, its conclusions are passed as explicit hypotheses (`hdomPlus`, `hdomMinus`, `hplus`, `hminus`) to the four-component reductions (`cor_domain_sobolev`, `diracOp4Lat_norm_sq_ge`, `cor_gap`), while `isEssentiallySelfAdjoint_diracOp4Lat_iff` reduces essential self-adjointness of $H_\Gamma$ directly to that of $T_{\eta_+}$ and $T_{\eta_-}$:

- **Section 1 & Section 2 (`BoundaryMatrices.lean`, `DiracOperators.lean`)**:
  - Two-component local boundary matrices $m_\eta(s) = \cos\eta\,(\boldsymbol{\sigma}\cdot\mathbf{t}(s)) + \sin\eta\,\sigma_3$ and four-parameter boundary matrices $M_\Gamma(s) = \sin\Lambda\,(\sigma_0 \otimes (\vec{\boldsymbol{\sigma}}\cdot\vec{\mathbf{n}}_1)) + \cos\Lambda\,((\vec{\boldsymbol{\sigma}}\cdot\vec{\boldsymbol{\nu}})\otimes(\vec{\boldsymbol{\sigma}}\cdot\vec{\mathbf{n}}_2))$.
  - Unbounded massless Dirac operators $T_\eta$ on $L^2(\Omega;\mathbb{C}^2)$ and $H_\Gamma$ on $L^2(\Omega;\mathbb{C}^4)$ with $C^1(\overline{\Omega})$ boundary-condition domains.
  - Explicit spinor-space unitary equivalence $U_{\vec{\boldsymbol{\nu}}} M_\Gamma U_{\vec{\boldsymbol{\nu}}}^* = m_{\eta_+} \oplus m_{\eta_-}$ and $U_{\vec{\boldsymbol{\nu}}} H_\Gamma U_{\vec{\boldsymbol{\nu}}}^* = T_{\eta_+} \oplus T_{\eta_-}$ with $\eta_\pm = -\Theta \pm (\pi/2 - \Lambda)$ (`Theorem 1.1` / `Proposition 2.1`).
  - Transfer of essential self-adjointness, operator-closure domain characterization $\mathrm{Dom}(\overline{H_\Gamma}) = U_{\vec{\boldsymbol{\nu}}}^*(\mathrm{Dom}(\overline{T_{\eta_+}}) \oplus \mathrm{Dom}(\overline{T_{\eta_-}}))$, and $H^1(\Omega)$ Sobolev regularity (`Corollary 2.2`).
  - Quadratic-form and spectral gap lower bound $\lvert\lambda\rvert^2 \ge \frac{2\pi}{\lvert\Omega\rvert} \min(B_{\eta_+}^2, B_{\eta_-}^2)$ (`Corollary 2.3`), deducing the four-component bound unconditionally from the two-component lower bounds of Benguria–Fournais–Stockmeyer–Van Den Bosch (2017).
- **Section 3 & Figures 1–3 (`HoneycombTightBinding.lean`, `ArmchairWedges.lean`)**:
  - Honeycomb Bravais lattice vectors $\mathbf{a}_1, \mathbf{a}_2$, reciprocal vectors $\mathbf{b}_1, \mathbf{b}_2$, Dirac points $\mathbf{K}, \mathbf{K}' = -\mathbf{K}$, and zigzag edge boundary matrices $M_{\mathrm{zigzag}} = \mp (\sigma_3 \otimes \sigma_3)$.
  - Armchair valley-mixing boundary matrix $M_{\mathrm{arm}}(\delta_A, \delta_B)$, compatibility criterion $\delta_A / \delta_B = t^2$ with unique valley rotation $\nu = t^* \delta_A$, and reduction to two copies of the infinite-mass Dirac operator $T_{\pi/2} \oplus T_{-\pi/2}$.
  - Armchair edge table ($0^\circ$, $60^\circ$, $120^\circ$), wedge corner matching condition $\delta_A(e_1)/\delta_A(e_2) = t(e_1)/t(e_2)$, impossibility of nontrivial corners meeting at an $A$- or $B$-site (including the Figure 2 configuration), and constructive verification that all four hexagon-center armchair wedges ($60^\circ$, $120^\circ$, $240^\circ$, $300^\circ$, Figure 3) share the same parameter $\nu$ across both edges.
- **Appendix A & Appendix B (`BoundaryMatrices.lean`, `HoneycombTightBinding.lean`)**:
  - Boundary-current vanishing identity $\langle u, (\sigma_0 \otimes (\boldsymbol{\sigma}\cdot\mathbf{n})) v \rangle = 0$ and complete Kronecker–Pauli classification showing that every Hermitian, involutive, traceless $4\times 4$ matrix anticommuting with $\sigma_0 \otimes (\boldsymbol{\sigma}\cdot\mathbf{n})$ belongs to the four-parameter family $M_\Gamma$ (`Appendix A`).
  - Continuum low-energy expansion of the nearest-neighbor honeycomb tight-binding Hamiltonian around $\pm\mathbf{K}$ to the four-component valley-isotropic Dirac operator $H = -i v_F (\sigma_0 \otimes (\boldsymbol{\sigma}\cdot\nabla))$ with $v_F = \frac{\sqrt{3}}{2} t a$ (`Appendix B`).

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sections 1–2, Appendix A (Pauli/Kronecker algebra) | [`Papers/arxiv_2211_07568/PauliKronecker.lean`](Papers/arxiv_2211_07568/PauliKronecker.lean) | `sigma0`–`sigma3`, `pauli2D`, `pauli3D`, `pauli3D_mul_pauli3D`, `anticomm_sigmaIndex_pauli3D`, `kron2`, `blockDiag2`, `spinorRotZ`, `spinorRotY`, `unitaryNuPolar`, `unitaryNuLat` |
| Sections 1–2 (Equations (2)–(3)), Appendix A | [`Papers/arxiv_2211_07568/BoundaryMatrices.lean`](Papers/arxiv_2211_07568/BoundaryMatrices.lean) | `boundaryMat2`, `boundaryMat4Polar`, `boundaryMat4Lat`, `etaPlus`, `etaMinus`, `unitaryNuPolar_conj_boundaryMat4Polar`, `unitaryNuLat_conj_boundaryMat4Lat`, `IsAdmissibleBoundaryMat`, `boundaryCurrent_eq_zero`, `exists_params_boundaryMat4Polar_of_isAdmissible` |
| Sections 1–2 (Theorem 1.1, Proposition 2.1, Corollary 2.2, Corollary 2.3) | [`Papers/arxiv_2211_07568/DiracOperators.lean`](Papers/arxiv_2211_07568/DiracOperators.lean) | `diracExpr2`, `diracExpr4`, `diracOp2`, `diracOp4Polar`, `diracOp4Lat`, `diracOp2DirectSum`, `unitaryDiracEquivPolar`, `unitaryDiracEquivLat`, `unitaryConj_diracOp4Lat`, `isEssentiallySelfAdjoint_diracOp4Lat_iff`, `cor_domain_sobolev`, `bEta`, `diracOp4Lat_norm_sq_ge`, `cor_gap` |
| Section 3, Figure 1, Appendix B | [`Papers/arxiv_2211_07568/HoneycombTightBinding.lean`](Papers/arxiv_2211_07568/HoneycombTightBinding.lean) | `latticeVec1`, `latticeVec2`, `recipVec1`, `recipVec2`, `diracPointK`, `diracPointK'`, `tbBlochFactor`, `tbHoppingA`, `tbHoppingB`, `fermiVelocity`, `toFourSpinor`, `fderiv_toFourSpinor_effDirac`, `zigzagBoundaryMatA`, `zigzagBoundaryMatB` |
| Section 3 (Armchair Edges), Figures 2–3 | [`Papers/arxiv_2211_07568/ArmchairWedges.lean`](Papers/arxiv_2211_07568/ArmchairWedges.lean) | `armchairPhase`, `armchairBoundaryMat`, `armchair_compatible_iff`, `armchair_reduces_to_infiniteMass`, `ArmchairEdgeDir`, `armchairEdge_ratio_eq_tangent_sq`, `armchairWedge_same_nu_iff`, `no_nontrivial_corner_at_siteA`, `no_nontrivial_corner_at_siteB`, `fig2_corner_armchairNu_ne`, `ArmchairWedgeType`, `wedge_armchairNu_eq` |
| Umbrella export | [`Papers/arxiv_2211_07568.lean`](Papers/arxiv_2211_07568/) | Re-exports all five submodules above |

See `## Formalization Notes` for minor notational and indexing discrepancies noted in `arXiv:2211.07568v1`.
