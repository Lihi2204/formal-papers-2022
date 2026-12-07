# Dynamics of a Rotated Orthogonal Gravitational Wedge Billiard (`arXiv:2206.04997v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
K. D. Anderson's paper *Dynamics of a Rotated Orthogonal Gravitational Wedge Billiard*
(`arXiv:2206.04997v1`).

## Source & Attribution

- **Title**: *Dynamics of a Rotated Orthogonal Gravitational Wedge Billiard*
- **Author(s)**: K. D. Anderson
- **Copyright**: Copyright © 2022 K. D. Anderson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.04997 (`arXiv:2206.04997v1`); DOI: https://doi.org/10.1142/S0218127423501365; International Journal of Bifurcation and Chaos, vol 33, no 12 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All proofs run in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero `megatheorem` dependencies. The configuration space is `Plane := EuclideanSpace ℝ (Fin 2)` and phase space is `Plane × Plane` equipped with `TauCeti.stdSymplecticForm`. Planar rotations and wall reflections link directly to `Dynamics.rotMatrix` and `Dynamics.reflectionMatrix` (`PaperLib.Dynamics.Billiard.PolygonalUnfolding`), and continuous Kronecker density reuses `UnitAddTorus.denseRange_pos_smul_torusMk` (`PaperLib.Dynamics.Torus.KroneckerContinuous`).

Every formalizable mathematical section of `manuscript_rowb_arxiv.tex` (`arXiv:2206.04997v1`, compiled up to `\end{document}`) is formalized directly on `Plane` and `Plane × Plane`, including:

- exact planar wedge geometry, coordinate frames, rotation matrices, and gravity projections;
- complete Liouville integrability (`TauCeti.SmoothTwoForm.IsIntegrableSystem`) of the decoupled 1D Hamiltonians $\tilde{H}_{\tilde{x}}$ and $\tilde{H}_{\tilde{y}}$ and exact global piecewise-parabolic bouncing flows;
- phase-space derivations of all four elastic collision maps ($F_A, G_A, F_B, G_B$), sliding-wall fixed-point dynamics, cross-wall fixed points, $\theta = \pi / 4$ period-1 coalescence, and the perpendicular period-2 orbit across all $\theta \in (0, \pi / 2)$;
- collision-timestamp maps, rational bounce-period conditions $\theta^* = \arctan(p/q)$, coprime $(p, q)$-periodic orbits with exact collision counts ($p$ on $\partial\mathcal{Q}_A$, $q$ on $\partial\mathcal{Q}_B$, $p + q$ total), vertex avoidance, period minimality, $(\theta, \bar{u})$ parameter symmetry, and Kronecker density on the invariant configuration rectangle;
- compiling counterexamples on genuine carriers for the compiled-source discrepancies documented in `## Formalization Notes` below, together with the repaired statements and downstream proofs in each section.

Informal prose commentary, bibliography, acknowledgements, and numerical PNG figure plots from the source manuscript are outside the formal mathematical statements.

## Formalization Notes

Every discrepancy below occurs strictly in compiled TeX prior to `\end{document}` in `manuscript_rowb_arxiv.tex` (`arXiv:2206.04997v1`) and is paired with both a compiling counterexample on `Plane` / `Plane × Plane` and the exact repaired statement and downstream proofs (no downstream results are omitted):

1. **Left-Hand Wall Boundary Sign** (`manuscript_rowb_arxiv.tex:168-180`, ):
   The manuscript prints $\mathcal{Q}_B = \{(x, y) : x < 0,\; y \ge x\tan(\theta)\}$ and $\partial\mathcal{Q}_B = \{(x, y) : x \le 0,\; y = x\tan(\theta)\}$. For $\theta \in (0, \pi / 2)$ and $x < 0$, $x\tan(\theta) < 0$ enters the third quadrant and makes an obtuse angle $\pi / 2 + 2\theta$ with $\partial\mathcal{Q}_A$ (`printedWallB_not_orthogonal`), collapsing at $\theta = \pi / 4$ to the ray opposite $\partial\mathcal{Q}_A$ where $H(q, 0) < 0$ (`printedWallB_at_pi_div_four_collapses`). [Geometry.lean](Papers/arxiv_2206_04997/Geometry.lean) uses the orthogonal wall $y = -x\tan(\theta)$ (`regionQB`, `regionQBClosed`, `wallB`), matching $\bm{\tilde{e}}_\theta = (-\cos\theta, \sin\theta)$ and $\varphi = \pi - \theta$ in Appendix A (`mem_allowedRegion_iff_wedgeCoords`).

2. **Collision Map Sign Conventions and Printed $G_B$ Formula** (`manuscript_rowb_arxiv.tex:299-334`, –, and lines `472-476`, ):
   Eq (3) ($G_A$) writes $\bar{u}_{j+1} = \bar{u}_j + 2\bar{w}_j\tan(\theta)$ using the outward-normal $\mathcal{B}_R(\pi - \theta)$ sign ($\bar{w}_j \le 0$), whereas eq (4) ($F_B$) uses the inward-normal sign $\bar{w}_{j+1} = +\sqrt{2E - \bar{w}_j^2} \ge 0$ (`no_consistent_sign_chart_for_printed_maps`, `printedGA_ne_physical_inward`). Eq (5) ($G_B$) writes $\bar{u}_{j+1} = -\bar{w}_j - (\bar{u}_j - \bar{w}_{j+1})\cot(\theta)$ with $-\bar{w}_{j+1}$ inside the parentheses (`printedGB_ne_physical`), causing the printed fixed point eq (12) (`fpPrintedGB`) to coincide with eq (11) (`fpFB`) for all $\theta \in (0, \pi / 2)$, whereas the physical inward-normal fixed points satisfy `fpGBInward E θ = (-(fpFB E θ).1, (fpFB E θ).2)` and coincide iff $\theta = \pi / 4$ (`theta_pi_div_three_fpGB_ne_fpFB`, `fpGBInward_eq_fpFB_iff`). [CollisionMaps.lean](Papers/arxiv_2206_04997/CollisionMaps.lean) and [FixedPoints.lean](Papers/arxiv_2206_04997/FixedPoints.lean) formalize both the physical inward-normal maps (`mapFA`, `mapGAInward`, `mapFBInward`, `mapGBInward`) and the strict $\mathcal{B}_R(\pi - \theta)$ maps (`mapGAStrictR`, `mapFBStrictR`, `mapGBStrictR`).

3. **One-Dimensional Motion Equation Misprint** (`manuscript_rowb_arxiv.tex:414`, ):
   The manuscript prints $\tilde{u}(t) = \tilde{u}_0 - t\cos(\varphi)$ using the dynamic polar angle $\varphi$ rather than the fixed wedge angle $\theta$ (`freeFlight_uTilde_ne_cos_phi`). [Hamiltonian.lean](Papers/arxiv_2206_04997/Hamiltonian.lean) proves the exact Hamilton equation solution $\tilde{u}(t) = \tilde{u}_0 - t\cos\theta$ (`uTildeCoord_freeFlight`).

4. **General Period Ratio Requires $\sqrt{H_{\tilde{x}} / H_{\tilde{y}}}$** (`manuscript_rowb_arxiv.tex:536-559`, ):
   Eq (16) simplifies $T_A / T_B = (\tilde{u}_0 / \tilde{w}_0)\tan(\theta)$ to $\tan(\theta)$ by setting both wall speeds equal. In general, conservation of $H_{\tilde{x}}$ and $H_{\tilde{y}}$ gives $\tau_x / \tau_y = \sqrt{H_{\tilde{x}} / H_{\tilde{y}}}\tan(\theta)$ (`bouncePeriod_cos_div_sin`), reducing to $\tan\theta$ when $H_{\tilde{x}} = H_{\tilde{y}}$ (`bouncePeriod_cos_div_sin_eq_tan`). Thus irrational $\tan\theta$ can produce periodic orbits (`irrational_tan_periodic_orbit`) and rational $\tan\theta$ can produce non-periodic orbits (`rational_tan_irrational_period_ratio`).

5. **Density Holds in the Compact Invariant Rectangle, Not Full Configuration Space** (`manuscript_rowb_arxiv.tex:113-114`, `516-517`):
   Because $H_{\tilde{x}}$ and $H_{\tilde{y}}$ are conserved independently, every trajectory stays inside `invariantRect θ (Hx θ z₀) (Hy θ z₀)` (`bounceTrajW_mem_invariantRect`), which is strictly smaller than both `allowedRegion θ` and the total-energy sublevel (`invariantRect_ssubset_allowedRegion`, `invariantRect_ssubset_energySublevel`, `bounceTrajW_not_dense_in_hill_region`, `irrational_ratio_orbit_not_dense_in_hill_region`). [DenseOrbits.lean](Papers/arxiv_2206_04997/DenseOrbits.lean) proves exact Kronecker density on `invariantRect` (`dense_orbit_in_invariantRect`, `closure_range_bounceTrajW_pos_eq_invariantRect`).

6. **Fixed-Energy Perturbations $\bar{u}^* + \varepsilon$ vs. Fixed-Position Perturbations** (`manuscript_rowb_arxiv.tex:626-628`, `669-671`):
   Along $\partial\mathcal{Q}_A$ ($\tilde{y}_0 = 0$) at fixed total energy $E$ and fixed $\bar{w}_0 = \bar{w}^* = \sqrt{E}$, perturbing $\bar{u}^* \mapsto \bar{u}^* + \varepsilon$ (with $\tilde{x}_0$ adjusted to keep $H = E$) preserves $H_{\tilde{x}} = H_{\tilde{y}} = E / 2$, so the orbit at $\theta = \theta^*$ stays periodic (`perturbation_at_fixed_energy_periodic`, `critOrbit_u_perturb_fixedE_periodic`, `critOrbit_u_perturb_fixedE_not_dense`). Perturbing off the equal-energy locus—either by adjusting $\bar{w}_0$ at fixed $E$ (`exists_dense_perturb_fixedE`) or by perturbing $\bar{u}^* \mapsto \bar{u}^* + \varepsilon$ at fixed initial position `critOrbitPos E p q` (`exists_dense_u_perturb_fixedPos`)—alters $H_{\tilde{x}} / H_{\tilde{y}}$ and yields dense orbits arbitrarily close to `critOrbitInit`.

7. **Appendix A Typographic Misprints and Section 4 Period-2 Orbit Question** (`manuscript_rowb_arxiv.tex:777-780`, `791-792`, `848-854`, `672-675`):
   Appendix A prints $[\bm{p}]_W = [\tilde{u},\; \tilde{y}]^T$ (for $[\tilde{u},\; \tilde{w}]^T$), $[\bm{p}]_R = R_{\pi/2-\theta}^T[\bm{p}]_C = R_{\pi/2-\theta}^T R_\varphi[\bm{p}]_R$ (LHS should be $[\bm{p}]_W$), and $[\tilde{u},\; \tilde{w}]^T = [-\tilde{w},\; \tilde{u}]^T$ (RHS should be $[-\bar{w},\; \bar{u}]^T$); exact formulas are proved in [Frames.lean](Papers/arxiv_2206_04997/Frames.lean). For the Section 4 question on Figure 2(b), `perpBounce_period_two` ([FixedPoints.lean](Papers/arxiv_2206_04997/FixedPoints.lean)), `critOrbitInit_one_one`, `Hx_perpBounce_eq_Hy_iff`, and `perpBounce_traj_periodic` ([PeriodicOrbits.lean](Papers/arxiv_2206_04997/PeriodicOrbits.lean)) show that the perpendicular period-2 orbit persists for all $\theta \in (0, \pi / 2)$ with $H_{\tilde{x}} = E\cos^2\theta$, $H_{\tilde{y}} = E\sin^2\theta$, and equal bounce periods $2\sqrt{2E}$, intersecting `critOrbitInit` solely at $p = q = 1$ ($\theta = \pi / 4$).

## Module Structure

| Module | Paper Section(s) | Contents |
| :--- | :--- | :--- |
| [Papers/arxiv_2206_04997.lean](Papers/arxiv_2206_04997/) | Umbrella | Re-exports all ten formalization modules |
| [Geometry.lean](Papers/arxiv_2206_04997/Geometry.lean) | Section 2.1 | `Plane`, `basisC`, `erW`, `eθW`, repaired wedge regions `regionQA`, `regionQB`, `wallA`, `wallB`, `allowedRegion`, and wedge-frame equivalences |
| [Frames.lean](Papers/arxiv_2206_04997/Frames.lean) | Section 2.1, Appendix A | `rotMatrix` (`Dynamics.rotMatrix`), `rotEquiv`, `basisR`, `basisW`, `basisBInward`, change-of-basis matrices, and gravity projections |
| [Hamiltonian.lean](Papers/arxiv_2206_04997/Hamiltonian.lean) | Sections 2.2–2.3 | `billiardH`, `Hx`, `Hy`, 1D approximation limits, Poisson involution, Liouville integrability on `Plane × Plane`, `freeFlight`, and global configuration bounds |
| [BouncingFlow.lean](Papers/arxiv_2206_04997/BouncingFlow.lean) | Sections 2.3, 3.2 | `bouncePos1D`, `bounceVel1D`, `bounceTrajW`, continuity, energy conservation, interior ODE, and wall hit-time characterizations |
| [CollisionMaps.lean](Papers/arxiv_2206_04997/CollisionMaps.lean) | Section 2.2 | `reflectWallA`, `reflectWallB` (`Dynamics.reflectionMatrix`), `mapFA`, `mapGAInward`, `mapFBInward`, `mapGBInward`, `printedGB`, and free-flight derivations |
| [FixedPoints.lean](Papers/arxiv_2206_04997/FixedPoints.lean) | Section 3.1 | Sliding-wall `bounceTrajW` motion, `fpFB`, `fpGBInward`, `fpPrintedGB`, $\theta = \pi / 4$ period-1 coalescence, and `perpBounce_period_two` |
| [PeriodicOrbits.lean](Papers/arxiv_2206_04997/PeriodicOrbits.lean) | Sections 3.2, 4 | Bounce period ratio, collision-timestamp step lemmas, `thetaCrit`, `critOrbitInit`, `critPeriod`, `(p, q)` periodicity, collision counts, vertex avoidance, minimality, and `perpBounce_traj_periodic` |
| [DenseOrbits.lean](Papers/arxiv_2206_04997/DenseOrbits.lean) | Sections 3.2, 4 | `symMap`, `invariantRect`, `torusToWedge`, continuous Kronecker density, and fixed-energy vs. fixed-position perturbation results |
| [CounterexamplesGeometry.lean](Papers/arxiv_2206_04997/CounterexamplesGeometry.lean) | Sections 2.1–2.3, 3.1 | Compiling `Plane` and `Plane × Plane` counterexamples for `printedWallB`, collision-map sign charts, `printedGB`, and the `\cos\varphi` misprint |
| [CounterexamplesDynamics.lean](Papers/arxiv_2206_04997/CounterexamplesDynamics.lean) | Sections 3.2, 4 | Compiling `Plane × Plane` counterexamples for the period-ratio energy factor, invariant-rectangle confinement, and fixed-energy perturbation periodicity |
