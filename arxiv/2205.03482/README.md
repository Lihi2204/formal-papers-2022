# Resonant Poynting Vector Field Singularities (`arXiv:2205.03482v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. I. Tribelsky and B. Y. Rubinstein, *Nature of the Poynting Vector Field
Singularities in Resonant Light Scattering by Nanoparticles*, `arXiv:2205.03482v2` (*Nanomaterials*
2022, 12(11), 1878, compiled source `nanomaterials.tex`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

Statement discrepancies and side-condition refinements observed while formalizing M. I. Tribelsky
and B. Y. Rubinstein, *Nature of the Poynting Vector Field Singularities in Resonant Light
Scattering by Nanoparticles* (`arXiv:2205.03482v2`, *Nanomaterials* 2022, 12(11), 1878, compiled
source `nanomaterials.tex`).

1. **Sign-reversal slip in the 2D divergence-free saddle vs. center condition
   (`nanomaterials.tex`, Section 3.2, line 316)**:
   - *Compiled text*: After writing the trace-zero eigenvalue formula
     $\kappa_{1,2} = \pm \sqrt{s_{xx}^2 + s_{xy} s_{yx}}$ (Eq. `(15)`, , line
     313), line 316 classifies non-degenerate singular points as saddles at $s_{xx}^2 > s_{xy} s_{yx}$
     and centers at $s_{xx}^2 < s_{xy} s_{yx}$.
   - *Discrepancy*: Rearranging $s_{xx}^2 + s_{xy} s_{yx} > 0$ (real eigenvalues, saddle) and
     $s_{xx}^2 + s_{xy} s_{yx} < 0$ (purely imaginary eigenvalues, center) requires negating
     $s_{xy} s_{yx}$: the exact sharp conditions are $s_{xx}^2 > -s_{xy} s_{yx}$ (i.e.,
     $s_{xx}^2 + s_{xy} s_{yx} > 0$) for saddles and $s_{xx}^2 < -s_{xy} s_{yx}$ (i.e.,
     $s_{xx}^2 + s_{xy} s_{yx} < 0$) for centers.
   - *Counterexamples and sharp statement*:
     - [`counterexample_line316_sign_slip`](Papers/arxiv_2205_03482/Cylinder2D.lean) constructs two explicit smooth lossless
       2D TE monochromatic Maxwell solutions at $k = \varepsilon = \mu = 1$ with non-degenerate
       planar singularities at the origin: the first satisfies $s_{xx}^2 = 0 > -1 = s_{xy} s_{yx}$
       but is a planar **center** (not a saddle), while the second satisfies
       $s_{xx}^2 = 0 < 1/4 = s_{xy} s_{yx}$ but is a planar **saddle** (not a center).
     - [`saddle_or_center_of_div2D_zero`](Papers/arxiv_2205_03482/Cylinder2D.lean) proves the repaired sharp dichotomy
       ($s_{xx}^2 + s_{xy} s_{yx} > 0$ iff saddle; $s_{xx}^2 + s_{xy} s_{yx} < 0$ iff center).

2. **Unrestricted 3D correspondence between field-/polarization-induced singularities and
   vortices/saddles (`nanomaterials.tex`, Conclusions Bullet 2,
   line 348, and Section 3.2, line 329)**:
   - *Compiled text*: Conclusions Bullet 2 states without additional side conditions that in 3D
     problems optical vortices are field-induced singularities while saddles are
     polarization-induced; Section 3.2 (line 329) similarly aligns centers with field-induced
     singularities and saddles with polarization-induced singularities without restricting to the
     matching field component (H-field-induced for TE, E-field-induced for TM, and
     $\mathrm{Re}\,\varepsilon \neq 0$ for TE).
   - *Discrepancy*: Even for smooth lossless vacuum monochromatic Maxwell fields with exact
     E-oscillation mirror symmetry across $y = 0$, the unrestricted 3D converse fails in both
     directions unless the transversal normal derivatives $\partial_y H_{x,z}$ and $\partial_y E_y$
     are suitably controlled. Likewise, in 2D TE scattering an E-field-induced singularity (where
     $\mathbf{E} = 0$ and $H_z \neq 0$) can be a saddle rather than a center, and at the
     epsilon-near-zero point $\varepsilon = 0$ even E-field-induced or polarization-induced 2D TE
     singularities can be planar centers.
   - *Counterexamples and repaired sufficient criteria*:
     - [`counterexample_3D_polarizationInduced_focusSaddle`](Papers/arxiv_2205_03482/MaxwellClassification3D.lean) exhibits a
       smooth lossless E-oscillation mirror-symmetric vacuum Maxwell field whose origin is a
       non-degenerate **polarization-induced 3D focus-saddle**.
     - [`counterexample_3D_hFieldInduced_saddle`](Papers/arxiv_2205_03482/MaxwellClassification3D.lean) exhibits a smooth
       lossless E-oscillation mirror-symmetric vacuum Maxwell field whose origin is a
       non-degenerate **H-field-induced 3D in-plane saddle**.
     - [`counterexample_2D_TE_eFieldInduced_saddle`](Papers/arxiv_2205_03482/MaxwellClassification3D.lean) exhibits a smooth
       lossless 2D TE vacuum Maxwell field whose origin is a non-degenerate **E-field-induced 2D
       planar saddle**.
     - [`cylinderTE_epsZero_counterexample`](Papers/arxiv_2205_03482/PolarizationClassification2D.lean) exhibits smooth 2D
       TE Maxwell fields at $\varepsilon = 0$ whose origin is a non-degenerate planar center while
       being E-field-induced or polarization-induced.
     - [`focusSaddle3D_of_hFieldInduced_transversal_small`](Papers/arxiv_2205_03482/MaxwellClassification3D.lean),
       [`focusSaddle3D_of_eFieldInduced_transversal_small`](Papers/arxiv_2205_03482/MaxwellClassification3D.lean),
       [`planarSaddle_of_polarizationInduced_transversal_zero`](Papers/arxiv_2205_03482/MaxwellClassification3D.lean),
       [`planarSaddle_of_polarizationInduced_hOscillation_transversal_zero`](Papers/arxiv_2205_03482/MaxwellClassification3D.lean),
       [`cylinderTE_center_iff_hFieldInduced`](Papers/arxiv_2205_03482/PolarizationClassification2D.lean), and
       [`cylinderTM_center_iff_eFieldInduced`](Papers/arxiv_2205_03482/PolarizationClassification2D.lean) prove the exact
       amended theorems with explicit transversal-derivative and polarization hypotheses.

3. **Linearized center-to-focus perturbation in dissipative TM cylinders at $\mathbf{E}(p_0) = 0$
   (`nanomaterials.tex`, Section 3.2, line 325)**:
   - *Compiled text*: Section 3.2 (line 325) states that when $\mathrm{Im}\,\varepsilon \neq 0$,
     closed streamline loops inside the cylinder are forbidden and "the center-type
     singularities in the cylinder must transform into foci."
   - *Discrepancy*: Nonlinearly, Bendixson–Green divergence exclusion holds globally even when
     isolated $\mathbf{E} = 0$ zeros lie inside a loop
     ([`no_closed_streamline_of_dissipative_cylinder`](Papers/arxiv_2205_03482/DissipativeCylinder2D.lean)). However, in a
     non-magnetic ($\mu = 1$) dissipative TM cylinder at an E-field-induced singularity
     $\mathbf{E}(p_0) = 0$, the Poynting divergence
     $\mathrm{div}\,\mathbf{S}(p_0) = -k\,\mathrm{Im}\,\varepsilon\,\|\mathbf{E}(p_0)\|^2$ vanishes
     at $p_0$, so the **linearized** 2D Poynting Jacobian remains a traceless planar center
     (`IsPlanarCenter`, `¬ IsPlanarFocus`) rather than a hyperbolic linear focus.
   - *Counterexample and sharp statements*:
     - [`dissipative_perturbation_center_to_focus`](Papers/arxiv_2205_03482/DissipativeCylinder2D.lean) proves the
       linearized center-to-focus transformation under the sharp hypothesis
       $\mathbf{E}(\mathrm{embedXY}\,p_0) \neq 0$ (covering TE H-field-induced centers).
     - [`dissipative_tm_eFieldInduced_linear_center`](Papers/arxiv_2205_03482/DissipativeCylinder2D.lean) constructs an
       explicit smooth dissipative 2D TM monochromatic Maxwell solution ($k = \mu = 1$,
       $\varepsilon = 2i$) with an E-field-induced singularity at $0$ whose linearized 2D
       Jacobian has nonzero determinant and satisfies `IsPlanarCenter` and `¬ IsPlanarFocus`, while
       [`no_closed_streamline_of_dissipative_cylinder`](Papers/arxiv_2205_03482/DissipativeCylinder2D.lean) simultaneously
       forbids all simple closed streamline loops globally in $\mathbb{R}^2$.

## Source & Attribution

- **Title**: *Nature of the Poynting Vector Field Singularities in Resonant Light Scattering by Nanoparticles*
- **Author(s)**: Michael I. Tribelsky, Boris Y. Rubinstein
- **Copyright**: Copyright © 2022 Michael I. Tribelsky and Boris Y. Rubinstein (manuscript metadata `\copyrightyear{2022}`)
- **Source**: https://arxiv.org/abs/2205.03482 (`arXiv:2205.03482v2`); DOI: https://doi.org/10.3390/nano12111878; *Nanomaterials* 2022, 12(11), 1878
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every analytical definition, derivation, trajectory formula, Gauss–divergence cylinder flux law,
2D divergence-free saddle/center classification, dissipative Bendixson exclusion, and 2D/3D
field-induced vs. polarization-induced theorem in Sections 2–4 of `arXiv:2205.03482v2` (compiled
lines 180–355 of `nanomaterials.tex`) is formalized under standard
Lean axioms inside `namespace Papers.arxiv_2205_03482` on canonical `EuclideanSpace`, `Matrix`,
`MeasureTheory`, `ContDiffOn`, `PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus`,
`PaperLib.Analysis.Green.FluxDivergence`, and `PaperLib.Analysis.ODE.Bendixson` carriers.

The paper also discusses numerical Mathematica Mie-series plots and numerical checks at discrete
size/permittivity parameters (`Figures/Sphere_F.pdf` for $q = 0.3, \varepsilon = -2.17$,
`Figures/Cylinder_TE.pdf` for $q = 0.1, \varepsilon = -1$, `Figures/Cylinder_TM.pdf` for
$q = 0.3, \varepsilon = 16$, and numerical verification of Eq. `(11)` at $y = 0.1$,
$r \in [0.001, 0.2]$); those numerical plots and point evaluations are not mathematical theorems,
while the universal flux balance and asymptotic $r/2$ limit theorems are proved unconditionally for
all $C^1$/$C^2$ divergence-free fields, alongside closed-form smooth vacuum Maxwell witnesses. Three
discrepancies in the compiled text (the sign slip in line 316, unrestricted 3D/2D converses in
lines 329 and 348, and linear center-to-focus failure at $\mathbf{E}(p_0) = 0$ in dissipative TM
cylinders in line 325) are refuted by smooth Maxwell counterexamples and stated sharply in
`## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2205_03482/Defs.lean) | Monochromatic Maxwell system, Poynting field, dimensional/dimensionless streamlines, geometric vs. Poincaré criteria, field- vs. polarization-induced zeros, 3D/2D Jacobians, spectral parameters, cylinder averages, mirror symmetries, TE/TM cylinder setup (`Fig. 2`). |
| [`StreamlinesAnd3D.lean`](Papers/arxiv_2205_03482/StreamlinesAnd3D.lean) | Dimensionless streamline equivalence (`Eq. (1)`), pointwise Poynting divergence identity, invariant-plane Jacobian decoupling and Fréchet linearization (`Eqs. (2)–(5)`), cubic characteristic factorization (`Eqs. (6)–(7)`), exact integrated 3D trajectories (`Eqs. (8)–(9)`). |
| [`FocusSaddle3D.lean`](Papers/arxiv_2205_03482/FocusSaddle3D.lean) | 3D saddle, node-saddle, and focus-saddle classification (`|J_{11}| = 2|\gamma|`, Conclusion 6), 3D non-degenerate center exclusion, and geometric-Poincaré equivalence (Conclusion 1). |
| [`CylinderFlux3D.lean`](Papers/arxiv_2205_03482/CylinderFlux3D.lean) | 3D right circular cylinder Gauss–divergence flux balance, odd mirror symmetry of $S_y$, and symmetric absolute flux identity $2\pi r^2 |\langle S_y \rangle| = 4\pi r |y \langle S_r \rangle|$ (`Eq. (10)`). |
| [`UniversalFluxLimit.lean`](Papers/arxiv_2205_03482/UniversalFluxLimit.lean) | Exact linearized `r / 2` law, $C^2$ quantitative cylinder error bounds, and $C^1$ asymptotic universal limit $\lim_{(r,h)\to (0^+,0^+)} |\langle S_r \rangle / s_{yy}| / r = 1/2$ (`Eq. (11)`, Conclusion 3). |
| [`Cylinder2D.lean`](Papers/arxiv_2205_03482/Cylinder2D.lean) | Incident TE/TM plane waves, planar cross-section reduction and Fréchet linearization (`Eqs. (12)–(14)`), divergence-free 2D saddle/center dichotomy (`Eq. (15)`, Conclusion 5) with smooth Maxwell sign-slip counterexamples, and exact 2D trajectories and $\kappa \mapsto -\kappa$ invariance (`Eqs. (16)–(17)`). |
| [`DissipativeCylinder2D.lean`](Papers/arxiv_2205_03482/DissipativeCylinder2D.lean) | Bendixson–Green exclusion of closed streamlines in dissipative cylinders (allowing isolated $\mathbf{E} = 0$ singularities inside the loop), non-vanishing-$\mathbf{E}$ center-to-focus perturbation, and dissipative TM E-field-induced linear-center sharpness counterexample. |
| [`PolarizationClassification2D.lean`](Papers/arxiv_2205_03482/PolarizationClassification2D.lean) | Counter-propagating standing waves, 3D mirror-plane field-induced selection rules (Conclusion 4), localized 2D TE/TM center-iff-field-induced and polarization-induced saddle theorems, and $\varepsilon = 0$ sharpness witnesses. |
| [`MaxwellClassification3D.lean`](Papers/arxiv_2205_03482/MaxwellClassification3D.lean) | Localized 3D transversal criteria for focus-saddles and polarization-induced saddles, smooth lossless Maxwell counterexamples to unrestricted 3D/2D converses (Conclusion 2), and joint intended-domain non-vacuity witnesses. |
