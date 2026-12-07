# Bicycling Geodesics are Kirchhoff Rods (`arXiv:2208.11242`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gil Bor, Connor Jackman, and Serge Tabachnikov, *"Bicycling geodesics are Kirchhoff rods"* (`arXiv:2208.11242`, `DOI: 10.1088/1361-6544/acd613`).

## Source & Attribution

- **Title**: *Bicycling geodesics are Kirchhoff rods*
- **Author(s)**: Gil Bor, Connor Jackman, Serge Tabachnikov
- **Copyright**: Copyright © 2022 Gil Bor, Connor Jackman, Serge Tabachnikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.11242 (`arXiv:2208.11242v3`); DOI: https://doi.org/10.1088/1361-6544/acd613; arXiv math.DG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, proposition, theorem, and corollary of `arXiv:2208.11242` (§1–§3.7 and Appendix A) is formalized in `Papers/arxiv_2208_11242/` inside `namespace Papers.arxiv_2208_11242` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms.
- The open conjecture `conj:rot` (§3.6, `main.tex:1319-1322`) on the monodromy half-angle branch `θI ≡ θM / 2 + π (mod 2π)` is formalized as the `Prop` definition `conj_rot_statement` (together with the proved half-angle dichotomy `rotAngle_half_or_half_add_pi`), and is not assumed anywhere.
- Numerical figures and illustrations in the preprint are non-theorem visual content; all mathematical claims accompanying them (elliptic integrals, curvature/torsion ranges, cylindrical coordinates, monodromy formulas, and global minimality obstructions) are proved symbolically.
- Five minor mathematical errata in the source preprint are documented with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2208_11242.lean` | Root export | Re-exports all 13 paper modules |
| `Papers/arxiv_2208_11242/Defs.lean` | §1–§2, §3.5–§3.7, App. A | Configuration space `BikeConfig n`, no-skid distribution `noSkidSpace`, `IsBicyclePath`, `frontLength`, `bikeCCDist`, `IsBicycleGeodesic`, `IsGlobalMinimizer`, `IsNormalBikeHam`, `kirchhoffRodODE`, `bikeGeodesicODE`, `killingMagField`, `IsSignedFrenetFrame`, `bicycleFlip`, elliptic/monodromy parameters |
| `Papers/arxiv_2208_11242/SubRiemannian.lean` | §2, §3.6 (`lemma:sR`) | Normal Hamiltonian paths are bicycle paths; bicycle flip `Φ(x, v) = (x - 2v, -v)` is a sub-Riemannian isometry preserving critical paths and global minimizers |
| `Papers/arxiv_2208_11242/KirchhoffMagnetic.lean` | §1–§2 (`eq:rods1`, `eq:rods2`) | Conservation of momentum `p` and `b`; real-analyticity of normal Hamiltonian geodesics; signed Frenet frame construction; Kirchhoff rod / bicycle geodesic ODE derivation; unit-circle counterexample to verbatim `eq:rods1` |
| `Papers/arxiv_2208_11242/SingularCurves.lean` | §2.3 (`prop:ab`, `lm:an`, `lm:rest`, Lemma L738; `main.tex:679–758`) | Annihilator kernel characterization (with zero-section counterexample and punctured-bundle repair) and classification of abnormal/singular bicycle curves (stationary back tracks) |
| `Papers/arxiv_2208_11242/VariationalFlow.lean` | §2.1–§2.3 (`main.tex:335–343, 679–768`) | First-variation Lagrange multiplier formulation and Hamiltonian flow equivalence for normal bicycle geodesics |
| `Papers/arxiv_2208_11242/Normality.lean` | §2.3 (`cor:ab`, `main.tex:763–768`) | Every bicycle geodesic in `ℝ^n` admits a normal Hamiltonian lift |
| `Papers/arxiv_2208_11242/MainTheorem.lean` | §1–§2, §3.1 (`thm:main`, `prop:ref`) | **Theorem `thm:main` (a)–(c)** (Kirchhoff rods, Killing magnetic trajectories, parameter realization), rigid-motion symmetry, and reflection symmetries (`prop:ref`) |
| `Papers/arxiv_2208_11242/Properties.lean` | §3.1–§3.4 (`prop:range`, `cor:range (a),(b),(e)`, `prop:planar`, `prop:closed`, `prop:bt`, `prop:inv`) | Curvature/torsion range bounds (with counterexamples & sharp repairs), planar curves (Euler elastica), closed tracks, back-track extrema, uniqueness of bicycle frame, and Kirchhoff scaling vs. bicycle torsion-shift involution |
| `Papers/arxiv_2208_11242/AppendixElliptic.lean` | App. A, §3.1 (`prop:exp`, `cor:range (c),(d)`) | Explicit Jacobi elliptic formulas for `κ²`, `κ`, `τ`, minimal periods `T = 2 K(k) / ω`, Euler soliton case `(a, b) = (1, 0)`, incomplete elliptic integrals `E`, `Π`, and unconditional mixed-sign torsion/curvature corollaries |
| `Papers/arxiv_2208_11242/CylindricalCoords.lean` | App. A (`eq:rcoords`–`eq:zmon`, `main.tex:1438–1466`) | Cylindrical coordinates about the magnetic axis `x₁ + ℝ p₀`, radial-curvature identity, and explicit elliptic-integral monodromy shift/angle formulas |
| `Papers/arxiv_2208_11242/Monodromy.lean` | §3.5 (`prop:mono`, `prop:screw`) | Signed-Frenet rigidity, uniqueness of proper rigid motions on non-linear curves, existence and uniqueness of monodromy `M`, and screw-axis coincidence with the magnetic axis |
| `Papers/arxiv_2208_11242/BacklundMonodromy.lean` | §3.6 (`lemma:param`, `lemma:cp`, `prop:bc`, `conj:rot`) | Bicycle-correspondence parameter preservation, curvature critical-point interchange, square-root screw motion `I` with `I² = M`, half-angle dichotomy, and statement of Conjecture `conj:rot` |
| `Papers/arxiv_2208_11242/GlobalMinimizers.lean` | §3.7 (`prop:global`) | Non-optimality of quasi-periodic non-linear unit-speed bicycle paths in `ℝ^n` (`n ≥ 2`) and periodic/antiperiodic bicycling geodesics in `ℝ³` |

### Supporting Reusable Library Module

- `PaperLib/Geometry/Euclidean/Chasles.lean`: Rodrigues axis-angle rotations (`rotAxisLinearIsometryEquiv`), 3D screw motions (`screwMotion3`), composition/axis-uniqueness lemmas, and Chasles' theorem (`exists_screwMotion3_of_det_eq_one`).

## Formalization Notes

This file records verified mathematical discrepancies in the compiled LaTeX source of Gil Bor, Connor Jackman, and Serge Tabachnikov, *"Bicycling geodesics are Kirchhoff rods"* (`arXiv:2208.11242`, `DOI: 10.1088/1361-6544/acd613`), together with compiling counterexamples and sharp repairs in `Papers/arxiv_2208_11242/`.

### 1. Factor of `2` in Kirchhoff Rod Equation (`eq:rods1`, `main.tex:191`)

- **Compiled statement**: Equation `eq:rods1` (`main.tex:191`) prints
  $$\kappa'' = \kappa\bigl[2 a_1 + \tau(\tau - a_2) - \kappa^2/2\bigr]$$
  alongside the energy integral `eq:energy` (`main.tex:196`),
  $$(\kappa')^2 + \tfrac{1}{4}(\kappa^2 - 2 a_1)^2 + \kappa^2(\tau - a_2)^2 = (a_4)^2,$$
  with `a_1 = (1 + a^2) / 2` (`eq:ab`, `main.tex:247`).
- **Discrepancy**: Differentiating `eq:energy` yields $\kappa'' = \kappa\bigl[a_1 + \tau(\tau - a_2) - \kappa^2/2\bigr]$ (with coefficient $a_1$, not $2 a_1$). At the unit circle $\kappa \equiv 1, \tau \equiv 0$ ($a = b = 0$, $a_1 = 1/2$, $a_2 = 0$), the printed right-hand side evaluates to $1 \cdot (2 \cdot \tfrac{1}{2} - \tfrac{1}{2}) = \tfrac{1}{2} \neq 0 = \kappa''$.
- **Counterexample**: `Papers.arxiv_2208_11242.not_verbatim_eq_rods1_unitCircle` (`KirchhoffMagnetic.lean`).
- **Repair**: `kirchhoffRodODE` (`Defs.lean`) uses the consistent coefficient $a_1$, which agrees with `eq:energy`, `eq:geods1` (`main.tex:238, 660`), and `thm:main` (`bikeGeodesicODE_iff_kirchhoffRodODE` in `KirchhoffMagnetic.lean`).

### 2. Zero-Section Degeneracy in Annihilator Kernel Characterization (`main.tex:738–739`)

- **Compiled statement**: The lemma in §2 (`main.tex:738–739`) states that a tangent vector $Y = (\dot{\mathbf{x}}, \dot{\mathbf{v}}, \dot{\mathbf{p}}, \dot{\mathbf{r}}) \in T_z \mathscr{D}^0$ satisfies $\iota_Y \omega \equiv 0 \pmod{\mathscr{D}^0}$ if and only if $\dot{\mathbf{p}} = \dot{\mathbf{r}} = \dot{\mathbf{x}} - \dot{\mathbf{v}} = 0$, without excluding the zero section $(\mathbf{p}, \mathbf{r}) = 0$.
- **Discrepancy**: At any point $z = ((0, \mathbf{e}_0), (0, 0)) \in \mathscr{D}^0$ on the zero section, the vector $Y = ((\mathbf{e}_0, 0), (0, 0)) \in T_z \mathscr{D}^0$ satisfies $\omega(Y, W) = 0$ for all $W \in T_z \mathscr{D}^0$, yet $\dot{\mathbf{x}} - \dot{\mathbf{v}} = \mathbf{e}_0 \neq 0$.
- **Counterexample**: `Papers.arxiv_2208_11242.ker_canonSymp_on_annihilatorTangent_zeroSection_counterexample` (`SingularCurves.lean`).
- **Repair**: Restricting to the punctured annihilator bundle $\mathscr{D}^0 \setminus 0$ ($(\mathbf{p}, \mathbf{r}) \neq 0$, as used in the definition of abnormal/singular characteristic curves), the exact equivalence holds (`ker_canonSymp_on_annihilatorTangent_iff` in `SingularCurves.lean`).

### 3. Swapped Torsion Bounds for `0 ≤ a < 1` (`prop:range (i)`, `main.tex:806`)

- **Compiled statement**: For $0 \le a < 1$ (under the standing convention $a, b \ge 0$ of `main.tex:787`), Proposition `prop:range (i)` (`main.tex:806`) prints
  $$-\frac{ab}{1+a} \le \tau \le \frac{ab}{1-a}.$$
- **Discrepancy**: From `eq:geods2`, $\tau = \frac{b}{2}\bigl(1 + \frac{a^2 - 1}{\kappa^2}\bigr)$ is increasing in $\kappa^2 \in [(1-a)^2, (1+a)^2]$ when $a < 1, b > 0$, so its minimum at $\kappa^2 = (1-a)^2$ is $-\frac{ab}{1-a}$ and its maximum at $\kappa^2 = (1+a)^2$ is $\frac{ab}{1+a}$. At $(a = 1/2, b = 1)$ with $\kappa(0)^2 = 1/4$, $\tau(0) = -1 < -1/3 = -ab/(1+a)$, violating the printed lower bound.
- **Counterexample**: `Papers.arxiv_2208_11242.not_verbatim_prop_range_i` (`Properties.lean`).
- **Repair**: The sharp range $-\frac{ab}{1-a} \le \tau(t) \le \frac{ab}{1+a}$ for $0 \le a < 1, b \ge 0$ is proved in `bikeGeodesicODE_bounds_repaired` (`Properties.lean`).

### 4. Sign Error in Torsion Bounds for `a > 1` (`prop:range (ii)`, `main.tex:807`)

- **Compiled statement**: For $a > 1$ (with standing $b \ge 0$), Proposition `prop:range (ii)` (`main.tex:807`) prints
  $$\frac{ab}{1-a} \le \tau \le -\frac{ab}{1+a}.$$
- **Discrepancy**: When $a > 1$ and $b > 0$, both printed endpoints are negative, whereas $\tau = \frac{b}{2}\bigl(1 + \frac{a^2 - 1}{\kappa^2}\bigr)$ is strictly positive on $\kappa^2 \in [(a-1)^2, (a+1)^2]$, ranging from $\frac{ab}{1+a}$ at $\kappa^2 = (1+a)^2$ to $\frac{ab}{a-1}$ at $\kappa^2 = (a-1)^2$. At $(a = 2, b = 1)$ with $\kappa(0)^2 = 1$, $\tau(0) = 2 > -2/3 = -ab/(1+a)$.
- **Counterexample**: `Papers.arxiv_2208_11242.not_verbatim_prop_range_ii` (`Properties.lean`).
- **Repair**: The sharp positive range $\frac{ab}{1+a} \le \tau(t) \le \frac{ab}{a-1}$ for $a > 1, b \ge 0$ is proved in `bikeGeodesicODE_bounds_repaired` (`Properties.lean`).

### 5. Sign Error in Torsion-Shift Involution (`prop:inv`, `main.tex:1036–1047`)

- **Compiled statement**: Proposition `prop:inv` (`main.tex:1036–1047`) states that for a bicycling geodesic with parameters $(a, b)$ ($a > 0$), the rescaled and torsion-shifted functions $\tilde{\kappa}(t) = \frac{1}{a}\kappa(t/a)$, $\tilde{\tau}(t) = \frac{1}{a}\tau(t/a) - \frac{b}{a}$ satisfy the bicycling geodesic equations with parameters $(1/a, b/a)$.
- **Discrepancy**: Substituting $(\tilde{\kappa}, \tilde{\tau})$ and $\tilde{b} = b/a$ into `eq:geods2` gives $\tilde{\kappa}(t)^2 (2\tilde{\tau}(t) - \tilde{b}) = \frac{\kappa(t/a)^2 (2\tau(t/a) - 3b)}{a^3}$ rather than $\tilde{b}(\tilde{a}^2 - 1) = \frac{b}{a}\bigl(\frac{1}{a^2} - 1\bigr)$. For the genuine unit-speed normal bicycle geodesic at $(a = 2, b = 1)$ with $\kappa(0)^2 = 1, \tau(0) = 2$, the printed formula gives $\tilde{\kappa}(0)^2 = 1/4, \tilde{\tau}(0) = 1/2$, so $\tilde{\kappa}(0)^2(2\tilde{\tau}(0) - \tilde{b}) = 1/8 \neq -3/8 = \tilde{b}(\tilde{a}^2 - 1)$, violating `eq:geods2` for $(1/2, 1/2)$ at $t = 0$.
- **Counterexample**: `Papers.arxiv_2208_11242.not_verbatim_prop_inv` (`Properties.lean`).
- **Repair**: Both exact sign-consistent involutions are proved in `Properties.lean`: `bikeGeodesicODE_inv_torsionShift` ($\tilde{\tau}(t) = -\frac{1}{a}\tau(t/a) + \frac{b}{a}$ realizes $(1/a, b/a)$) and `bikeGeodesicODE_inv_torsionShift_neg_b` ($\tilde{\tau}(t) = \frac{1}{a}\tau(t/a) - \frac{b}{a}$ realizes $(1/a, -b/a)$).
