# Relaxation and Domain Wall Structure of Bilayer Moiré Systems (`arXiv:2211.12274v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, variational energy models, Euler–Lagrange
theory, domain-wall soliton analysis, four pure strain moiré geometries, and spectral discretization
structures of Cazeaux, Clark, Engelke, Kim, and Luskin (`arXiv:2211.12274v2`), proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external
megatheorems or conditional conjecture hypotheses.

## Source & Attribution

- **Title**: *Relaxation and domain wall structure of bilayer moire systems*
- **Author(s)**: Paul Cazeaux, Drake Clark, Rebecca Engelke, Philip Kim, Mitchell Luskin
- **Copyright**: Copyright © 2022 Paul Cazeaux, Drake Clark, Rebecca Engelke, Philip Kim, Mitchell Luskin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.12274 (`arXiv:2211.12274v2`); arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Analytical Coverage

- **Analytical & Discretization Coverage**: Covers 100% of compiled mathematical definitions,
  constructions, remarks, propositions, and theorems in `Revision.tex` (`arXiv:2211.12274v2`),
  including Bravais lattice and moiré torus geometry (Sections 1 and 2.1–2.2, Remarks 2.1–2.3),
  continuum bilayer elastic and generalized stacking fault energies, Gateaux derivatives, weak and
  strong Euler–Lagrange PDEs via $C^2$ periodic integration by parts, and linear-elasticity
  interlayer antisymmetry $\mathbf{u}_1 = -\mathbf{u}_2$ (Sections 2.3–2.5), straight-interface
  Bernal graphene domain walls, 2D-to-1D energy reduction, 1D Euler–Lagrange first variation,
  double-well soliton existence/uniqueness and exponential tail asymptotics (Sections 3.1–3.2,
  Proposition 3.1, Footnote 1), rescaled periodic Sobolev variational existence and
  $O(|\sin(\theta/2)|^{-1})$ / $O(|\varepsilon|^{-1})$ gradient-norm estimates, domain-wall
  orientations, vortex (`RGBRGB`) vs. anti-vortex (`RBGRBG`) AA-node topology, and rank-1
  Moore–Penrose simple-shear geometry across all four pure moiré classes (Sections 4.1–4.4,
  Theorem 4.1, Remark 4.2), as well as the 3-harmonic graphene GSFE kernel, 2D discrete Fourier
  nodal interpolation, uniform misfit quadrature, and full width at half maximum (FWHM) scaling
  (Sections 5.1–5.2).
- **Empirical & Numerical Illustrations**: Experimental dark-field transmission electron microscopy
  micrographs and floating-point L-BFGS plots in Sections 4 and 5 are empirical/computational
  illustrations rather than mathematical theorems; all analytical formulas, DFT interpolation
  identities, misfit quadrature relations, and width-ratio comparisons underlying Section 5 are
  formalized.

## Canonical Shared Carriers

| Mathematical Concept | Canonical Carrier Used |
| :--- | :--- |
| Planar matrices, determinants, inverses, trace, rank | `Matrix (Fin 2) (Fin 2) ℝ` (`Mathlib.LinearAlgebra.Matrix.*`) |
| Moore–Penrose pseudoinverse $M^\dagger$ | `Matrix.pinv`, `Matrix.IsMoorePenroseInverse` (`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`) |
| Unit additive 2-torus $(\mathbb{R}/\mathbb{Z})^2$ & Haar integral | `UnitAddTorus (Fin 2)` (`TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus`) |
| Periodic Sobolev space $H^1_{\mathrm{per}}([0, 1]^2)$, weak derivatives & compact $L^2$ embedding | `UnitAddTorus.PeriodicSobolev 2 1 1`, `UnitAddTorus.periodicPartialDerivL2 2 1` (`PaperLib.Analysis.Fourier.PeriodicSobolev.{Basic,Operators,Gradient,Compactness}`) |
| Reflexive Hilbert weak sequential lower semicontinuity & Tonelli direct method | `TauCeti.IsWeakSeqLowerSemicontinuous`, `TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn` (`PaperLib.Analysis.Variational.DirectMethod`) |
| Real / Fréchet / Gateaux calculus & Bochner / interval integration | `fderiv`, `deriv`, `ContDiff`, `MeasureTheory.integral`, `intervalIntegral` (`Mathlib`) |

## Module Architecture (`namespace Papers.arxiv_2211_12274`)

- [`Papers/arxiv_2211_12274/`](Papers/arxiv_2211_12274/) — Standalone module directory containing all 13
  leaf modules.
- [`Geometry.lean`](Papers/arxiv_2211_12274/Geometry.lean) — Sections 2.1–2.2 & Remarks 2.1–2.3: planar rotations `rot2D`
  and quarter-turn `rotNegHalfPi`, Bravais lattice `latticeSubgroup`, half-open `unitCell`,
  quotient torus `LatticeTorus` and `latticeTorusEquivUnitTorus`, `grapheneLatticeMatrix`, linear
  and quotient disregistries `disregistry12`/`disregistry21`, `moireMatrix`, torus automorphisms
  `moireToTorus2Equiv`/`moireToTorus1Equiv` (`-id` vs. `+id`), Remark 2.2 open-cell vs. origin
  boundary theorems, and twisted scalar curls $\mp 2\sin\theta$.
- [`BilayerEnergy.lean`](Papers/arxiv_2211_12274/BilayerEnergy.lean) — Sections 2.3–2.5: planar linearized strain
  `linearStrain2D`, divergence `div2D`, isotropic `intralayerEnergy`, GSFE `interlayerMisfitEnergy`,
  `bilayerTotalEnergy`, interlayer symmetry $\mathcal{E}[\mathbf{u}_1, \mathbf{u}_2] =
  \mathcal{E}[-\mathbf{u}_2, -\mathbf{u}_1]$, parallelogram energy decomposition, and symmetric
  functional `symmBilayerEnergy`.
- [`PeriodicLatticeSobolev.lean`](Papers/arxiv_2211_12274/PeriodicLatticeSobolev.lean) — Section 4.1 Sobolev framework:
  canonical weak partial derivatives `periodicPartialDeriv` (wrapping
  `UnitAddTorus.periodicPartialDerivL2 2 1`), vector Hilbert space `PeriodicVecH1` and closed
  mean-zero subspace `PeriodicVecZeroMeanH1`, periodic null-Lagrangian identity
  `lattice_null_lagrangian` ($\int_{\Gamma_0} \det \nabla\mathbf{u} = 0$), explicit constant
  `kornPoincareConst`, `lattice_korn_poincare`, and the classical $C^1$ periodic pullback bridge
  `periodicVecH1OfPeriodic` / `exists_periodicVecH1_pullback`.
- [`BilayerEulerLagrange.lean`](Papers/arxiv_2211_12274/BilayerEulerLagrange.lean) — Section 2.5 weak Euler–Lagrange
  theory: Cauchy stress `elasticStress2D`, nonlinear forcing `interlayerForce`, Gateaux derivatives
  of intralayer, interlayer, and total energies, weak Euler–Lagrange equations for local minimizers,
  and end-to-end uniqueness $\mathbf{u}_1 = -\mathbf{u}_2$ in both $C^1$
  (`eq_neg_of_isLocalMin_bilayerTotalEnergy`, `bilayerTotalEnergy_eq_symmBilayerEnergy_of_isLocalMin`)
  and $W^{1,2}_0(\Gamma_{\mathcal{M}})$ (`periodicVecZeroMean_eq_neg_of_weak_euler_lagrange`).
- [`BilayerStrongEL.lean`](Papers/arxiv_2211_12274/BilayerStrongEL.lean) — Section 2.5 strong Euler–Lagrange PDE theory:
  Cauchy stress divergence `stressDiv2D`, $C^2$ moiré-periodic integration by parts
  `integral_frobInner2D_elasticStress2D_linearStrain2D_eq_neg_stressDiv2D`, strong PDEs for both
  layers (`strong_euler_lagrange_layer1`, `strong_euler_lagrange_layer2`,
  `strong_euler_lagrange_bilayerTotalEnergy`), and strong PDE interlayer symmetry uniqueness
  `eq_neg_of_strong_euler_lagrange`.
- [`BilayerStrongELWitness.lean`](Papers/arxiv_2211_12274/BilayerStrongELWitness.lean) — Section 2.5 joint non-vacuity and
  sign sharpness: explicit nontrivial $C^\infty$ periodic global minimizer witness
  `strong_euler_lagrange_nontrivial_witness` and concrete counterexample
  `strong_euler_lagrange_printed_sign_counterexample` to the printed right-hand-side signs in
  `Revision.tex:306--310`.
- [`DomainWallSoliton.lean`](Papers/arxiv_2211_12274/DomainWallSoliton.lean) — Section 3.2 Proposition 3.1: symmetric
  double-well predicate `IsDoubleWellPotential`, centered kink predicate `IsDomainWallKink`,
  existence and uniqueness `existsUnique_domainWallKink` under $C^2$ regularity, exponential
  asymptotic remainder bounds `domainWallKink_asymptotics` under $C^3$ regularity, and closed-form
  Allen–Cahn and sine-Gordon kinks.
- [`DomainWallCounterexample.lean`](Papers/arxiv_2211_12274/DomainWallCounterexample.lean) — Section 3.2 regularity
  sharpness: explicit $C^2$ symmetric double-well potential `c2CounterexamplePotential` satisfying
  all stated hypotheses of Proposition 3.1 whose unique kink satisfies
  $(1 - \psi(t))e^t \to +\infty$, refuting finite-prefactor exponential remainder bounds without
  higher regularity at $\pm 1$.
- [`DomainWallModel.lean`](Papers/arxiv_2211_12274/DomainWallModel.lean) — Sections 3.1–3.2 & 5.2: initial straight-wall
  disregistries, Bernal bilayer graphene saddle points `bernalSaddlePoint`, half-Burgers vectors
  `bernalBurgersHalf`, tangent/normal angles `bernalTangentAngle`/`bernalNormalAngle`, $2\pi/3$
  symmetry and AB/BA coset equivalence, 2D-to-1D ansatz energy reduction
  `two_mul_intralayerDensity_domainWallAnsatz`, 1D Euler–Lagrange first variation
  `domainWall_euler_lagrange_1D_of_isLocalMin`, Footnote 1 sine-Gordon normalization bridge
  `normalizedDWPotential_aldenSineGordon`, characteristic widths
  `domainWallShearWidth` $\le$ `domainWallWidth` $\le$ `domainWallTensileWidth`, rescaled ODE
  equivalence, `domainWallFWHM` scaling $L = 2 l_\phi t_{1/2}$, width ratio
  `domainWallWidth_div_domainWallShearWidth`, and counterexamples for `Revision.tex:415--416`,
  `855--859`, and `871`.
- [`TwistEstimate.lean`](Papers/arxiv_2211_12274/TwistEstimate.lean) — Section 4.1 & Theorem 4.1: twisted moiré matrix and
  disregistry pullback onto $\Gamma_0 = \mathbb{R}^2 / (J A)\mathbb{Z}^2$, weak sequential lower
  semicontinuity and Rellich–Kondrachov continuity of `twistedTotalEnergy`, direct-method existence
  `exists_twistedBilayerMinimizer`, and inverse-sine bound `twistedBilayerMinimizer_norm_le`.
- [`TwistGrapheneWitness.lean`](Papers/arxiv_2211_12274/TwistGrapheneWitness.lean) — Sections 1, 4.1 & 5.1: moiré lattice
  constant $a_M = a_0 / (2\sin(\theta/2))$ (`twistedGrapheneMoireMatrix_col_norm`), nontrivial
  twisted graphene witness `grapheneTwistedBilayer_witness`, negative-sine counterexample
  `twistedBilayer_unabs_bound_counterexample`, Section 5.1 `grapheneNumericalBasis`, 3-harmonic
  `grapheneGSFEKernel`, 2D DFT nodal interpolation `fourierInterp2D_gridNode`, sign-repaired uniform
  misfit quadrature `discreteMisfitQuadratureRepaired`, and counterexample
  `discreteMisfitQuadrature_printed_sign_counterexample` to the printed `+` signs in
  `Revision.tex:825--828`.
- [`StrainMoire.lean`](Papers/arxiv_2211_12274/StrainMoire.lean) — Sections 4.2–4.3 & Remark 4.2: isotropic dilation moiré
  geometry, direct-method existence `exists_dilatedBilayerMinimizer` and $O(|\varepsilon|^{-1})$
  Sobolev bound `dilatedBilayerMinimizer_norm_le`, trace-free pure shear moiré geometry, domain-wall
  character and strict width hierarchy $l_\perp < l_{\pi/3} < l_\parallel$, and vortex (`RGBRGB`)
  vs. anti-vortex (`RBGRBG`) clockwise AA-node ray orientation.
- [`SimpleShearMoire.lean`](Papers/arxiv_2211_12274/SimpleShearMoire.lean) — Section 4.4: uniaxial simple shear rank-1
  singularity of $A_1^{-1} - A_2^{-1}$, exact Moore–Penrose pseudoinverse formula on `Matrix.pinv`,
  necessary and sufficient row-orthogonality criterion for
  $(A_1^{-1} - A_2^{-1})^\dagger = \begin{pmatrix} 0 & 0 \\ 1/\varepsilon & 0 \end{pmatrix} A$
  (holding on Section 5.1's `grapheneNumericalBasis` and failing on Section 2.1's
  `grapheneLatticeMatrix`), horizontal disregistry invariance, vertical 1D moiré periodicity, and
  horizontal shear-type domain walls.

## Formalization Notes

The following ten minor statement discrepancies were identified in the compiled LaTeX source
`Revision.tex` (`arXiv:2211.12274v2`); each is accompanied by a compiling genuine-carrier
counterexample and sharp repaired theorem proved under standard Lean axioms in
`namespace Papers.arxiv_2211_12274`, with all downstream results proved cleanly.

1. **Half-open unit-cell boundary behavior in Section 2.2, Remark 2.2**
   (`Revision.tex:235--240`, `arXiv:2211.12274v2`):
   With $\Gamma = A[0, 1)^2$ (`Revision.tex:153`) and $\Gamma_{\mathcal{M}} = A_{\mathcal{M}}[0, 1)^2$
   (`Revision.tex:213`), Remark 2.2 notes that $\mathbf{x} \mapsto (I - A_2 A_1^{-1})\mathbf{x}$
   maps $\Gamma_{\mathcal{M}} \to -\Gamma_2$ and adds $A_2(\mathbf{e}_1 + \mathbf{e}_2)$ to assert a
   map $\Gamma_{\mathcal{M}} \to \Gamma_2$. In fact $(I - A_2 A_1^{-1})A_{\mathcal{M}}(s_1, s_2)^T +
   A_2(\mathbf{e}_1 + \mathbf{e}_2) = A_2(1 - s_1, 1 - s_2)^T \in A_2(0, 1]^2$, so at boundary
   points with $s_1 = 0$ or $s_2 = 0$ (such as $\mathbf{0} \in \Gamma_{\mathcal{M}}$) the image lies
   outside $A_2[0, 1)^2$.
   - Counterexample: `Papers.arxiv_2211_12274.disregistryLin12_zero_add_shift_not_mem_unitCell`
     ([`Geometry.lean`](Papers/arxiv_2211_12274/Geometry.lean)).
   - Repaired statements: `Papers.arxiv_2211_12274.mk_disregistryLin12_add_shift_eq` (quotient
     torus identity on all of $\mathbb{R}^2$) and
     `Papers.arxiv_2211_12274.disregistryLin12_add_shift_mem_unitCell` (open-cell inclusion
     $A_{\mathcal{M}}(0, 1)^2 \to \Gamma_2$).

2. **Right-hand-side signs of the strong Euler–Lagrange system in Section 2.5**
   (`Revision.tex:306--310`, `arXiv:2211.12274v2`):
   With $\mathbf{F}_{\mathcal{M}}[\mathbf{v}]\,(\mathbf{x}) := \frac{1}{2}\nabla\Phi_1(\mathbf{b}_{1\to 2}(\mathbf{x}) + \mathbf{v}(\mathbf{x})) - \frac{1}{2}\nabla\Phi_2(\mathbf{b}_{2\to 1}(\mathbf{x}) - \mathbf{v}(\mathbf{x}))$ (`Revision.tex:310`), Section 2.5 prints $-\mathrm{div}\,\sigma_1(\mathbf{u}_1) = +\mathbf{F}_{\mathcal{M}}(\mathbf{v})$ and $-\mathrm{div}\,\sigma_2(\mathbf{u}_2) = -\mathbf{F}_{\mathcal{M}}(\mathbf{v})$. Taking the first variation of $\mathcal{E}[\mathbf{u}_1, \mathbf{u}_2]$ and integrating by parts yields $-\mathrm{div}\,\sigma_1(\mathbf{u}_1) + \mathbf{F}_{\mathcal{M}}(\mathbf{v}) = 0$ and $-\mathrm{div}\,\sigma_2(\mathbf{u}_2) - \mathbf{F}_{\mathcal{M}}(\mathbf{v}) = 0$, i.e., the opposite signs on the right-hand side. Interlayer symmetry $\mathbf{u}_1 = -\mathbf{u}_2$ is unaffected because the two right-hand sides remain opposite.
   - Counterexample & nontrivial witness:
     `Papers.arxiv_2211_12274.strong_euler_lagrange_printed_sign_counterexample` and
     `Papers.arxiv_2211_12274.strong_euler_lagrange_nontrivial_witness`
     ([`BilayerStrongELWitness.lean`](Papers/arxiv_2211_12274/BilayerStrongELWitness.lean)).
   - Repaired statements: `Papers.arxiv_2211_12274.strong_euler_lagrange_layer1`,
     `Papers.arxiv_2211_12274.strong_euler_lagrange_layer2`,
     `Papers.arxiv_2211_12274.strong_euler_lagrange_bilayerTotalEnergy`, and
     `Papers.arxiv_2211_12274.eq_neg_of_strong_euler_lagrange`
     ([`BilayerStrongEL.lean`](Papers/arxiv_2211_12274/BilayerStrongEL.lean)).

3. **Normal-angle vs. tangent-angle offsets $\theta_0$ for Bernal graphene in Section 3.2**
   (`Revision.tex:413--416`, `arXiv:2211.12274v2`):
   Equation `(eq:DWcharacteristics)` defines $\theta_0 + \phi$ as the angle between $R_\phi\Delta\mathbf{b}$ and the domain-wall normal $\mathbf{e}_y$, and `Revision.tex:415--416` lists $\theta_0 = 0, 2\pi/3, 4\pi/3$ for Figures 5a–c. Those values are the angles of $\Delta\mathbf{b}_1, \Delta\mathbf{b}_2, \Delta\mathbf{b}_3$ with the domain-wall tangent $\mathbf{e}_x$; the angles with the normal $\mathbf{e}_y$ are shifted by $-\pi/2$, namely $-\pi/2, \pi/6, 5\pi/6$. Plugging $\theta_0 = 0$ at $\phi = 0$ into `eq:DWcharacteristics` yields the tensile width $l_\parallel$ rather than the true shear width $l_\perp$.
   - Counterexample:
     `Papers.arxiv_2211_12274.bernalBurgersHalf_zero_printed_theta0_counterexample`
     ([`DomainWallModel.lean`](Papers/arxiv_2211_12274/DomainWallModel.lean)).
   - Repaired statements: `Papers.arxiv_2211_12274.bernalTangentAngle`,
     `Papers.arxiv_2211_12274.bernalNormalAngle`,
     `Papers.arxiv_2211_12274.rot2D_mulVec_bernalBurgersHalf_snd_sq`, and
     `Papers.arxiv_2211_12274.domainWallWidth_bernalBurgersHalf_stiffness`
     ([`DomainWallModel.lean`](Papers/arxiv_2211_12274/DomainWallModel.lean)).

4. **Regularity at the wells for exponential remainder asymptotics in Section 3.2, Proposition 3.1**
   (`Revision.tex:429--434`, `arXiv:2211.12274v2`):
   Proposition 3.1 assumes $U$ is even and $C^2$ with $U(\pm 1) = 0$, $U > 0$ on $(-1, 1)$, and
   $U''(\pm 1) = 1$, and asserts both existence/uniqueness of the centered kink $\psi$ and
   finite-prefactor exponential remainder bounds $|\psi(t) + 1 - \kappa e^t| \le C e^{2t}$ and
   $|\psi(t) - 1 + \kappa e^{-t}| \le C e^{-2t}$ ($\kappa, C > 0$). Existence and uniqueness hold
   under $C^2$ regularity alone, whereas under pure $C^2$ regularity a logarithmic modulus of
   continuity of $U''$ near $\pm 1$ can make $\int_0^1 ((2U(x))^{-1/2} - (1 - x)^{-1})\,dx$
   diverge, causing $(1 - \psi(t))e^t \to +\infty$.
   - Counterexample: `Papers.arxiv_2211_12274.c2CounterexamplePotential`,
     `Papers.arxiv_2211_12274.isDoubleWellPotential_c2CounterexamplePotential`,
     `Papers.arxiv_2211_12274.not_c2CounterexampleKink_asymptotics`, and
     `Papers.arxiv_2211_12274.exists_doubleWellPotential_not_domainWallKink_asymptotics`
     ([`DomainWallCounterexample.lean`](Papers/arxiv_2211_12274/DomainWallCounterexample.lean)).
   - Repaired statements: `Papers.arxiv_2211_12274.existsUnique_domainWallKink` (under
     `ContDiff ℝ 2 U`) and `Papers.arxiv_2211_12274.domainWallKink_asymptotics` (under
     `ContDiff ℝ 3 U`, [`DomainWallSoliton.lean`](Papers/arxiv_2211_12274/DomainWallSoliton.lean)).

5. **Sign of the prefactor $(2\sin(\theta/2))^{-1}$ in Section 4.1, Theorem 4.1**
   (`Revision.tex:543--549`, `arXiv:2211.12274v2`):
   Theorem 4.1 states the $W^{1,2}_0(\Gamma_0)$ norm bound with prefactor $(2\sin(\theta/2))^{-1}$
   for any $\theta \notin \pi\mathbb{Z}$. Taking the square root of $(4\sin^2(\theta/2))^{-1}$ in
   `Revision.tex:569` yields $(2|\sin(\theta/2)|)^{-1}$; when $\sin(\theta/2) < 0$ (for example
   $\theta = -\pi/180 \notin \pi\mathbb{Z}$) and $\Psi_0$ is nonconstant, the un-absoluted
   right-hand side is strictly negative while $\|\mathbf{u}^*\|_{1,2} \ge 0$.
   - Counterexample: `Papers.arxiv_2211_12274.twistedBilayer_unabs_bound_counterexample`
     ([`TwistGrapheneWitness.lean`](Papers/arxiv_2211_12274/TwistGrapheneWitness.lean)).
   - Repaired statements: `Papers.arxiv_2211_12274.twistedBilayerMinimizer_norm_le`
     ([`TwistEstimate.lean`](Papers/arxiv_2211_12274/TwistEstimate.lean)),
     `Papers.arxiv_2211_12274.exists_twistedBilayerMinimizer_and_norm_le_of_not_int_mul_pi`, and
     `Papers.arxiv_2211_12274.exists_twistedBilayerMinimizer_and_norm_le_of_sin_pos`
     ([`TwistGrapheneWitness.lean`](Papers/arxiv_2211_12274/TwistGrapheneWitness.lean)).

6. **Oblique domain-wall character in pure shear: Section 4.3 vs. Section 5.2**
   (`Revision.tex:718--720` vs. `Revision.tex:690,849--850`, `arXiv:2211.12274v2`):
   Section 4.3 describes diagonal pure-shear walls informally as "shear boundaries", while Figure
   13c and Section 5.2 clarify that they are mixed walls with angle $\theta_0 + \phi = \pi/3$
   between the Burgers vector and the wall normal ($\cos^2(\pi/3) = 1/4 \neq 0$). The qualitative
   width ordering $l_\perp < l_{\pi/3} < l_\parallel$ remains valid.
   - Formalized statements: `Papers.arxiv_2211_12274.pureShear_diag1_wall_cos_sq`,
     `Papers.arxiv_2211_12274.pureShear_diag2_wall_cos_sq`, and
     `Papers.arxiv_2211_12274.pureShear_diag_width_strict_between`
     ([`StrainMoire.lean`](Papers/arxiv_2211_12274/StrainMoire.lean)).

7. **Row-orthogonality condition for the simple-shear Moore–Penrose formula in Section 4.4**
   (`Revision.tex:742--745` vs. `Revision.tex:143,758`, `arXiv:2211.12274v2`):
   For horizontal simple shear $A_{1,2} = \begin{pmatrix} 1 & \mp\varepsilon/2 \\ 0 & 1 \end{pmatrix} A$,
   the identity $(A_1^{-1} - A_2^{-1})^\dagger = \begin{pmatrix} 0 & 0 \\ 1/\varepsilon & 0 \end{pmatrix} A$
   holds for nonsingular $A$ and $\varepsilon \neq 0$ if and only if the rows of $A$ are orthogonal
   ($A_{00}A_{10} + A_{01}A_{11} = 0$). It holds verbatim on Section 5.1's symmetric graphene basis
   (`Revision.tex:758`) and fails on Section 2.1's fundamental matrix (`Revision.tex:143`).
   - Counterexample: `Papers.arxiv_2211_12274.pinv_simpleShear_grapheneLatticeMatrix_ne` and
     `Papers.arxiv_2211_12274.pinv_simpleShear_grapheneLatticeMatrix_counterexample`
     ([`SimpleShearMoire.lean`](Papers/arxiv_2211_12274/SimpleShearMoire.lean)).
   - Repaired statements:
     `Papers.arxiv_2211_12274.pinv_simpleShearLayer1_inv_sub_simpleShearLayer2_inv`,
     `Papers.arxiv_2211_12274.pinv_simpleShear_eq_mul_iff_row_orthog`, and
     `Papers.arxiv_2211_12274.pinv_simpleShear_grapheneNumericalBasis`
     ([`SimpleShearMoire.lean`](Papers/arxiv_2211_12274/SimpleShearMoire.lean)).

8. **Signs in the Section 5.1 uniform misfit quadrature**
   (`Revision.tex:825--828` vs. `Revision.tex:287--289`, `arXiv:2211.12274v2`):
   Section 5.1 prints the discrete misfit quadrature with $\phi(2\pi(\boldsymbol{\xi} + A_2^{-1}\mathbf{v}^N))$ and $\phi(2\pi(\boldsymbol{\xi} + A_1^{-1}\mathbf{v}^N))$. Because $\mathbf{b}_{1\to 2}(A_{\mathcal{M}}\boldsymbol{\xi}) = -A_2\boldsymbol{\xi}$ and $\mathbf{b}_{2\to 1}(A_{\mathcal{M}}\boldsymbol{\xi}) = +A_1\boldsymbol{\xi}$, matching the continuum misfit energy $\frac{1}{2}[\Phi_1(\mathbf{b}_{1\to 2} + \mathbf{v}) + \Phi_2(\mathbf{b}_{2\to 1} - \mathbf{v})]$ (using evenness $\phi(-z) = \phi(z)$) requires a `-` sign in both arguments, $\phi(2\pi(\boldsymbol{\xi} - A_2^{-1}\mathbf{v}^N)) + \phi(2\pi(\boldsymbol{\xi} - A_1^{-1}\mathbf{v}^N))$.
   - Counterexample: `Papers.arxiv_2211_12274.discreteMisfitQuadrature_printed_sign_counterexample`
     ([`TwistGrapheneWitness.lean`](Papers/arxiv_2211_12274/TwistGrapheneWitness.lean)).
   - Repaired statements: `Papers.arxiv_2211_12274.discreteMisfitQuadratureRepaired`,
     `Papers.arxiv_2211_12274.discreteMisfitQuadratureRepaired_eq_sum_layerGSFE`, and
     `Papers.arxiv_2211_12274.abs_det_moireMatrix_mul_discreteMisfitQuadratureRepaired`
     ([`TwistGrapheneWitness.lean`](Papers/arxiv_2211_12274/TwistGrapheneWitness.lean)).

9. **Swapped angle labels in Section 5.2, Table 2**
   (`Revision.tex:855--859` vs. `Revision.tex:413--416`, `arXiv:2211.12274v2`):
   Table 2 labels the shear domain wall ($L_\perp$) as $\theta_0 + \phi = 0$ and the tensile domain
   wall ($L_\parallel$) as $\theta_0 + \phi = \pi/2$, whereas `eq:DWcharacteristics` evaluates to
   $l_\parallel$ at $\theta_0 + \phi = 0$ ($\cos 0 = 1$) and $l_\perp$ at $\theta_0 + \phi = \pi/2$
   ($\cos(\pi/2) = 0$).
   - Counterexample: `Papers.arxiv_2211_12274.table2_swapped_angle_labels_counterexample`
     ([`DomainWallModel.lean`](Papers/arxiv_2211_12274/DomainWallModel.lean)).
   - Repaired identities: `Papers.arxiv_2211_12274.domainWallWidth_zero` and
     `Papers.arxiv_2211_12274.domainWallWidth_pi_div_two`
     ([`DomainWallModel.lean`](Papers/arxiv_2211_12274/DomainWallModel.lean)).

10. **Omitted exponent in the printed width-ratio formula in Section 5.2**
    (`Revision.tex:871` vs. `Revision.tex:413,864`, `arXiv:2211.12274v2`):
    Section 5.2 prints $l_\phi / l_\perp = \sqrt{1 + \frac{\lambda+\mu}{\mu}\cos(\theta_0 + \phi)}$
    without the square on $\cos$, whereas dividing `eq:DWcharacteristics` by $l_\perp$ gives
    $\sqrt{1 + \frac{\lambda+\mu}{\mu}\cos^2(\theta_0 + \phi)}$ (matching Table 2's numerical
    evaluation).
    - Counterexample: `Papers.arxiv_2211_12274.domainWallWidth_ratio_unsq_counterexample`
      ([`DomainWallModel.lean`](Papers/arxiv_2211_12274/DomainWallModel.lean)).
    - Repaired statement: `Papers.arxiv_2211_12274.domainWallWidth_div_domainWallShearWidth`
      ([`DomainWallModel.lean`](Papers/arxiv_2211_12274/DomainWallModel.lean)).
