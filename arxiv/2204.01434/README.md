# Circuit Model Reduction with Scaled Relative Graphs (`arXiv:2204.01434v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thomas Chaffey and Alberto Padoan, *"Circuit Model Reduction with Scaled
Relative Graphs"* (`arXiv:2204.01434v2`), formalized inside `namespace Papers.arxiv_2204_01434`
using canonical carriers from `Mathlib`, `TauCeti`,
`PaperLib.Optimization.ScaledRelativeGraph.{Basic,Classes}`, and
`PaperLib.Analysis.Sobolev.HalfLineLaplace`.

## Scope & Verification Summary

- **Formalized version**: `arXiv:2204.01434v2` (`paper.tex`).
- **Coverage**: All formalizable compiled definitions, circuit constructions, intermediate
  propositions (Definition 1, Propositions 1–5), graphical SRG derivations and error bounds from
  Sections II–VI (both $i$-$v$ impedance and full/truncated $v$-$i$ admittance formulations),
  asymptotic secant-gain limits ($\lambda_n \to \lambda_\infty(\lambda)$ and $\phi^{-1}$ for
  $\lambda = 1$), the concrete nonlinear resistor $R^{-1}(v) = \tanh(v) + v$ with explicit
  continuous inverse and `L2Signal` Nemytskii lifting, the dynamic LTI parallel RC admittance
  $G_{RC}(v) = v + v'$ on $H^1_0([0, \infty)) \subset L_2([0, \infty), \mathbb{R})$ with
  nontrivial dynamic input-output pairs for $C_n$, $\hat{C}$, $C_n^{-1}$, and $\hat{C}^{-1}$, the
  Section VI non-differentiable non-invertible ideal saturation, multi-valued ideal diode,
  time-varying resistor, and linear/nonlinear port-closest element examples (both shunt and series),
  and the comparison with Besselink et al. (2014) (both small-$n$ tightness and large-$n$ divergence,
  including spectral coupling $\gamma_m = l_{\max}(-A_{m+1})\lambda$) are formalized. Empirical
  time-domain numerical simulation plots (Figures 6 and 7) are numerical experiments outside the
  deductive theorem inventory. See `## Formalization Notes` below for the Section V tridiagonal
  matrix eigenvalue note and minor figure/text typographic notes.

## Source & Attribution

- **Title**: *Circuit Model Reduction with Scaled Relative Graphs*
- **Author(s)**: Thomas Chaffey, Alberto Padoan
- **Copyright**: Copyright © 2022 Thomas Chaffey, Alberto Padoan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.01434 (`arXiv:2204.01434v2`); arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are
  an AI-generated mathematical formalization adapted from the source preprint. No endorsement by
  or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Section V tridiagonal matrix eigenvalue limit (`paper.tex:586–598`, `arXiv:2204.01434v2`)**:
   - **Statement in source**: In the comparison with Besselink et al. (2014), the contractivity
     parameter is written as $\gamma = l \lambda$ where $l$ is described as the largest eigenvalue
     of the $n \times n$ tridiagonal matrix $A_n$ having $-2$ on the first $n - 1$ diagonal
     entries, $0$ at $(n, n)$, and $1$ on the first super- and sub-diagonals, followed by the note
     *"Note that the eigenvalue $l$ converges to $4$ as $n \to \infty$."*
   - **Mathematical discrepancy and resolution**: For every $n \ge 1$ and $x \in \mathbb{R}^n$,
     expanding the quadratic form of `Papers.arxiv_2204_01434.besselinkLaplacianMatrix` yields
     $\langle x, A_n x \rangle = x_{n-1}^2 - x_0^2 - \sum_{k=0}^{n-2} (x_k - x_{k+1})^2 \le \|x\|_2^2$
     (`quadraticForm_besselinkLaplacianMatrix_eq`, `rayleighQuotient_besselinkLaplacianMatrix_le`),
     so every real eigenvalue of $A_n$ satisfies $l \le 1$ (`eigenvalue_besselinkLaplacianMatrix_le_one`,
     `besselinkLaplacianMatrix_maxEigenvalue_le_one`) and the largest eigenvalue of $A_n$ cannot
     converge to $4$ (`Papers.arxiv_2204_01434.not_tendsto_besselinkLaplacianMatrix_maxEigenvalue_four`).
     Passing to $-A_n$ (equivalently $|l_{\min}(A_n)|$), Rayleigh bounds on $x_i = (-1)^i$ and
     Gershgorin bounds yield $4 - 4/n \le l_{\max}(-A_n) \le 4$, so $l_{\max}(-A_n) \to 4$ as
     $n \to \infty$ (`tendsto_negBesselinkLaplacianMatrix_maxEigenvalue`), and all comparison bounds
     between $\lambda_n$ and `besselinkErrorBound γ n r` hold both for constant $\gamma \ne 1$ and
     for the $n$-dependent spectral coupling $\gamma_n = l_{\max}(-A_n)\lambda$
     (`tendsto_besselinkErrorBound_spectral_atTop`, `besselink_spectral_small_n_and_large_n_witness`).
2. **Angle range (`paper.tex:398–400`, `arXiv:2204.01434v2`)**: The text writes
   $\angle(u, y) \in [0, \pi)$, whereas nonzero anti-parallel signals $(u, -u)$ have
   $\angle(u, -u) = \pi$. The formalization uses the canonical $[0, \pi]$-valued angle
   `MonotoneOperator.zeroedAngle`.
3. **Unbounded SRG summation remark (`paper.tex:474–475`, `arXiv:2204.01434v2`)**: The text writes
   that unbounded SRGs can be allowed by setting $\mathrm{SRG}(A + B) = \{\infty\}$ when
   $\mathrm{SRG}(A) = \varnothing$ and $\infty \in \mathrm{SRG}(B)$. In general this yields an
   inclusion $\mathrm{SRG}(A + B) \subseteq \{\infty\}$ (`srg_opAdd_subset_singleton_infty_of_srg_eq_empty`,
   with sharpness witness `exists_srg_empty_opAdd_eq_empty`), while exact equality
   $\mathrm{SRG}(A + B) = \{\infty\}$ holds when $A$ has nonempty singleton domain $\{u_0\}$ and
   $B(u_0)$ contains two distinct points (`srg_opAdd_eq_singleton_infty_of_singleton_domain`).
4. **Half-plane axis label (`properties.pdf`, Proposition 2 )**: The
   bottom diagram labels the real-axis boundary intercept of the half-plane as $\lambda$, whereas
   the caption and accompanying inequality use $\mu$ ($\langle u_1 - u_2 \mid y_1 - y_2 \rangle \ge
   \mu \|u_1 - u_2\|^2$). The formalization uses `coerciveHalfPlaneRegion μ` matching the
   inequality.
5. **Loop current labels (`nested_algo.pdf`, Figure 3 )**:
   The bottom return-wire loop currents after the first stage repeat the label $i_1$ instead of
   indexing $i_2, \dots, i_{n-1}$. The formalization follows the continued-fraction equations and
   Proposition 1 directly.
6. **Capacitor removal count (`paper.tex:202` vs. `paper.tex:558, 581, 631`)**: Section II writes
   *"removing the last $r < n$ capacitors"* while Section V specifies removing $n - r$ capacitors
   (leaving a reduced model of order $r$). The formalization follows the Section V order-$r$
   convention (`capacitorTruncatedLatticeImpedance G_RC G_lin R n r` replaces the $n - r$ deepest
   shunt filters by `G_lin`), and the error bound $\lambda_n$ holds identically for every $r$.

## Module Architecture

| Module | Mathematical Scope |
| :--- | :--- |
| `IncrementalPositivity.lean` | Canonical `L2Signal` ($L_2([0, \infty), \mathbb{R})$), relational ops, Definition 1 positivity/gain/sector classes, Hilbert-space closure lemmas |
| `ScaledRelativeGraphs.lean` | Pairwise SRG (`srgPair`), SRG regions, Proposition 2 characterizations, polar inversion (`polarInv`), chord property (`HasChordProperty`, `chordClosure`) |
| `SRGOperationsAndErrors.lean` | SRG negation/inversion/summation (Propositions 3–5), error relation $C - \hat{C}$, incremental & zero-input error gains, secant-intercept geometry |
| `OnePortCircuits.lean` | Nested series/parallel circuits matching Figure 3 termination, continued-fraction truncations, Proposition 1 strict positivity preservation, nonlinear lattice & lumped resistive tail, full and truncated lattice admittances |
| `LatticeSRGRegions.lean` | Direct SRG-region bridges, real-diameter disks/open disks, crescents (`srgCrescent`), Minkowski sum, complex inversion, sector-bound SRG equivalence |
| `LatticeCircuitSRG.lean` | Step-by-step SRG derivations (`secantDiskRegion`, `srgCrescent`, and full/truncated $v$-$i$ admittance strip/half-plane bounds), general stage-indexed truncation error bounds, equilibrium at $0$, and main $L_2$ lattice truncation error bounds |
| `AsymptoticsAndComparison.lean` | Secant-gain monotonicity (`StrictAnti`), geometric convergence to $\lambda_\infty(\lambda)$, golden ratio ($\lambda = 1$) & $\lambda = 2$ limits, continuous inverse of $\tanh(v) + v$ |
| `BesselinkComparison.lean` | Besselink bound $(n - r)/(1 - \gamma)^2$ small-$n$ tightness, divergence & crossover (constant and spectral $\gamma$), tridiagonal Laplacian Gershgorin/Rayleigh bounds, formal $l \le 1$ vs. $l_{\max}(-A_n) \to 4$ analysis |
| `L2CircuitRealization.lean` | Half-line integration by parts, dynamic RC filter $G_{RC}(v) = v + v'$, Nemytskii nonlinear resistors (`tanhPlusIdResistorL2`) on `L2Signal`, joint intended-domain non-vacuity with nontrivial dynamic I/O pairs |
| `SectionVIExamples.lean` | Section VI generalizations on `L2Signal`: ideal saturation (`unitSatResistorL2`, `unitSatFunL2`), ideal diode (`idealDiodeL2`, `diodeParallelResistorL2`), time-varying resistor (`timeVaryingResistorL2`), linear/nonlinear port-closest elements (`tanhPlusIdAdmittanceL2`, `circuitImpedance`), and full/truncated $v$-$i$ admittance realization |

## Source-to-Lean Correspondence

| Compiled Source Item (`paper.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section II, eq. `\eqref{eq:sector}` | `SatisfiesScalarSectorBound`, `SatisfiesHilbertSectorBound`, `satisfiesScalarSectorBound_iff_hilbertSectorBound` |
| Section II & III-C lumped resistive tail | `capacitorTruncatedLatticeImpedance`, `capacitorTruncatedLatticeAdmittance`, `capacitorTruncatedLatticeImpedance_eq_lumped`, `capacitorTruncatedLatticeAdmittance_eq_opInv_lumped`, `srg_capacitorTruncatedLatticeImpedance_subset_secantDiskRegion_of_lumped` |
| Section III-A `L2` & relational inverse/sum/comp | `L2Signal`, `MonotoneOperator.opInv`, `MonotoneOperator.opAdd`, `MonotoneOperator.opComp`, `opInv_ofFun_eq_ofFun_inv`, `exists_opComp_opInv_self_ne_id_l2Signal` |
| Section III-A, Definition 1 (items 1–4) | `IsIncrementallyPositive`, `IsInputStrictlyIncrementallyPositive`, `IsOutputStrictlyIncrementallyPositive`, `HasIncrementalGainBound`, `IsOutputStrictlyIncrementallyPositive.hasIncrementalGainBound` |
| Section III-B, Figure 3 (`nested_algo.pdf`) | `seriesParallelStep`, `nestedLadderImpedance`, `circuitImpedance`, `circuitAdmittance` |
| Section III-C, eq. `\eqref{eq:truncated_circuit}` & Proposition 1 | `truncatedCircuitImpedance`, `truncatedCircuitAdmittance`, `modifiedTruncatedCircuitImpedance`, `strictIncrementalPositivity_circuit`, `isOutputStrictlyIncrementallyPositive_circuitImpedance`, `isStrictlyOutputPositive_truncatedCircuitImpedance` |
| Section IV-A (`srgPair` & `srg`) | `srgPair`, `iUnion_srgPair_eq_srg`, `MonotoneOperator.srg` |
| Section IV-A, Proposition 2 (`properties.pdf`) | `gainDiskRegion`, `secantDiskRegion`, `coerciveHalfPlaneRegion`, `srg_subset_gainDiskRegion_iff`, `srg_subset_secantDiskRegion_iff`, `srg_subset_coerciveHalfPlaneRegion_iff` |
| Section IV-B (`polarInv`, `HasChordProperty`) | `polarInvComplex`, `polarInv`, `polarInvSet_srg_eq_invSet_srg`, `complexSegment`, `HasChordProperty`, `chordClosure` |
| Section IV-B, Propositions 3–5 | `srg_opNeg`, `srg_opInv_eq_invSet`, `srg_opInv_eq_polarInvSet`, `srg_opAdd_subset_of_bounded`, `srg_opAdd_subset_image_add_union_infty`, `srg_opAdd_eq_singleton_infty_of_singleton_domain`, `exists_srg_empty_opAdd_eq_empty` |
| Section IV-C & Figure 4 (`secant_estimate.pdf`) | `errorRelation`, `incrementalErrorGain`, `zeroInputErrorGain`, `incrementalErrorGain_le_of_srg_subset_gainDiskRegion`, `zeroInputErrorGain_le_of_srg_subset_gainDiskRegion`, `isBounded_iUnion_errorRelation_of_srg_subset_gainDiskRegion`, `dist_secantDiskIntercept` |
| Section V (`SRG_derivation_*`, `SRG_error_updated.pdf`) & VI ($v$-$i$ admittance) | `realDiamDisk`, `srgCrescent`, `srg_subset_realDiamDisk_iff_satisfiesHilbertSectorBound`, `finiteSRG_latticeStep_subset_srgCrescent`, `finiteSRG_latticeImpedance_subset_srgCrescent`, `finiteSRG_capacitorTruncatedLatticeImpedance_subset_srgCrescent`, `srg_latticeAdmittance_subset_coerciveHalfPlaneRegion`, `srg_capacitorTruncatedLatticeAdmittance_subset_coerciveHalfPlaneRegion`, `finiteSRG_latticeAdmittance_subset_verticalStrip`, `finiteSRG_capacitorTruncatedLatticeAdmittance_subset_verticalStrip`, `lattice_truncation_error_gain_bounds`, `lattice_truncation_error_gain_bounds_of_sectorBound`, `generalLattice_truncation_error_gain_bounds`, `lattice_admittance_truncation_error_gain_bounds` |
| Section V, $\lambda_n$ recursion & Footnote 1 | `latticeSecantGain`, `strictAnti_latticeSecantGain`, `latticeAsymptoticGain`, `tendsto_latticeSecantGain`, `Real.goldenRatio`, `invGoldenRatio`, `tendsto_latticeSecantGain_one`, `tendsto_latticeSecantGain_two` |
| Section V, $R^{-1}(v) = \tanh(v) + v$ & Besselink comparison (`fig:bounds`) | `tanhPlusIdAdmittance`, `tanhPlusIdResistor`, `tanhPlusIdResistorFun`, `tanhPlusIdResistorL2`, `rcFilterAdmittanceL2`, `besselinkErrorBound`, `besselinkErrorBound_lt_latticeSecantGain_of_lt`, `tendsto_besselinkErrorBound_atTop`, `tendsto_besselinkErrorBound_spectral_atTop`, `besselink_spectral_small_n_and_large_n_witness`, `besselinkLaplacianMatrix`, `eigenvalue_besselinkLaplacianMatrix_le_one`, `not_tendsto_besselinkLaplacianMatrix_maxEigenvalue_four`, `tendsto_negBesselinkLaplacianMatrix_maxEigenvalue` |
| Section VI examples & intended-domain realization on `L2Signal` | `unitSatFun`, `unitSatFunL2`, `not_injective_unitSatFun`, `not_injective_unitSatResistorL2`, `infty_mem_srg_opInv_unitSatResistorL2`, `not_differentiableAt_unitSatFun_one`, `not_differentiableAt_unitSatFunL2`, `unitSatResistorL2`, `lattice_truncation_error_gain_bounds_unitSat_l2Signal`, `idealDiodeL2`, `exists_nonzero_dynamic_idealDiode_l2Signal`, `diodeParallelResistorL2`, `effectiveDomain_diodeParallelResistorL2_eq_univ`, `timeVaryingResistorL2`, `not_timeInvariant_timeVaryingResistorL2`, `exists_nonzero_dynamic_timeVarying_l2Signal`, `tanhPlusIdAdmittanceL2`, `nonlinearPort_lattice_truncation_error_gain_bounds_l2Signal`, `exists_nonzero_dynamic_nonlinearPort_l2Signal`, `port_closest_linear_and_nonlinear_series_l2Signal`, `admittance_nonvacuity_dynamic_rc_tanh_l2Signal`, `truncated_admittance_nonvacuity_dynamic_rc_tanh_l2Signal`, `intended_domain_nonvacuity_l2Signal`, `intended_domain_nonvacuity_dynamic_rc_tanh_l2Signal` |
