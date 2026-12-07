# Diffusion and Robustness of Boundary Feedback Stabilization of Hyperbolic Systems (`arXiv:2212.04879v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
all mathematical definitions, lemmas, theorems, remarks, and both conjectures from Georges Bastin,
Jean-Michel Coron, and Amaury Hayat, *Diffusion and robustness of boundary feedback stabilization
of hyperbolic systems* (`arXiv:2212.04879v1`), carried out strictly inside
`namespace Papers.arxiv_2212_04879`.

## Source & Attribution

- **Title**: *Diffusion and robustness of boundary feedback stabilization of hyperbolic systems*
- **Author(s)**: Georges Bastin, Jean-Michel Coron, Amaury Hayat
- **Copyright**: Copyright © 2022 Georges Bastin, Jean-Michel Coron, Amaury Hayat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.04879 (`arXiv:2212.04879v1`); DOI: https://doi.org/10.1007/s00498-022-00335-0; Mathematics of Control, Signals, and Systems
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Unconditional resolution of Conjectures 1 and 2**:
  - **Conjecture 1**: Combining the asymptotic upper bound of Theorem 1
    (`exists_eta_unperturbedMaxAbscissa_le_neg_log_two_add`) with a Rouché-theorem lower bound
    (`exists_eta_neg_log_two_sub_le_unperturbedMaxAbscissa`), we prove the exact limit
    $\lim_{\eta \to 0^+} \sigma_\eta = -\ln 2$ unconditionally
    (`tendsto_unperturbedMaxAbscissa_nhdsWithin_zero_right`,
    `exists_mem_Ioo_unperturbedMaxAbscissa_mem_Icc_neg_log_two`).
  - **Conjecture 2**: Using Rouché's theorem near $i (2k + 1)\pi$, we prove
    unconditionally that the viscous scalar comparison system satisfies $\sigma_\eta \ge 0$ for every
    $\eta > 0$ (`nonneg_scalarViscousMaxAbscissa`), establishing $\sigma_\eta > -\varepsilon$ for all
    $\varepsilon > 0$ (`exists_eta_neg_lt_scalarViscousMaxAbscissa`).
- **Lemma 2 cluster-point formulation**: Because sequences $s_n \in \mathcal{S}_{\eta_n}$ have no
  finite cluster points in $\mathbb{C}$ as $\eta_n \to 0^+$ (`not_mapClusterPt_unperturbedSpectrum`,
  `not_tendsto_subseq_unperturbedSpectrum`), Lemma 2 is formalized in the
  non-vacuous extended-real and finite real-part cluster-point forms
  (`ereal_re_le_neg_log_two_of_mapClusterPt_unperturbedSpectrum`,
  `re_le_neg_log_two_of_mapClusterPt_re_unperturbedSpectrum`), together with an explicit non-vacuity
  witness sequence (`exists_tendsto_re_unperturbedSpectrum`,
  `exists_mapClusterPt_ereal_re_unperturbedSpectrum`).
- **Source discrepancies**: Two false mathematical claims in `arXiv:2212.04879v1` (Section 6 line
  720 on $\bar{\rho}(\mathbf{K}) = \sqrt{2}$, and Section 4 line 402 on $s = -1/(4\eta) \in
  \mathcal{S}_\eta$) are disproved by compiling counterexamples and repaired cleanly; see
  [Formalization Notes](#formalization-notes).
- **Non-theorem boundaries**: Illustrative numerical pole plots (`spectre-open1.pdf`,
  `spectre-closed.pdf`, `spectre-closed2.pdf`, `spectre-closed4.pdf`, `spectre5.pdf`) and
  informal motivation / future-work remarks referencing unpublished work in progress are not
  formalized; the block diagram in Figure 1 (`openlooptransport.pdf`) is represented faithfully by
  the time- and frequency-domain open-loop interconnection predicates
  `IsOpenLoopInviscidSolution` and `IsOpenLoopViscousSolution`.

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [BoundaryMatrix.lean](Papers/arxiv_2212_04879/BoundaryMatrix.lean) | Sec. 2 (211–240), App. A (910–962), Sec. 6 (716–720) | `phaseSpectralRadius`, `diagScaledL2OpNorm`, `phaseSpectralRadius_le_diagScaledL2OpNorm`, `boundaryMatrix`, `phaseSpectralRadius_boundaryMatrix`, `diagScaledL2OpNorm_boundaryMatrix`, `one_le_phaseSpectralRadius_boundaryMatrix`, `phaseSpectralRadius_deadbeat`, `scalarBoundaryMatrix`, `phaseSpectralRadius_scalarBoundaryMatrix` |
| [InviscidControl.lean](Papers/arxiv_2212_04879/InviscidControl.lean) | Sec. 2 (Eqs. (1)–(18)), Sec. 5 inviscid instability | `SatisfiesTransportPDE`, `IsOpenLoopInviscidSolution`, `openLoopInviscid_delay_diff`, `inviscidOpenLoop_freq_elim`, `inviscidOpenLoopSpectrum`, `exists_pos_re_propClosedLoopSpectrum`, `IsClosedLoopInviscidSolution`, `exists_nondegenerate_closedLoopInviscidSolution`, `IsCausalClosedLoopInviscidSolution`, `causalDeadbeat_y₂_and_yHat₂_eq_zero`, `forall_re_neg_dynClosedLoopSpectrum_iff`, `dynClosedLoopSpectrum_deadbeat`, `exists_unstable_pole_perturbedInviscidDeadbeat` |
| [ViscousTransfer.lean](Papers/arxiv_2212_04879/ViscousTransfer.lean) | Sec. 3 (Eqs. (24), (28), (29)), Sec. 5 (Eq. (77)) | `cSqrt`, `viscousDisc`, `viscousLambda1`, `viscousLambda2`, `sinhOverZ`, `viscousTransferDenom`, `viscousTransfer`, `unperturbedTransfer`, `tendsto_unperturbedTransfer_nhds_zero_right`, `viscousOpenLoopTransfer`, `zero_mem_viscousOpenLoopSpectrum` |
| [ViscousSpectrum.lean](Papers/arxiv_2212_04879/ViscousSpectrum.lean) | Sec. 3–5 PDE/BVP setup, Eqs. (20), (33), (34), (79), line 402 | `SatisfiesAdvectionDiffusionPDE`, `IsOpenLoopViscousSolution`, `IsClosedLoopViscousSolution`, `SatisfiesFreqViscousBVP`, `IsClosedLoopFreqSolution`, `viscousClosedLoopSpectrum`, `viscousMaxAbscissa`, `unperturbedSpectrum`, `unperturbedMaxAbscissa`, `neg_half_notMem_unperturbedSpectrum_half`, `isGreatest_re_viscousClosedLoopSpectrum` |
| [AuxiliaryRoots.lean](Papers/arxiv_2212_04879/AuxiliaryRoots.lean) | Sec. 4 (Eqs. (39)–(43), Lemma 1), App. B | `auxCharX`, `auxCharEq`, `nonzeroAuxRoots`, `mem_unperturbedSpectrum_iff_cSqrt_mem_nonzeroAuxRoots`, `neg_inv_four_eta_notMem_unperturbedSpectrum`, `cSqrt_viscousDisc_mem_nonzeroAuxRoots_of_mem_unperturbedSpectrum`, `ereal_re_sq_le_one_of_mapClusterPt_nonzeroAuxRoots`, `re_sq_eq_one_and_im_eq_zero_of_mapClusterPt_nonzeroAuxRoots`, `eq_one_or_eq_neg_one_of_mapClusterPt_nonzeroAuxRoots` |
| [RobustnessAndOptimality.lean](Papers/arxiv_2212_04879/RobustnessAndOptimality.lean) | Sec. 5 (Theorem 2), Sec. 4 (Conjecture 1 lower bound) | `mem_viscousClosedLoopSpectrum_of_tendsto`, `exists_nhds_viscousMaxAbscissa_le_add`, `exists_eps_viscousMaxAbscissa_le_neg_log_two_add_two_mul`, `exists_eps_viscousMaxAbscissa_neg_of_neg`, `exists_eta_mem_unperturbedSpectrum_re_ge`, `exists_eta_neg_log_two_sub_le_unperturbedMaxAbscissa` |
| [ClosedLoopStability.lean](Papers/arxiv_2212_04879/ClosedLoopStability.lean) | Sec. 3 (Eq. (29)), Sec. 4 (Lemma 2, Theorem 1, Conjecture 1, Remark 1), Combined Sec. 4–5 | `viscousOpenLoop_freq_elim`, `exists_nondegenerate_closedLoopViscousSolution`, `ereal_re_le_neg_log_two_of_mapClusterPt_unperturbedSpectrum`, `re_le_neg_log_two_of_mapClusterPt_re_unperturbedSpectrum`, `not_mapClusterPt_unperturbedSpectrum`, `exists_tendsto_re_unperturbedSpectrum`, `exists_eta_unperturbedMaxAbscissa_le_neg_log_two_add`, `tendsto_unperturbedMaxAbscissa_nhdsWithin_zero_right`, `exists_mem_Ioo_unperturbedMaxAbscissa_mem_Icc_neg_log_two`, `loss_of_continuity_spectralAbscissa`, `exists_eta_eps_viscousMaxAbscissa_le_neg_log_two_add`, `exists_eta_eps_viscousMaxAbscissa_neg` |
| [ScalarComparison.lean](Papers/arxiv_2212_04879/ScalarComparison.lean) | Sec. 6 (Eqs. (95), (96), Conjecture 2) | `IsScalarInviscidSolution`, `IsCausalScalarInviscidSolution`, `causalScalarInviscid_eq_zero`, `scalarInviscidSpectrum_eq_empty`, `exists_unstable_pole_perturbedScalarInviscid`, `IsScalarViscousSolution`, `scalarViscousCharFn`, `scalarViscousSpectrum`, `scalarViscousMaxAbscissa`, `exists_mem_scalarViscousSpectrum_re_gt`, `nonneg_scalarViscousMaxAbscissa`, `exists_eta_neg_lt_scalarViscousMaxAbscissa` |

## Formalization Notes

This section documents the two mathematical statement discrepancies identified while formalizing
Georges Bastin, Jean-Michel Coron, and Amaury Hayat, *Diffusion and robustness of boundary
feedback stabilization of hyperbolic systems* (`arXiv:2212.04879v1`,
`arxiv-2022-12-09.tex`, DOI `10.1007/s00498-022-00335-0`).

### 1. Silkowski Phase Spectral Radius of the Scalar Comparison Boundary Matrix (`Section 6, line 720`)

- **Source statement (`arXiv:2212.04879v1`, Section 6, line 720)**:
  For the $2 \times 2$ inviscid scalar comparison system (95) (`lines 709–717`),
  $$
  \mathbf{K} = \begin{pmatrix} 1 & -1 \\ 1 & -1 \end{pmatrix},
  $$
  line 720 states that *"the exponential stability is not robust w.r.t. to delay inaccuracy because
  $\bar{\rho}(\mathbf{K}) = \sqrt{2}$."*
- **Discrepancy**: Under the paper's definition of the Silkowski phase spectral radius on line 221,
  $$
  \bar{\rho}(\mathbf{K}) = \max_{\theta \in \mathbb{R}^2}
  \rho\!\left(\mathrm{diag}(e^{-i\theta_1}, e^{-i\theta_2})\,\mathbf{K}\right),
  $$
  choosing $\theta = (0, \pi)$ yields
  $$
  \mathrm{diag}(1, -1)\,\mathbf{K} = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix},
  $$
  which has eigenvalues $0$ and $2$, so $\bar{\rho}(\mathbf{K}) \ge 2$. Conversely,
  $\|\mathbf{K}\|_2 = 2$ (as $\mathbf{K}^\top \mathbf{K} = \bigl(\begin{smallmatrix} 2 & -2 \\ -2 & 2 \end{smallmatrix}\bigr)$
  has eigenvalues $0$ and $4$), giving the exact values $\bar{\rho}(\mathbf{K}) = \rho_2(\mathbf{K}) = 2 \neq \sqrt{2}$.
  The qualitative conclusion on line 720 that $\bar{\rho}(\mathbf{K}) > 1$ (and hence lack of delay
  robustness) holds *a fortiori* and is proved directly for velocity-perturbed inviscid poles in
  `exists_unstable_pole_perturbedScalarInviscid`.
- **Lean counterexample & exact value (`Papers/arxiv_2212_04879/BoundaryMatrix.lean`)**:
  - `Papers.arxiv_2212_04879.two_mem_spectrum_unitPhaseDiag_scalarBoundaryMatrix`:
    proves $(2 : \mathbb{C}) \in \mathrm{spectrum}\,\mathbb{C}\,(\mathrm{unitPhaseDiag}\,[0, \pi] \cdot \mathbf{K}_{\mathbb{C}})$.
  - `Papers.arxiv_2212_04879.l2_opNorm_scalarBoundaryMatrix`: proves $\|\mathbf{K}\|_2 = 2$.
  - `Papers.arxiv_2212_04879.phaseSpectralRadius_scalarBoundaryMatrix` and
    `Papers.arxiv_2212_04879.diagScaledL2OpNorm_scalarBoundaryMatrix`: prove
    $\bar{\rho}(\mathbf{K}) = 2$ and $\rho_2(\mathbf{K}) = 2$.
  - `Papers.arxiv_2212_04879.phaseSpectralRadius_scalarBoundaryMatrix_ne_sqrt_two`: proves
    $\bar{\rho}(\mathbf{K}) \neq \sqrt{2}$.
  - `Papers.arxiv_2212_04879.one_lt_phaseSpectralRadius_scalarBoundaryMatrix`: proves
    $1 < \bar{\rho}(\mathbf{K})$.

### 2. Double-Root Point $s = -1/(4\eta)$ as an Extraneous Factor of Eq. (42) (`Section 4, line 402`)

- **Source statement (`arXiv:2212.04879v1`, Section 4, lines 398–403)**:
  After transforming Eq. (34) ($f_\eta(s)^2 - f_\eta(s)e^{-s} - 1 = 0$) into
  $$
  X_\eta(z)^2 + z e^{-(z^2 - 1)/(4\eta)} X_\eta(z) - z^2 = 0 \qquad \text{(42)}
  $$
  via $z = \sqrt{1 + 4\eta s}$ (Eq. (39)), line 402 writes: *"Let us now observe that
  $X_\eta(0) = 0$. Consequently $z = 0$ is a root of equation (42) for all $\eta$.
  This implies obviously that $s = -1/4\eta \in \mathcal{S}_\eta$ is a pole of the system (i.e. a
  root of the characteristic equation (34))."*
- **Discrepancy**: Multiplying $f_\eta(s)^2 - f_\eta(s)e^{-s} - 1 = 0$ by $z^2$ after substituting
  $f_\eta(s) = z / X_\eta(z)$ introduces the extraneous factor $z = 0$ (corresponding to $s = -1/(4\eta)$,
  where $\lambda_1 = \lambda_2 = 1/(2\eta)$). Evaluating the analytic continuation of $f_\eta$ at
  $s = -1/(4\eta)$ gives
  $$
  f_\eta\!\left(-\frac{1}{4\eta}\right) = \frac{e^{1/(2\eta)}}{1 + \frac{1}{2\eta}},
  $$
  which does not satisfy $f_\eta(s)^2 - f_\eta(s)e^{-s} - 1 = 0$. In fact, for $\eta = 1/2$
  ($s = -1/2$) and for all $0 < \eta \le 1/12$, the point $s = -1/(4\eta)$ is not in $\mathcal{S}_\eta$
  and admits no nonzero solution to the frequency-domain closed-loop boundary-value system
  `IsClosedLoopFreqSolution`.
- **Lean counterexample & exact repair (`Papers/arxiv_2212_04879/ViscousSpectrum.lean`, `AuxiliaryRoots.lean`)**:
  - `Papers.arxiv_2212_04879.unperturbedTransfer_neg_inv_four_eta`: proves
    $f_\eta(-1/(4\eta)) = e^{1/(2\eta)} / (1 + 1/(2\eta))$ for all $\eta > 0$.
  - `Papers.arxiv_2212_04879.neg_half_notMem_unperturbedSpectrum_half` and
    `Papers.arxiv_2212_04879.not_exists_closedLoopFreqSolution_neg_half_half`: disprove
    $(-1/2) \in \mathcal{S}_{1/2}$ and show no nonzero frequency-domain BVP solution exists at
    $(\eta, s) = (1/2, -1/2)$.
  - `Papers.arxiv_2212_04879.neg_inv_four_eta_notMem_unperturbedSpectrum`: proves
    $(-1/(4\eta)) \notin \mathcal{S}_\eta$ for all $0 < \eta \le 1/12$.
  - `Papers.arxiv_2212_04879.viscousDisc_ne_zero_of_mem_unperturbedSpectrum` and
    `Papers.arxiv_2212_04879.cSqrt_viscousDisc_mem_nonzeroAuxRoots_of_mem_unperturbedSpectrum`:
    establish cleanly that for $0 < \eta \le 1/12$, every genuine eigenvalue $s \in \mathcal{S}_\eta$
    satisfies $1 + 4\eta s \neq 0$ and maps into the nonzero root set $\mathcal{Z}_\eta$. This
    fills the justification needed in Lemma 2 (Eq. (50), line 451) so the proof of
    Theorem 1 holds unconditionally.
