# Hybrid Angle Control and Almost Global Stability of Non-Synchronous Hybrid AC/DC Power Grids

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. Tayyebi and F. Dörfler, *"Hybrid Angle Control and Almost Global
Stability of Non-synchronous Hybrid AC/DC Power Grids"* (`arXiv:2203.12256v1`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies and minor typographical notes encountered
while formalizing A. Tayyebi and F. Dörfler, *"Hybrid Angle Control and Almost Global Stability of
Non-synchronous Hybrid AC/DC Power Grids"* (`arXiv:2203.12256v1`, `main.tex`).

---

### 1. Missing $1 / \eta_j$ Factor in the Critical Angle-Damping Threshold $\gamma_{\mathrm{min}, j}$

- **Location in `arXiv:2203.12256v1`**: Section III.B, Theorem 2 (Eq. (11), `main.tex` line 423),
  propagated by reference to Corollary 1 (line 662), Corollary 2 (line 669), and Theorem 3
  (line 674).
- **Printed formula**:
  $$\gamma_{\mathrm{min}, j} = \frac{\eta_j \bigl(1 + (\mu_j \lVert i_j^\star \rVert)^2\bigr)}{G_{\mathrm{dc}, j}} + \frac{\eta_j (\mu_j \lVert v_{\mathrm{dc}, j}^\star \rVert)^2}{R_j} + \frac{1}{2 (D_j - D_{\mathrm{min}, j})}.$$
- **Schur-complement derivation in the paper's proof**:
  In Eq. (23) (`main.tex` lines 648–656) with parameter assignment $\lambda_j = 2 / \eta_j$,
  $\epsilon_{1, j} = \sqrt{G_{\mathrm{dc}, j}} / (\sqrt{2}\, \mu_j \lVert i_j^\star \rVert)$,
  $\epsilon_{2, j} = \sqrt{R_j / 2}$, $\epsilon_{3, j} = \sqrt{R_j} / 2$,
  $\epsilon_{4, j} = \sqrt{G_j} / 2$, and $\epsilon_{5, j} = \sqrt{R_{\mathrm{g}, j}} / 2$
  (`main.tex` line 612), the $3 \times 3$ block $Q_{11, j}$ is
  $$Q_{11, j} = \begin{pmatrix} \frac{2}{\eta_j}\gamma_j - \frac{2 (\mu_j \lVert i_j^\star \rVert)^2}{G_{\mathrm{dc}, j}} - \frac{2 (\mu_j v_{\mathrm{dc,r}, j})^2}{R_j} & -1 & \frac{1}{\eta_j} \\ -1 & \frac{1}{2} G_{\mathrm{dc}, j} & 0 \\ \frac{1}{\eta_j} & 0 & D_j - D_{\mathrm{min}, j} \end{pmatrix}.$$
  For $G_{\mathrm{dc}, j} > 0$ and $D_j > D_{\mathrm{min}, j}$, the Schur complement of the lower
  $2 \times 2$ diagonal block $\mathrm{diag}(\frac{1}{2} G_{\mathrm{dc}, j},\, D_j - D_{\mathrm{min}, j})$
  is positive if and only if
  $$\frac{2}{\eta_j} \gamma_j > \frac{2 (\mu_j \lVert i_j^\star \rVert)^2}{G_{\mathrm{dc}, j}} + \frac{2 (\mu_j v_{\mathrm{dc,r}, j})^2}{R_j} + \frac{2}{G_{\mathrm{dc}, j}} + \frac{1}{\eta_j^2 (D_j - D_{\mathrm{min}, j})}.$$
  Multiplying both sides by $\eta_j / 2 > 0$ divides the last term by $\eta_j$, giving
  $$\gamma_j > \gamma_{\mathrm{min}, j}^{\mathrm{corr}} \triangleq \frac{\eta_j \bigl(1 + (\mu_j \lVert i_j^\star \rVert)^2\bigr)}{G_{\mathrm{dc}, j}} + \frac{\eta_j (\mu_j v_{\mathrm{dc,r}, j})^2}{R_j} + \frac{1}{2 \eta_j (D_j - D_{\mathrm{min}, j})}.$$
  This matches the single-converter formula in the authors' cited companion paper [11, Theorem 4]
  (`main.tex` line 679 and `main.bbl` lines 77–80: A. Tayyebi, A. Anta, and F. Dörfler, *"Hybrid
  angle control and almost global stability of grid-forming power converters"*, `arXiv:2008.07661`).
- **Formalized interconnected counterexample to the unscaled formula**:
  When $\eta_j < 1$, omitting $1 / \eta_j$ strictly lowers the threshold and allows all $2^n$
  equilibria in $\Omega^\star$ (including the desired equilibrium $x_{\mathrm{s}}^\star =
  (\delta_{\mathrm{r}}, y^\star)$) to become unstable hyperbolic saddles. In
  `Papers/arxiv-2203.12256/Counterexample.lean`, we construct an interconnected non-synchronous
  two-grid, one-DC-line hybrid AC/DC power grid `HybridGrid.paperCounterexample : HybridGrid 2 1`
  ($n = 2 \in \mathbb{Z}_{>0}$, $m = 1 \in \mathbb{Z}_{>0}$, directed-graph signed incidence matrix
  $B = [1, -1]^\top$, distinct nominal AC frequencies $\omega_{\mathrm{r}} = (1, 2)$,
  $b = (4, 2)$, $L = C = L_{\mathrm{g}} = (1/5, 1/10)$, $L_{\mathrm{dc}} = (1)$,
  $R_{\mathrm{dc}} = (30000)$, $\eta = (1/100, 1/100)$, $\gamma = (1/2, 1/2)$,
  $\mu = (1/2, 1/2)$, $v_{\mathrm{dc,r}} = (10, 10)$, $\delta_{\mathrm{r}} = (\pi / 2, \pi / 2)$,
  $D = (4, 4)$, $R = G = R_{\mathrm{g}} = G_{\mathrm{dc}} = (1, 1)$) satisfying all standing
  model assumptions (`IsRegulated`, $n, m \in \mathbb{Z}_{>0}$, signed incidence matrix $B$, and
  all positivity/modulation bounds) together with the unscaled inequality `HasPaperStabilityCond`
  ($D_{\mathrm{min}, 0} = 236 / 221 < 4$, $D_{\mathrm{min}, 1} = 59 / 221 < 4$,
  $\gamma_{\mathrm{min,paper}, 0} = 52411789 / 114566400 < 1/2$, and
  $\gamma_{\mathrm{min,paper}, 1} = 785813 / 1867008 < 1/2$). We prove
  (`HybridGrid.paperCounterexample_not_lyapunovStable_of_mem_equilibriumSet`,
  `HybridGrid.paperCounterexample_measure_stableSet_eq_zero_of_mem_equilibriumSet`,
  `HybridGrid.paperCounterexample_not_lyapunovStable_desiredEquilibrium`,
  `HybridGrid.paperCounterexample_measure_stableSet_desiredEquilibrium_eq_zero`,
  `HybridGrid.paperCounterexample_measure_attractingSet_equilibriumSet_eq_zero`,
  `HybridGrid.paperCounterexample_measure_compl_attractingSet_equilibriumSet_ne_zero`,
  `HybridGrid.exists_regulated_hasPaperStabilityCond_unstable_desiredEquilibrium`) that every
  equilibrium in $\Omega^\star$ (including $x_{\mathrm{s}}^\star$) is Lyapunov unstable on
  $\mathbb{M}^2 \times \mathbb{R}^{21}$ with Lebesgue-measure-zero region of attraction, and that
  the set of initial states whose trajectories converge to $\Omega^\star$ (`infDist → 0`) has
  Lebesgue measure zero while $\mathbb{M}^2 \times \mathbb{R}^{21}$ has nonzero volume
  (simultaneously refuting Theorem 2, Corollary 1, and Theorem 3 under the unscaled formula).
- **Formalization resolution**: Both `HybridGrid.gammaMinPaper` (`HasPaperStabilityCond`) and the
  repaired `HybridGrid.gammaMin` (`HasStabilityCond`) are defined in `Lyapunov.lean`; Theorem 2,
  Corollary 1, Corollary 2, and Theorem 3 are proved under `HasStabilityCond`.

---

### 2. Minor Typographical Notes in Proofs and Display Formulas (`arXiv:2203.12256v1`)

None of the items below alter the mathematical statements once standard notation from Eq. (8)
is read in context; they are recorded for completeness:

1. **Proof of Theorem 1 (`main.tex` line 382)**: prints $i_{\mathrm{dc,n}}^\star = -R^{-1} B^\top v_{\mathrm{dc,r}}$
   (for $-R_{\mathrm{dc}}^{-1} B^\top v_{\mathrm{dc,r}}$) and $T_{\mathrm{r}}^\star = T_{\mathrm{r}}$
   (for $T_{\mathrm{m}}^\star = T_{\mathrm{r}}$). Formalized with $R_{\mathrm{dc}}^{-1}$ and
   $T_{\mathrm{m}}^\star$ in `HybridGrid.refNonAngleEq` (`Equilibria.lean`).
2. **LaSalle candidate matrix $P$ (Eq. (14), `main.tex` line 503)**: writes
   $P = \mathrm{diag}(L_{\mathrm{dc}}, \tau_{\mathrm{dc}} \kappa_{\mathrm{dc}}^{-1}, C, L, L_{\mathrm{g}}, J, \tau_{\mathrm{g}} \kappa_{\mathrm{g}}^{-1})$
   with seven blocks instead of the eight non-angle blocks of $K$ in Eq. (8)
   ($C_{\mathrm{dc}}$ in the $v_{\mathrm{dc}}$ slot and $C$ between $L$ and $L_{\mathrm{g}}$).
   The derivative calculation Eq. (15) uses all eight blocks
   $\mathrm{diag}(L_{\mathrm{dc}}, \tau_{\mathrm{dc}} \kappa_{\mathrm{dc}}^{-1}, C_{\mathrm{dc}}, L, C, L_{\mathrm{g}}, J, \tau_{\mathrm{g}} \kappa_{\mathrm{g}}^{-1})$,
   formalized in `HybridGrid.pWeight` (`Lyapunov.lean`).
3. **Trigonometric modulation-error display (`main.tex` line 570)**: writes
   $\lVert E(\delta) \otimes e_j \rVert^2 = 2(1 - \cos(\hat{\delta}_j)) = 4 \sin(\hat{\delta}_j / 2)$
   omitting the exponent $2$ on $\sin$ (and $\mu_j^2$, already factored out in line 561); the very
   next display (line 574) uses $\sin^2(\hat{\delta}_j / 2)$. Proved as
   $\lVert m_j(\delta_j) - m_j(\delta_{\mathrm{r}, j}) \rVert^2 = 4 \mu_j^2 \sin^2(\hat{\delta}_j / 2)$
   in `HybridGrid.vec2SqNorm_modVec_sub` (`Lyapunov.lean`).
4. **Auxiliary decoupling displays (Eq. (19) and Eq. (21), `main.tex` lines 625 and 639)**: line
   625 prints $\hat{i}^\top \varphi \hat{i}$ for $\hat{i}^\top \varphi_3 \hat{i}$ (used as
   $\varphi_3$ in Eq. (16), line 588), and line 639 places the square in $\varphi_8$ as
   $(C_j \lVert v_j^\star \rVert)^2 / (2 \epsilon_{4, j})$ instead of
   $(C_j \lVert v_j^\star \rVert / (2 \epsilon_{4, j}))^2$ (used with $2 \epsilon_{4, j}$ squared
   in Eq. (23), line 654).
5. **Corollary 1 statement (`main.tex` line 662)**: writes
   $x_{\mathrm{s}}^\star = (\theta_{\mathrm{r}}, y^\star)$ for $(\delta_{\mathrm{r}}, y^\star)$
   as defined in line 407.

## Source & Attribution

- **Title**: *Hybrid Angle Control and Almost Global Stability of Non-synchronous Hybrid AC/DC Power Grids*
- **Author(s)**: Ali Tayyebi, Florian Dörfler
- **Copyright**: Copyright © 2022 Ali Tayyebi, Florian Dörfler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.12256 (`arXiv:2203.12256v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2203.12256v1` (latest version on arXiv).
- **State spaces**: Both the lifted Euclidean space `FullState n m = EuclideanSpace ℝ (FullIdx n m)` ($\mathbb{R}^{11n + m}$) and the quotient angle-manifold state space `StateManifold n m = (Fin n → AddCircle (4 * Real.pi)) × NonAngleState n m` ($\mathbb{M}^n \times \mathbb{R}^{10n + m}$) equipped with its canonical product metric and Haar–Lebesgue `MeasureTheory.volume` measure.
- **Statement note (`## Formalization Notes`)**: In Eq. (11) (`main.tex` line 423), the third summand of the critical angle-damping gain $\gamma_{\mathrm{min}, j}$ omits the factor $1 / \eta_j$ dictated by the Schur complement of Eq. (23). Theorems 2–3 and Corollaries 1–2 are formalized under the Schur-complement threshold `HybridGrid.gammaMin` (`HasStabilityCond`), while `Counterexample.lean` formalizes an interconnected non-synchronous two-grid, one-DC-line counterexample (`paperCounterexample : HybridGrid 2 1`, $\omega_{\mathrm{r}} = (1, 2)$, $B = [1, -1]^\top$) showing that under the unscaled formula `HybridGrid.gammaMinPaper` (`HasPaperStabilityCond`) all $2^2 = 4$ equilibria in `equilibriumSet` (including `desiredEquilibrium`) are Lyapunov unstable with Lebesgue-measure-zero basins of attraction, and almost no initial states converge to `equilibriumSet`. See `## Formalization Notes`.

## File & Theorem Map

All paper-specific declarations live inside `namespace Papers.arxiv_2203_12256` and are re-exported by `Papers/arxiv_2203_12256.lean`:

| File | Paper Section / Result | Key Lean Declarations |
|:--- |:--- |:--- |
| `Model.lean` | Sections II & III.A–B (Eqs. (1)–(8)) | `HybridGrid`, `FullState`, `StateManifold`, `projectState`, `shiftAngle`, `abcToDq`, `dqToAbc`, `coiThreePhase_voltage_dq`, `coiThreePhase_torque_dq`, `HybridGrid.f`, `HybridGrid.KInvCLM`, `HybridGrid.vectorField`, `HybridGrid.vectorField_shiftAngle`, `HybridGrid.contDiff_vectorField`, `HybridGrid.sampleTwoGrid` |
| `Equilibria.lean` | Assumption 1 & Theorem 1 (Eq. (9)) | `HybridGrid.acLinearMatrix`, `HybridGrid.acLinearMatrix_quad_neg`, `HybridGrid.acLinearMatrix_isUnit_det`, `HybridGrid.refNonAngleEq`, `HybridGrid.IsRegulated`, `HybridGrid.equilibriumSet`, `HybridGrid.liftedEquilibriumSet`, `HybridGrid.desiredEquilibrium`, `HybridGrid.undesiredEquilibriumSet`, `HybridGrid.exists_regulated_equilibrium_iff_isRegulated`, `HybridGrid.regulated_equilibrium_iff_mem_liftedEquilibriumSet`, `HybridGrid.ncard_equilibriumSet_eq_two_pow`, `HybridGrid.dist_ge_two_pi_of_mem_equilibriumSet_ne`, `HybridGrid.sampleTwoGridBalanced` |
| `Lyapunov.lean` | Theorem 2 (Eqs. (11)–(23)) | `HybridGrid.DMin`, `HybridGrid.gammaMin`, `HybridGrid.gammaMinPaper`, `HybridGrid.HasStabilityCond`, `HybridGrid.HasPaperStabilityCond`, `HybridGrid.lasalleV`, `HybridGrid.hasDerivWithinAt_lasalleV_of_hasDerivWithinAt`, `HybridGrid.vec2SqNorm_modVec_sub`, `HybridGrid.abstractDissipation_le`, `HybridGrid.lasalleDerivExpr_le_neg_dissipation`, `HybridGrid.sampleTwoGridBalanced_hasStabilityCond` |
| `Attractivity.lean` | Theorem 2 (global forward existence & global attractivity) | `HybridGrid.existsUnique_globalForward_of_stabilityCond`, `HybridGrid.tendsto_liftedEquilibriumSet_of_stabilityCond`, `HybridGrid.exists_mem_liftedEquilibriumSet_tendsto_of_stabilityCond`, `HybridGrid.globalAttractivity_of_stabilityCond`, `HybridGrid.globalAttractivity_stateManifold_of_stabilityCond`, `HybridGrid.sampleTwoGridBalanced_globalAttractivity` |
| `LocalStability.lean` | Corollary 1 (local asymptotic stability of $x_{\mathrm{s}}^\star$) | `HybridGrid.exists_quadratic_bounds_lasalleV_closedBall`, `HybridGrid.exists_lift_dist_le_of_StateManifold`, `HybridGrid.localAsymptoticStability_liftedDesiredEquilibrium_of_stabilityCond`, `HybridGrid.localAsymptoticStability_desiredEquilibrium_of_stabilityCond`, `HybridGrid.sampleTwoGridBalanced_localAsymptoticStability` |
| `Instability.lean` | Corollary 2 (instability & null basins of $\Omega_{\mathrm{u}}^\star$) | `HybridGrid.jacobianAtEq`, `HybridGrid.hasFDerivAt_vectorField_at_eq`, `HybridGrid.lyapunovFormS`, `HybridGrid.lyapunovForm_coercive_of_stabilityCond`, `HybridGrid.volume_eq_zero_of_volume_preimage_projectState_eq_zero`, `HybridGrid.not_lyapunovStable_of_mem_undesiredEquilibriumSet`, `HybridGrid.measure_stableSet_eq_zero_of_mem_undesiredEquilibriumSet`, `HybridGrid.measure_union_undesiredEquilibriumSet_basins_eq_zero`, `HybridGrid.sampleTwoGridBalanced_undesired_instability` |
| `MainTheorem.lean` | Theorem 3 (AGAS) & Remark 1 (decentralized scalability) | `HybridGrid.IsAlmostGloballyAsymptoticallyStable`, `HybridGrid.almostGlobalAsymptoticStability_of_stabilityCond`, `HybridGrid.ae_tendsto_desiredEquilibrium_of_stabilityCond`, `HybridGrid.almostGlobalAttractivity_fullState_of_stabilityCond`, `HybridGrid.hasStabilityCond_iff_of_local_eq`, `HybridGrid.exists_gamma_hasStabilityCond_of_DMin_lt_D`, `HybridGrid.sampleTwoGridBalanced_almostGlobalAsymptoticStability` |
| `Counterexample.lean` | Interconnected counterexample (`HybridGrid 2 1`) to unscaled `gammaMinPaper` | `HybridGrid.paperCounterexample`, `HybridGrid.paperCounterexample_isRegulated`, `HybridGrid.paperCounterexample_hasPaperStabilityCond`, `HybridGrid.paperCounterexample_not_lyapunovStable_desiredEquilibrium`, `HybridGrid.paperCounterexample_measure_stableSet_desiredEquilibrium_eq_zero`, `HybridGrid.paperCounterexample_measure_attractingSet_equilibriumSet_eq_zero`, `HybridGrid.exists_regulated_hasPaperStabilityCond_unstable_desiredEquilibrium` |

Reusable general dynamical-systems results on instability and Haar-measure-zero global basins of attraction for hyperbolic equilibria with unstable eigenvalues or indefinite Lyapunov forms are placed in `PaperLib/Dynamics/Flow/UnstableStableNull.lean`.
