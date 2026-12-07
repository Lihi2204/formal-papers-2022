# A Non-iterative Overlapping Schwarz Waveform Relaxation Algorithm for Wave Equation (`arXiv:2203.10477v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record typographical notes and statement discrepancies encountered when formalizing
Fei Wei and Anna Zhao, *A Non-iterative Overlapping Schwarz Waveform Relaxation Algorithm for Wave
Equation*, `arXiv:2203.10477v2` (`main.tex`), together with the amended formulations and explicit
closed-form counterexamples proved in Lean under standard Lean axioms.

---

### 1. Prediction Validation Theorem (Theorem 2.10) and Waveform Time Span Theorem (Theorem 2.11) (`main.tex:430-459`)

#### Source statement (`arXiv:2203.10477v2`, `main.tex:430-459`)

- **Definition 2.9** (`main.tex:430-440`) defines the pointwise agreement span
  $\Delta T_{\max}^k(x) = \max\{\Delta T^k(x) \mid \forall t \in [T_{\mathrm{start}}^k, T_{\mathrm{start}}^k + \Delta T^k(x)],\, \hat p_1(x, t) = \hat p_2(x, t)\}$
  for $x \in \Omega_1 \cap \Omega_2$ and sets
  $\Delta T_{\max}^k = \max_{x \in \Omega_1 \cap \Omega_2} \Delta T_{\max}^k(x)$.
- **Theorem 2.10 (Prediction Validation Theorem)** (`main.tex:442-445`; see also Equations
  (2.11)–(2.12) at `main.tex:471-489`, while Appendix A at `main.tex:687-689` reads `"To be
  complemented"`) states that on $[T_{\mathrm{start}}^k, T_{\mathrm{start}}^k + \Delta T_{\max}^k]$,
  the predictive boundary output waveform of each subdomain equals that of the true solution $u$.
- **Theorem 2.11 (Waveform Time Span Theorem)** (`main.tex:449-459`) states that to assure the
  validity of RSWR, the maximum waveform time span should be less than $\Delta \tau / 2 =
  \Delta X_{\mathrm{overlap}} / (2a)$, followed by Equation (2.10),
  $\Delta T_{\max} < \Delta X_{\mathrm{overlap}} / (2a)$.

#### Discrepancy analysis

1. **Failure of unguarded descriptive bound $\Delta T_{\max} < \Delta \tau / 2$**: Even for
   non-degenerate $C^2$ solutions with strictly nonzero boundary forcing $f_A, f_B$, symmetric
   boundary excitations on a symmetric partition produce $\hat p_1(x_{\mathrm{mid}}, t) =
   \hat p_2(x_{\mathrm{mid}}, t)$ at the overlap midpoint $x_{\mathrm{mid}}$ for all
   $t \in [0, \Delta \hat T_{\mathrm{predict}}]$, so $\Delta T_{\max} = \Delta \hat T_{\mathrm{predict}}$
   can be arbitrarily larger than $\Delta \tau / 2$ (and before boundary waves reach the overlap,
   even the uniform infimum $\inf_{x \in \Omega_1 \cap \Omega_2} \Delta T_{\max}(x)$ exceeds
   $\Delta \tau / 2$).
2. **Failure of unguarded Theorem 2.10 without the characteristic transit cap**: In the same
   symmetric configuration, once $\Delta T_{\max} > \Delta \tau = (X_{1B} - X_{2A}) / a$, the
   characteristic cone of an output boundary extends past the artificial homogeneous Neumann input
   boundary. Specifically, in the symmetric counterexample on $[-4, 1] \cup [-1, 4]$ with $a = 1$
   at $t = 6 \le \Delta T_{\max} = 8$, the wave from the opposite exterior boundary ($x = 4$ for
   $\Omega_1$, or $x = -4$ for $\Omega_2$) arrives at the output boundary ($X_{2A} = -1$ or
   $X_{1B} = 1$, distance $5$) at $t = 5$ in the true solution $u$, but is absent from $\hat p_1$
   (respectively $\hat p_2$) because of the artificial homogeneous Neumann boundary at $X_{1B} = 1$
   (respectively $X_{2A} = -1$); the spurious artificial reflection from that Neumann boundary
   arrives later at $t = 7$ (distance $7$). This causes both $\hat p_i$ and $\partial_x \hat p_i$ at
   the output boundaries to diverge from $u$ and $\partial_x u$ inside $[0, \Delta T_{\max}]$.

#### Lean counterexamples and amended theorems (`PredictionSelection.lean`)

- **Counterexamples**: `Papers.arxiv_2203_10477.predict_and_velocity_literal_counterexample`,
  `Papers.arxiv_2203_10477.velocity_theorem_literal_counterexample`, and
  `Papers.arxiv_2203_10477.predict_theorem_literal_counterexample` construct a smooth $C^2$ wave
  IBVP on $[-4, 1] \cup [-1, 4]$ with $a = 1$, $\Delta \hat T_{\mathrm{predict}} = 8$, and nonzero
  $C^2$ boundary forcing $f_A = f_B = \mathrm{Wave1D.posCube}$ ($\Delta \tau = 2$, $\Delta \tau / 2 = 1$)
  for which $\Delta T_{\max} = 8 > 1$, $\inf_{x \in [-1, 1]} \Delta T_{\max}(x) \ge 3 > 1$, and at
  $t = 6 \le \Delta T_{\max}$ both output-boundary values and output-boundary spatial fluxes of
  $\hat p_1$ and $\hat p_2$ differ from those of $u$.
- **Amended theorems**: `Papers.arxiv_2203_10477.predict_theorem_repaired` and
  `Papers.arxiv_2203_10477.velocity_theorem_prescriptive_valid` prove via characteristic-cone
  energy estimates that output-boundary values and flux waveforms of $\hat p_1$ and $\hat p_2$ match
  $u$ identically on $[T_{\mathrm{start}}, T_{\mathrm{start}} + \Delta T]$ whenever
  $0 \le \Delta T \le \min(\Delta \hat T_{\mathrm{predict}}, \Delta \tau)$ (and in particular under
  the prescriptive condition $\Delta T < \Delta \tau / 2$), while
  `Papers.arxiv_2203_10477.min_half_transit_le_literalMaxWaveformTimeSpan` proves the guaranteed
  positive progress bound $\min(\Delta \hat T_{\mathrm{predict}}, \Delta \tau / 2) \le \Delta T_{\max}$.

---

### 2. Subscript Typo in Sub-Equation (2.14) (`main.tex:519`)

#### Source statement (`arXiv:2203.10477v2`, `main.tex:511-523`)

In Section 2.5 (`Update`), line 4 of Equation (2.14) (`main.tex:519`) writes the updated Neumann
condition at $x = X_{2A}$ for subdomain $\Omega_2$ as
$$
  \left.\frac{\partial p_2(x, t)}{\partial x}\right|_{x = X_{2A}}
    = \left.\frac{\partial \hat p_2(x, t)}{\partial x}\right|_{x = X_{2A}},
  \qquad t \in [T_{\mathrm{start}}^k, T_{\mathrm{start}}^k + \Delta T_{\max}^k].
$$

#### Discrepancy analysis

By Equation (2.9) (`main.tex:396`), $\hat p_2$ satisfies the homogeneous predictive Neumann input
condition $\partial_x \hat p_2(t, X_{2A}) = 0$. Writing $\hat p_2$ instead of $\hat p_1$ on the
right-hand side of `main.tex:519` decouples $\Omega_2$ from $\Omega_1$ and forces
$\partial_x p_2(t, X_{2A}) = 0$, contradicting Equation (2.7) (`main.tex:250`) and Equation (2.11)
(`main.tex:474`), both of which pair the input flux of $\Omega_2$ at $X_{2A}$ with the output flux
$\partial_x \hat p_1(t, X_{2A})$ computed in $\Omega_1$.

#### Lean counterexample and amended theorem (`UpdateLoop.lean`)

- **Counterexample**: `Papers.arxiv_2203_10477.eq_519_literal_typo_counterexample` constructs a
  classical $C^2$ wave IBVP on $[0, 2] \cup [1, 3]$ with $a = 1$, $T_{\mathrm{start}} = 1$, and step
  $\Delta T = 2/5 < 1/2 = \Delta \tau / 2$ where every solution $p_2$ of the literal `main.tex:519`
  system (`IsUpdatedSol2LiteralEq519`) disagrees with the true solution $u$ on $\Omega_2$ at
  $t = 7/5$.
- **Formalized statement**: `Papers.arxiv_2203_10477.IsUpdatedSol2` uses the cross-coupled flux
  $\partial_x p_2(t, X_{2A}) = \partial_x \hat p_1(t, X_{2A})$, and
  `Papers.arxiv_2203_10477.rswr_update_step_exact` proves $p_1 = u$ on $\Omega_1$, $p_2 = u$ on
  $\Omega_2$, and the piecewise combination formula (Equation (2.15), `main.tex:533-538`).

*(Note: A minor typographical slip also appears in the prose display `main.tex:330` after Theorem
2.7, writing $\partial p_1 / \partial t|_{x = X_{1B}}$ on the left-hand side instead of the spatial
derivative $\partial p_1 / \partial x|_{x = X_{1B}}$ specified in Equation (2.6) (`main.tex:238`)
and Definition 2.2 (`main.tex:258`).)*

---

### 3. Interior Endpoint Separation in the $N > 2$ Extension (Theorem 3.2, `main.tex:582-625`)

#### Source statement (`arXiv:2203.10477v2`, `main.tex:582-625`)

In Section 3 (`Algorithm Extended for N > 2`), Definition 3.1 (`main.tex:582-600`) defines
$\Delta T_{\max,\mathrm{global}}^k = \min_{i \ne j} \Delta T_{\max}^k(i, j)$ over pairwise overlaps
(Equations (3.1)–(3.2)), and Theorem 3.2 (Global Maximum Waveform Time Span Theorem,
`main.tex:606-609`) states that within $\Delta T_{\max,\mathrm{global}}^k$, the predictive boundary
output waveform in each subdomain $\Omega_i$ equals that of the true solution.

#### Discrepancy analysis

1. **Unguarded pairwise agreement span**: As in the $N = 2$ case (§1), the pointwise supremum
   $\Delta T_{\max,\mathrm{global}}^k$ can exceed the characteristic transit times even on chains
   whose non-adjacent subdomains are disjoint (`OverlapChain.chain_disjoint_literal_span_witness`).
2. **Strictly interior endpoint staggers on triple-overlapping chains**: When $N \ge 3$, the
   outermost subdomains $\Omega_0$ and $\Omega_{N-1}$ carry the exact physical Dirichlet boundary
   conditions $f_A$ at $X_{0A}$ and $f_B$ at $X_{(N-1)B}$, whereas every **strictly interior**
   subdomain $\Omega_i = [X_{iA}, X_{iB}]$ ($0 < i < N - 1$) imposes artificial homogeneous Neumann
   predictive conditions at **both** endpoints $X_{iA}$ and $X_{iB}$. At the right-facing output
   boundary $X_{(i+1)A} \in \Omega_i$ ($0 < i$), waves from $X_{iB}$ travel distance
   $X_{iB} - X_{(i+1)A}$ (the overlap width $|\Omega_i \cap \Omega_{i+1}|$), whereas waves from the
   artificial left boundary $X_{iA}$ travel distance $X_{(i+1)A} - X_{iA}$; similarly, at the
   left-facing output boundary $X_{iB} \in \Omega_{i+1}$ ($i + 1 < N - 1$), waves from the
   artificial right boundary $X_{(i+1)B}$ travel distance $X_{(i+1)B} - X_{iB}$. When non-adjacent
   subdomains are disjoint ($X_{iB} \le X_{jA}$ for $i + 2 \le j$), every strictly interior stagger
   automatically dominates an adjacent overlap width; when three subdomains overlap, pairwise
   overlap widths alone do not bound $X_{(i+1)A} - X_{iA}$ or $X_{(i+1)B} - X_{iB}$.

#### Lean counterexample and amended theorems (`MultiDomain.lean`)

- **Counterexample**: `Papers.arxiv_2203_10477.OverlapChain.chain_three_domain_separation_counterexample`
  exhibits a 3-subdomain chain $\Omega_0 = [0, 5]$, $\Omega_1 = [1, 6]$, $\Omega_2 = [6/5, 7]$ with
  $a = 1$, $T_{\mathrm{start}} = 1$, $\Delta \hat T_{\mathrm{predict}} = 1$, and $\Delta T = 1/2$,
  strictly smaller than both the literal `literalGlobalMaxTimeSpan` (`= 1`) and every half-overlap
  transit time ($\min_{i \ne j} |\Omega_i \cap \Omega_j| / (2a) = 19/10$), yet at $t = 3/2$ both
  $\hat p_1(3/2, X_{2A})$ and $\partial_x \hat p_1(3/2, X_{2A})$ differ from the true solution at
  the output boundary $X_{2A} = 6/5$.
- **Amended theorems**: `Papers.arxiv_2203_10477.OverlapChain.chainSafeTimeSpan` bounds adjacent
  overlap widths $X_{iB} - X_{(i+1)A}$ together with the strictly interior artificial-Neumann
  staggers $X_{(i+1)A} - X_{iA}$ (for $i > 0$) and $X_{(i+1)B} - X_{iB}$ (for $i + 1 < N - 1$),
  without penalizing the exterior Dirichlet margins at $X_{0A}$ or $X_{(N-1)B}$. In particular, it
  recovers `P.minTransitTime a` identically for $N = 2$
  (`ofPartition2_chainSafeTimeSpan_eq_minTransitTime`), reduces identically to
  $\min_i |\Omega_i \cap \Omega_{i+1}| / a$ whenever non-adjacent subdomains are disjoint
  (`chainSafeTimeSpan_eq_inf_adjOverlapWidth_of_disjoint`), and validates
  `OverlapChain.global_max_time_span_theorem_repaired`,
  `OverlapChain.global_max_time_span_theorem_of_disjoint_nonadjacent`,
  `OverlapChain.chain_rswr_update_exact`, and
  `OverlapChain.chain_rswr_update_exact_of_disjoint_nonadjacent`.

## Source & Attribution

- **Title**: *A Non-iterative Overlapping Schwarz Waveform Relaxation Algorithm for Wave Equation*
- **Author(s)**: Fei Wei, Anna Zhao
- **Copyright**: Copyright © 2022 Fei Wei, Anna Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.10477 (`arXiv:2203.10477v2`, submitted 2022-03-20); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the continuous-time mathematical definitions, domain-decomposition
theorems, characteristic-cone repairs, counterexamples, multi-step time-marching induction, and
$N$-subdomain extension of Fei Wei and Anna Zhao (`arXiv:2203.10477v2`), proved **under standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or external
megatheorems.

- **Formalized scope**: All mathematical definitions and theorems in Sections 2 and 3
  (`main.tex:162-628`), including the original 1D wave IBVP (Equations (2.1)–(2.3)), overlapping
  two-subdomain and $N$-subdomain partitions (Equations (2.4)–(2.7)), input/output boundaries and
  corresponding boundary flux waveforms (Definitions 2.1–2.9 and 3.1), the Decomposition Theorem
  (Theorem 2.7), characteristic-cone repairs and literal counterexamples for the Prediction
  Validation Theorem (Theorem 2.10) and Waveform Time Span Theorem (Theorem 2.11, Equation (2.10)),
  the subdomain update and piecewise combination step (Section 2.5, Equations (2.11)–(2.15)), the
  multi-step time-marching loop (Section 2.6, Equations (2.16)–(2.17)), and the $N > 2$ extension
  (Section 3, Theorem 3.2, Equations (3.1)–(3.3)). Note that Appendix A (`main.tex:687-689`) states
  `"To be complemented"` in `arXiv:2203.10477v2`; complete characteristic-cone energy proofs are
  supplied in Lean.
- **Empirical section note**: Section 4 (`main.tex:629-670`) reports illustrative numerical plots
  (`N = 2` and `N = 10` pulse-source experiments) with no mathematical definitions, propositions, or
  theorems.
- **Statement discrepancies**: As detailed in `## Formalization Notes`, unguarded literal readings
  of Theorems 2.10, 2.11, and 3.2 and Equation (2.14) (`main.tex:519`) admit smooth closed-form
  counterexamples when the selected step size is not bounded by the characteristic transit times;
  both the counterexamples and the amended theorems under explicit finite-speed bounds are proved
  in Lean.

## Shared Foundations (`PaperLib/Analysis/PDE/Wave1D/`)

- `PaperLib.Analysis.PDE.Wave1D.Basic`: intrinsic relative partial derivatives
  (`Wave1D.timeDerivWithin`, `Wave1D.spaceDerivWithin`), classical $C^2$ wave solutions
  (`Wave1D.IsWave1DSolOn`), Schwarz mixed-partial symmetry on product rectangles, two-domain and
  $N$-domain overlapping gluing (`Wave1D.IsWave1DSolOn.glue`, `Wave1D.IsWave1DSolOn.glueChain`), and
  bridges from `TauCeti.PDE.dAlembert`.
- `PaperLib.Analysis.PDE.Wave1D.Cone`: truncated characteristic-cone energy dissipation
  (`Wave1D.coneEnergy_antitoneOn`), left/right/interior characteristic-cone vanishing and difference
  uniqueness, and bounded-interval / semi-infinite IBVP uniqueness under arbitrary combinations of
  Dirichlet and Neumann boundary conditions.
- `PaperLib.Analysis.PDE.Wave1D.Reflection`: causal $C^2$ cubic ramp (`Wave1D.posCube`), general
  and one-sided causal traveling waves (`Wave1D.travelingWave`, `Wave1D.rightCausalWave`,
  `Wave1D.leftCausalWave`), and method-of-images Neumann and Dirichlet spatial reflection operators
  (`Wave1D.neumannReflect`, `Wave1D.dirichletReflect`).

## Paper Module Map (`namespace Papers.arxiv_2203_10477`)

| File | Compiled Source (`main.tex`) | Key Lean Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | §2.1–§2.3, §3 (`L168–420`, `L577–627`), Defs. 2.1–2.6, 2.8, Eqs. (2.1)–(2.9) | `IsTrueSolutionOn`, `IsTrueSolution`, `OverlapPartition2`, `OverlapPartition2.AreCorrespondingWaveforms`, `IsSubdomain1DecompSol`, `IsSubdomain2DecompSol`, `IsPredictiveSol1`, `IsPredictiveSol2`, `OverlapChain`, `OverlapChain.AreCorrespondingWaveforms` |
| `Decomposition.lean` | §2.2 (`L317–343`), Thm. 2.7 | `decomposition_theorem_two_Icc`, `decomposition_theorem_two`, `decomposition_theorem_two_of_correspondingWaveforms`, `isSubdomainDecompSol_iff_eq_true`, `decomposition_theorem_chain_Icc`, `decomposition_theorem_chain`, `OverlapChain.isTrueSolution_glueChain_of_isChainDecompSol` |
| `PredictionSelection.lean` | §2.3–§2.4 (`L347–460`), Def. 2.9, Thms. 2.10–2.11, Eq. (2.10) | `maxPointTimeSpan`, `isGreatest_maxPointTimeSpan`, `OverlapPartition2.literalMaxWaveformTimeSpan`, `OverlapPartition2.uniformOverlapTimeSpan`, `predict_theorem_repaired`, `velocity_theorem_prescriptive_valid`, `min_half_transit_le_literalMaxWaveformTimeSpan`, `predict_and_velocity_literal_counterexample` |
| `UpdateLoop.lean` | §2.5–§2.6 (`L464–575`), Eqs. (2.11)–(2.17) | `IsUpdatedSol1`, `IsUpdatedSol2`, `OverlapPartition2.gluedStepSol`, `rswr_update_step_exact`, `eq_519_literal_typo_counterexample`, `nextPredSpan`, `IsRSWRStep2`, `rswr_multistep_exact`, `rswr_multistep_nonvacuous_witness` |
| `MultiDomain.lean` | §3 (`L577–628`), Def. 3.1, Thm. 3.2, Eqs. (3.1)–(3.3) | `OverlapChain.globalMaxTimeSpan`, `OverlapChain.literalGlobalMaxTimeSpan`, `OverlapChain.chainSafeTimeSpan`, `OverlapChain.ofPartition2_chainSafeTimeSpan_eq_minTransitTime`, `OverlapChain.chainSafeTimeSpan_eq_inf_adjOverlapWidth_of_disjoint`, `OverlapChain.global_max_time_span_theorem_repaired`, `OverlapChain.chain_rswr_update_exact`, `OverlapChain.chain_three_domain_separation_counterexample` |
