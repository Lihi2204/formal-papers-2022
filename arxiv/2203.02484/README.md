# `Papers/arxiv-2203.02484`: Continuation with Non-invasive Control Schemes

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of inherently non-invasive control-based
continuation in Ilias Panagiotopoulos, Jens Starke, Jan Sieber, and Wolfram Just, *Continuation
with Non-invasive Control Schemes: Revealing Unstable States in a Pedestrian Evacuation Scenario*
(`arXiv:2203.02484`).

## Formalization Notes

All references below refer to the compiled LaTeX source
`Pedestrian_flows_revised.tex` of Ilias Panagiotopoulos, Jens
Starke, Jan Sieber, and Wolfram Just, *Continuation with Non-invasive Control Schemes: Revealing
Unstable States in a Pedestrian Evacuation Scenario* (`arXiv:2203.02484`, DOI
`10.1137/22m1482032`). Each item is a minor, locally repairable discrepancy; all downstream
theorems and corollaries in the paper hold and are formally proved in `Papers/arxiv_2203_02484/`
under standard Lean axioms.

---

### 1. Zero-block column dimension in the Hassouneh et al. washout-filter embedding

- **Source location**: `Pedestrian_flows_revised.tex:704` (Section 3.3.1, discussion between
   and ).
- **Source statement**: Under $n_u \le n_x$, the text defines the extended input matrix as
  $B_\mathrm{ext} = [B, 0_{n_x \times (n_u - n_x)}]$.
- **Note**: Because $n_u \le n_x$ and $B \in \mathbb{R}^{n_x \times n_u}$ is augmented to
  an $n_x \times n_x$ matrix matching $[u^\top, \tilde{u}^\top]^\top \in \mathbb{R}^{n_x}$ (with
  $\tilde{K} \in \mathbb{R}^{(n_x - n_u) \times n_x}$ and "$n_x - n_u$ components of the control
  input unused" at line 732), the zero block has $n_x - n_u$ columns rather than $n_u - n_x$.
- **Repair in Lean**: `Papers.arxiv_2203_02484.hassounehExtB` pads `B : Matrix (Fin n_x) (Fin n_u) ℝ`
  with `n_x - n_u` zero columns, and `Papers.arxiv_2203_02484.hassouneh_embedding_eq_washout`
  establishes the exact embedding into `\eqref{eq:wo_ext}`.

---

### 2. Sign of $k_\mathrm{wo}$ in the Hassouneh et al. washout-filter embedding

- **Source location**: `Pedestrian_flows_revised.tex:740-744` (Section 3.3.1, following
  ).
- **Source statement**: With $M = \begin{bmatrix} K \\ \tilde{K} \end{bmatrix}$ nonsingular,
  $P \in \mathbb{R}^{n_x \times n_x}$ nonsingular, and $w = M P^{-1} z$, the paper states that
  Hassouneh et al.'s system `\eqref{wo:hassouneh}` ($\dot{x} = Ax + Bu$, $\dot{z} = P(x - z)$,
  $u = K(x - z)$) corresponds to `\eqref{gen:wo:ode}`–`\eqref{gen:wo:u}` with gains
  $k_\mathrm{st} = M$ and $k_\mathrm{wo} = M P M^{-1}$.
- **Note**: In `\eqref{gen:wo:u}` (`u = k_st x + k_wo w`), substituting
  $k_\mathrm{st} = M$, $k_\mathrm{wo} = + M P M^{-1}$, and $w = M P^{-1} z$ yields
  $k_\mathrm{st} x + k_\mathrm{wo} w = M(x + z)$, which does not equal $M(x - z)$.
- **Counterexample in Lean**: `Papers.arxiv_2203_02484.hassouneh_positive_kwo_counterexample`
  (in `Papers/arxiv_2203_02484/Controllability.lean`) shows that for $n_x = n_u = 1$, $P = 1$,
  $M = 1$, $x = 0$, $z = 1$, both $P$ and $M$ are nonsingular yet
  $M x + (M P M^{-1})(M P^{-1} z) \neq M(x - z)$.
- **Repair in Lean**: Setting $k_\mathrm{wo} = -(M P M^{-1})$ gives
  $k_\mathrm{st} x + k_\mathrm{wo} w = M(x - z)$ (`Papers.arxiv_2203_02484.hassouneh_feedback_identity`)
  and recovers the exact differential equations `\eqref{eq:wo_ext}`
  (`Papers.arxiv_2203_02484.hassouneh_embedding_eq_washout`).

---

### 3. Matrix-pencil typo in the proof of Corollary `thm:combi:controllability`

- **Source location**: `Pedestrian_flows_revised.tex:988` (Section 3.3.3, proof of
  Corollary ).
- **Source statement**: "We choose the weight $a$ such that $a f_x R_u + R_u$ is regular, which is
  possible by the regularity of the matrix pair."
- **Note**: The second summand should be $R_\mu$ rather than $R_u$, matching Lemma
   and the assumed regularity of the matrix pair $(R_\mu, f_x R_u)$. The
  pencil $a f_x R_u + R_u = (a f_x + I) R_u$ can be singular for every $a \in \mathbb{R}$ even
  when $(R_\mu, f_x R_u)$ is regular and the ZIE linearization is controllable.
- **Counterexample in Lean**: `Papers.arxiv_2203_02484.cor_proof_typo_counterexample`
  (in `Papers/arxiv_2203_02484/PitchforkAndWitnesses.lean`) exhibits
  $f_x = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, $f_\mu = (1, 0)^\top$,
  $f_u = (1, 1)^\top$, for which $\det(f_x) \neq 0$, $(R_\mu, f_x R_u)$ is regular, and the ZIE
  linearization is controllable at $a = 0$, yet $\det(a f_x R_u + R_u) = 0$ for all
  $a \in \mathbb{R}$.
- **Repair in Lean**: The statement of Corollary  is unaffected
  and is proved via the regular pencil $a f_x R_u + R_\mu$ in
  `Papers.arxiv_2203_02484.cor_zie_stabilizing_gains`.

---

### 4. Missing minus sign and $\partial_s \mu_\mathrm{eq}$ factor in the stable-projection branch-tangency equation

- **Source location**: `Pedestrian_flows_revised.tex:1259-1260` (Section 3.4.2, between
   and ).
- **Source statement**: From differentiating $f(x_\mathrm{eq}(s), \mu_\mathrm{eq}(s)) = 0$ and
  projecting by $P = I - v_c w_c^\top$, the text writes
  $[I - v_c w_c^\top]\partial_s x_\mathrm{eq} = [f_x|_{\ker w_c^\top}]^{-1}[I - v_c w_c^\top] f_\mu$.
- **Note**: Differentiating $f(x_\mathrm{eq}(s), \mu_\mathrm{eq}(s)) = 0$ yields
  $f_x \partial_s x_\mathrm{eq} + \partial_s \mu_\mathrm{eq}\, f_\mu = 0$. Since $P$ commutes with
  $f_x$, projecting gives $f_x (P \partial_s x_\mathrm{eq}) = -\partial_s \mu_\mathrm{eq}\, (P f_\mu)$,
  so both a minus sign and the factor $\partial_s \mu_\mathrm{eq}$ are missing from the printed
  identity.
- **Counterexample in Lean**:
  `Papers.arxiv_2203_02484.stable_projection_tangent_erratum_counterexample` (in
  `Papers/arxiv_2203_02484/PitchforkAndWitnesses.lean`) constructs a 2D equilibrium branch
  satisfying `IsEquilibriumBranch`, `HasSingleSlowMode`, and `HasPartialObservability` for which
  $f_x (P \partial_s x_\mathrm{eq}) \neq P f_\mu$ (both at $\partial_s \mu_\mathrm{eq} = 2$ and
  at $\partial_s \mu_\mathrm{eq} = 1$, and also $f_x (P \partial_s x_\mathrm{eq}) \neq -P f_\mu$
  at $\partial_s \mu_\mathrm{eq} = 2$), while the amended identity
  $f_x (P \partial_s x_\mathrm{eq}) = -\partial_s \mu_\mathrm{eq}\, (P f_\mu)$ holds.
- **Repair in Lean**: `Papers.arxiv_2203_02484.branch_tangency_stable_eq` proves the exact
  amended identity. For $|\partial_s \mu_\mathrm{eq}| = O(1)$, the downstream $O(\varepsilon)$
  bounds in `\eqref{1d:ycenter}` and `\eqref{1d:eqcenter}` remain valid and are proved in
  `Papers.arxiv_2203_02484.norm_stableProj_branch_tangent_le`,
  `Papers.arxiv_2203_02484.output_tangent_approx_center`, and
  `Papers.arxiv_2203_02484.output_branch_orthogonality_bound`.

---

### 5. Zero ZIE gains on a stable branch ($\lambda_c < 0$)

- **Source location**: `Pedestrian_flows_revised.tex:1364-1366` (Section 3.4.3, parenthetical
  remark immediately following ).
- **Source statement**: "(if $\lambda_c < 0$, $K_{\mathrm{st},y} = K_{\mathrm{st},\mu} = 0$
  stabilizes such that the condition $w_c^\top f_u \neq 0$ is not necessary in that case)."
- **Note**: Setting $K_{\mathrm{st},y} = K_{\mathrm{st},\mu} = 0$ makes the bottom row of
  the reduced 2D ZIE Jacobian $A_\mathrm{ZIE}$ identically zero, so $\det(A_\mathrm{ZIE}) = 0$
  (violating the strict inequality $\lambda_c K_{\mathrm{st},\mu} - w_c^\top f_\mu K_{\mathrm{st},y} > 0$
  in `\eqref{1d:combi:gaincrit1}`) and $A_\mathrm{ZIE}$ has a zero eigenvalue rather than being
  Hurwitz stable.
- **Counterexample in Lean**: `Papers.arxiv_2203_02484.not_isHurwitzStable_zieSlowJac_zero_gains`
  (in `Papers/arxiv_2203_02484/SlowDimension.lean`) and
  `Papers.arxiv_2203_02484.zie_zero_gains_stable_branch_counterexample` (in
  `Papers/arxiv_2203_02484/PitchforkAndWitnesses.lean`) show that at $\lambda_c = -1 < 0$ the
  matrix $A_\mathrm{ZIE}$ with $(K_{\mathrm{st},y}, K_{\mathrm{st},\mu}) = (0, 0)$ is not Hurwitz
  stable.
- **Repair in Lean**: Choosing $K_{\mathrm{st},y} = 0$ and any $K_{\mathrm{st},\mu} < 0$ (e.g.,
  $K_{\mathrm{st},\mu} = -1$) yields an upper-triangular Jacobian with eigenvalues
  $\lambda_c < 0$ and $K_{\mathrm{st},\mu} < 0$, which is Hurwitz stable regardless of
  $w_c^\top f_u$ (`Papers.arxiv_2203_02484.isHurwitzStable_zieSlowJac_of_neg_zero_output_gain`,
  `Papers.arxiv_2203_02484.exists_isHurwitzStable_zieSlowJac_iff`).

## Source & Attribution

- **Title**: *Continuation with Non-invasive Control Schemes: Revealing Unstable States in a Pedestrian Evacuation Scenario*
- **Author(s)**: Ilias Panagiotopoulos, Jens Starke, Jan Sieber, Wolfram Just
- **Copyright**: Copyright © 2023 Ilias Panagiotopoulos, Jens Starke, Jan Sieber, Wolfram Just (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.02484 (`arXiv:2203.02484v2`); DOI: https://doi.org/10.1137/22m1482032; SIAM Journal on Applied Dynamical Systems (Rank #160)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every mathematical theorem, lemma, corollary, non-invasiveness identity, controllability
  characterization, stabilization criterion, single-slow-dimension reduction, two-timescale
  singular-perturbation Hurwitz theorem, gain-choice inequality, and pitchfork-bifurcation
  analysis in `Pedestrian_flows_revised.tex` (`arXiv:2203.02484`)
  is formalized and proved in `namespace Papers.arxiv_2203_02484` under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
  axioms/megatheorems.
- Sections 4 and 5 of the paper also report numerical simulations of a 100-particle social-force
  pedestrian evacuation model (`Figures/` and `figurespedestrians/`). Those empirical numerical
  experiments and plots are not part of the formal proof scope; the analytical gain-choice
  relations from Section 4.3.3 and Section 5.2 are formalized in `SlowDimension.lean`.
- Five minor, locally repairable discrepancies found in the source text are documented with
  explicit Lean counterexamples and repairs in `## Formalization Notes`.

## Module Map

| File | Contents |
|:--- |:--- |
| [Papers/arxiv_2203_02484.lean](Papers/arxiv_2203_02484/) | Top-level umbrella re-exporting all five modules. |
| [Defs.lean](Papers/arxiv_2203_02484/Defs.lean) | Matrix-pencil regularity (`IsRegularMatrixPair`, `pencilDetPoly`), equilibrium branches (`IsEquilibriumBranch`), linearized and nonlinear closed-loop systems for washout filters, parameter control, and zero-in-equilibrium (ZIE) feedback, single-slow-dimension spectral splitting (`HasSingleSlowMode`, `HasPartialObservability`, `stableProj`), reduced 2D slow-manifold Jacobians (`washoutSlowJac`, `paramSlowJac`, `zieSlowJac`), and the pitchfork symmetry-enforcing system. |
| [Controllability.lean](Papers/arxiv_2203_02484/Controllability.lean) | Inherent non-invasiveness of washout, parameter-control, and ZIE feedback; Kalman controllability characterizations (`thm:washout`, `thm:SP`, `thm:combi`); Hassouneh et al. washout-filter subsumption (`hassouneh_embedding_eq_washout`, `hassouneh_positive_kwo_counterexample`); matrix-pair regularity characterization of ZIE controllability (`exists_isControllable_zie_iff_isRegularMatrixPair`); and nonlinear linearization bridges. |
| [Stabilization.lean](Papers/arxiv_2203_02484/Stabilization.lean) | Arbitrary-decay-rate linear feedback stabilization (`isControllable_iff_forall_exists_shifted_isHurwitzStable`); uniform prescribed-rate Poincaré–Lyapunov local exponential stability (`exists_uniform_localExpDecay_gt_of_shifted_isHurwitzStable`); `C^1` equilibrium persistence via the implicit function theorem (`exists_persistent_eq_localExpDecay_gt`); Corollary `thm:combi:controllability` (`cor_zie_stabilizing_gains`) and concrete 2D fold witness; washout, parameter-control, algebraic parameter-feedback, and classical state-feedback persistence corollaries. |
| [SlowDimension.lean](Papers/arxiv_2203_02484/SlowDimension.lean) | Spectral projection identities, eigenvector normalization under partial observability, equilibrium-branch tangency and `O(ε)` output-gradient bounds, exact 2D Hurwitz stability and gain-existence criteria for washout (`sec:1d:SO`), parameter-control (`sec:1d:SP`), and ZIE (`sec:1d:combi`) schemes, quantitative ZIE gain advantage (`abs_gain_lower_bound_paramControl`, `zie_exists_arbitrarily_small_output_gain`), full-dimensional two-timescale singular-perturbation Hurwitz theorem (`isHurwitzStable_fullZie_of_zieSlowJac_and_small_eps`), and pedestrian-flow gain inequalities (`secant_orthogonal_to_control_line`, `paramControl_pedestrian_gain_bounds`). |
| [PitchforkAndWitnesses.lean](Papers/arxiv_2203_02484/PitchforkAndWitnesses.lean) | Reflection-symmetry pitchfork obstruction (`not_isRegularMatrixPair_of_reflection_pitchfork`, `not_isControllable_zie_pitchforkNormalForm`), symmetry-enforcing control law (`out:pitchfork`, `isControllable_pitchfork1D_iff`, `isControllable_pitchfork1D_normalForm`), intended-domain 2D fold and simultaneous washout/parameter-control failure non-vacuity witnesses, and compiling counterexamples for the documented formalization notes. |

## Verification

Built and checked against the frozen workspace state with:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2203_02484'`
- `lake exe axioms --module 'Papers.arxiv_2203_02484'`
