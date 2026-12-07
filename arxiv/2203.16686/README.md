# Formalization of `arXiv:2203.16686v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Demyan Yarmoshik, Alexander Rogozin, Oleg. O. Khamisov, Pavel Dvurechensky, and Alexander Gasnikov, *Decentralized convex optimization under affine constraints for power systems control* (`arXiv:2203.16686v1`, submitted 2022-03-30).

## Source & Attribution

- **Title**: *Decentralized convex optimization under affine constraints for power systems control*
- **Author(s)**: Demyan Yarmoshik, Alexander Rogozin, Oleg. O. Khamisov, Pavel Dvurechensky, Alexander Gasnikov
- **Copyright**: Copyright © 2022 Demyan Yarmoshik, Alexander Rogozin, Oleg. O. Khamisov, Pavel Dvurechensky, Alexander Gasnikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.16686 (`arXiv:2203.16686v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean 4 theorems, equivalences, smoothness and radius bounds, decentralized Extragradient convergence rates, DC-OPF reduction results, explicit source-discrepancy counterexamples, and non-vacuity convergence witnesses are formalized in `namespace Papers.arxiv_2203_16686` strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` or conjecture axioms.

## Scope Notes

Section 8's numerical experiment (`fig:no-cons`, `pics/{Ax-b_W,f_W}.eps`) reports empirical 15,000-iteration MATLAB/CVX-style convergence curves on a 6-bus IEEE/MATPOWER system from `[7428969]`; in place of empirical simulations, [`PowerFlow.lean`](Papers/arxiv_2203_16686/PowerFlow.lean) and [`ConvergenceWitnesses.lean`](Papers/arxiv_2203_16686/ConvergenceWitnesses.lean) formalize the full DC-OPF reduction (`DCOptimalPowerFlow`), prove joint KKT saddle-point existence and $O(1/N)$ convergence on the connected 3-bus network `threeBusDCOPF`, and execute every block and residual bound simultaneously on the full-features two-agent quadratic witness `fullFeatures_ergodic_convergence_witness`.

## Module Map

Root umbrella: [`Papers/arxiv-2203.16686.lean`](Papers/arxiv_2203_16686/) (`Papers.arxiv_2203_16686`).

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2203_16686/Defs.lean) | `DistributedProgram`, Euclidean spaces, coordinate boxes & projections, centralized/distributed feasibility and optimality, `HasSmoothConvexObj`, `IsCommMatrix`, `commAction` |
| [`SaddleEquivalence.lean`](Papers/arxiv_2203_16686/SaddleEquivalence.lean) | Section 4.1 centralized (`eq:sf-sp`) and distributed (`eq:sf-sp:d`) saddle problems, polyhedral KKT equivalence, and Section 4.2 Khamisov comparison (`khamisovLagrangian`) |
| [`DomainAndSmoothness.lean`](Papers/arxiv_2203_16686/DomainAndSmoothness.lean) | Box radii, gradient norms, Section 6.1 `dualRadiusY`/`dualRadiusTildeY`, interior stationarity, Lemma 1 (`ballDistDualSet`), and `lemma1_active_box_counterexample` |
| [`SaddleState.lean`](Papers/arxiv_2203_16686/SaddleState.lean) | Six-block carrier `SaddleState` on `Fin 3 ⊕ Fin 3`, `algPrimalSet`/`algDualSet`/`algSaddleSet`, `distSaddlePhi`, `distSaddleOp`, Fréchet gradients, convexity-concavity |
| [`Algorithm.lean`](Papers/arxiv_2203_16686/Algorithm.lean) | Section 5 Algorithm 1 (`decentralizedExtragradient*`), weighted variant (`weightedDecentralized*`), `alg1_omitted_shared_adjoint_counterexample`, Remark 1 (`remark1_generalConvexSet_saddle_gap_le`) |
| [`SmoothnessAndBounds.lean`](Papers/arxiv_2203_16686/SmoothnessAndBounds.lean) | Section 6.2 bounds (`boundGradY`, `boundGradTx`, `consRadiusZ`, `consRadiusTildeZ`), Lemma 2 (`ballAlgSaddleSet`), `section6_omitted_gradTx_counterexample`, Section 6.3 (`smoothLxx`, `smoothLxy`, `smoothLyy`) |
| [`PowerFlow.lean`](Papers/arxiv_2203_16686/PowerFlow.lean) | Section 8 `DCOptimalPowerFlow`, reduction to `DistributedProgram`, `threeBusDCOPF_refutes_unbound_nodal_balance`, `threeBusDCOPF_interior_saddle_witness`, `exists_algSaddlePoint_threeBusDCOPF` |
| [`ConvergenceRates.lean`](Papers/arxiv_2203_16686/ConvergenceRates.lean) | Section 7 `opWeightedLipschitz`, `distSaddleOp_blockWeightedLipschitz`, `ballAlgWeightedAvg`, `decentralized_ergodic_convergence_rates_*`, objective suboptimality & repaired residual bounds |
| [`Witnesses.lean`](Papers/arxiv_2203_16686/Witnesses.lean) | Complete-graph Laplacian spectral helpers, `eq_cpc_p_W_sign_counterexample`, `section7_Lzeta_factor2_counterexample`, `section7_z0_substitution_counterexample` |
| [`ConvergenceWitnesses.lean`](Papers/arxiv_2203_16686/ConvergenceWitnesses.lean) | `section7_residual_inversion_counterexample`, `section7_lambdaMinPos_inversion_counterexample`, `threeBusDCOPF_ergodic_convergence_witness`, `fullFeatures_ergodic_convergence_witness` |

## Upstream Mathematical Library Dependencies

Built on Mathlib, TauCeti, and paper-independent `PaperLib` modules:
- `PaperLib.Analysis.Matrix.PositiveSpectralGap.{Basic,Kronecker,LoewnerBounds}`
- `PaperLib.Analysis.Matrix.SpectralPartition.Basic`
- `PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh`
- `PaperLib.Optimization.DualDecomposition.Basic`
- `PaperLib.Optimization.FirstOrder.Extragradient`
- `PaperLib.Optimization.GameTheory.VariationalInequality`
- `PaperLib.Optimization.Minimax.SaddleOperator`
- `PaperLib.Optimization.TrustRegion.ProjectedGradient`
- `PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality`

## Correspondence with `main.tex`

- **Sections 2–3 (`eq:cp:p`, `eq:cpc:p`, `ass:fk`, `ass:blocks`, `eq:boldsymW`)**: `DistributedProgram`, `HasSmoothConvexObj`, `IsCentralizedOpt`, `IsDistributedOpt`, `IsCommMatrix`, `commMatrix`, `commAction` (`Defs.lean`).
- **Section 4.1 (`eq:sf-sp`, `eq:sf-sp:d`, `eq:cpc:p:W`)**: `centralLagrangian`, `distLagrangian`, `isCentralizedOpt_iff_exists_distSaddlePoint`, `distSaddlePoint_to_centralSaddlePoint`, `centralSaddlePoint_to_distSaddlePoint` (`SaddleEquivalence.lean`); `eq_cpc_p_W_sign_counterexample` (`Witnesses.lean`).
- **Section 4.2 (`eq:zero`, `eq:g`, `eq:dp:mp`, `eq:rf-lg-uf`, `eq:sf-sp:d:m`)**: `khamisovMatrix_eq_submatrix_commMatrix`, `khamisovMatrix_mulVec_swap`, `distSaddlePoint_eqOnly_iff_khamisovSaddlePoint` (`SaddleEquivalence.lean`).
- **Section 5 (`alg:extragrad`)**: `decentralizedExtragradient*`, `weightedDecentralized*`, explicit coordinatewise clipping lemmas, `alg1_omitted_shared_adjoint_counterexample` (`Algorithm.lean`), six-block operator `distSaddleOp` (`SaddleState.lean`).
- **Section 6.1 (Lemma 1, `eq:zerograd_1`, `eq:zerograd_2`, `eq:ry-sf`)**: `dualRadiusY`, `dualRadiusTildeY`, `centralSaddlePoint_interior_stationarity`, `norm_dualY_le_of_interior`, `exists_centralSaddlePoint_dualRadius_of_eqOnly`, `isDistSaddlePoint_to_ballDistDualSet`, `isDistSaddlePoint_of_ballDistDualSet_lt`, `lemma1_active_box_counterexample` (`DomainAndSmoothness.lean`).
- **Section 6.2 (Lemma 2, gradient bounds, consensus dual radii)**: `boundGradY`, `boundGradTx`, `consRadiusZ`, `consRadiusTildeZ`, `isDistSaddlePoint_to_ballAlgSaddleSet`, `isDistSaddlePoint_of_ballAlgSaddleSet_lt`, `exists_ballAlg_distSaddlePoint_of_interior`, `section6_omitted_gradTx_counterexample` (`SmoothnessAndBounds.lean`).
- **Section 6.3 (`L_{xx}, L_{xy}, L_{yx}, L_{yy}`)**: `smoothLxx`, `smoothLxy`, `smoothLyy`, `sepSaddleGrad_lipschitz_*` (`SmoothnessAndBounds.lean`).
- **Section 7 (`L_ζ`, duality gap, objective and residual convergence rates)**: `opWeightedLipschitz`, `canonicalOpWeightedLipschitz`, `distSaddleOp_blockWeightedLipschitz`, `decentralized_ergodic_convergence_rates`, `decentralized_ergodic_convergence_rates_centered`, `decentralized_ergodic_convergence_rates_uncentered`, `primalObj_sub_distPrimalObj_le`, `coupledViolation_bound_of_dualRadiusY`, `sharedViolation_bound_of_dualRadiusTildeY`, `commAction_by_bound_of_consRadiusZ`, `commAction_tbx_bound_of_consRadiusTildeZ` (`ConvergenceRates.lean`); counterexamples in `Witnesses.lean` and `ConvergenceWitnesses.lean`.
- **Remark 1 (`noneuclidian`)**: `remark1_generalConvexSet_saddle_gap_le` (`Algorithm.lean`).
- **Section 8 (DC-OPF application)**: `DCOptimalPowerFlow`, `isDCOPFOpt_iff_exists_distSaddlePoint`, `isDCOPFOpt_iff_exists_algSaddlePoint`, `threeBusDCOPF_refutes_unbound_nodal_balance`, `threeBusDCOPF_interior_saddle_witness`, `exists_algSaddlePoint_threeBusDCOPF` (`PowerFlow.lean`); `threeBusDCOPF_ergodic_convergence_witness`, `fullFeatures_ergodic_convergence_witness` (`ConvergenceWitnesses.lean`).

## Formalization Notes

Each note below documents a mathematical discrepancy between the literal text of `main.tex` (`arXiv:2203.16686v1`) and the verified Lean 4 formalization, together with its compiling counterexample theorem (proved under standard Lean axioms on problem instances satisfying all standing assumptions) and repaired formulation.

1. **Section 4.1 (`eq:cpc:p:W`, `main.tex:284-285`) — Sign of replicated shared constraints**:
   - *Source text (`arXiv:2203.16686v1`, `main.tex:284-285`)*: The distributed copy constraints write `\tilde A \tilde x^k + \tilde b = 0` and `\tilde C \tilde x^k + \tilde d \le 0`, reversing the signs of `\tilde b` and `\tilde d` relative to `\tilde A \tilde x - \tilde b = 0` and `\tilde C \tilde x - \tilde d \le 0` in `(eq:cpc:p)` (`main.tex:163-164`) and `(eq:sf-sp:d)` (`main.tex:300-302`).
   - *Counterexample*: `Papers.arxiv_2203_16686.eq_cpc_p_W_sign_counterexample` ([`Witnesses.lean`](Papers/arxiv_2203_16686/Witnesses.lean)) exhibits a one-agent program and point `tx` satisfying `sharedEqResidual P tx = 0` and `sharedIneqResidual P tx ≤ 0` whose literal `+ b̃` / `+ d̃` expressions evaluate to `2`.
   - *Formalized repair*: Replicated shared constraints use `sharedEqResidual` (`Ã x̃^k - b̃ = 0`) and `sharedIneqResidual` (`C̃ x̃^k - d̃ ≤ 0`) consistently with `(eq:cpc:p)` and `(eq:sf-sp:d)`.

2. **Section 5 (`alg:extragrad`, `main.tex:420, 438`) — Omitted shared-constraint adjoint in `x̃^k` updates**:
   - *Source text (`arXiv:2203.16686v1`, `main.tex:420, 438`)*: Both the half-step and full-step `x̃^k` updates in Algorithm 1 omit `- h (Ãᵀ, C̃ᵀ) ỹ^k` arising from differentiating the shared-constraint inner product `ỹ^{k⊤}(Ã x̃^k - b̃; C̃ x̃^k - d̃)` in `(eq:sf-sp:d)` with respect to `x̃^k` (see also minor notation typos in `main.tex:414, 419, 426, 437, 444, 478`: missing copy index/subscript on `\tilde y`, `\proj_\sX` on `x^k`, superscripted `\tilde A^k, \tilde b^k, \tilde C^k, \tilde d^k`, and average summation index `k`).
   - *Counterexample*: `Papers.arxiv_2203_16686.alg1_omitted_shared_adjoint_counterexample` ([`Algorithm.lean`](Papers/arxiv_2203_16686/Algorithm.lean)) constructs a connected two-agent smooth convex instance satisfying all standing assumptions (`IsCommMatrix`, `HasSmoothConvexObj`, nonempty compact boxes) with a distributed saddle point `z*` where the literal Algorithm 1 update (`literalAlg1Step`) fails to fix `z*` for every step size `0 < h < 1`.
   - *Formalized repair*: `distPrimalGrad` and `decentralizedExtragradientHalf`/`decentralizedExtragradientStep` (and the block-weighted updates) include `- h • sharedAdjoint P (tby k)` in block `(.inl 1)`, keeping `z*` fixed.

3. **Section 6.1 (`eq:zerograd_1`, `eq:zerograd_2`, Lemma 1, `main.tex:491-526`) — Missing interiority and cone hypotheses**:
   - *Source text (`arXiv:2203.16686v1`, `main.tex:491-526`)*: Equations `(eq:zerograd_1)`–`(eq:zerograd_2)` apply unconstrained Lagrangian stationarity `∇_x L = 0` and `∇_{x̃} L = 0` despite the box constraints of Assumption 2 (`ass:blocks`), and Lemma 1 claims unconstrained-to-ball equivalence on `‖y‖ ≤ R_y`, `‖ỹ‖ ≤ R_{ỹ}` without requiring `(x*, x̃*)` to lie in the interior of `X × X̃` (or noting that orthogonal projection onto `(ker(Aᵀ, Cᵀ))^⊥` preserves cone nonnegativity `μ ≥ 0` in general only in the equality-only case, while writing `ker A^T`).
   - *Counterexample*: `Papers.arxiv_2203_16686.lemma1_active_box_counterexample` ([`DomainAndSmoothness.lean`](Papers/arxiv_2203_16686/DomainAndSmoothness.lean)) constructs a connected two-agent smooth strongly convex instance with unique feasible optimal point `bx* = 0` on the box boundary `[0, 1]²` and optimal value `4`, where `dualRadiusY < 4` excludes the unique KKT multiplier and every ball-constrained saddle point on `ballDistDualSet` has value `< 2` and fails both feasibility and unconstrained saddle optimality.
   - *Formalized repair*: Stationarity and dual norm bounds (`centralSaddlePoint_interior_stationarity`, `norm_dualY_le_of_interior`, `norm_scaled_dualTildeY_le_of_interior`, `exists_ball_distSaddlePoint_of_interior_centralSaddlePoint`) include `bx ∈ interior (privateBoxSet P)`, `tx ∈ interior (sharedBox P)`, and `(ker (Aᵀ, Cᵀ))ᗮ` / `(ker (Ãᵀ, C̃ᵀ))ᗮ` orthogonality (with equality-only orthogonal projection `exists_centralSaddlePoint_dualRadius_of_eqOnly` and strict-slack converse `isDistSaddlePoint_of_ballDistDualSet_lt`).

4. **Section 6.2 (`main.tex:569, 574, 585`) — Omitted `∇_{x̃} f^k` term and `√l` factor in `M_{x̃}` and `R_{z̃}`**:
   - *Source text (`arXiv:2203.16686v1`, `main.tex:569, 574, 585`)*: The estimate for `‖∇_{x̃^k} g^k‖` at `main.tex:569` omits `∇_{x̃^k} f^k(x^k, x̃^k)`, `main.tex:574` drops the factor `√l` when substituting `R_{ỹ}` from `eq:ry-sf` into `σ_max((Ãᵀ, C̃ᵀ)) R_{ỹ}` (`boundGradTxLit`), and `main.tex:585` prints subscript `M_{\tilde{\mathbf{x}}}` for `M_{x̃}`.
   - *Counterexample*: `Papers.arxiv_2203_16686.section6_omitted_gradTx_counterexample` ([`SmoothnessAndBounds.lean`](Papers/arxiv_2203_16686/SmoothnessAndBounds.lean)) constructs a connected two-agent instance satisfying all standing assumptions with strictly interior central saddle point `(0, 0, 0, 0)` and positive `((sharedConMatrix P)ᵀ).minPosSingularValue` and `W.lambdaMinPos`, where `boundGradTxLit = 0` forces the un-repaired `R_{z̃}` ball radius to `0` so every ball-constrained saddle point has value `≤ -20 < 0` and is infeasible, while `consRadiusTildeZ` recovers a genuine distributed saddle point.
   - *Formalized repair*: `boundGradTx` defines `M_{x̃} = maxLocalGradNormTx P gTx + ‖(sharedConMatrix P)ᵀ‖ * dualRadiusTildeY P gTx = maxLocalGradNormTx P gTx + √l * boundGradTxLit P gTx`, used in `consRadiusTildeZ` and Lemma 2 (`exists_ballAlg_distSaddlePoint_of_interior`).

5. **Section 7 (`main.tex:693, 708-711`) — Factor `2` instead of `√(2l)` in consensus terms of `L_ζ`**:
   - *Source text (`arXiv:2203.16686v1`, `main.tex:693`)*: The printed expression for `L_ζ` replaces `R_{x̃} R_{z̃} ‖W‖` and `R_y R_z ‖W‖` with terms having coefficient `2` in place of `√(2l)` arising from `R_z` and `R_{z̃}` (while also mixing combined radii `R_{\mathbf{x}\tilde{\mathbf{x}}}` / `R_{\mathbf{y}\tilde{\mathbf{y}}}` with gradient bounds `M_{\mathbf{x}\tilde{\mathbf{x}}}` / `M_{\mathbf{y}\tilde{\mathbf{y}}}`; additionally `main.tex:708` repeats `\bz` omitting `\tbz` and `main.tex:710` omits `^2` on `‖\bz‖`).
   - *Counterexample*: `Papers.arxiv_2203_16686.section7_Lzeta_factor2_counterexample` ([`Witnesses.lean`](Papers/arxiv_2203_16686/Witnesses.lean)) constructs a connected `l = 9` agent smooth convex instance with interior central saddle point where the literal factor-2 expression `L_lit` is strictly smaller than `canonicalOpWeightedLipschitz` and fails the block-weighted operator Lipschitz inequality for `distSaddleOp`.
   - *Formalized repair*: `opWeightedLipschitz` (`canonicalOpWeightedLipschitz`) uses `r_tbx * r_tz * ‖W‖ + r_y * r_z * ‖W‖` and satisfies `distSaddleOp_blockWeightedLipschitz`.

6. **Section 7 (`main.tex:718-721`) — Substituting `z = 0` into the ergodic duality gap and `3 L_ζ / N` rate**:
   - *Source text (`arXiv:2203.16686v1`, `main.tex:718-721`)*: The derivation sets `bz = 0` alongside `bx = bx*, tx = tx*, y = 0, ỹ = 0, z̃ = 0` in the duality gap inequality to deduce the `O(1/N)` primal objective bound `3 L_ζ / N`. Whenever a node has nonzero local residual `localResidual P k (bx* k) ≠ 0`, setting `bz = 0` fails to cancel the consensus-dual cross terms at `z*`.
   - *Counterexample*: `Papers.arxiv_2203_16686.section7_z0_substitution_counterexample` ([`Witnesses.lean`](Papers/arxiv_2203_16686/Witnesses.lean)) gives an interior two-agent instance initialized at `(bx*, tbx*)` at `N = 1` where `primalObj* < distSaddlePhi(u*(0), avg_v)`, so the `bz = 0` gap strictly underestimates `distPrimalObj(avg) - primalObj*`.
   - *Formalized repair*: `residual_bounds_of_saddle_gap` substitutes `bz = bz*` (alongside `y = 0, ỹ = 0, z̃ = 0`), establishing `distPrimalObj(avg) - primalObj* ≤ 3 L_ζ / (2 N)` under centered initialization (`decentralized_ergodic_convergence_rates_centered`) and `≤ 9 L_ζ / (2 N)` under arbitrary box initialization (`decentralized_ergodic_convergence_rates_uncentered`).

7. **Section 7 (`main.tex:724-727`) — Omitted gradient-norm and RHS-bound denominators, `min_k` substitution, and missing positive parts**:
   - *Source text (`arXiv:2203.16686v1`, `main.tex:724-727`)*: Dividing the duality-gap residual bounds by `R_y, R_{ỹ}, R_z, R_{z̃}` places `σ_min^+` and `λ_min^+` in the numerator, and the printed expressions omit the accompanying gradient-norm and RHS-bound denominators (`maxGradNormBx`, `l * maxGradNormTx`, `√(2l) * boundGradY`, and `√(2l) * boundGradTx`), substitute `min_k σ_min^+(A^{k⊤}, C^{k⊤})` for the joint matrix singular value `σ_min^+((A^⊤, C^⊤))`, and write `‖Cx_N - d‖` / `‖C̃ x̃_N - d̃‖` without positive parts `[·]_+` on inequality residuals.
   - *Counterexamples*:
     - `Papers.arxiv_2203_16686.section7_residual_inversion_counterexample` ([`ConvergenceWitnesses.lean`](Papers/arxiv_2203_16686/ConvergenceWitnesses.lean)) refutes the literal unnormalized coupled residual bound (`main.tex:724`) on a two-agent interior smooth instance while verifying the repaired `maxGradNormBx`-divided bound, and gives a concrete pair `(A⁰, A¹)` where `min_k σ_min^+(A^{k⊤}) ≥ 1` while `σ_min^+(Aᵀ) < 1/100`.
     - `Papers.arxiv_2203_16686.section7_lambdaMinPos_inversion_counterexample` ([`ConvergenceWitnesses.lean`](Papers/arxiv_2203_16686/ConvergenceWitnesses.lean)) refutes the literal unnormalized dual-consensus bound (`main.tex:726`) on an interior two-agent instance while verifying the repaired `boundGradY`-divided bound.
   - *Formalized repair*: `coupledViolation`, `sharedViolation`, and the repaired residual theorems (`coupledViolation_bound_of_dualRadiusY`, `sharedViolation_bound_of_dualRadiusTildeY`, `commAction_by_bound_of_consRadiusZ`, `commAction_tbx_bound_of_consRadiusTildeZ`, `norm_sharedViolation_apply_le`).

8. **Section 8 (`main.tex:747, 750, 766`) — Unbound index `j` in DC-OPF nodal balance and `1 / X_{ij}` division on `B_{ij} = 0`**:
   - *Source text (`arXiv:2203.16686v1`, `main.tex:747, 750, 766`)*: Equation `(747)` writes the nodal balance `p_i^G - p_i^D = B_{ij}(θ_i - θ_j)` without summing over neighbor buses `j` (taking `j = i` forces `p_i^G = p_i^D` at every bus). Equations `(750)` and `(766)` write the thermal limit as `|(θ_i - θ_j) / X_{ij}| ≤ F_{ij}^{max}` while defining `X_{ij} = -B_{ij}` with `B_{ij} = 0` when no line connects buses `i` and `j`.
   - *Counterexample*: `Papers.arxiv_2203_16686.threeBusDCOPF_refutes_unbound_nodal_balance` ([`PowerFlow.lean`](Papers/arxiv_2203_16686/PowerFlow.lean)) witnesses nonzero line flow (`2/3`) on `threeBusDCOPF` and refutes the literal unsummed equation `(747)`.
   - *Formalized repair*: `IsDCOPFFeasible` and `DCOptimalPowerFlow.toDistributedProgram` formalize standard lossless DC-OPF with summed nodal balance `p_i^G - p_i^D = ∑_j B_{ij}(θ_i - θ_j)` and thermal limits `|B_{ij}(θ_i - θ_j)| ≤ F_{ij}^{max}`.

## Verification

Scoped verification commands:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2203_16686'
```
