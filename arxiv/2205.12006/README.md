# Neur2SP: Neural Two-Stage Stochastic Programming (`arXiv:2205.12006v2`)

Lean 4 formalization of the mathematical formulations, neural surrogate architectures, mixed-integer
linear programming embeddings, universal approximation and suboptimality bounds, and benchmark
two-stage recourse models from *Neur2SP: Neural Two-Stage Stochastic Programming* by Justin
Dumouchelle, Rahul Patel, Elias B. Khalil, and Merve Bodur (`arXiv:2205.12006v2`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing
*Neur2SP: Neural Two-Stage Stochastic Programming* by Justin Dumouchelle, Rahul Patel, Elias B.
Khalil, and Merve Bodur (`arXiv:2205.12006v2`, 12 October 2022).

---

### 1. Hidden-Layer Index Range in the Embedded `MIP-NN` Formulation (Section 4.2, Equation (3))

- **Compiled source location (`arXiv:2205.12006v2`)**: `sections/04_methodology.tex`, Section 4.2,
  variable declarations on lines 112–114 and Equations (3c)–(3h) (lines 130–140), read alongside
  Section 2.2 (`sections/02_prelim.tex`, line 73) and Section 4.2 line 120.
- **Note**:
  In Section 2.2 (`02_prelim.tex`, line 73), a multilayer ReLU network with $\ell$ hidden layers is
  written with hidden activations $h^1, \dots, h^\ell$ (`h^1 = \sigma(W^0 \alpha + b^0)`,
  `h^{m+1} = \sigma(W^m h^m + b^m)` for $m = 1, \dots, \ell - 1$) and scalar affine output
  $\beta = W^\ell h^\ell + b^\ell$. Consistent with that convention, the output epigraph constraint
  Equation (3d) (`04_methodology.tex` line 131) feeds the $\ell$-th hidden
  post-activation vector $\hat h^{\ell,\lambda}$ into the output inequality, and line 120 counts
  $\Lambda H$ binary variables and $2 \Lambda H$ hidden continuous variables across all $H$ hidden
  units of the network.

  However, in lines 112–114 and Equations (3e)–(3h) (`04_methodology.tex`, lines 133–140), the
  indicator implications ($z_j^{m,\lambda} = 1 \Rightarrow \hat h_j^{m,\lambda} = 0$ and
  $z_j^{m,\lambda} = 0 \Rightarrow \check h_j^{m,\lambda} = 0$), binary integrality
  ($z_j^{m,\lambda} \in \{0, 1\}$), and nonnegativity
  ($\hat h_j^{m,\lambda}, \check h_j^{m,\lambda} \ge 0$) are quantified over $m \in [\ell - 1]$
  instead of across all hidden layers $m \in [\ell]$ (while Equation (3c), line 130, similarly
  quantifies inter-hidden affine transitions over $m \in [\ell - 1]$ rather than
  $m \in \{2, \dots, \ell\}$, and Equation (3d), line 131, prints an unbound column/row subscript
  $j$ in $w_{ij}^\ell$ for the scalar output weight vector).

  When the final hidden layer $m = \ell$ is omitted from Equations (3e)–(3h), its variables
  $\hat h_j^{\ell,\lambda}$ and $\check h_j^{\ell,\lambda}$ are unconstrained in sign and
  complementarity. In particular, for single-hidden-layer ReLU networks ($\ell = 1$, as used in the
  computational experiments described in Appendix E, `08_Appendix.tex` line 326), $[\ell - 1]$ is
  empty, and even for multi-hidden-layer networks ($\ell \ge 2$) where earlier layers satisfy all
  indicator, binarity, and nonnegativity constraints, simultaneously translating
  $\hat h_j^{\ell,\lambda}$ and $\check h_j^{\ell,\lambda}$ along a negative-cost output coordinate
  preserves $\hat h_j^{\ell,\lambda} - \check h_j^{\ell,\lambda}$ while driving $\beta_\lambda$ and
  the `MIP-NN` objective to $-\infty$.
- **Counterexamples in Lean**:
  In `Papers/arxiv_2205_12006/MipNNFormulation.lean`,
  `Papers.arxiv_2205_12006.MipNNParams.IsLiteralPrintedMipNNFeasible` encodes the literal
  layer-index range omitting the final hidden layer from the indicator, binarity, and nonnegativity
  constraints, and two concrete counterexamples on the compact nonempty investment-problem box
  $\mathcal{X} = [0, 5]^2$ with unit weight $p_1 = 1$ and nonzero output weights certify
  unboundedness below:
  - `Papers.arxiv_2205_12006.literal_eq3_unbounded_below_one_hidden_layer` (one hidden ReLU layer of
    width $2$);
  - `Papers.arxiv_2205_12006.literal_eq3_unbounded_below_two_hidden_layers` (two hidden ReLU layers
    of width $2$, where the first hidden layer satisfies all indicator, binarity, and nonnegativity
    constraints).
- **Formalized statement**:
  `Papers.arxiv_2205_12006.MipNNParams.IsMipNNFeasible` (and its Big-$M$ counterpart
  `Papers.arxiv_2205_12006.MipNNParams.IsBigMMipNNFeasible`) in
  `Papers/arxiv_2205_12006/MipNNFormulation.lean` imposes the inter-hidden affine transitions over
  all consecutive hidden-layer pairs, uses a row-vector output weight `Fin (d (Fin.last ℓ)) → ℝ`,
  and enforces the indicator, binarity, and nonnegativity constraints across all hidden layers up to
  and including the final hidden layer entering the output inequality. Under this repaired
  formulation, `Papers.arxiv_2205_12006.isMinOn_mipNNObj_iff`,
  `Papers.arxiv_2205_12006.sInf_mipNNObj_eq_sInf_surrogateObj`, and
  `Papers.arxiv_2205_12006.exists_isMinOn_mipNNObj_of_isCompact` establish exact equivalence of
  global minimizers and infimal values with the first-stage neural surrogate objective and
  guaranteed attainment on compact first-stage domains.

## Source & Attribution

- **Title**: *Neur2SP: Neural Two-Stage Stochastic Programming*
- **Authors / Creators**: Justin Dumouchelle, Rahul Patel, Elias B. Khalil, and Merve Bodur
- **Source e-print**: [https://arxiv.org/abs/2205.12006](https://arxiv.org/abs/2205.12006) —
  formalized from `arXiv:2205.12006v2` (12 October 2022)
- **Copyright**: Copyright © 2022 Justin Dumouchelle, Rahul Patel, Elias B. Khalil, and Merve Bodur
  (retained under the Creative Commons license below)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of warranties**: Consistent with Section 5 of `CC BY 4.0` (Disclaimer of Warranties
  and Limitation of Liability), the licensed work and this adaptation are provided on an "as-is" and
  "as-available" basis, without warranties or representations of any kind.
- **Modifications / adaptation notice**: The Lean 4 modules under `Papers/arxiv_2205_12006/`,
  `Papers/arxiv-2205.12006.lean`, and `README.md` constitute an AI-generated
  mathematical formalization adapted from `arXiv:2205.12006v2`, including a repaired layer-index
  quantification for Equation (3) documented in `## Formalization Notes`.
- **Non-endorsement**: Nothing in this formalization implies endorsement by the original authors or
  by any licensor.

## Mathematical Scope

All declarations in `Papers.arxiv_2205_12006` are verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external megatheorems, or
unproved conjecture hypotheses.

- **Formalized mathematical content**:
  - **Section 2.1**: General two-stage stochastic programs with recourse
    $\min_{x \in \mathcal{X}} \{ c^\top x + \mathbb{E}_\xi[Q(x, \xi)] \}$ over arbitrary
    second-stage decision spaces (covering LP, MIP, and NLP recourse uniformly), discrete
    probability measures $\sum_{k=1}^K p_k \delta_{\xi_k}$, Bochner-integral reduction to the
    finite-scenario extensive form $\mathrm{EF}(K)$, equivalence of optimal values and global
    minimizers with the monolithic deterministic extensive form, scenario-wise recourse decoupling,
    and linear variable/constraint scaling in $K$.
  - **Section 2.2 & Section 3**: Scalar-output multilayer ReLU perceptrons, exact parameter and
    realization equivalence with `TauCeti.Neuromanifold.MLPSpec`, the Fischetti–Jo
    indicator-constraint and Big-$M$ mixed-integer encodings of ReLU units and multi-layer networks,
    LP-relaxation fractional separation, sharp pre-activation Big-$M$ feasibility bounds, and
    uniform universal approximation by single-hidden-layer ReLU networks on compact subsets of
    $\mathbb{R}^{d_0}$.
  - **Sections 4.1, 4.3 & 4.4**: The Single-Cut DeepSets architecture
    $\Phi^{\mathrm{SC}}(x, \Psi^2(\bigoplus_{k=1}^K \Psi^1(p_k, \xi_k)))$ (allowing arbitrary
    nonlinear encoders $\Psi^1, \Psi^2$ and transfer across arbitrary scenario counts $K$), the
    Multi-Cut scenario-wise architecture $\sum_{k=1}^K p_k \Phi^{\mathrm{MC}}(x, \xi_k)$,
    permutation invariance, first-stage continuity, $2\varepsilon$ surrogate minimizer
    suboptimality bounds, supervised regression targets, and the $\le K'$ active subproblem bound
    per single-cut training sample.
  - **Sections 4.2 & 4.4**: The unified neural-network-embedded mixed-integer program (`MIP-NN`,
    repaired across all hidden layers per `## Formalization Notes`), canonical lifting, equivalence of global
    minimizers and infimal values with the first-stage neural surrogate, epigraph tightness at
    positive weights, compact-domain attainment, Big-$M$ equivalence, exact auxiliary variable
    counts ($\Lambda H$ binary, $2\Lambda H$ hidden continuous, $\Lambda$ output), $K$-fold
    Multi-Cut vs. Single-Cut scaling, scenario-count independence of Single-Cut `MIP-NN` size, and
    end-to-end universal $\varepsilon$-optimal `Neur2SP` theorems.
  - **Section 5, Section 6 & Appendices B, D, E**: Formalizations of the four benchmark two-stage
    recourse classes (`CFLP` with binary single-source assignment and unmet-demand indicators,
    `INVP` on $[0, 5]^2$ in both binary `INVP_B_{E,H}` and integer `INVP_I_{E,H}` variants with
    identity and coupled $2 \times 2$ technology matrices, `SSLP` in both SIPLIB server-overflow
    and pure-binary unserved-client forms, and the bilinear MIQCQP $q$-proportion `Pooling Problem`
    expressing profit maximization in equivalent negated cost-minimization form) with compactness
    and relatively complete recourse proofs, together with the embedded linear regressor (`MIP-LR`)
    model, its exact width-$2$ ReLU realization, and a concrete two-stage recourse separation
    showing zero `MIP-NN` error versus a uniform $\ge 1/2$ affine error lower bound.
- **Empirical material outside formal proof scope**:
  Cluster hardware specifications, Gurobi 9.1.2 wall-clock runtimes, Scikit-learn/PyTorch training
  curves, random-search hyperparameter sweeps, and empirical benchmark tables in Sections 5–6 and
  Appendices C–E are experimental evaluations rather than mathematical theorems and are not modeled
  as formal statements.

## Paper-to-Lean Module Mapping

| Source section (`arXiv:2205.12006v2`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (p. 2) & Section 2.1, `EF(K)` & monolithic reformulation; Appendix A | `Papers/arxiv_2205_12006/TwoStageProgram.lean` | `Papers.arxiv_2205_12006.TwoStageRecourseModel`, `discreteScenarioMeasure`, `expectedObjective_discreteScenarioMeasure`, `sInf_efValueObj_eq_sInf_monolithicEFObj`, `isMinOn_efValueObj_of_isMinOn_monolithicEFObj`, `isMinOn_monolithicEFObj_of_isMinOn_efValueObj`, `efTotalVariables`, `efTotalConstraints` |
| Section 2.2, Equation (1) & Equations (2a)–(2e); Section 3 Big-$M$ bounds | `Papers/arxiv_2205_12006/ReluMipEncoding.lean` | `Papers.arxiv_2205_12006.reluScalarMLPSpec`, `ReluMLPParams`, `ReluMLPParams.realize_toMLPSpecParams_eq`, `IsReluIndicatorNeuron`, `exists_isReluIndicatorNeuron_iff`, `ReluMLPParams.IsIndicatorFeasible`, `IsFischettiJoBigMNeuron`, `exists_isFischettiJoBigMNeuron_iff_of_nonneg` |
| Sections 4.1, 4.3 & 4.4 (learning models, DeepSets invariance, data generation) | `Papers/arxiv_2205_12006/LearningModels.lean` | `Papers.arxiv_2205_12006.SingleCutModel`, `SingleCutModel.surrogateObj_comp_perm`, `efValueObj_sub_le_two_mul_of_isMinOn_singleCut`, `MultiCutModel`, `efValueObj_sub_le_two_mul_of_isMinOn_multiCut`, `activeScenarioSupport`, `card_activeScenarioSupport_le` |
| Sections 4.2 & 4.4, Equations (3a)–(3i) (`MIP-NN`, variable scaling, Equation (3) analysis) | `Papers/arxiv_2205_12006/MipNNFormulation.lean` | `Papers.arxiv_2205_12006.MipNNParams`, `MipNNSolution`, `MipNNParams.IsMipNNFeasible`, `isMinOn_mipNNObj_iff`, `sInf_mipNNObj_eq_sInf_surrogateObj`, `isMinOn_bigMMipNN_iff_of_bounds`, `card_mipNNBinaryVarIdx_multiCut_eq_mul_singleCut`, `literal_eq3_unbounded_below_one_hidden_layer`, `literal_eq3_unbounded_below_two_hidden_layers` |
| Section 2.2 UAT, Sections 4.1–4.2 pipeline, Sections 5–6 & Appendices B, D, E | `Papers/arxiv_2205_12006/SurrogatePipeline.lean` | `Papers.arxiv_2205_12006.exists_reluMLPParams_abs_sub_lt_of_isCompact`, `exists_twoStageRecourseModel_mipNN_exact_affine_gap`, `SingleCutModel.toMipNNParams`, `exists_singleCutModel_mipNN_eps_optimal`, `MultiCutModel.toMipNNParams`, `exists_multiCutModel_mipNN_eps_optimal`, `cflpRecourseModel`, `invpRecourseModel`, `invpIntRecourseModel`, `sslpRecourseModel`, `sslpBinaryRecourseModel`, `poolingRecourseModel`, `endToEnd_neur2sp_intended_domain_witness` |
| Umbrella export | `Papers/arxiv-2205.12006.lean` | Re-exports all five modules under `Papers.arxiv_2205_12006` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2205_12006'
lake exe module-system PaperLib Papers
```
