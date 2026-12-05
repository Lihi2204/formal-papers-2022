# Emergent Semantic Communications via Neuro-Symbolic Causal Reasoning and Signaling Games (`arXiv:2210.12040v1`)

Lean 4 formalization of Christo Kurisummoottil Thomas and Walid Saad, *"Neuro-Symbolic Causal
Reasoning Meets Signaling Game for Emergent Semantic Communications"* (`arXiv:2210.12040v1`).
Several literal claims in `arXiv:2210.12040v1` (Appendix B candidate hom formulas, Proposition 1,
Proposition 2, Theorem 1 Part 2, Theorem 2 Eqs. (15)–(16), Theorem 3 Eq. (17), and Section IV.F
weight-space convexity) do not hold under the paper's standing hypotheses and are formally refuted
in Lean 4 under standard Lean axioms, with dependent Algorithm-1 local-NE convergence claims
omitted; see [`Formalization Notes`](#formalization-notes) and
[`Refuted Key Results`](#refuted-key-results).

## Source & Attribution

- **Title**: *Neuro-Symbolic Causal Reasoning Meets Signaling Game for Emergent Semantic Communications*
- **Author(s)**: Christo Kurisummoottil Thomas, Walid Saad
- **Copyright**: Copyright © 2022 Christo Kurisummoottil Thomas, Walid Saad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12040 (`arXiv:2210.12040v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All Lean declarations in `Papers/arxiv_2210_12040/` are proved strictly **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
Standing hypotheses are simultaneously witnessed on a non-degenerate finite model in
`Papers.arxiv_2210_12040.standing_hypotheses_inhabited`.

Several key claims in `main.tex` (`arXiv:2210.12040v1`) do not hold
in their literal published form on well-posed finite models satisfying all standing hypotheses.
Rather than introducing conditional assumptions over false statements, this formalization proves
all sound definitions, positive results, and repaired coding/Fano bounds, and provides explicit
standard-Lean-axioms counterexample theorems refuting each literal claim (summarized in
[`Refuted Key Results`](#refuted-key-results) and detailed below). Empirical PyTorch simulations
and training curves (Section V.B–C, Figs. 5b–c and 6–8) are simulation evaluations rather than
formal mathematical claims and are outside the mathematical scope.

### 1. Appendix B: Enriched Hom Formulas for `[0, 1]`-Enriched Copresheaves (Appendix B, `main.tex:1096–1107`)

- **Source statement**: In Appendix B, `eq_morph_enrfunc` (`main.tex:1096–1100`) writes the
  enriched hom between representable functors as $1$ when $\mathbf{x} \le \mathbf{y}$ and
  $f(\mathbf{x})/f(\mathbf{y})$ when $\mathbf{x} > \mathbf{y}$; subsequently (`main.tex:1103–1107`)
  the hom-object between two representable copresheaves $h^{\mathbf{x}}$ and $h^{\mathbf{y}}$ in
  $\widehat{\mathcal{L}}$ is written as $\widehat{\mathcal{L}}(h^{\mathbf{x}}, h^{\mathbf{y}}) =
  \sum_{\mathbf{d} \in H^{\mathbf{y}}} h^{\mathbf{x}}(\mathbf{d})$ together with
  $\widehat{\mathcal{L}}(h^{\mathbf{x}}, h^{\mathbf{x}}) = 1$ and multiplicative composition
  $\widehat{\mathcal{L}}(h^{\mathbf{x}}, h^{\mathbf{z}}) =
  \widehat{\mathcal{L}}(h^{\mathbf{x}}, h^{\mathbf{y}})\widehat{\mathcal{L}}(h^{\mathbf{y}}, h^{\mathbf{z}})$.
- **Mathematical discrepancy**:
  1. For `eq_morph_enrfunc`, whenever $\mathbf{x} > \mathbf{y}$ and $0 < f(\mathbf{y}) < f(\mathbf{x})$
     (e.g. a valid representable copresheaf $f = h^0$ on a 3-element chain `Fin 3` with
     $0 < f(1) < f(2)$), the ratio $f(\mathbf{x})/f(\mathbf{y})$ strictly exceeds $1$ and lies
     outside $[0, 1]$ (`appendixB_eq_morph_enrfunc_exceeds_one`,
     `appendixB_eq_morph_enrfunc_not_enriched`).
  2. For the sum-hom formula on a 3-element chain (`Fin 3`) with valid conditional distributions
     $h(x)$ supported on $\{y \mid x \le y\}$, submultiplicative along chains $x \le y \le z$, and
     normalized so $\sum_{d \in H^x} h^x(d) = 1$, $\sum_{d \in H^y} h^x(d)$ fails both
     $[0, 1]$-enriched transitivity ($1 \cdot \frac{8}{10} = \frac{8}{10} > \frac{1}{10}$) and the
     multiplicative equality (`appendixB_sum_hom_not_enriched`). Moreover, whenever $h^x(x) = 1$
     and $H^x$ contains another element $y \ne x$ with $h^x(y) > 0$, the diagonal sum strictly
     exceeds $1$ (`appendixB_sum_hom_exceeds_one`).
- **Sound resolution**: For Lemma 1 (`lemma_semanticcat`, `main.tex:486`), `semanticCategory` uses
  the standard `[0, 1]`-enriched opposite-copresheaf category `opCopresheafCat unitIntervalSMC mL`,
  whose hom-objects always lie in `[0, 1]` (`lemma1_opCopresheafCat_hom`,
  `lemma1_opCopresheafCat_hom_mem_Icc`) and satisfy co-Yoneda fullness and faithfulness
  (`lemma1_semanticCat_isFullyFaithful`, `lemma1_coYoneda_hom_eq`,
  `lemma1_semanticCat_hom_representable`, `lemma1_syntaxToSemantic_injective`).

### 2. Proposition 1 (`Solution_NashEq`, Eqs. (10)–(11), `main.tex:599–623`, Appendix C `main.tex:1109–1182`)

- **Speaker update Eq. (10) (`eq_speakTransmit_sol`, `main.tex:604`, `1125–1128`)**: In the
  speaker update `prop1SpeakerUpdate`, the prior-iteration factor $\pi(u_{t-1})$ and the
  state-dependent exponent scaling $1 / (S_s(z_t \mid [z_{t-1}], c)\,\pi(z_t \mid c))$ produce
  policies that fail speaker local optimality directly (and hence fail
  `SignalingGame.IsLocalSignalingNE`). On a strictly Slater-feasible 2-state, 2-signal, 1-context
  game (`prop1SpeakerGame`) with uniform strictly positive $\pi_{\mathrm{prev}} \equiv 1/2$,
  strictly positive $\pi_l \equiv 1/2$, $S_s \equiv 1$, and $\pi(z \mid c) = (1/4, 3/4)$, for every
  $\lambda_s \ge 0$ and normalization vector $\alpha$:
  - if $\lambda_s = 0$, the update yields a uniform policy whose expected cost-surprisal
    $\log 2 + 1/2$ exceeds `costBound = log 2 + 1/4`;
  - if $\lambda_s > 0$, the update fails to equalize across states $z$, so strictly convexly mixing
    toward the induced signal marginal $m = G.\mathrm{signalMarg}\,\pi_s\,0$ preserves expected
    cost-surprisal while strictly increasing `speakerUtility` in every open neighborhood of $\pi_s$.
  Formalized in `prop1_speaker_eq10_not_localNE` and `prop1_speaker_eq10_normalized_not_localNE`.
- **Listener update Eq. (11) (`eq_listInf`, `main.tex:611`, `1153–1181`)**: `listenerUtility` is
  *convex* (not concave) in $\pi_l$ (`listenerUtility_convexOn_nonneg`,
  `listenerUtility_convex_in_listener`), so maximizing its linearized first-order Taylor lower bound
  (`listenerTaylorSurrogate`) need not yield a local maximum of `listenerUtility`. On a valid
  2-state, 2-signal, 1-context game (`posSimGame`) with strictly positive similarity
  ($Z_{z_1 z_2} = 1$ if $z_1 = z_2$ and $1/2$ otherwise), strictly positive informative speaker
  policy ($\pi_s(u \mid z) = 3/4$ if $z = u$ and $1/4$ otherwise), strictly positive $S_s$ and
  $\pi(z \mid c)$, and uniform $\pi_l^{\mathrm{unif}} \equiv 1/2$, every Eq. (11) denominator is
  strictly positive and $\pi_l^{\mathrm{unif}}$ is an exact normalized fixed point of Eq. (11)
  (`prop1ListenerUpdate` with $\alpha \equiv 0$) achieving `listenerUtility = 0`, whereas mixing
  toward the Dirac decoder (which achieves `listenerUtility = (7/8) log 2 > 0`) strictly increases
  `listenerUtility` in every open neighborhood (`prop1_listener_eq11_uniform_suboptimal`).

### 3. Proposition 2 (`Solution_NashEq_Convergence`, `main.tex:631–634`, Algorithm 1 `main.tex:648–669`)

- When Algorithm 1 (Section III.D, initialized with uniform policies at $t = 0$,
  `main.tex:656`) is run on `posSimGame` (with $S_s \equiv 1$ and $\pi(z \mid c) \equiv 1/2$),
  $\pi_s^{\mathrm{unif}}$ globally maximizes `speakerUtility`, `listenerTaylorSurrogate` vanishes
  identically on valid listener policies (so $\pi_l^{\mathrm{unif}}$ maximizes the Taylor surrogate
  and is an exact normalized fixed point of Eq. (11) with strictly positive denominators), yet
  `¬ G.IsLocalSignalingNE 0 πsUnif πlUnif` (in the sense of Definition 5, Section III.C)
  because $\pi_l^{\mathrm{unif}}$ is in fact a global minimizer of `listenerUtility`
  (`prop2_unif_listener_is_global_min`, `prop2_alg1_not_converge_localNE`).
- Downstream claims asserting local-NE convergence of Algorithm 1 are omitted without conditional
  wrappers; positive results of Theorem 1 (Parts 1, 3, and 4) are proved directly on the Eq. (7)
  game objectives and Voronoi partitions.

### 4. Theorem 1, Part 2 (`analysis_NashEq`, `main.tex:687`, Appendix D `main.tex:1203`)

- Whenever $\lvert\mathcal{U}\rvert \ne \lvert\mathcal{W}\rvert$ (in particular in the ESC regime
  $\lvert\mathcal{U}\rvert < \lvert\mathcal{W}\rvert$), no bijection $\mathcal{W} \simeq \mathcal{U}$
  exists. Even when $\lvert\mathcal{W}\rvert = \lvert\mathcal{U}\rvert = 2$ on `posSimGame` with
  uniform state conditional and uniform listener policy, every separating bijection incurs
  `speakerUtility = -log 2 < 0` with the same expected cost-surprisal $\log 2$ as the uniform
  policy, so the uniform policy strictly outperforms every bijection in both `speakerUtility` and
  the Lagrangian $U_s - \lambda_s \mathbb{E}[V]$ for every $\lambda_s > 1$
  (`theorem1_part2_bijection_false`). Parts 1, 3, and 4 hold independently and are formalized in
  `theorem1_part1_uniform_optimal`, `theorem1_part3_pooling_zero_info`, and
  `theorem1_part4_voronoi_minimizes_semanticDistance`.

### 5. Theorem 2 (`theorem_se_representation`, Eqs. (15)–(16), `main.tex:719–731`, Appendix E `main.tex:1214–1248`)

- Literal Eq. (15) (`eq_RepLength_Theorem`, `main.tex:723`) writes
  $$\sum_{c \in \mathcal{C}} \pi(c)\,H(\mathbf{z}_i \mid c) \le \sum_{\boldsymbol{\mu}_i \in \mathcal{U}} \pi(\boldsymbol{\mu}_i)\,l_i \le -\sum_c \pi(c) \sum_{\mathbf{z}_i} \pi(\mathbf{z}_i \mid c)\,\lceil \log \pi(\mathbf{z}_i \mid c)\rceil,$$
  and Eq. (16) (`eq_classicalbound`, `main.tex:729`) writes
  $$\max_c \sum_{\mathbf{z}_i} \pi(\mathbf{z}_i \mid c)\Big[\sum_{\mathbf{s}_i \in \mathbf{z}_i} \lceil \log \pi(\mathbf{s}_i \mid c)\rceil\Big].$$
- Both literal upper bounds omit the minus sign inside the ceiling, producing nonpositive ceiling
  values on probabilities in $(0, 1)$: on $(3/4, 1/4)$, the literal Eq. (15) RHS evaluates to $1/2$
  in base 2 ($1/4$ in nats) below the optimal prefix-free expected length $1$
  (`theorem2_eq15_upper_bound_false`); on $(1/2, 1/2)$, the literal Eq. (16) RHS evaluates to $0$
  in nats ($-1$ in base 2) below $1$ (`theorem2_eq16_upper_bound_false`). Under non-injective
  partial pooling, merging two states of a uniform 3-state source into 2 symbols yields expected
  length $1 < \log_2 3$ (`theorem2_eq15_lower_bound_false_partial_pooling`).
- Repaired context-aware coding bounds with restored minus signs inside the Shannon ceilings are
  proved in `theorem2_repaired_context_lower_bound`, `theorem2_repaired_context_upper_bound`,
  `theorem2_repaired_context_bounds`, `theorem2_context_entropy_le_marginal`,
  `theorem2_pmf_reduction_entropy_le`, `theorem2_signal_marginal_lower_bound`, and
  `theorem2_repaired_esc_le_classical_upper_bound`.

### 6. Theorem 3 (`theorem_se_error`, Eq. (17), `main.tex:736–746`, Appendix F `main.tex:1250–1266`)

- Literal Eq. (17) (`main.tex:742–743`) writes
  $$P_e \ge \frac{H(\widehat{\mathbf{z}}_c \mid \mathbf{z}_c) - 1}{\log \lvert \mathcal{W} \rvert}, \qquad S_e \ge \frac{H(\mathbf{z} \mid \widehat{\mathbf{z}}) - H(\mathbf{e} \mid \widehat{\mathbf{z}})}{\log \lvert \mathcal{W} \rvert},$$
  and claims the semantic lower bound is always at most the classical lower bound.
- Omitting the binary-entropy constant ($\log 2$ in nats / $1$ bit in base 2) and keeping
  $H(\mathbf{z} \mid \widehat{\mathbf{z}})$ rather than $H(\mathcal{H}^{\mathbf{z}} \mid
  \widehat{\mathbf{z}})$ falsifies the semantic lower bound: on `Fin 3` with prior $(1/2, 1/4, 1/4)$,
  copresheaf chain $H(0) = \{0, 1, 2\}$, $H(1) = \{1, 2\}$, $H(2) = \{2\}$, and $\widehat{Z} \equiv 0$,
  $E = H(Z) \setminus (H(Z) \cap H(\widehat{Z})) \equiv \emptyset$ gives $H(E \mid \widehat{Z}) = 0$
  while $S_e = 1/2 < (3 \log 2) / (2 \log 3)$ (`theorem3_eq17_semantic_bound_false`). When the
  classical channel is noiseless ($\widehat{Z}_c = Z_c$), the classical lower bound is strictly
  negative while the semantic RHS is strictly positive, refuting the comparison inequality
  (`theorem3_eq17_comparison_false`).
- Repaired classical and semantic Fano bounds are proved in `theorem3_classical_fano`,
  `theorem3_classical_fano_base2`, `theorem3_repaired_semantic_fano`, and
  `theorem3_markov_data_processing`.

### 7. Section IV.F: Weight-Space Convexity of Objective (19) (`main.tex:868`)

- Section IV.F (`main.tex:868`) states: *"Our objective function in (19) is convex. This can be
  easily proven since KLD is convex and the convergence properties of GFlowNet are already proved
  in [11]."* While `gflowNetLoss` is convex in the *flow map* $F$ (`gflowNetLoss_convex_in_flow`),
  it is non-convex in neural weights $\theta$ under bilinear two-layer parameterization
  $F_{(w_1, w_2)} = w_1 w_2$—even on the strictly positive convex weight orthant $(0, \infty)^2$—and
  the full listener objective $C_t + L_\psi$ is likewise non-convex in weights
  (`gflowNetLoss_not_convex_in_weights`, `gflowNetLoss_not_convex_on_pos_weights`,
  `listenerObjective_not_convex_in_weights`).

## Refuted Key Results

- **Appendix B candidate hom formulas (Appendix B, `main.tex:1096–1107`, `arXiv:2210.12040v1`)**: Refuted by `Papers.arxiv_2210_12040.appendixB_eq_morph_enrfunc_exceeds_one`, `Papers.arxiv_2210_12040.appendixB_eq_morph_enrfunc_not_enriched`, `Papers.arxiv_2210_12040.appendixB_sum_hom_not_enriched`, and `Papers.arxiv_2210_12040.appendixB_sum_hom_exceeds_one`. Lemma 1 (`lemma_semanticcat`) is proved using the standard `[0, 1]`-enriched opposite-copresheaf category in `lemma1_semanticCat_isFullyFaithful` and `lemma1_opCopresheafCat_hom`.
- **Proposition 1 (`Solution_NashEq`, Eqs. (10)–(11), `main.tex:599–623`, `arXiv:2210.12040v1`)**: Refuted by `Papers.arxiv_2210_12040.prop1_speaker_eq10_not_localNE`, `Papers.arxiv_2210_12040.prop1_speaker_eq10_normalized_not_localNE`, and `Papers.arxiv_2210_12040.prop1_listener_eq11_uniform_suboptimal`. Downstream claims omitted (depend on refuted Proposition 1): `Proposition 2` (`Solution_NashEq_Convergence`, `main.tex:631–634`) and the Algorithm-1 convergence framing in the preamble of `Theorem 1` (`analysis_NashEq`, `main.tex:684`); Parts 1, 3, and 4 of Theorem 1 are proved directly on the Eq. (7) game objectives and Voronoi partitions.
- **Proposition 2 (`Solution_NashEq_Convergence`, `main.tex:631–634`, `arXiv:2210.12040v1`)**: Refuted by `Papers.arxiv_2210_12040.prop2_alg1_not_converge_localNE` (and `Papers.arxiv_2210_12040.prop2_unif_listener_is_global_min`). Downstream claims omitted (depend on refuted Proposition 2): local Nash equilibrium convergence of Algorithm 1 (`alg_ta_CSG`, `main.tex:648–669`) and the Algorithm-1 convergence preamble of `Theorem 1` (`analysis_NashEq`, `main.tex:684`).
- **Theorem 1, Part 2 (`analysis_NashEq`, item 2, `main.tex:687`, `arXiv:2210.12040v1`)**: Refuted by `Papers.arxiv_2210_12040.theorem1_part2_bijection_false`. Theorem 1 Parts 1, 3, and 4 hold independently and are formalized.
- **Theorem 2 (`theorem_se_representation`, literal Eqs. (15)–(16), `main.tex:719–731`, `arXiv:2210.12040v1`)**: Refuted by `Papers.arxiv_2210_12040.theorem2_eq15_upper_bound_false`, `Papers.arxiv_2210_12040.theorem2_eq16_upper_bound_false`, and `Papers.arxiv_2210_12040.theorem2_eq15_lower_bound_false_partial_pooling`. Repaired context-aware source coding bounds are proved in `theorem2_repaired_context_lower_bound`, `theorem2_repaired_context_upper_bound`, `theorem2_repaired_context_bounds`, `theorem2_context_entropy_le_marginal`, `theorem2_pmf_reduction_entropy_le`, `theorem2_signal_marginal_lower_bound`, and `theorem2_repaired_esc_le_classical_upper_bound`.
- **Theorem 3 (`theorem_se_error`, literal Eq. (17), `main.tex:736–746`, `arXiv:2210.12040v1`)**: Refuted by `Papers.arxiv_2210_12040.theorem3_eq17_semantic_bound_false` and `Papers.arxiv_2210_12040.theorem3_eq17_comparison_false`. Repaired classical and semantic Fano bounds are proved in `theorem3_classical_fano`, `theorem3_classical_fano_base2`, `theorem3_repaired_semantic_fano`, and `theorem3_markov_data_processing`.
- **Section IV.F weight-space convexity of objective (19) (`main.tex:868`, `arXiv:2210.12040v1`)**: Refuted by `Papers.arxiv_2210_12040.gflowNetLoss_not_convex_in_weights`, `Papers.arxiv_2210_12040.gflowNetLoss_not_convex_on_pos_weights`, and `Papers.arxiv_2210_12040.listenerObjective_not_convex_in_weights`. Flow-space convexity of `gflowNetLoss` is proved in `gflowNetLoss_convex_in_flow`.

## Module Map

| Module | Source sections & labels | Main declarations (`Papers.arxiv_2210_12040.*`) |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2210_12040/Defs.lean) | Sec. II.A–B, Sec. III.B–E, Sec. IV.C–F | `unitIntervalSMC`, `SignalingGame`, `IsLocalSignalingNE`, `CausalSCM`, `FunctionalCausalSCM`, `lnnPairCombine` (using `Real.sigmoid`), `semanticDistortion`, `semanticMessageSpace`, `causalInfluence`, `semanticEffectiveness`, `gflowNetLoss`, `standing_hypotheses_inhabited` |
| [SemanticCategory.lean](Papers/arxiv_2210_12040/SemanticCategory.lean) | Sec. III.B (`lemma_semanticcat`, `theorem_semInf`, `label_corollary_simMetric`), App. B | `deductiveLogic`, `chainLikeRule`, `syntaxPreorderCat`, `semanticCategory`, `syntaxToSemanticFunctor`, `lemma1_semanticCat_isFullyFaithful`, `appendixB_eq_morph_enrfunc_not_enriched`, `appendixB_sum_hom_not_enriched`, `semanticInfo_eq_discreteKLDiv`, `expectedSpeakerSemanticInfo_nonneg`, `semanticSimilarity_le_one` |
| [SignalingGame.lean](Papers/arxiv_2210_12040/SignalingGame.lean) | Sec. III.D–E (`Solution_NashEq`, `Solution_NashEq_Convergence`, `analysis_NashEq`), App. C–D | `prop1SpeakerUpdate`, `prop1ListenerUpdate`, `prop1_speaker_eq10_not_localNE`, `listenerUtility_convex_in_listener`, `prop1_listener_eq11_uniform_suboptimal`, `prop2_alg1_not_converge_localNE`, `theorem1_part1_uniform_optimal`, `theorem1_part2_bijection_false`, `theorem1_part3_pooling_zero_info`, `theorem1_part4_voronoi_minimizes_semanticDistance` |
| [CodingBounds.lean](Papers/arxiv_2210_12040/CodingBounds.lean) | Sec. IV.A (`theorem_se_representation`, `theorem_se_error`), App. E–F | `theorem2_repaired_context_bounds`, `theorem2_context_entropy_le_marginal`, `theorem2_eq15_upper_bound_false`, `theorem2_eq16_upper_bound_false`, `theorem2_eq15_lower_bound_false_partial_pooling`, `theorem3_classical_fano`, `theorem3_repaired_semantic_fano`, `theorem3_eq17_semantic_bound_false`, `theorem3_eq17_comparison_false` |
| [CausalNeSy.lean](Papers/arxiv_2210_12040/CausalNeSy.lean) | Sec. II.A, Sec. IV.C–F, Sec. V.A (`Shape_color_style.eps`, `LogicalFormulas.eps`, `LogicalReasoning.eps`) | `causalSCM_joint_globalMarkov`, `causalSCM_intervene_marginal_eq_of_isAncestral`, `functionalCausalSCM_toCausalSCM_globalMarkov`, `lnnTreeEval4_mem_Ioo`, `semanticDistortion_eq_zero_of_mem_semanticMessageSpace`, `isProbDist_channelInducedActionDist`, `gflowNetLoss_convex_in_flow`, `gflowNetLoss_not_convex_on_pos_weights`, `listenerObjective_not_convex_in_weights`, `card_shapesState`, `card_shapesTwoObjBranching` |
| [../arxiv_2210_12040.lean](Papers/arxiv_2210_12040/) | Top-level paper export | Imports all five submodules |
