# Strategic Communication via Cascade Multiple-Description Network (`arXiv:2210.00533v1`)

> **Notice on Refuted Claims:** All eight numbered compiled claims (`Lemma 1`, `Lemma 2`, and
> `Theorems 1–6`) in `main.tex` (`arXiv:2210.00533v1`) are false
> under the paper's standing and local hypotheses and cannot be rescued by routine repairs. This
> package formalizes all sound system-model definitions, well-posedness and standing-hypothesis
> non-vacuity results, the sound portions of Lemma 1 and the Section VII binary example, and
> provides zero-`sorry` formal disproofs under standard Lean axioms for every one of the eight
> numbered claims. See [`## Refuted Key Results`](#refuted-key-results) and
> [`## Formalization Notes`](#formalization-notes) below.

## Source & Attribution

- **Title**: *Strategic Communication via Cascade Multiple-Description Network*
- **Author(s)**: Rony Bou Rouphael, Maël Le Treust
- **Copyright**: Copyright © 2022 Rony Bou Rouphael, Maël Le Treust (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.00533 (`arXiv:2210.00533v1`); arXiv `cs.IT` / `math.IT` (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live strictly inside `namespace Papers.arxiv_2210_00533` and are built on
canonical `Mathlib` and `PaperLib` information-theoretic carriers (`PMF`,
`InformationTheory.DiscreteChannel`, `channelJointPMF`, `channelOutputPMF`, `channelMutualInfo`,
`PMF.uniformFintype`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2210_00533.lean` | Public umbrella re-exporting all submodules |
| `Papers/arxiv_2210_00533/Defs.lean` | Section II coding strategies (Definitions 1–3), joint block distributions, long-run costs, sequential Stackelberg best-response sets, Sections III–VI single-letter programs, Section IV-B converse joint distribution & Markov chain predicate, and Section VII binary-example distributions |
| `Papers/arxiv_2210_00533/WellPosedness.lean` | Long-run cost bounds, best-response non-emptiness (`decoderBestResponse_nonempty`, `cooperativeDecoderBR_nonempty`, `unconstrainedDecoderBR_nonempty`), sound half of Lemma 1 (`converseJointPMF_map_fst`, `converseJointPMF_markov_U_W1_W2`), exact multi-letter expectation identity (`longRunCost_eq_converseJointPMF_expectation`), and standing-hypothesis non-vacuity (`standing_hypotheses_nonvacuity`) |
| `Papers/arxiv_2210_00533/BinaryExample.lean` | Section VII binary example (`main.tex:1433-1735`): cost matrices $c_1, c_2, c_3$, exact Bayes' rule posteriors (eqs. (32)–(34)), relay splitting parameters and inversion (eqs. (35)–(36)), subgame expected costs (eqs. (37)–(39)), and Remark 3 (`remark3_uninformative_encoder`) |
| `Papers/arxiv_2210_00533/LemmasRefutation.lean` | Formal disproofs of Lemma 1 (`lemma:decomposition`) and Lemma 2 (`lemma:singlelettercost`, eqs. (12)–(14)) |
| `Papers/arxiv_2210_00533/CooperativeRefutation.lean` | Binary-erasure counterexample (`|U| = 2`, `|V| = 3`, `R₁ = R₂ = 1/2`) showing single-letter costs $\ge 5/9$ vs. blocklength cost $\le 1/2$ at $n = 2$ and $\le \lceil n/2 \rceil / n$ for all $n \ge 1$, refuting Theorems 1, 5, and 6 |
| `Papers/arxiv_2210_00533/PersuasionSingleLetterBound.lean` | Binary persuasion counterexample (`|U| = |V| = 2`, `R₁ = R₂ = log₂ |U| = 1`) proving single-letter cost $\ge 1/3$ for all finite auxiliary alphabets with $|W_2| \ge 2$ |
| `Papers/arxiv_2210_00533/PersuasionBlockCoding.lean` | Explicit paired block encoder (`blockEncoder`), relay/decoder witness strategies, and exact decoder incentive-compatibility and cost formulas for the binary persuasion counterexample |
| `Papers/arxiv_2210_00533/PersuasionBlockUpperBound.lean` | Blocklength upper bound $\Gamma_e^n(1, 1) \le 1/4 + (n \bmod 2)/(4n)$ for all $n \ge 1$ and $\Gamma_e^2(1, 1) \le 1/4$ |
| `Papers/arxiv_2210_00533/PersuasionTheoremsRefutation.lean` | Formal disproofs of Theorem 2 (`2cmdn`), Theorem 3 (`relrest`, both literal and repaired forms), and Theorem 4 |

## Refuted Key Results

Every formal disproof below is proved with zero `sorry`s solely under standard Lean axioms,
retaining all standing hypotheses of the paper (finite nonempty alphabets, full-support source
`∀ u, P_U u ≠ 0`, positive rates, and the exact local hypotheses of each claim). Standing-hypothesis
non-vacuity is established unconditionally by
`Papers.arxiv_2210_00533.standing_hypotheses_nonvacuity`.

- **Lemma 1** (`lemma:decomposition`, `main.tex:678-692`, `arXiv:2210.00533v1`) — formally disproved by `Papers.arxiv_2210_00533.not_lemma1_markov_W1_W2_V` (refuting $W_1 \multimap W_2 \multimap V$) and `Papers.arxiv_2210_00533.not_lemma1_factorization` (refuting the four-factor product decomposition $\mathcal{P}^{\sigma\mu\tau}_{UW_1W_2V} = \mathcal{P}_U \mathcal{P}^\sigma_{W_1|U} \mathcal{P}^\mu_{W_2|W_1} \mathcal{P}^\tau_{V|W_2}$). While the source marginal $\mathcal{P}_U$ and the first Markov chain $U \multimap W_1 \multimap W_2$ do hold (proved in `converseJointPMF_map_fst` and `converseJointPMF_markov_U_W1_W2`), setting $W_1 = (M_1, T)$ and $W_2 = M_2$ places the time index $T$ inside $W_1$ but not inside $W_2$. For $n = 2$ with constant encoder/relay messages and alternating decoder $\tau(m_2) = \delta_{(0,1)}$, knowing $T \in \{0,1\}$ inside $W_1$ determines $V_T$ whereas $W_2 = M_2$ does not, violating $W_1 \multimap W_2 \multimap V$ and the product factorization. Every dependent claim in the paper (Lemma 2 and Theorems 1–6) is directly refuted below rather than proved conditionally.

- **Lemma 2** (`lemma:singlelettercost`, eqs. (12)–(14), `main.tex:739-753`, `arXiv:2210.00533v1`) — formally disproved by `Papers.arxiv_2210_00533.not_lemma2_cost_factorization` (eq. (12) under the factored distribution), `Papers.arxiv_2210_00533.not_lemma2_decoder_br_set` (eq. (`eq:lemmaBRsets`), decoder best-response set equality), and `Papers.arxiv_2210_00533.not_lemma2_relay_br_set` (eq. (`eq:lemmaBRsets1`), relay best-response set equality). Although $c_i^n(\sigma,\mu,\tau) = \mathbb{E}_{\mathcal{P}^{\sigma\mu\tau}_{UW_1W_2V}}[c_i(U, V)]$ holds under the true converse joint distribution (proved in `longRunCost_eq_converseJointPMF_expectation`), it fails under the factored distribution because Lemma 1's factorization fails: at $n = 2$ with uniform binary source, Hamming cost, and identity block coding $(\sigma_{\mathrm{id}}, \mu_{\mathrm{id}}, \tau_{\mathrm{id}})$, the true long-run cost is $0$ whereas the factored expectation is $1/4$. For the same instance, eqs. (13)–(14) fail because single-letter best responses admit decoder channels disagreeing with the coordinate-averaged induced channel and relay channels depending on the time index $T$ inside $W_1 = (M_1, T)$ that no block relay strategy $\mu(m_2 \mid m_1)$ can induce. Every dependent theorem (Theorems 1–6) is directly refuted below.

- **Theorem 1** (`cmdn`, `main.tex:539-548`, `arXiv:2210.00533v1`) — formally disproved by `Papers.arxiv_2210_00533.not_theorem1_cooperative_inf` ($\inf_{n \ge 1} \Gamma_e^n(R_1, R_2) = \Gamma_e^c(R_1, R_2)$) and `Papers.arxiv_2210_00533.not_theorem1_cooperative_tendsto` ($\lim_{n \to \infty} \Gamma_e^n(R_1, R_2) = \Gamma_e^c(R_1, R_2)$). With uniform binary source $U \in \mathrm{Fin}\,2$, erasure reproduction alphabet $V \in \mathrm{Fin}\,3$, common erasure distortion $c_1 = c_2 = c_3$ ($c(u, u) = 0$, $c(u, 2) = 1$, $c(u, 1 - u) = 10$), and rates $R_1 = R_2 = 1/2$, sending the first $\lfloor n/2 \rfloor$ source symbols verbatim and erasing the rest gives $\Gamma_e^2(1/2, 1/2) \le 1/2$ and $\Gamma_e^n(1/2, 1/2) \le \lceil n/2 \rceil / n \le 11/20$ for $n \ge 10$. However, the paper restricts $|W_2| = |U| = 2$ in $\Gamma_e^c(R_1, R_2)$ (instead of allowing $|W_2| \ge |V| = 3$ for the erasure symbol), forcing $\Gamma_e^c(1/2, 1/2) \ge 5/9 > 11/20 > 1/2$.

- **Theorem 2** (`2cmdn`, `main.tex:576-581`, `arXiv:2210.00533v1`) — formally disproved by `Papers.arxiv_2210_00533.not_theorem2_unconstrained_inf` ($\inf_{n \ge 1} \Gamma_e^n(R, R) = \Gamma_e$), `Papers.arxiv_2210_00533.not_theorem2_unconstrained_tendsto` ($\lim_{n \to \infty} \Gamma_e^n(R, R) = \Gamma_e$), and `Papers.arxiv_2210_00533.not_theorem2_unconstrained_arbitrary_alphabets` (for every finite auxiliary alphabet pair $(W_1, W_2)$ with $|W_1| \ge 1$, $|W_2| \ge 2$). On a uniform binary source $U \in \mathrm{Fin}\,2$, binary action $V \in \mathrm{Fin}\,2$, rates $R_1 = R_2 = \log_2 |U| = 1$, encoder Hamming cost $c_1(u, v) = \mathbf{1}_{u \ne v}$, relay cost $c_2(u, v) = 1 - \mathbf{1}_{u = 1, v = 1}$, and decoder cost $c_3(0,0)=0, c_3(0,1)=3, c_3(1,0)=2, c_3(1,1)=0$, any single-letter cascade $U \multimap W_1 \multimap W_2 \multimap V$ yields $\Gamma_e \ge 1/3$ regardless of auxiliary alphabet sizes (`one_third_le_unconstrainedSingleLetterCostOn`). In contrast, pairing coordinates in blocks of length $2$ and pooling $(0,0)$ with $(1,1)$ via a ternary per-pair code ($3^{\lfloor n/2 \rfloor} \le 2^n$) links incentives across coordinates and achieves $\Gamma_e^2(1, 1) \le 1/4$ and $\Gamma_e^n(1, 1) \le 1/4 + (n \bmod 2)/(4n) \le 3/10 < 1/3$ for $n \ge 11$. Thus no finite single-letter cardinality bound can repair Theorem 2.

- **Theorem 3** (`relrest`, `main.tex:832-834`, `arXiv:2210.00533v1`) — formally disproved by `Papers.arxiv_2210_00533.not_theorem3_relayRestricted_literal` (both `sInf` and `Tendsto` forms for the literal printed formula using $\mathbb{Q}_2(\mathcal{Q}_{W_1|U})$) and `Papers.arxiv_2210_00533.not_theorem3_relayRestricted_repaired` (both `sInf` and `Tendsto` forms even when repairing the typo to $\mathbb{Q}_2^r(\mathcal{Q}_{W_1|U})$). For the binary persuasion counterexample at $R_1 = R_2 = 1 = \log_2 |U|$, the mutual information constraint $I(W_1; W_2) \le \log_2 |W_2| = 1 = R_2$ is vacuous, so both the literal and repaired single-letter costs coincide with $\Gamma_e \ge 1/3$, contradicting $\Gamma_e^2(1, 1) \le 1/4$ and $\limsup \Gamma_e^n(1, 1) \le 1/4$.

- **Theorem 4** (`main.tex:874-877`, `arXiv:2210.00533v1`) — formally disproved by `Papers.arxiv_2210_00533.not_theorem4_encoderRestricted` (both `sInf` and `Tendsto` forms). For the same binary persuasion counterexample at $R_1 = R_2 = 1 = \log_2 |U|$, the constraint $I(U; W_1) \le \log_2 |U| = 1 = R_1$ is vacuous, so $\tilde{\Gamma}_e(1) = \Gamma_e \ge 1/3$ while $\Gamma_e^2(1, 1) \le 1/4$ and $\Gamma_e^n(1, 1) \le 3/10$ for $n \ge 11$. (Note also the printed typo writing $R_2$ in place of $R_1$ in the equation at `main.tex:876`; at $R_1 = R_2 = 1$ both coincide and are refuted.)

- **Theorem 5** (`main.tex:901-905`, `arXiv:2210.00533v1`) — formally disproved by `Papers.arxiv_2210_00533.not_theorem5_encoderCoop_inf` and `Papers.arxiv_2210_00533.not_theorem5_encoderCoop_tendsto`. On the binary-erasure counterexample with $c_1 = c_2 = c_3$ and $R_1 = R_2 = 1/2$, we prove $\Gamma_e^s(1/2, 1/2) \ge 5/9$ (`five_ninths_le_encoderCoopSingleLetterCost`), while $\Gamma_e^2(1/2, 1/2) \le 1/2$ and $\Gamma_e^n(1/2, 1/2) \le 11/20 < 5/9$ for $n \ge 10$.

- **Theorem 6** (`main.tex:928-932`, `arXiv:2210.00533v1`) — formally disproved by `Papers.arxiv_2210_00533.not_theorem6_decoderCoop_inf` and `Papers.arxiv_2210_00533.not_theorem6_decoderCoop_tendsto`. On the same binary-erasure counterexample with $c_1 = c_2 = c_3$ and $R_1 = R_2 = 1/2$, we prove $\Gamma_e^d(1/2, 1/2) \ge 5/9$ (`five_ninths_le_decoderCoopSingleLetterCost`), contradicting $\Gamma_e^2(1/2, 1/2) \le 1/2$ and $\Gamma_e^n(1/2, 1/2) \le 11/20 < 5/9$ for $n \ge 10$.

## Formalization Notes

- **Scope of sound vs. refuted content**: Definitions 1–3 (`main.tex:384-463`), the single-letter
  optimization programs (`main.tex:505-575, 803-926`), the converse joint distribution
  $\mathcal{P}^{\sigma\mu\tau}_{UW_1W_2V}$ (`main.tex:671-677`), the marginal and first Markov
  chain properties in Lemma 1 (`Papers.arxiv_2210_00533.converseJointPMF_map_fst`,
  `Papers.arxiv_2210_00533.converseJointPMF_markov_U_W1_W2`), the true expectation representation
  (`Papers.arxiv_2210_00533.longRunCost_eq_converseJointPMF_expectation`), and the sound algebraic
  identities and repaired Remark 3 in the Section VII Binary Example (`main.tex:1433-1735`) are
  well-posed and formalized cleanly. All eight numbered compiled claims (Lemmas 1–2 and Theorems 1–6)
  are formally disproved rather than wrapped in conditional hypotheses.
- **Lemma 1 (`lemma:decomposition`, `main.tex:678-692`)**: The source marginal
  (`Papers.arxiv_2210_00533.converseJointPMF_map_fst`) and first Markov chain
  $U \multimap W_1 \multimap W_2$ (`Papers.arxiv_2210_00533.converseJointPMF_markov_U_W1_W2`)
  hold for `converseJointPMF`, whereas $W_1 \multimap W_2 \multimap V$ and the four-factor
  product decomposition are formally refuted by
  `Papers.arxiv_2210_00533.not_lemma1_markov_W1_W2_V` and
  `Papers.arxiv_2210_00533.not_lemma1_factorization` because $W_1 = (M_1, T)$ leaks the time
  index $T$ omitted from $W_2 = M_2$.
- **Lemma 2 (`lemma:singlelettercost`, eqs. (12)–(14), `main.tex:739-753`)**: While
  `Papers.arxiv_2210_00533.longRunCost_eq_converseJointPMF_expectation` holds under the
  unfactorized converse joint distribution, the factored expectation identity (eq. (12)) and the
  single-letter best-response set equalities (eqs. (13)–(14)) are formally refuted at $n = 2$ by
  `Papers.arxiv_2210_00533.not_lemma2_cost_factorization`,
  `Papers.arxiv_2210_00533.not_lemma2_decoder_br_set`, and
  `Papers.arxiv_2210_00533.not_lemma2_relay_br_set`.
- **Theorem 1 (`cmdn`, `main.tex:539-548`)**: Both the `sInf` and `Filter.Tendsto` claims under
  $c_1 = c_2 = c_3$ are formally refuted by
  `Papers.arxiv_2210_00533.not_theorem1_cooperative_inf` and
  `Papers.arxiv_2210_00533.not_theorem1_cooperative_tendsto` on the binary-erasure
  counterexample (`|U| = 2`, `|V| = 3`, $R_1 = R_2 = 1/2$), where restricting $|W_2| = |U| = 2$
  forces $\Gamma_e^c(1/2, 1/2) \ge 5/9$
  (`Papers.arxiv_2210_00533.five_ninths_le_cooperativeSingleLetterCost`) while block coding
  achieves $\Gamma_e^n(1/2, 1/2) \le (n - \lfloor n/2 \rfloor)/n$
  (`Papers.arxiv_2210_00533.encoderBlockCost_erasure_le`).
- **Theorem 2 (`2cmdn`, `main.tex:576-581`)**: Both the `sInf` and `Filter.Tendsto` claims—as well
  as every finite auxiliary alphabet pair $(W_1, W_2)$ with $|W_2| \ge 2$—are formally refuted by
  `Papers.arxiv_2210_00533.not_theorem2_unconstrained_inf`,
  `Papers.arxiv_2210_00533.not_theorem2_unconstrained_tendsto`, and
  `Papers.arxiv_2210_00533.not_theorem2_unconstrained_arbitrary_alphabets`, combining
  $\Gamma_e \ge 1/3$ (`Papers.arxiv_2210_00533.one_third_le_unconstrainedSingleLetterCost`,
  `Papers.arxiv_2210_00533.one_third_le_unconstrainedSingleLetterCostOn`) with paired block
  coding achieving $\Gamma_e^n(1, 1) \le 1/4 + (n \bmod 2)/(4n)$
  (`Papers.arxiv_2210_00533.encoderBlockCost_persuasion_le`).
- **Theorem 3 (`relrest`, `main.tex:832-834`)**: Both the literal printed formulation (using
  $\mathbb{Q}_2$) and the repaired formulation (using $\mathbb{Q}_2^r$ with $I(W_1; W_2) \le R_2$)
  are formally refuted in both `sInf` and `Filter.Tendsto` forms on the binary persuasion instance
  at $R_1 = R_2 = 1$ by `Papers.arxiv_2210_00533.not_theorem3_relayRestricted_literal` and
  `Papers.arxiv_2210_00533.not_theorem3_relayRestricted_repaired`.
- **Theorem 4 (`main.tex:874-877`)**: Noting the printed typo writing $R_2$ for $R_1$ in the
  equation at `main.tex:876`, both the `sInf` and `Filter.Tendsto` claims are formally refuted at
  $R_1 = R_2 = 1$ by `Papers.arxiv_2210_00533.not_theorem4_encoderRestricted`.
- **Theorem 5 (`main.tex:901-905`)**: Under encoder-relay cooperation $c_1 = c_2$, both the `sInf`
  and `Filter.Tendsto` claims are formally refuted on the binary-erasure counterexample by
  `Papers.arxiv_2210_00533.not_theorem5_encoderCoop_inf` and
  `Papers.arxiv_2210_00533.not_theorem5_encoderCoop_tendsto` using
  `Papers.arxiv_2210_00533.five_ninths_le_encoderCoopSingleLetterCost` and
  `Papers.arxiv_2210_00533.encoderBlockCost_erasure_le`.
- **Theorem 6 (`main.tex:928-932`)**: Under relay-decoder cooperation $c_2 = c_3$, both the `sInf`
  and `Filter.Tendsto` claims are formally refuted on the binary-erasure counterexample by
  `Papers.arxiv_2210_00533.not_theorem6_decoderCoop_inf` and
  `Papers.arxiv_2210_00533.not_theorem6_decoderCoop_tendsto` using
  `Papers.arxiv_2210_00533.five_ninths_le_decoderCoopSingleLetterCost` and
  `Papers.arxiv_2210_00533.encoderBlockCost_erasure_le`.
- **Standing-hypothesis non-vacuity**: `Papers.arxiv_2210_00533.standing_hypotheses_nonvacuity`
  (in `Papers/arxiv_2210_00533/WellPosedness.lean`) unconditionally constructs a concrete
  non-degenerate binary witness (`P_U` full-support uniform on `Fin 2`, positive rates
  `R₁ = R₂ = log₂ |U| = 1`, pairwise distinct cost matrices `c₁ ≠ c₂`, `c₂ ≠ c₃`, `c₁ ≠ c₃`,
  and an explicit encoder strategy `σ` with nonempty relay best-response set
  $\mathbb{A}_2(\sigma)$), confirming that all standing hypotheses of the paper and of every
  formal refutation are jointly satisfiable.
- **Section VII Remark 3 relay-cost arithmetic slip (`main.tex:1592-1594`)**: At prior $p_0 = 0.4$
  when $\alpha + \beta = 1$ ($U$ and $X^1$ independent), the decoder's expected cost under $c_3$ is
  $7$ for $v_0$ and $4$ for $v_1$, so the decoder selects its default action $v_1$, yielding encoder
  cost $10 \times 0.4 = 4$. Remark 3 at `main.tex:1594` states that the corresponding relay cost is
  $1$, which is the relay cost for $v_0$; under the cost matrix $c_2$ (`binaryExampleC2` in
  `Papers/arxiv_2210_00533/BinaryExample.lean`, where $c_2(u, v_0) = 1$ and $c_2(u, v_1) = 0$),
  the relay cost when $v_1$ is played is $(1 - 0.4) \cdot 0 + 0.4 \cdot 0 = 0$. Theorem
  `Papers.arxiv_2210_00533.remark3_uninformative_encoder` proves the $(U, X^1)$ independence
  factorization, the decoder and encoder evaluations ($7$, $4$, and $4$), and the corrected relay
  evaluation `0` under `binaryExampleC2`.
- **Figures**: Inline TikZ diagrams (`fig:Cascademulti`, `jostrachaIII`, `fig:encoderexpected123`)
  illustrate the cascade system model, binary-example channel parameters $(\alpha, \beta, \gamma,
  \delta, \varepsilon, \eta)$, and piecewise linear expected costs; `surf.jpg` (`fig:my_label`) is
  a numerical surface plot of the relay's optimal cost $C_2^\star(\alpha, \beta)$ at $p_0 = 0.4$
  with no additional theorem statement.
- **Uncompiled source text**: `main.tex` contains `\begin{comment}`
  blocks (e.g., lines 696–728 and 934–1431) and 199 lines after `\end{document}` at line 1811;
  only compiled text up to `\end{document}` is in scope.
