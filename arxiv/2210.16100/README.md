# An OSSS-type inequality for uniformly drawn subsets of fixed size

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Non-involutive matching condition in Section 2.1 (`main.tex`, lines 395–401, `arXiv:2210.16100v3`)**
   - **Note**: Section 2.1 defines a matching of disagreement points $\sigma$ for $(x, y) \in \Omega_{k,n}^2$ as a map from the disagreement set to itself satisfying: *"If $\sigma(e) = \sigma(f)$, then $\sigma(f) = \sigma(e)$. And, if $e$ is a disagreement point of type $(1,0)$, then $\sigma(e)$ is of type $(0,1)$."* Because symmetry of equality ($\sigma(e) = \sigma(f) \Rightarrow \sigma(f) = \sigma(e)$) is tautological, this phrasing omits the intended involution condition $\sigma(\sigma(e)) = e$ (and the symmetric condition that type-$(0,1)$ disagreements map to type-$(1,0)$ disagreements). While swapping any single pair of coordinates preserves Hamming weight (so $x^{(e,\sigma(e))} \in \Omega_{k,E}$ on line 399 holds for any swap), without involutivity $\sigma$ need not be injective, so the coupled trajectory ${\bf Z}^{(j)}$ defined in Eq. (7) (lines 437–445) can leave the Hamming-weight slice $\Omega_{k,E}$; thus both ${\bf Z}^{(j)} \in \Omega_{k,E}$ and Lemma 2.2 require the involution condition.
   - **Lean counterexample**: [`exists_literal_matching_exits_slice`](Papers/arxiv_2210_16100/MainInequality.lean) exhibits $x = (1, 0, 1, 0)$, $y = (0, 1, 0, 1) \in \Omega_{2,4}$ and $\sigma = (1, 2, 1, 0)$ satisfying the literal conditions while ${\bf Z}^{(2)} = (0, 1, 0, 0) \notin \Omega_{2,4}$.
   - **Formalized statement**: [`IsDisagreementMatching`](Papers/arxiv_2210_16100/Coupling.lean) requires $\sigma$ to be an involution (`Function.Involutive σ`) fixing all agreement sites ($x_f = y_f \Rightarrow \sigma(f) = f$) and mapping every disagreement site $e$ to a disagreement site $\sigma(e)$ with $x_{\sigma(e)} = y_e$ and $y_{\sigma(e)} = x_e$. Under this condition, [`coupledZ_mem_sliceSet`](Papers/arxiv_2210_16100/Coupling.lean) proves ${\bf Z}^{(j)} \in \Omega_{k,E}$ for all $j$.

2. **Prefactor $2 / (c_1 n)$ vs. $4 / (c_1 n)$ in the bound for $\mathrm{TERM}(2)$ (`main.tex`, Eq. (20), lines 647–666, `arXiv:2210.16100v3`)**
   - **Note**: For configurations $(x, y) \in \Omega_{k,n}^2$ with $d(x, y) = m \ge c_1 n$, there are $m / 2$ disagreement sites of type $(1, 0)$ and $m / 2$ disagreement sites of type $(0, 1)$. A uniform involution matching pairs each type-$(1, 0)$ site uniformly with one of the $m / 2$ type-$(0, 1)$ sites (and conversely), so for a given ordered pair $(e, f)$ with $e \neq f$, the conditional probability that $\sigma(e) = f$ is $1 / (m / 2) = 2 / m \le 2 / (c_1 n)$ when $(x_e, y_e) \neq (x_f, y_f)$ have opposite types, and $0$ otherwise (lines 649–652). In the second inequality of Eq. (20), for a fixed ordered pair $(e, f)$ with $e \neq f$, the event that $(e, f)$ is pivotal in ${\bf Y}$ covers both the case ${\bf Y} \notin A, {\bf Y}^{(e,f)} \in A$ and the equal-probability symmetric case ${\bf Y} \in A, {\bf Y}^{(e,f)} \notin A$ (by invariance of $P_{k,E}$ under swapping coordinates $e$ and $f$). When $A$ is increasing, ${\bf Y} \notin A, {\bf Y}^{(e,f)} \in A$ implies that either $e$ or $f$ is $0$-pivotal in ${\bf Y}$, giving $\mathbb{P}((e, f) \text{ is piv. in } {\bf Y}) = 2\,\mathbb{P}({\bf Y} \notin A, {\bf Y}^{(e,f)} \in A) \le 2(I(e) + I(f))$ rather than $I(e) + I(f)$. Combining this factor of $2$ with the matching bound $2 / (c_1 n)$ yields prefactor $4 / (c_1 n)$ in the inner sum of Eq. (20) and $4 / c_1$ in Eqs. (20)–(21) rather than $2 / (c_1 n)$ and $2 / c_1$. This affects only the numerical constant $C$ in Theorem 1.1(a)–(b).
   - **Lean verification and amended bound**: [`uniformMatching_pair_prob_eq`](Papers/arxiv_2210_16100/Coupling.lean) and [`uniformMatching_pair_prob_le`](Papers/arxiv_2210_16100/Coupling.lean) establish the exact conditional matching probability $2 / d(x, y) \le 2 / (c_1 |E|)$ per ordered pair, and [`term2_couplingProb_le`](Papers/arxiv_2210_16100/CouplingLemmas.lean) proves the amended inequality $\mathrm{TERM}(2) \le \frac{4}{c_1} \sum_{e \in E} I_{k,E}^A(e) \delta_e(A, T)$ with prefactor $4 / c_1$.

## Source & Attribution

- **Title**: *An OSSS-type inequality for uniformly drawn subsets of fixed size*
- **Author(s)**: Jacob van den Berg, Henk Don
- **Copyright**: Copyright © 2022 Jacob van den Berg, Henk Don (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.16100 (`arXiv:2210.16100v3`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean namespace**: `Papers.arxiv_2210_16100`
- **Axioms**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Scope

This formalization covers all mathematical definitions, observations, claims, lemmas, propositions,
theorems, and corollaries of Sections 1–3 of Jacob van den Berg and Henk Don, *"An OSSS-type
inequality for uniformly drawn subsets of fixed size"* (`arXiv:2210.16100v3`), including:

- **Section 1**: The $k$-out-of-$E$ uniform slice measure $P_{k,E}$, $0$-pivotal sites and
  influences $I_{k,E}^A(e)$, adaptive decision trees $T$, stopping time $\tau$, revealments
  $\delta_e(A, T)$ and $\bar{\delta}(A, T)$, and the OSSS-type inequalities **Theorem 1.1(a)**
  (Eq. (3)) and **Theorem 1.1(b)** (Eq. (4)).
- **Section 2**: Uniform involution matchings on $(1, 0)$ and $(0, 1)$ disagreement sites, the
  interpolating sequence ${\bf Z}^{(0)}, \dots, {\bf Z}^{(|E|)}$ (**Observation 2.1**),
  conditional distributional equivalence (**Claim 2.4**, **Lemma 2.3**) and independence from
  ${\bf X}_{{\bf e}_{[\tau]}}$ (**Lemma 2.2**), hypergeometric concentration of $d({\bf X}, {\bf Y})$,
  positive correlation on $\Omega_{2,4}$ (**Remark 2.5**), and the $[0,1]^m$ sequential encoding
  $F^{P_{k,m}}$ (**Lemma 2.6**, Eq. (24)) used in Section 2.3 to analyze the
  Duminil-Copin–Raoufi–Tassion construction.
- **Section 3**: Horizontal crossings $A_R$ of the $R \times R$ triangular-lattice box $V_R$ under
  $P_{R^2/2, V_R}$, self-duality $P_{R^2/2, V_R}(A_R) = 1/2$, interior four-arm characterization
  and boundary counterexample (**Remark 3.1**), discrete Margulis–Russo identity (**Observation 3.5**),
  half-slice Bernoulli comparison (**Observation 3.6**), RSW and one-arm decay bounds (Eqs. (28)–(29)),
  Schramm–Steif boundary-cut exploration decision trees $T_{R, y_0}$ and height-averaged
  revealment decay $O(R^{-\alpha})$ (Section 3.2, Eqs. (30)–(33)), polynomial lower bound
  $E_{R^2/2, V_R}[N_R^0] \ge C R^\alpha$ (**Theorem 3.2**, Eq. (25)), and discrete derivative lower
  bound (**Corollary 3.4**, Eq. (26)).

Subsection 3.3 consists of informal remarks comparing the proof with near-critical scaling,
Schramm–Steif's Fourier approach, and KKL, and contains no numbered theorem statements.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2210_16100.lean`](Papers/arxiv_2210_16100/) | All | Top-level re-export of all paper modules |
| [`Defs.lean`](Papers/arxiv_2210_16100/Defs.lean) | Sections 1, 3.1 | `kOutOfEMeasure`, `kOutOfEProb`, `IsZeroPivotal`, `zeroPivotalInfluence`, `DecisionTree`, `stoppingTime`, `revealment`, `avgRevealment`, `kOutOfEProb_succ_sub_eq` (Obs. 3.5), `kOutOfEProb_half_le_two_mul_bernoulli` (Obs. 3.6) |
| [`Coupling.lean`](Papers/arxiv_2210_16100/Coupling.lean) | Section 2.1 | `disagreeDist`, `IsDisagreementMatching`, `couplingMeasure`, `coupledZ`, `coupledZ_apply_of_le_stoppingTime` (Obs. 2.1), `coupledZ_mem_sliceSet` |
| [`SequentialEncoding.lean`](Papers/arxiv_2210_16100/SequentialEncoding.lean) | Section 2.3 | `unitCubeMeasure`, `seqEncode`, `map_seqEncode_kOutOfE_pair` (Lem. 2.6, Eq. (24)), `prob_seqEncode_pair_last_false_true` |
| [`BoxGeometry.lean`](Papers/arxiv_2210_16100/BoxGeometry.lean) | Sections 3.0–3.1, 3.3 | `boxSet`, `boxGraphIsoRhombus`, `horizCrossingEvent`, `kOutOfEProb_horizCrossingEvent`, `isZeroPivotal_horizCrossingEvent_iff_four_arms` (Rem. 3.1), `exists_boundary_zeroPivotal_no_neighbor_arms` (Rem. 3.1), `triangular_one_arm_decay` (Eq. (29)) |
| [`CouplingLemmas.lean`](Papers/arxiv_2210_16100/CouplingLemmas.lean) | Sections 2.1–2.2 | `couplingProb_coupledZ_eq_of_claim24` (Claim 2.4), `couplingProb_coupledZ_eq_of_lemma23` (Lem. 2.3), `couplingProb_coupledZ_card_indep_stopped` (Lem. 2.2), `two_mul_prob_mul_one_sub_le_combined` (Eqs. (8)–(21)) |
| [`MainInequality.lean`](Papers/arxiv_2210_16100/MainInequality.lean) | Sections 1, 2.2 | `couplingProb_disagreeDist_lt_le_chebyshev`, `theorem_1_1_a` (Thm. 1.1(a)), `theorem_1_1_a_explicit_twenty`, `theorem_1_1_b` (Thm. 1.1(b)), `exists_pos_corr_slice_event_disagreeDist` (Rem. 2.5), `exists_literal_matching_exits_slice` |
| [`BoxExploration.lean`](Papers/arxiv_2210_16100/BoxExploration.lean) | Section 3.2 | `upperCutWalk`, `lowerCutWalk`, `schrammSteif_crossing_iff`, `schrammSteifTree`, `determinesAt_schrammSteifTree`, `exploredFaces_of_isRevealed_schrammSteifTree` |
| [`BoxCrossing.lean`](Papers/arxiv_2210_16100/BoxCrossing.lean) | Section 3.2 | `arm_of_isRevealed_schrammSteifTree`, `revealment_schrammSteifTree_le` (Eqs. (30)–(31)), `boxCrossingExp`, `avg_revealment_schrammSteifTree_le` (Eqs. (32)–(33)) |
| [`BoxCrossingMain.lean`](Papers/arxiv_2210_16100/BoxCrossingMain.lean) | Section 3.0 | `integral_zeroPivotalCount_horizCrossing_ge`, `theorem_3_2` (Thm. 3.2, Eq. (25)), `discrete_deriv_horizCrossing_ge`, `corollary_3_4` (Cor. 3.4, Eq. (26)), `nonvacuity_horizCrossing_even_box` |
