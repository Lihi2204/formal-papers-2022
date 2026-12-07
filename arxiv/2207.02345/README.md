# Random Variables with Measurability Constraints with Application to Opportunistic Scheduling

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2207.02345` (`arXiv:2207.02345v1`, submitted July 5, 2022) by
Michael J. Neely, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Random Variables with Measurability Constraints with Application to Opportunistic Scheduling*
- **Author(s)**: Michael J. Neely
- **Copyright**: Copyright © 2022 Michael J. Neely (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.02345 (`arXiv:2207.02345`, `arXiv:2207.02345v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, corollaries, examples, and counterexamples of
`arXiv:2207.02345v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no custom axioms, no imported megatheorems, and no unproved open-conjecture
hypotheses. Every declaration is scoped inside `namespace Papers.arxiv_2207_02345` and exported
by `Papers/arxiv-2207.02345.lean`.

### Key Formalized Results

1. **Shared `[0, 1]`-Generator Representation Under Arbitrary Unions of $\sigma$-Algebras (Sections I & III)**:
   - Characterization of $\sigma(\bigcup_{j \in J} \mathcal{H}_j)$ and $\sigma(\bigcup_{j \in J} \mathcal{H}_j)$-measurable `[0, 1]`-valued functions on an arbitrary index set $J$ via compositions $h((Y_j)_{j \in J})$ of product-measurable maps with $\mathcal{H}_j$-measurable `[0, 1]`-valued generators (Proposition 1: `iSup_eq_repPreimageMeasurableSpace`, `measurable_iSup_iff_mem_repFunctionClass`).
   - Simultaneous representation of any countable family $(X_k)_{k \in K}$ of Borel-space-valued maps satisfying $X_k$ being $\sigma(\bigcup_{j \in J_k} \mathcal{H}_j)$-measurable using a **single shared** collection $(Y_j)_{j \in J}$ of $\mathcal{H}_j$-measurable `[0, 1]`-valued maps and countable coordinate subsets $J_0 \subseteq J_k$ (Proposition 2: `forall_measurable_iSup_subtype_iff_exists_unitInterval_rep`), together with countable-coordinate `[0, 1]`-boiling on arbitrary product measurable spaces (Corollary 1: `exists_countable_coord_unitInterval_rep`).
2. **Causal Stochastic Control and Kallenberg Randomization (Sections I-A, IV, & IV-A)**:
   - Boiled `[0, 1]` state-encoding and state-history functional characterizations of causally measurable constrained policies (`isCausalMeasurable_and_mem_iff_exists_boiled_rep`, `isCausalMeasurable_and_mem_iff_exists_history_rep`), concrete instantiations of measurable choice and product-measurable constraint graphs on countable discrete state spaces and resource-reward graphs (`resourceRewardConstraint`), and the full policy characterization `X_k = v_k(S_1, …, S_k, R)` with everywhere feasible kernels `v_k(s_1, …, s_k, r) ∈ C(s_k)` (Lemma 4: `isCausalMeasurable_and_mem_iff_exists_policy`).
   - Kallenberg's conditional randomization theorem (Theorem 1: `exists_ae_eq_measurable_of_indep_uniform`), its upgrade from almost-sure equality to everywhere equality via null Cantor embeddings (Corollary 2: `exists_eq_measurable_of_indep_uniform`), and constrained sequential representations sharing the same uniform randomization variables (Corollary 3: `exists_seq_policy_eq_of_indep_uniform`).
3. **Opportunistic Scheduling Rate Regions and Sample-Path Convergence (Section IV-B)**:
   - The multidimensional network rate region `rateRegion C lam` in `EuclideanSpace ℝ (Fin m)` (Definition 1), invariance under arbitrary independent randomizations (`mem_rateRegion_iff_exists_indepFun_general`), nonemptiness, boundedness, convexity, compactness, and countable closed-half-space intersection representation (`exists_countable_halfSpaces_eq_closure_rateRegion`).
   - Converse bounds on expectations, conditional expectations given past decisions, and almost-sure Euclidean distance convergence of Cesàro sample averages to `closure (rateRegion C lam)` via the Hilbert-space martingale strong law of large numbers (Proposition 3: `opportunistic_scheduling_converse_bounds`), paired with causal achievability of every target vector in `closure (rateRegion C lam)` (`exists_causal_policy_tendsto_cesaro_integral_eq_of_mem_closure`, `exists_causal_policy_ae_tendsto_cesaro_eq_of_mem_closure`) and a concrete two-link (`m = 2`) benchmark (`exists_twoLink_opportunistic_scheduling_benchmark`).
4. **Descriptive-Set-Theoretic Counterexamples (Section V)**:
   - **Nonmeasurable policy outperforming all measurable policies (Section V-A)**: using a Bernstein subset of `[0, 1]` with inner Lebesgue measure `0` and outer Lebesgue measure `1`, every measurable policy on `([0, 1]^ℕ, ⨂ μ)` vanishes almost surely (hence has Cesàro limit `0` almost surely), whereas an explicit nonmeasurable policy achieves Cesàro $\liminf \ge 1$ on every sample path (`exists_nonmeasurable_policy_outperforming_measurable_policies`).
   - **Randomization without deterministic measurable choice (Section V-B)**: constructing a Borel subset $A \subseteq [0, 1]^2$ with $\pi_1(A) = [0, 1]$ and no Borel measurable selector (`exists_measurableSet_unitInterval_prod_fst_univ_no_measurable_selector`), deterministic measurable choice fails while product-graph measurability holds, yet i.i.d. state-decision pairs $(S_k, X_k)$ exist with $X_k \in C(S_k)$ everywhere and sure Kallenberg representations $X_k = h_k(S_k, W_k)$ satisfying $P'[h_k(S', W') \in C(S')] = 1$ on any probability space matching the law of $(S_k, W_k)$ (`exists_randomized_choice_without_measurable_choice`).

## Section-to-Module Mapping

| Source Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Section II (Preliminaries) | `Papers/arxiv-2207.02345/Preliminaries.lean` | Standard Borel space `[0, 1]`-subset equivalence, `IsUniformUnitInterval`, union and cylindrical $\sigma$-algebras, Lemmas 1–3, countable coordinate factorization, shared causal/constraint predicates |
| Sections I & III (Representation of Borel Measurable Functions) | `Papers/arxiv-2207.02345/Representation.lean` | Proposition 1 (parts a–c), binary $\sigma$-algebra join specializations, Proposition 2 (shared `[0, 1]`-generator theorem), Corollary 1 (product-space countable `[0, 1]`-boiling) |
| Sections I-A & IV (Stochastic Control) | `Papers/arxiv-2207.02345/StochasticControl.lean` | Boiled and state-history causal policy characterizations, countable discrete and resource-reward graph instantiations of Assumptions 1–2, Lemma 4 |
| Section IV-A (Another Representation) | `Papers/arxiv-2207.02345/Kallenberg.lean` | Theorem 1 (Kallenberg conditional randomization), Corollary 2 (everywhere randomization), Corollary 3 (unconstrained and constrained sequential representations) |
| Section IV-B (Opportunistic Scheduling — Rate Region) | `Papers/arxiv-2207.02345/RateRegion.lean` | Definition 1 (`rateRegion`), randomization-law invariance, convexity/compactness, countable closed-half-space intersection, uniform product-space extension |
| Section IV-B (Opportunistic Scheduling — Bounds & Achievability) | `Papers/arxiv-2207.02345/OpportunisticScheduling.lean` | Proposition 3 (parts a–c), causal Cesàro achievability in expectation and almost surely, two-link (`m = 2`) benchmark |
| Section V (Counter-examples) | `Papers/arxiv-2207.02345/Counterexamples.lean` | Section V-A Bernstein nonmeasurable scheduling separation; Section V-B Borel set without measurable selector and randomized choice |
| Umbrella | `Papers/arxiv-2207.02345.lean` | Public re-export of all paper modules |

## Formalization Conventions

- Time-indexed sequences `(S_k)` and `(X_k)` use `0`-indexed `ℕ` (`S 0, …, S k` at step `k : ℕ`, with past-decision $\sigma$-algebra `pastDecisionSigma X 0 = ⊥` and `pastDecisionSigma X (k + 1) = σ(X 0, …, X k)`), matching the $1$-indexed convention $k \in \{1, 2, \ldots\}$ of the source paper via the shift $k \mapsto k + 1$.
- Typographical domain notations in Proposition 2 ($h_k : [0, 1]^{J_0} \to V_k$), Corollary 1 ($h : [0, 1]^{J_0} \to V$), and Section IV ($h_k : [0, 1]^{k+1} \times [0, 1] \to \Omega_X$) follow the displayed equations and proofs of the source paper.
