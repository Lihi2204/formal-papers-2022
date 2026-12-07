# Streaming Complexity of CSPs with Randomly Ordered Constraints (`arXiv:2207.07158`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Streaming complexity of CSPs with randomly ordered constraints"* by
Raghuvansh R. Saxena, Noah Singer, Madhu Sudan, and Santhoshini Velusamy (`arXiv:2207.07158v1`,
Proceedings of the 2023 Annual ACM–SIAM Symposium on Discrete Algorithms, pp. 4083–4115,
DOI `10.1137/1.9781611977554.ch156`).

Every compiled definition, lemma, proposition, corollary, claim, remark, algorithm, and theorem in
`arXiv:2207.07158` is formalized under `namespace Papers.arxiv_2207_07158`, exported through
`Papers/arxiv_2207_07158.lean`, and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry` and zero megatheorem axioms — including
complete from-scratch proofs of the cited Feige–Jozeph oblivious `Max-DICUT` `0.4831`-approximation
theorem (Lemma 3.4), the Chou–Golovnev–Sudan–Velusamy `q`-ary hypercontractive low-level Fourier
weight inequality (Lemma 2.14) and minimax `ρ_min` characterization (Lemma 2.7), the
Kapralov–Krachun adaptive Bernoulli concentration inequalities (Lemmas 2.11–2.12), Waterman's
Algorithm R reservoir sampling (Section 2.5), and `GF(2^r)` `k`-wise independent hash families
(Section 2.6). Four minor precision points in compiled statements (three accompanied by compiling
counterexamples and sharp repaired theorems, plus the distinctness hypothesis `u ≠ v` in
Proposition 6.1) are documented in `## Formalization Notes`.

## Source & Attribution

- **Title**: *Streaming complexity of CSPs with randomly ordered constraints*
- **Author(s)**: Raghuvansh R. Saxena, Noah Singer, Madhu Sudan, Santhoshini Velusamy
- **Copyright**: Copyright © 2022 Raghuvansh R. Saxena, Noah Singer, Madhu Sudan, Santhoshini Velusamy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.07158 (`arXiv:2207.07158v1`); DOI: https://doi.org/10.1137/1.9781611977554.ch156; Proceedings of the 2023 Annual ACM–SIAM Symposium on Discrete Algorithms (SODA 2023), pp. 4083–4115
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream & Shared Library Foundations

- **`Cslib` & `CslibFrontier`**:
  - `Cslib.Probability.PMF`: uniform distributions `uniformOfFintype` and `uniformOfFinset` on
    finite types and nonempty `Finset`s.
  - `Cslib.Probability.StatisticalDistance`: total variation metric `dist` on `PMF`, triangle and
    data-processing inequalities (`Cslib.Probability.PMF.dist_eq`, `dist_bind_le`).
  - `CslibFrontier.Computability.Streaming.Basic` & `CslibFrontier.Computability.Streaming.MultiPass`:
    single-pass (`Cslib.Streaming.Algorithm`, `SpaceLE`) and multi-pass
    (`Cslib.Streaming.MultiPass`, `MultiPass.Randomized`, `SpaceLE`) streaming machine models.
  - `CslibFrontier.Probability.KWiseIndependent` & `CslibFrontier.Probability.KWiseIndependent.Polynomial`:
    `k`-wise independent hash families (`Cslib.Probability.IsKWiseIndependentHash`) and finite-field
    Carter–Wegman polynomial hashing (`Cslib.Probability.polynomialHash`,
    `isKWiseIndependentHash_polynomialHash`).
- **`PaperLib` (textbook-general reusable modules verified under standard Lean axioms)**:
  - `PaperLib.Analysis.Fourier.QaryHypercontractivity`: `q`-ary discrete Fourier transform on
    `(Fin n → ZMod q) → ℂ`, Parseval's identity, `q`-ary Bonami–Beckner `(4/3, 2)`
    hypercontractivity, low-level Fourier weight concentration, and TV-to-Fourier reduction.
  - `PaperLib.Combinatorics.Digraph.ObliviousDicut`: vertex-bias oblivious `Max-DICUT` algorithms,
    LP duality reduction to loopless `3`-vertex digraphs, explicit Feige–Jozeph step-function rule
    with `α_FJ > 0.483`, and additive density-matrix snapshot perturbation.
  - `PaperLib.Probability.ProbabilityMassFunction.ReservoirSampling`: Waterman's Algorithm R
    reservoir sampling, uniform `k`-subset law, exact `k / m` inclusion marginals, and equivalence
    with uniform permutation `k`-prefixes.
  - `PaperLib.Probability.Independence.BinaryGaloisHash`: balanced-fiber postcomposition,
    product-seed projection, tuple/subset-event probability factorizations, and explicit binary
    Galois-field `GF(2^r)` truncation families `Fin n → Fin (2 ^ ℓ)` on top of
    `Cslib.Probability.IsKWiseIndependentHash`.

## Module & Theorem Map

| Paper item | Source location | Module | Lean declaration |
| :--- | :--- | :--- | :--- |
| Theorem 1.1 (`0.483` random-order `Max-DICUT`) | `main.tex:108` | `DicutAlgorithms` | `Papers.arxiv_2207_07158.intro_random_order_dicut` |
| Theorem 1.2 (`0.483` two-pass `Max-DICUT`) | `main.tex:123` | `DicutTwoPass` | `Papers.arxiv_2207_07158.intro_two_pass_dicut` |
| Theorem 1.3 (`0.483` bounded-degree `Max-DICUT`) | `main.tex:132` | `DicutBoundedDeg` | `Papers.arxiv_2207_07158.intro_bounded_degree_dicut` |
| Theorem 1.4 (`Ω(√n)` random-order `Max-CSP(ℱ)`) | `main.tex:148` | `MainLowerBound` | `Papers.arxiv_2207_07158.main_random_order_csp_lower_bound`, `Papers.arxiv_2207_07158.main_random_order_csp_value_lower_bound` |
| Lemma 2.1 (random-order resampling invariance) | `files/01-prelims.tex:45` | `StreamingModel` | `Papers.arxiv_2207_07158.randomOrder_bind_apply`, `Papers.arxiv_2207_07158.randomOrder_bind_eq` |
| Corollary 2.2 (random-order ↔ worst-case) | `files/01-prelims.tex:63` | `StreamingModel` | `Papers.arxiv_2207_07158.distinguishesRandOrder_iff_worst` |
| Fact 2.3 (promise solver → det. distinguisher) | `files/01-prelims.tex:69` | `StreamingModel` | `Papers.arxiv_2207_07158.exists_det_distinguisher_of_computesInRandomOrder` |
| Lemma 2.7 (minimax formula for `ρ_min(ℱ)`) | `files/01-prelims.tex:102` | `Models` | `Papers.arxiv_2207_07158.rhoMin_eq_minimax` |
| Definition 2.8 (approximation resistance) | `files/01-prelims.tex:111` | `Models` | `Papers.arxiv_2207_07158.IsApproxResistant` |
| Yao averaging & Lemmas 2.9–2.10 (TV bounds) | `files/01-prelims.tex:123–157` | `Analytics` | `Papers.arxiv_2207_07158.RandOneWayProto.exists_det_of_solves`, `Papers.arxiv_2207_07158.tv_reverse_triangle`, `Papers.arxiv_2207_07158.tv_data_processing` |
| Lemmas 2.11–2.12 (adaptive Bernoulli tails) | `files/01-prelims.tex:161–174` | `Analytics` | `Papers.arxiv_2207_07158.adaptive_bernoulli_upper_tail`, `Papers.arxiv_2207_07158.adaptive_bernoulli_lower_tail` |
| Proposition 2.13, Lemma 2.14, Lemma 2.15 (Fourier) | `files/01-prelims.tex:182–198` | `Analytics` | `Papers.arxiv_2207_07158.parseval_identity`, `Papers.arxiv_2207_07158.not_exists_uniform_low_fourier_bound`, `Papers.arxiv_2207_07158.exists_low_fourier_bound`, `Papers.arxiv_2207_07158.tv_sq_le_fourier_weights` |
| Sections 2.5–2.6 (reservoir sampling, `k`-wise hash) | `files/01-prelims.tex:208–227` | `Analytics` | `Papers.arxiv_2207_07158.reservoir_sampling_summary`, `Papers.arxiv_2207_07158.exists_power_of_two_kwise_hash` |
| Theorem 3.1, Lemma 3.4, Cor. 3.5, Alg. 1–2, Lemma 3.6 | `files/02-dicut-alg.tex:5–129` | `DicutAlgorithms` | `Papers.arxiv_2207_07158.random_order_dicut_theorem`, `Papers.arxiv_2207_07158.feige_jozeph_lemma`, `Papers.arxiv_2207_07158.dicutSnapshotOutput_approx`, `Papers.arxiv_2207_07158.randOrderEstimate_correctness` |
| Theorem 3.2, Alg. 4, Lemma 3.7 | `files/02-dicut-alg.tex:10, 170–226` | `DicutTwoPass` | `Papers.arxiv_2207_07158.two_pass_dicut_theorem`, `Papers.arxiv_2207_07158.boundedDegEstimate_correctness` |
| Alg. 3, Theorem 3.3, `Max-DICUT` witness | `files/02-dicut-alg.tex:14, 149–167` | `DicutBoundedDeg` | `Papers.arxiv_2207_07158.bounded_degree_dicut_theorem`, `Papers.arxiv_2207_07158.dicut_algorithms_nonvacuity` |
| Definitions 4.1–4.2, Claims 4.6–4.8 | `files/03-gurmd.tex:13–171` | `GurmdReduction` | `Papers.arxiv_2207_07158.gurmdJointHybridPMF`, `Papers.arxiv_2207_07158.CanSolveGURMDNontrivially`, `Papers.arxiv_2207_07158.cspVal_eq_one_of_mem_yesCSP`, `Papers.arxiv_2207_07158.noCSP_single_constraint_prob_le`, `Papers.arxiv_2207_07158.noCSP_val_gt_prob_le` |
| Alg. 5, Lemma 4.11, Theorem 4.4, `Max-CSP` witnesses | `files/03-gurmd.tex:57, 203–263` | `MainLowerBound` | `Papers.arxiv_2207_07158.gurmdReductionProto`, `Papers.arxiv_2207_07158.gurmd_protocol_concat_eq_hybrid`, `Papers.arxiv_2207_07158.approxResistant_of_not_canSolveGURMD`, `Papers.arxiv_2207_07158.maxCut_approxResistant_nonvacuity`, `Papers.arxiv_2207_07158.max3Coloring_approxResistant_nonvacuity` |
| Lemma 5.2 & Theorem 4.3 | `files/04-lb-proof.tex:21–100` | `GurmdLowerBound` | `Papers.arxiv_2207_07158.fourier_analytic_reduction`, `Papers.arxiv_2207_07158.not_canSolveGURMD_sqrt` |
| Prop. 6.1, Lemma 5.4, Prop. 6.2 | `files/05-hypergraphs.tex:8–63` | `HypergraphCycles` | `Papers.arxiv_2207_07158.edge_contains_pair_prob`, `Papers.arxiv_2207_07158.not_cycleFree_prob_le`, `Papers.arxiv_2207_07158.cycleFree_svalid_solutions_prop` |
| Lemmas 6.3 & 6.4 | `files/05-hypergraphs.tex:67–116` | `HypergraphSingleComp` | `Papers.arxiv_2207_07158.comp_rType_ge_prob_le`, `Papers.arxiv_2207_07158.single_comp_rType_prob_le` |
| Lemma 6.5 (counterexample & valid repair) | `files/05-hypergraphs.tex:120–144` | `HypergraphPartitions` | `Papers.arxiv_2207_07158.not_tPart_rTotalType_unvalidated`, `Papers.arxiv_2207_07158.valid_tPart_rTotalType_prob_le` |
| Lemma 6.6, Lemma 5.3, Section 5 Remark | `files/05-hypergraphs.tex:146–198` | `HypergraphAnalysis` | `Papers.arxiv_2207_07158.valid_rTotalType_prob_le`, `Papers.arxiv_2207_07158.combParam_le`, `Papers.arxiv_2207_07158.combParam_le_arbitrary_const` |

## Formalization Notes

1. **Lemma 2.14 (`files/01-prelims.tex:188–190`, `arXiv:2207.07158v1`)**:
   As written, the quantifier order places `∃ ζ > 0` before `∀ q ≥ 2` (with the normalized
   transform `f̂(u) = q^{-n} ∑_x f(x) ω^{-u · x}` used in Proposition 2.13, Lemma 2.15, and
   `files/04-lb-proof.tex:28`). Taking `f = 1_{0}` on `ℤ_q^1` with `n = c = ℓ = 1` gives
   `(q^2 / 1^2) W^1[f] = q - 1`, which grows unboundedly with `q` (formalized in
   `Papers.arxiv_2207_07158.not_exists_uniform_low_fourier_bound`). Allowing `ζ` to depend on `q`
   (as in Chou, Golovnev, Sudan, and Velusamy, STOC 2022, Lemma 2.11) restores the bound with
   explicit constant `ζ = 4 q^2` (`Papers.arxiv_2207_07158.exists_low_fourier_bound`), leaving
   Theorem 4.3 and Theorem 1.4 completely unaffected because `q` is fixed throughout their proofs.
2. **Lemma 6.5 (`files/05-hypergraphs.tex:120–124`, `arXiv:2207.07158v1`)**:
   The statement omits the standing hypothesis that the canonical partition `(U_1, ..., U_t)` of
   `U` is *valid* (`|U_i| ≥ 2` for every `i`). Without validity, singleton parts may have `r_i = 0`,
   allowing `t > r` so the composition bound `binom(r + t, t) ≤ 4^r` no longer holds: for `k = 2`,
   `n = 2000`, `α = 1 / 2000` (`m = 1`), `r = 1`, `|U| = 1000`, and the singleton canonical
   partition (`t = 1000`), the left-hand probability is at least `1000 / 1999 > 1 / 2` while the
   right-hand side is `√(16 e / 250) < 1 / 2`
   (`Papers.arxiv_2207_07158.not_tPart_rTotalType_unvalidated`). Adding `IsValidPartition parts`
   ensures `r_i ≥ 1` for every part (`t ≤ r`), establishing Lemma 6.5 with the exact stated
   constant (`Papers.arxiv_2207_07158.valid_tPart_rTotalType_prob_le`); Lemma 6.6 invokes
   Lemma 6.5 solely on valid canonical partitions, so all downstream bounds hold unchanged.
3. **Theorem 1.4 (`main.tex:148–150`, `arXiv:2207.07158v1`)**:
   The constant-one predicate family `ℱ = {fun _ ↦ true}` on `ℤ_2^2` supports one-wise independence
   with `ρ_min(ℱ) = 1`, so every instance has optimal value `1` and admits an exact `0`-bit constant
   streaming algorithm (`Papers.arxiv_2207_07158.trivial_allTrue_zero_space_counterexample`).
   Definition 2.8 quantifies over `ε ∈ (0, 1 - ρ_min(ℱ))`, under which both Theorem 4.4
   (`Papers.arxiv_2207_07158.approxResistant_of_not_canSolveGURMD`) and Theorem 1.4
   (`Papers.arxiv_2207_07158.main_random_order_csp_lower_bound`) hold directly, and adding the
   standard non-triviality condition `rhoMin ℱ < 1` yields the multiplicative
   `(rhoMin ℱ + ε)`-value approximation `Ω(√n)` space lower bound in full
   (`Papers.arxiv_2207_07158.main_random_order_csp_value_lower_bound`).
4. **Proposition 6.1 (`files/05-hypergraphs.tex:8–10`, `arXiv:2207.07158v1`)**:
   The statement computes the probability that a uniformly random `k`-hyperedge contains two
   vertices `u, v ∈ [n]` as `k (k - 1) / (n (n - 1))`, omitting the distinctness hypothesis
   `u ≠ v` (when `u = v`, the probability is `k / n`, which strictly exceeds
   `k (k - 1) / (n (n - 1))` whenever `k < n`). The formalized theorem
   `Papers.arxiv_2207_07158.edge_contains_pair_prob` makes the hypothesis `huv : u ≠ v` explicit;
   all downstream uses in the paper apply Proposition 6.1 to distinct vertices.
