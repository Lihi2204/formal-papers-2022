# Reduce&chop: Shallow circuits for deeper problems (`arXiv:2212.11862`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
the mathematical definitions, algorithms, lemmas, and theoretical analysis in Adrián
Pérez-Salinas, Radoica Draškić, Jordi Tura, and Vedran Dunjko, *"Reduce&chop: Shallow circuits
for deeper problems"* (`arXiv:2212.11862`).

## Source & Attribution

- **Title**: *Reduce&chop: Shallow circuits for deeper problems*
- **Author(s)**: Adrián Pérez-Salinas, Radoica Draškić, Jordi Tura, Vedran Dunjko
- **Copyright**: Copyright © 2022 Adrián Pérez-Salinas, Radoica Draškić, Jordi Tura, Vedran Dunjko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.11862 (`arXiv:2212.11862v3`); DOI: https://doi.org/10.1103/PhysRevA.108.062423
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, lemmas, algorithms, and theoretical claims
from Sections 2–5, Section 7.3, and Appendices A–D of `main.tex`
under standard Lean axioms, built directly on the canonical upstream carriers
`Cslib.Quantum.Qubits`, `Cslib.Quantum.ket`, `Cslib.Quantum.measure`,
`Cslib.Quantum.measureProb`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.PlacedGate`,
`Cslib.Quantum.Gate`, `Cslib.Quantum.unitaryEquiv`, `Cslib.Probability.PMF.pi`, and the
finite-PMF Hoeffding bounds `Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul` and
`Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le`.

Section 6 (`sec.numerics`) reports empirical numerical simulations conducted with `qibo` and
`CMA-ES`, and the evolutionary-strategy optimization protocol in Section 5 (`sec.cb_reduction`)
is explicitly heuristic (`main.tex:422`); accordingly, those empirical/heuristic portions carry
no formal theorem claims beyond the analytical properties of the variational loss function
(`eq.loss_function`, `main.tex:394`).

Every statement discrepancy identified in the compiled LaTeX source (`arXiv:2212.11862`) is
accompanied by a compiling counterexample theorem under standard Lean axioms and a sharp
repaired theorem (detailed under [Formalization Notes](#formalization-notes) below).

## Module Structure

- `Papers/arxiv_2212_11862.lean`: umbrella re-export module (`Papers.arxiv_2212_11862`).
- `Papers/arxiv_2212_11862/Defs.lean`: pure-state fidelity `fidelity`, computational-basis
  support `cbSupport`, truncation/normalization (`truncateState`, `normalizeVec`,
  `normalizeTruncate`), and `ε`-approximate `CB`-rank `cbRank` (Definition 2.1, `def:CBd`).
- `Papers/arxiv_2212_11862/FeynmanChop.lean`: single-chop and multi-chop Feynman sum-over-paths
  decompositions with and without unitary reducers, plus quantitative truncation error bounds
  (Section 2 Eq. (1), (3)–(4) and Appendix A `eq:prob_def`).
- `Papers/arxiv_2212_11862/ApproxCBRank.lean`: counterexamples and repaired Lemma 3.1
  (`approx_cb_rank_state`, Appendix B), sorted-amplitude characterization of `cbRank`, concrete
  Hadamard and GHZ state examples (`main.tex:180`), and geometric properties of `cbRankSet` and
  `approxCBRankSet` (`main.tex:182`).
- `Papers/arxiv_2212_11862/CBRankEstimation.lean`: Algorithm 1 (`alg:measurement`), counterexample
  and repaired fixed-`K` / joint Lemma 3.2 (`le.CB^{(M)}easure`, Appendix C), and exact soundness
  of Algorithm 1 via Hoeffding's inequality without a union bound.
- `Papers/arxiv_2212_11862/ErrorEstimation.lean`: Appendix D orthogonal-decomposition identities,
  universal normalization-fidelity bound, exact Hadamard-test PMF model, counterexamples to
  literal Lemma 3.3 (`le.error`) and the Appendix D variance factor, and repaired
  expected-fidelity, Hoeffding high-probability, and combined Algorithm 1 + Hadamard-test bounds.
- `Papers/arxiv_2212_11862/ReducerTheory.lean`: parallel circuit depth `circuitDepth`, circuit
  inversion `circuitInv`, circuit distance `circuitDist` / `circuitDistSet`, Section 4.2
  observations and Footnote 3 bounds with explicit depth-1 `H^{⊗ n}|GHZ_n⟩` separation, Section
  4.3 state-set equivalences and counterexample to literal Eq. (12), Section 5 variational loss
  `variationalLoss`, Section 7.3 constrained VQA bound, and unconditional non-vacuity witnesses.

## Source-to-Lean Correspondence

| Source item (`main.tex`, `arXiv:2212.11862`) | Lean declaration(s) (`Papers.arxiv_2212_11862`) | Status |
| :--- | :--- | :--- |
| Eq. (1) `eq:feynman` (`main.tex:107-109`) | `feynman_single_chop_prob`, `feynman_circuit_chop_prob` | Faithful |
| Def. 2.1 `def:CBd` (`main.tex:114-120`) | `cbRank`, `cbRank_le_iff`, `cbRank_zero_eq_support_card` | Faithful |
| Eq. (3)–(4) `eq:feynman_reduce`, `eq:feynman_reduce2` (`main.tex:138-142`) | `feynman_single_chop_reducer_prob`, `feynman_truncated_amp_error`, `feynman_truncated_prob_error` | Faithful |
| Lemma 3.1 `approx_cb_rank_state` (`main.tex:172-176`, App. B `main.tex:652-668`) | `approx_cb_rank_literal_formula_false`, `approx_cb_rank_eps_condition_false`, `isGreatest_overlap_cbRankAtMost`, `cbRank_le_iff_topK_sum_ge` | Repaired (see Notes) |
| Section 3 examples (`main.tex:180`) | `cbRank_zero_hadamardAllState`, `cbRank_hadamardAllState`, `cbRank_zero_ghzState`, `hadamardLayer_eval_zeroKet` | Faithful |
| Section 3 geometry (`main.tex:182`) | `cbRankSet_one_eq`, `cbRankSet_eq_iUnion_coordSubspaces`, `isPathConnected_cbRankSet`, `not_mem_interior_cbRankSet_sphere`, `sphere_ball_subset_approxCBRankSet` | Faithful |
| Algorithm 1 `alg:measurement` (`main.tex:199-233`) | `estimateCBRank`, `estimateCBRank_spec`, `orderedObserved_pairwise_ge`, `outsideCount_add_sum_sampleCount` | Faithful |
| Lemma 3.2 `le.CB^{(M)}easure` (`main.tex:236-243`, App. C `main.tex:670-710`) | `cbRank_measure_literal_false`, `prob_outsideCount_le_of_lt_cbRank`, `prob_twoSample_lt_cbRank_and_outsideCount_le`, `alg1_soundness_tail`, `alg1_soundness_cbRank` | Repaired (see Notes) |
| Lemma 3.3 `le.error` (`main.tex:270-276`, App. D `main.tex:714-766`) | `hadamard_single_amp_mse_exceeds_appendixD`, `error_estimation_literal_prob_false`, `orthogonal_decomp_dist_and_fidelity`, `one_sub_sq_dist_le_fidelity_normalizeVec`, `expect_fidelity_hadamard_ge`, `prob_fidelity_hadamard_lt_le`, `prob_alg1_and_hadamard_fidelity_lt_le` | Repaired (see Notes) |
| Section 4.2 Observations (1)–(4) & circuit distance (`main.tex:299-325`) | `circuitDepth`, `circuitDist`, `circuitDistSet`, `circuitDist_triangle`, `circuitDist_symm`, `observation_one_inverse_reducer`, `observation_two_zero_inversion`, `circuitDist_cbRankSet_le_zeroKet`, `circuitDist_apply_lower_and_upper`, `cbRank_zero_hadamardLayer_ghz` | Faithful |
| Section 4.3 state sets & Eq. (12) (`main.tex:336-370`) | `stateSet_inter_literal_ne`, `mem_inter_epsClose_reducible_iff`, `inter_nonempty_iff_exists_reducible`, `reachableEpsSet_mono`, `reachableEpsSet_inter_cbRankSet_nonempty_iff` | Repaired (see Notes) |
| Section 5 Eq. (14) `eq.loss_function` (`main.tex:394-396`) | `variationalLoss`, `variationalLoss_ge_rank`, `variationalLoss_strictMono_prob`, `tendsto_variationalLoss_atTop` | Faithful |
| Section 7.3 constrained VQA (`main.tex:594-597`) | `constrained_vqa_sInf_ge` | Faithful |
| Appendix A `eq:prob_def` (`main.tex:624-640`) | `feynman_multi_chop_amp`, `feynman_multi_chop_prob`, `chopProduct_reducedSubcircuit`, `feynman_multi_chop_reducer_prob` | Faithful |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2212.11862`), four
statement discrepancies in the compiled source text were identified. In each case, a public
counterexample theorem (proved under standard Lean axioms) documents the discrepancy and is
paired with the sharp repaired result matching the paper's intended mathematics.

1. **Lemma 3.1 (`approx_cb_rank_state`, `main.tex:172-176`; Appendix B, `main.tex:652-668`, `arXiv:2212.11862`)**
   - *Maximum-overlap formula*: Both the statement (`main.tex:173`) and Eq. (B2) (`main.tex:662`)
     write the maximum absolute overlap as $\sqrt{1 - \sum_{i=0}^{K-1} |\alpha_{\pi(i)}|^2}$,
     whereas Eq. (B1) (`main.tex:658`) derives the correct value
     $\sqrt{\sum_{i=0}^{K-1} |\alpha_{\pi(i)}|^2}$. On $|\psi\rangle = \sqrt{3/4}|0\rangle +
     \sqrt{1/4}|1\rangle$ with $K = 1$, $\sqrt{1 - 3/4} = 1/2 < \sqrt{3/4} = |\langle\psi|0\rangle|$
     (`Papers.arxiv_2212_11862.approx_cb_rank_literal_formula_false`).
   - *Exact vs. approximate rank domain*: `main.tex:173` refers to states with at most
     $CB_\varepsilon$-rank $K$, while the surrounding prose (`main.tex:171`) and Appendix B
     (`main.tex:654`) optimize over $\mathcal{S}^{(K)}$, the set of normalized states with at
     most $K$ non-zero amplitudes (exact $CB_0$-rank $\le K$). For $\varepsilon = 1/4$ and
     $K = 1$, $|\psi\rangle = \sqrt{3/4}|0\rangle + \sqrt{1/4}|1\rangle$ itself has
     $CB_{1/4}(|\psi\rangle) = 1$, yielding overlap $1 > \sqrt{3/4}$
     (`Papers.arxiv_2212_11862.approx_cb_rank_eps_condition_false`).
   - *Repair*: For $K \ge 1$ and any descending permutation $\pi$,
     `Papers.arxiv_2212_11862.isGreatest_overlap_cbRankAtMost` establishes that the maximum of
     $|\langle\psi|\phi\rangle|$ over $\mathcal{S}^{(K)}$ is $\sqrt{\sum_{i < K} |\alpha_{\pi(i)}|^2}$,
     achieved by the normalized truncated state `topKState ψ π K`, yielding the exact
     characterization `Papers.arxiv_2212_11862.cbRank_le_iff_topK_sum_ge`.

2. **Lemma 3.2 (`le.CB^{(M)}easure`, `main.tex:236-243`; Appendix C, `main.tex:670-710`, `arXiv:2212.11862`)**
   - *Hypothesis-test probability formulation*: Lemma 3.2 fixes an integer $K$ and writes
     $\mathrm{Prob}(K < CB_\varepsilon) \le \exp(-2 M (\varepsilon - m / M)^2)$ when
     $m < M \varepsilon$. For fixed $K$ and fixed $|\psi\rangle$, the proposition
     $K < CB_\varepsilon(|\psi\rangle)$ is deterministic, so whenever $K < CB_\varepsilon(|\psi\rangle)$
     and $m < M \varepsilon$, its probability is $1$, strictly exceeding
     $\exp(-2 M (\varepsilon - m / M)^2)$ (`Papers.arxiv_2212_11862.cbRank_measure_literal_false`,
     witnessed on $|+\rangle$ with $\varepsilon = 1/4$, $K = 1$, $M = 10$, $m = 0$). Appendix C
     also contains minor typos: swapping the roles of $m_i$ and $n_i$ (`main.tex:677, 698`) and
     writing $m > \varepsilon M$ instead of $m < \varepsilon M$ (`main.tex:701`).
   - *Repair*: Two complementary rigorous bounds formalize the exact Hoeffding argument in
     Appendix C and Algorithm 1 (`alg:measurement`, `main.tex:199-233`):
     - For any fixed $K \ge 1$, any first-sample selection rule of size $\le K$, and any fixed
       cutoff $m_0 \le M \varepsilon$, `Papers.arxiv_2212_11862.prob_outsideCount_le_of_lt_cbRank`
       and `Papers.arxiv_2212_11862.prob_twoSample_lt_cbRank_and_outsideCount_le` bound the
       tail / joint probability by $\exp(-2 M (\varepsilon - m_0 / M)^2)$.
     - For the random $K$ returned by Algorithm 1 (`estimateCBRank`) with threshold
       $p_m \in (0, 1]$, `Papers.arxiv_2212_11862.alg1_soundness_tail` and
       `Papers.arxiv_2212_11862.alg1_soundness_cbRank` prove that
       $\mathrm{Prob}(F = \mathrm{true} \wedge K < CB_\varepsilon(|\psi\rangle)) \le
       \mathrm{Prob}(F = \mathrm{true} \wedge \sum_{x \notin X_K} |\psi_x|^2 > \varepsilon) \le p_m$
       without requiring a union bound over $i$ (exploiting the monotonicity of $X_i$ in $i$).

3. **Lemma 3.3 (`le.error`, `main.tex:270-276`; Appendix D, `main.tex:714-766`, `arXiv:2212.11862`)**
   - *Algebraic typos in Appendix D*: `main.tex:728, 732` write $(2 - \delta)$ in place of
     $(1 - \delta)$ (repaired in `Papers.arxiv_2212_11862.orthogonal_decomp_dist_and_fidelity`);
     `main.tex:763` reverses the direction of the final inequality (`\leq` instead of `\geq`,
     repaired in `Papers.arxiv_2212_11862.one_sub_sq_dist_le_fidelity`); and `main.tex:742-743`
     insert two invalid intermediate inequalities around the exact Pythagorean identity
     `Papers.arxiv_2212_11862.norm_sq_sub_eq_sum_add_measureProb_compl`.
   - *Hadamard-test variance factor and probabilistic guarantee*: Estimating $\mathrm{Re}(\alpha)$
     via $M_\varphi$ Hadamard tests returns $2\bar{B} - 1 \in [-1, 1]$, whose exact mean squared
     error is $(1 - \mathrm{Re}(\alpha)^2)/M_\varphi$ rather than $(1 - \mathrm{Re}(\alpha)^2)/(4 M_\varphi)$
     (`main.tex:753`), giving complex amplitude MSE $(2 - |\alpha|^2) / M_\varphi$. On $|+\rangle$,
     each amplitude has exact MSE $3/(2 M_\varphi) > 1/(2 M_\varphi)$ for all $M_\varphi \ge 1$
     (`Papers.arxiv_2212_11862.hadamard_single_amp_mse_exceeds_appendixD`). Moreover, Appendix D
     treats the variance as a deterministic upper bound, omitting any failure probability from the
     $M_\varphi$ Hadamard tests; as a result, the literal probabilistic bound of Lemma 3.3 fails
     on $|+\rangle$ with $K = 2$, $m = 0$, $\varepsilon = 1/4$, $M_\varphi = 2$, $M_p = 88$, where
     an orthogonal reconstructed state (fidelity $0 < 1/4$) occurs with exact probability
     $1/1024 > e^{-11}$ (`Papers.arxiv_2212_11862.error_estimation_literal_prob_false`).
   - *Repair*: Using the universal normalization-fidelity bound
     `Papers.arxiv_2212_11862.one_sub_sq_dist_le_fidelity_normalizeVec`, we prove both:
     - the exact expected-fidelity lower bound $\mathbb{E}[|\langle\psi|\hat\psi_S\rangle|^2] \ge
       1 - \varepsilon - 2 K / M_\varphi$ (`Papers.arxiv_2212_11862.expect_fidelity_hadamard_ge`),
       and
     - the high-probability Hoeffding bounds `Papers.arxiv_2212_11862.prob_fidelity_hadamard_lt_le`,
       `Papers.arxiv_2212_11862.prob_fidelity_hadamard_log_lt_le`, and end-to-end two-stage
       guarantee `Papers.arxiv_2212_11862.prob_alg1_and_hadamard_fidelity_lt_le` showing that
       with failure probability at most $p_m + p_\varphi$ (over Algorithm 1 and all $2K$ Hadamard
       tests), acceptance yields fidelity at least
       $1 - \varepsilon - 4 K \log(4 K / p_\varphi) / M_\varphi$.

4. **Section 4.3, Eq. (12) (`main.tex:363-365`, `arXiv:2212.11862`)**
   - *Set equality*: Eq. (12) writes
     $\mathcal{U}_\varepsilon \cap \mathcal{CB}_K = \{|\psi\rangle = U_1|0^n\rangle \mid CB_\varepsilon(R(\theta)|\psi\rangle) \le K\}$.
     In general, elements of $\mathcal{U}_\varepsilon \cap \mathcal{CB}_K$ are $\varepsilon$-close
     approximations in $\mathcal{CB}_K$ that need not belong to $\mathcal{U}$, whereas elements of
     the right-hand side belong to $\mathcal{U}$ and need not belong to $\mathcal{CB}_K$. On
     1 qubit with $\mathbb{U} = \{H\}$, $R = I$, $K = 1$, $\varepsilon = 1/2$, $|0\rangle$ lies
     in the left-hand side but not the right-hand side
     (`Papers.arxiv_2212_11862.stateSet_inter_literal_ne`).
   - *Repair*: `Papers.arxiv_2212_11862.mem_inter_epsClose_reducible_iff` proves that the
     right-hand side equals $\mathcal{U} \cap (\mathcal{CB}_K)_\varepsilon$, and
     `Papers.arxiv_2212_11862.inter_nonempty_iff_exists_reducible` proves that
     $\mathcal{U}_\varepsilon \cap \mathcal{CB}_K$ is nonempty if and only if some
     $|\psi\rangle \in \mathcal{U}$ satisfies $CB_\varepsilon(R|\psi\rangle) \le K$ for some
     $R \in \mathcal{R}$.
