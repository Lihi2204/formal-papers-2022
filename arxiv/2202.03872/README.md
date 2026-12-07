# A Parallel Algorithm for Minimum Weight Set Cover with Small Neighborhood Property

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yingli Ran, Yaoyao Zhang, and Zhao Zhang, *"A parallel algorithm for minimum weight set cover with small neighborhood property"* (`arXiv:2202.03872v1`), including the $\tau$-SNC layer decomposition, the primal-dual parallel set cover algorithms (Algorithms 1–3), the randomized deletion analysis, and Theorem 3.4 (`thm2`) both with canonical layered MIS and end-to-end with parallel Luby MIS.

## Source & Attribution

- **Title**: *A parallel algorithm for minimum weight set cover with small neighborhood property*
- **Author(s)**: Yingli Ran, Yaoyao Zhang, Zhao Zhang
- **Copyright**: Copyright © 2022 Yingli Ran, Yaoyao Zhang, Zhao Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.03872v1 (`arXiv:2202.03872v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2202_03872` and are exported via `Papers/arxiv_2202_03872.lean`:

| Module | Contents |
|---|---|
| `Papers/arxiv_2202_03872/Defs.lean` | Weighted set systems, LP / dual LP weak duality, neighbor graph, $\tau$-base group sets, $\tau$-collapsibility, and the $\tau$-SNC property (Defs 2.1, 2.2, 2.4). |
| `Papers/arxiv_2202_03872/LayerDecomp.lean` | Layer decomposition algorithm, Lemma 2.7 (`lem1`), interval-cover $1$-SNC Remark 2.5, and Figure 1 / Example 2.3 (`fig0112-1`, `eg0112-2`). |
| `Papers/arxiv_2202_03872/LayeredMIS.lean` | Layered MIS specification, canonical deterministic MIS, and parallel `Cslib.Algorithms.Lean.LubyMIS` bridge ($O(\log n)$ rounds on $O(n)$ machines). |
| `Papers/arxiv_2202_03872/ForwardPhase.lean` | Algorithm 1 forward primal-dual phase, dual feasibility, approximate complementary slackness, and Lemma 3.3 (`lem2`). |
| `Papers/arxiv_2202_03872/DeletionProb.lean` | Algorithm 2 randomized deletion loop (Lines 11–28), one-round reduction probability (`eq1221`), Markov-block bound (`eq1205-1`), and Chernoff / sequential-domination tail bounds. |
| `Papers/arxiv_2202_03872/Line9Counterexample.lean` | Explicit 5-element $2$-SNC counterexample to literal Algorithm 2 Line 9 (`main.tex:271, 303`) and verification of the sharp $L(e)$ repair. |
| `Papers/arxiv_2202_03872/DeletionPhase.lean` | Algorithm 2 (`Delete`), full Algorithm 1 (`ParaMinSC-SNC`), Lemma 3.1 (`lem1105`), Lemma 3.2 (`lem11`), and end-to-end Luby-MIS instantiation (`paraMinSCLuby`). |
| `Papers/arxiv_2202_03872/MainTheorem.lean` | Algorithm 3 (`Modified-ParaMinSC-SNC`), Theorem 3.4 (`thm2`) approximation ratio and parallel complexity bounds, and unconditional non-degenerate joint-hypothesis witnesses. |

## Main Results

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2202_03872.*`) |
|---|---|
| Def 2.1, 2.2, 2.4 (`def1`, `def2`, `def3`) | `IsBaseGroupSet`, `IsTauCollapsible`, `IsTauSNCElement`, `SetSystem.HasTauSNC` |
| Example 2.3 & Fig. 1 (`fig0112-1`, `eg0112-2`) | `fig1System`, `fig1System_hasOneSNC`, `fig1_eg0112_2_verified` |
| Remark 2.5 (`rmk0112-1`, interval cover) | `intervalCover_hasOneSNC` |
| Def 2.6 & Lemma 2.7 (`lem1`, layer decomposition) | `IsLayerDecomp`, `layerDecomp`, `lemma_lem1_layerDecompAlg` |
| Algorithm 1 (`algo1`, `ParaMinSC-SNC`) | `runForward`, `paraMinSC`, `paraMinSCLuby` |
| Algorithm 2 (`algo2`, `Delete`) | `deletePMF`, `deleteLubyPMF` |
| Lemma 3.1 (`lem1105`, feasibility) | `lemma_lem1105_isCover` |
| Lemma 3.2(i) (`lem11`, Claim 1 & Claim 2) | `baseGroupUnion_freq_le_sq`, `deleteRound_decrease_prob_ge`, `deleteLoop_markov_block_le_half`, `deleteLoop_tail_le_inv_sq`, `lemma_lem11_primal_slackness` |
| Lemma 3.2(ii) (`lem11`, dual bounds) | `lemma_lem11_dual_bounds` |
| Lemma 3.3 (`lem2`, forward rounds) | `lemma_lem2_epochRounds_le` |
| Algorithm 3 (`algo3`, `Modified-ParaMinSC-SNC`) | `modifiedParaMinSC`, `modifiedParaMinSCLuby` |
| Theorem 3.4 (`thm2`, approximation & complexity) | `theorem_thm2_approx_ratio`, `theorem_thm2_end_to_end_luby`, `theorem_thm2_rounds_and_machines` |
| Joint non-vacuity witnesses ($\tau = 1$ and $\tau = 2$) | `nonvacuity_fig1_witness`, `nonvacuity_tau2_witness` |

## Upstream Libraries Reused

- **`CslibFrontier.Algorithms.Lean.LubyMIS`**: `Cslib.Algorithms.Lean.LubyMIS.lubyMIS` and `toOuterMeasure_not_maximal_lubyMIS_le` for the self-contained parallel MIS subroutine.
- **`CslibFrontier.Probability.Product`**: `Cslib.Probability.PMF.pi` for independent per-element coin flips and uniform drops.
- **`CslibFrontier.Probability.StochasticDomination.SequentialSupport`**: `seqProcess`, `seqCount`, and `seqCount_active_toReal_Iio_le_of_support` for adaptive stochastic domination of the deletion while loop.
- **`CslibFrontier.Probability.PoissonBinomial` & `Chernoff`**: `toMeasure_poissonBinomial_replicate`, `poissonBinomial_eq_map_pi`, and `pi_sum_le_one_sub_mul` for lower-tail binomial Chernoff bounds.
- **`CslibFrontier.Probability.PMF.{Event,EventBind,Uniform}`**: discrete event probabilities, bind failure propagation, and uniform `PMF` samplers.

## Formalization Notes

1. **Algorithm 2, Line 9 (`main.tex:271, 303`, `arXiv:2202.03872v1`)**:
   In the source text, Line 9 of Algorithm 2 specifies finding a $\tau$-base group set $\mathcal{B}(e)$ for each $e \in I$ restricted to $(\bigcup_{j=k}^L Z_j, \mathcal{N}_{\mathcal{B}_k}(e))$, following the remark at `main.tex:271` that every element $e \in Q_k$ is a $\tau$-SNC element of $\bigcup_{i=k}^L Z_i$. However, an element $e \in I$ chosen from a strictly higher layer $Z_{L(e)}$ ($L(e) > k$) is guaranteed to be $\tau$-SNC in $\bigcup_{j=L(e)}^L Z_j$, not necessarily in $\bigcup_{j=k}^L Z_j$. The theorem `Papers.arxiv_2202_03872.algorithm2_line9_literal_counterexample` (`line9Counterexample` in `Line9Counterexample.lean`) exhibits a 5-element, 4-set, strictly positive-weight $2$-SNC instance with layer decomposition $Z_1 = \{0, 1, 2, 3\}$, $Z_2 = \{4\}$ where $I = \{0, 4\}$ is a valid layered MIS at $k = 1$, yet $4 \in I$ has no $2$-base group set restricted to $Z_1 \cup Z_2$. Restricting each $e \in I$ to $(\bigcup_{j=L(e)}^L Z_j, \mathcal{N}_{\mathcal{B}_k}(e))$ provides a sharp repair: because every $u \in Z_j \setminus I$ ($j \ge k$) is dominated by some $v \in I$ with $L(v) \le j$, `chooseBaseGroup` is always well-defined (`chooseBaseGroup_spec`), coverage of $Q_k$ is preserved (`baseGroupUnion_covers_target`), and Lemmas 3.1–3.2 and Theorem 3.4 all hold unconditionally.

2. **Algorithm 1, Line 14 (`main.tex:255`, `arXiv:2202.03872v1`)**:
   In the pseudocode of Algorithm 1, Line 14 writes $\alpha_{k,t} \leftarrow q_k \varepsilon (1+\varepsilon)^{t-1}$; $t \leftarrow t+1$ after $\alpha_{k,1} = q_k$ has been applied in round $t = 1$. Following the paper's own analysis (`main.tex:521-523, 536`), the formalization uses the indexing $\alpha_{k,1} = q_k$ and $\alpha_{k,t} = q_k \varepsilon (1+\varepsilon)^{t-2}$ for $t \ge 2$ (`alphaStep`), so that $\alpha_{k,t} = \varepsilon \sum_{i=1}^{t-1} \alpha_{k,i}$ holds at every round $t \ge 2$.

3. **Parallel MIS instantiation (`main.tex:590`, `arXiv:2202.03872v1`)**:
   In the deletion phase complexity analysis (`main.tex:590`), the paper invokes an $O(\log n)$-round, $O(n)$-machine parallel MIS algorithm. Our formalization provides both the canonical layered-MIS version (`modifiedParaMinSC`, `theorem_thm2_approx_ratio`) and a fully self-contained end-to-end parallel version (`modifiedParaMinSCLuby`, `theorem_thm2_end_to_end_luby`) instantiated with `Cslib.Algorithms.Lean.LubyMIS.lubyMIS` ($6\lceil\log_2 n\rceil + 1$ phases per call on $\le n$ vertex processors), yielding the same asymptotic round bound and joint success probability $\ge 1 - 1/n$ under standard Lean axioms alone.
