# The Smoothed Complexity of Policy Iteration for Markov Decision Processes

Lean 4 (`v4.36.0`) formalization of Miranda Christ and Mihalis Yannakakis, *The Smoothed Complexity of Policy Iteration for Markov Decision Processes* (`arXiv:2212.00083`), proving every compiled definition, proposition, lemma, theorem, and corollary under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, zero `native_decide`, and zero megatheorem axioms.

## Source & Attribution

- **Title**: *The Smoothed Complexity of Policy Iteration for Markov Decision Processes*
- **Author(s)**: Miranda Christ, Mihalis Yannakakis
- **Copyright**: Copyright © 2022 Miranda Christ, Mihalis Yannakakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.00083 (`arXiv:2212.00083`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Modules

### Shared Library (`PaperLib`)

Reusable textbook-general definitions and theorems live in `PaperLib/` under `namespace PaperLib`:

| Module | Summary |
| --- | --- |
| `PaperLib/Probability/Control/AbsorbingMDP.lean` | Finite absorbing MDPs (`AbsorbingMDP`), proper policies (`IsProper`), Bellman fixed-point uniqueness, policy improvement, average-reward gain convergence (`tendsto_avgReward_zero`), reachability rewards (`withReachabilityReward`), and policy iteration step predicates (`IsGreedyStep`, `IsSimpleStep`, `IsTopologicalStep`, `IsDifferenceStep`, `IsRun`). |
| `PaperLib/Optimization/LinearProgramming/MdpSimplex.lean` | Primal occupation-measure LP (`mdpMatrix`, `mdpRhs`, `mdpObj`), `policyDictionary`, feasibility/representation, and exact single-pivot equivalence for Bland's rule (`blandStep_policyDictionary`) and Dantzig's rule (`dantzigStep_policyDictionary`) on `CslibFrontier.Algorithms.Lean.Simplex`. |

### Paper Package (`Papers/arxiv-2212.00083`)

All paper-specific constructions live under `namespace Papers.arxiv_2212_00083`, exported by `Papers/arxiv_2212_00083.lean`:

| Module | Paper Section | Summary |
| --- | --- | --- |
| `Perturbation.lean` | Sec 2 & 3.3 | Structured perturbation model (`WithinPerturbationRadius`), zero-probability preservation, and exact closed-form value equations for `g_2` (`g2_val_eq`, `lemma_g2prob`) and `g_3` (`g3_val_eq`, `lemma_g3prob`) probability/reward gadgets. |
| `SimpleGreedy.lean` | Sec 3.1 | Base binary-counter MDP (`simpleMDP`), Hybrid PI (`IsHybridStep`), three-phase round analysis (`simple_three_phase_round`), and `theorem_hybrid` (`thm:hybrid`, `3 * (2^n - 1)` switches). |
| `FullGreedyValues.lean` | Sec 3.2 | Full Greedy PI MDP (`FullState`, `FullAction`, `FullParams`, `FullGoodParams`, `fullMDP`), properness (`fullMDP_isProper_of_dag`), and closed-form value bounds (`lemma_wb`, `prop_valbound`, `prop_maxval`). |
| `FullGreedyProps.lean` | Sec 3.2 | Propositions 5–9 (`prop_rewcost`, `prop_cost`, `prop_action1`, `lemma_switchable`), concrete parameters (`fullConcreteParams_good`), and Case-1 witness `prop_cost_fails_at_one`. |
| `FullGreedyPhase2.lean` | Sec 3.2 | Phase 0/1 transitions (`full_phase0_step`, `full_phase1_step`), Phase 2 state (`FullPhase2State`), and Phase 2 transition (`full_phase2_step`). |
| `FullGreedyPhase3.lean` | Sec 3.2 | Phase 3 state (`FullPhase3State`) and Phase 3 reset transition (`full_phase3_step`). |
| `FullGreedy.lean` | Sec 3.2 | Generic embedded-gadget lifting (`MatchesFullEmbedded`, `theorem_full_embedded`), `theorem_fullconstruction` (`thm:fullconstruction`), and average-reward corollary (`corollary_fullconstruction_avgReward`). |
| `RobustParams.lean` | Sec 3.3 | Post-perturbation parameter intervals (`IsRobustRange`), `robustRange_good` (`n ≥ 17`), and Case-1 witnesses (`robust_literal_perturbation_exceeds_q`, `robust_literal_action1_typo`). |
| `RobustMDP.lean` | Sec 3.3 | Gadget-expanded `robustMDP`, raw reward bounds in `[-2, 2]`, vertex-count bounds (`card_robustState_ge`, `card_robustState_le`, Case-1 witness `card_robustState_gt_six_cube`), and perturbed properness (`robustMDP_pert_isProper_of_dag`). |
| `RobustGreedy.lean` | Sec 3.3 | Effective parameter extraction (`robustEffParams`), `theorem_robustconstruction` (`n ≥ 17`, `σ ≤ 1/(3000 n^2)`), `theorem_robust_subexp` (`n ≥ 1500`, `σ = 1/N`, `≥ 2^{(N/25)^{1/3}}` iterations), and `corollary_robust_subexp_avgReward`. |
| `ReachabilityParams.lean` | Sec 4 | Reachability effective parameter intervals (`IsReachRange`), `reachRange_good` (`n ≥ 8`), and Case-1 witness `reach_eq_sumrew_tight`. |
| `ReachabilityMDP.lean` | Sec 4 | `6n + 4`-state reachability MDP (`reachMDP`, `card_reachState`), properness, and non-circular `[1/4, 1/2]` value bounds (`reachMDP_val_mem_Icc_of_dag`). |
| `ReachabilityGreedy.lean` | Sec 4 | Effective parameter matching (`reachEffParams_matches`) and `theorem_reachability_greedy` (`thm:fullconstruction2`, `2^n` iterations on `6n + 4` states). |
| `Melekopoglou.lean` | Sec 5.1–5.2 | Binary-counter sign lemma (`mc_lemma_switch2`, `mc_exists_run`), `basicMDP`, `theorem_simple` (`thm:simple`), `topologicalMDP`, and `theorem_topological` (`thm:topological`). |
| `MelekopoglouDiff.lean` | Sec 5.3 | Difference gadget graph (`differenceMDP`), `lemma_diffbound`, repaired `theorem_difference` (`thm:difference`), and 5-switch Case-1 counterexample (`counterexample_difference_literal`). |
| `SimplexBounds.lean` | Sec 6 | Smoothed exponential/subexponential Simplex lower bounds via `MdpSimplex`: `theorem_simplex_bland` (`2^n` pivots under `σ = 1/N`, `N = 2n + 3`, Bland's rule) and `theorem_simplex_dantzig` (`2^n` pivots under `σ = 1/(2n) > 1/N`, `N ≤ 4040 n^2 + 2n + 3`, Dantzig's rule). |
| `NonVacuity.lean` | All | Unconditional, non-degenerate joint-hypothesis witnesses for every headline theorem. |

## Formalization Notes

During formalization of `arXiv:2212.00083`, five minor boundary and arithmetic discrepancies in the source preprint were identified, verified via compiling Lean 4 witnesses under standard Lean axioms, and cleanly repaired while preserving all headline asymptotic bounds:

1. **Section 3.1 edge orientation (`greedy.tex:33`)**: The prose sentence at `greedy.tex:33` reverses the order of `d_{n+1}` and `c_{n+1}` relative to Figure `fig:base_mdp_greedy` and the rest of Section 3.1 (`greedy.tex:94,135,326`). The formalization follows the diagram and equations (`b_n → d_{n+1} → c_{n+1} → sink`), under which `theorem_hybrid` holds verbatim.
2. **Section 3.2 Proposition 6 boundary (`greedy.tex:290`) and Phase 3 reset guard (`greedy.tex:511`)**: Proposition 6 (`prop:cost`) states `c(i) > δ_max + 2n ε_max + ∑_{j < i} r(j)` for all `i`, which fails at `i = 1` because `c(1) = 0` (`greedy.tex:221`), witnessed by `Papers.arxiv_2212_00083.prop_cost_fails_at_one`. Restricting `prop:cost` to `i ≥ 2` (`0 < i.val`) suffices for every downstream argument; in Phase 3 (`greedy.tex:511`), adding the concrete-parameter separation `hα_vs_reset` ensures non-`i` bits `b_{i'}` do not switch back to `1` during reset.
3. **Section 3.3 perturbation radius, `eq:appealaj1` typo, and vertex-count constant (`greedy.tex:621,729,759,768-790`)**:
   - In `thm:robustconstruction` (`greedy.tex:759`), the stated perturbation radius `1/(8n^2)` exceeds the `1/(1000n^2)` margin of `q_ℓ = 1/n + 1/(1000n^2)` (`greedy.tex:621`), pushing perturbed probabilities below `1/n`, witnessed by `Papers.arxiv_2212_00083.robust_literal_perturbation_exceeds_q`. Tightening the radius to `σ ≤ 1/(3000n^2)` restores every gadget inequality while still satisfying `1/N ≤ 1/(3000n^2)` for `n ≥ 150`.
   - In `eq:appealaj1` (`greedy.tex:729`), `4/n^2` is a typographical transposition of `1/(4n^2)` (since `δ_{j_1} - δ_j ≥ 1/(4n^2)`), witnessed at `n = 16` by `Papers.arxiv_2212_00083.robust_literal_action1_typo`; the repaired inequality holds strictly for all `n ≥ 17`.
   - In the vertex count (`greedy.tex:768-778`), substituting `f(i) = 6i + 3` into the `p_j` gadget sum yields `N > 6n^3` for `n ≥ 4` (witnessed by `Papers.arxiv_2212_00083.card_robustState_gt_six_cube`) and `N ≤ 25n^3` for `n ≥ 1500` (`card_robustState_le`), establishing `≥ 2^n ≥ 2^{(N/25)^{1/3}}` iterations in `theorem_robust_subexp`.
   - In `robustMDP`, the `g_2` chain for `r(1)` loops back to a dedicated single-action entry state `.b0Plus` rather than `b_0` so `appeal(b_0, 1) = V(d_2) + r(1)` holds identically across all policies.
4. **Section 4 geometric sum and sink value shift (`reachability.tex:25,110-117`)**: In `eq:reachsumrew` (`reachability.tex:117`), the exponent `4i - 5n + 2` is a minor typo for `4i - 5n + 3`, witnessed by `Papers.arxiv_2212_00083.reach_eq_sumrew_tight`; the true sum is strictly bounded by `(8/15) * 2^{4i - 5n} < 2^{4i - 5n}`. Shifting the absorbing sink value to `3/8` (via `reachMDP`) places all trajectory state values in `[1/4, 1/2]` for `n ≥ 8` (`reachMDP_val_mem_Icc_of_dag`) without circularity.
5. **Section 5.3 Difference PI probability hypothesis (`melekopoglou.tex:182-217`)**: Theorem `thm:difference` (`melekopoglou.tex:182`) states that Difference PI takes `2^n` iterations for arbitrary `p_i ∈ (0, 1)`. When `p_k` is extremely small for `k ≥ 2`, `|diff(k)|` can drop below `|diff(k - 1)|` despite the `g_1` gadgets, causing Difference PI to terminate early; `Papers.arxiv_2212_00083.counterexample_difference_literal` constructs an explicit `n = 3` instance (`p_3 = 2^{-20}`, `q = r = 3/4`, `c = 1`) terminating in `5` switches (`6 < 8` iterations). Assuming `p_k ∈ (1/3, 2/3)` for `k ≥ 2` (and `q, r ∈ (1/2, 1/2 + 1/n)`, `n ≥ 3`) yields the repaired `theorem_difference` and preserves the full smoothed Dantzig Simplex lower bound (`theorem_simplex_dantzig`) for perturbation radius `σ < 1/(2n)`.
