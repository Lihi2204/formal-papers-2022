# Decentralized Stochastic Variance Reduced Extragradient Method (`arXiv:2202.00509`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of Luo Luo and Haishan Ye, *Decentralized
Stochastic Variance Reduced Extragradient Method* (`arXiv:2202.00509`), proved under standard Lean
axioms across general real Hilbert spaces `E₁`, `E₂`.

## Formalization Notes

### Statement Discrepancies and Formalization Notes (`arXiv:2202.00509`)

This section records four local statement discrepancies and three additional formalization
adjustments encountered while formalizing Luo Luo and Haishan Ye, *Decentralized Stochastic
Variance Reduced Extragradient Method* (`arXiv:2202.00509`), together with their machine-checked
counterexamples (under standard Lean axioms) and the repaired theorems used to establish all main
complexity results of the paper.

### 1. Missing Chebyshev Prefactor in Lemma 2.1 (`lem:FM`, `main.tex:225–232`)

- **Compiled statement (`main.tex:225–232`)**: States that Algorithm 1 (`FastMix`, following
  Liu and Morse 2011) satisfies
  `‖u_K - (1/m) 1 1^T u_0‖ ≤ (1 - √(1 - λ_2(W)))^K ‖u_0 - (1/m) 1 1^T u_0‖`, omitting the constant
  prefactor in front of the geometric Chebyshev rate.
- **Counterexample**: `Papers.arxiv_2202_00509.erratum_lem_fm_counterexample`
  (`Papers/arxiv_2202_00509/GossipDefs.lean`) exhibits a two-agent symmetric doubly-stochastic
  gossip matrix `W` (`W_{ii} = 4/5`, `W_{ij} = 1/5`, `λ_2(W) = 3/5`) and initial vector `u_0` at
  `K = 1` for which `‖FastMix(u_0, 1) - 1 ū_0‖ > (1 - √(1 - λ_2(W)))^1 ‖u_0 - 1 ū_0‖`.
- **Repaired statement**: `Papers.arxiv_2202_00509.lem_fm`
  (`Papers/arxiv_2202_00509/GossipDefs.lean`) proves exact mean preservation together with the
  explicit Chebyshev contraction bound
  `‖fastMix W K u_0 - replicateLp (Matrix.agentMean u_0)‖ ≤ √14 * (1 - (1 - 1/√2) √(1 - λ_2(W)))^K * ‖u_0 - replicateLp (Matrix.agentMean u_0)‖`,
  preserving the `O(√χ log(1/ρ))` round complexity (`fastMixBound_le_of_ceil`) throughout all
  downstream theorems.

### 2. Unsquared Norm in Strong Monotonicity Lemma A.4 (`lem:mm`, `appendix.tex:70–75`)

- **Compiled statement (`appendix.tex:70–75`)**: Cites Rockafellar (1970, Theorem 1) without proof
  and displays `(z - z')^T (g(z) - g(z')) ≥ μ ‖z - z'‖` with an unsquared norm on the right-hand
  side instead of `μ ‖z - z'‖^2`.
- **Counterexample**: `Papers.arxiv_2202_00509.erratum_lem_mm_unsquared_counterexample`
  (`Papers/arxiv_2202_00509/Defs.lean`) shows on `f(x, y) = (1/2) x^2 - (1/2) y^2` (`μ = L = 1`) at
  `z = (1/2, 0)` and `z' = (0, 0)` that `⟪g(z) - g(z'), z - z'⟫ = 1/4 < 1/2 = μ ‖z - z'‖`.
- **Repaired statement**: `Papers.arxiv_2202_00509.lem_mm_strongly_monotone` (paired with
  `Papers.arxiv_2202_00509.lem_mm_monotone` for the convex-concave case in
  `Papers/arxiv_2202_00509/Defs.lean`) establishes `μ * ‖z - z'‖^2 ≤ ⟪g(z) - g(z'), z - z'⟫`.

### 3. Unsquared Step-Difference Term in Lemma 5.1 (`lem:eg-relation`, `main.tex:581–587`)

- **Compiled statement (`main.tex:581–587`, `appendix.tex:1214–1219`)**: Writes unsquared
  `- (1/2) ‖z̄_{t+1/2} - z̄_{t+1}‖` in place of `- (1/2) ‖z̄_{t+1/2} - z̄_{t+1}‖^2` (arising from
  `- ‖z̄_{t+1/2} - z̄_{t+1}‖^2 + (1/2) ‖z̄_{t+1/2} - z̄_{t+1}‖^2` on `appendix.tex:1162–1165`) and
  absorbs `(6 L^2 η^2 / m) ‖z_t - 1 z̄_t‖^2` into a `ρ`-scaled consensus error term.
- **Counterexample**: `Papers.arxiv_2202_00509.erratum_lem_eg_relation_unsquared_counterexample`
  (`Papers/arxiv_2202_00509/McegUnconstrained.lean`) proves on `f(x, y) = (1/2) x^2 - (1/2) y^2`
  (`m = n = 1`, `μ = L = 1`, `W = I_1`, where all consensus errors vanish) that small nonzero
  initial points violate the unsquared `- (1/2) ‖z̄_{t+1/2} - z̄_{t+1}‖` inequality at `t = 0`.
- **Repaired statement**: `Papers.arxiv_2202_00509.lem_eg_relation` and
  `Papers.arxiv_2202_00509.lem_eg_relation_errVecSq`
  (`Papers/arxiv_2202_00509/McegUnconstrained.lean`) restore `- (1/2) ‖z̄_{t+1/2} - z̄_{t+1}‖^2` and
  the exact consensus-error coefficient `(4 L η (3 L η + 2 κ) ρ^2 + 6 L^2 η^2) / m`, from which
  Theorem 5.1 (`thm_eg_unconstrained`) follows unconditionally with the paper's complexity rates.

### 4. Step-Size Scaling of Initial Tracker Consensus in Lemmas C.4 and D.6 (`appendix.tex:869–876`, `1572–1578`)

- **Compiled statements (`lem:constrained-err`, `appendix.tex:869–876`; `lem:eg-err`,
  `appendix.tex:1572–1578`)**: Assume unscaled `‖s_0 - 1 s̄_0‖ ≤ δ'` (respectively `δ̂'`) and claim
  `‖s_t - 1 s̄_t‖ ≤ δ' / η` for all `t ≥ 0`. Whenever `L < 1 / (6 √n)` (respectively `L < 1 / 6`),
  the step size `η = 1 / (6 √n L)` (respectively `1 / (6 L)`) satisfies `η > 1`, so `δ' / η < δ'`
  and the `t = 0` base case fails.
- **Counterexamples**:
  `Papers.arxiv_2202_00509.erratum_lem_constrained_err_init_counterexample`
  (`Papers/arxiv_2202_00509/McsvreConstrainedLemmas.lean`) and
  `Papers.arxiv_2202_00509.erratum_lem_eg_err_init_counterexample`
  (`Papers/arxiv_2202_00509/McegConstrainedLemmas.lean`) construct a smooth constrained two-agent
  instance on `[-1, 1] × [-1, 1]` with `L = 1/12` (`η = 2 > 1`) and `δ' = √2` satisfying
  `‖s_0 - 1 s̄_0‖ ≤ δ'` while refuting `‖s_0 - 1 s̄_0‖ ≤ δ' / η`.
- **Repaired statements**: `Papers.arxiv_2202_00509.lem_constrained_err` and
  `Papers.arxiv_2202_00509.lem_eg_err` use the dimensionally consistent initialization
  `η ‖s_0 - 1 s̄_0‖ ≤ δ'` (attained in `O(√χ log(1/δ'))` initial `FastMix` rounds via
  `mcsvreConstrainedK₀` and `mcegConstrainedK₀`), establishing all uniform consensus bounds and all
  four constrained complexity theorems (`thm_scsc_constrained`, `thm_cc_constrained`,
  `thm_eg_scsc_constrained`, and `thm_eg_cc_constrained`).

### 5. Factor-of-2 Repair in `mcsvreZeta` (Lemma 4.5, `lem:rel-constrained`, `main.tex:474–475`)

- **Compiled statement (`main.tex:474–475`)**: The expression for `ζ_t` omits the factor of `2` on
  both projection-discrepancy terms (`‖Δ_{t+1/2}‖` and `‖Δ_t‖`), whereas the proof in
  `appendix.tex:820–839` multiplies `eq:proj-ieq0` by `2` when bounding
  `2 η ⟪s_{t+1/2}, z_{t+1/2} - z^*⟫`.
- **Formalization**: `Papers.arxiv_2202_00509.mcsvreZeta` and
  `Papers.arxiv_2202_00509.lem_rel_constrained`
  (`Papers/arxiv_2202_00509/McsvreConstrainedLemmas.lean`) restore the factor of `2` on both
  projection-discrepancy terms. Downstream `lem_zeta` (Lemma 4.6) and Theorems 4.2–4.3 are
  unaffected because `mcsvre_proj_perturbation_bound` absorbs `2 * 2 + 2 * 2` into the paper's
  `6 (C_1 + C_{1/2}) δ' / √m` bound.

### 6. Factor-of-2 Repair in `mcegZetaHat` (Lemma D.5, `lem:rel-constrainedb`, `appendix.tex:1488–1490`)

- **Compiled statement (`appendix.tex:1488–1490`)**: Analogously to `lem:rel-constrained`, the
  deterministic constrained perturbation `ζ̂_t` in `lem:rel-constrainedb` omits the factor of `2` on
  both projection-discrepancy terms (`‖Δ̂_{t+1/2}‖` and `‖Δ̂_t‖`) arising from doubling
  `eq:proj-ieq0b`.
- **Formalization**: `Papers.arxiv_2202_00509.mcegZetaHat` and
  `Papers.arxiv_2202_00509.lem_rel_constrainedb`
  (`Papers/arxiv_2202_00509/McegConstrainedLemmas.lean`) restore the factor of `2` on both
  projection-discrepancy terms; `mceg_proj_perturbation_bound` and `lem_hzeta` (Lemma D.7)
  establish the paper's `8 Ĉ_1 δ̂' / √m` bound without weakening any downstream MC-EG theorem.

### 7. Algorithm 2 (`MC-SVRE`, `alg:dsvre`) Pseudocode Disambiguation (`main.tex` lines 2, 5, 13)

- **Compiled pseudocode (`main.tex`, Algorithm 2)**: Line 2 writes `v_0 = s_0 = FastMix(g(z_0), K_0)`
  and line 13 sets `s_{t+1} = s_t` in the `(1 - p)` branch, whereas line 5
  (`s_t = FastMix(s_{t-1} + v_t - v_{t-1}, K)`) and the appendix proofs (`lem:stst12` at
  `appendix.tex:85–112`, `lem:err-s` at `appendix.tex:417–441`) require `v_t = g(w_t)` (so
  `v_0 = g(z_0)` without `FastMix`) and unconditional `FastMix(s_t + g(w_{t+1}) - g(w_t), K)` on
  `s_{t+1}` in both branches.
- **Formalization**: `Papers.arxiv_2202_00509.mcsvreInit` and `Papers.arxiv_2202_00509.mcsvreStep`
  (`Papers/arxiv_2202_00509/McsvreDefs.lean`) set `vv_0 = aggSaddleGrad gx gy (replicateLp z_0)`
  and apply `fastMix W K (st.vs + vv_next - st.vv)` unconditionally in both branches, matching line 5
  and the appendix proofs.

## Source & Attribution

- **Title**: *Decentralized Stochastic Variance Reduced Extragradient Method*
- **Author(s)**: Luo Luo, Haishan Ye
- **Copyright**: Copyright © 2022 Luo Luo, Haishan Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.00509v2 (`arXiv:2202.00509v2`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Architecture

All theoretical sections of `main.tex` (Sections 2, 4, and 5, including Remark 5.1) and
`appendix.tex` (Appendices A, B, C, and D) are formalized under standard Lean axioms inside
`namespace Papers.arxiv_2202_00509`. Section 3 (narrative related-work comparison), Section 6
(empirical numerical experiments and plots for AUC maximization and distributionally robust
optimization on benchmark datasets), and Section 7 (prose conclusion) contain no additional
theorems. Four local statement discrepancies in intermediate lemmas and three additional
formalization adjustments are documented in `## Formalization Notes` above alongside
machine-checked counterexamples and repaired theorems.

| Module | Lines | Mathematical Scope |
| :--- | ---: | :--- |
| `Papers/arxiv_2202_00509.lean` | 61 | Root umbrella module re-exporting all 11 formalization leaves |
| `Papers/arxiv_2202_00509/GossipDefs.lean` | 681 | Consensus subspace (`replicateLp`), gossip matrices (`IsGraphGossipMatrix`), Algorithm 1 (`fastMix`), `lem_fm` (`lem:FM`), `erratum_lem_fm_counterexample`, `lem_norm`, `lem_avg_norm` |
| `Papers/arxiv_2202_00509/Defs.lean` | 1,296 | Distributed minimax objectives & saddle operators, Assumptions 2.1–2.5, `lem_mm_strongly_monotone` & `lem_mm_monotone`, `erratum_lem_mm_unsquared_counterexample`, `projZ`, `projAgg`, `lem_optimal`, `lem_proj`, `lem_proj_dc`, joint non-vacuity witnesses |
| `Papers/arxiv_2202_00509/McegDefs.lean` | 655 | Algorithm 3 (`MC-EG`, `alg:deg`), SFO & communication counters, exact mean tracking, consensus lemmas `lem_diff_z12b`, `lem_errs12b`, `lem_diff_z11b`, `lem_err_sb` |
| `Papers/arxiv_2202_00509/McegUnconstrained.lean` | 827 | Unconstrained `MC-EG` descent (`lem_eg_relation`, `erratum_lem_eg_relation_unsquared_counterexample`), `lem_errorb`, Lyapunov contraction `lem_deg_unconstrained`, `thm_eg_unconstrained` (`thm:eg-unconstrained`) |
| `Papers/arxiv_2202_00509/McegConstrainedLemmas.lean` | 1,113 | Constrained `MC-EG` perturbation decomposition, `lem_rel_constrainedb`, `erratum_lem_eg_err_init_counterexample`, `lem_eg_err`, `lem_hzeta` |
| `Papers/arxiv_2202_00509/McegConstrained.lean` | 638 | Main constrained `MC-EG` theorems `thm_eg_scsc_constrained` (`thm:eg-scsc-constarined`) and `thm_eg_cc_constrained` (`thm:eg-cc-constrained`) |
| `Papers/arxiv_2202_00509/McsvreDefs.lean` | 1,415 | Discrete product probability space (`mcsvreStepMeasure`, `mcsvreRunMeasure`), Algorithm 2 (`MC-SVRE`, `alg:dsvre`), `lem_stst12_s`, `lem_stst12_sHalf`, `lem_grad_avg_s`, `lem_grad_avg_sHalf`, `lem_zpzw`, `lem_errw1_norm`, `lem_errw1_sq`, Remark 5.1 mini-batch trade-off |
| `Papers/arxiv_2202_00509/McsvreUnconstrainedLemmas.lean` | 1,066 | Stepwise `MC-SVRE` consensus lemmas (`lem_diff_z12`, `lem_errs12`, `lem_errz1`, `lem_err_s`), `lem_zw` (`lem:zw`), and `lem_error` (`lem:error`) |
| `Papers/arxiv_2202_00509/McsvreUnconstrained.lean` | 661 | Lyapunov contraction `lem_scsc_unconstrained` (`lem:scsc-unconstrained`) and main unconstrained complexity theorem `thm_scsc_unconstrained` (`thm:scsc-unconstrained`) |
| `Papers/arxiv_2202_00509/McsvreConstrainedLemmas.lean` | 1,233 | Constrained `MC-SVRE` recursion `lem_rel_constrained` (`lem:rel-constrained`), `erratum_lem_constrained_err_init_counterexample`, `lem_constrained_err`, and `lem_zeta` (`lem:zeta`) |
| `Papers/arxiv_2202_00509/McsvreConstrained.lean` | 987 | Main constrained `MC-SVRE` theorems `thm_scsc_constrained` (`thm:scsc-constrained`) and `thm_cc_constrained` (`thm:cc-constrained`) |

## Source-to-Lean Correspondence

| Paper Item (Label) | Lean Declaration(s) (`Papers.arxiv_2202_00509`) | Module |
| :--- | :--- | :--- |
| Assumption 2.1 (`asm:smooth`) | `IsComponentSmooth` | `Defs.lean` |
| Assumption 2.2 (`asm:cc`) | `IsGlobalConvexConcave` | `Defs.lean` |
| Assumption 2.3 (`asm:scsc`) | `IsGlobalStronglyConvexConcave` | `Defs.lean` |
| Assumption 2.4 (`asm:unconstrained`) | `Set.univ` (`P = id`) | `Defs.lean` |
| Assumption 2.5 (`asm:constrained`) | `IsCompactConvexDomain` | `Defs.lean` |
| Assumption 2.6 (`asm:W`) | `IsGraphGossipMatrix`, `IsGraphGossipMatrix.isGossipMixing` | `GossipDefs.lean` |
| Algorithm 1 (`alg:fm`) | `fastMix`, `fastMixRate`, `fastMixBound` | `GossipDefs.lean` |
| Lemma 2.1 (`lem:FM`) | `lem_fm`, `fastMixBound_le_of_ceil`, `erratum_lem_fm_counterexample` | `GossipDefs.lean` |
| Algorithm 2 (`alg:dsvre`) | `McsvreState`, `mcsvreInit`, `mcsvreStep`, `mcsvreRun` | `McsvreDefs.lean` |
| Lemma 4.1 (`lem:grad-avg`) | `lem_grad_avg_s`, `lem_grad_avg_sHalf` | `McsvreDefs.lean` |
| Lemma 4.2 (`lem:zw`) | `lem_zw` | `McsvreUnconstrainedLemmas.lean` |
| Lemma 4.3 (`lem:error`) | `lem_error` | `McsvreUnconstrainedLemmas.lean` |
| Lemma 4.4 (`lem:scsc-unconstrained`) | `lem_scsc_unconstrained` | `McsvreUnconstrained.lean` |
| Theorem 4.1 (`thm:scsc-unconstrained`) | `thm_scsc_unconstrained` | `McsvreUnconstrained.lean` |
| Lemma 4.5 (`lem:rel-constrained`) | `lem_rel_constrained` | `McsvreConstrainedLemmas.lean` |
| Lemma 4.6 (`lem:zeta`) | `lem_zeta` | `McsvreConstrainedLemmas.lean` |
| Theorem 4.2 (`thm:scsc-constrained`) | `thm_scsc_constrained` | `McsvreConstrained.lean` |
| Theorem 4.3 (`thm:cc-constrained`) | `thm_cc_constrained` | `McsvreConstrained.lean` |
| Algorithm 3 (`alg:deg`) | `mcegZ`, `mcegS`, `mcegZHalf`, `mcegSHalf` | `McegDefs.lean` |
| Lemma 5.1 (`lem:eg-relation`) | `lem_eg_relation`, `lem_eg_relation_errVecSq`, `erratum_lem_eg_relation_unsquared_counterexample` | `McegUnconstrained.lean` |
| Lemma 5.2 (`lem:errorb`) | `lem_errorb` | `McegUnconstrained.lean` |
| Lemma 5.3 (`lem:deg-unconstrained`) | `lem_deg_unconstrained` | `McegUnconstrained.lean` |
| Theorem 5.1 (`thm:eg-unconstrained`) | `thm_eg_unconstrained` | `McegUnconstrained.lean` |
| Theorem 5.2 (`thm:eg-scsc-constarined`) | `thm_eg_scsc_constrained` | `McegConstrained.lean` |
| Theorem 5.3 (`thm:eg-cc-constrained`) | `thm_eg_cc_constrained` | `McegConstrained.lean` |
| Remark 5.1 (`remark:trade-off`) | `mcsvreMinibatchVHalf`, `mcsvreMinibatchVHalf_one_eq`, `mcsvreMinibatchVHalf_unbiased`, `mcsvreMinibatchVHalf_variance_le`, `mcsvreMinibatchRefreshProb_sfo` | `McsvreDefs.lean` |
| Lemma A.1 (`lem:norm`) | `lem_norm` | `GossipDefs.lean` |
| Lemma A.2 (`lem:avg-norm`) | `lem_avg_norm` | `GossipDefs.lean` |
| Lemma A.3 (`lem:smooth-b`) | `IsComponentSmooth.aggSaddleGrad_lipschitz` | `Defs.lean` |
| Lemma A.4 (`lem:mm`) | `lem_mm_monotone`, `lem_mm_strongly_monotone`, `erratum_lem_mm_unsquared_counterexample` | `Defs.lean` |
| Lemma A.5 (`lem:stst12`) | `lem_stst12_s`, `lem_stst12_sHalf`, `lem_stst12_sHalf_run` | `McsvreDefs.lean` |
| Lemma A.6 (`lem:zpzw`) | `lem_zpzw` | `McsvreDefs.lean` |
| Lemma B.1 (`lem:diff-z12`) | `lem_diff_z12`, `lem_diff_z12_weighted` | `McsvreUnconstrainedLemmas.lean` |
| Lemma B.2 (`lem:errs12`) | `lem_errs12` | `McsvreUnconstrainedLemmas.lean` |
| Lemma B.3 (`lem:errz1`) | `lem_errz1`, `lem_errz1_weighted` | `McsvreUnconstrainedLemmas.lean` |
| Lemma B.4 (`lem:errw1`) | `lem_errw1_norm`, `lem_errw1_sq` | `McsvreDefs.lean` |
| Lemma B.5 (`lem:err-s`) | `lem_err_s` | `McsvreUnconstrainedLemmas.lean` |
| Lemma C.1 (`lem:proj`) | `lem_proj` | `Defs.lean` |
| Lemma C.2 (`lem:optimal`) | `lem_optimal` | `Defs.lean` |
| Lemma C.3 (`lem:proj-dc`) | `lem_proj_dc`, `lem_proj_dc_mean` | `Defs.lean` |
| Lemma C.4 (`lem:constrained-err`) | `lem_constrained_err`, `erratum_lem_constrained_err_init_counterexample` | `McsvreConstrainedLemmas.lean` |
| Lemma D.1 (`lem:diff-z12b`) | `lem_diff_z12b` | `McegDefs.lean` |
| Lemma D.2 (`lem:errs12b`) | `lem_errs12b` | `McegDefs.lean` |
| Lemma D.3 (`lem:diff-z11b`) | `lem_diff_z11b` | `McegDefs.lean` |
| Lemma D.4 (`lem:err-sb`) | `lem_err_sb` | `McegDefs.lean` |
| Lemma D.5 (`lem:rel-constrainedb`) | `lem_rel_constrainedb` | `McegConstrainedLemmas.lean` |
| Lemma D.6 (`lem:eg-err`) | `lem_eg_err`, `erratum_lem_eg_err_init_counterexample` | `McegConstrainedLemmas.lean` |
| Lemma D.7 (`lem:hzeta`) | `lem_hzeta` | `McegConstrainedLemmas.lean` |
| Joint Non-Vacuity Witnesses | `witness_scsc_unconstrained`, `witness_scsc_constrained`, `witness_cc_constrained` | `Defs.lean` |
