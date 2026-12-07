# Improvement of Quantum Walk-Based Search Algorithms in Single Marked Vertex Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Xinying Li** and **Yun Shang**, *"Improvement of quantum walk-based search algorithms in single marked vertex graphs"* (`arXiv:2209.04162v1`), proved completely and unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Improvement of quantum walk-based search algorithms in single marked vertex graphs*
- **Author(s)**: Xinying Li, Yun Shang
- **Copyright**: Copyright © 2022 Xinying Li, Yun Shang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.04162 (`arXiv:2209.04162v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live under `namespace Papers.arxiv_2209_04162`:

- **`Defs.lean`** — Irreducibility (`IsIrreducible`), positive semidefiniteness (`IsPositiveSemidefinite`), absorbing and interpolated Markov chains `P(s)`, Definition 1 (`GeneralizedInterpolatedWalk`), Table 1 / Remark 2 specializations (`kroviWalk`, `ambainisWalk`, `sequentialWalk`), Krovi Proposition 11 (`isReversible_interpolatedChain`, `isStationary_interpolatedChain`), discriminant matrix `D(P)`, quantum stationary states `|π(s)⟩`, and angular parameter maps (`interpAngle`, `interpParamOfAngle`).
- **`QuantumWalk.lean`** — Real Householder state-preparation unitaries (`householderUnitary`), Szegedy quantum walk operator `W(P) = V(P)† S V(P) R_{v₀}` (`walkOperator`), and Lemma 2 together with the Chebyshev power projection `projInit_walkOperator_pow_eigenvector`.
- **`HittingTime.lean`** — Spectral hitting time `HT` (`spectralHittingTime`), interpolated hitting time `HT(s)` (`interpHittingTime`), maximum hitting time `maxHittingTime`, Krovi Theorem 17 (`interpHittingTime_le_maxHittingTime`), and the uniform spectral-gap lower bound `one_sub_discEigenvalue_interpolated_ge` (`1 - λ_k(s) ≥ (2 HT)⁻¹` for all `s ∈ [0, 1]`).
- **`ScheduleAnalysis.lean`** — Log-concavity / Jensen angle optimization (`cos_prod_le_cos_pi_div`, Eq. (4)), repaired and small-`π_g` interpolation parameter schedules (`repairedParam`, `unmarkedParam`), overlap identities (Eqs. (5)–(6)), no-soufflé monotonicity (`strictMono_cos_pow_succ`, `tendsto_cos_pow_atTop`), the sharp `r ≥ 11` threshold (`cos_pow_ge_eleven_gt_four_fifths`), and counterexamples (`counterexample_line324_cos_formula`, `counterexample_unmarked_param_neg`, `counterexample_r10_lt_four_fifths`).
- **`PhaseEstimation.lean`** — Controlled unitary powers (`ctrlPow`), Kronecker unitaries (`kroneckerUnitary`), ancilla/register projections (`projAncilla`, `extractAncilla`, `projFirst`), and Lemma 1 (Cleve et al. 1998) built directly on `Cslib.Quantum.qft`.
- **`Algorithm1.lean`** — Multi-register Algorithm 1 circuit (`alg1MultiRegUnitary`), Theorem 1 (`theorem_1_qpe_search`, `theorem_1_qpe_search_postselect`, `theorem_1_qpe_search_lazy`, `theorem_1_complexity_bounds`, `theorem_1_qpe_search_of_ge_eleven`, `theorem_1_qpe_search_from_unmarked`, `theorem_1_qpe_search_with_step2`), and the exact counterexample `counterexample_line339_shared_reg3`.
- **`FastForwarding.lean`** — 1D symmetric random walk Chebyshev expansion (`cos_pow_eq_sum_rwDistProb`), Chernoff–Hoeffding tail bound (`sum_rwDistProb_tail_le`), explicit fast-forwarding unitary `qffUnitary = (I ⊗ V_q†) W_ctrl (I ⊗ V_q)`, and Lemma 3 (`lemma_3_quantum_fast_forwarding`, `lemma_3_complexity_bounds`).
- **`QFSGates.lean`** — Five-register Hilbert space `QFSReg`, ancilla flag states `qfsState`, involutive multi-controlled NOT gates (`gateX4`, `gateCCX24`, `gateCCX234`), single-step fast-forwarding operator `qfsStepUnitary` (`U_{qfs}`), and composed Algorithm 2 circuit `alg2Unitary`.
- **`Algorithm2.lean`** — Rank-1 overlap lower bound (`norm_inner_alg2Unitary_ge`), Theorem 2 (`theorem_2_qff_search`, `theorem_2_qff_search_lazy`, `theorem_2_complexity_bounds`, `theorem_2_qff_search_of_ge_eleven`, `theorem_2_qff_search_from_unmarked`, `theorem_2_qff_search_with_step2`), and Theorem 3 (`theorem_3_qsampling`, `theorem_3_qsampling_lazy`, `theorem_3_qsampling_of_ge_eleven`) via exact unitary reversal `alg2Unitary⁻¹`.
- **`Application.lean`** — Section 3.3 slowly evolving Markov chain sequence (`slowly_evolving_markov_chain_sequence`, `slowly_evolving_markov_chain_sequence_small_weight`, `slowly_evolving_markov_chain_sequence_small_weight_last`) and non-degenerate joint non-vacuity witnesses (`witness_theorems_1_2_3_and_application` on `k3UniformChain`, `witness_small_weight_theorems` on `asymTwoStateChain`).

### Upstream Reuse

The formalization builds directly on canonical `Cslib` / `CslibFrontier` and `Mathlib` carriers:
- `Cslib.Probability.MarkovChain`, `MarkovChain.IsReversible`, `MarkovChain.IsStationary`, `MarkovChain.stepOp`, `MarkovChain.dirichletForm`, `MarkovChain.hittingTime` (`CslibFrontier.Foundations.Probability.MarkovChain.*`)
- `Cslib.Quantum.qft`, `Cslib.Quantum.ket`, `Cslib.Quantum.prodState`, `Cslib.Quantum.measureProb`, `Cslib.Quantum.kronecker_mulVec_prodState` (`CslibFrontier.Foundations.Quantum.*`)
- `Matrix.unitaryGroup`, `Matrix.IsHermitian.eigenvectorBasis`, `EuclideanSpace ℂ`, `Real.cosh_le_exp_half_sq`, `Real.mul_le_sin` (`Mathlib`)

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2209_04162` |
| :--- | :--- |
| §2 Interpolated chain & Prop. 11 (`main.tex:125–170`) | `absorbingChain`, `interpolatedChain`, `interpolatedStationary`, `isReversible_interpolatedChain`, `isStationary_interpolatedChain`, `discriminantMatrix`, `quantumStationary_interpolated_eq_cos_sin` |
| §2 Szegedy walk operator (`main.tex:147–160`) | `walkPrepare`, `swapUnitary`, `reflectInit`, `walkReflection`, `walkOperator`, `walkOperator_quantumStationary` |
| §2 Lemma 1: Phase estimation (`main.tex:196–205`) | `qpeUnitary`, `qpeUnitary_apply_eigenvector`, `qpeUnitary_apply_fixed`, `norm_qpeAmp_sq_le` |
| §2.2 Definition 1, Table 1, Remark 2 (`main.tex:226–275`) | `GeneralizedInterpolatedWalk`, `kroviWalk`, `ambainisWalk`, `sequentialWalk` |
| §3.1 Theorem 1 & Algorithm 1 (Eq. (3), `main.tex:283–348`) | `alg1MultiRegUnitary`, `theorem_1_qpe_search`, `theorem_1_qpe_search_postselect`, `theorem_1_qpe_search_lazy`, `theorem_1_complexity_bounds`, `theorem_1_qpe_search_of_ge_eleven`, `theorem_1_qpe_search_from_unmarked`, `theorem_1_qpe_search_with_step2` |
| §3.1 Angle optimization (Eq. (4), `main.tex:350–379`) | `cos_prod_le_cos_pi_div`, `repairedParam`, `cos_pi_div_le_repaired_cos_prod`, `unmarkedParam` |
| §3.1 Overlap identities (Eqs. (5)–(6), `main.tex:380–400`) | `cos_sub_sin_mul_cot_eq_sin_sub_div`, `inner_ortho_angle_eq_ratio`, `norm_inner_ortho_angle_le` |
| §3.1 Lemma 2: Spectral decomposition (`main.tex:403–426`) | `discEigenvector`, `discEigenvalue`, `discEigenphase`, `walkEigenvectorPlus`, `walkEigenvectorMinus`, `walkOperator_eigenvectorPlus`, `walkOperator_eigenvectorMinus`, `projInit_walkOperator_pow_eigenvector` |
| §3.1 Hitting time & Krovi Thm. 17 (Eq. (7), `main.tex:444–465`) | `spectralHittingTime`, `interpHittingTime`, `maxHittingTime`, `interpHittingTime_le_maxHittingTime`, `one_sub_discEigenvalue_interpolated_ge` |
| §3.1 No-soufflé monotonicity & `4/5` bound (`main.tex:466–484`) | `strictMono_cos_pow_succ`, `tendsto_cos_pow_atTop`, `cos_pow_ge_eleven_gt_four_fifths`, `sqrt_four_fifths_lt_cos_pow` |
| §3.2 Lemma 3: Quantum fast-forwarding (Eq. (8), `main.tex:490–500`) | `rwDistProb`, `cos_pow_eq_sum_rwDistProb`, `sum_rwDistProb_tail_le`, `qffPrepUnitary`, `qffUnitary`, `lemma_3_quantum_fast_forwarding`, `lemma_3_complexity_bounds` |
| §3.2 Theorem 2 & Algorithm 2 (`main.tex:503–573`) | `QFSReg`, `qfsStepUnitary`, `alg2Unitary`, `norm_inner_alg2Unitary_ge`, `theorem_2_qff_search`, `theorem_2_qff_search_lazy`, `theorem_2_complexity_bounds`, `theorem_2_qff_search_of_ge_eleven`, `theorem_2_qff_search_from_unmarked`, `theorem_2_qff_search_with_step2` |
| §3.2 Theorem 3: Qsampling (`main.tex:574–579`) | `theorem_3_qsampling`, `theorem_3_qsampling_lazy`, `theorem_3_qsampling_of_ge_eleven` |
| §3.3 Application: Slowly evolving Markov chains (Eq. (9), `main.tex:580–635`) | `slowlyEvolvingSchedule`, `slowly_evolving_markov_chain_sequence`, `slowly_evolving_markov_chain_sequence_small_weight`, `slowly_evolving_markov_chain_sequence_small_weight_last` |
| Non-vacuity witnesses | `witness_theorems_1_2_3_and_application`, `witness_small_weight_theorems` |

## Formalization Notes

During formalization of `arXiv:2209.04162v1`, four minor mathematical discrepancies and implicit standing conditions were identified in the compiled source (`main.tex`). Items 1–3 are witnessed by compiling counterexample theorems under standard Lean axioms, and item 4 records explicit standing domain, positivity, and stochasticity conditions; all headline conclusions (Theorems 1, 2, 3, and Section 3.3) are preserved:

1. **Interpolation parameter range and angle formula (`main.tex:324, 379, 619`, `arXiv:2209.04162v1`)**:
   - Line 324 writes $\cos \theta_i = \sqrt{(1 - s_i) / s_i}$, which exceeds $1$ for $s_i \in (0, 1/2)$ (witnessed by `Papers.arxiv_2209_04162.counterexample_line324_cos_formula` at $s = 1/4$). The correct normalization from Eq. (2) (`main.tex:167`) is $\cos \theta_i = \sqrt{(1 - s_i)(1 - \pi_g) / (1 - s_i(1 - \pi_g))}$ (`cos_interpAngle`).
   - Lines 379 and 619 set $s_i = (1 - \pi_g / \sin^2(i \pi / (2(r+1)))) / (1 - \pi_g)$. Whenever $\pi_g > \sin^2(\pi / (2(r+1)))$ (for example, $\pi_g = 1/2$ and $r = 11$), $s_1 < 0$ falls outside $[0, 1]$ (witnessed by `Papers.arxiv_2209_04162.counterexample_unmarked_param_neg`, and $i = 0$ divides by $0$).
   - **Repair**: Starting directly from $|\pi\rangle$ (at $\theta_0 = \arcsin\sqrt{\pi_g}$) with the uniform schedule $\theta_i = \theta_0 + i (\pi/2 - \theta_0) / (r + 1)$ (`repairedAngle`, `repairedParam`) guarantees $s_i \in (0, 1)$ for *every* $\pi_g \in (0, 1)$ while achieving an even larger cosine product (`cos_pi_div_le_repaired_cos_prod`). Companion theorems (`theorem_1_qpe_search_from_unmarked`, `theorem_1_qpe_search_with_step2`, `theorem_2_qff_search_from_unmarked`, `theorem_2_qff_search_with_step2`, `slowly_evolving_markov_chain_sequence_small_weight`, `slowly_evolving_markov_chain_sequence_small_weight_last`) also formalize the paper's $|\bar{\pi}\rangle$ schedule verbatim under the sharp validity condition $\pi_g \le \sin^2(\pi / (2(r+1)))$.

2. **Sharp step-count threshold for the `4/5` bound (`main.tex:481`, `arXiv:2209.04162v1`)**:
   - Line 481 states that $\cos^{2(r+1)}(\pi / (2(r+1))) > 4/5$ holds for $r \ge 10$. However, at $r = 10$, $\cos^{22}(\pi / 22) \approx 0.798456 < 4/5$ (witnessed by `Papers.arxiv_2209_04162.counterexample_r10_lt_four_fifths`).
   - **Repair**: The sharp integer threshold is $r \ge 11$, where $\cos^{24}(\pi / 24) \approx 0.813665 > 4/5$ (`cos_pow_eleven_gt_four_fifths`, `cos_pow_ge_eleven_gt_four_fifths`), used in `theorem_1_qpe_search_of_ge_eleven`, `theorem_2_qff_search_of_ge_eleven`, and `theorem_3_qsampling_of_ge_eleven`.

3. **Ancilla projection inequality in Algorithm 1 (`main.tex:339`, `arXiv:2209.04162v1`)**:
   - Line 339 asserts that inserting an intermediate projection $\Pi_{0^\tau}$ on a single reused, unmeasured phase-estimation register $\mathrm{Reg}_3$ between consecutive QPE unitaries cannot increase the $\mathrm{Reg}_1 = |g\rangle$ measurement probability. Because intermediate interference between orthogonal $\mathrm{Reg}_3$ branches can be destructive, inserting $\Pi_{0^\tau}$ can strictly *increase* the target probability: on the 2-state complete graph `k2Chain` with $s_1 = s_2 = 24/25$ and $\tau = 1$, the unprojected probability is $16850/62500 = 0.2696 < 70925/250000 = 0.2837$, witnessed by `Papers.arxiv_2209_04162.counterexample_line339_shared_reg3`.
   - **Repair**: Using $r$ fresh $\tau$-qubit ancilla registers (`alg1MultiRegUnitary`, $r \tau$ ancillas — still $\Theta(\log(\varepsilon^{-1}) + \log\sqrt{HT})$ for fixed $r$), or equivalently measuring and post-selecting $\mathrm{Reg}_3 = |0^\tau\rangle$ after each step (`qpeChainProj` / `theorem_1_qpe_search_postselect`, $\tau$ ancillas), makes the inequality exact (`norm_projFirst_qpeChainProj_le_alg1`) and yields Theorem 1 cleanly.

4. **Standing domain, positivity, and stochasticity conditions (`main.tex:138–140, 157–159, 252, 322, 589–592`, `arXiv:2209.04162v1`)**:
   - Lines 138–140 assume $P$ is a lazy walk so its eigenvalues lie in $[0, 1]$ (giving `IsPositiveSemidefinite P π` for $D(P)$ and $D(P(s))$), and single-vertex search (`main.tex:157–159, 322`) implicitly requires $|V| \ge 2$ (`[Nontrivial V]`) so $|\bar{\pi}\rangle$ is well-defined with $0 < \pi_g < 1$. Theorems 1, 2, and 3 take `IsPositiveSemidefinite P π` and `[Nontrivial V]` explicitly, while lazy-walk companions (`theorem_1_qpe_search_lazy`, `theorem_2_qff_search_lazy`, `theorem_3_qsampling_lazy`) deduce positivity automatically via `isPositiveSemidefinite_lazy` on `P.lazy`.
   - Lines 252 and 589–592 define the sequential auxiliary transition matrix $Q$ with $q_{i, i+1} = 1$ for $1 \le i \le r - 1$ and $0$ otherwise, leaving row $r$ zero. Adding a self-loop at the final index `r - 1` (`sequentialWalk`) ensures every row sums to $1$ so `Q` is a valid stochastic Markov chain.
