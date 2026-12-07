# Formalization of `arXiv:2208.09995v1` — *A Necessary and Sufficient Condition for Complete phase synchronization of high-dimensional nonidentical Kuramoto oscillators*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of all definitions,
preliminary lemmas, main synchronization theorems, corollaries, remarks, and concrete five-oscillator
directed-cycle examples from `arXiv:2208.09995v1`, proved unconditionally in Lean with standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems and zero
open-conjecture hypotheses.

## Source & Attribution

- **Title**: *A Necessary and Sufficient Condition for Complete phase synchronization of high-dimensional nonidentical Kuramoto oscillators*
- **Authors**: Yushi Shi, Ting Li, and Jiandong Zhu (School of Mathematical Sciences, Nanjing Normal University)
- **Source**: https://arxiv.org/abs/2208.09995 (`arXiv:2208.09995v1`, 2022-08-21; LaTeX source `Shi_Zhu_820.tex`)
- **Copyright**: Copyright © 2022 Yushi Shi, Ting Li, and Jiandong Zhu, retained under the Creative Commons Attribution 4.0 International license
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is licensed "as-is" and "as-available", without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2208_09995.lean` and `Papers/arxiv_2208_09995/*.lean`) and companion documentation (`README.md`) are an AI-generated formal mathematical adaptation translating and verifying the definitions, statements, proofs, and concrete oscillator examples of `arXiv:2208.09995v1` in Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope & Carriers

- **Carriers**: Oscillators evolve on genuine Euclidean spaces `EuclideanSpace ℝ (Fin n)` with skew-symmetric frequency matrices `Ω i : Matrix (Fin n) (Fin n) ℝ` acting via `Matrix.toEuclideanLin`, genuine Fréchet/right-hand ODE derivatives (`HasDerivAt`, `HasDerivWithinAt`), extended-real Dini derivatives (`Real.upperRightDini`), and weighted directed communication graphs (`Matrix.supportDigraph`, `Matrix.IsStronglyConnected`, `Matrix.outLaplacian`). All declarations in `Papers/arxiv_2208_09995/` reside strictly inside `namespace Papers.arxiv_2208_09995`.
- **Scope**: Every formalizable compiled definition, lemma, proposition, theorem, corollary, remark, and concrete $n = 3, 4, 5$ simulation family in Sections 1–4 of `Shi_Zhu_820.tex` is formalized and proved, including global two-sided existence, uniqueness, and unit-sphere invariance of the nonlinear ODE flows. Numerical trajectory plots (Figures 1–9) are validated analytically through exact subspace rank calculations, global trajectory existence, impossibility proofs ($n = 3$ and printed $n = 5$), and asymptotic phase-synchronization and coordinate-decay theorems ($n = 4$ and repaired $n = 5$).

## Mathematical Overview

1. **Models, Norm Conservation & Frequency Agreement Subspace $W$ (`Defs.lean`, `FreqSubspace.lean`)**:
   - Formalizes the classical Kuramoto model (Eq. 1), general Euclidean Lohe/Kuramoto model (Eq. 2) with norm conservation `‖r t i‖ = ‖r 0 i‖` and radial normalization to the unit sphere, the unit-sphere nonidentical Kuramoto model (Eq. 3), complete phase synchronization (Def. 2), and the exact $n = 2$ planar equivalence between classical phase trajectories and unit-circle solutions.
   - Defines the frequency agreement subspace
     $$W = \bigcap_{l=1}^n \{\xi \in \mathbb{R}^n \mid \Omega_1^l \xi = \cdots = \Omega_m^l \xi\} = \bigcap_{l=1}^n \bigcap_{i=2}^m \ker(\Omega_i^l - \Omega_1^l)$$
     (`Papers.arxiv_2208_09995.freqSyncSubspace`) and proves Lemma 4's finite Krylov-type ($0 \le s < n$) and infinite ($s \in \mathbb{N}$) intersections via the Cayley–Hamilton theorem, together with the structural characterizations of Remarks 1–4 (planar $n = 2$ collapse to identical frequencies, identical/proportional/commuting families, odd-dimensional skew-symmetric determinant vanishing, and Markdahl's common-kernel special case).
2. **Weighted Digraph Laplacians & Perron–Frobenius Spectral Theory (`DigraphLaplacian.lean`)**:
   - Proves Lemma 2 (the Perron–Frobenius theorem for nonnegative strongly connected matrices: existence and algebraic simplicity of the spectral radius $\rho(A)$ and strict sign uniformity of all $\rho(A)$-eigenvectors) and Lemma 3 (algebraic simplicity of the zero eigenvalue and existence/scalar uniqueness of a strictly positive left eigenvector $\beta^{\mathrm{T}} L = 0$ for the out-Laplacian $L$ of a strongly connected weighted digraph), together with nontrivial `Fin 3` (`unbalancedCycle3`) and boundary `Fin 1` witnesses.
3. **Positive Limit Sets, LaSalle's Invariance Principle & Global Flows (`LimitSets.lean`, `KuramotoFlow.lean`)**:
   - Establishes local Lipschitz ODE uniqueness, positive limit set nonemptiness, compactness, two-sided invariance, and set approach (Lemma 1), LaSalle's invariance principle on compact positively invariant sets (Proposition 1), the active-index Dini right-derivative and monotonicity criterion for finite pointwise minima, and global two-sided existence, uniqueness, and sphere/subspace invariance for both the unit-sphere and augmented Kuramoto systems.
4. **Necessary & Sufficient Conditions for Synchronization (`Synchronization.lean`)**:
   - Proves **Theorem 1** (`Papers.arxiv_2208_09995.rank_pos_and_ne_bot_of_hasCompletePhaseSync`) and **Corollaries 1–3** (impossibility when $W = \{0\}$, when $\det(\Omega_i - \Omega_j) \neq 0$, or when $n = 2$ with nonidentical skew-symmetric frequencies, plus common natural frequency for synchronized classical Kuramoto oscillators).
   - Proves **Theorem 2** via LaSalle's theorem on the compact positively invariant trapping set $C_\varepsilon$ using the positive Laplacian left-eigenvector Lyapunov function $V(r, \eta) = -\sum_{i=1}^m \beta_i \langle \eta, r_i \rangle$: for strongly connected weighted digraphs and coupling $k > 0$, initial states in any open hemisphere $\{x \in S^{n-1} \mid \langle p, x \rangle > 0\}$ ($p \in W$) achieve complete phase synchronization and approach $W$ as $t \to +\infty$.
   - Combines Theorem 1, Theorem 2, and global flow existence to prove **Corollary 4**: existence of an open unit semisphere $S$ from which all trajectories synchronize holds if and only if $\dim(W) > 0$.
5. **Five-Oscillator Directed-Cycle Examples & Discrepancy Analysis (`OscillatorExamples.lean`, `Simulations.lean`)**:
   - Verifies the five-oscillator directed cycle (`\label{eq401}`, lines 445–451) and the three concrete nonidentical skew-symmetric families in dimensions $n = 3, 4, 5$: impossibility of synchronization and full rank `3` of the stacked difference matrix $\bigl[\begin{smallmatrix}\Omega_2 - \Omega_1 \\ \Omega_3 - \Omega_1\end{smallmatrix}\bigr]$ for $n = 3$ ($W = \{0\}$); complete phase synchronization, attraction to the two-dimensional subspace $W = \mathrm{span}\{(0,1,-1,0)^{\mathrm{T}}, (1,0,0,-1)^{\mathrm{T}}\}$, and coordinate-sum decay $r_{i,1}(t) + r_{i,4}(t) \to 0$, $r_{i,2}(t) + r_{i,3}(t) \to 0$ for $n = 4$ (instantiated on explicit non-synchronized off-$W$ initial states); and both the printed sign-swapped $\Omega_5$ counterexample ($W = \{0\}$) and repaired $n = 5$ synchronization with decay of the first three coordinates to zero.

## Source-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_2208_09995`:

| Source Item (`Shi_Zhu_820.tex`, `arXiv:2208.09995v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1, Eqs. (1)–(3) & norm conservation (lines 97–114) | `Defs.lean`, `FreqSubspace.lean`, `KuramotoFlow.lean` | `classicalKuramotoField`, `kuramotoGeneralField`, `norm_eq_of_isKuramotoGeneralSolution`, `isKuramotoSphereSolution_inv_norm_smul`, `kuramotoSphereField`, `existsUnique_isODESolution_kuramotoSphereField` |
| Sec. 2, Eq. (4) & Def. 1 (lines 126–145) | `Defs.lean` | `positiveLimitSet`, `ApproachesSet`, `IsODESolution`, `IsForwardODESolution`, `IsInvariantSet`, `IsPosInvariantSet`, `largestInvariantSetIn` |
| Sec. 2, Lemma 1 (`\label{lem1}`, lines 147–150) | `LimitSets.lean` | `positiveLimitSet_compact_invariant_of_closure_subset`, `positiveLimitSet_compact_invariant_univ`, `not_isInvariantSet_positiveLimitSet_open_domain` |
| Sec. 2, Prop. 1 (`\label{prop1}`, LaSalle's Theorem, lines 151–155) | `LimitSets.lean` | `approachesSet_largestInvariantSetIn_of_lasalle` |
| Sec. 2, Lemma 2 (`\label{lemma2000}`, Perron–Frobenius, lines 176–179) | `DigraphLaplacian.lean` | `exists_perron_eigenvalue_of_isStronglyConnected`, `unbalancedCycle3_perron_eigenvalue_witness` |
| Sec. 2, Lemma 3 (`\label{lemma201}`, digraph Laplacian, lines 181–187) | `DigraphLaplacian.lean` | `outLaplacian_simple_zero_and_pos_leftEigenvector`, `exists_pos_vecMul_outLaplacian_eq_zero`, `unbalancedCycle3_outLaplacian_pos_leftEigenvector` |
| Sec. 2, Def. 2 & $n = 2$ reduction (lines 211–229) | `Defs.lean`, `FreqSubspace.lean` | `HasCompletePhaseSync`, `planarSkewMatrix`, `circlePhaseVec`, `isClassicalKuramotoSolution_iff_isKuramotoSphereSolution` |
| Sec. 3, Thm. 1 (`\label{thm1}`, lines 246–258) | `Defs.lean`, `Synchronization.lean` | `freqSyncSubspace`, `freqSyncSubspace_eq_iInf_ker_sub_zero`, `rank_pos_and_ne_bot_of_hasCompletePhaseSync` |
| Sec. 3, Cors. 1–3 (`\label{cor1}`, lines 269–294) | `Synchronization.lean` | `not_exists_hasCompletePhaseSync_of_freqSyncSubspace_eq_bot`, `not_exists_hasCompletePhaseSync_of_exists_det_sub_ne_zero`, `not_exists_hasCompletePhaseSync_fin_two_of_ne` |
| Sec. 3, Lemma 4 (`\label{lem5}`, lines 295–319) | `FreqSubspace.lean` | `freqSyncSubspace_eq_iInf_range_ker_mul_pow`, `freqSyncSubspace_eq_iInf_nat_ker_mul_pow` |
| Sec. 3, Remarks 1–4 | `FreqSubspace.lean`, `Synchronization.lean` | `rank_freqSyncSubspace_two_pos_iff`, `eq_of_isClassicalKuramotoSolution_of_hasCompletePhaseSync`, `freqSyncSubspace_eq_top_of_forall_eq`, `freqSyncSubspace_eq_ker_of_smul`, `freqSyncSubspace_eq_iInf_ker_of_commute`, `rank_freqSyncSubspace_pos_iff_det_eq_zero_of_smul`, `det_eq_zero_of_odd_of_skewSymm`, `freqSyncSubspace_ne_bot_of_span_eq_iInf_ker` |
| Sec. 3, Thm. 2 (`\label{thm2}`, `\label{eqn007}`–`\label{eqna6}`, lines 334–415) | `Synchronization.lean` | `kuramotoTrappingSet`, `isPosInvariantSet_kuramotoTrappingSet`, `kuramotoLyapunov`, `hasCompletePhaseSync_and_approaches_freqSyncSubspace`, `existsUnique_hasCompletePhaseSync_of_exists_inner_pos` |
| Sec. 3, Cor. 4 (`\label{cor4}`, lines 418–422) | `Synchronization.lean` | `exists_unitSemisphere_forall_hasCompletePhaseSync_iff_rank_pos` |
| Sec. 4, 5-cycle & $n = 3, 4, 5$ examples (`\label{eqn017}`, lines 440–641) | `OscillatorExamples.lean`, `Simulations.lean` | `directedCycle5`, `rank_sim3Omega_stacked_diff`, `not_exists_hasCompletePhaseSync_sim3Omega`, `sim4Omega_hasCompletePhaseSync_and_coord_sum_tendsto_zero`, `existsUnique_sim4Init_hasCompletePhaseSync`, `freqSyncSubspace_sim5OmegaPrinted_eq_bot`, `sim5Omega_hasCompletePhaseSync_and_first_three_tendsto_zero`, `existsUnique_sim5Init_hasCompletePhaseSync` |

## Formalization Notes

All main results of `arXiv:2208.09995v1` (Theorem 1, Corollaries 1–3, Lemma 4, Theorem 2, Corollary 4, Remarks 1–4, and the $n = 3, 4$ simulation examples) hold as stated. Two minor compiled-source statement discrepancies in `Shi_Zhu_820.tex` (`arXiv:2208.09995v1`) are accompanied by Lean counterexamples and repaired theorems under standard Lean axioms:

1. **Boundary condition on proper open domains $D \subsetneq \mathbb{R}^n$ in Lemma 1 (`\label{lem1}`, `Shi_Zhu_820.tex:147-150`, `arXiv:2208.09995v1`)**:
   For a locally Lipschitz autonomous system $\dot{x} = f(x)$ on an open domain $D \subseteq \mathbb{R}^n$, Lemma 1 (reproducing Lemma 4.1 of H. K. Khalil, *Nonlinear Systems*, 3rd ed., 2002) states that if a forward solution $x(t)$ is bounded and satisfies $x(t) \in D$ for all $t \ge 0$, then its positive limit set $L^+$ is a nonempty, compact, invariant set with respect to $\dot{x} = f(x)$ on $D$. When $D$ is a proper open subset of $\mathbb{R}^n$, boundedness and $x(t) \in D$ ($t \ge 0$) allow $x(t)$ to approach $\partial D$, so $L^+$ need not lie in $D$; adding precompact containment $\overline{\{x(t) : t \ge 0\}} \subseteq D$ resolves this. None of the paper's downstream results are affected: Proposition 1 assumes a compact positively invariant set $C \subseteq D$, and Theorem 1 operates on $D = \mathbb{R}^{mn}$.
   - **Counterexample**: `Papers.arxiv_2208_09995.not_isInvariantSet_positiveLimitSet_open_domain` (`Papers/arxiv_2208_09995/LimitSets.lean`) on the open connected domain $D = (0, 2) \subset \mathbb{R}^1$ with $f(x) = -x$ and $x(t) = e^{-t} e_0$, yielding $L^+ = \{0\} \nsubseteq D$ and `¬ IsInvariantSet D f (positiveLimitSet x)`.
   - **Repaired theorems**: `Papers.arxiv_2208_09995.positiveLimitSet_compact_invariant_of_closure_subset` (adding `closure (x '' Set.Ici 0) ⊆ D` on proper spaces), `Papers.arxiv_2208_09995.positiveLimitSet_compact_invariant_of_isCompact_closure` (on arbitrary normed spaces), and `Papers.arxiv_2208_09995.positiveLimitSet_compact_invariant_univ` (unconditional on $D = \mathbb{R}^n$).
2. **Sign swap in the lower-right $2 \times 2$ block of $\Omega_5$ in the five-dimensional example (`\label{eqn017}`, `Shi_Zhu_820.tex:580-616`, `arXiv:2208.09995v1`)**:
   In the five-dimensional five-oscillator simulation example, the bottom-right $2 \times 2$ block (rows and columns $4, 5$) of $\Omega_1, \Omega_2, \Omega_3, \Omega_4$ is $\bigl[\begin{smallmatrix} 0 & 2 \\ -2 & 0 \end{smallmatrix}\bigr]$, whereas in $\Omega_5$ (`Shi_Zhu_820.tex:609-610`) the signs are transposed as $\bigl[\begin{smallmatrix} 0 & -2 \\ 2 & 0 \end{smallmatrix}\bigr]$. Equation (17) then states $W = \mathrm{span}\{[0,0,0,1,0]^{\mathrm{T}}, [0,0,0,0,1]^{\mathrm{T}}\}$ and applies Theorem 2. With the printed signs in $\Omega_5$, $(\Omega_5 - \Omega_1) e_4 = 4 e_5 \neq 0$ and $(\Omega_5 - \Omega_1) e_5 = -4 e_4 \neq 0$, so $W = \{0\}$ rather than $\mathrm{span}\{e_4, e_5\}$. Aligning the bottom-right $2 \times 2$ block of $\Omega_5$ with $\bigl[\begin{smallmatrix} 0 & 2 \\ -2 & 0 \end{smallmatrix}\bigr]$ (matching $\Omega_1, \ldots, \Omega_4$) restores Equation (17) and all subsequent synchronization conclusions for the five-dimensional system.
   - **Counterexample**: `Papers.arxiv_2208_09995.sim5OmegaPrinted` (`OscillatorExamples.lean`, `Simulations.lean`) encodes the verbatim printed matrices and proves `Papers.arxiv_2208_09995.single_three_notMem_freqSyncSubspace_sim5OmegaPrinted`, `Papers.arxiv_2208_09995.single_four_notMem_freqSyncSubspace_sim5OmegaPrinted`, `Papers.arxiv_2208_09995.freqSyncSubspace_sim5OmegaPrinted_eq_bot`, `Papers.arxiv_2208_09995.freqSyncSubspace_sim5OmegaPrinted_ne_span`, and `Papers.arxiv_2208_09995.not_exists_hasCompletePhaseSync_sim5OmegaPrinted`.
   - **Repaired theorems**: `Papers.arxiv_2208_09995.sim5Omega` aligns the bottom-right $2 \times 2$ block of $\Omega_5$ with $\Omega_1, \ldots, \Omega_4$, and `Papers.arxiv_2208_09995.freqSyncSubspace_sim5Omega_eq_span`, `Papers.arxiv_2208_09995.rank_freqSyncSubspace_sim5Omega`, `Papers.arxiv_2208_09995.sim5Omega_hasCompletePhaseSync_and_first_three_tendsto_zero`, and `Papers.arxiv_2208_09995.existsUnique_sim5Init_hasCompletePhaseSync` establish $W = \mathrm{span}\{e_4, e_5\}$, complete phase synchronization on the five-oscillator directed cycle, and asymptotic decay of the first three state coordinates to zero.

## Module Breakdown

| Module | Description | Lines |
| :--- | :--- | ---: |
| `Papers/arxiv_2208_09995/Defs.lean` | Autonomous ODEs, Kuramoto models, planar $n = 2$ maps, unit semispheres, and subspace $W$ | 555 |
| `Papers/arxiv_2208_09995/FreqSubspace.lean` | Norm conservation, radial scaling, planar $n = 2$ equivalence, Lemma 4 (Cayley–Hamilton), Remarks 1–4 | 503 |
| `Papers/arxiv_2208_09995/DigraphLaplacian.lean` | Weighted digraph Laplacians, Perron–Frobenius (Lemma 2), positive left eigenvectors (Lemma 3) | 529 |
| `Papers/arxiv_2208_09995/LimitSets.lean` | Local Lipschitz uniqueness, Lemma 1 + open-domain counterexample, LaSalle (Prop. 1), Dini minima | 641 |
| `Papers/arxiv_2208_09995/KuramotoFlow.lean` | Smoothness, local Lipschitz regularity, norm conservation, and global two-sided Kuramoto flows | 383 |
| `Papers/arxiv_2208_09995/OscillatorExamples.lean` | Directed 5-cycle and $n = 3, 4, 5$ skew-symmetric frequency families, $W$ subspaces, printed $\Omega_5$ counterexample | 892 |
| `Papers/arxiv_2208_09995/Synchronization.lean` | Theorem 1, Corollaries 1–3, Remark 1, trapping set $C_\varepsilon$, Lyapunov analysis, Theorem 2, Corollary 4 | 709 |
| `Papers/arxiv_2208_09995/Simulations.lean` | Dynamical synchronization/impossibility theorems and non-vacuity trajectory witnesses for $n = 3, 4, 5$ | 422 |
| `Papers/arxiv_2208_09995.lean` | Root paper umbrella | 149 |
| **Total** | | **4,783** |
