# Formalization of `arXiv:2210.08420v1` (*A convergence time of Grover walk on regular graph to stationary state*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *A convergence time of Grover walk on regular graph to stationary state*
- **Author(s)**: Ayaka Ishikawa, Sho Kubota, Etsuo Segawa
- **arXiv Version**: [`arXiv:2210.08420v1`](https://arxiv.org/abs/2210.08420) (`quant-ph`, `math.CO`, `2022-10-15`; source in `main.tex`)
- **Umbrella Module**: `Papers.arxiv_2210_08420` ([`Papers/arxiv_2210_08420.lean`](Papers/arxiv_2210_08420/))

## Formalization Notes

Source preprint: Ayaka Ishikawa, Sho Kubota, and Etsuo Segawa, *"A convergence time of Grover walk on regular graph to stationary state"*, `arXiv:2210.08420v1` (`main.tex`).

### Note

#### 1. Missing Ceiling and Threshold Term `θ` in Theorem 3.1 Upper Bound

1. **Source location**: `main.tex` (`arXiv:2210.08420v1`), Section 3, Theorem 3.1, line 303 (and proof summary on line 404).
2. **Mathematical explanation**: From the two-sided total variance estimate
   `((κ - 1) / (κ + 1))^t κ |V| < d_t < ((κ - 1) / (κ + 1))^t 2 κ |V|` (line 404),
   solving `((κ - 1) / (κ + 1))^t 2 κ |V| ≤ e^{-θ}` for `t ∈ ℕ` gives
   `t ≥ (log(2 κ |V|) + θ) / log((κ + 1) / (κ - 1))`.
   Because `t_*(θ) = min {t ∈ ℕ : d_t < e^{-θ}}` is a natural number and the threshold condition `d_t < e^{-θ}` depends on `θ ≥ 0`, the upper bound in Theorem 3.1 requires both the ceiling operator `⌈·⌉` and the `+ θ` term in the numerator:
   `t_*(θ) ≤ ⌈ (log(2 κ N) + θ) / log((κ + 1) / (κ - 1)) ⌉`.
   On the triangle graph `C_3` (`κ = 2`, `N = 3`), `d_t = (1/3)^t (2 - (1/3)^t) · 6`. At `θ = 0`, `d_2 = 34/27 > 1` and `d_3 = 106/243 < 1`, so `t_*(0) = 3 > log(12) / log(3) ≈ 2.262`, giving a counterexample to the unceiled upper bound even when `θ = 0`. At `θ = 1`, `d_3 = 106/243 > e^{-1}` and `d_4 = 322/2187 < 1/3 < e^{-1}`, so `t_*(1) = 4 > 3 = ⌈ log(12) / log(3) ⌉`, giving a counterexample to the `θ`-independent ceiled bound.
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2210_08420.erratum_main_upper_bound_counterexample` in [`WitnessesAndErrata.lean`](Papers/arxiv_2210_08420/WitnessesAndErrata.lean): proves on `C_3` that `Real.log (2 * 2 * 3) / Real.log 3 < t_*(0)` and `Nat.ceil (Real.log (2 * 2 * 3) / Real.log 3) < t_*(1)`, while the repaired ceiling bound holds for both `θ = 0` (`3 ≤ 3`) and `θ = 1` (`4 ≤ 4`).
4. **Amended statements**:
   - `Papers.arxiv_2210_08420.convergenceTime_le_ceil`,
   - `Papers.arxiv_2210_08420.convergenceTime_lt_add_one`,
   - `Papers.arxiv_2210_08420.main_theorem`, and
   - `Papers.arxiv_2210_08420.main_theorem_ofSimpleGraph` in [`ConvergenceBounds.lean`](Papers/arxiv_2210_08420/ConvergenceBounds.lean).

#### 2. Matrix Entry Condition for the Arc-Reversal Shift Operator `S`

1. **Source location**: `main.tex` (`arXiv:2210.08420v1`), Section 4, line 348.
2. **Mathematical explanation**: On line 347, the shift operator `S : ℂ^A → ℂ^A` is defined by `(S ψ)(a) = ψ(\bar{a})`, which has matrix entries `(S)_{a,b} = 1` if `b = \bar{a}` and `0` otherwise. Line 348 writes `(S)_{a,b} = 1` if `t(b) = o(a)` and `0` otherwise. While `b = \bar{a}` implies `t(b) = t(\bar{a}) = o(a)`, the converse fails whenever `o(a)` has degree `\ge 2`: any incoming arc `b` into `o(a)` other than `\bar{a}` satisfies `t(b) = o(a)` yet `b ≠ \bar{a}`. Defining `(S')_{a,b} = \mathbf{1}_{t(b) = o(a)}` violates `S^2 = I_A` and `E_{PON} = S(2K^*K - I_A)`.
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2210_08420.erratum_shiftMatrix_entry_counterexample` in [`WitnessesAndErrata.lean`](Papers/arxiv_2210_08420/WitnessesAndErrata.lean): exhibits darts `a = (0 → 1)`, `b = (2 → 0)`, and `c = (1 → 2)` in `C_3` where `t(b) = 0 = o(a)`, yet `b ≠ \bar{a}`, `(S)_{a,b} = 0 ≠ 1 = (S')_{a,b}`, and `((S')^2)_{a,c} = 1 ≠ 0`.
4. **Amended statements**:
   - `Papers.arxiv_2210_08420.shiftMatrix`, `shiftMatrix_apply`, `shiftMatrix_mulVec`, and `shiftMatrix_mul_self` (`S * S = 1`) in [`OperatorIntertwining.lean`](Papers/arxiv_2210_08420/OperatorIntertwining.lean).

#### 3. Regularity Degree of the Complete Graph `K_N` in Remark 4.1

1. **Source location**: `main.tex` (`arXiv:2210.08420v1`), Section 4, Remark 4.1, line 408.
2. **Mathematical explanation**: Remark 4.1 describes the complete graph on `N` vertices as "the `N(N - 1)/2`-regular graph, i.e., the complete graph", substituting the total number of undirected edges `N(N - 1)/2` for the common vertex degree `N - 1`. In a simple graph on `N` vertices, every vertex has at most `N - 1` neighbors, and `K_N` is `(N - 1)`-regular; for `N ≥ 3`, `N - 1 < N(N - 1)/2`.
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2210_08420.erratum_completeGraph_regularity_counterexample` in [`WitnessesAndErrata.lean`](Papers/arxiv_2210_08420/WitnessesAndErrata.lean): proves that `(⊤ : SimpleGraph (Fin 4))` is `3`-regular and not `(4 * 3 / 2)`-regular (`6`-regular).
4. **Amended statements**:
   - `Papers.arxiv_2210_08420.completeGraph_convergenceTime_isBigO` and `Papers.arxiv_2210_08420.circulantGraph_eq_top_of_half_le` in [`CirculantAsymptotics.lean`](Papers/arxiv_2210_08420/CirculantAsymptotics.lean), establishing the `O(N \log N)` convergence bound using the true degree `κ = N - 1`.

## Source & Attribution

- **Source Work**: Ayaka Ishikawa, Sho Kubota, and Etsuo Segawa, *"A convergence time of Grover walk on regular graph to stationary state"*, [`arXiv:2210.08420v1`](https://arxiv.org/abs/2210.08420) (`2022-10-15`, source files in the source archive).
- **Copyright**: Copyright © 2022 Ayaka Ishikawa, Sho Kubota, and Etsuo Segawa (retained by the original authors/copyright holders under the source license; no separate copyright line appears in `main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**), [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) (full legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Both the source preprint and this adapted Lean 4 formalization are provided without warranties or representations of any kind (see Section 5 of the [`CC BY 4.0 legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2210_08420.lean` and `Papers/arxiv_2210_08420/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint by translating its definitions, operator reductions, spectral proofs, asymptotic estimates, and theorems into Lean 4, including three statement clarifications documented in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with Ayaka Ishikawa, Sho Kubota, Etsuo Segawa, or any copyright holder is implied.

## Scope

This formalization is verified in Lean 4 (`v4.36.0`, `module` system) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms. Every declaration is isolated inside `namespace Papers.arxiv_2210_08420`. It formalizes all mathematical definitions, operator identities, spectral decompositions, explicit iteration formulas, quantum total variance estimates, convergence-time bounds, circulant graph asymptotic estimates, and monotonicity remarks in `arXiv:2210.08420v1`.

- **Reused canonical mathematical carriers**:
  - `TauCeti` (`TauCeti.SerreGraph`, `TauCeti.SerreGraph.dist`, `TauCeti.SerreGraph.rose`, `SimpleGraph.toSerreGraph` from `TauCeti.Combinatorics.Graph.Serre.{Basic,Dist}`).
  - `Mathlib` (`SimpleGraph`, `SimpleGraph.Dart`, `SimpleGraph.cycleGraph`, `SimpleGraph.circulantGraph`, Hermitian matrix spectral theorem, real logarithms, filters, `Asymptotics.IsBigO`).
- **Statement clarifications (`## Formalization Notes`)**: Three minor discrepancies in `arXiv:2210.08420v1`—the missing ceiling and `+θ` term in the upper bound of Theorem 3.1 (line 303), the index condition `t(b) = o(a)` vs `b = \bar{a}` in the matrix entry description of the shift operator `S` (line 348), and the regularity degree `N(N - 1)/2` vs `N - 1` of the complete graph `K_N` in Remark 4.1 (line 408)—are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Inventory

| Module | Lines | Scope |
|:--- | ---: |:--- |
| [`Papers.arxiv_2210_08420`](Papers/arxiv_2210_08420/) | 157 | Umbrella module re-exporting all formalization submodules |
| [`TailedGraph.lean`](Papers/arxiv_2210_08420/TailedGraph.lean) | 523 | Arc finsets, vertex degrees, regularity, connectedness, `SimpleGraph` bridges, tailed graph `tailedGraph`, core/tail degrees, and `coreDist` metric on `TauCeti.SerreGraph` |
| [`QuantumTotalVar.lean`](Papers/arxiv_2210_08420/QuantumTotalVar.lean) | 207 | Comfortability `comfortability`, quantum total variance `quantumTotalVar`, and Appendix A identity `quantumTotalVar_eq` (Eq. (2.3)) |
| [`GroverDynamics.lean`](Papers/arxiv_2210_08420/GroverDynamics.lean) | 583 | Grover matrix `groverMatrix`, total unitary evolution `timeEvol`, incoming-tail initial state `\Psi_0` (Eq. (2.1)), restriction `\chi`, constant inflow `\rho`, truncated operator `E_{PON}`, internal state `\psi_t` (Eq. (2.2)), and relative measures `\mu_t` |
| [`OperatorIntertwining.lean`](Papers/arxiv_2210_08420/OperatorIntertwining.lean) | 496 | Operators `M, K, S, E_{PON}`, algebraic identities Eq. (4.4)–Eq. (4.7), block intertwiner `L`, reduced operator `E_{GON}`, and intertwining relation `E_{PON} L = L E_{GON}` (Eq. (4.8)) |
| [`SpectralEvolution.lean`](Papers/arxiv_2210_08420/SpectralEvolution.lean) | 731 | Spectral decomposition (Eq. (4.9)), Perron–Frobenius simplicity (Eq. (4.10)), `2 \times 2` mode projections `Q_1, Q_2`, Remark 4.2 cancellation, and Theorem 4.1 (`internalState_eq`, Eq. (4.14)) |
| [`StationaryVariance.lean`](Papers/arxiv_2210_08420/StationaryVariance.lean) | 313 | Stationary state `\psi_\infty`, stationary measure `\mu_\infty`, fixed-point uniqueness, limits, exact total variance `d_t` (Eq. (4.15)), and two-sided strict bounds |
| [`ConvergenceBounds.lean`](Papers/arxiv_2210_08420/ConvergenceBounds.lean) | 437 | Total variance distance `totalVarDist`, convergence time `convergenceTime`, Theorem 3.1 (`main_theorem`, `main_theorem_ofSimpleGraph`), and Remark 4.1 strict monotonicity in `\kappa \ge 2` |
| [`CirculantAsymptotics.lean`](Papers/arxiv_2210_08420/CirculantAsymptotics.lean) | 588 | Circulant graphs `circulantGraph` via `SimpleGraph.circulantGraph`, regularity and connectedness, `O(\log N)` and `O(N \log N)` Table 1 bounds, and `O(N^\alpha \log N)` Corollary 3.1 |
| [`WitnessesAndErrata.lean`](Papers/arxiv_2210_08420/WitnessesAndErrata.lean) | 248 | Intended-domain witnesses (`C_3`, `\Gamma^2(7)`, and `TauCeti.SerreGraph.rose Bool`) and compiling counterexamples for Formalization notes 1–3 |

## Source-to-Lean Correspondence

| Source Location (`main.tex`) | Mathematical Content | Lean Declarations (`Papers.arxiv_2210_08420.*`) |
|:--- |:--- |:--- |
| Section 2.1 (L109–173) | Symmetric digraphs `G = (V, A)`, degrees `d(u)`, connectedness, tailed graph `\tilde{G} = (\tilde{V}, \tilde{A})`, core and tail degrees `\tilde{d}(u) = d(u) + 1` and `\tilde{d}(u, n + 1) = 2`, core distance | `inArcs`, `degree`, `IsRegular`, `degree_toSerreGraph`, `connected_toSerreGraph_iff`, `card_arcs_eq_card_vertices_mul`, `tailedGraph`, `tailedDegree_core`, `tailedDegree_tail`, `coreDist`, `coreDist_eq_dist` |
| Section 2.2 (L175–253, Eq. (2.1)) | Total evolution `U` on `\mathbb{C}^{\tilde{A}}`, local Grover scattering `\mathrm{Gr}(\tilde{d}(u))`, free dynamics on tails, incoming-tail initial state `\Psi_0` | `groverMatrix`, `groverMatrix_mul_self`, `timeEvol`, `timeEvol_eq_groverMatrix_mulVec`, `timeEvol_tail_in`, `timeEvol_tail_out`, `initialState`, `tailedState` |
| Section 2.3 (L256–290, Eq. (2.2), Eq. (2.3)) | Restriction `\chi`, adjoint `\chi^*`, constant inflow `\rho = \frac{2}{\kappa + 1}`, truncated evolution `E_{PON} = \chi U \chi^*`, recurrence `\psi_{t+1} = E_{PON}\psi_t + \rho`, relative measures `\mu_t`, comfortability `\mathcal{E}_\mu`, quantum total variance `\|\mu - \nu\|_{QTV}` | `restrictInternal`, `extendInternal`, `inflowStep_tailedState`, `eponOp`, `internalState`, `internalState_succ`, `relMeasure`, `comfortability`, `quantumTotalVar`, `quantumTotalVar_eq` |
| Section 3 (L292–305, Theorem 3.1) | Total variance distance `d_t = \|\mu_t - \mu_\infty\|_{QTV}`, convergence time `t_*(\theta) = \min\{t \in \mathbb{N} \mid d_t < e^{-\theta}\}`, two-sided estimate for `t_*(\theta)` | `totalVarDist`, `convergenceTime`, `convergenceLowerBound`, `convergenceUpperReal`, `main_theorem`, `main_theorem_ofSimpleGraph` |
| Section 3 (L308–327, Table 1 & Corollary 3.1) | Circulant graphs `\Gamma^k(N)`, cycle graph `C_N`, complete graph `K_N`, asymptotic speeds `O(\log N)`, `O(N \log N)`, and `O(N^\alpha \log N)` | `circulantGraph`, `circulantGraph_isRegularOfDegree`, `circulantGraph_eq_top_of_half_le`, `circulantGraph_connected`, `cycleGraph_convergenceTime_isBigO`, `completeGraph_convergenceTime_isBigO`, `circulantGraph_convergenceTime_isBigO` |
| Section 4 (L334–398, Eq. (4.4)–Eq. (4.14)) | Operators `M, K, S, E_{PON}`, intertwining `E_{PON} L = L E_{GON}`, spectral decomposition of `M` and `E_{GON}`, Perron–Frobenius simplicity `P_j \mathbf{q} = \delta_{1,j}\mathbf{q}`, mode projections `Q_1, Q_2` | `adjMatrix`, `incidenceMatrix`, `shiftMatrix`, `eponMatrix_eq`, `eponMatrix_mul_intertwinerL`, `egonMatrix_eq_sum_kronecker`, `eigenProj_mulVec_const`, `lambdaOneMat_pow` |
| Section 4 (L399–420, Eq. (4.15), Remarks 4.1–4.2, Theorem 4.1) | Exact formula `\psi_t = \left(1 - \left(\frac{\kappa - 1}{\kappa + 1}\right)^t\right)\mathbf{1}_A`, stationary limit, exact `d_t`, two-sided `d_t` bounds, monotonicity in `\kappa`, vanishing `(Q_1)_{1,2} + (Q_1)_{2,2} = 0` | `internalState_eq`, `tendsto_internalState`, `quantumTotalVar_internalState`, `lt_quantumTotalVar_internalState`, `quantumTotalVar_internalState_lt`, `convergenceLowerBound_strictMono_kappa`, `convergenceUpperReal_strictMono_kappa`, `projQ₁_zero_one_add_one_one` |
| Appendix A (L441–471) | Proof of quantum total variance identity Eq. (2.3) | `quantumTotalVar_eq` |
