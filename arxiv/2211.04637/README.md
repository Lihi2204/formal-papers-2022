# Quantum Search Algorithm for Binary Constant Weight Codes

Lean 4 (`v4.36.0`) formalization of Kein Yukiyoshi and Naoki Ishikawa,
*Quantum Search Algorithm for Binary Constant Weight Codes* (`arXiv:2211.04637v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified in Kein Yukiyoshi and Naoki Ishikawa,
*Quantum Search Algorithm for Binary Constant Weight Codes* (`arXiv:2211.04637v1`, compiled source `main.tex`), together with compiling Lean 4 counterexamples on genuine carriers and the amended statements formalized in this repository.

### 1. Inverse QFT Output Normalization (Section II-B, Eq. `(11)`)

- **Source location**: `main.tex` (`arXiv:2211.04637v1`), Section II-B, eq. `(11)` (lines 267–270):
  $$\frac{1}{\sqrt{2^{q_2}}}\sum_{i=0}^{2^{q_2} - 1}e^{ji\theta'} \lvert i \rangle_{q_2} \xrightarrow{\mathrm{IQFT}} \frac{1}{\sqrt{2^{q_2}}}\lvert E(\mathbf{x}_0) - y \rangle_{q_2}.$$
- **Note**: The unitary inverse quantum Fourier transform $\mathrm{IQFT}_{q_2}$ (`iqftMatrix q₂`, whose matrix entries already include the normalization prefactor $1 / \sqrt{2^{q_2}}$) maps the normalized phase-encoded uniform superposition $\frac{1}{\sqrt{2^{q_2}}} \sum_{i=0}^{2^{q_2}-1} e^{ji\theta'} \lvert i \rangle_{q_2}$ to the unit-norm computational basis state $\lvert (E(\mathbf{x}_0) - y) \bmod 2^{q_2} \rangle_{q_2}$. Retaining an additional factor of $1 / \sqrt{2^{q_2}}$ on the right-hand side yields a subnormalized vector of squared norm $1 / 2^{q_2} \ne 1$ for every $q_2 \ge 1$ (and is omitted in eq. `(12)` immediately following in the source).
- **Lean Counterexample**: [`erratum_eq_iqft_norm_counterexample`](Papers/arxiv_2211_04637/QuantumCircuit.lean) in [`QuantumCircuit.lean`](Papers/arxiv_2211_04637/QuantumCircuit.lean) proves that at $q_2 = 1$ and $E(\mathbf{x}_0) - y = 0$, the unitary output `iqftMatrix 1 *ᵥ ...` has squared $\ell^2$-norm `1`, whereas `(1 / Real.sqrt (2 ^ 1) : ℂ) • basisState 1 (twoComplementFin 1 0)` has squared $\ell^2$-norm `1 / 2`.
- **Amended Statements**: [`iqftMatrix_mulVec_phaseState`](Papers/arxiv_2211_04637/QuantumCircuit.lean) and [`gilliamStatePrepMatrix_mulVec_basisState_zero`](Papers/arxiv_2211_04637/QuantumCircuit.lean) in [`QuantumCircuit.lean`](Papers/arxiv_2211_04637/QuantumCircuit.lean).

### 2. Exponential Weight Upper Bound $l$ (Section III-B, Eq. `(39)`)

- **Source location**: `main.tex` (`arXiv:2211.04637v1`), Section III-B, eq. `(39)` (lines 453–458):
  $$l = \left\lfloor\frac{\log \binom{M}{2}}{\log \bigl(1 + \frac{2}{2w - d}\bigr)} + 1\right\rfloor \leq \left\lfloor\frac{\log \binom{M}{2}}{2} + 1\right\rfloor = O(\log(M)),$$
  stated under the condition $w \neq 2d$.
- **Note**: First, positivity of $2w - d$ requires $d < 2w$ rather than $w \neq 2d$ (for instance, at $(w, d) = (1, 2)$, $w = 1 \neq 4 = 2d$ holds while $2w - d = 0$, and when $d > 2w$ no two distinct weight-$w$ binary words can exist). Second, for every positive integer $2w - d \ge 1$, we have $1 < 1 + \frac{2}{2w - d} \le 3 < e^2$, so $0 < \log\bigl(1 + \frac{2}{2w - d}\bigr) < 2$; dividing $\log \binom{M}{2} > 0$ by a denominator strictly less than $2$ reverses the inequality. Using $\log(1 + u) \ge \frac{u}{1 + u}$ for $u = \frac{2}{2w - d} > 0$, the valid upper bound linear in $2w - d$ is
  $$l \le \left\lfloor \frac{2w - d + 2}{2} \log \binom{M}{2} + 1 \right\rfloor = O_w(\log M).$$
- **Lean Counterexample**: [`erratum_eq_l_upper_counterexample`](Papers/arxiv_2211_04637/QuboFormulation.lean) in [`QuboFormulation.lean`](Papers/arxiv_2211_04637/QuboFormulation.lean) verifies at $(w, d, M) = (2, 2, 3)$ and at $(w, d, M) = (3, 4, 7)$ (where both $w \ne 2d$ and $d < 2w$ hold) that $\lfloor \frac{1}{2} \log \binom{3}{2} + 1 \rfloor = 1 < 2 = l$ and $\lfloor \frac{1}{2} \log \binom{7}{2} + 1 \rfloor = 2 < 5 = l$.
- **Formalized statement**: [`quboExp_le_linear_log`](Papers/arxiv_2211_04637/ConstantWeightCodes.lean) in [`ConstantWeightCodes.lean`](Papers/arxiv_2211_04637/ConstantWeightCodes.lean).

### 3. Boundary Case $w = d$ in Lemma 4, Lemma 5, and Theorem 4 (Section III-C-2 & Appendix A)

- **Source location**: `main.tex` (`arXiv:2211.04637v1`), Section III-C-2, Theorem 4 (eq. `(50)`, lines 532–543), and Appendix A, Lemma 4 (lines 850–857), Lemma 5 (lines 859–867), and Theorem 4 (lines 872–895).
- **Note**: Lemma 4 states that if $w \le d$, no two distinct codewords in a code containing $\mathbf{p}_0$ can have identical last $n - w$ columns, claiming in the proof that otherwise $w - \frac{d}{2} > \frac{d}{2}$ would contradict $w \le d$. However, when $w = d$ (with $d$ even), two distinct codewords other than $\mathbf{p}_0$ can have identical weight-$(d/2)$ supports in the last $n - w$ columns and disjoint weight-$(d/2)$ supports in the first $w$ columns; their inner product is $d/2 = w - d/2$, giving Hamming distance $2(d - d/2) = d$, and $w - d/2 = d/2$ holds without violating $w \le d$. Because Lemma 4 is needed to ensure that permutations of the first $w$ columns yield distinct codes, both Lemma 5 (which omits $w < d$ when $w - d/2 = 1$ and $A(n - 1, d, w) < M - 1$, concluding $t \ge w!$) and Theorem 4 (in both branches $w - d/2 = 1$ and $w - d/2 \ge 2$) also fail at $w = d$. All three results (Lemma 4, Lemma 5, and Theorem 4) hold once $w \le d$ is strengthened to the strict inequality $w < d$ (with $w \le n$ and feasibility).
- **Lean Counterexamples**:
  - [`erratum_lemma4_and_thm4_branch1_counterexample`](Papers/arxiv_2211_04637/SolutionCountLowerBound.lean) in [`SolutionCountLowerBound.lean`](Papers/arxiv_2211_04637/SolutionCountLowerBound.lean) proves at $(n, w, M, d) = (4, 2, 6, 2)$ ($w = d = 2$, $w - d/2 = 1$, $A(3, 2, 2) = 3 < 5 = M - 1$) that the unique $(4, 2, 6, 2)$ code containing $\mathbf{p}_0 = [1, 1, 0, 0]$ has distinct codewords $[1, 0, 1, 0]$ and $[0, 1, 1, 0]$ with identical length-$2$ suffixes, and `solutionCount 4 2 6 2 = 1 < 2 = 2!`.
  - [`erratum_thm4_branch2_counterexample`](Papers/arxiv_2211_04637/SolutionCountLowerBound.lean) in [`SolutionCountLowerBound.lean`](Papers/arxiv_2211_04637/SolutionCountLowerBound.lean) proves at $(n, w, M, d) = (6, 4, 3, 4)$ ($w = d = 4$, $w - d/2 = 2$, $A(5, 4, 4) \le 1 < 2 = M - 1$, with explicit feasible witness code) that `solutionCount 6 4 3 4 = 3 < 6 = Nat.choose 4 2`.
- **Amended Statements**: [`eq_of_suffix_eq_of_lt`](Papers/arxiv_2211_04637/SolutionCountLowerBound.lean) (Lemma 4 repair), [`factorial_le_solutionCount_of_sub_eq_one`](Papers/arxiv_2211_04637/SolutionCountLowerBound.lean) (Lemma 5 repair under `w < d`), and [`solutionCountLowerBound_le_solutionCount`](Papers/arxiv_2211_04637/SolutionCountLowerBound.lean) (Theorem 4 repair under `w < d`) in [`SolutionCountLowerBound.lean`](Papers/arxiv_2211_04637/SolutionCountLowerBound.lean).

### 4. Strict Two's-Complement Upper Bound at Powers of Two (Sections II-B, III-B, III-C-1)

- **Source location**: `main.tex` (`arXiv:2211.04637v1`), Section II-B, eq. `(4)` (lines 229–233):
  $$-2^{q_2 - 1} \leq \min_{\mathbf{x}} E(\mathbf{x}) \leq \max_{\mathbf{x}} E(\mathbf{x}) < 2^{q_2 - 1},$$
  together with Section III-B, eq. `(38)` (lines 445–452), $q_2' = \lceil \log_2(\overline{E}'_{\mathrm{max}}) \rceil + 1$, and Section III-C-1, eq. `(48)` (lines 512–516), $q_2'' = \lceil \log_2(\overline{E}''_{\mathrm{max}}) \rceil + 1$.
- **Note**: When $\overline{E}'_{\mathrm{max}} = 2^k$ or $\overline{E}''_{\mathrm{max}} = 2^k$ is an exact power of $2$, $\lceil \log_2(2^k) \rceil = k$, so $2^{q_2' - 1} = \overline{E}'_{\mathrm{max}}$ (respectively $2^{q_2'' - 1} = \overline{E}''_{\mathrm{max}}$). Consequently, the formula $\lceil \log_2(\overline{E}_{\mathrm{max}}) \rceil + 1$ guarantees only the non-strict bound $\max_{\mathbf{x}} E(\mathbf{x}) \le \overline{E}_{\mathrm{max}} \le 2^{q_2 - 1}$ for unshifted objectives, and fails the strict inequality $\max_{\mathbf{x}} E(\mathbf{x}) < 2^{q_2 - 1}$ in eq. `(4)` whenever $\overline{E}_{\mathrm{max}} = 2^k$ is achieved by some $\mathbf{x} \in \mathbb{F}_2^{q_1}$ (strict inequality holds whenever $\overline{E}_{\mathrm{max}}$ is not a power of $2$, or universally using $\lfloor \log_2(\overline{E}_{\mathrm{max}}) \rfloor + 2$ bits). Notably, for the threshold-shifted objective $E''(\mathbf{x}) - y_0$ with $y_0 = \overline{E}'_{\mathrm{min}} + 1 \ge 1$ actually encoded in Gilliam's circuit $\mathbf{A}_{y_0}$, $q_2'' = \lceil \log_2(\overline{E}''_{\mathrm{max}}) \rceil + 1$ *does* satisfy $E''(\mathbf{x}) - y_0 \le \overline{E}''_{\mathrm{max}} - 1 < 2^{q_2'' - 1}$ unconditionally.
- **Lean Counterexample**: [`erratum_twoComplement_strict_counterexample`](Papers/arxiv_2211_04637/SolutionBijection.lean) in [`SolutionBijection.lean`](Papers/arxiv_2211_04637/SolutionBijection.lean) verifies at the valid constant-weight code parameters $(n, w, M, d) = (3, 2, 2, 2)$ that $q_1 = 2$, $\overline{E}''_{\mathrm{max}} = 2$, and $q_2'' = \lceil \log_2(\overline{E}''_{\mathrm{max}}) \rceil + 1 = 2$, yet for $\mathbf{x} = (1, 1) \in \mathbb{F}_2^2$, $E''(\mathbf{x}) = 2 = 2^{q_2'' - 1}$.
- **Amended Statements**: Unconditional non-strict bounds [`quboObjRed_le_two_pow`](Papers/arxiv_2211_04637/QuboFormulation.lean) and [`quboObjFast_le_two_pow`](Papers/arxiv_2211_04637/QuboFormulation.lean), strict bounds away from powers of two [`quboObjRed_lt_two_pow`](Papers/arxiv_2211_04637/QuboFormulation.lean) and [`quboObjFast_lt_two_pow`](Papers/arxiv_2211_04637/QuboFormulation.lean) in [`QuboFormulation.lean`](Papers/arxiv_2211_04637/QuboFormulation.lean), and the unconditional strict two's-complement range theorem [`quboObjFastInt_twoComplement_range`](Papers/arxiv_2211_04637/SolutionBijection.lean) for $E''(\mathbf{x}) - y_0$ in [`SolutionBijection.lean`](Papers/arxiv_2211_04637/SolutionBijection.lean).

## Source & Attribution

- **Title**: *Quantum Search Algorithm for Binary Constant Weight Codes*
- **Author(s)**: Kein Yukiyoshi, Naoki Ishikawa
- **Copyright**: Copyright © 2022 Kein Yukiyoshi, Naoki Ishikawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.04637 (`arXiv:2211.04637v1`); arXiv quant-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All analytical theorems, QUBO objective reductions, unitary quantum circuit operators, elementary gate counts, solution-count bijections, and the $(7, 3, 4, 7)$ Fano-plane benchmark in `arXiv:2211.04637v1` are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Repaired source discrepancies**: Four statements in `arXiv:2211.04637v1` that fail at boundary cases or normalization/logarithmic constants are formalized in amended form alongside compiling Lean counterexamples in `## Formalization Notes`:
  1. Inverse QFT output normalization in Section II-B, eq. `(11)`.
  2. Exponential weight upper bound $l \le \lfloor \frac{1}{2}\log\binom{M}{2} + 1 \rfloor$ in Section III-B, eq. `(39)`.
  3. Boundary case $w = d$ in:
     - Section III-C-2, Theorem 4 (eq. `(50)`) and Appendix A, Theorem 4 (solution-count lower bound);
     - Appendix A, Lemma 4 (suffix uniqueness);
     - Appendix A, Lemma 5 (factorial solution-count lower bound when $w - d/2 = 1$).
  4. Strict two's-complement upper bound $\max_{\mathbf{x}} E(\mathbf{x}) < 2^{q_2 - 1}$ when $\overline{E}_{\max}$ is an exact power of $2$ in Section II-B eq. `(4)`, Section III-B eq. `(38)`, and Section III-C-1 eq. `(48)`.
- **Excluded numerical experiments**: The stochastic Monte Carlo simulation plots in Figs. 3–4 of Section IV (empirical objective trajectories and cumulative distributions over $10^6$ random trials) are numerical experiments rather than mathematical theorems and are not formalized.

## Module Overview

| Source Section | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| Umbrella Export | Public export of all paper modules | [`Papers/arxiv-2211.04637.lean`](Papers/arxiv_2211_04637/) |
| Sections I, III-A, III-B | Inner-product Hamming distance (Theorem 1, eq. `(14)`), power-sum objective (Theorem 2, eqs. `(18)`–`(20)`), $\mathbf{P}(n, w)$ (eq. `(30)`), column-permutation uniformity (Theorem 3), amended exponent bound (eq. `(39)`) | [`ConstantWeightCodes.lean`](Papers/arxiv_2211_04637/ConstantWeightCodes.lean) |
| Sections III-A, III-B, III-C-1, IV | Minimum-distance identity (eq. `(17)`), full/reduced/fast QUBO objectives $E, E', E''$ (eqs. `(27)`–`(38)`, `(43)`–`(49)`), qubit-count bounds $q_2', q_2''$, logarithmic qubit savings, search-space bounds, eq. `(39)` counterexample | [`QuboFormulation.lean`](Papers/arxiv_2211_04637/QuboFormulation.lean) |
| Section III-C-2, Appendix A | Column-weight lemmas (Lemmas 1–5, Corollary 1), amended Theorem 4 ($w < d$, eq. `(50)`), $w = d$ counterexamples at $(4, 2, 6, 2)$ and $(6, 4, 3, 4)$ | [`SolutionCountLowerBound.lean`](Papers/arxiv_2211_04637/SolutionCountLowerBound.lean) |
| Sections II-A, III-C-2, Appendix B | Grover & BBHT success probabilities (eqs. `(1)`–`(2)`, `(51)`–`(54)`), expected rotation-cost envelope and quadratic comparison bound (eqs. `(66)`–`(71)`), Theorem 5 $\overline{k}_{\mathrm{opt}}$ localization (eq. `(55)`), step-bound sequences (Algorithms 1–3) | [`GroverUpperBound.lean`](Papers/arxiv_2211_04637/GroverUpperBound.lean) |
| Sections II-B, III-D | Unitary Gilliam state preparation $\mathbf{A}_y$ (eqs. `(5)`–`(10)`, `(12)`), two's-complement Pauli-$\mathbf{Z}$ oracle $\mathbf{O}$ (eq. `(13)`), Grover operator $\mathbf{G}$, IQFT norm counterexample (eq. `(11)`), Table II gate counts (eqs. `(56)`–`(59)`) | [`QuantumCircuit.lean`](Papers/arxiv_2211_04637/QuantumCircuit.lean) |
| Sections II-B, III-C-1, III-C-2 | Exact solution-count bijections for $E''$ and $E'$, two's-complement range verification for $E''(\mathbf{x}) - y_0$, oracle specialization, exact-power-of-two counterexample (eqs. `(4)`, `(48)`) | [`SolutionBijection.lean`](Papers/arxiv_2211_04637/SolutionBijection.lean) |
| Sections III-E, IV | Upper-triangular QUBO matrix $\mathbf{Q}''$, entrywise and global-optimality verification of the $(7, 3, 4, 7)$ Fano-plane code (eqs. `(60)`–`(63)`), joint intended-domain witnesses | [`FanoBenchmark.lean`](Papers/arxiv_2211_04637/FanoBenchmark.lean) |
| Formalization notes | Compiling counterexamples and adjusted formulations for `arXiv:2211.04637v1` | `## Formalization Notes` |

## Key Formalized Results

### Constant Weight Codes and Combinatorial Matrices (`ConstantWeightCodes.lean`)
- `IsConstantWeightCode` & `exists_isConstantWeightCode_iff_le_maxCard`: constant-weight code predicate $(n, w, M, d)$ on `Finset (Fin n → ZMod 2)` and equivalence with $M \le A(n, d, w)$ (`TauCeti.maxHammingConstWeightCodeCard 2 n d w`).
- `hammingDist_eq_two_mul_sub_binaryDot` (**Theorem 1**, eq. `(14)`): $d(\mathbf{c}_m, \mathbf{c}_{m'}) = 2(w - \langle \mathbf{c}_m, \mathbf{c}_{m'} \rangle)$ for weight-$w$ binary words.
- `quboExp` & `quboExp_le_linear_log` (eqs. `(20)`, repaired `(39)`): $l = \lfloor \log \binom{M}{2} / \log(1 + \frac{2}{2w - d}) + 1 \rfloor \le \lfloor \frac{2w - d + 2}{2} \log \binom{M}{2} + 1 \rfloor$ for $d < 2w$, $M \ge 2$.
- `isConstantWeightCode_of_minimizes_powSum` (**Theorem 2**, eqs. `(18)`–`(20)`) & `card_le_div_of_dist_eq_two_mul_weight` (Footnote 1): every weight-$w$, size-$M$ minimizer of $s(\mathcal{C})$ has minimum distance at least $d$ when $d < 2w$, and $M \le \lfloor n / w \rfloor$ when $d = 2w$.
- `combRow`, `combRowEquiv`, `combRow_zero` & `exists_isConstantWeightCode_mem_of_exists` (**Theorem 3**): recursive combinatorial matrix $\mathbf{P}(n, w)$ (eq. `(30)`) and column-permutation invariance ensuring any prescribed weight-$w$ codeword lies in some $(n, w, M, d)$ code whenever one exists.

### QUBO Formulations and Qubit Bounds (`QuboFormulation.lean`)
- `hammingMinDist_eq_two_mul_sub_max_binaryDot` (eq. `(17)`): $d(\mathcal{C}) = 2(w - \max_{x \ne y \in \mathcal{C}} \langle x, y \rangle)$.
- `quboObjFull` & `isConstantWeightCode_of_minimizes_quboObjFull` (eqs. `(27)`–`(31)`): global minimizers of $E(\mathbf{x})$ select $M$ rows and decode to $(n, w, M, d)$ codes.
- `reducedCombNumVars_eq_sum_choose` & `reducedCombNumVars_eq_sum_choose_of_even` (eq. `(35)`): variable count $q_1 = \sum_{i=0}^{w - \lceil d/2 \rceil} \binom{w}{i}\binom{n-w}{w-i}$ of $\mathbf{P}'(n, w)$.
- `quboObjRed`, `isConstantWeightCode_of_minimizes_quboObjRed`, `quboObjRed_le_maxUpperBound`, `quboObjRed_le_two_pow`, `quboObjRed_lt_two_pow` (eqs. `(32)`–`(38)`): optimality, upper bound $\overline{E}'_{\max}$, and bit-width bounds for $E'(\mathbf{x})$.
- `objMinUpperBound`, `quboObjFast`, `exists_quboObjFast_le_objMinUpperBound`, `isConstantWeightCode_of_quboObjFast_lt`, `quboObjFast_le_maxUpperBound`, `quboObjFast_le_two_pow`, `quboObjFast_lt_two_pow`, `qubit_reduction_log_bound` (eqs. `(43)`–`(49)`): threshold sufficiency $E''(\mathbf{x}) < \overline{E}'_{\min} + 1 \implies \text{condition }(n, w, M, d)$ and objective-qubit reduction bound.

### Solution Count Lower Bounds and Grover Rotation Limits (`SolutionCountLowerBound.lean`, `GroverUpperBound.lean`)
- `col_exists_one_of_maxCard_lt`, `two_le_col_ones_of_maxCard_lt_sub`, `prefix_ones_le_of_mem_code`, `suffix_ones_ge_of_mem_code`, `eq_of_suffix_eq_of_lt`, `factorial_le_solutionCount_of_sub_eq_one` (Appendix A, Lemmas 1–5 & Corollary 1).
- `solutionCountLowerBound_le_solutionCount` (**Amended Theorem 4**, eq. `(50)`): orbit-stabilizer proof that $\underline{t} \le t$ when $w < d$ and $A(n - 1, d, w) < M - 1$.
- `avg_groverSuccessProb_eq_bbhtSuccessProb`, `bbhtExpectedCost_envelope`, `bbhtExpectedCost_le_of_k2_ge`, `bbhtLowerBoundK2_min` (eqs. `(51)`–`(54)` and Appendix B, eqs. `(66)`–`(71)`).
- `exists_isMinOn_bbhtExpectedCost_ceil`, `isMinOn_bbhtExpectedCost_le_ceil`, `exists_isMinOn_bbhtExpectedCost_qubo` (**Theorem 5**, eq. `(55)`): existence and localization of $k_{\mathrm{opt}}$ and $\overline{k}_{\mathrm{opt}}$ in $[1, \lceil \frac{1 + \sqrt{2}}{2} \sqrt{2^{q_1} / \underline{t}} \rceil]$ whenever $2t \le 2^{q_1}$.
- `proposedGasStepBound_le_bbhtStepBound_of_isMinOn` (Algorithms 1–3): step-by-step domination of the proposed GAS rotation bound over conventional BBHT/GAS when $\underline{t} \ge 2$.

### Quantum Circuit, Solution Bijection, and Fano Benchmark (`QuantumCircuit.lean`, `SolutionBijection.lean`, `FanoBenchmark.lean`)
- `gilliamStatePrepMatrix_mem_unitaryGroup`, `gilliamStatePrepMatrix_mulVec_basisState_zero`, `twoComplementSignOracle_mem_unitaryGroup`, `twoComplementSignOracle_mulVec_statePrep`, `groverOperator_mem_unitaryGroup` (eqs. `(4)`–`(13)`): unitarity and exact state-vector action of $\mathbf{A}_y$, $\mathbf{O}$, and $\mathbf{G}$.
- `gateCountH`, `gateCountR`, `gateCount1CR`, `gateCount2CR`, `gateCountIQFT`, `gateCountTotal`, `gateCount_strictMono_of_lt` (Section III-D, Table II, eqs. `(56)`–`(59)`).
- `solutionFastQuboSet_card_eq_solutionCount`, `solutionRedQuboSet_card_eq_solutionCount`, `quboObjFastInt_twoComplement_range`, `twoComplementSignOracle_mulVec_quboObjFast`: exact solution-count bijections and end-to-end oracle verification on $q_1 + q_2''$ qubits.
- `quboObjFast_eq_quadForm`, `example_reducedCombRow_eq`, `example_quboExp_eq`, `example_objMinUpperBound_and_penalty_eq`, `example_quboBits_eq`, `example_quboMatrixFast_eq`, `exampleOptCode_isConstantWeightCode`, `example_codeOfRedVec_eq`, `example_quboObjFast_opt`, `example_quboObjFast_ge_fifteen` (Section III-E & Section IV, eqs. `(60)`–`(63)`): complete verification of the $(7, 3, 4, 7)$ Fano-plane instance ($q_1 = 22$, $q_2'' = 15$, $l = 5$, $\overline{E}'_{\min} = 15$, $\rho'' = 16$, $\overline{E}''_{\max} = 11488$, global minimum $15$).
- `theorem4_branch1_and_theorem5_witness`, `theorem4_branch2_intended_domain_witness`, `fano_end_to_end_gas_witness`: non-vacuity theorems witnessing joint satisfiability of all hypotheses on concrete constant-weight codes.

## Building and Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2211_04637'
lake exe axioms --module 'Papers.arxiv_2211_04637'
```
